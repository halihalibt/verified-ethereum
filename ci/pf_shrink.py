"""Conservative, bounded rewrite search with Lean-checked implication witnesses."""
from __future__ import annotations
from collections import deque
from copy import deepcopy
from dataclasses import dataclass, replace
import difflib
import json
from pathlib import Path
import re
import subprocess
import tempfile

import pf_lean as lean


@dataclass
class Edit:
    strategy: str
    detail: str
    source: str
    witness: str


def occurrences(text, name):
    pattern = re.compile(r"(?<![.\w'])"+re.escape(name)+r"(?![\w'])")
    return list(pattern.finditer(lean.mask(text)))


def substitute(text, name, value):
    for m in reversed(occurrences(text, name)):
        text = text[:m.start()] + value + text[m.end():]
    return text


def product(values):
    return values[0] if len(values) == 1 else "⟨" + ", ".join(values) + "⟩"


def projections(n, h):
    return [h + ".2"*i + (".1" if i<n-1 else "") for i in range(n)]


def proposals(art):
    src = art["source"]
    d = lean.target(art)
    bind, prop, proof = d.parts(src)
    before, after = src[:d.name_end], src[d.end:]
    pad = d.indent
    def edit(kind, detail, args, new, term, relation):
        # The witness precedes the theorem: it cannot cite the submitted result.
        header = (" "+args if args else "") + " : "
        updated = before + header + new + " := " + term + "\n" + after
        cert = pad + "example " + bind + " : " + relation + "\n"
        return Edit(kind, detail, updated, cert)

    pieces = lean.conjuncts(prop)
    if len(pieces) > 1 and "pfKeep" not in src:
        old = "pfOld"
        while old in src:
            old += "X"
        # Try duplicate conjuncts first. Even an apparent duplicate needs a kernel check.
        priorities = sorted(range(len(pieces)), key=lambda i: (pieces[i] not in pieces[:i], -len(pieces[i])))
        for i in priorities:
            retained = pieces[:i]+pieces[i+1:]
            new = " ∧ ".join(retained)
            proj = projections(len(pieces), old)
            out = product(proj[:i]+proj[i+1:])
            prefix = "\n" + pad + "  "
            term = "by" + prefix + "have "+old+" : " + prop + " := " + proof.replace("\n", "\n  ")
            term += prefix + "exact " + out
            names = [f"pfKeep{j}" for j in range(len(retained))]
            restore = names[:i] + ["(by first | assumption | rfl | omega | simp_all only)"] + names[i:]
            # No original theorem/proof is available here. Prove the removed clause from
            # the retained clauses and the original hypotheses alone.
            body = "intro "+old+"\n    exact " + out
            rev = "intro pfNew\n    "
            rev += "\n    ".join("have "+n+" := "+p for n, p in zip(names, projections(len(names), "pfNew")))
            rev += "\n    exact " + product(restore)
            cert = "("+prop+") ↔ ("+new+") := by\n  constructor\n  · "+body+"\n  · "+rev
            yield edit("drop_implied", f"合取项 {i+1}", bind, new, term, cert.replace("\n", "\n"+pad))

    defs = []
    for helper in lean.scan(src)[0]:
        if helper.kind not in ("def", "abbrev") or helper.start >= d.start:
            continue
        name = helper.local
        if not occurrences(prop, name) or occurrences(bind, name):
            continue
        try:
            args, typ, value = helper.parts(src)
        except ValueError:
            continue
        if not typ or not value or " where" in value:
            continue
        defs.append((name, args, typ, value))

    # A concrete value can be universally quantified only if the original proof
    # works at every parameter, and specialization recovers the old statement.
    for name, args, typ, value in sorted(defs, key=lambda x: -len(x[-1])):
        fresh = "pfValue"
        while fresh in src:
            fresh += "X"
        if args:
            continue
        param = f"({fresh} : {typ})"
        new = substitute(prop, name, fresh)
        term = substitute(proof, name, fresh)
        cert = f"(∀ {param}, {new}) → ({prop}) := fun h => h {name}"
        yield edit("abstract_parameter", name, (bind+" "+param).strip(), new, term, cert)

    # Inline only transparent declarations with a body and explicit parameter types.
    # rfl in the certificate requires definitional equality of both signatures.
    for name, args, typ, value in defs:
        if args and not re.fullmatch(r"(?:\s*\([\w' ]+\s*:[^()]+\))+\s*", args):
            continue
        expr = f"(fun {args} => ({value} : {typ}))" if args else f"({value} : {typ})"
        new = substitute(prop, name, expr)
        if len(new) > 250000:
            continue
        yield edit("inline_helper", name, bind, new, proof, f"({prop}) = ({new}) := rfl")


def packet(obj, art):
    if "artifact" not in obj:
        return art
    wrap = deepcopy(obj)
    for k in ("artifact_raw", "bundle_hash", "artifact_hash"):
        wrap.pop(k, None)
    for k in ("artifact_hash", "bundle_hash"):
        wrap.get("submission", {}).get("evidence", {}).pop(k, None)
    wrap["artifact"] = art
    return wrap


def trial(pf, opts, bundle, witness=None):
    local = deepcopy(opts)
    local.reject_sorry = True
    local.bundle, local.keep, local.explain = str(bundle), None, False
    with tempfile.TemporaryDirectory(prefix="lean-shrink-") as temp:
        work = Path(temp).resolve()
        if witness:
            items, order = pf.resolve(bundle, opts.deps)
            root = items["@root"]
            d = lean.target({"source": root.source, "theorem": root.theorem})
            src = root.source[:d.start] + witness + root.source[d.start:]
            items[root.key] = replace(root, source=src)
            runner = pf.Lake(local, work)
            # Compile in the same module plan as the proposed bundle, separately
            # from measurement. Never leave the witness in the exported artifact.
            before, modules, _ = pf.plan(items, order)
            for k in order + ["@root"]:
                if k in modules:
                    mod = modules[k]
                    runner.compile(mod[0], pf.source(items, before[k]+[k], mod, modules))
            if any("sorry" in s for s in runner.warnings):
                raise ValueError("witness 编译出现 sorry")
            work = work / "measure"
            work.mkdir()
        report = pf.check(local, work)
        if any("sorry" in s for s in report["warnings"]):
            raise ValueError("Lean 报告 sorry")
        return report


def summary(report):
    root = report["candidate"]
    return dict(status=report["status"], metrics=root["metrics"], bundle_hash=root["bundle_hash"],
                export_sha256=root["export_sha256"], canonical_sha256=root["canonical_sha256"])


def run(pf, opts):
    src = Path(opts.bundle).expanduser().resolve()
    dest = Path(opts.output).expanduser().resolve()
    pf.need(not dest.exists(), "请指定不存在的输出文件")
    raw = src.read_bytes()
    obj = pf.decode(raw)
    if "artifact" not in obj and "evidence" in obj and "source" not in obj:
        pf.resolve(src, opts.deps)
        nested = src.parents[2] / obj["evidence"]["artifact_path"]
        obj = {"submission": obj, "artifact": nested.read_bytes().decode()}
    if src.parent.name in ("artifacts", "submissions") and src.parent.parent.name == "research":
        opts.deps = [*opts.deps, src.parent.parent/"artifacts"]
    art = pf.artifact_bytes(obj, raw)[0]
    items, _ = pf.resolve(src, opts.deps)
    for item in items.values():
        pf.need(not re.search(r"(?<![\w.'])(?:sorry|admit|axiom|native_decide|bv_decide|decide\s*\+native)\b",
                              lean.mask(item.source)), "shrink 不接受未完成的证明、公理或编译器信任策略")
    baseline = trial(pf, opts, src)
    attempts = []
    result = dict(status="FAIL", original=summary(baseline), attempts=attempts,
                  lean=baseline["lean"], custom_limits=baseline["custom_limits"],
                  scope="size gates only; review changed claims and metadata before submission")
    if baseline["status"] == "PASS":
        with dest.open("xb") as f:
            f.write(raw if "artifact" not in obj or "artifact" in pf.decode(raw)
                    else (json.dumps(obj, ensure_ascii=False, indent=2)+"\n").encode())
        return dict(result, status="PASS", output=str(dest), changed=False, final=summary(baseline))
    if any(r["status"] != "PASS" for r in baseline["dependencies"]):
        return dict(result, reason="依赖已超限，不能通过改写主定理修复")
    def cost(rep):
        return sum(max(0, -m["remaining"])/m["limit"] for m in rep["candidate"]["metrics"].values())
    queue, seen = deque([(art, [], cost(baseline), proposals(art))]), {art["source"]}
    with tempfile.TemporaryDirectory(prefix="lean-edit-") as td:
        path = Path(td).resolve() / "candidate.json"
        while queue and len(attempts) < opts.attempts:
            current, steps, prev, edits = queue.popleft()
            for change in edits:
                if len(attempts) >= opts.attempts:
                    break
                if change.source in seen:
                    continue
                seen.add(change.source)
                proposed = dict(current, source=change.source)
                blob = (json.dumps(packet(obj, proposed), ensure_ascii=False, indent=2)+"\n").encode()
                path.write_bytes(blob)
                log = dict(number=len(attempts)+1, parent=steps[-1] if steps else 0,
                           strategy=change.strategy, detail=change.detail, witness=change.witness)
                attempts.append(log)
                try:
                    rep = trial(pf, opts, path, change.witness)
                except (ValueError, OSError, subprocess.SubprocessError) as e:
                    log.update(status="REJECTED", error=str(e)[-1400:])
                    continue
                log.update(summary(rep))
                route = steps+[log["number"]]
                if rep["status"] == "PASS":
                    with dest.open("xb") as f:
                        f.write(blob)
                    delta = difflib.unified_diff(art["source"].splitlines(), change.source.splitlines(),
                                                 fromfile="original", tofile="accepted", lineterm="")
                    return dict(result, status="PASS", output=str(dest), final=summary(rep), changed=True,
                                route=route, diff="\n".join(delta))
                if cost(rep) < prev:
                    queue.append((current, steps, prev, edits))
                    queue.appendleft((proposed, route, cost(rep), proposals(proposed)))
                    break
    return dict(result, reason="达到尝试上限" if len(attempts) >= opts.attempts else "没有更多可验证的缩减方案")
