"""Static v7 preflight simulation and optional exported namespace audit."""
from __future__ import annotations
from pathlib import Path
import re
import subprocess
import tempfile

import pf_lean as lean
from pf_github import SHA

SPEC = re.compile(r"(?:consensus|execution)(?:[-_ ]|%2d|%5f|%20)specs|(?<![a-z0-9_])pyspecs?(?![a-z0-9_])", re.I)
PREFIX = r"(?<![.\w'])"
END = r"(?![\w'])"
RULES = {
    "lean-build-command": re.compile(r"(?:^[ \t]*|(?<![\w'])in[ \t]+)(#[a-zA-Z_]\w*!?)(?![\w!\[])", re.M),
    "unfinished-proof": re.compile(PREFIX+r"(sorry|admit)"+END),
    "compiler-trusting-tactic": re.compile(PREFIX+r"(native_decide|bv_decide|decide[ \t]*\+[ \t]*native)"+END),
    "experimental-vcgen": re.compile(PREFIX+r"(vcgen|mvcgen)"+END),
    "forbidden-decl-override": re.compile(r"^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*"
        r"(?:(?:private|protected|noncomputable|scoped|partial)[ \t]+)*(axiom|unsafe)"+END, re.M),
}
ATTR = re.compile(r"(?:@|(?<![.\w'])attribute[ \t]*)\[([^\]]*)\]")
IMPORT = re.compile(r"(?m)^[ \t]*(?:(?:public|meta|private|all)[ \t]+)*(import)(?![\w'])")
LIBRARIES = tuple(x+"." for x in (
    "Mathlib EthLib VCVio QuantumFoundations PolyFun CompPoly FastFields Statement Common LeanXmss "
    "XmssSecurity Sphincs FORS LeanDa PqDas LeanVM OptimalOTS RiscvZkvm PnpTrunk").split())


def hit(raw, code, i, token):
    return dict(rule=code, line=1+raw.count("\n", 0, i), column=i-raw.rfind("\n", 0, i), match=token)


def lint(raw):
    raw = raw.replace("\r\n", "\n").replace("\r", "\n")
    issues = [hit(raw, "forbidden-spec-citation", m.start(), m[0]) for m in SPEC.finditer(raw)]
    clean = lean.mask(raw)
    for label, rule in RULES.items():
        issues.extend(hit(raw, label, m.start(1), m[1]) for m in rule.finditer(clean))
    for attrs in ATTR.finditer(clean):
        for m in re.finditer(PREFIX+r"(extern|implemented_by|csimp)"+END, attrs[1]):
            issues.append(hit(raw, "forbidden-decl-override", attrs.start(1)+m.start(), m[1]))
    return sorted(issues, key=lambda x:(x["line"], x["column"], x["rule"]))


def inspect(item, allowed):
    src = item.source.replace("\r\n", "\n").replace("\r", "\n")
    code = lean.mask(src)
    imports = [hit(src, "artifact-import-line", m.start(1), m[1]) for m in IMPORT.finditer(code)]
    if len(item.imports) != len(set(item.imports)) or len(item.imports) > 16:
        imports.append(dict(rule="duplicate-or-too-many-imports"))
    for module in item.imports:
        if not module.startswith(LIBRARIES) or len(module)>160:
            imports.append(dict(rule="unapproved-import", match=module))
    decls, scopes = lean.scan(src)
    ns = [dict(line=i, rule="scope", match=msg) for i, msg in scopes]
    if not any(d.name == item.theorem and d.kind in ("lemma", "theorem") for d in decls):
        ns.append(dict(rule="target-not-found", match=item.theorem))
    for m in re.finditer(r"(?<![\w.'])B_[a-f0-9]{64}\b", code):
        if m[0] not in allowed:
            ns.append(hit(src, "undeclared-bundle", m.start(), m[0]))
    for m in re.finditer(r"(?m)\b(?:namespace|def|abbrev|theorem|lemma|axiom|instance|structure|inductive|opaque|class)"
                         r"[ \t]+((?:_root_|B_[a-f0-9]{64})(?=\.|\s|$))", code):
        ns.append(hit(src, "namespace-escape", m.start(1), m[1]))
    return ns, imports


def check_base(data, strict=False):
    tip = data["canonical"]
    parents = data["parents"]
    pr = data.get("pr_base", tip)
    if not isinstance(parents, list) or not all(SHA.fullmatch(x) for x in [tip, pr, *parents]):
        raise ValueError("base-info 需要 40 位小写 Git SHA")
    issues, unknown, lags = [], [], {}
    if len(parents) != 1:
        return dict(status="FAIL", issues=[dict(rule="single-parent", count=len(parents))])
    for role, sha in (("pr_base", pr), ("parent", parents[0])):
        if sha == tip:
            lags[role] = 0
            continue
        if role == "parent" and (strict or data.get("strict") is True):
            issues.append(dict(rule="strict-base", role=role, sha=sha))
            continue
        info = data.get("comparisons", {}).get(sha)
        if not info:
            unknown.append(role)
            continue
        ahead = info.get("ahead_by")
        lags[role] = ahead
        if not (info.get("status") == "ahead" and info.get("behind_by") == 0
                and info.get("merge_base_commit", {}).get("sha") == sha
                and type(ahead) is int and 1 <= ahead <= 250):
            issues.append(dict(rule="stale-or-diverged", role=role, ahead_by=ahead))
    return dict(status="FAIL" if issues else "UNKNOWN" if unknown else "PASS", issues=issues,
                detail=dict(canonical=tip, parents=parents, pr_base=pr, lag=lags, missing=unknown))


def git_info(opts):
    def git(*args):
        return subprocess.check_output(["git", "-C", opts.git_dir, *args],
                                       stderr=subprocess.PIPE, timeout=30).decode().strip()
    def commit(rev):
        return git("rev-parse", "--verify", "--end-of-options", rev+"^{commit}")
    tip, head = commit(opts.canonical), commit(opts.head)
    base = commit(opts.pr_base) if opts.pr_base else tip
    parents = git("show", "-s", "--format=%P", head).split()
    if git("rev-parse", "--is-shallow-repository") == "true" and (not parents or set([*parents,base]) != {tip}):
        raise ValueError("浅仓库历史不完整，请传 --base-info")
    comparisons = {}
    for s in set([*parents, base]) - {tip}:
        behind, ahead = map(int, git("rev-list", "--left-right", "--count", s+"..."+tip).split())
        comparisons[s] = dict(status="ahead" if not behind else "diverged", behind_by=behind, ahead_by=ahead,
                              merge_base_commit=dict(sha=s if not behind else None))
    return dict(canonical=tip, parents=parents, pr_base=base, comparisons=comparisons)


def run(pf, opts):
    items, order = pf.resolve(Path(opts.bundle).resolve(), opts.deps)
    before, _, _ = pf.plan(items, order)
    issues = {"namespace": [], "ethlibLint": [], "imports": []}
    for k in order+["@root"]:
        item = items[k]
        ns, imports = inspect(item, {items[t].ns for t in before[k]})
        for name, data in (("namespace", ns), ("imports", imports),
                           ("ethlibLint", [] if opts.no_ethlib_lint else lint(item.source))):
            issues[name].extend(dict(artifact=k, **x) for x in data)
    mode = "source"
    if opts.project:
        opts.namespace_findings = issues["namespace"]
        opts.limits, opts.keep, opts.explain = pf.LIMITS, None, False
        with tempfile.TemporaryDirectory() as work:
            pf.check(opts, Path(work).resolve())
        mode = "source + export"
    checks = {k:dict(status="FAIL" if v else "PASS", issues=v) for k,v in issues.items()}
    checks["namespace"]["detail"] = mode
    if opts.no_ethlib_lint:
        checks["ethlibLint"]["status"] = "SKIPPED"
    pf.need(not (opts.base_info and opts.git_dir), "--git-dir 与 --base-info 二选一")
    if opts.base_info or opts.git_dir:
        data = pf.read(opts.base_info) if opts.base_info else git_info(opts)
        checks["base"] = check_base(data, opts.strict_base)
    else:
        checks["base"] = dict(status="UNKNOWN", detail="缺少 --base-info 或 --git-dir")
    states = [x["status"] for x in checks.values()]
    return dict(status="FAIL" if "FAIL" in states else "UNKNOWN" if "UNKNOWN" in states else "PASS",
                checks=checks, scope="local v7 simulation only")
