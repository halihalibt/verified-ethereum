"""Heuristics for expensive closed reductions, plus iterative exported term depth."""
from __future__ import annotations

from array import array
from pathlib import Path
import re
import pf_lean as lean

DECIDE = re.compile(r"(?<![\w'])(?:native_decide|bv_decide|of_decide_eq_true|decide)(?![\w'])")
ITER = re.compile(r"(?:List\.(?:range|replicate)|Fin\s+|BitVec\s+|Nat\.rec|\.fold[lr]|\.all\b|\.map\b|"
                  r"\^\s*\d|factorial|Fintype|Array\.replicate|\.toList|decide\s*\+\s*kernel)")
LEVEL = ("LOW", "MEDIUM", "HIGH")


def sites(item):
    text = lean.mask(item.source)
    decls = lean.scan(item.source)[0]
    matches = list(DECIDE.finditer(text))
    out = []
    for i, match in enumerate(matches):
        owner = next((d for d in reversed(decls) if d.start <= match.start() < d.end), None)
        part = text[owner.start:owner.end] if owner else text[max(0,match.start()-512):match.end()+80]
        line = text.count("\n", 0, match.start())+1
        # Bound integer conversion even for machine-generated huge numerals.
        nums = re.findall(r"(?<![\w'])\d[\d_]*", part)
        max_number = max((int(x.replace("_", "")[:9]) for x in nums), default=0)
        loops = sorted(set(x[0] for x in ITER.finditer(part)))
        heavy = len(nums) >= 128 or len(part) >= 8192 or max_number >= 1024 or len(loops) >= 2
        reasons = []
        if loops:
            reasons.append("闭式计算 " + ", ".join(loops[:5]))
        if heavy:
            reasons.append("大常数、长声明或多重迭代")
        if len(matches) >= 8:
            reasons.append("decide 密集")
        if match[0] in ("native_decide", "bv_decide"):
            reasons.append("另见 ethlibLint 禁用策略")
        score = 2 if len(matches) >= 32 or (heavy and loops) or len(nums)>=512 else int(
            bool(loops) or heavy or len(matches) >= 8)
        out.append(dict(artifact=item.key, line=line, declaration=owner.name if owner else None,
                        tactic=match[0], risk=LEVEL[score], reasons=reasons, numerals=len(nums),
                        chars=len(part), index=i+1))
    return out


def graph_stats(pf, path, root):
    graph = pf.Graph().load(Path(path))
    pf.need(tuple(root.target.split(".")) in graph.decls, "NDJSON 未包含当前 bundle 哈希下的目标")
    depth = array("I")
    for node in graph.nodes:
        depth.append(1 + max((depth[n] for n in pf.children(node)), default=0))
    values = []
    for name, d in graph.decls.items():
        if name[:1] == (root.ns,) or name[:4] == ("_private", "Candidate", 0, root.ns):
            values.append((max(depth[d["type"]], depth[d.get("value", 0)]), pf.display(name)))
    size, decl = max(values)
    return dict(max_bundle_depth=size, deepest=decl, nodes=len(depth),
                export_sha256=graph.export_hash, risk=LEVEL[2 if size >= 4096 else 1 if size >= 1024 else 0])


def run(pf, opts):
    items, order = pf.resolve(Path(opts.bundle).resolve(), opts.deps)
    found = [s for k in order+["@root"] for s in sites(items[k])]
    graph = graph_stats(pf, opts.ndjson, items["@root"]) if opts.ndjson else None
    found.sort(key=lambda s:(-LEVEL.index(s["risk"]), -s["numerals"], -s["chars"]))
    level = max([0]+[LEVEL.index(s["risk"]) for s in found]+([LEVEL.index(graph["risk"])] if graph else []))
    return dict(status="OK", risk=LEVEL[level], decide_count=len(found), sites=found[:opts.top], graph=graph,
                flags=[dict(code="checker_stack", risk=LEVEL[level],
                            evidence="建议按区间拆分闭式计算，改用归纳或符号引理，再运行实际 checker。")] if level else [],
                scope="heuristic only; term depth is not runtime stack usage")
