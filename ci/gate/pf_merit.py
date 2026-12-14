"""Explainable offline similarity and review hints. No claims of logical equivalence."""
from __future__ import annotations
from collections import Counter
from math import log, sqrt
import re
import unicodedata

from pf_corpus import FIELDS, candidate, load

STOP = set("""a an the of to is it we this that for in as by from be no with and or on at if only
             does not are proves prove proving proved theorem result lemma proof shows show establishes
             ethlib pinned revision lean exact exactly function using under all every any can which
             forall app inst nat succ self true false let have where then than def case""".split())
GROUPS = (
    "bound bounds bounded bounding estimate estimates",
    "monotone monotonic monotonicity nondecreasing increasing",
    "antitone antitonicity nonincreasing decreasing",
    "iff equivalent equivalence characterize characterizes characterization",
    "weight weights weighted weighting reweighted reweight",
    "cost costs price pricing", "error errors fails fail failure failures reject rejects rejection",
    "equal equals equality", "injective injectivity", "unique uniqueness", "valid validity",
    "preserve preservation preserves preserved invariant", "compose composition compositional",
    "rise rises increase increases", "fall falls decrease decreases",
    "limit limits", "block blocks", "fee fees", "transaction transactions tx",
    "batch batching batched", "verify verifier verification verifies", "threshold thresholds",
    "sum sums summation aggregate aggregation", "floor minimum lower", "maximum upper ceiling",
)
ALIAS = {t: g.split()[0] for g in GROUPS for t in g.split()}
OP = {"≤": "leq", "≥": "geq", "↔": "iff", "≠": "neq", "∧": "conjunction", "∨": "disjunction",
      "+": "plus", "*": "mul", "%": "modulo", "∣": "divides", "→": "implies", "^": "pow"}
TOKEN = re.compile(r"[^\W_]+|[≤≥↔≠∧∨+*%∣→^]")
LEVEL = ["LOW", "MEDIUM", "HIGH"]


def tokens(text):
    s = unicodedata.normalize("NFKC", text)
    s = re.sub(r"([a-z0-9])([A-Z])", r"\1 \2", s).casefold()
    s = re.sub(r"\b(eip|erc|bip|rfc)[\s_#-]*(\d+)\b", r"\1\2", s)
    s = re.sub(r"\b(base|blob|gas|peer|lean)[\s_-]*(fee|limit|das|vm)s?\b", r"\1\2", s)
    for w in TOKEN.findall(s):
        if w in STOP:
            continue
        if w in OP:
            yield OP[w]
        elif re.search("[\u3400-\u9fff]", w):
            yield from (w[i:i+2] for i in range(len(w)-1))
        elif len(w) > 1 or w.isdigit():
            yield ALIAS.get(w, w)


def terms(text):
    seq = list(tokens(text))
    return set(seq) | {a+" "+b for a, b in zip(seq, seq[1:]) if a != b}


def alpha(text):
    """Lexical normalization only. Keep literals, constants and relation symbols."""
    variables = {}
    for m in re.finditer(r"[(\{⦃∀λ]\s*((?:[\w']+\s+)*[\w']+)\s*[:,]", text):
        for name in m[1].split():
            variables.setdefault(name, "$"+str(len(variables)))
    parts = re.findall(r'"(?:\\.|[^"\\])*"|[\w\']+|[^\s]', text)
    return tuple(variables.get(p, p) for p in parts)


def structure(parts):
    # Compare contiguous Lean operator/application sequences. Ignore literal values
    # only for near matches, never for the exact-statement flag.
    shaped = tuple("#" if p.isdigit() else p for p in parts)
    return set(zip(shaped, shaped[1:], shaped[2:], shaped[3:], shaped[4:]))


def clause_keys(statement):
    from pf_lean import conjuncts, at_top, mask
    code = mask(statement)
    try:
        colon = next(i for i in at_top(code) if code[i] == ":")
        args = statement[:colon+1]
        return {alpha(args+" "+c) for c in conjuncts(statement[colon+1:])}
    except (StopIteration, ValueError):
        return set()


def prepare(d):
    features = {k: terms(d.get(k, "")) for k in (*FIELDS, "title", "body", "research_direction", "note", "formal_statement")}
    features["core"] = set.union(*(features[k] for k in ("claim", "statement", "title", "note")))
    features["all"] = set.union(*features.values())
    return features


def weights(features):
    freq = Counter(t for f in features for t in f["all"])
    return {t: (1+log((1+len(features))/(1+n))) * (0.58 if " " in t else 1) for t, n in freq.items()}


def similarity(a, b, w):
    if not a or not b:
        return 0.
    common = a & b
    if not common:
        return 0.
    def mass(items):
        return sum(w.get(x, 3.) for x in items)
    overlap = mass(common)
    x, y = mass(a), mass(b)
    return .72 * overlap/sqrt(x*y) + .28 * overlap/x


def link(d, repo):
    return dict(source=d["source"], pr=d["pr"], id=d["id"], title=d["title"],
                url=f"https://github.com/{repo}/pull/{d['pr']}" if str(d["pr"]).isdigit() else None)


def nearest(q, docs, repo):
    f = prepare(q)
    pool = [prepare(d) for d in docs]
    w = weights(pool + [f])
    q_alpha = alpha(q["statement"])
    shape = structure(q_alpha)
    clauses = clause_keys(q["statement"])
    rows = []
    importance = dict(claim=.38, statement=.35, novelty=.12, limitations=.08, title=.07)
    for d, g in zip(docs, pool):
        by_field, matched_in = {}, {}
        for k in importance:
            if f[k]:
                # Retain aligned and cross-field matches, including the PR description and report.
                options = [(similarity(f[k], g[k], w), k), (.90*similarity(f[k], g["core"], w), "core"),
                           (.83*similarity(f[k], g["all"], w), "full_text")]
                for other in ("body", "note", "formal_statement"):
                    if g[other]:
                        options.append((.95*similarity(f[k], g[other], w), other))
                by_field[k], matched_in[k] = max(options)
        score = sum(importance[k]*s for k, s in by_field.items())/max(.01, sum(importance[k] for k in by_field))
        other = alpha(d["statement"])
        same = bool(q_alpha and q_alpha == other)
        other_shape = structure(other)
        dice = 2*len(shape & other_shape)/max(1, len(shape)+len(other_shape))
        subset = bool(clauses and not same and "∧" in d["statement"] and
                      clauses < clause_keys(d["statement"]))
        claim = bool(q["claim"] and " ".join(q["claim"].casefold().split()) ==
                     " ".join(d["claim"].casefold().split()))
        # Topic-only evidence should not override differences in the actual mathematical relation.
        if same:
            score = 1.
        elif claim:
            score = max(score, .96)
        elif subset:
            score = max(score, .90)
        else:
            score = max(score, .86 * by_field.get("claim", 0), .82 * by_field.get("statement", 0),
                        .80*dice if len(shape) >= 6 else 0.)
        matched = sorted(f["all"] & g["all"], key=lambda t: (-w[t], t))
        rows.append(dict(**link(d, repo), score=round(score*100, 2),
                         fields={k: round(v*100, 2) for k, v in by_field.items()},
                         matched_in=matched_in, shared=matched[:12], same_statement=same, same_claim=claim,
                         shape_overlap=round(dice*100,2), subset=subset,
                         risk=LEVEL[2 if score >= .73 else 1 if score >= .32 else 0]))
    return sorted(rows, key=lambda r: -r["score"])


PATTERNS = {
    "weighted_variant": r"\b(?:re-?weight(?:ed|ing)?|weighted|weights?|per[- ]item coefficients?)\b|∑[^∑\n]{0,32}\bw\s+\w+\s*[*•]|加权|权重",
    "routine_corollary": r"\b(?:routine|trivial|immediate|direct|straightforward|simple)\s+(?:consequence|speciali[sz]ation|corollary|reformulation|application)|\b(?:follows directly|by substitution|instantiat(?:es|ion of)|special case of)\b|直接推论|平凡推论",
    "helper_level": r"\b(?:helper|auxiliary|utility|wrapper|plumbing|bookkeeping|projection lemma|accessor)\b|辅助引理",
    "single_row": r"\b(?:single|one|only)[ -](?:row|opcode|case|constructor|entry|instance|slot)\b|\brow\s*(?:#?\d+|[a-z])\s+only\b|单行|单个操作码",
    "off_ladder": r"\boff[- ](?:ladder|track|topic)\b|\bout(?:side)? (?:of )?(?:the )?(?:scope of the track|roadmap|ladder)\b|偏离路线",
    "error_zone": r"\b(?:error|failure|revert|reject(?:ion)?|invalid|malformed|out[- ]of[- ](?:range|bounds|gas)|panic|exception|unreachable|undefined|degenerate|vacuous)(?:s|ed)?\b|\.err\b|出错区|错误分支|失败路径",
}


def risks(q, neighbors, ladder, repo):
    # Exclusions and comparisons in limitations are not claims of novelty.
    positive = " ".join([q["title"], q["claim"], q["novelty"], q["statement"], q["theorem"]])
    positive = re.sub(r"([a-z])([A-Z])", r"\1 \2", positive).replace("_", " ")
    near = neighbors[0] if neighbors else {}
    flags = []
    def add(code, evidence, level="MEDIUM"):
        if not any(x["code"] == code for x in flags):
            flags.append(dict(code=code, evidence=evidence[:170], risk=level))
    for code, pattern in PATTERNS.items():
        for hit in re.finditer(pattern, positive, re.I):
            if re.search(r"(?:\bnot|\bno|\bwithout|isn’t|isn't)\s+(?:a\s+|an\s+|just\s+|merely\s+)*$",
                         positive[max(0, hit.start()-30):hit.start()], re.I):
                continue
            add(code, hit[0],
                "HIGH" if code in ("routine_corollary", "off_ladder") or
                (code == "weighted_variant" and near.get("score", 0) >= 40) else "MEDIUM")
            break
    if near.get("same_statement") or near.get("same_claim"):
        add("duplicate", f"{near['source']} #{near['pr']} 归一化命题或 claim 一致", "HIGH")
    projected = next((r for r in neighbors if r["subset"]), None)
    if projected:
        add("routine_corollary", f"命题是 #{projected['pr']} 顶层合取的真子集", "HIGH")
    if ladder:
        allowed = set(tokens(ladder))
        if allowed and not allowed.intersection(tokens(positive + " " + q["research_direction"])):
            add("off_ladder", "未命中指定路线中的有效词，需人工核对")
    elif repo.endswith("/pq-evm-blueprints"):
        other = re.search(r"\b(?:Lean\s?VM|OptimalOTS|RMFE|XMSS|Keccak-f|zkDSL)\b", positive, re.I)
        if other and not re.search(r"\b(?:eth\s?lib|contract|evm|consensus|execution|peer\s?das|eip[- ]?\d+)\b",
                                   positive, re.I):
            add("off_ladder", other[0] + " 缺少明显的本赛道协议或合约联系")
    return flags


def run(pf, opts):
    q = candidate(pf, opts.bundle)
    docs, cov = load(pf, opts)
    if opts.exclude_pr:
        omitted = {str(n) for n in opts.exclude_pr}
        docs = [d for d in docs if str(d["pr"]) not in omitted]
        pf.need(docs, "排除后没有可比较的记录")
        cov["excluded_prs"] = opts.exclude_pr
        cov["compared"] = len(docs)
    repo = opts.repo or cov["meta"].get("repo", pf.REPO)
    rows = nearest(q, docs, repo)
    flags = risks(q, rows, opts.ladder, repo)
    level = max([0] + [LEVEL.index(x["risk"]) for x in rows[:1]+flags])
    absent = [k for k in FIELDS if not q[k]]
    complete = cov["complete"] and not absent
    return dict(status="OK" if complete else "PARTIAL",
                risk=LEVEL[level] if complete or level else "UNKNOWN", flags=flags,
                candidate_missing=absent, coverage=cov,
                nearest=rows[:opts.top], best_by_source={src:next((x for x in rows if x["source"] == src), None)
                                                         for src in ("credited", "open")})
