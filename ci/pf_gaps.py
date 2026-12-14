"""Extract explicit limitations and compare against positive coverage in the corpus."""
from __future__ import annotations

from collections import defaultdict
from math import log2
import re
from pf_corpus import load
from pf_merit import tokens, link

NEG = re.compile(
    r"\b(?:(?:does|do|did|can|will|is|are)\s+not|doesn't|cannot|not|never|no|without|"
    r"exclud(?:es?|ing)|omits?|leaves? (?:open|out)|future work(?: includes)?|outside (?:the )?scope)"
    r"\b[\s:,-]*(?:by (?:itself|themselves) )?(?:(?:a |the )?(?:proofs?|prove|cover|address|establish|analy[sz]e|show|verify|model|"
    r"formalize|implement|include|handle|deal with|claim|check|derive|consider|provide|extend to|"
    r"characterize|reason about|assert|study|treat|give|solve|guarantee|attempt|validate|explore|capture|supply)"
    r"(?:s|d)?\s+(?:of |for |about |that |any |the |a )?)*(.+)"
    r"|(?:未(?:能|涉及|覆盖|处理|验证|证明|考虑|包含|解决)|不(?:覆盖|处理|涉及|包括|包含|证明)|尚需|有待|未来工作)[：:\s]*(.+)", re.I)
POST = re.compile(r"(.+?)\s+(?:is|are|remain[s]?|was|were)\s+(?:still )?(?:open|unproved|unresolved|"
                  r"left (?:open|for future work)|outside (?:the )?scope|not (?:covered|addressed|proved|modeled)|"
                  r"out of scope|excluded|omitted|future work)\b", re.I)
STRONG = re.compile(r"\b(?:(?:do(?:es)? not|doesn't|not) (?:prove|cover|address|establish|show|verify|"
                    r"model|formalize|include|handle|derive|consider|implement|extend|analy[sz]e)|"
                    r"excludes?|omits?|remains? open|left (?:open|for future work)|future work|"
                    r"not (?:covered|proved|addressed)|out of scope)\b|未覆盖|未证明|尚需|有待|未来工作", re.I)
OBJECTIVE = re.compile(r"\b(?:correctness|equilibrium|validity|soundness|security|completeness|bounds?|"
                       r"semantics|equivalence|invariants?|optimality|pricing|complexity|convergence|"
                       r"preservation|elasticity|monotonicity|termination|refinement|injectivity|"
                       r"collision resistance|liveness|safety|verification)\b|正确性|完备性|安全性|等价|上界", re.I)
NOISE = set("pinned revision scope version current target model full other future work analysis general beyond code"
            " implementation additional provide prove protocol particular any separate assumption result end only"
            " property properties code source here outside real formalization does verification include neither".split())


def fragments(text):
    for clause in re.split(r"[;；。！？\n]+|(?<=[.?!])\s+", text):
        clause = clause.strip(" .:-*")
        m = POST.search(clause)
        if m:
            tail = m[1]
        elif m := NEG.search(clause):
            tail = m[1] or m[2]
        else:
            continue
        tail = re.split(r"\b(?:but|whereas|although|because|while|instead|rather than|so the)\b|但是|但已|: ", tail, 1, re.I)[0]
        for part in re.split(r",(?!\d)\s*(?:(?:and|or|nor)\s+)?|\s+(?:and|or|nor)\s+|[、，]", tail, flags=re.I):
            phrase = re.sub(r"^(?:(?:does not|do not|anything about|a|an|the|any|its|to|for|of|prove|cover|verify|establish|address|treat)\s+)+", "",
                            part.strip(" \t:.-"), flags=re.I)
            words = set(tokens(phrase))-NOISE
            if 3 <= len(phrase) <= 120 and 2 <= len(words) <= 10 and not re.search(
                r"^(?:only|necessarily|meant|intended|claimed|asserted|provided|assumed|made|required|needed|"
                r"applicable|merely|it|so|which|this|that|as|how|when|modelled|argue|whether|assertion|"
                r"selected|specific|later .*revision)\b|\b(?:cannot|is|was|are|were|must|should|KB|would)\b|[()]",
                phrase, re.I):
                yield phrase, words, clause


def positive_terms(d):
    # A caveat or prior-art discussion in a different submission is not evidence
    # that its author has filled the gap.
    text = d["claim"] or d["body"]
    affirmative = []
    for clause in re.split(r"[;；。\n]+|(?<=[.?!])\s+", text):
        if POST.search(clause):
            continue
        if m := NEG.search(clause):
            clause = clause[:m.start()]
        affirmative.append(clause)
    return set(tokens(" ".join([d["title"], d["statement"], *affirmative]))) - NOISE


def run(pf, opts):
    docs, cov = load(pf, opts)
    pf.need(cov["credited"], "没有 credited 记录")
    repo = opts.repo or cov["meta"].get("repo", pf.REPO)
    groups, lookup = {}, defaultdict(set)
    for i, d in enumerate(docs):
        for t in positive_terms(d):
            lookup[t].add(i)
        if d["source"] == "credited":
            for gap, words, quote in fragments(d["limitations"]):
                cluster = groups.setdefault(frozenset(words), dict(gap=gap, sources={}))
                cluster["sources"][i] = dict(**link(d, repo), limitation=quote)
    ranked = []
    for words, group in groups.items():
        sources = group["sources"]
        idf = {t: 1 + log2((len(docs)+1)/(1+len(lookup[t]))) for t in words}
        total = sum(idf.values())
        hits = defaultdict(float)
        for t in sorted(words):
            for i in lookup[t]-sources.keys():
                hits[i] += idf[t]
        best = max(hits, key=lambda i: (hits[i], docs[i]["source"]=="credited", -i), default=None)
        ratio = hits[best]/total if best is not None else 0.
        match = dict(**link(docs[best],repo), overlap=round(ratio, 3)) if best is not None else None
        state = "candidate"
        if ratio >= .82:
            state = "possibly_covered" if docs[best]["source"] == "credited" else "open_pr"
        specificity = min(len(words), 4)/4
        support = min(log2(len(sources)+1)/3, 1.)
        # Reward repeated, concrete, low-overlap limitations. Penalize long fragments.
        explicit = any(STRONG.search(s["limitation"]) for s in sources.values())
        objective = bool(OBJECTIVE.search(group["gap"]))
        score = 42*(1-ratio) + 15*support + 13*specificity + 15*explicit + 15*objective - max(0,len(words)-5)*3
        ranked.append(dict(gap=group["gap"], score=round(max(0.,score), 2), state=state, nearest=match,
                           explicit=explicit, objective=objective, sources=list(sources.values()),
                           support=len(sources), keywords=sorted(words)))
    ranked.sort(key=lambda r:(-r["score"], r["gap"]))
    counts = {k:sum(g["state"]==k for g in ranked) for k in ("candidate","possibly_covered","open_pr")}
    shown = [g for g in ranked if opts.include_covered or g["state"] == "candidate"]
    return dict(status="OK" if cov["complete"] else "PARTIAL", coverage=cov, counts=counts,
                gaps=shown[:opts.top], scope="suggestions only; negative evidence does not prove novelty")
