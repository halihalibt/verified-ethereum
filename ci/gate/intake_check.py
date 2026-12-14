#!/usr/bin/env python3
"""Intake target hard check (FULL-LEAN.md draft intake, 2026-12-14).

Root theorem statement must trace, through local definitions, to a
declaration from a non-standard-library upstream module. Standalone
mathematics over self-made definitions fails. Imports must be non-empty
and include a non-std upstream module.

Usage: intake_check.py <bundle.json>
Exit 0 PASS, 1 FAIL.
"""
import json, re, sys

STD_ROOTS = {"Init","Lean","Std","Mathlib","Batteries","Aesop","Qq",
             "Plausible","ProofWidgets","ImportGraph","LeanSearchClient","Cli"}
# identifiers that never count as upstream references
STD_IDENTS = {
 "Nat","Int","Bool","Prop","Type","Sort","List","Array","Option","Except",
 "String","Char","UInt8","UInt16","UInt32","UInt64","USize","Float","Fin",
 "True","False","And","Or","Not","Iff","Eq","Exists","Subtype","Prod","Sum",
 "Unit","Empty","Decidable","Classical","fun","forall","exists","if","then",
 "else","match","with","let","have","show","by","rfl","simp","omega",
 "decide","ring","exact","intro","apply","True.intro","Nat.zero","Nat.succ",
 "List.length","List.map","List.filter","List.foldl","List.foldr","List.sum",
 "List.mem","List.Nodup","List.Perm","Option.some","Option.none",
 "Except.ok","Except.error","Bool.true","Bool.false","Fin.val","Fin.mk",
}
# Upstream libraries whose declaration namespaces do not start with the
# module root (verified in ethlib-src pinned sources): VCVio declares
# OracleSpec/OracleComp/coinSpec/unifSpec/probSpec at root, PolyFun
# extends PFunctor. A traced name with one of these roots counts only
# when the corresponding upstream module is actually imported.
UPSTREAM_NAME_ROOTS = {"VCVio": {"OracleSpec", "OracleComp", "coinSpec",
                                 "unifSpec", "probSpec"},
                       "PolyFun": {"PFunctor"}}
KEYWORDS = {"theorem","lemma","def","abbrev","structure","inductive","class",
 "instance","namespace","end","open","private","protected","noncomputable",
 "partial","mutual","where","deriving","extends","variable","section",
 "set_option","import","attribute","@[simp]","@[reducible]"}

def load_artifact(path):
    d = json.load(open(path))
    art = d.get("artifact", d)
    return art

def strip_comments(src):
    src = re.sub(r"/--.*?-/", " ", src, flags=re.S)
    src = re.sub(r"/-.*?-/", " ", src, flags=re.S)
    src = re.sub(r"--[^\n]*", " ", src)
    return src

def declarations(src):
    """name -> text of declaration (sig+body up to next top-level decl)."""
    pat = re.compile(
        r"(?m)^(?:private\s+|protected\s+|noncomputable\s+|partial\s+)*"
        r"(theorem|lemma|def|abbrev|structure|inductive|class|instance)\s+"
        r"([A-Za-z_][\w'.]*)")
    ms = list(pat.finditer(src))
    decls = {}
    for i, m in enumerate(ms):
        end = ms[i+1].start() if i+1 < len(ms) else len(src)
        decls[m.group(2).split(".")[-1]] = src[m.start():end]
        decls[m.group(2)] = src[m.start():end]
    return decls

def signature(text):
    """Declaration text up to proof/body assignment at top level."""
    # cut at ':= by' or ':=' that starts proof/value for theorem/lemma;
    # for defs keep body (definitions are part of trace).
    m = re.match(r"\s*(?:private\s+|protected\s+)*(theorem|lemma)\b", text)
    if m:
        idx = text.find(":=")
        return text[:idx] if idx >= 0 else text
    return text

def idents(text):
    return re.findall(r"[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*", text)

def main():
    if len(sys.argv) < 2:
        print("intake FAIL: no bundle"); return 1
    art = load_artifact(sys.argv[1])
    imports = art.get("imports") or []
    src = strip_comments(art.get("source") or "")
    theorem = art.get("theorem") or ""
    upstream_imports = [i for i in imports if i.split(".")[0] not in STD_ROOTS]
    if not imports:
        print("intake FAIL: imports empty; root statement cannot reach upstream declaration")
        return 1
    if not upstream_imports:
        print(f"intake FAIL: imports {imports} are standard-library only; no upstream target")
        return 1
    upstream_roots = {i.split(".")[0] for i in upstream_imports}
    # opened upstream namespaces bring unqualified upstream names into scope
    opens = re.findall(r"(?m)^open\s+([A-Za-z_][\w'. ]*)$", src)
    open_upstream = any(o.strip().split(".")[0] in upstream_roots
                        for line in opens for o in line.split())
    decls = declarations(src)
    root_name = theorem.split(".")[-1]
    if root_name not in decls and theorem not in decls:
        print(f"intake FAIL: root theorem {theorem!r} not found in source")
        return 1
    # trace: root signature + transitive local definitions referenced
    traced, seen, queue = [], set(), [root_name]
    while queue:
        name = queue.pop()
        if name in seen or name not in decls:
            continue
        seen.add(name)
        text = signature(decls[name]) if name == root_name else decls[name]
        traced.append(text)
        for tok in idents(text):
            base = tok.split(".")[-1]
            if base in decls and base not in seen:
                queue.append(base)
    traced_text = "\n".join(traced)
    local_names = set(decls)
    hits = []
    for tok in idents(traced_text):
        root = tok.split(".")[0]
        if root in upstream_roots or any(
                root in UPSTREAM_NAME_ROOTS.get(u, set())
                for u in upstream_roots):
            hits.append(tok)
        elif (open_upstream and tok not in STD_IDENTS and root not in STD_IDENTS
              and tok.split(".")[-1] not in local_names
              and tok not in KEYWORDS and root not in KEYWORDS
              and len(tok) > 2):
            # unqualified name plausibly brought in by `open <upstream>`
            hits.append(tok + " (via open)")
    if not hits:
        print("intake FAIL: root statement traces only to self-made/standard "
              f"definitions; upstream imports {upstream_imports} not reached")
        return 1
    print(f"intake PASS: upstream imports {upstream_imports}; "
          f"root reaches {sorted(set(hits))[:8]}")
    return 0

if __name__ == "__main__":
    sys.exit(main())
