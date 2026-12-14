#!/usr/bin/env python3
"""Lean 4.36 / PNP v7 local preflight and research diagnostics. Python 3.10+.

Only compile trusted Lean sources and Lake projects. This tool is not a
sandbox, a kernel audit or a submission client. No Python packages required.
Protocol reference: MuncleUscles/pnp.fun @ 2dd32dd45db9bf08dc7a6317624b3c3494e84800
(lean/full_lean/{bundle,export,audit_driver}.py and scripts/verify_full_lean.py).
"""
from __future__ import annotations

import argparse
from array import array
from collections import Counter, defaultdict, deque
from dataclasses import dataclass
from difflib import SequenceMatcher
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unicodedata
import urllib.error
import urllib.request

REPO = "MuncleUscles/pq-evm-blueprints"
LIMITS = {"canonical_bytes": 32768, "export_bytes": 384 * 1024**2, "nodes": 6000000}
SEEDS = """Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam
outParam Quot Quot.mk Quot.lift Quot.ind propext Classical.choice Quot.sound""".split()
HEX = re.compile(r"[a-f0-9]{64}")
IDENT = re.compile(r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*")


def need(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def enc(x):
    return json.dumps(x, ensure_ascii=True, sort_keys=True, separators=(",", ":"))


def unique(pairs):
    obj = {}
    for k, v in pairs:
        need(k not in obj, f"JSON 键重复 {k}")
        obj[k] = v
    return obj


def decode(data):
    return json.loads(data, object_pairs_hook=unique)


def read(path):
    return decode(Path(path).read_bytes())


def write(path, text):
    path.write_bytes(text.encode("utf-8"))


def display(name):
    if all(isinstance(s, str) and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", s) for s in name):
        return ".".join(name)
    return "Name" + enc(name)


# The outer submission is never hashed. For a nested object use the usual
# two-space UTF-8 JSON artifact, unless the exact original text was supplied.
def artifact_bytes(obj, raw=None, expect=None):
    wrap = obj if "artifact" in obj else {}
    art = wrap.get("artifact", obj)
    note = "file"
    original = raw if not wrap else None
    if isinstance(art, str):
        original, art, note = art.encode(), decode(art), "artifact-string"
    if "artifact_raw" in wrap:
        need(isinstance(wrap["artifact_raw"], str), "artifact_raw 应为 UTF-8 JSON 字符串")
        original, note = wrap["artifact_raw"].encode(), "artifact_raw"
        need(decode(original) == art, "artifact_raw 与 artifact 不一致")
    need(isinstance(art, dict), "需要 artifact 对象")
    submitted = wrap.get("submission", {})
    evidence = submitted.get("evidence", {}) if isinstance(submitted, dict) else {}
    pins = [x for x in (expect, wrap.get("bundle_hash"), wrap.get("artifact_hash"),
                        evidence.get("bundle_hash"), evidence.get("artifact_hash")) if x is not None]
    need(all(isinstance(x, str) and HEX.fullmatch(x) for x in pins) and len(set(pins)) <= 1,
         "bundle_hash / artifact_hash 无效或相互冲突")
    if original is None:
        pretty = json.dumps(art, ensure_ascii=False, indent=2)
        original, note = (pretty + "\n").encode(), "pretty-2-lf"
        if pins and sha(original) != pins[0]:
            # Recover other common encodings only when a trusted digest confirms them.
            candidates = [pretty, json.dumps(art, ensure_ascii=False, separators=(",", ":")),
                          json.dumps(art, ensure_ascii=False, sort_keys=True, separators=(",", ":")),
                          json.dumps(art, ensure_ascii=False)]
            for cand in candidates:
                for suffix in ("", "\n"):
                    b = (cand + suffix).encode()
                    if sha(b) == pins[0]:
                        original, note = b, "hash-matched"
    digest = sha(original)
    need(not pins or pins[0] == digest,
         f"artifact SHA-256 不符，实际 {digest}。请保留原文件字节或提供 artifact_raw")
    return art, digest, note


@dataclass
class Item:
    key: str
    digest: str
    theorem: str
    source: str
    imports: list
    pins: dict
    encoding: str
    legacy: bool = False

    @property
    def ns(self):
        return "B_" + self.digest

    @property
    def target(self):
        return self.ns + "." + self.theorem


def item(key, obj, raw=None, expected=None, legacy=False):
    art, digest, note = artifact_bytes(obj, raw, expected)
    theorem = art.get("theorem")
    src = art.get("source")
    imports = art.get("imports", [])
    need(art.get("version", 2) == 2, f"{key} 需要 v2 source artifact")
    need(isinstance(src, str) and src.strip() and "\0" not in src, f"{key} 缺少有效 source")
    need(isinstance(theorem, str) and IDENT.fullmatch(theorem) and not theorem.startswith("B_"),
         f"{key} 需要相对 theorem，如 MyNamespace.result")
    need(isinstance(imports, list) and all(isinstance(m, str) and IDENT.fullmatch(m) for m in imports),
         f"{key} imports 应为模块名数组")
    pins = {}
    for p in art.get("dependencies", art.get("deps", [])):
        need(isinstance(p, dict) and isinstance(p.get("id"), str)
             and re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.:-]{0,159}", p["id"])
             and isinstance(p.get("bundle_hash"), str) and HEX.fullmatch(p["bundle_hash"]),
             f"{key} 依赖必须提供 id 和 64 位小写 bundle_hash")
        need(p["id"] not in pins and p["bundle_hash"] not in pins.values(), f"{key} 重复依赖")
        pins[p["id"]] = p["bundle_hash"]
    return Item(key, digest, theorem, src, imports, dict(sorted(pins.items())), note, legacy)


def resolve(path, dep_paths):
    raw = path.read_bytes()
    obj = decode(raw)
    need(isinstance(obj, dict), "输入必须为 JSON 对象")
    # A bare submission can only point into its sibling research/artifacts directory.
    if "artifact" not in obj and "source" not in obj and "evidence" in obj:
        rel = obj["evidence"].get("artifact_path", "")
        need(re.fullmatch(r"research/artifacts/[a-zA-Z0-9_-]+\.json", rel)
             and path.parent.name == "submissions" and path.parent.parent.name == "research",
             "请传入 {submission,artifact}、原始 artifact 或 research/submissions/*.json")
        nested = (path.parent.parent / "artifacts" / Path(rel).name).read_bytes().decode()
        obj = {"submission": obj, "artifact": nested}
    root = item("@root", obj, raw)
    items = {root.key: root}
    pool, files, ids = {}, {}, {}

    def register(value, fallback=None, base=None):
        need(isinstance(value, dict), "依赖清单条目必须为对象")
        key = value.get("id", fallback)
        legacy = False
        if "path" in value and "source" not in value and "artifact" not in value:
            need(base is not None, "含 path 的依赖需用 --deps 指定本地 manifest")
            blob = (base / value["path"]).read_bytes()
            pin = value["bundle_hash"]
            need(sha(blob) == pin and value.get("artifact_hash", pin) == pin,
                 f"manifest 依赖 {key} 哈希不符")
            legacy = value.get("legacy_disclosure") is True
            value = {"artifact": blob.decode(), "bundle_hash": pin}
        elif "source" in value and "id" in value:
            value = {"artifact": {k: v for k, v in value.items() if k not in
                                  ("id", "bundle_hash", "artifact_hash")},
                     "bundle_hash": value.get("bundle_hash")}
        if isinstance(key, str) and HEX.fullmatch(key):
            if "artifact" not in value:
                value = {"artifact": value, "bundle_hash": key}
            else:
                need(value.get("bundle_hash", key) == key, "deps 映射键和 bundle_hash 不符")
                value = dict(value, bundle_hash=key)
            key = None
        if "artifact" not in value and "source" not in value:
            return
        _, h, _ = artifact_bytes(value)
        if key is not None:
            need(key not in ids or ids[key] == h, f"依赖 ID 冲突 {key}")
            ids[key] = h
        pool[h] = (value, key, legacy)

    def add_group(group, base=None):
        if isinstance(group, list):
            for v in group:
                register(v, base=base)
        elif isinstance(group, dict):
            for k, v in group.items():
                register(v, k, base)
        else:
            raise ValueError("deps 必须是数组或映射")

    if root.pins:
        if "artifact" in obj:
            add_group(obj.get("deps", obj.get("dependencies", [])))
        if path.parent.name in ("submissions", "artifacts") and path.parent.parent.name == "research":
            sibling = path.parent.parent / "artifacts"
            if sibling.is_dir():
                dep_paths = [*dep_paths, sibling]
        for dirname in dep_paths:
            d = Path(dirname).expanduser().resolve()
            if d.is_dir():
                for f in sorted(d.glob("*.json")):
                    if f.is_file():
                        files[sha(f.read_bytes())] = f
            else:
                val = read(d)
                if isinstance(val, dict) and "source" in val:
                    files[sha(d.read_bytes())] = d
                elif isinstance(val, dict) and "artifact" in val:
                    register(val)
                else:
                    add_group(val.get("artifacts", val) if isinstance(val, dict) else val, d.parent)
    done, active, hashes = [], set(), {root.digest: root.key}

    def visit(cur):
        active.add(cur.key)
        need(len(active) <= 64, "依赖层数异常")
        for k, h in cur.pins.items():
            need(k not in active, f"循环依赖 {k}")
            need(k not in ids or ids[k] == h, f"依赖 {k} 的 bundle_hash 与清单不符")
            need(h not in hashes or hashes[h] == k, f"多个 ID 指向相同 artifact 或自引用 {k}")
            if k in items:
                need(items[k].digest == h, f"不同父项指定了不同哈希 {k}")
                continue
            if h in pool:
                value, supplied_id, legacy = pool[h]
                need(supplied_id in (None, k), f"依赖 ID 不符 {k}")
                dep = item(k, value, expected=h, legacy=legacy)
            elif h in files:
                blob = files[h].read_bytes()
                dep = item(k, decode(blob), blob, h)
            else:
                raise ValueError(f"缺失或哈希不符 {k} SHA-256={h}，请提供 --deps 原始 artifact 目录或 manifest")
            items[k], hashes[h] = dep, k
            visit(dep)
            done.append(k)
        active.remove(cur.key)
    visit(root)
    return items, done


def plan(items, order):
    """Build the v7 module plan, including shared ancestors and overlapping closures."""
    before, maximal = {}, {}
    for k in order + ["@root"]:
        direct = list(items[k].pins)
        seq = []
        for dep in direct:
            seq.extend(before[dep] + [dep])
        before[k] = list(dict.fromkeys(seq))
        maximal[k] = [d for d in direct if not any(d in before[t] for t in direct)]
    modules, hosts = {}, {}

    def build(k):
        if k in modules:
            return modules[k]
        name = "Candidate" if k == "@root" else f"Dep_{order.index(k)}"
        use = []
        if not items[k].legacy and len(maximal[k]) > 1:
            for d in maximal[k]:
                build(d)
            seen, used, todo = set(), set(), list(maximal[k])
            while todo:
                d = todo.pop()
                if d in seen:
                    continue
                seen.add(d)
                _, local, deps = modules[d]
                if used.intersection(local):
                    break
                used.update(local)
                todo.extend(deps)
            else:
                use = maximal[k]
        modules[k] = (name, [k] if use else before[k] + [k], use)
        return modules[k]

    build("@root")
    for d in maximal["@root"]:
        build(d)
    for k in order:
        if k in modules:
            for d in modules[k][1]:
                hosts.setdefault(d, modules[k][0])
    hosts["@root"] = "Candidate"
    return before, modules, hosts


def source(items, group, module, modules):
    _, local, deps = module
    imports = sorted({m for k in group for m in items[k].imports})
    chunks = ["import Init\n"] + [f"import {m}\n" for m in imports]
    chunks += [f"import {modules[k][0]}\n" for k in deps]
    for k in local:
        a = items[k]
        chunks.append(f"\nnamespace {a.ns}\n{a.source}\nend {a.ns}\n")
    return "".join(chunks)


# Node identities are structural tuples of child IDs. The verifier uses SHA-256
# keys for the same equivalence relation. No digest, name or row is itself a node.
def children(n):
    tag = n[0]
    if tag == "const":
        return n[2]
    if tag == "proj":
        return (n[3],)
    if tag == "letE":
        return n[1:4]
    if tag in ("app", "lam", "forallE", "max", "imax", "succ", "sort"):
        return n[1:]
    return ()


class Graph:
    def __init__(self):
        self.nodes = [("zero",)]
        self.decls = {}
        self.blocks = []
        self.rows = 0

    def load(self, path):
        expr, levels = array("I"), array("I", [0])
        names, intern = [()], {("zero",): 0}
        first_node, pending, file_hash = 1, 0, hashlib.sha256()
        with path.open("rb") as stream:
            meta_line = stream.readline()
            file_hash.update(meta_line)
            meta = json.loads(meta_line)["meta"]
            need(meta["format"]["version"] == "3.1.0" and meta["lean"]["version"] == "4.36.0",
                 "需要 Lean 4.36.0 NDJSON 3.1.0")
            self.header = len(meta_line)
            for line in stream:
                file_hash.update(line)
                self.rows += 1
                pending += len(line)
                row = json.loads(line)
                if "in" in row:
                    need(row.pop("in") == len(names), "name 索引不连续")
                    tag, val = row.popitem()
                    need(tag in ("str", "num"), "未知 name 记录")
                    names.append(names[val["pre"]] + (val["str" if tag == "str" else "i"],))
                    continue
                if "ie" in row or "il" in row:
                    if "ie" in row:
                        table, idx = expr, row.pop("ie")
                    else:
                        table, idx = levels, row.pop("il")
                    need(idx == len(table) and len(row) == 1, "非法或不连续的表达式/层级索引")
                    tag, v = row.popitem()
                    if tag == "app":
                        n = ("app", expr[v["fn"]], expr[v["arg"]])
                    elif tag in ("lam", "forallE"):
                        # Binder names and binderInfo do not affect structural equality.
                        n = (tag, expr[v["type"]], expr[v["body"]])
                    elif tag == "const":
                        n = ("const", names[v["name"]], tuple(levels[i] for i in v["us"]))
                    elif tag == "proj":
                        n = ("proj", names[v["typeName"]], v["idx"], expr[v["struct"]])
                    elif tag == "letE":
                        n = ("letE", expr[v["type"]], expr[v["value"]], expr[v["body"]], v["nondep"])
                    elif tag in ("natVal", "strVal", "bvar"):
                        n = (sys.intern(tag), v)
                    elif tag in ("sort", "succ"):
                        n = (sys.intern(tag), levels[v])
                    elif tag in ("max", "imax"):
                        n = (sys.intern(tag), levels[v[0]], levels[v[1]])
                    elif tag == "param":
                        n = ("param", names[v])
                    elif tag == "mdata":
                        table.append(expr[v["expr"]])
                        continue
                    else:
                        raise ValueError(f"未知节点 {tag}")
                    key = intern.setdefault(n, len(self.nodes))
                    if key == len(self.nodes):
                        self.nodes.append(n)
                    table.append(key)
                    continue
                need(len(row) == 1, "未知声明记录")
                tag, val = row.popitem()
                if tag == "inductive":
                    group = [(kind, d) for field, kind in
                             (("types", "induct"), ("ctors", "ctor"), ("recs", "rec")) for d in val[field]]
                else:
                    group = [(tag, val)]
                group_names = []
                for kind, decl in group:
                    if kind == "quot":
                        decl["quot_kind"] = decl.pop("kind")
                    decl["kind"] = kind
                    for field in ("name", "induct"):
                        if field in decl:
                            decl[field] = names[decl[field]]
                    for field in ("levelParams", "ctors", "all"):
                        if field in decl:
                            decl[field] = [names[i] for i in decl[field]]
                    for field in ("type", "value"):
                        if field in decl:
                            decl[field] = expr[decl[field]]
                    for rule in decl.get("rules", []):
                        rule["ctor"], rule["rhs"] = names[rule["ctor"]], expr[rule["rhs"]]
                    name = decl["name"]
                    need(name not in self.decls, "重复声明")
                    self.decls[name] = decl
                    group_names.append(name)
                # leanexport dumps dependencies before the records for a declaration.
                # Treat one inductive family as one block, charging new rows just once.
                self.blocks.append((group_names, pending, len(self.nodes) - first_node))
                first_node, pending = len(self.nodes), 0
        need(self.decls and not pending, "导出被截断或为空")
        self.export_hash = file_hash.hexdigest()
        self.size = path.stat().st_size
        need(self.header + sum(b for _, b, _ in self.blocks) == self.size, "导出大小在读取时发生变化")
        need(1 + sum(n for _, _, n in self.blocks) == len(self.nodes), "节点归因校验失败")
        return self

    def refs(self, d):
        refs = set()
        work = [d["type"]]
        if "value" in d:
            work.append(d["value"])
        if d["kind"] == "induct":
            refs.update(d["ctors"])
            refs.update(d["all"])
        elif d["kind"] == "ctor":
            refs.add(d["induct"])
        elif d["kind"] == "rec":
            refs.update(d["all"])
            for rule in d["rules"]:
                refs.add(rule["ctor"])
                work.append(rule["rhs"])
        seen = set()
        while work:
            key = work.pop()
            if key in seen:
                continue
            seen.add(key)
            n = self.nodes[key]
            if n[0] in ("const", "proj"):
                refs.add(n[1])
            work.extend(children(n))
        return refs


TAGS = {"app": "app", "lam": "lambda", "forallE": "forall", "letE": "let",
        "sort": "Sort", "succ": "succ", "max": "max", "imax": "imax"}


class Renderer:
    """Canonical bytes by DAG dynamic programming, even beyond 32 KiB.

    All non-ASCII names/literals use ASCII JSON escapes. Count every use of
    a shared term when rendering, and count each distinct semantic definition once.
    """
    def __init__(self, graph, target, trusted):
        self.g = graph
        self.target, self.trusted = target, trusted
        self.pending, self.disclosed = set(), set()
        self.parts, self.weights = [], []
        self.size = 0
        self.text = None
        self.split = []

    def name(self, n):
        return ("SELF",) + n[1:] if n and n[0] == self.target[0] else n

    def template(self, n, params):
        kind = n[0]
        if kind == "zero":
            return ("0",)
        if kind == "param":
            return ("u" + str(params.index(n[1])),)
        if kind == "bvar":
            return ("#" + str(n[1]),)
        if kind in ("natVal", "strVal"):
            return (n[1] if kind == "natVal" else enc(n[1]),)
        if kind in ("const", "proj"):
            if n[1] not in self.trusted:
                self.pending.add(n[1])
            name = display(self.name(n[1]))
            if kind == "proj":
                return (f"(proj {name} {n[2]} ", n[3], ")")
            if not n[2]:
                return (name,)
            return (name + ".{", *join_keys(n[2], ","), "}")
        return ("(" + TAGS[kind] + " ", *join_keys(children(n), " "), ")")

    def literal(self, s):
        self.size += len(s.encode("utf-8"))
        if self.size <= LIMITS["canonical_bytes"]:
            self.parts.append(s)

    def expression(self, key, params, top=False):
        # No recursion on deep let chains, no materialization of enormous strings.
        lens, specs = {}, {}
        stack = [(key, False)]
        while stack:
            i, finish = stack.pop()
            if i in lens:
                continue
            if finish:
                lens[i] = sum(len(p.encode("utf-8")) if isinstance(p, str) else lens[p] for p in specs[i])
            else:
                specs[i] = self.template(self.g.nodes[i], params)
                stack.append((i, True))
                stack.extend((p, False) for p in specs[i] if isinstance(p, int) and p not in lens)
        self.size += lens[key]
        if self.size <= LIMITS["canonical_bytes"]:
            todo = [key]
            while todo:
                p = todo.pop()
                if isinstance(p, str):
                    self.parts.append(p)
                else:
                    todo.extend(reversed(specs[p]))
        if top:
            # Identify large conjuncts under universally quantified hypotheses.
            ns = self.g.nodes
            root = key
            while ns[root][0] == "forallE":
                root = ns[root][2]
            queue = [root]
            while queue:
                i = queue.pop()
                node = ns[i]
                if node[0] == "app" and ns[node[1]][0] == "app":
                    left = ns[node[1]]
                    head = ns[left[1]]
                    if head[0] == "const" and head[1] == ("And",):
                        queue.extend([node[2], left[2]])
                        continue
                self.split.append({"conjunct": len(self.split) + 1, "bytes": lens[i]})
            if len(self.split) == 1:
                self.split.clear()

    def run(self):
        root = self.g.decls[self.target]
        need(root["kind"] == "thm", "指定的 theorem 并非定理")
        self.literal("theorem : ")
        self.expression(root["type"], root["levelParams"], True)
        self.weights.append((self.target, self.size, "statement"))
        while self.pending - self.disclosed:
            name = min(self.pending - self.disclosed, key=lambda n: enc(self.name(n)))
            self.disclosed.add(name)
            need(name in self.g.decls, f"缺少语义定义 {display(name)}")
            d = self.g.decls[name]
            kind, params, start = d["kind"], d["levelParams"], self.size
            need(kind not in ("axiom", "quot"), "命题含有未受信任的公理或原语")
            self.literal("\n" + kind + " " + display(self.name(name)) + " : ")
            self.expression(d["type"], params)
            if kind != "thm" and "value" in d:
                self.literal(" := ")
                self.expression(d["value"], params)
            if kind in ("induct", "ctor", "rec"):
                self.pending.update(self.g.refs(d) - self.trusted)
                other = {k: v for k, v in d.items() if k not in ("name", "type", "levelParams", "rules")}
                for k in ("ctors", "all"):
                    if k in other:
                        other[k] = [self.name(n) for n in other[k]]
                if "induct" in other:
                    other["induct"] = self.name(other["induct"])
                for rule in d.get("rules", []):
                    self.literal("\nrule " + display(self.name(rule["ctor"])) + " := ")
                    self.expression(rule["rhs"], params)
                self.literal(" [" + enc(other) + "]")
            self.weights.append((name, self.size - start, kind))
        self.disclosed.add(self.target)
        if self.size <= LIMITS["canonical_bytes"]:
            self.text = "".join(self.parts)
            need(len(self.text.encode()) == self.size, "canonical 长度校验失败")
        return self


def join_keys(keys, delimiter):
    for i, k in enumerate(keys):
        if i:
            yield delimiter
        yield k


ORIGIN_LEAN = r"""import Lean
open Lean

-- Preserve numeric components and quoted identifiers, including private names.
def decodeName (parts : Json) : IO Name := do
  let mut n := Name.anonymous
  for p in (← IO.ofExcept parts.getArr?) do
    match p with
    | .str s => n := .str n s
    | _ => n := .num n (← IO.ofExcept p.getNat?)
  return n

unsafe def main (args : List String) : IO Unit := do
  let [request, reply] := args | throw <| IO.userError "Expected request and reply files"
  let req ← IO.ofExcept <| Json.parse (← IO.FS.readFile request)
  let mods ← IO.ofExcept <| req.getObjValAs? (Array String) "imports"
  let names ← IO.ofExcept <| req.getObjValAs? (Array Json) "names"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let imports := mods.map fun s => {module := s.toName : Import}
  let base ← importModules (loadExts := true) imports {}
  let mut env := base.setMainModule `Candidate
  let mut owners : Array String := #[]
  for raw in names do
    let n ← decodeName raw
    if (env.find? n).isNone && isReservedName env n then
      let mut p := n.getPrefix
      let mut ok := false
      while !p.isAnonymous do
        if (base.find? p).isSome then
          env ← env.enableRealizationsForConst {} p
          ok := true
        p := p.getPrefix
      if ok then
        try
          let (_, s) ← (executeReservedNameAction n).run
            {fileName := "<origins>", fileMap := default, maxHeartbeats := 20000000}
            {env} |>.toIO fun _ => IO.userError "reserved name"
          env := s.env
        catch _ => pure ()
    match env.getModuleIdxFor? n with
    | some i => owners := owners.push (env.header.moduleNames[i.toNat]!).toString
    | none => owners := owners.push (if (env.find? n).isSome then "<realized>" else "")
  let mut graph : Array (String × Array String) := #[]
  for m in base.header.moduleNames, info in base.header.moduleData do
    graph := graph.push (m.toString, info.imports.map fun i => i.module.toString)
  IO.FS.writeFile reply (Json.mkObj [("owners", toJson owners), ("imports", toJson graph)]).compress
"""

def parents(starts, neighbors):
    prev = dict.fromkeys(starts)
    q = deque(prev)
    while q:
        name = q.popleft()
        for dep in neighbors(name):
            if dep not in prev:
                prev[dep] = name
                q.append(dep)
    return prev


def chain(prev, name):
    out = []
    while name is not None and name in prev:
        out.append(name)
        name = prev[name]
    return out[::-1]


def diagnose(g, render, owners, imports, mod_edges, items, stage, targets, top):
    seeds = [tuple(t.split(".")) for t in targets]
    # Find actual reference paths. Prefer the requested theorem's closure.
    def following(n):
        return sorted((x for x in g.refs(g.decls[n]) if x in g.decls), key=enc)

    refs = parents([render.target], following)
    rest = [x for x in seeds if x not in refs]
    if rest:
        other = parents(rest, lambda n: () if n in refs else following(n))
        for key, p in other.items():
            refs.setdefault(key, p)
    modules = parents(imports, lambda m: mod_edges.get(m, []))
    by_ns = {a.ns: k for k, a in items.items()}
    # The namespace and the components that form a private name are both significant.
    def key_of(n):
        return by_ns.get(n[3] if n[:3] == ("_private", "Candidate", 0) and len(n) > 3 else n[0])

    def short(n):
        k = key_of(n)
        if k is None:
            if n and n[0] == "_private" and 0 in n:
                return "private " + ".".join(map(str, n[n.index(0)+1:]))
            return ".".join(map(str, n))
        private = n[0] == "_private"
        suffix = display(n[4:] if private else n[1:])
        return ("" if k == stage else "[" + k + "] ") + ("private " if private else "") + suffix

    local, imported, dep = [], [], []
    grouped = defaultdict(lambda: [0, 0, 0])
    decl_lines = {}
    # Hints only. Source matching never enters the three measured values.
    if stage in items:
        for line, s in enumerate(items[stage].source.splitlines(), 1):
            match = re.match(r"^\s*(?:@\[[^]]*\]\s*)?(?:(?:private|protected|noncomputable|local)\s+)*"
                             r"(?:theorem|lemma|def|abbrev|structure|inductive|opaque)\s+([\w'.]+)", s)
            if match:
                decl_lines.setdefault(match.group(1).split(".")[-1], []).append(line)
    totals = defaultdict(lambda: [0, 0])
    direct = {m: [0, 0] for m in imports}
    for names, b, count in g.blocks:
        n = names[0]
        owner = owners[n]
        if owner:
            ranked = imported
            agg = totals[owner]
            agg[0] += b
            agg[1] += count
        else:
            ranked = dep if key_of(n) not in (None, stage) else local
            if ranked is local:
                for j in range(len(n)-1, 0, -1):
                    if n[j] in decl_lines and len(decl_lines[n[j]]) == 1:
                        weight = grouped[(n[:j+1], decl_lines[n[j]][0])]
                        weight[0] += b
                        weight[1] += count
                        weight[2] += 1
                        break
        ranked.append((b, count, n, names))
    module_rows, hottest = [], {}
    for owner, (b, count) in totals.items():
        route = chain(modules, owner)
        if route:
            direct[route[0]][0] += b
            direct[route[0]][1] += count
            if b > hottest.get(route[0], (0,))[0]:
                hottest[route[0]] = (b, route)
        module_rows.append((b, count, owner, route))

    def rank(rows, axis, is_module=False):
        result = []
        for b, count, n, extra in sorted(rows, key=lambda r: (-r[axis], -r[1-axis]))[:top]:
            entry = {"bytes": b, "nodes": count}
            if is_module:
                entry.update(module=n, import_chain=extra)
            else:
                reachable = next((x for x in extra if x in refs), n)
                entry.update(name=short(n), kind=g.decls[n]["kind"], module=owners[n] or None,
                             block_declarations=len(extra),
                             reference_chain=[short(x) for x in chain(refs, reachable)])
            result.append(entry)
        return result
    def source_rank(axis):
        return [{"name": short(n), "line": line, "bytes": b, "nodes": count, "blocks": blocks}
                for (n, line), (b, count, blocks) in
                sorted(grouped.items(), key=lambda p: -p[1][axis])[:top]]

    breakdown = [{"name": short(n), "bytes": v, "kind": kind}
                 for n, v, kind in sorted(render.weights, key=lambda row: -row[1])]
    return {
        "canonical": breakdown[:top],
        "large_conjuncts": sorted(render.split, key=lambda x: -x["bytes"])[:top],
        "source_by_bytes": source_rank(0), "source_by_nodes": source_rank(1),
        "direct_imports": [{"module": m, "bytes": b, "nodes": n,
                            "largest_module_chain": hottest.get(m, (0, []))[1]}
                           for m, (b, n) in direct.items()],
        "by_bytes": {k: rank(r, 0, k == "modules") for k, r in
                     (("local", local), ("dependency", dep), ("imported", imported), ("modules", module_rows))},
        "by_nodes": {k: rank(r, 1, k == "modules") for k, r in
                     (("local", local), ("dependency", dep), ("imported", imported), ("modules", module_rows))},
        "unassigned": {"bytes": g.header, "nodes": 1}
    }


class Lake:
    def __init__(self, opts, work):
        self.cwd = Path(opts.project).expanduser().resolve()
        need(self.cwd.is_dir(), f"找不到 Lake 工程 {self.cwd}")
        self.work = work
        self.timeout = opts.timeout
        self.lake = shutil.which("lake")
        need(self.lake, "找不到 lake，请配置 Lean 4.36.0 / elan 的 PATH")
        self.version = self.run(["lean", "--version"]).strip()
        need(re.search(r"\bversion 4\.36\.0(?:,|\s|\))", self.version),
             "目标版本是 Lean 4.36.0，当前为 " + self.version)
        prefix = Path(self.run(["lean", "--print-prefix"]).strip())
        shipped = prefix / "bin" / ("leanexport.exe" if os.name == "nt" else "leanexport")
        self.exporter = str(shipped) if shipped.is_file() else "leanexport"
        self.warnings = []
        write(work / "Origins.lean", ORIGIN_LEAN)

    def run(self, args, output=None, with_modules=False):
        env = os.environ.copy()
        for key in ("GITHUB_TOKEN", "GH_TOKEN"):
            env.pop(key, None)
        if with_modules:
            env["LEAN_PATH"] = os.pathsep.join(filter(None, (str(self.work), env.get("LEAN_PATH"))))
        cmd = [self.lake, "env", *map(str, args)]
        proc = subprocess.run(cmd, env=env, cwd=self.cwd, stdin=subprocess.DEVNULL,
                              stdout=output if output is not None else subprocess.PIPE,
                              stderr=subprocess.PIPE, timeout=self.timeout, check=False)
        msg = (proc.stderr or b"").decode("utf-8", "replace")
        s = (proc.stdout or b"").decode("utf-8", "replace")
        if "PANIC" in msg:
            raise ValueError(f"{Path(args[0]).name} 执行异常\n" + msg.split("backtrace:")[0][-2400:])
        if proc.returncode:
            raise ValueError(f"lake env {Path(args[0]).name} 退出码 {proc.returncode}\n" +
                             (msg + "\n" + s)[-5000:])
        if hasattr(self, "warnings") and (msg.strip() or s.strip()):
            warning = (msg + s).strip()[-1800:]
            if warning not in self.warnings:
                self.warnings.append(warning)
        return s

    def compile(self, name, text):
        folder = self.work / name
        folder.mkdir()
        src = folder / "Candidate.lean"
        write(src, text)
        self.run(["lean", "--root=" + str(folder), "--trust=0", "-DmaxHeartbeats=2000000",
                  "-o", self.work / (name + ".olean"), src], with_modules=True)

    def export(self, module, targets, path):
        with path.open("wb") as stream:
            self.run([self.exporter, module, "--", *targets], output=stream, with_modules=True)

    def origins(self, graph, imports):
        q, r = self.work / "origins-input.json", self.work / "origins-output.json"
        write(q, enc({"names": list(graph.decls), "imports": imports}))
        r.unlink(missing_ok=True)
        self.run(["lean", "--run", self.work / "Origins.lean", q, r])
        data = read(r)
        need(len(data["owners"]) == len(graph.decls), "无法确定声明所属模块")
        return dict(zip(graph.decls, data["owners"])), dict(data["imports"])


def metric(value, limit):
    return {"value": value, "limit": limit, "remaining": limit - value,
            "status": "PASS" if value <= limit else "FAIL"}


def measure(opts, runner, items, k, before, order, host, disclosures, imports):
    a = items[k]
    root = k == "@root"
    label = "candidate" if root else f"dependency-{order.index(k)}"
    path = runner.work / (label + ".ndjson")
    targets = [items[t].target for t in order if t in before[k]] + [a.target] + SEEDS
    runner.export(host, targets, path)
    g = Graph().load(path)
    for t in targets:
        need(tuple(t.split(".")) in g.decls, f"导出缺少目标 {t}")
    owners, edges = runner.origins(g, imports)
    trusted = {n for n, owner in owners.items() if owner}
    if getattr(opts, "reject_sorry", False):
        need(("sorryAx",) not in g.decls, "导出含 sorryAx")
    if hasattr(opts, "namespace_findings"):
        allowed = {a.ns, *(items[d].ns for d in before[k])}
        for name in g.decls:
            local = name[3:] if name[:3] == ("_private", "Candidate", 0) else name
            if name not in trusted and not (len(local) >= 2 and local[0] in allowed):
                opts.namespace_findings.append(dict(artifact=k, rule="outside-export-namespace", match=display(name)))
    for t in before[k]:
        trusted.update(disclosures[t])
    render = Renderer(g, tuple(a.target.split(".")), trusted).run()
    disclosures[k] = set(g.decls) if a.legacy else render.disclosed
    values = dict(canonical_bytes=render.size, export_bytes=g.size, nodes=len(g.nodes))
    metrics = {name: metric(v, opts.limits[name]) for name, v in values.items()}
    result = {
        "id": k, "theorem": a.target, "module": host, "bundle_hash": a.digest,
        "artifact_encoding": a.encoding, "export_sha256": g.export_hash,
        "canonical_sha256": sha(render.text.encode()) if render.text is not None else None,
        "declarations": len(g.decls), "ndjson_lines": g.rows + 1,
        "metrics": metrics,
        "status": "PASS" if all(m["status"] == "PASS" for m in metrics.values()) else "FAIL",
    }
    if opts.keep:
        write(runner.work / (label + ".targets.json"), enc(targets))
        if render.text is not None:
            write(runner.work / (label + ".canonical.txt"), render.text)
    if opts.explain or result["status"] == "FAIL":
        result["diagnostics"] = diagnose(g, render, owners, imports, edges, items, k, targets, opts.top)
    if not opts.keep:
        path.unlink()
    return result


def check(opts, work):
    items, order = resolve(Path(opts.bundle).expanduser().resolve(), opts.deps)
    before, modules, hosts = plan(items, order)
    runner = Lake(opts, work)
    imports = ["Init"] + sorted({m for a in items.values() for m in a.imports})
    results, disclosures = [], {}
    for k in order + ["@root"]:
        if k in modules:
            mod = modules[k]
            runner.compile(mod[0], source(items, before[k] + [k], mod, modules))
    for k in order + ["@root"]:
        results.append(measure(opts, runner, items, k, before, order, hosts[k], disclosures, imports))
    passed = all(r["status"] == "PASS" for r in results)
    out = {"status": "PASS" if passed else "FAIL", "lean": runner.version,
           "custom_limits": opts.limits != LIMITS, "imports": imports,
           "assembly": "modular" if modules["@root"][2] else "monolithic",
           "candidate": results[-1], "dependencies": results[:-1],
           "warnings": runner.warnings, "scope": "v7 candidate and dependency size gates only"}
    if opts.keep:
        write(work / "report.json", json.dumps(out, indent=2, ensure_ascii=False) + "\n")
    return out


# Collision search is read-only and independent of the Lean installation.
def download(url, token=False):
    headers = {"User-Agent": "lean-preflight/1", "Accept": "application/vnd.github+json"}
    key = os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN")
    if token and key:
        headers["Authorization"] = "Bearer " + key
    request = urllib.request.Request(url, headers=headers)
    try:
        with urllib.request.urlopen(request, timeout=60) as resp:
            return json.load(resp), resp.headers.get("Link", "")
    except urllib.error.HTTPError as e:
        raise ValueError(f"GitHub HTTP {e.code}，{url}。可改用 --index 和 --prs 本地快照") from None


def online_prs(repo):
    page, seen = 1, {}
    while True:
        url = f"https://api.github.com/repos/{repo}/pulls?state=open&per_page=100&page={page}"
        batch, link = download(url, True)
        need(isinstance(batch, list), "GitHub pulls 响应异常")
        last = len(seen)
        for pr in batch:
            seen[pr["number"]] = {"number": pr["number"], "title": pr["title"], "state": pr["state"]}
        if 'rel="next"' not in link and (link or len(batch) < 100):
            break
        need(len(seen) != last, "PR 分页异常，无法验证完整性")
        page += 1
    return list(seen.values())


def titles(data, source, repo):
    guaranteed = False
    if isinstance(data, dict):
        if source == "credited":
            if "entries" in data:
                data = data["entries"]
            elif "credited" in data:
                data, guaranteed = data["credited"], True
            else:
                raise ValueError("index.json 缺少 entries 或 credited")
        else:
            need(not data.get("incomplete_results"), "PR 快照标明结果不完整")
            total = data.get("total_count")
            data = data.get("items", data.get("pulls", data.get("prs")))
            if total is not None and isinstance(data, list):
                need(int(total) <= len(data), "PR 快照缺页，请提供完整的开放 PR 标题数组")
    need(isinstance(data, list), f"{source} 数据应为数组")
    result = []
    for x in data:
        need(isinstance(x, dict), "标题快照应包含对象数组")
        if source == "credited":
            if not guaranteed:
                need("status" in x, "evidence 条目缺少 status，无法区分 credited")
            if str(x.get("status", "credited")).lower() != "credited":
                continue
            number = x.get("pr", x.get("number"))
        else:
            if str(x.get("state", "open")).lower() != "open" or x.get("merged_at") or x.get("closed_at"):
                continue
            number = x.get("number", x.get("pr"))
        title = x.get("title")
        need(isinstance(title, str) and title.strip(), f"{source} 条目缺少 title")
        url = f"https://github.com/{repo}/pull/{number}" if str(number).isdigit() else None
        result.append({"source": source, "id": x.get("id") if source == "credited" else None,
                       "pr": number, "title": title, "url": url})
    return result


STOP = set("a an of the to from for in over by on or with and is at via as into 的 与 和".split())


def words(text):
    text = unicodedata.normalize("NFKC", text)
    text = re.sub(r"([a-z0-9])([A-Z])", r"\1 \2", text).casefold()
    text = re.sub(r"\b(eip|erc|bip|rfc)[\s_#-]*(\d+)\b", r"\1\2", text)
    text = re.sub(r"\b(base|blob|gas)[\s_-]*(fee|limit)s?\b", r"\1\2", text)
    text = re.sub(r"\b(peer|lean)[\s_-]*(das|da|vm|lib)\b", r"\1\2", text)
    text = re.sub(r"\beth[\s_-]*lib\b", "ethlib", text)
    return list(dict.fromkeys(t for t in re.findall(r"[^\W_]+", text) if t not in STOP))


def similarity(q, corpus, weights):
    hit, close = [], []
    for t in q:
        if t in corpus or (re.search(r"[\u3400-\u9fff]", t) and any(t in w for w in corpus)):
            hit.append(t)
        elif t.isdigit() and any(w in {"eip" + t, "erc" + t, "rfc" + t} for w in corpus):
            hit.append(t)
        elif len(t) >= 5 and t.isalpha():
            near = [(SequenceMatcher(None, t, w).ratio(), w) for w in corpus
                    if w.isalpha() and len(w) >= 4 and abs(len(w) - len(t)) <= 3]
            if near and max(near)[0] >= 0.84:
                close.append(t + "~" + max(near)[1])
    if not (hit or close):
        return None
    matched = sum(weights[t] for t in hit) + 0.65 * sum(weights[m.split("~")[0]] for m in close)
    precision = (len(hit) + 0.65 * len(close)) / max(1, len(corpus))
    score = round(100 * (0.85 * matched / sum(weights.values()) + 0.15 * min(1, precision)), 2)
    return {"category": "same" if len(hit) == len(q) else "near",
            "score": score, "matched": hit, "similar": close}


def collide(opts):
    repo = opts.repo
    need(re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repo)
         and not set(repo.split("/")) & {".", ".."}, "repo 必须为 owner/repo")
    q = words(" ".join(opts.keywords))
    need(q, "请输入有效关键词")
    if opts.index:
        index = read(opts.index)
    else:
        index, _ = download(f"https://raw.githubusercontent.com/{repo}/evidence/index.json")
    credited = titles(index, "credited", repo)
    prs = read(opts.prs) if opts.prs else online_prs(repo)
    opened = titles(prs, "open", repo)
    if opts.snapshot:
        dest = Path(opts.snapshot)
        dest.mkdir(parents=True, exist_ok=False)
        write(dest / "index.json", enc({"entries": [dict(status="credited", id=r["id"],
             pr=r["pr"], title=r["title"]) for r in credited]}))
        write(dest / "open-prs.json", enc([dict(state="open", number=r["pr"], title=r["title"]) for r in opened]))
    groups = {"same": [], "near": []}
    entries = credited + opened
    tokens = [words(e["title"]) for e in entries]
    counts = Counter(word for title in tokens for word in title)
    weights = {term: 1 + math.log((len(entries) + 1) / (counts[term] + 1)) for term in q}
    for entry, corpus in zip(entries, tokens):
        match = similarity(q, corpus, weights)
        if match:
            groups[match["category"]].append({**entry, **match})
    for rows in groups.values():
        rows.sort(key=lambda r: (-r["score"], r["source"], r["title"]))
    return {"repo": repo, "keywords": q, "scanned": {"credited": len(credited), "open": len(opened)},
            "totals": {k: len(v) for k, v in groups.items()},
            **{k: v[:opts.top] for k, v in groups.items()}}


def print_hits(out):
    print(f"{out['repo']}   credited {out['scanned']['credited']}   open PR {out['scanned']['open']}")
    print("关键词  " + "  ".join(out["keywords"]))
    for group, label in (("same", "同题候选（全词命中）"), ("near", "近邻（部分或近似）")):
        print(f"\n{label}  {len(out[group])}/{out['totals'][group]}")
        for r in out[group]:
            match = " ".join(r["matched"] + r["similar"])
            print(f"  [{r['source']} #{r['pr'] or '-'}] {r['title']}")
            print(f"    {match}   {r['url'] or r['id'] or ''}")
    print("\n仅按标题筛选，是否同题需对照命题。")


def print_diag(d, metrics, verbose):
    def row_text(row):
        return f"{row['bytes']:,} B · {row['nodes']:,} nodes"

    if verbose or metrics["canonical_bytes"]["status"] == "FAIL":
        print("  canonical 构成")
        for row in d["canonical"]:
            print(f"    {row['bytes']:,} B   {row['kind']} {row['name']}")
        if d["large_conjuncts"]:
            print("    较大合取项  " + "   ".join(f"#{r['conjunct']} {r['bytes']:,} B" for r in d["large_conjuncts"]))
    axes = [a for a, m in (("by_bytes", "export_bytes"), ("by_nodes", "nodes"))
            if verbose or metrics[m]["status"] == "FAIL"]
    if not axes:
        axes = ["by_bytes"]
    print("  直接 import 的归因")
    for row in d["direct_imports"]:
        route = row["largest_module_chain"]
        peak = ("   最重模块路径 " + " → ".join(route)) if len(route) > 1 else ""
        print("    " + row["module"] + "   " + row_text(row) + peak)
    prev_source = None
    for axis, key in (("by_bytes", "source_by_bytes"), ("by_nodes", "source_by_nodes")):
        if axis in axes and d[key]:
            row = d[key][0]
            if row == prev_source:
                continue
            prev_source = row
            label = "字节" if axis == "by_bytes" else "节点"
            if len(axes) == 2 and d["source_by_bytes"][:1] == d["source_by_nodes"][:1]:
                label = "字节和节点"
            print(f"  按{label}归并辅助声明  {row['name']}  source 第 {row['line']} 行   " + row_text(row))
    last = {}
    for axis in axes:
        print("  " + ("按新增导出字节" if axis == "by_bytes" else "按新增去重节点") + "排序")
        for key, label in (("local", "本地"), ("dependency", "依赖"), ("imported", "上游"), ("modules", "模块")):
            rows = d[axis][key]
            if not rows:
                continue
            if last.get(key) == rows:
                print("    " + label + "排名同上")
                continue
            last[key] = rows
            for r in rows:
                route = r.get("import_chain", r.get("reference_chain", []))
                if len(route) > 7:
                    route = route[:2] + ["…"] + route[-4:]
                detail = " → ".join(route) if route else r.get("name", r.get("module"))
                print(f"    {label} {row_text(r)}   {detail}")


def print_check(out, verbose):
    print(out["lean"])
    print("组装 " + out["assembly"] + "   " + ", ".join(out["imports"]))
    if out["custom_limits"]:
        print("使用自定义的更低测试限额")
    for result in out["dependencies"] + [out["candidate"]]:
        print(f"\n{result['id']}   {result['theorem']}")
        print(f"artifact 哈希来源 {result['artifact_encoding']}")
        for key, title, unit in [("canonical_bytes", "canonical", "B"),
                                 ("export_bytes", "leanexport", "B"), ("nodes", "proof nodes", "nodes")]:
            m = result["metrics"][key]
            extra = f"  ({m['value']/2**20:.3f} MiB)" if key == "export_bytes" else ""
            left = "余量" if m["remaining"] >= 0 else "超出"
            print(f"  {m['status']}  {title:<12} {m['value']:>13,} / {m['limit']:,} {unit}"
                  f"   {left} {abs(m['remaining']):,} {unit}{extra}")
        if "diagnostics" in result:
            print_diag(result["diagnostics"], result["metrics"], verbose)
    for warning in out["warnings"]:
        print("Lean 输出  " + warning, file=sys.stderr)
    print("\n" + out["status"] + "  仅判定三项大小限制")


def positive(text):
    n = int(text)
    if n < 1:
        raise argparse.ArgumentTypeError("需要正整数")
    return n


def main(argv=None):
    parser = argparse.ArgumentParser(description="Lean 4.36.0 本地预检与题目防撞。仅编译可信源码。")
    cmd = parser.add_subparsers(dest="command", required=True)
    p = argparse.ArgumentParser(add_help=False)
    p.add_argument("bundle", help="合并 JSON、原始 artifact 或 research/submissions/*.json")
    p.add_argument("--project", default=".", help="已准备好的 ethlib-src / Lake 工程目录")
    p.add_argument("--deps", action="append", default=[], help="原始 artifact 目录、单文件或 manifest，可重复")
    p.add_argument("--timeout", type=positive, default=900, help="每个 Lake 命令的秒数上限")
    for name, limit in LIMITS.items():
        p.add_argument("--max-" + name.replace("_", "-"), type=positive, default=limit,
                       help=f"仅用于收紧测试限额，默认 {limit}")
    import pf_cli
    pf_cli.register(cmd, p, positive, REPO)
    p = cmd.add_parser("check", parents=[p], help="编译可信 bundle 并测量三项大小")
    p.add_argument("--keep", help="新建目录，保留源码、olean、NDJSON、报告和限额内的 canonical 文本")
    p.add_argument("--explain", action="store_true", help="通过时也列出最重的引理、模块、定义")
    c = cmd.add_parser("collide", help="从 credited 与开放 PR 标题搜索")
    c.add_argument("keywords", nargs="+")
    c.add_argument("--repo", default=REPO, help="owner/repo")
    c.add_argument("--index", help="本地 evidence/index.json，默认在线读取 evidence 分支")
    c.add_argument("--prs", help="本地开放 PR 标题 JSON，默认在线翻页")
    c.add_argument("--snapshot", help="新建目录，写入筛选后的标题快照")
    c.add_argument("--fail-on-same", action="store_true", help="全词命中时返回 1")
    for sub, default in ((p, 3), (c, 15)):
        sub.add_argument("--json", action="store_true", help="只向标准输出写入 JSON")
        sub.add_argument("--top", type=positive, default=default, help=f"每组最多显示多少条，默认 {default}")
    opts = parser.parse_args(argv)
    try:
        if opts.command in ("check", "shrink"):
            opts.limits = {k: getattr(opts, "max_" + k) for k in LIMITS}
            need(all(opts.limits[k] <= v for k, v in LIMITS.items()), "测试限额只能降低")
        if opts.command == "check":
            if opts.keep:
                work = Path(opts.keep).expanduser().resolve()
                work.mkdir(parents=True, exist_ok=False)
                out = check(opts, work)
            else:
                with tempfile.TemporaryDirectory(prefix="lean-size-") as tmp:
                    out = check(opts, Path(tmp).resolve())
            status = int(out["status"] != "PASS")
            if not opts.json:
                print_check(out, opts.explain)
        elif opts.command == "collide":
            out = collide(opts)
            status = int(opts.fail_on_same and out["totals"]["same"] > 0)
            if not opts.json:
                print_hits(out)
        else:
            out, status = pf_cli.run(sys.modules[__name__], opts)
            if not opts.json:
                pf_cli.display(out)
        if opts.json:
            print(json.dumps(out, ensure_ascii=False, indent=2))
        return status
    except (ValueError, OSError, KeyError, TypeError, AttributeError, IndexError, MemoryError,
            RuntimeError, subprocess.SubprocessError, OverflowError) as exc:
        err = f"{type(exc).__name__} {exc}"
        if opts.json:
            print(json.dumps({"status": "ERROR", "error": err}, ensure_ascii=False))
        else:
            print("ERROR  " + err, file=sys.stderr)
        return 2


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
        sys.stderr.reconfigure(encoding="utf-8")
    sys.exit(main())

