"""Conservative Lean source spans. All offsets index the original Unicode string."""
from __future__ import annotations
from dataclasses import dataclass
import re

START = re.compile(r'''/-|--|(?<![\w'!?])r(\#*)"|"|(?<![\w'!?])'(?:\\[^'\n]*|[^\\'\n])' '''.strip())
NAME = r"[\w'!?]+(?:\.[\w'!?]+)*"
COMMAND = re.compile(r"(?m)^(?P<indent>[ \t]*)(?:@\[[^\]\n]*\][ \t]*)*"
                     r"(?:(?:set_option|include|omit|open)[ \t]+[^\n]*?\bin[ \t]+(?=(?:private |protected )?(?:theorem|lemma|def|abbrev)\b))?"
                     r"(?:(?:protected|private|noncomputable|partial|public|scoped|unsafe)\s+)*"
                     r"(?P<kind>namespace|section|mutual|end|theorem|lemma|def|abbrev|opaque|instance|"
                     r"structure|inductive|class|axiom|example|set_option|open|attribute|variable|"
                     r"syntax|macro|elab|initialize|notation|export|universe|include|omit|alias|"
                     r"infixl?|infixr|prefix|postfix|@\[|#\w+)(?![\w'])"
                     r"(?:[ \t]+(?P<name>"+NAME+r"))?")
PAIR = dict(zip("([{⟨⦃", ")]}⟩⦄"))


def mask(text, literals=True):
    out = list(text)
    pos = 0
    while m := START.search(text, pos):
        i = m.start()
        pos = m.end()
        token = m[0]
        if token == "--":
            j = text.find("\n", pos)
            pos = len(text) if j < 0 else j
        elif token == "/-":
            depth = 1
            while depth and pos < len(text):
                if text.startswith("/-", pos):
                    depth += 1
                    pos += 2
                elif text.startswith("-/", pos):
                    depth -= 1
                    pos += 2
                else:
                    pos += 1
        else:
            if token.startswith("r"):
                delim = '"' + m[1]
                j = text.find(delim, pos)
                pos = len(text) if j < 0 else j + len(delim)
            elif token == '"':
                while pos < len(text):
                    ch = text[pos]
                    pos += 1
                    if ch == '"':
                        break
                    if ch == "\\":
                        pos = min(pos+1, len(text))
            if not literals:
                continue
        out[i:pos] = ["\n" if ch == "\n" else " " for ch in text[i:pos]]
    return "".join(out)


def at_top(code, start=0):
    expected = []
    for i in range(start, len(code)):
        c = code[i]
        if not expected:
            yield i
        if c in PAIR:
            expected.append(PAIR[c])
        elif c in PAIR.values():
            if not expected or expected.pop() != c:
                raise ValueError("Lean 括号不匹配")
    if expected:
        raise ValueError("Lean 括号未闭合")


@dataclass
class Decl:
    kind: str
    name: str
    local: str
    start: int
    name_end: int
    end: int
    indent: str

    def parts(self, source):
        code = mask(source[self.name_end:self.end])
        colon, lets = None, 0
        for i in at_top(code):
            if code.startswith("let", i) and (i == 0 or code[i-1].isspace()) and code[i+3:i+4].isspace():
                lets += 1
            if code.startswith(":=", i):
                if lets:
                    lets -= 1
                    continue
                at = self.name_end + i
                if colon is None:
                    break
                return (source[self.name_end:colon].strip(), source[colon+1:at].strip(),
                        source[at+2:self.end].strip())
            if code[i] == ":" and colon is None:
                colon = self.name_end + i
        raise ValueError("需要有显式类型及 := 的声明 " + self.name)


def scan(text):
    code = mask(text)
    cmds = list(COMMAND.finditer(code))
    scopes, decls, issues = [], [], []
    for i, m in enumerate(cmds):
        kind, name = m["kind"], m["name"] or ""
        line = code.count("\n", 0, m.start()) + 1
        if kind in ("namespace", "section", "mutual"):
            scopes.append((kind, name, line))
        elif kind == "end":
            if not scopes:
                issues.append((line, "end 试图关闭外层 bundle"))
            else:
                _, opened, _ = scopes.pop()
                if name and name != opened:
                    issues.append((line, "end 与作用域不匹配 " + name))
        elif name and kind in ("theorem", "lemma", "def", "abbrev", "opaque", "axiom",
                               "instance", "inductive", "structure", "class"):
            full = ".".join([s for k, s, _ in scopes if k == "namespace" and s] + [name])
            end = next((c.start() for c in cmds[i+1:] if len(c["indent"]) <= len(m["indent"])), len(text))
            decls.append(Decl(kind, full, name, m.start(), m.end("name"), end, m["indent"]))
    issues.extend((line, "未关闭 " + k + " " + s) for k, s, line in scopes)
    return decls, issues


def target(art):
    names, _ = scan(art["source"])
    found = [d for d in names if d.name == art["theorem"] and d.kind in ("theorem", "lemma")]
    if len(found) != 1:
        raise ValueError("未唯一定位定理 " + art["theorem"])
    return found[0]


def statement(art):
    decl = target(art)
    binders, prop, _ = decl.parts(art["source"])
    return mask(binders + " : " + prop, literals=False).strip()


def conjuncts(prop):
    code = mask(prop)
    top = list(at_top(code))
    split = [i for i in top if code[i] == "∧"]
    if not split:
        return [prop]
    # Never split across implications / iff / binders of lower precedence.
    if any(code[i] in "↔→∀∃,;λ" or code.startswith(("->", "<->"), i) for i in top):
        return [prop]
    return [prop[a+1:b].strip() for a, b in zip([-1] + split, split + [len(prop)])]
