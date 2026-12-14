"""Read-only public corpus acquisition. Git is used as a blob store, never checked out."""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import subprocess
import time
import urllib.request

SHA = re.compile("[0-9a-f]{40}")
SLUG = re.compile(r"research/submissions/[a-z0-9][a-z0-9_-]{0,159}\.json")
ART = re.compile(r"research/artifacts/[a-z0-9][a-z0-9_-]{0,159}\.json")


def git(folder, *args, data=None):
    env = {k: v for k, v in os.environ.items() if k not in ("GH_TOKEN", "GITHUB_TOKEN")}
    env["GIT_TERMINAL_PROMPT"] = "0"
    p = subprocess.run(["git", "-c", "credential.helper=", "-c", "core.hooksPath=" + os.devnull,
                        "-C", str(folder), *args], input=data or b"", capture_output=True,
                       timeout=600, env=env)
    if p.returncode:
        raise ValueError(p.stderr.decode("utf8", "replace")[-500:])
    return p.stdout


def request(url):
    headers = {"User-Agent": "lean-preflight/2"}
    token = os.getenv("GH_TOKEN") or os.getenv("GITHUB_TOKEN")
    if token and url.startswith("https://api.github.com/"):
        headers["Authorization"] = "Bearer " + token
    for attempt in range(3):
        try:
            with urllib.request.urlopen(urllib.request.Request(url, headers=headers), timeout=75) as r:
                return json.load(r), r.headers.get("Link", "")
        except OSError as e:
            if getattr(e, "code", 0) in (401, 403, 404, 429) or attempt == 2:
                raise
            time.sleep(2 ** attempt)


def pulls(repo, get=request):
    page, seen = 1, {}
    while True:
        rows, link = get(f"https://api.github.com/repos/{repo}/pulls?state=open&per_page=100&page={page}")
        if not isinstance(rows, list):
            raise ValueError("invalid pulls response")
        n = len(seen)
        for row in rows:
            sha = row["head"]["sha"]
            if not SHA.fullmatch(sha) or not isinstance(row["number"], int):
                raise ValueError("invalid PR identity")
            seen[row["number"]] = dict(number=row["number"], state=row["state"], title=row["title"],
                                       body=row.get("body") or "", head=sha)
        if 'rel="next"' not in link and (link or len(rows) < 100):
            return list(seen.values())
        if len(seen) == n:
            raise ValueError("PR pagination stalled")
        page += 1


def dump(path, obj):
    path.write_bytes((json.dumps(obj, ensure_ascii=False) + "\n").encode())


def fetch(repo, cache, limit=None, offline=False):
    """One pinned evidence ref and an API enumeration. Fetch PR commits in batches."""
    if not re.fullmatch(r"[\w.-]+/[\w.-]+", repo, re.ASCII) or ".." in repo:
        raise ValueError("需要 owner/repo")
    cache = Path(cache).resolve()
    cache.mkdir(parents=True, exist_ok=True)
    evidence, store = cache / "evidence.git", cache / "prs.git"
    binding = cache / "snapshot-meta.json"
    if binding.is_file() and json.loads(binding.read_bytes())["repo"] != repo:
        raise ValueError("请为不同仓库使用独立 --cache")
    if offline:
        meta = json.loads(binding.read_bytes())
        ref = meta["evidence"]
        if not SHA.fullmatch(ref):
            raise ValueError("缓存的 evidence SHA 无效")
        index = json.loads(git(evidence, "show", f"{ref}:index.json"))
        return evidence, store, ref, index, json.loads((cache/"pulls.json").read_bytes()), []
    for folder in (evidence, store):
        if not folder.exists():
            folder.mkdir()
            git(folder, "init", "--bare", "--quiet")
    url = f"https://github.com/{repo}.git"
    git(evidence, "fetch", "--quiet", "--no-tags", "--depth=1", url, "+refs/heads/evidence:refs/preflight/evidence")
    ref = git(evidence, "rev-parse", "refs/preflight/evidence").decode().strip()
    index = json.loads(git(evidence, "show", f"{ref}:index.json"))
    data = pulls(repo)
    dump(cache / "pulls.json", data)
    dump(binding, dict(repo=repo, evidence=ref))
    rows = data[:limit]
    errors = []
    for i in range(0, len(rows), 150):
        batch = rows[i:i+150]
        refs = "".join(r["head"]+"\n" for r in batch).encode()
        try:
            git(store, "fetch", "--quiet", "--no-tags", "--depth=2", "--stdin", url, data=refs)
        except (ValueError, OSError, subprocess.SubprocessError) as e:
            # A deleted fork may make a single SHA unavailable. Remaining
            # rows still have to match their original head, never a newer one.
            try:
                refs = "".join(f"refs/pull/{r['number']}/head\n" for r in batch).encode()
                git(store, "fetch", "--quiet", "--no-tags", "--depth=2", "--stdin", url, data=refs)
            except (ValueError, OSError, subprocess.SubprocessError):
                errors.append(str(e))
    return evidence, store, ref, index, data, errors


def blobs(store, paths):
    if not paths:
        return
    raw = git(store, "cat-file", "--batch", data=("\n".join(paths)+"\n").encode())
    pos = 0
    for _ in paths:
        j = raw.index(b"\n", pos)
        header = raw[pos:j].split()
        pos = j+1
        if header[-1] == b"missing":
            yield None
            continue
        size = int(header[-1])
        yield raw[pos:pos+size] if header[1] == b"blob" else None
        pos += size+1


def pull_batch(store, rows):
    heads = [r["head"] for r in rows]
    if not all(SHA.fullmatch(x) for x in heads):
        raise ValueError("invalid commit")
    paths = {x: [] for x in heads}
    lines = git(store, "diff-tree", "--stdin", "-r", "--name-only", "--diff-filter=AM",
                "--", "research/submissions", "research/artifacts", "research/notes",
                data=("\n".join(heads)+"\n").encode())
    head = None
    for line in lines.decode().splitlines():
        if line in paths:
            head = line
        elif head and SLUG.fullmatch(line):
            paths[head].append(line)
        elif head and (ART.fullmatch(line) or re.fullmatch(r"research/notes/[a-z0-9_-]+\.md", line)):
            paths[head].append("research/submissions/" + Path(line).stem + ".json")
    files = {}
    for r in rows:
        sha = r["head"]
        names = set(paths[sha])
        if not names:
            # A merge commit has no default diff-tree output. Inspect each parent,
            # only accepting a single unambiguous submission across diffs.
            parents = git(store, "rev-list", "--parents", "-1", sha).decode().split()[1:]
            for parent in parents:
                changed = git(store, "diff", "--name-only", "--diff-filter=AM", parent, sha,
                              "--", "research/submissions").decode().splitlines()
                if len(changed) == 1 and SLUG.fullmatch(changed[0]):
                    names.add(changed[0])
        if not names:
            names = set(SLUG.findall(r["body"]))
        if len(names) == 1:
            files[sha] = sha + ":" + names.pop()
    docs, artifacts = {}, {}
    for sha, blob in zip(files, blobs(store, list(files.values()))):
        try:
            sub = json.loads(blob)
            path = sub["evidence"]["artifact_path"]
            if ART.fullmatch(path) or re.fullmatch(r"research/notes/[a-z0-9_-]+\.md", path):
                docs[sha] = dict(submission=sub)
                artifacts[sha] = sha + ":" + path
        except (TypeError, ValueError, KeyError):
            continue
    for sha, blob in zip(artifacts, blobs(store, list(artifacts.values()))):
        try:
            if artifacts[sha].endswith(".md"):
                docs[sha]["note"] = blob.decode()
            else:
                docs[sha]["artifact"] = json.loads(blob)
        except (AttributeError, TypeError, ValueError):
            del docs[sha]
    return docs
