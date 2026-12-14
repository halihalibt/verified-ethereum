"""Full text normalization for v2 bundles, reports, open PRs and offline snapshots."""
from __future__ import annotations

from collections import Counter
from datetime import datetime, timezone
import json
from pathlib import Path
import re
import subprocess

import pf_github as gh
import pf_lean as lean

FIELDS = ("claim", "novelty", "limitations", "statement")
REPORT = re.compile(r"reports/[\w.-]+\.json", re.ASCII)


def as_text(value):
    if isinstance(value, str):
        return value.strip()
    if isinstance(value, (list, dict)):
        return "\n".join(as_text(x) for x in (value.values() if isinstance(value, dict) else value))
    return ""


def as_dict(value):
    if isinstance(value, str) and value.lstrip().startswith("{"):
        try:
            value = json.loads(value)
        except ValueError:
            pass
    return value if isinstance(value, dict) else {}


def document(row):
    ev = as_dict(as_dict(row.get("attestation")).get("evidence"))
    evidence = as_dict(row.get("evidenceJSON"))
    sub = as_dict(row.get("submission")) or as_dict(ev.get("submission")) or as_dict(ev.get("submission_text"))
    art = as_dict(row.get("artifact")) or as_dict(ev.get("proof")) or as_dict(evidence.get("proof"))
    if not art and "theorem" in row and "source" in row:
        art = row
    def field(k):
        for entry in (sub, row, ev, evidence):
            if k == "claim" and isinstance(entry.get(k), dict):
                continue  # signed PR envelope, not the mathematical claim
            if val := as_text(entry.get(k)):
                return val
        return ""
    d = {k: field(k) for k in ("title", "claim", "novelty", "limitations", "body", "research_direction")}
    d["statement"] = field("statement") or field("proposition")
    d["formal_statement"] = field("formal_statement")
    d["note"] = field("note")
    if ev.get("evidence_kind") == "research-note" or row.get("evidenceKind") == "research-note":
        d["note"] = as_text(ev.get("proof")) or d["note"]
    d["theorem"] = art.get("theorem", field("theorem"))
    if art.get("source") and art.get("theorem"):
        try:
            d["statement"] = lean.statement(art)
        except (KeyError, TypeError, ValueError, AttributeError):
            pass
    if not d["statement"]:
        d["statement"] = d["formal_statement"]
    if d["statement"] == d["formal_statement"]:
        d["formal_statement"] = ""
    return d


def candidate(pf, path):
    path = Path(path).expanduser().resolve()
    row = pf.read(path)
    pf.need(isinstance(row, dict), "需要 JSON 对象")
    if "evidence" in row and "artifact" not in row and path.parent.name == "submissions":
        rel = row["evidence"].get("artifact_path", "")
        if gh.ART.fullmatch(rel) and path.parent.parent.name == "research":
            row = {"submission": row, "artifact": pf.read(path.parents[2]/rel)}
    if "artifact" in row or "source" in row and "theorem" in row:
        pf.artifact_bytes(row, path.read_bytes())
    d = document(row)
    pf.need(d["claim"] or d["statement"], "候选缺少 claim 或可提取的命题")
    return d


def eligible(row, side, guaranteed=False):
    if side == "credited":
        if "status" not in row and not guaranteed:
            raise ValueError("evidence 条目缺少 status")
        return str(row.get("status", "credited")).lower() == "credited"
    return str(row.get("state", "open")).lower() == "open" and not row.get("closed_at") and not row.get("merged_at")


def record(row, side, extra=None, error=None):
    d = document({**row, **(extra or {})})
    head = row.get("head")
    d.update(source=side, pr=row.get("pr", row.get("number")), id=row.get("id"),
             head=head.get("sha") if isinstance(head, dict) else head)
    if error:
        d["error"] = str(error)[:220]
    return d


def unpack(data, side, directory):
    guaranteed = False
    if isinstance(data, dict):
        if data.get("incomplete_results"):
            raise ValueError("快照标明结果不完整")
        guaranteed = side == "credited" and "credited" in data
        keys = ("credited", "entries") if side == "credited" else ("prs", "items", "pulls", "open")
        rows = next((data[k] for k in keys if k in data), None)
        if not isinstance(rows, list) or len(rows) < int(data.get("total_count", 0)):
            raise ValueError("快照缺页或格式错误 " + side)
    else:
        rows = data
    if not isinstance(rows, list):
        raise ValueError("需要数组 " + side)
    for row in rows:
        if not eligible(row, side, guaranteed):
            continue
        detail, error = None, row.get("error")
        if directory and isinstance(row.get("report"), str):
            rel = row["report"]
            if not REPORT.fullmatch(rel):
                raise ValueError("非法报告路径")
            path = directory / rel
            if path.is_file():
                detail = json.loads(path.read_bytes())
                if row.get("id") and row["id"] != detail.get("id", row["id"]):
                    raise ValueError("报告 id 不匹配")
        yield record(row, side, detail, error)


def load(pf, opts):
    if opts.corpus:
        pf.need(not (opts.index or opts.prs), "--corpus 和 --index/--prs 二选一")
        path = Path(opts.corpus)
        index = prs = pf.read(path)
        pf.need(isinstance(index, dict), "快照需要 credited 和 prs 两组")
        meta = index.get("meta", {})
    else:
        pf.need(opts.index and opts.prs, "请传入 --corpus，或同时提供 --index 和 --prs。可先运行 snapshot")
        path = Path(opts.index)
        index, prs = pf.read(path), pf.read(opts.prs)
        meta = {}
    docs = list(unpack(index, "credited", path.parent)) + list(unpack(prs, "open", None))
    return docs, coverage(docs, meta)


def coverage(docs, meta):
    missing = []
    counts = Counter(d["source"] for d in docs)
    for d in docs:
        fields = [k for k in FIELDS if not d[k] and not (k == "statement" and d["note"])]
        if fields or d.get("error"):
            missing.append(dict(source=d["source"], pr=d["pr"], id=d["id"], fields=fields,
                                error=d.get("error")))
    return {"credited": counts["credited"], "open": counts["open"], "notes": sum(bool(d["note"]) for d in docs),
            "full": len(docs)-len(missing),
            "missing": missing, "complete": bool(docs) and not missing and not meta.get("partial"),
            "meta": meta}


def evidence_docs(store, ref, index):
    """Batch git reads, keeping at most a few reports in memory."""
    rows = [r for r in index["entries"] if eligible(r, "credited")]
    for i in range(0, len(rows), 12):
        batch = rows[i:i+12]
        paths = [ref+":"+r["report"] if REPORT.fullmatch(r.get("report", "")) else "invalid" for r in batch]
        for r, blob in zip(batch, gh.blobs(store, paths)):
            if not blob:
                yield record(r, "credited", error="缺少 report")
                continue
            try:
                detail = json.loads(blob)
                if detail.get("id") != r["id"] or detail.get("status") != "credited":
                    raise ValueError("report id/status 不符")
                yield record(r, "credited", detail)
            except (TypeError, ValueError, KeyError, AttributeError) as e:
                yield record(r, "credited", error=e)


def open_docs(store, rows, limit=None):
    rows = [r for r in rows if eligible(r, "open")]
    for i in range(0, len(rows), 50):
        batch = rows[i:i+50]
        error = "未唯一定位 submission 或 artifact"
        try:
            extra = gh.pull_batch(store, rows[i:min(i+50,limit or len(rows))]) if not limit or i<limit else {}
        except (OSError, ValueError, KeyError, AttributeError, TypeError, subprocess.SubprocessError) as e:
            if len(batch) > 1:
                for j, row in enumerate(batch, i):
                    if limit and j >= limit:
                        yield record(row, "open", error="超出 --limit")
                    else:
                        yield from open_docs(store, [row])
                continue
            error, extra = str(e), {}
        for j, row in enumerate(batch, i):
            detail = extra.get(row["head"])
            if limit and j >= limit:
                yield record(row, "open", error="超出 --limit")
            else:
                yield record(row, "open", detail, None if detail else error)


def snapshot(opts):
    out = Path(opts.output)
    if out.exists():
        raise ValueError("输出文件已存在")
    evidence, store, ref, index, rows, errors = gh.fetch(opts.repo, opts.cache, opts.limit, opts.offline)
    credited = list(evidence_docs(evidence, ref, index))
    opened = list(open_docs(store, rows, opts.limit))
    fetched = datetime.fromtimestamp((Path(opts.cache)/"pulls.json").stat().st_mtime, timezone.utc).isoformat()
    meta = dict(repo=opts.repo, evidence=ref, fetched=fetched,
                fetch_errors=errors, partial=bool(errors or opts.limit and len(rows) > opts.limit))
    with out.open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(dict(meta=meta, credited=credited, prs=opened), stream, ensure_ascii=False)
        stream.write("\n")
    cov = coverage(credited+opened, meta)
    return dict(status="OK" if cov["complete"] else "PARTIAL", coverage=cov, output=str(out))
