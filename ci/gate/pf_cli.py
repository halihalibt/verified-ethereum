"""CLI wiring shared by the extension commands."""
from importlib import import_module


def register(cmd, lake, positive, repo):
    sem = cmd.add_parser("merit", help="对比全文、命题及六类 merit 风险")
    sem.add_argument("bundle")
    sem.add_argument("--ladder", help="本赛道路线关键词或描述")
    sem.add_argument("--exclude-pr", type=positive, action="append", default=[],
                     help="复查已开 PR 时排除自身编号，可重复")
    sem.add_argument("--fail-on-high", action="store_true")
    gap = cmd.add_parser("gaps", help="从 credited 局限中提取和排序研究缺口")
    gap.add_argument("--include-covered", action="store_true")
    for p in (sem, gap):
        p.add_argument("--corpus", help="snapshot 产生的 JSON")
        p.add_argument("--index", help="本地 index.json，可自动读同级 reports/")
        p.add_argument("--prs", help="开放 PR 数组，支持内嵌 submission、artifact、body")
        p.add_argument("--repo", help="owner/repo，用于生成链接")
    snap = cmd.add_parser("snapshot", help="仅拉取公开全文数据，需要 Git")
    snap.add_argument("--repo", default=repo)
    snap.add_argument("--cache", default=".preflight-data")
    snap.add_argument("--offline", action="store_true", help="从已有 Git 缓存和 pulls.json 重建快照")
    snap.add_argument("--limit", type=positive, help="只解析前 N 个 PR 的文件，明确标记 PARTIAL")
    snap.add_argument("--output", required=True)
    shrink = cmd.add_parser("shrink", parents=[lake], help="编译可信输入，限次缩减，逐个重测")
    shrink.add_argument("--output", required=True, help="只在 PASS 后写入新文件")
    shrink.add_argument("--attempts", type=positive, default=8)
    hosted = cmd.add_parser("hosted", help="静态模拟非大小项，默认启用 ethlibLint")
    hosted.add_argument("bundle")
    hosted.add_argument("--project", help="对可信源码再编译并审计导出命名空间")
    hosted.add_argument("--timeout", type=positive, default=900)
    hosted.add_argument("--deps", action="append", default=[])
    hosted.add_argument("--base-info", help="离线 base 快照 JSON")
    hosted.add_argument("--git-dir", help="使用本地 Git 仓库验证 HEAD 与 canonical 的关系")
    hosted.add_argument("--head", default="HEAD")
    hosted.add_argument("--canonical", default="origin/research")
    hosted.add_argument("--pr-base", help="PR 的 base 引用，缺省视作 canonical")
    hosted.add_argument("--strict-base", action="store_true", help="强制贡献提交的父节点等于最新 canonical")
    hosted.add_argument("--no-ethlib-lint", action="store_true", help="用于未启用 ethlibLint 的赛道")
    checker = cmd.add_parser("checker", help="静态预警 decide 与检查器栈风险")
    checker.add_argument("bundle")
    checker.add_argument("--deps", action="append", default=[])
    checker.add_argument("--ndjson", help="附加检查真实导出 DAG 深度")
    checker.add_argument("--fail-on-high", action="store_true")
    for p in (sem, gap, snap, shrink, hosted, checker):
        p.add_argument("--json", action="store_true")
        p.add_argument("--top", type=positive, default=10)


def run(pf, opts):
    if opts.command == "snapshot":
        from pf_corpus import snapshot
        out = snapshot(opts)
    else:
        out = import_module("pf_"+opts.command).run(pf, opts)
    code = 2 if out["status"] in ("PARTIAL", "UNKNOWN", "ERROR") else int(
        out["status"] == "FAIL" or getattr(opts, "fail_on_high", False) and out.get("risk") == "HIGH")
    return out, code


def display(out):
    print(out["status"], out.get("risk", ""), out.get("reason", ""), out.get("output", ""))
    if "coverage" in out:
        c = out["coverage"]
        print(f"credited {c['credited']}   open {c['open']}   全文 {c['full']}   缺失 {len(c['missing'])}")
        for row in c["missing"][:5]:
            print("  ",row["source"],"#"+str(row["pr"]),", ".join(row["fields"]),row.get("error") or "")
    if "counts" in out:
        print("候选与覆盖情况",out["counts"])
    if out.get("candidate_missing"):
        print("候选缺少", ", ".join(out["candidate_missing"]))
    for flag in out.get("flags", []):
        print(flag["risk"], flag["code"], flag["evidence"])
    for row in out.get("nearest", []):
        print(f"{row['score']:6.2f}  {row['risk']}  {row['source']} #{row['pr']}  {row['title']}  {row['url']}")
        print("       ", row["fields"], ", ".join(row["shared"][:5]))
    for row in out.get("gaps", []):
        print(row["score"], row["gap"], row["state"], row["sources"][0]["url"])
    for k, v in out.get("checks", {}).items():
        print(k, v["status"], v.get("detail", ""))
        for issue in v.get("issues", []):
            print("  ", issue)
    if "original" in out:
        for step in [out["original"], *out["attempts"]]:
            print(step.get("strategy", "original"), step["status"],
                  {k:m["value"] for k,m in step.get("metrics", {}).items()}, step.get("error","")[:160])
        if out.get("changed"):
            print("原命题已改写，请复核 claim 和哈希。完整差异见 --json。")
            print(out["diff"][:1200])
    if "decide_count" in out:
        print("decide 次数",out["decide_count"])
    for site in out.get("sites", []):
        print(site)
    if out.get("graph"):
        print(out["graph"])
