"""Render source attribution and recorded licence metadata from the library registry."""
import re
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "docs/generated/source-licenses.md"


def rights_files(folder):
    if not folder.is_dir():
        return []
    return sorted((p.name for p in folder.iterdir() if p.is_file() and
                   (re.fullmatch(r"(?:LICENSE|LICENCE|COPYING|NOTICE|RIGHTS|THIRD_PARTY)[\w.-]*", p.name, re.IGNORECASE)
                    or p.name == "PORTING.md")), key=str.casefold)


def render(root=ROOT):
    libs = tomllib.loads((root / "census/libraries.toml").read_text())["library"]
    lines = [
        "# 来源与许可 · Sources and licences", "",
        "由 `python3 scripts/source_licenses.py` 从 `census/libraries.toml` 生成。",
        "许可为登记信息，具体授权以对应版本的 LICENSE、NOTICE 和文件声明为准。",
        "登记来源不代表代码已引入，代码引入也不代表该库全部定理已映射。", "",
        "Recorded licence metadata is not a blanket licence grant. Check the pinned",
        "upstream files and notices before copying. See [porting records](../imports.md)",
        "for selected files and local changes.", "",
        "[候选筛选及许可状态](../../census/survey/screen-merged.csv) · "
        "[Candidate evidence and licence status](../../scripts/survey/README-sweep.md)", "",
        "| Library | Recorded licence | Revision | Status | Local attribution |",
        "|---|---|---|---|---|",
    ]
    for lib in sorted(libs, key=lambda x: x["id"].casefold()):
        repo = lib["repo"].rstrip("/")
        revision = lib.get("commit")
        source = f"{repo}/tree/{revision}" if revision else repo
        folder = root / "vendor" / lib["id"]
        files = []
        for filename in rights_files(folder):
            files.append(f"[{filename}](../../vendor/{lib['id']}/{filename})")
        local = ", ".join(files) or "—"
        rev = f"`{revision[:12]}`" if revision else lib["pin"]
        esc = lambda s: str(s).replace("|", "\\|").replace("\n", " ")
        lines.append(f"| [{esc(lib['id'])}]({source}) | {esc(lib['license'])} | {esc(rev)} | {esc(lib['plan'])} | {local} |")
    registered = {lib["id"] for lib in libs}
    vendor = root / "vendor"
    auxiliary = [p for p in sorted(vendor.iterdir(), key=lambda p: p.name.casefold())
                 if p.is_dir() and p.name not in registered and rights_files(p)] if vendor.is_dir() else []
    if auxiliary:
        lines += ["", "## Other vendored directories", "",
                  "These directories are not library registry entries; consult their own rights documents.", ""]
        for folder in auxiliary:
            links = ", ".join(f"[{name}](../../vendor/{folder.name}/{name})" for name in rights_files(folder))
            lines.append(f"- {folder.name}: {links}")
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    OUT.write_text(render(), encoding="utf-8")
