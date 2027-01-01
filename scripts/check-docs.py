#!/usr/bin/env python3
"""Fail on broken relative links and anchors, and on reports outside agreed folders."""
from __future__ import annotations

import os
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

MD_LINK = re.compile(r"!?\[[^\]]*\]\(([^)]+)\)")
HTML_LINK = re.compile(r"""(?:href|src)=["']([^"']+)["']""")
HEADING = re.compile(r"^(#{1,6})\s+(.*)$")
HTML_ID = re.compile(r"""\sid=["']([^"']+)["']""")
LINE_ANCHOR = re.compile(r"^L\d+$")

SKIP_DIRS = {".git", "node_modules"}


def github_anchor(title: str) -> str:
    title = re.sub(r"<[^>]+>", "", title)
    title = title.strip().lower()
    title = re.sub(r"[^\w\- ]", "", title)
    return title.replace(" ", "-")


def anchors_for(path: Path, text: str) -> set[str]:
    found = set(HTML_ID.findall(text))
    if path.suffix.lower() == ".md":
        for line in text.splitlines():
            m = HEADING.match(line)
            if m:
                found.add(github_anchor(m.group(2)))
    return found


def iter_sources():
    for dirpath, dirnames, filenames in os.walk(ROOT):
        dirnames[:] = [d for d in dirnames if d not in SKIP_DIRS]
        for name in filenames:
            path = Path(dirpath) / name
            suffix = path.suffix.lower()
            if suffix == ".md" or suffix == ".html" or name == "llms.txt":
                yield path


def links_in(path: Path, text: str) -> list[str]:
    if path.suffix.lower() == ".html":
        return HTML_LINK.findall(text)
    return MD_LINK.findall(text)


def check_links() -> list[str]:
    errors = []
    cache: dict[Path, tuple[str, set[str]]] = {}

    def load(path: Path):
        if path not in cache:
            text = path.read_text(encoding="utf-8")
            cache[path] = (text, anchors_for(path, text))
        return cache[path]

    for path in iter_sources():
        rel = path.relative_to(ROOT).as_posix()
        text = path.read_text(encoding="utf-8")
        for raw in links_in(path, text):
            target = raw.strip()
            if not target or target.startswith(("http://", "https://", "mailto:", "data:")):
                continue
            # Go signatures such as Or[T any](p *T, other T) are not links.
            if " " in target or "*" in target:
                continue
            file_part, _, anchor = target.partition("#")
            dest = path if file_part == "" else (path.parent / file_part).resolve()
            try:
                dest.relative_to(ROOT)
            except ValueError:
                errors.append(f"{rel}: link escapes the repository: {target}")
                continue
            if not dest.exists():
                errors.append(f"{rel}: broken link {target}")
                continue
            if not anchor or LINE_ANCHOR.match(anchor):
                continue
            if dest.is_file() and dest.suffix.lower() in {".md", ".html"}:
                _, anchors = load(dest)
                if anchor not in anchors:
                    errors.append(f"{rel}: no such anchor {target}")
    return errors


def check_reports() -> list[str]:
    errors = []
    for path in (ROOT / "docs").rglob("*.md"):
        rel = path.relative_to(ROOT).as_posix()
        name = path.name
        is_report = (
            name.startswith("milestone-")
            or name.startswith("phase-")
            or name.endswith("-results.md")
        )
        if is_report and not rel.startswith("docs/history/"):
            errors.append(f"{rel}: report file is outside docs/history/")
    return errors


def main() -> int:
    errors = check_links() + check_reports()
    if errors:
        print("\n".join(errors))
        print(f"{len(errors)} documentation problems")
        return 1
    print("documentation links and anchors are intact")
    return 0


if __name__ == "__main__":
    sys.exit(main())
