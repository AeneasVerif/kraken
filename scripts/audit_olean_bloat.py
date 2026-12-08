#!/usr/bin/env python3
"""Fast static + artifact auditor for Lean 4 `.olean*` bloat & `OpCode.wp` simp bombs.

Detects two primary sources of `.olean` bloat:
  1. Static check (`--check-opwp` / `--fail-on-opwp`): flags `simp` / `simpa` / `simp_all`
     invocations whose argument list mentions `OpCode.wp` (which forces Lean 4 to synthesize
     67 `OpCode.wp.match_1.congr_eq_*` / `eq_*` lemmas into the module's public `.olean`,
     adding 5-10 MB per file). `dsimp` / `dsimp only` is safe and not flagged.
  2. Artifact scan (`--top N`): reports top modules by public `.olean` MB, total `.olean*`
     MB (`.olean` + `.olean.private` + `.olean.server`), and `congr_eq_*` tag count from
     `.lake/build/lib/lean` (or warm-base cache fallback).

Supports `--base <ref>` git-diff scoping and `--json` output for CI / preflight integration.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Iterable, Sequence

DEFAULT_WARM_OLEAN_DIR = (
    Path.home() / ".cache" / "lean-qbe" / "warm-main-wt" / ".lake" / "build" / "lib" / "lean"
)
CONGR_EQ_RE = re.compile(rb"congr_eq_\d+")
SIMP_HEAD_RE = re.compile(
    r"(?<![A-Za-z0-9_.])(simp_all|simpa|simp)(?![A-Za-z0-9_'])"
)
OPWP_RE = re.compile(r"(?<![A-Za-z0-9_])OpCode\.wp(?![A-Za-z0-9_'])")

DEFAULT_SKIP_DIRS = frozenset({
    ".git",
    ".lake",
    ".beam",
    "__pycache__",
    "build",
    "node_modules",
})


@dataclass(frozen=True)
class OpWpHit:
    file: str
    line: int
    opwp_line: int
    tactic: str
    snippet: str


@dataclass(frozen=True)
class OleanStat:
    module: str
    pub_bytes: int
    priv_bytes: int
    server_bytes: int
    total_bytes: int
    congr_eq_count: int

    @property
    def pub_mb(self) -> float:
        return self.pub_bytes / 1_000_000.0

    @property
    def total_mb(self) -> float:
        return self.total_bytes / 1_000_000.0

    def to_dict(self) -> dict[str, object]:
        return {
            "module": self.module,
            "pub_bytes": self.pub_bytes,
            "priv_bytes": self.priv_bytes,
            "server_bytes": self.server_bytes,
            "total_bytes": self.total_bytes,
            "pub_mb": round(self.pub_mb, 3),
            "total_mb": round(self.total_mb, 3),
            "congr_eq_count": self.congr_eq_count,
        }


def strip_lean_comments_and_strings(src: str) -> str:
    """Replace Lean comments (`-- ...`, nested `/- ... -/`) and string literals with spaces.

    Preserves all newline characters and exact character offsets so line numbers remain
    1-to-1 with the original source text.
    """
    n = len(src)
    out: list[str] = []
    i = 0
    block_depth = 0
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue
        if ch == "-" and nxt == "-":
            out.append("  ")
            i += 2
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if ch == '"':
            out.append(" ")
            i += 1
            while i < n:
                c = src[i]
                if c == "\\" and i + 1 < n:
                    out.append(" ")
                    out.append("\n" if src[i + 1] == "\n" else " ")
                    i += 2
                    continue
                if c == '"':
                    out.append(" ")
                    i += 1
                    break
                out.append("\n" if c == "\n" else " ")
                i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _skip_ws(text: str, pos: int) -> int:
    n = len(text)
    while pos < n and text[pos] in " \t\r\n":
        pos += 1
    return pos


def _skip_balanced(text: str, pos: int, open_ch: str, close_ch: str) -> int:
    """Given `text[pos] == open_ch`, return index just after matching `close_ch` (or len)."""
    n = len(text)
    depth = 0
    while pos < n:
        c = text[pos]
        if c == open_ch:
            depth += 1
        elif c == close_ch:
            depth -= 1
            if depth == 0:
                return pos + 1
        pos += 1
    return n


def _parse_simp_bracket_span(stripped: str, pos: int) -> tuple[int, int] | None:
    """Advance past optional `simp` modifiers (`only`, `(!)`, `(+...)`, `(config := ...)`).

    Returns `(start, end)` of the `[...]` simp argument list if present, else `None`.
    """
    n = len(stripped)
    while True:
        pos = _skip_ws(stripped, pos)
        if pos >= n:
            return None
        c = stripped[pos]
        if c == "[":
            end = _skip_balanced(stripped, pos, "[", "]")
            return (pos, end)
        if c == "(":
            pos = _skip_balanced(stripped, pos, "(", ")")
            continue
        if c in "?!":
            pos += 1
            continue
        # Optional `only` keyword or `+flag` / `-flag` option token
        if stripped.startswith("only", pos) and (
            pos + 4 == n or not (stripped[pos + 4].isalnum() or stripped[pos + 4] in "_'")
        ):
            pos += 4
            continue
        if c in "+-" and pos + 1 < n and (stripped[pos + 1].isalpha() or stripped[pos + 1] == "_"):
            pos += 1
            while pos < n and (stripped[pos].isalnum() or stripped[pos] in "_'."):
                pos += 1
            continue
        return None


def find_opwp_simp_hits(src: str, rel_path: str) -> list[OpWpHit]:
    """Return all `simp`/`simpa`/`simp_all` calls in `src` whose `[...]` list mentions `OpCode.wp`."""
    if "OpCode.wp" not in src:
        return []
    stripped = strip_lean_comments_and_strings(src)
    if "OpCode.wp" not in stripped:
        return []
    orig_lines = src.splitlines()
    hits: list[OpWpHit] = []
    for m in SIMP_HEAD_RE.finditer(stripped):
        tactic = m.group(1)
        span = _parse_simp_bracket_span(stripped, m.end())
        if span is None:
            continue
        b_start, b_end = span
        bracket_body = stripped[b_start:b_end]
        op_m = OPWP_RE.search(bracket_body)
        if op_m is None:
            continue
        simp_line = stripped.count("\n", 0, m.start()) + 1
        opwp_line = stripped.count("\n", 0, b_start + op_m.start()) + 1
        snippet = orig_lines[opwp_line - 1].strip() if 0 < opwp_line <= len(orig_lines) else ""
        hits.append(
            OpWpHit(
                file=rel_path,
                line=simp_line,
                opwp_line=opwp_line,
                tactic=tactic,
                snippet=snippet,
            )
        )
    return hits


def iter_lean_files(root: Path) -> list[Path]:
    """Collect all `.lean` files under `root`, skipping build/VCS directories."""
    files: list[Path] = []
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = sorted(d for d in dirnames if d not in DEFAULT_SKIP_DIRS)
        for fn in sorted(filenames):
            if fn.endswith(".lean"):
                files.append(Path(dirpath) / fn)
    return files


def list_changed_lean_files(root: Path, base_ref: str) -> list[Path]:
    """Return `.lean` files added/copied/modified/renamed relative to `base_ref` (incl. untracked)."""
    cmd = [
        "git",
        "-C",
        str(root),
        "diff",
        "--name-only",
        "--diff-filter=ACMR",
        base_ref,
        "--",
        "*.lean",
    ]
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        raise RuntimeError(
            f"git diff against '{base_ref}' failed (exit {proc.returncode}): {proc.stderr.strip()}"
        )
    rel_paths: set[str] = {
        line.strip() for line in proc.stdout.splitlines() if line.strip().endswith(".lean")
    }
    untracked = subprocess.run(
        ["git", "-C", str(root), "ls-files", "--others", "--exclude-standard", "--", "*.lean"],
        capture_output=True,
        text=True,
        check=False,
    )
    if untracked.returncode == 0:
        for line in untracked.stdout.splitlines():
            p = line.strip()
            if p.endswith(".lean"):
                rel_paths.add(p)
    result: list[Path] = []
    for rel in sorted(rel_paths):
        full = root / rel
        if full.is_file():
            result.append(full)
    return result


def scan_opwp_in_files(root: Path, files: Iterable[Path]) -> list[OpWpHit]:
    """Scan `files` for `simp`/`simpa`/`simp_all` calls mentioning `OpCode.wp`."""
    hits: list[OpWpHit] = []
    root_resolved = root.resolve()
    for f in files:
        try:
            text = f.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        try:
            rel = f.resolve().relative_to(root_resolved).as_posix()
        except ValueError:
            rel = f.as_posix()
        hits.extend(find_opwp_simp_hits(text, rel))
    return hits


def resolve_olean_dir(
    root: Path,
    explicit_dir: Path | None = None,
    *,
    allow_warm_fallback: bool = True,
    warm_dir: Path = DEFAULT_WARM_OLEAN_DIR,
) -> Path | None:
    """Resolve `.lake/build/lib/lean` directory, optionally falling back to warm-base."""
    if explicit_dir is not None:
        return explicit_dir if explicit_dir.is_dir() else None
    local_dir = root / ".lake" / "build" / "lib" / "lean"
    if local_dir.is_dir():
        try:
            next(local_dir.rglob("*.olean"))
            return local_dir
        except StopIteration:
            pass
    if allow_warm_fallback and warm_dir.is_dir():
        return warm_dir
    return local_dir if local_dir.is_dir() else None


def scan_olean_dir(
    olean_dir: Path,
    *,
    min_pub_mb: float = 0.0,
    min_congr: int = 0,
    sort_by: str = "pub",
) -> list[OleanStat]:
    """Scan `.olean` (+ `.olean.private`, `.olean.server`) sizes and `congr_eq_*` counts."""
    stats: list[OleanStat] = []
    min_pub_bytes = int(min_pub_mb * 1_000_000.0)
    for pub_path in olean_dir.rglob("*.olean"):
        if not pub_path.is_file():
            continue
        try:
            pub_bytes = pub_path.stat().st_size
        except OSError:
            continue
        if pub_bytes < min_pub_bytes:
            continue
        priv_path = pub_path.with_name(pub_path.name + ".private")
        srv_path = pub_path.with_name(pub_path.name + ".server")
        priv_bytes = priv_path.stat().st_size if priv_path.is_file() else 0
        server_bytes = srv_path.stat().st_size if srv_path.is_file() else 0
        try:
            pub_data = pub_path.read_bytes()
        except OSError:
            continue
        congr_cnt = len(CONGR_EQ_RE.findall(pub_data))
        if congr_cnt < min_congr:
            continue
        rel = pub_path.relative_to(olean_dir).with_suffix("")
        module = ".".join(rel.parts)
        stats.append(
            OleanStat(
                module=module,
                pub_bytes=pub_bytes,
                priv_bytes=priv_bytes,
                server_bytes=server_bytes,
                total_bytes=pub_bytes + priv_bytes + server_bytes,
                congr_eq_count=congr_cnt,
            )
        )
    if sort_by == "total":
        stats.sort(key=lambda s: (-s.total_bytes, -s.pub_bytes, s.module))
    elif sort_by == "congr":
        stats.sort(key=lambda s: (-s.congr_eq_count, -s.pub_bytes, s.module))
    else:
        stats.sort(key=lambda s: (-s.pub_bytes, -s.total_bytes, s.module))
    return stats


def build_arg_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        description="Audit Lean 4 `.olean*` bloat, `congr_eq_*` counts, and `OpCode.wp` simp bombs."
    )
    p.add_argument(
        "--root",
        type=Path,
        default=Path(__file__).resolve().parent.parent,
        help="Repository root directory (default: parent of scripts/).",
    )
    p.add_argument(
        "--olean-dir",
        type=Path,
        default=None,
        help="Explicit `.lake/build/lib/lean` directory to scan.",
    )
    p.add_argument(
        "--no-warm-fallback",
        action="store_true",
        help="Do not fall back to warm-base cache if local `.lake/build/lib/lean` is absent/empty.",
    )
    p.add_argument(
        "--top",
        type=int,
        default=20,
        help="Number of top `.olean` modules to display (0 skips artifact scan; default: 20).",
    )
    p.add_argument(
        "--sort",
        choices=("pub", "total", "congr"),
        default="pub",
        help="Sort key for `.olean` report (default: pub).",
    )
    p.add_argument(
        "--min-pub-mb",
        type=float,
        default=0.0,
        help="Minimum public `.olean` size in MB to include (default: 0.0).",
    )
    p.add_argument(
        "--min-congr",
        type=int,
        default=0,
        help="Minimum `congr_eq_*` count to include (default: 0).",
    )
    p.add_argument(
        "--check-opwp",
        action="store_true",
        help="Run static scan for `simp`/`simpa`/`simp_all` mentioning `OpCode.wp`.",
    )
    p.add_argument(
        "--fail-on-opwp",
        action="store_true",
        help="Implies `--check-opwp`; exit 1 if any `OpCode.wp` simp hit is found.",
    )
    p.add_argument(
        "--base",
        type=str,
        default=None,
        help="Git ref for diff mode: only scan `.lean` files changed since `<ref>`.",
    )
    p.add_argument(
        "--json",
        action="store_true",
        help="Emit machine-readable JSON output.",
    )
    p.add_argument(
        "paths",
        nargs="*",
        type=Path,
        help="Optional explicit `.lean` files or directories to scan for `--check-opwp`.",
    )
    return p


def _collect_static_files(root: Path, base_ref: str | None, paths: Sequence[Path]) -> list[Path]:
    if paths:
        out: list[Path] = []
        for p in paths:
            full = p if p.is_absolute() else (root / p)
            if full.is_file() and full.suffix == ".lean":
                out.append(full)
            elif full.is_dir():
                out.extend(iter_lean_files(full))
        return out
    if base_ref is not None:
        return list_changed_lean_files(root, base_ref)
    return iter_lean_files(root)


def main(argv: Sequence[str] | None = None) -> int:
    args = build_arg_parser().parse_args(argv)
    root = args.root.resolve()
    check_opwp = args.check_opwp or args.fail_on_opwp or bool(args.base) or bool(args.paths)

    opwp_hits: list[OpWpHit] = []
    scanned_lean_count = 0
    if check_opwp:
        lean_files = _collect_static_files(root, args.base, args.paths)
        scanned_lean_count = len(lean_files)
        opwp_hits = scan_opwp_in_files(root, lean_files)

    olean_dir: Path | None = None
    all_stats: list[OleanStat] = []
    top_stats: list[OleanStat] = []
    if args.top > 0:
        olean_dir = resolve_olean_dir(
            root,
            args.olean_dir,
            allow_warm_fallback=not args.no_warm_fallback,
        )
        if olean_dir is not None and olean_dir.is_dir():
            all_stats = scan_olean_dir(
                olean_dir,
                min_pub_mb=args.min_pub_mb,
                min_congr=args.min_congr,
                sort_by=args.sort,
            )
            top_stats = all_stats[: args.top]

    total_pub_bytes = sum(s.pub_bytes for s in all_stats)
    total_all_bytes = sum(s.total_bytes for s in all_stats)
    total_congr = sum(s.congr_eq_count for s in all_stats)

    if args.json:
        payload = {
            "root": str(root),
            "base": args.base,
            "olean_dir": str(olean_dir) if olean_dir is not None else None,
            "olean_module_count": len(all_stats),
            "olean_total_pub_mb": round(total_pub_bytes / 1_000_000.0, 3),
            "olean_total_all_mb": round(total_all_bytes / 1_000_000.0, 3),
            "olean_total_congr_eq": total_congr,
            "top_oleans": [s.to_dict() for s in top_stats],
            "opwp_checked": check_opwp,
            "opwp_scanned_files": scanned_lean_count,
            "opwp_hit_count": len(opwp_hits),
            "opwp_hits": [asdict(h) for h in opwp_hits],
        }
        print(json.dumps(payload, indent=2))
    else:
        if args.top > 0:
            if olean_dir is None:
                print("olean scan: no .lake/build/lib/lean directory found")
            else:
                print(
                    f"olean scan: {olean_dir} ({len(all_stats)} modules, "
                    f"pub={total_pub_bytes / 1e6:.2f} MB, tot={total_all_bytes / 1e6:.2f} MB, "
                    f"congr_eq={total_congr})"
                )
                if top_stats:
                    print(f"{'Pub MB':>8} {'Tot MB':>8} {'Congr':>6}  Module")
                    for s in top_stats:
                        print(
                            f"{s.pub_mb:8.2f} {s.total_mb:8.2f} {s.congr_eq_count:6d}  {s.module}"
                        )
        if check_opwp:
            scope = f"base={args.base}" if args.base else f"{scanned_lean_count} files"
            print(f"opwp simp check ({scope}): {len(opwp_hits)} hit(s)")
            for h in opwp_hits:
                print(f"  {h.file}:{h.line} [{h.tactic}]: {h.snippet}")

    if args.fail_on_opwp and opwp_hits:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
