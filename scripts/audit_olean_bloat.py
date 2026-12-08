#!/usr/bin/env python3
"""Fast static + artifact auditor for Lean 4 `.olean*` bloat & simp bombs.

Detects four primary sources of `.olean` bloat:
  1. Static `OpCode.wp` check (`--check-opwp` / `--fail-on-opwp`): flags `simp` / `simpa` /
     `simp_all` invocations whose argument list mentions `OpCode.wp` (which forces Lean 4 to
     synthesize 67 `OpCode.wp.match_1.congr_eq_*` / `eq_*` lemmas into the module's public
     `.olean`, adding 5-10 MB per file). `dsimp` / `dsimp only` is safe and not flagged.
  2. Static `Operation.interp` check (`--check-interp-simp` / `--fail-on-interp-simp`): flags
     `simp` / `simpa` / `simp_all` invocations whose argument list mentions `Operation.interp`
     (which forces Lean 4 to synthesize up to 95 `Operation.interp.match_*.congr_eq_*` lemmas
     into the module's public `.olean`, adding ~12.5 MB per AArch64 file). `dsimp` / `dsimp only`
     and non-matching names such as `AvxOperation.interp` or `Operation.interp_mono` are ignored.
  3. Static `ArrVals.{set,get}` / `ArrayFieldTag.{elemTy,ptr}` check (`--check-arrset-simp` /
     `--fail-on-arrset-simp`): flags `simp` / `simpa` / `simp_all` invocations whose argument
     list mentions any of those 41-arm `ArrayFieldTag` matchers (which forces Lean 4 to
     synthesize 41 `congr_eq_*` lemmas into the module's public `.olean`, adding ~1-2.1 MB per
     Kissat proof file). `dsimp` / `dsimp only` and rewrite lemmas such as
     `ArrVals.get_set_of_not_mem` or `ArrayFieldTag.ptr_congr_hdr` are ignored.
     Combined convenience flags `--check-simp-bombs` / `--fail-on-simp-bombs` run all three
     static checks.
  4. Artifact scan (`--top N`, `--fresh-only`): reports top modules by public `.olean` MB,
     total `.olean*` MB (`.olean` + `.olean.private` + `.olean.server`), and `congr_eq_*`
     tag count, automatically selecting the newer `.olean` per module between local
     `.lake/build/lib/lean` and warm-base cache (unless `--olean-dir` is pinned) and flagging
     stale artifacts (`artifact_mtime < source/git mtime`, or missing source) with `[STALE]`.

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
OP_INTERP_RE = re.compile(r"(?<![A-Za-z0-9_])Operation\.interp(?![A-Za-z0-9_.'])")
ARRSET_SIMP_SUBSTRINGS = (
    "ArrVals.set",
    "ArrVals.get",
    "ArrayFieldTag.elemTy",
    "ArrayFieldTag.ptr",
)
ARRSET_SIMP_RE = re.compile(
    r"(?<![A-Za-z0-9_])"
    r"(?:ArrVals\.(?:set|get)|ArrayFieldTag\.(?:elemTy|ptr))"
    r"(?![A-Za-z0-9_.'])"
)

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
class InterpSimpHit:
    file: str
    line: int
    interp_line: int
    tactic: str
    snippet: str


@dataclass(frozen=True)
class ArrSetSimpHit:
    file: str
    line: int
    arrset_line: int
    tactic: str
    symbol: str
    snippet: str


@dataclass(frozen=True)
class OleanStat:
    module: str
    pub_bytes: int
    priv_bytes: int
    server_bytes: int
    total_bytes: int
    congr_eq_count: int
    stale: bool = False
    artifact_mtime: float = 0.0
    source_mtime: float | None = None
    source: str = "local"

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
            "stale": self.stale,
            "artifact_mtime": self.artifact_mtime,
            "source_mtime": self.source_mtime,
            "source": self.source,
        }


@dataclass(frozen=True)
class _GitFreshnessIndex:
    is_git_repo: bool
    dirty_paths: frozenset[str]
    commit_times: dict[str, int]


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


def _find_simp_hits_with_symbol(
    src: str,
    stripped: str,
    target_re: re.Pattern[str],
) -> list[tuple[int, int, str, str, str]]:
    """Return `(simp_line, target_line, tactic, symbol, snippet)` for matching `simp* [...]`."""
    orig_lines: list[str] | None = None
    hits: list[tuple[int, int, str, str, str]] = []
    for m in SIMP_HEAD_RE.finditer(stripped):
        tactic = m.group(1)
        span = _parse_simp_bracket_span(stripped, m.end())
        if span is None:
            continue
        b_start, b_end = span
        bracket_body = stripped[b_start:b_end]
        target_m = target_re.search(bracket_body)
        if target_m is None:
            continue
        if orig_lines is None:
            orig_lines = src.splitlines()
        simp_line = stripped.count("\n", 0, m.start()) + 1
        target_line = stripped.count("\n", 0, b_start + target_m.start()) + 1
        snippet = orig_lines[target_line - 1].strip() if 0 < target_line <= len(orig_lines) else ""
        hits.append((simp_line, target_line, tactic, target_m.group(0), snippet))
    return hits


def _find_simp_hits_from_stripped(
    src: str,
    stripped: str,
    target_re: re.Pattern[str],
) -> list[tuple[int, int, str, str]]:
    """Return `(simp_line, target_line, tactic, snippet)` for matching `simp* [...]` calls."""
    return [
        (simp_line, target_line, tactic, snippet)
        for simp_line, target_line, tactic, _symbol, snippet in _find_simp_hits_with_symbol(
            src, stripped, target_re
        )
    ]


def _has_arrset_substring(text: str) -> bool:
    return any(sub in text for sub in ARRSET_SIMP_SUBSTRINGS)


def find_opwp_simp_hits(src: str, rel_path: str) -> list[OpWpHit]:
    """Return all `simp`/`simpa`/`simp_all` calls in `src` whose `[...]` list mentions `OpCode.wp`."""
    if "OpCode.wp" not in src:
        return []
    stripped = strip_lean_comments_and_strings(src)
    if "OpCode.wp" not in stripped:
        return []
    return [
        OpWpHit(file=rel_path, line=line, opwp_line=t_line, tactic=tactic, snippet=snippet)
        for line, t_line, tactic, snippet in _find_simp_hits_from_stripped(src, stripped, OPWP_RE)
    ]


def find_interp_simp_hits(src: str, rel_path: str) -> list[InterpSimpHit]:
    """Return all `simp`/`simpa`/`simp_all` calls in `src` mentioning `Operation.interp`."""
    if "Operation.interp" not in src:
        return []
    stripped = strip_lean_comments_and_strings(src)
    if "Operation.interp" not in stripped:
        return []
    return [
        InterpSimpHit(file=rel_path, line=line, interp_line=t_line, tactic=tactic, snippet=snippet)
        for line, t_line, tactic, snippet in _find_simp_hits_from_stripped(
            src, stripped, OP_INTERP_RE
        )
    ]


def find_arrset_simp_hits(src: str, rel_path: str) -> list[ArrSetSimpHit]:
    """Return `simp*` calls mentioning `ArrVals.{set,get}` or `ArrayFieldTag.{elemTy,ptr}`."""
    if not _has_arrset_substring(src):
        return []
    stripped = strip_lean_comments_and_strings(src)
    if not _has_arrset_substring(stripped):
        return []
    return [
        ArrSetSimpHit(
            file=rel_path,
            line=line,
            arrset_line=t_line,
            tactic=tactic,
            symbol=symbol,
            snippet=snippet,
        )
        for line, t_line, tactic, symbol, snippet in _find_simp_hits_with_symbol(
            src, stripped, ARRSET_SIMP_RE
        )
    ]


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


def scan_simp_bombs_in_files(
    root: Path,
    files: Iterable[Path],
    *,
    check_opwp: bool = True,
    check_interp_simp: bool = True,
    check_arrset_simp: bool = True,
) -> tuple[list[OpWpHit], list[InterpSimpHit], list[ArrSetSimpHit]]:
    """Scan `files` once for `OpCode.wp`, `Operation.interp`, and `ArrVals`/`ArrayFieldTag`."""
    opwp_hits: list[OpWpHit] = []
    interp_hits: list[InterpSimpHit] = []
    arrset_hits: list[ArrSetSimpHit] = []
    if not check_opwp and not check_interp_simp and not check_arrset_simp:
        return opwp_hits, interp_hits, arrset_hits
    root_resolved = root.resolve()
    for f in files:
        try:
            text = f.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        want_opwp = check_opwp and ("OpCode.wp" in text)
        want_interp = check_interp_simp and ("Operation.interp" in text)
        want_arrset = check_arrset_simp and _has_arrset_substring(text)
        if not want_opwp and not want_interp and not want_arrset:
            continue
        try:
            rel = f.resolve().relative_to(root_resolved).as_posix()
        except ValueError:
            rel = f.as_posix()
        stripped = strip_lean_comments_and_strings(text)
        if want_opwp and "OpCode.wp" in stripped:
            for line, t_line, tactic, snippet in _find_simp_hits_from_stripped(
                text, stripped, OPWP_RE
            ):
                opwp_hits.append(
                    OpWpHit(file=rel, line=line, opwp_line=t_line, tactic=tactic, snippet=snippet)
                )
        if want_interp and "Operation.interp" in stripped:
            for line, t_line, tactic, snippet in _find_simp_hits_from_stripped(
                text, stripped, OP_INTERP_RE
            ):
                interp_hits.append(
                    InterpSimpHit(
                        file=rel, line=line, interp_line=t_line, tactic=tactic, snippet=snippet
                    )
                )
        if want_arrset and _has_arrset_substring(stripped):
            for line, t_line, tactic, symbol, snippet in _find_simp_hits_with_symbol(
                text, stripped, ARRSET_SIMP_RE
            ):
                arrset_hits.append(
                    ArrSetSimpHit(
                        file=rel,
                        line=line,
                        arrset_line=t_line,
                        tactic=tactic,
                        symbol=symbol,
                        snippet=snippet,
                    )
                )
    return opwp_hits, interp_hits, arrset_hits


def scan_opwp_in_files(root: Path, files: Iterable[Path]) -> list[OpWpHit]:
    """Scan `files` for `simp`/`simpa`/`simp_all` calls mentioning `OpCode.wp`."""
    opwp_hits, _, _ = scan_simp_bombs_in_files(
        root, files, check_opwp=True, check_interp_simp=False, check_arrset_simp=False
    )
    return opwp_hits


def scan_interp_simp_in_files(root: Path, files: Iterable[Path]) -> list[InterpSimpHit]:
    """Scan `files` for `simp`/`simpa`/`simp_all` calls mentioning `Operation.interp`."""
    _, interp_hits, _ = scan_simp_bombs_in_files(
        root, files, check_opwp=False, check_interp_simp=True, check_arrset_simp=False
    )
    return interp_hits


def scan_arrset_simp_in_files(root: Path, files: Iterable[Path]) -> list[ArrSetSimpHit]:
    """Scan `files` for `simp*` mentioning `ArrVals.{set,get}` or `ArrayFieldTag.{elemTy,ptr}`."""
    _, _, arrset_hits = scan_simp_bombs_in_files(
        root, files, check_opwp=False, check_interp_simp=False, check_arrset_simp=True
    )
    return arrset_hits


def _dir_has_olean(olean_dir: Path) -> bool:
    if not olean_dir.is_dir():
        return False
    try:
        next(olean_dir.rglob("*.olean"))
        return True
    except StopIteration:
        return False


def resolve_olean_dirs(
    root: Path,
    explicit_dir: Path | None = None,
    *,
    allow_warm_fallback: bool = True,
    warm_dir: Path = DEFAULT_WARM_OLEAN_DIR,
) -> list[tuple[str, Path]]:
    """Resolve candidate `(label, .lake/build/lib/lean)` directories for per-module merging."""
    if explicit_dir is not None:
        return [("explicit", explicit_dir)] if explicit_dir.is_dir() else []
    dirs: list[tuple[str, Path]] = []
    seen: set[Path] = set()
    local_dir = root / ".lake" / "build" / "lib" / "lean"
    if _dir_has_olean(local_dir):
        dirs.append(("local", local_dir))
        seen.add(local_dir.resolve())
    if allow_warm_fallback and warm_dir.is_dir():
        warm_resolved = warm_dir.resolve()
        if warm_resolved not in seen and _dir_has_olean(warm_dir):
            dirs.append(("warm", warm_dir))
    if not dirs and local_dir.is_dir():
        return [("local", local_dir)]
    return dirs


def resolve_olean_dir(
    root: Path,
    explicit_dir: Path | None = None,
    *,
    allow_warm_fallback: bool = True,
    warm_dir: Path = DEFAULT_WARM_OLEAN_DIR,
) -> Path | None:
    """Resolve `.lake/build/lib/lean` directory, optionally falling back to warm-base."""
    dirs = resolve_olean_dirs(
        root,
        explicit_dir,
        allow_warm_fallback=allow_warm_fallback,
        warm_dir=warm_dir,
    )
    return dirs[0][1] if dirs else None


def _load_git_freshness_index(root: Path) -> _GitFreshnessIndex:
    """Collect dirty `.lean` paths and last-commit `%ct` timestamps for tracked `.lean` files."""
    inside = subprocess.run(
        ["git", "-C", str(root), "rev-parse", "--is-inside-work-tree"],
        capture_output=True,
        text=True,
        check=False,
    )
    if inside.returncode != 0 or inside.stdout.strip() != "true":
        return _GitFreshnessIndex(False, frozenset(), {})

    dirty: set[str] = set()
    st_res = subprocess.run(
        [
            "git",
            "-C",
            str(root),
            "-c",
            "core.quotepath=false",
            "status",
            "--porcelain=v1",
            "-z",
            "-uall",
        ],
        capture_output=True,
        check=False,
    )
    if st_res.returncode == 0:
        tokens = st_res.stdout.split(b"\0")
        idx = 0
        while idx < len(tokens):
            tok = tokens[idx]
            idx += 1
            if len(tok) < 4:
                continue
            code = tok[:2].decode("utf-8", errors="replace")
            rel_s = tok[3:].decode("utf-8", errors="replace")
            dirty.add(rel_s)
            if (code[0] in ("R", "C") or code[1] in ("R", "C")) and idx < len(tokens):
                if tokens[idx]:
                    dirty.add(tokens[idx].decode("utf-8", errors="replace"))
                idx += 1

    commit_times: dict[str, int] = {}
    log_cmds = (
        [
            "git",
            "-C",
            str(root),
            "-c",
            "core.quotepath=false",
            "log",
            "--first-parent",
            "--diff-merges=first-parent",
            "--format=CT:%ct",
            "--name-only",
            "--",
            "*.lean",
        ],
        [
            "git",
            "-C",
            str(root),
            "-c",
            "core.quotepath=false",
            "log",
            "--format=CT:%ct",
            "--name-only",
            "--",
            "*.lean",
        ],
    )
    log_out = ""
    for cmd in log_cmds:
        proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
        if proc.returncode == 0:
            log_out = proc.stdout
            break
    cur_ct = 0
    for raw_ln in log_out.splitlines():
        if raw_ln.startswith("CT:"):
            ts_str = raw_ln[3:].strip()
            cur_ct = int(ts_str) if ts_str.isdigit() else 0
        elif raw_ln and raw_ln not in commit_times:
            commit_times[raw_ln] = cur_ct

    return _GitFreshnessIndex(True, frozenset(dirty), commit_times)


def _artifact_mtime(pub_path: Path) -> float:
    """Return effective `.olean` build timestamp, honoring Lake `.trace` restore times."""
    art_mtime = pub_path.stat().st_mtime
    trace_path = pub_path.with_suffix(".trace")
    if trace_path.is_file():
        try:
            art_mtime = max(art_mtime, trace_path.stat().st_mtime)
        except OSError:
            pass
    return art_mtime


def _source_freshness_mtime(
    root: Path,
    module: str,
    git_idx: _GitFreshnessIndex,
) -> tuple[bool, float | None]:
    """Return `(source_exists, reference_mtime)` for `module` under `root`."""
    rel = module.replace(".", "/") + ".lean"
    src_path = root / rel
    if not src_path.is_file():
        return (False, None)
    if (
        git_idx.is_git_repo
        and rel not in git_idx.dirty_paths
        and rel in git_idx.commit_times
    ):
        return (True, float(git_idx.commit_times[rel]))
    try:
        return (True, src_path.stat().st_mtime)
    except OSError:
        return (False, None)


def _scan_olean_dirs_internal(
    olean_dirs: Sequence[tuple[str, Path] | Path],
    *,
    min_pub_mb: float = 0.0,
    min_congr: int = 0,
    sort_by: str = "pub",
    source_root: Path | None = None,
    fresh_only: bool = False,
) -> tuple[list[OleanStat], int]:
    """Scan one or more `.lake/build/lib/lean` dirs, selecting the newer `.olean` per module."""
    chosen: dict[str, tuple[Path, float, str]] = {}
    for idx, item in enumerate(olean_dirs):
        if isinstance(item, tuple):
            label, d = item
        else:
            label, d = (f"dir{idx}", item)
        if not d.is_dir():
            continue
        for pub_path in d.rglob("*.olean"):
            if not pub_path.is_file():
                continue
            try:
                art_mtime = _artifact_mtime(pub_path)
            except OSError:
                continue
            rel = pub_path.relative_to(d).with_suffix("")
            module = ".".join(rel.parts)
            prev = chosen.get(module)
            if prev is None or art_mtime > prev[1]:
                chosen[module] = (pub_path, art_mtime, label)

    git_idx = (
        _load_git_freshness_index(source_root)
        if source_root is not None
        else _GitFreshnessIndex(False, frozenset(), {})
    )
    stats: list[OleanStat] = []
    stale_count = 0
    min_pub_bytes = int(min_pub_mb * 1_000_000.0)
    for module, (pub_path, art_mtime, label) in chosen.items():
        if source_root is not None:
            src_exists, src_mtime = _source_freshness_mtime(source_root, module, git_idx)
            is_stale = (not src_exists) or (src_mtime is not None and art_mtime < src_mtime)
        else:
            src_mtime = None
            is_stale = False
        if is_stale:
            stale_count += 1
            if fresh_only:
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
        stats.append(
            OleanStat(
                module=module,
                pub_bytes=pub_bytes,
                priv_bytes=priv_bytes,
                server_bytes=server_bytes,
                total_bytes=pub_bytes + priv_bytes + server_bytes,
                congr_eq_count=congr_cnt,
                stale=is_stale,
                artifact_mtime=art_mtime,
                source_mtime=src_mtime,
                source=label,
            )
        )
    if sort_by == "total":
        stats.sort(key=lambda s: (-s.total_bytes, -s.pub_bytes, s.module))
    elif sort_by == "congr":
        stats.sort(key=lambda s: (-s.congr_eq_count, -s.pub_bytes, s.module))
    else:
        stats.sort(key=lambda s: (-s.pub_bytes, -s.total_bytes, s.module))
    return stats, stale_count


def scan_olean_dirs(
    olean_dirs: Sequence[tuple[str, Path] | Path],
    *,
    min_pub_mb: float = 0.0,
    min_congr: int = 0,
    sort_by: str = "pub",
    source_root: Path | None = None,
    fresh_only: bool = False,
) -> list[OleanStat]:
    """Scan `.olean*` sizes and `congr_eq_*` counts, preferring the newer artifact per module."""
    stats, _ = _scan_olean_dirs_internal(
        olean_dirs,
        min_pub_mb=min_pub_mb,
        min_congr=min_congr,
        sort_by=sort_by,
        source_root=source_root,
        fresh_only=fresh_only,
    )
    return stats


def scan_olean_dir(
    olean_dir: Path,
    *,
    min_pub_mb: float = 0.0,
    min_congr: int = 0,
    sort_by: str = "pub",
    source_root: Path | None = None,
    fresh_only: bool = False,
) -> list[OleanStat]:
    """Scan `.olean` (+ `.olean.private`, `.olean.server`) sizes and `congr_eq_*` counts."""
    return scan_olean_dirs(
        [("explicit", olean_dir)],
        min_pub_mb=min_pub_mb,
        min_congr=min_congr,
        sort_by=sort_by,
        source_root=source_root,
        fresh_only=fresh_only,
    )


def build_arg_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        description=(
            "Audit Lean 4 `.olean*` bloat, `congr_eq_*` counts, and "
            "`OpCode.wp` / `Operation.interp` / `ArrVals` / `ArrayFieldTag` simp bombs."
        )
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
        "--warm-dir",
        type=Path,
        default=DEFAULT_WARM_OLEAN_DIR,
        help="Warm-base `.lake/build/lib/lean` directory for fallback/freshness merging.",
    )
    p.add_argument(
        "--no-warm-fallback",
        action="store_true",
        help="Do not fall back to warm-base cache if local `.lake/build/lib/lean` is absent/empty.",
    )
    p.add_argument(
        "--fresh-only",
        action="store_true",
        help="Exclude stale `.olean` modules (`artifact_mtime < source/git mtime` or missing source).",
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
        "--check-interp-simp",
        action="store_true",
        help="Run static scan for `simp`/`simpa`/`simp_all` mentioning `Operation.interp`.",
    )
    p.add_argument(
        "--fail-on-interp-simp",
        action="store_true",
        help="Implies `--check-interp-simp`; exit 1 if any `Operation.interp` simp hit is found.",
    )
    p.add_argument(
        "--check-arrset-simp",
        action="store_true",
        help=(
            "Run static scan for `simp`/`simpa`/`simp_all` mentioning "
            "`ArrVals.{set,get}` or `ArrayFieldTag.{elemTy,ptr}`."
        ),
    )
    p.add_argument(
        "--fail-on-arrset-simp",
        action="store_true",
        help=(
            "Implies `--check-arrset-simp`; exit 1 if any `ArrVals.{set,get}` or "
            "`ArrayFieldTag.{elemTy,ptr}` simp hit is found."
        ),
    )
    p.add_argument(
        "--check-simp-bombs",
        action="store_true",
        help=(
            "Run static scans for `OpCode.wp`, `Operation.interp`, and "
            "`ArrVals`/`ArrayFieldTag` simp bombs."
        ),
    )
    p.add_argument(
        "--fail-on-simp-bombs",
        action="store_true",
        help=(
            "Implies `--check-simp-bombs`; exit 1 if any `OpCode.wp`, `Operation.interp`, "
            "or `ArrVals`/`ArrayFieldTag` simp hit is found."
        ),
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
        help="Optional explicit `.lean` files or directories to scan for simp bombs.",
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
    has_explicit_static = (
        args.check_opwp
        or args.fail_on_opwp
        or args.check_interp_simp
        or args.fail_on_interp_simp
        or args.check_arrset_simp
        or args.fail_on_arrset_simp
        or args.check_simp_bombs
        or args.fail_on_simp_bombs
    )
    implicit_static = (not has_explicit_static) and (args.base is not None or bool(args.paths))
    check_opwp = (
        args.check_opwp
        or args.fail_on_opwp
        or args.check_simp_bombs
        or args.fail_on_simp_bombs
        or implicit_static
    )
    check_interp_simp = (
        args.check_interp_simp
        or args.fail_on_interp_simp
        or args.check_simp_bombs
        or args.fail_on_simp_bombs
        or implicit_static
    )
    check_arrset_simp = (
        args.check_arrset_simp
        or args.fail_on_arrset_simp
        or args.check_simp_bombs
        or args.fail_on_simp_bombs
        or implicit_static
    )
    fail_opwp = args.fail_on_opwp or args.fail_on_simp_bombs
    fail_interp_simp = args.fail_on_interp_simp or args.fail_on_simp_bombs
    fail_arrset_simp = args.fail_on_arrset_simp or args.fail_on_simp_bombs

    opwp_hits: list[OpWpHit] = []
    interp_simp_hits: list[InterpSimpHit] = []
    arrset_simp_hits: list[ArrSetSimpHit] = []
    scanned_lean_count = 0
    if check_opwp or check_interp_simp or check_arrset_simp:
        lean_files = _collect_static_files(root, args.base, args.paths)
        scanned_lean_count = len(lean_files)
        opwp_hits, interp_simp_hits, arrset_simp_hits = scan_simp_bombs_in_files(
            root,
            lean_files,
            check_opwp=check_opwp,
            check_interp_simp=check_interp_simp,
            check_arrset_simp=check_arrset_simp,
        )

    olean_dirs: list[tuple[str, Path]] = []
    all_stats: list[OleanStat] = []
    top_stats: list[OleanStat] = []
    total_stale = 0
    if args.top > 0:
        olean_dirs = resolve_olean_dirs(
            root,
            args.olean_dir,
            allow_warm_fallback=not args.no_warm_fallback,
            warm_dir=args.warm_dir,
        )
        if olean_dirs:
            all_stats, total_stale = _scan_olean_dirs_internal(
                olean_dirs,
                min_pub_mb=args.min_pub_mb,
                min_congr=args.min_congr,
                sort_by=args.sort,
                source_root=root,
                fresh_only=args.fresh_only,
            )
            top_stats = all_stats[: args.top]

    total_pub_bytes = sum(s.pub_bytes for s in all_stats)
    total_all_bytes = sum(s.total_bytes for s in all_stats)
    total_congr = sum(s.congr_eq_count for s in all_stats)

    if args.json:
        payload = {
            "root": str(root),
            "base": args.base,
            "olean_dir": str(olean_dirs[0][1]) if olean_dirs else None,
            "olean_dirs": [str(d) for _, d in olean_dirs],
            "fresh_only": args.fresh_only,
            "olean_module_count": len(all_stats),
            "olean_stale_count": total_stale,
            "olean_total_pub_mb": round(total_pub_bytes / 1_000_000.0, 3),
            "olean_total_all_mb": round(total_all_bytes / 1_000_000.0, 3),
            "olean_total_congr_eq": total_congr,
            "top_oleans": [s.to_dict() for s in top_stats],
            "opwp_checked": check_opwp,
            "opwp_scanned_files": scanned_lean_count if check_opwp else 0,
            "opwp_hit_count": len(opwp_hits),
            "opwp_hits": [asdict(h) for h in opwp_hits],
            "interp_simp_checked": check_interp_simp,
            "interp_simp_scanned_files": scanned_lean_count if check_interp_simp else 0,
            "interp_simp_hit_count": len(interp_simp_hits),
            "interp_simp_hits": [asdict(h) for h in interp_simp_hits],
            "arrset_simp_checked": check_arrset_simp,
            "arrset_simp_scanned_files": scanned_lean_count if check_arrset_simp else 0,
            "arrset_simp_hit_count": len(arrset_simp_hits),
            "arrset_simp_hits": [asdict(h) for h in arrset_simp_hits],
            "simp_bombs_scanned_files": scanned_lean_count,
            "simp_bombs_hit_count": (
                len(opwp_hits) + len(interp_simp_hits) + len(arrset_simp_hits)
            ),
        }
        print(json.dumps(payload, indent=2))
    else:
        if args.top > 0:
            if not olean_dirs:
                print("olean scan: no .lake/build/lib/lean directory found")
            else:
                dirs_desc = " + ".join(str(d) for _, d in olean_dirs)
                stale_desc = (
                    f"skipped_stale={total_stale}" if args.fresh_only else f"stale={total_stale}"
                )
                print(
                    f"olean scan: {dirs_desc} ({len(all_stats)} modules, "
                    f"pub={total_pub_bytes / 1e6:.2f} MB, tot={total_all_bytes / 1e6:.2f} MB, "
                    f"congr_eq={total_congr}, {stale_desc})"
                )
                if top_stats:
                    print(f"{'Pub MB':>8} {'Tot MB':>8} {'Congr':>6}  Module")
                    for s in top_stats:
                        stale_tag = " [STALE]" if s.stale else ""
                        print(
                            f"{s.pub_mb:8.2f} {s.total_mb:8.2f} {s.congr_eq_count:6d}  "
                            f"{s.module}{stale_tag}"
                        )
        if check_opwp:
            scope = f"base={args.base}" if args.base else f"{scanned_lean_count} files"
            print(f"opwp simp check ({scope}): {len(opwp_hits)} hit(s)")
            for h in opwp_hits:
                print(f"  {h.file}:{h.line} [{h.tactic}]: {h.snippet}")
        if check_interp_simp:
            scope = f"base={args.base}" if args.base else f"{scanned_lean_count} files"
            print(f"Operation.interp simp check ({scope}): {len(interp_simp_hits)} hit(s)")
            for h in interp_simp_hits:
                print(f"  {h.file}:{h.line} [{h.tactic}]: {h.snippet}")
        if check_arrset_simp:
            scope = f"base={args.base}" if args.base else f"{scanned_lean_count} files"
            print(
                f"ArrVals/ArrayFieldTag simp check ({scope}): {len(arrset_simp_hits)} hit(s)"
            )
            for h in arrset_simp_hits:
                print(f"  {h.file}:{h.line} [{h.tactic}]: {h.snippet}")

    if (
        (fail_opwp and opwp_hits)
        or (fail_interp_simp and interp_simp_hits)
        or (fail_arrset_simp and arrset_simp_hits)
    ):
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
