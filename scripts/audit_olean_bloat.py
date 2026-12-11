#!/usr/bin/env python3
"""Fast static + artifact auditor for Lean 4 `.olean*` bloat, census & regressions.

Provides five bloat diagnostics and CI regression guards:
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
  4. Census-driven split/matcher bomb check (`--check-split-bombs` / `--fail-on-split-bombs`):
     discovers large (`>= K` arms) or string-literal-pattern matcher definitions directly from
     the `.olean` + `.olean.private` census (no hardcoded internals) and flags `simp* [f]`,
     `delta f.match_N`, and `split` (after unfolding/rewriting `f`) in `.lean` files.
  5. Artifact scan (`--top N`, default fresh-only via `--fresh-only` / `--no-fresh-only` /
     `--include-stale`) and constant-level `.olean` census (`--census`, enabled by default
     when `--top > 0`): multi-part `.olean` / `.olean.server` / `.olean.private` reader
     reporting `match_N.eq_*`, `congr_eq_*`, `splitter`, `f.eq_*`, `match_N`, and `_proof_N`
     counts and `Expr.numObjs` totals split public/private, per-matcher-root duplication, and
     `--fail-on-pub-regression <MB> --base <ref>` scoped to `git diff` Lake reverse-deps.

Supports `--base <ref>` git-diff scoping and `--json` output for CI / preflight integration.
"""

from __future__ import annotations

import argparse
import bisect
import collections
import json
import multiprocessing
import os
import re
import struct
import subprocess
import sys
from concurrent.futures import ProcessPoolExecutor
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Iterable, Mapping, Sequence

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

from _common import (  # noqa: E402
    GitFreshnessIndex,
    artifact_mtime,
    load_git_freshness_index,
    resolve_warm_main_wt,
    source_freshness_mtime,
    strip_lean_comments_and_strings,
)
from lean_imports import (  # noqa: E402
    classify_git_edit_kind,
    collect_lean_rdeps,
    list_lean_files,
    rel_path_to_mod,
)

GIT_SUBPROCESS_TIMEOUT_SEC: float = 30.0


def _default_warm_olean_dir() -> Path:
    return resolve_warm_main_wt() / ".lake" / "build" / "lib" / "lean"


_INITIAL_DEFAULT_WARM_OLEAN_DIR = _default_warm_olean_dir()
DEFAULT_WARM_OLEAN_DIR = _INITIAL_DEFAULT_WARM_OLEAN_DIR


def _resolve_warm_olean_default(warm_dir: Path | None) -> Path:
    if warm_dir is not None:
        return warm_dir
    if DEFAULT_WARM_OLEAN_DIR != _INITIAL_DEFAULT_WARM_OLEAN_DIR:
        return DEFAULT_WARM_OLEAN_DIR
    return _default_warm_olean_dir()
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
EQ_SUFFIX_RE = re.compile(r"^(?:congr_eq|eq)_(\d+)$")
IDENT_TOKEN_RE = re.compile(
    r"(?:_root_\.)?([A-Za-z_][A-Za-z0-9_'?!]*(?:\.[A-Za-z_][A-Za-z0-9_'?!]*)*)"
)
DELTA_TACTIC_RE = re.compile(r"(?<![A-Za-z0-9_.])delta(?![A-Za-z0-9_'])([^\n;·⊢]*)")
SPLIT_TACTIC_RE = re.compile(r"(?<![A-Za-z0-9_.])split(?![A-Za-z0-9_'])")
SPLIT_CONTEXT_KW_RE = re.compile(
    r"(?<![A-Za-z0-9_.])(unfold|dsimp|rw)(?![A-Za-z0-9_'])([^\n;·⊢]*)"
)
DECL_START_RE = re.compile(
    r"(?m)^(?:@[A-Za-z0-9_.\[\] ,:=]+\s+)*"
    r"(?:(?:public|private|protected|noncomputable|partial|unsafe|local|scoped|meta)\s+)*"
    r"(?:theorem|lemma|def|abbrev|instance|example)\b"
    r"(?:\s+([A-Za-z_][A-Za-z0-9_.'?!]*))?"
)
SIMPLE_IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_'?!]*")
LOCAL_LET_RE = re.compile(
    r"(?<![A-Za-z0-9_.'])(?:let(?:\s+rec)?|let_fun|letI)\s+([A-Za-z_][A-Za-z0-9_'?!]*)(?![A-Za-z0-9_.'])"
)
LOCAL_TUPLE_BINDER_RE = re.compile(
    r"(?<![A-Za-z0-9_.'])(?:let|obtain|rcases)\s+[^:=\n]*?⟨([^⟩\n]+)⟩"
)
LOCAL_HAVE_RE = re.compile(
    r"(?<![A-Za-z0-9_.'])(?:have|haveI|suffices)\s+([A-Za-z_][A-Za-z0-9_'?!]*)\s*(?::|:=|←)"
)
LOCAL_INTRO_RE = re.compile(
    r"(?<![A-Za-z0-9_.'])(?:intro|intros)\s+([^\n;·⊢:=]+)"
)
LOCAL_PARAM_RE = re.compile(
    r"[\(\{]\s*([A-Za-z_][A-Za-z0-9_'?!]*(?:\s+[A-Za-z_][A-Za-z0-9_'?!]*)*)\s*:"
)
LOCAL_FUN_RE = re.compile(
    r"(?<![A-Za-z0-9_.'])(?:fun|λ)\s+([A-Za-z_][A-Za-z0-9_'?!]*(?:\s+[A-Za-z_][A-Za-z0-9_'?!]*)*)\s*=>"
)

CENSUS_CLASSES: tuple[str, ...] = (
    "match_eq",
    "congr_eq",
    "splitter",
    "eqn",
    "match",
    "_proof_N",
    "other",
)
REALIZED_CLASSES: frozenset[str] = frozenset({"congr_eq", "splitter", "match_eq"})
DEFAULT_SPLIT_BOMB_MIN_ARMS = 16
GENERIC_SINGLE_SEGMENTS: frozenset[str] = frozenset({
    "aux",
    "beq",
    "decEq",
    "elemTy",
    "eval",
    "get",
    "go",
    "interp",
    "loop",
    "ptr",
    "repr",
    "set",
    "step",
    "toExpr",
    "wp",
})
STRING_PATTERN_CONSTS: frozenset[str] = frozenset({
    "String.decEq",
    "instBEqString",
    "String.beq",
})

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
class SplitBombHit:
    file: str
    line: int
    tactic: str
    symbol: str
    root: str
    max_arms: int
    has_str_lit: bool
    snippet: str


@dataclass(frozen=True)
class MatcherRootCensus:
    root: str
    modules: int
    pub_consts: int
    pub_objs: int
    priv_consts: int
    priv_objs: int
    est_pub_mb: float
    est_priv_mb: float
    max_arms: int
    has_str_lit: bool

    def to_dict(self) -> dict[str, object]:
        return {
            "root": self.root,
            "modules": self.modules,
            "duplication": self.modules,
            "pub_consts": self.pub_consts,
            "pub_objs": self.pub_objs,
            "priv_consts": self.priv_consts,
            "priv_objs": self.priv_objs,
            "est_pub_mb": round(self.est_pub_mb, 3),
            "est_priv_mb": round(self.est_priv_mb, 3),
            "max_arms": self.max_arms,
            "has_str_lit": self.has_str_lit,
        }


@dataclass(frozen=True)
class CensusSummary:
    module_count: int
    binary_module_count: int
    pub_consts: int
    pub_objs: int
    priv_consts: int
    priv_objs: int
    pub_classes: dict[str, dict[str, object]]
    priv_classes: dict[str, dict[str, object]]
    roots: list[MatcherRootCensus]

    def to_dict(self, *, top_n: int = 0) -> dict[str, object]:
        shown_roots = self.roots if top_n <= 0 else self.roots[:top_n]
        return {
            "module_count": self.module_count,
            "binary_module_count": self.binary_module_count,
            "pub_consts": self.pub_consts,
            "pub_objs": self.pub_objs,
            "priv_consts": self.priv_consts,
            "priv_objs": self.priv_objs,
            "pub_classes": self.pub_classes,
            "priv_classes": self.priv_classes,
            "root_count": len(self.roots),
            "top_roots": [r.to_dict() for r in shown_roots],
        }


KRAKEN_EXCLUDE_DIRS: frozenset[str] = frozenset({"Kraken", "archive"})


def _is_excluded_kraken_rel(rel_posix: str) -> bool:
    """Return True for Kraken/ or archive/ paths excluded from LeanQbe bomb checks."""
    norm = rel_posix.lstrip("./")
    if not norm:
        return False
    parts = norm.split("/")
    top = parts[0]
    return top in KRAKEN_EXCLUDE_DIRS or (len(parts) == 1 and top.startswith("Kraken"))


def _reg_item_dict(mod: str, cur_b: int, base_b: int | None, delta: int, src: str, k: str) -> dict[str, object]:
    return {
        "module": mod,
        f"cur_{k}_bytes": cur_b,
        f"base_{k}_bytes": base_b,
        "delta_bytes": delta,
        "delta_mb": round(delta / 1_000_000.0, 3),
        "source": src,
    }


@dataclass(frozen=True)
class PubRegressionItem:
    module: str
    cur_pub_bytes: int
    base_pub_bytes: int | None
    delta_bytes: int
    source: str

    def to_dict(self) -> dict[str, object]:
        return _reg_item_dict(self.module, self.cur_pub_bytes, self.base_pub_bytes, self.delta_bytes, self.source, "pub")


@dataclass(frozen=True)
class PrivRegressionItem:
    """Per-module `.olean.private` delta for `check_priv_regression`."""

    module: str
    cur_priv_bytes: int
    base_priv_bytes: int | None
    delta_bytes: int
    source: str

    def to_dict(self) -> dict[str, object]:
        return _reg_item_dict(self.module, self.cur_priv_bytes, self.base_priv_bytes, self.delta_bytes, self.source, "priv")


@dataclass(frozen=True)
class _RegressionReportBase:
    base_ref: str
    threshold_mb: float
    rdeps_count: int
    checked_count: int
    unbaselined_count: int
    baseline_kind: str
    total_delta_bytes: int
    max_delta_bytes: int
    exceeded: bool

    @property
    def total_delta_mb(self) -> float:
        return self.total_delta_bytes / 1_000_000.0

    def to_dict(self, *, top_n: int = 20) -> dict[str, object]:
        shown = self.items if top_n <= 0 else self.items[:top_n]
        return {
            "base_ref": self.base_ref,
            "threshold_mb": self.threshold_mb,
            "rdeps_count": self.rdeps_count,
            "checked_count": self.checked_count,
            "unbaselined_count": self.unbaselined_count,
            "baseline_kind": self.baseline_kind,
            "total_delta_bytes": self.total_delta_bytes,
            "total_delta_mb": round(self.total_delta_mb, 3),
            "max_delta_mb": round(self.max_delta_bytes / 1_000_000.0, 3),
            "exceeded": self.exceeded,
            "items": [it.to_dict() for it in shown],
        }


@dataclass(frozen=True)
class PubRegressionReport(_RegressionReportBase):
    items: list[PubRegressionItem] = field(default_factory=list)


@dataclass(frozen=True)
class PrivRegressionReport(_RegressionReportBase):
    """Aggregate `.olean.private` size ratchet report across changed Lean rdeps."""

    items: list[PrivRegressionItem] = field(default_factory=list)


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
    pub_consts: int = 0
    pub_objs: int = 0
    priv_consts: int = 0
    priv_objs: int = 0
    realized_pub_mb: float = 0.0
    realized_priv_mb: float = 0.0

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
            "pub_consts": self.pub_consts,
            "pub_objs": self.pub_objs,
            "priv_consts": self.priv_consts,
            "priv_objs": self.priv_objs,
            "realized_pub_mb": round(self.realized_pub_mb, 3),
            "realized_priv_mb": round(self.realized_priv_mb, 3),
        }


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


def iter_lean_files(
    root: Path,
    *,
    exclude_kraken: bool = False,
) -> list[Path]:
    """Collect all `.lean` files under `root`, skipping build/VCS (and optional Kraken/archive)."""
    files: list[Path] = []
    root_resolved = root.resolve()
    for dirpath, dirnames, filenames in os.walk(root):
        skip_dirs = set(DEFAULT_SKIP_DIRS)
        if exclude_kraken and Path(dirpath).resolve() == root_resolved:
            skip_dirs.update(KRAKEN_EXCLUDE_DIRS)
        dirnames[:] = sorted(d for d in dirnames if d not in skip_dirs)
        at_root = exclude_kraken and Path(dirpath).resolve() == root_resolved
        for fn in sorted(filenames):
            if fn.endswith(".lean") and not (at_root and fn.startswith("Kraken")):
                files.append(Path(dirpath) / fn)
    return files


def list_changed_lean_files(
    root: Path,
    base_ref: str,
    *,
    exclude_kraken: bool = False,
) -> list[Path]:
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
    proc = subprocess.run(
        cmd,
        capture_output=True,
        text=True,
        check=False,
        timeout=GIT_SUBPROCESS_TIMEOUT_SEC,
    )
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
        timeout=GIT_SUBPROCESS_TIMEOUT_SEC,
    )
    if untracked.returncode == 0:
        for line in untracked.stdout.splitlines():
            p = line.strip()
            if p.endswith(".lean"):
                rel_paths.add(p)
    result: list[Path] = []
    for rel in sorted(rel_paths):
        if exclude_kraken and _is_excluded_kraken_rel(rel):
            continue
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
    if not (check_opwp or check_interp_simp or check_arrset_simp):
        return opwp_hits, interp_hits, arrset_hits
    root_resolved = root.resolve()
    for f in files:
        try:
            text = f.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        w_opwp = check_opwp and ("OpCode.wp" in text)
        w_interp = check_interp_simp and ("Operation.interp" in text)
        w_arr = check_arrset_simp and _has_arrset_substring(text)
        if not (w_opwp or w_interp or w_arr):
            continue
        try:
            rel = f.resolve().relative_to(root_resolved).as_posix()
        except ValueError:
            rel = f.as_posix()
        stripped = strip_lean_comments_and_strings(text)
        if w_opwp and "OpCode.wp" in stripped:
            opwp_hits.extend(
                OpWpHit(file=rel, line=ln, opwp_line=tl, tactic=tac, snippet=sn)
                for ln, tl, tac, sn in _find_simp_hits_from_stripped(text, stripped, OPWP_RE)
            )
        if w_interp and "Operation.interp" in stripped:
            interp_hits.extend(
                InterpSimpHit(file=rel, line=ln, interp_line=tl, tactic=tac, snippet=sn)
                for ln, tl, tac, sn in _find_simp_hits_from_stripped(text, stripped, OP_INTERP_RE)
            )
        if w_arr and _has_arrset_substring(stripped):
            arrset_hits.extend(
                ArrSetSimpHit(file=rel, line=ln, arrset_line=tl, tactic=tac, symbol=sym, snippet=sn)
                for ln, tl, tac, sym, sn in _find_simp_hits_with_symbol(
                    text, stripped, ARRSET_SIMP_RE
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


def _iter_olean_files(olean_dir: Path):
    """Yield non-symlink `*.olean` files under `olean_dir` using iterative `os.scandir`."""
    if not olean_dir.is_dir():
        return
    stack: list[Path] = [olean_dir]
    while stack:
        cur = stack.pop()
        try:
            with os.scandir(cur) as it:
                entries = sorted(it, key=lambda e: e.name)
        except OSError:
            continue
        for entry in entries:
            try:
                if entry.is_symlink():
                    continue
                if entry.is_dir(follow_symlinks=False):
                    stack.append(Path(entry.path))
                elif entry.name.endswith(".olean") and entry.is_file(follow_symlinks=False):
                    yield Path(entry.path)
            except OSError:
                continue


def _dir_has_olean(olean_dir: Path) -> bool:
    return next(_iter_olean_files(olean_dir), None) is not None


def resolve_olean_dirs(
    root: Path,
    explicit_dir: Path | None = None,
    *,
    allow_warm_fallback: bool = True,
    warm_dir: Path | None = None,
) -> list[tuple[str, Path]]:
    """Resolve candidate `(label, .lake/build/lib/lean)` directories for per-module merging."""
    if explicit_dir is not None:
        return [("explicit", explicit_dir)] if explicit_dir.is_dir() else []
    resolved_warm_input = _resolve_warm_olean_default(warm_dir)
    dirs: list[tuple[str, Path]] = []
    seen: set[Path] = set()
    local_dir = root / ".lake" / "build" / "lib" / "lean"
    if _dir_has_olean(local_dir):
        dirs.append(("local", local_dir))
        seen.add(local_dir.resolve())
    if allow_warm_fallback and resolved_warm_input.is_dir():
        warm_resolved = resolved_warm_input.resolve()
        if warm_resolved not in seen and _dir_has_olean(resolved_warm_input):
            dirs.append(("warm", resolved_warm_input))
    if not dirs and local_dir.is_dir():
        return [("local", local_dir)]
    return dirs


def resolve_olean_dir(
    root: Path,
    explicit_dir: Path | None = None,
    *,
    allow_warm_fallback: bool = True,
    warm_dir: Path | None = None,
) -> Path | None:
    """Resolve `.lake/build/lib/lean` directory, optionally falling back to warm-base."""
    dirs = resolve_olean_dirs(
        root,
        explicit_dir,
        allow_warm_fallback=allow_warm_fallback,
        warm_dir=warm_dir,
    )
    return dirs[0][1] if dirs else None


def _map_workers(
    fn,
    items: Sequence,
    *,
    max_workers: int = 48,
    threshold: int = 32,
    chunksize: int = 32,
) -> list:
    """Map `fn` across `items` using a Linux `fork` pool when large enough, else inline."""
    import threading

    if (
        len(items) < threshold
        or threading.active_count() > 1
        or "fork" not in multiprocessing.get_all_start_methods()
    ):
        return [fn(item) for item in items]
    workers = min(max_workers, os.cpu_count() or 1)
    if workers <= 1:
        return [fn(item) for item in items]
    ctx = multiprocessing.get_context("fork")
    with ProcessPoolExecutor(max_workers=workers, mp_context=ctx) as pool:
        return list(pool.map(fn, items, chunksize=chunksize))


def _parse_olean_header(buf: bytes) -> tuple[int, int, int] | None:
    """Parse `(version, base_addr, root_ptr)` from a Lean 4 `.olean*` header, or `None`."""
    if len(buf) < 96 or buf[:5] != b"olean":
        return None
    ver = buf[5]
    if ver == 2:
        base_addr, root = struct.unpack_from("<QQ", buf, 80)
        return (ver, base_addr, root)
    if ver in (3, 4) and len(buf) >= 104:
        base_addr, _sz, root = struct.unpack_from("<QQQ", buf, 80)
        return (ver, base_addr, root)
    return None


def classify_constant_name(name: str) -> str:
    """Classify a Lean constant name into realized-bloat census buckets."""
    last = name.rsplit(".", 1)[-1]
    if "congr_eq" in name:
        return "congr_eq"
    if ".splitter" in name:
        return "splitter"
    if ".match_" in name:
        return "match_eq" if last.startswith("eq_") else "match"
    if last.startswith("_proof_"):
        return "_proof_N"
    if last.startswith("eq_") or last in ("eq_def", "eq_unfold"):
        return "eqn"
    return "other"


def extract_matcher_root(name: str) -> str | None:
    """Return normalized matcher root `<decl>` for `<...>.match_<N>...`, else `None`."""
    if ".match_" not in name:
        return None
    root_name = name.split(".match_", 1)[0]
    if root_name.startswith("_private.") and ".0." in root_name:
        root_name = root_name.split(".0.", 1)[1]
    return root_name


def _strip_private_prefix(name: str) -> str:
    if name.startswith("_private.") and ".0." in name:
        return name.split(".0.", 1)[1]
    return name


class _OleanPartsReader:
    """Multi-part `.olean` / `.olean.server` / `.olean.private` compacted-region reader."""

    def __init__(self, parts: list[tuple[str, bytes, memoryview, int, int, int]]) -> None:
        self.parts = parts
        self._nparts = len(parts)
        self._b0, self._q0, self._lo0, self._hi0, _ = parts[0][1:]
        if self._nparts >= 2:
            self._b1, self._q1, self._lo1, self._hi1, _ = parts[1][1:]
        if self._nparts >= 3:
            self._b2, self._q2, self._lo2, self._hi2, _ = parts[2][1:]
        self._name_cache: dict[int, str] = {}

    @classmethod
    def from_pub_path(cls, pub_path: Path) -> tuple[_OleanPartsReader | None, bytes]:
        """Load `.olean` (+ `.server`, `.private` if present) and return `(reader, pub_bytes)`."""
        parts: list[tuple[str, bytes, memoryview, int, int, int]] = []
        pub_data = b""
        for sfx in ("", ".server", ".private"):
            p = pub_path if not sfx else pub_path.with_name(pub_path.name + sfx)
            if not p.is_file():
                continue
            try:
                buf = p.read_bytes()
            except OSError:
                continue
            if not sfx:
                pub_data = buf
            hdr = _parse_olean_header(buf)
            if hdr is None:
                continue
            _, base_addr, root = hdr
            parts.append((sfx or ".olean", buf, memoryview(buf).cast("Q"), base_addr, base_addr + len(buf), root))
        if not parts:
            return (None, pub_data)
        return (cls(parts), pub_data)

    def resolve(self, ptr: int) -> tuple[bytes, memoryview, int] | None:
        if (ptr & 1) or (ptr & 7):
            return None
        if self._lo0 <= ptr <= self._hi0 - 8:
            return (self._b0, self._q0, ptr - self._lo0)
        if self._nparts >= 3 and self._lo2 <= ptr <= self._hi2 - 8:
            return (self._b2, self._q2, ptr - self._lo2)
        if self._nparts >= 2 and self._lo1 <= ptr <= self._hi1 - 8:
            return (self._b1, self._q1, ptr - self._lo1)
        return None

    def read_string(self, ptr: int) -> str:
        resolved = self.resolve(ptr)
        if resolved is None:
            return ""
        buf, q, off = resolved
        if off + 32 > len(buf):
            return ""
        sz = q[(off >> 3) + 1]
        end = min(len(buf), off + 32 + max(0, sz - 1))
        return buf[off + 32 : end].decode("utf-8", "replace")

    def read_name(self, ptr: int) -> str:
        if ptr & 1:
            return ""
        cached = self._name_cache.get(ptr)
        if cached is not None:
            return cached
        chain: list[tuple[int, str]] = []
        cur = ptr
        base_str = ""
        seen: set[int] = set()
        while not (cur & 1):
            cached = self._name_cache.get(cur)
            if cached is not None:
                base_str = cached
                break
            if cur in seen:
                break
            seen.add(cur)
            resolved = self.resolve(cur)
            if resolved is None:
                break
            buf, q, off = resolved
            if off + 24 > len(buf):
                break
            tag = buf[off + 7]
            qi = off >> 3
            pre = q[qi + 1]
            arg = q[qi + 2]
            if tag == 1:
                seg = self.read_string(arg)
            elif tag == 2:
                seg = str(arg >> 1) if (arg & 1) else "BIG"
            else:
                break
            chain.append((cur, seg))
            cur = pre
        acc = base_str
        for node_ptr, seg in reversed(chain):
            acc = f"{acc}.{seg}" if acc else seg
            self._name_cache[node_ptr] = acc
        return acc

    def expr_num_objs(self, root_ptr: int) -> int:
        """Exact `Lean.Expr.numObjs` DAG node count via iterative pointer set."""
        visited: set[int] = set()
        stack = [root_ptr]
        vadd = visited.add
        sappend = stack.append
        spop = stack.pop
        resolve = self.resolve
        while stack:
            ptr = spop()
            if ptr in visited:
                continue
            vadd(ptr)
            resolved = resolve(ptr)
            if resolved is None:
                continue
            buf, q, off = resolved
            tag = buf[off + 7]
            qi = off >> 3
            if tag == 5 and off + 24 <= len(buf):
                sappend(q[qi + 1])
                sappend(q[qi + 2])
            elif (tag == 6 or tag == 7) and off + 32 <= len(buf):
                sappend(q[qi + 2])
                sappend(q[qi + 3])
            elif tag == 8 and off + 40 <= len(buf):
                sappend(q[qi + 2])
                sappend(q[qi + 3])
                sappend(q[qi + 4])
            elif tag == 10 and off + 24 <= len(buf):
                sappend(q[qi + 2])
            elif tag == 11 and off + 32 <= len(buf):
                sappend(q[qi + 3])
        return len(visited)

    def expr_has_string_pattern(self, root_ptr: int) -> bool:
        """Return True if `root_ptr` (typically a matcher/splitter type) mentions string literals."""
        visited: set[int] = set()
        stack = [root_ptr]
        while stack:
            ptr = stack.pop()
            if ptr in visited:
                continue
            visited.add(ptr)
            resolved = self.resolve(ptr)
            if resolved is None:
                continue
            buf, q, off = resolved
            tag = buf[off + 7]
            qi = off >> 3
            if tag == 9 and off + 16 <= len(buf):
                lit_res = self.resolve(q[qi + 1])
                if lit_res is not None and lit_res[0][lit_res[2] + 7] == 1:
                    return True
            elif tag == 4 and off + 16 <= len(buf):
                if self.read_name(q[qi + 1]) in STRING_PATTERN_CONSTS:
                    return True
            elif tag == 5 and off + 24 <= len(buf):
                stack.append(q[qi + 1])
                stack.append(q[qi + 2])
            elif (tag == 6 or tag == 7) and off + 32 <= len(buf):
                stack.append(q[qi + 2])
                stack.append(q[qi + 3])
            elif tag == 8 and off + 40 <= len(buf):
                stack.append(q[qi + 2])
                stack.append(q[qi + 3])
                stack.append(q[qi + 4])
            elif tag == 10 and off + 24 <= len(buf):
                stack.append(q[qi + 2])
            elif tag == 11 and off + 32 <= len(buf):
                stack.append(q[qi + 3])
        return False

    def count_splitter_arms(self, ty_ptr: int) -> int:
        """Count trailing `h_<k>` hypothesis binders in a `match_N`/`splitter` type."""
        cur = ty_ptr
        arms = 0
        seen: set[int] = set()
        while cur not in seen:
            seen.add(cur)
            resolved = self.resolve(cur)
            if resolved is None:
                break
            buf, q, off = resolved
            if buf[off + 7] != 7 or off + 32 > len(buf):
                break
            qi = off >> 3
            bname = self.read_name(q[qi + 1])
            if bname.startswith("h_") and bname[2:].isdigit():
                arms += 1
            cur = q[qi + 3]
        return arms

    def iter_part_constants(self, part_name: str):
        """Yield `(ci_ptr, citag, name, type_ptr, val_ptr)` for `part_name` (`.olean`/`.private`)."""
        part = next((p for p in self.parts if p[0] == part_name), None)
        if part is None:
            return
        root = part[5]
        r_res = self.resolve(root)
        if r_res is None:
            return
        rb, rq, roff = r_res
        if rb[roff + 6] < 3 or roff + 32 > len(rb):
            return
        carr_res = self.resolve(rq[(roff >> 3) + 3])
        if carr_res is None:
            return
        cb, cq, coff = carr_res
        if coff + 24 > len(cb):
            return
        c_qi = coff >> 3
        sz = cq[c_qi + 1]
        if coff + 24 + sz * 8 > len(cb):
            return
        base_qi = c_qi + 3
        for i in range(sz):
            ci_ptr = cq[base_qi + i]
            ci_res = self.resolve(ci_ptr)
            if ci_res is None:
                continue
            cib, ciq, cioff = ci_res
            if cioff + 16 > len(cib):
                continue
            citag = cib[cioff + 7]
            vp = ciq[(cioff >> 3) + 1]
            v_res = self.resolve(vp)
            if v_res is None:
                continue
            vb, vq, voff = v_res
            if voff + 16 > len(vb):
                continue
            vqi = voff >> 3
            cv_res = self.resolve(vq[vqi + 1])
            if cv_res is None:
                continue
            cvb, cvq, cvoff = cv_res
            if cvoff + 32 > len(cvb):
                continue
            cvqi = cvoff >> 3
            name = self.read_name(cvq[cvqi + 1])
            type_ptr = cvq[cvqi + 3]
            val_ptr = vq[vqi + 2] if (citag in (1, 2) and voff + 24 <= len(vb)) else 0
            yield (ci_ptr, citag, name, type_ptr, val_ptr)


def inspect_olean_module(
    pub_path: Path,
    *,
    count_objs: bool = True,
    collect_matchers: bool = True,
) -> dict[str, object]:
    """Read `.olean` (+ `.server`, `.private`) and return constant-level census info."""
    reader, pub_data = _OleanPartsReader.from_pub_path(pub_path)
    congr_cnt = len(CONGR_EQ_RE.findall(pub_data))
    if reader is None:
        return {
            "is_binary": False,
            "congr_eq_count": congr_cnt,
            "pub_cls": {},
            "priv_cls": {},
            "roots": {},
            "decl_kinds": {},
        }

    pub_cls: dict[str, list[int]] = {}
    priv_cls: dict[str, list[int]] = {}
    roots: dict[str, list[object]] = {}  # root -> [pub_c, pub_o, priv_c, priv_o, max_arms, has_str]
    decl_kinds: dict[str, int] = {}
    pub_seen: dict[str, int] = {}

    def _bump_cls(tbl: dict[str, list[int]], cls_name: str, dc: int, do: int) -> None:
        cur = tbl.get(cls_name)
        if cur is None:
            tbl[cls_name] = [dc, do]
        else:
            cur[0] += dc
            cur[1] += do

    def _bump_root(
        name: str,
        cls_name: str,
        dc_pub: int,
        do_pub: int,
        dc_priv: int,
        do_priv: int,
        citag: int,
        ty_ptr: int,
    ) -> None:
        if not collect_matchers or cls_name not in ("congr_eq", "splitter", "match_eq", "match", "eqn"):
            return
        root_nm = extract_matcher_root(name)
        if root_nm is None:
            return
        entry = roots.get(root_nm)
        if entry is None:
            entry = [0, 0, 0, 0, 0, False]
            roots[root_nm] = entry
        entry[0] += dc_pub
        entry[1] += do_pub
        entry[2] += dc_priv
        entry[3] += do_priv
        last = name.rsplit(".", 1)[-1]
        m = EQ_SUFFIX_RE.match(last)
        if m:
            k = int(m.group(1))
            if k > entry[4]:
                entry[4] = k
        elif last == "splitter" or last.startswith("match_"):
            k = reader.count_splitter_arms(ty_ptr)
            if k > entry[4]:
                entry[4] = k
            if not entry[5] and reader.expr_has_string_pattern(ty_ptr):
                entry[5] = True

    for ci_ptr, citag, name, ty_ptr, val_ptr in reader.iter_part_constants(".olean"):
        pub_seen[name] = ci_ptr
        if ".match_" not in name and citag in (1, 2):
            decl_kinds[_strip_private_prefix(name)] = citag
        objs = (
            reader.expr_num_objs(ty_ptr) + (reader.expr_num_objs(val_ptr) if val_ptr else 0)
            if count_objs
            else 0
        )
        cls_name = classify_constant_name(name)
        _bump_cls(pub_cls, cls_name, 1, objs)
        _bump_root(name, cls_name, 1, objs, 0, 0, citag, ty_ptr)

    for ci_ptr, citag, name, ty_ptr, val_ptr in reader.iter_part_constants(".private"):
        if ".match_" not in name and citag in (1, 2):
            decl_kinds[_strip_private_prefix(name)] = citag
        prev_ptr = pub_seen.get(name)
        if prev_ptr == ci_ptr:
            continue
        cls_name = classify_constant_name(name)
        if prev_ptr is not None:
            # Public constant signature lives in `.olean`; only private proof/body value lives here.
            if not val_ptr:
                continue
            objs = reader.expr_num_objs(val_ptr) if count_objs else 0
            _bump_cls(priv_cls, cls_name, 0, objs)
            _bump_root(name, cls_name, 0, 0, 0, objs, citag, ty_ptr)
        else:
            objs = (
                reader.expr_num_objs(ty_ptr) + (reader.expr_num_objs(val_ptr) if val_ptr else 0)
                if count_objs
                else 0
            )
            _bump_cls(priv_cls, cls_name, 1, objs)
            _bump_root(name, cls_name, 0, 0, 1, objs, citag, ty_ptr)

    return {
        "is_binary": True,
        "congr_eq_count": congr_cnt,
        "pub_cls": pub_cls,
        "priv_cls": priv_cls,
        "roots": roots,
        "decl_kinds": decl_kinds,
    }


def _scan_and_census_worker(task: tuple[str, str, float, float | None, bool, str, bool, bool, bool]):
    module, pub_str, art_mtime, src_mtime, is_stale, label, run_census, count_objs, collect_matchers = task
    pub_path = Path(pub_str)
    try:
        pub_bytes = pub_path.stat().st_size
    except OSError:
        return None
    priv_path = pub_path.with_name(pub_path.name + ".private")
    srv_path = pub_path.with_name(pub_path.name + ".server")
    priv_bytes = priv_path.stat().st_size if priv_path.is_file() else 0
    server_bytes = srv_path.stat().st_size if srv_path.is_file() else 0

    if run_census or collect_matchers:
        info = inspect_olean_module(
            pub_path,
            count_objs=count_objs,
            collect_matchers=collect_matchers,
        )
        congr_cnt = int(info["congr_eq_count"])
    else:
        try:
            pub_data = pub_path.read_bytes()
        except OSError:
            return None
        congr_cnt = len(CONGR_EQ_RE.findall(pub_data))
        info = {
            "is_binary": False,
            "pub_cls": {},
            "priv_cls": {},
            "roots": {},
            "decl_kinds": {},
        }

    pub_cls = info["pub_cls"]
    priv_cls = info["priv_cls"]
    pub_consts = sum(v[0] for v in pub_cls.values())
    pub_objs = sum(v[1] for v in pub_cls.values())
    priv_consts = sum(v[0] for v in priv_cls.values())
    priv_objs = sum(v[1] for v in priv_cls.values())
    rlz_pub_objs = sum(pub_cls.get(k, (0, 0))[1] for k in REALIZED_CLASSES)
    rlz_priv_objs = sum(priv_cls.get(k, (0, 0))[1] for k in REALIZED_CLASSES)
    rlz_pub_mb = (pub_bytes * rlz_pub_objs / pub_objs) / 1e6 if pub_objs > 0 else 0.0
    rlz_priv_mb = (priv_bytes * rlz_priv_objs / priv_objs) / 1e6 if priv_objs > 0 else 0.0

    stat = OleanStat(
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
        pub_consts=pub_consts,
        pub_objs=pub_objs,
        priv_consts=priv_consts,
        priv_objs=priv_objs,
        realized_pub_mb=rlz_pub_mb,
        realized_priv_mb=rlz_priv_mb,
    )
    return (stat, info)


def _iter_filtered_olean_files(d: Path, module_filter: frozenset[str] | None):
    if module_filter is not None and len(module_filter) <= 2048:
        for mod in sorted(module_filter):
            p = d / (mod.replace(".", "/") + ".olean")
            if p.is_file():
                yield p
        return
    yield from _iter_olean_files(d)


def _scan_and_census_olean_dirs(
    olean_dirs: Sequence[tuple[str, Path] | Path],
    *,
    min_pub_mb: float = 0.0,
    min_congr: int = 0,
    sort_by: str = "pub",
    source_root: Path | None = None,
    fresh_only: bool = True,
    run_census: bool = False,
    count_objs: bool = True,
    collect_matchers: bool = False,
    module_filter: frozenset[str] | set[str] | None = None,
) -> tuple[list[OleanStat], int, CensusSummary | None, dict[str, int]]:
    """Scan `.olean*` directories, preferring newer artifacts, with optional binary census."""
    mod_filter = frozenset(module_filter) if module_filter is not None else None
    chosen: dict[str, tuple[Path, float, str]] = {}
    for idx, item in enumerate(olean_dirs):
        if isinstance(item, tuple):
            label, d = item
        else:
            label, d = (f"dir{idx}", item)
        if not d.is_dir():
            continue
        for pub_path in _iter_filtered_olean_files(d, mod_filter):
            rel = pub_path.relative_to(d).with_suffix("")
            module = ".".join(rel.parts)
            if mod_filter is not None and module not in mod_filter:
                continue
            try:
                art_mtime = artifact_mtime(pub_path, stem_trace=True, sidecars=())
            except OSError:
                continue
            prev = chosen.get(module)
            if prev is None or art_mtime > prev[1]:
                chosen[module] = (pub_path, art_mtime, label)

    git_idx = (
        load_git_freshness_index(source_root)
        if source_root is not None
        else GitFreshnessIndex(False, None, frozenset(), {})
    )
    tasks: list[tuple[str, str, float, float | None, bool, str, bool, bool, bool]] = []
    stale_count = 0
    for module, (pub_path, art_mtime, label) in chosen.items():
        if source_root is not None:
            rel = module.replace(".", "/") + ".lean"
            repo_rel = f"{git_idx.root_rel_prefix}/{rel}" if git_idx.root_rel_prefix else rel
            src_exists, src_mtime = source_freshness_mtime(
                source_root / rel, git_idx, repo_rel=repo_rel
            )
            is_stale = (not src_exists) or (src_mtime is not None and art_mtime < src_mtime)
        else:
            src_mtime = None
            is_stale = False
        if is_stale:
            stale_count += 1
            if fresh_only:
                continue
        tasks.append(
            (
                module,
                str(pub_path),
                art_mtime,
                src_mtime,
                is_stale,
                label,
                run_census,
                count_objs,
                collect_matchers or run_census,
            )
        )

    results = _map_workers(_scan_and_census_worker, tasks, threshold=32, chunksize=32)

    min_pub_bytes = int(min_pub_mb * 1_000_000.0)
    stats: list[OleanStat] = []
    binary_mods = 0
    pub_cls_tot: dict[str, list[int]] = {c: [0, 0] for c in CENSUS_CLASSES}
    priv_cls_tot: dict[str, list[int]] = {c: [0, 0] for c in CENSUS_CLASSES}
    pub_cls_mb: dict[str, float] = {c: 0.0 for c in CENSUS_CLASSES}
    priv_cls_mb: dict[str, float] = {c: 0.0 for c in CENSUS_CLASSES}
    roots_acc: dict[str, list[object]] = {}
    decl_kinds: dict[str, int] = {}

    for res in results:
        if res is None:
            continue
        stat, info = res
        if stat.pub_bytes >= min_pub_bytes and stat.congr_eq_count >= min_congr:
            stats.append(stat)

        if not (run_census or collect_matchers):
            continue
        if info["is_binary"]:
            binary_mods += 1
        for k, v in info["decl_kinds"].items():
            if k not in decl_kinds or v == 2:
                decl_kinds[k] = v

        m_pub_objs = stat.pub_objs
        m_priv_objs = stat.priv_objs
        for cls_name, (c_cnt, c_objs) in info["pub_cls"].items():
            pub_cls_tot[cls_name][0] += c_cnt
            pub_cls_tot[cls_name][1] += c_objs
            if m_pub_objs > 0:
                pub_cls_mb[cls_name] += (stat.pub_bytes * c_objs / m_pub_objs) / 1e6
        for cls_name, (c_cnt, c_objs) in info["priv_cls"].items():
            priv_cls_tot[cls_name][0] += c_cnt
            priv_cls_tot[cls_name][1] += c_objs
            if m_priv_objs > 0:
                priv_cls_mb[cls_name] += (stat.priv_bytes * c_objs / m_priv_objs) / 1e6

        for rk, (pc, po, vc, vo, max_arms, has_str) in info["roots"].items():
            est_p_mb = (stat.pub_bytes * po / m_pub_objs) / 1e6 if m_pub_objs > 0 else 0.0
            est_v_mb = (stat.priv_bytes * vo / m_priv_objs) / 1e6 if m_priv_objs > 0 else 0.0
            cur = roots_acc.get(rk)
            if cur is None:
                roots_acc[rk] = [1, pc, po, vc, vo, est_p_mb, est_v_mb, max_arms, has_str]
            else:
                cur[0] += 1
                cur[1] += pc
                cur[2] += po
                cur[3] += vc
                cur[4] += vo
                cur[5] += est_p_mb
                cur[6] += est_v_mb
                if max_arms > cur[7]:
                    cur[7] = max_arms
                cur[8] = bool(cur[8] or has_str)

    if sort_by == "total":
        stats.sort(key=lambda s: (-s.total_bytes, -s.pub_bytes, s.module))
    elif sort_by == "congr":
        stats.sort(key=lambda s: (-s.congr_eq_count, -s.pub_bytes, s.module))
    else:
        stats.sort(key=lambda s: (-s.pub_bytes, -s.total_bytes, s.module))

    census: CensusSummary | None = None
    if run_census or collect_matchers:
        tot_pub_consts = sum(v[0] for v in pub_cls_tot.values())
        tot_pub_objs = sum(v[1] for v in pub_cls_tot.values())
        tot_priv_consts = sum(v[0] for v in priv_cls_tot.values())
        tot_priv_objs = sum(v[1] for v in priv_cls_tot.values())

        def _fmt_cls(tbl: dict[str, list[int]], mb_tbl: dict[str, float], tot_o: int) -> dict[str, dict[str, object]]:
            out: dict[str, dict[str, object]] = {}
            for cname in CENSUS_CLASSES:
                cnt, objs = tbl[cname]
                out[cname] = {
                    "consts": cnt,
                    "objs": objs,
                    "share": round(objs / tot_o, 4) if tot_o > 0 else 0.0,
                    "est_mb": round(mb_tbl[cname], 3),
                }
            return out

        root_list = [
            MatcherRootCensus(
                root=rk,
                modules=int(vals[0]),
                pub_consts=int(vals[1]),
                pub_objs=int(vals[2]),
                priv_consts=int(vals[3]),
                priv_objs=int(vals[4]),
                est_pub_mb=float(vals[5]),
                est_priv_mb=float(vals[6]),
                max_arms=int(vals[7]),
                has_str_lit=bool(vals[8]),
            )
            for rk, vals in roots_acc.items()
        ]
        root_list.sort(
            key=lambda r: (-(r.pub_objs + r.priv_objs), -r.modules, -r.max_arms, r.root)
        )
        census = CensusSummary(
            module_count=len(tasks),
            binary_module_count=binary_mods,
            pub_consts=tot_pub_consts,
            pub_objs=tot_pub_objs,
            priv_consts=tot_priv_consts,
            priv_objs=tot_priv_objs,
            pub_classes=_fmt_cls(pub_cls_tot, pub_cls_mb, tot_pub_objs),
            priv_classes=_fmt_cls(priv_cls_tot, priv_cls_mb, tot_priv_objs),
            roots=root_list,
        )
    return stats, stale_count, census, decl_kinds


def _scan_olean_dirs_internal(
    olean_dirs: Sequence[tuple[str, Path] | Path],
    *,
    min_pub_mb: float = 0.0,
    min_congr: int = 0,
    sort_by: str = "pub",
    source_root: Path | None = None,
    fresh_only: bool = True,
    module_filter: frozenset[str] | set[str] | None = None,
) -> tuple[list[OleanStat], int]:
    """Scan one or more `.lake/build/lib/lean` dirs, selecting the newer `.olean` per module."""
    stats, stale_count, _, _ = _scan_and_census_olean_dirs(
        olean_dirs,
        min_pub_mb=min_pub_mb,
        min_congr=min_congr,
        sort_by=sort_by,
        source_root=source_root,
        fresh_only=fresh_only,
        run_census=False,
        count_objs=False,
        collect_matchers=False,
        module_filter=module_filter,
    )
    return stats, stale_count


def scan_olean_dirs(
    olean_dirs: Sequence[tuple[str, Path] | Path],
    *,
    min_pub_mb: float = 0.0,
    min_congr: int = 0,
    sort_by: str = "pub",
    source_root: Path | None = None,
    fresh_only: bool = True,
    module_filter: frozenset[str] | set[str] | None = None,
) -> list[OleanStat]:
    """Scan `.olean*` sizes and `congr_eq_*` counts, preferring the newer artifact per module."""
    stats, _ = _scan_olean_dirs_internal(
        olean_dirs,
        min_pub_mb=min_pub_mb,
        min_congr=min_congr,
        sort_by=sort_by,
        source_root=source_root,
        fresh_only=fresh_only,
        module_filter=module_filter,
    )
    return stats


def scan_olean_dir(
    olean_dir: Path,
    *,
    min_pub_mb: float = 0.0,
    min_congr: int = 0,
    sort_by: str = "pub",
    source_root: Path | None = None,
    fresh_only: bool = True,
    module_filter: frozenset[str] | set[str] | None = None,
) -> list[OleanStat]:
    """Scan `.olean` (+ `.olean.private`, `.olean.server`) sizes and `congr_eq_*` counts."""
    return scan_olean_dirs(
        [("explicit", olean_dir)],
        min_pub_mb=min_pub_mb,
        min_congr=min_congr,
        sort_by=sort_by,
        source_root=source_root,
        fresh_only=fresh_only,
        module_filter=module_filter,
    )


def census_olean_dirs(
    olean_dirs: Sequence[tuple[str, Path] | Path],
    *,
    source_root: Path | None = None,
    fresh_only: bool = True,
    count_objs: bool = True,
) -> tuple[list[OleanStat], int, CensusSummary | None, dict[str, int]]:
    """Run `.olean*` artifact scan and constant-level multi-part census."""
    return _scan_and_census_olean_dirs(
        olean_dirs,
        source_root=source_root,
        fresh_only=fresh_only,
        run_census=True,
        count_objs=count_objs,
        collect_matchers=True,
    )


def build_bomb_roots_from_census(
    census: CensusSummary | None,
    *,
    min_arms: int = DEFAULT_SPLIT_BOMB_MIN_ARMS,
    decl_kinds: Mapping[str, int] | None = None,
) -> tuple[dict[str, MatcherRootCensus], dict[str, set[str]]]:
    """Select large (`>= min_arms`) or string-pattern matcher roots from census data."""
    if census is None:
        return ({}, {})
    all_tails: dict[str, set[str]] = collections.defaultdict(set)
    bombs: dict[str, MatcherRootCensus] = {}
    kinds = decl_kinds or {}
    for entry in census.roots:
        r = entry.root
        if "._aux_" in r or "._" in r:
            continue
        all_tails[r.rsplit(".", 1)[-1]].add(r)
        is_bomb = entry.max_arms >= min_arms or (entry.has_str_lit and entry.max_arms >= 3)
        if not is_bomb:
            continue
        # Theorems with internal `match` blocks (`thmInfo == 2`) are rewrite rules, not unfolded matchers.
        if kinds.get(r) == 2:
            continue
        bombs[r] = entry
    return (bombs, all_tails)


def _build_bomb_lookup(
    bomb_roots: Mapping[str, MatcherRootCensus],
) -> dict[str, list[str]]:
    suffix_to_roots: dict[str, list[str]] = collections.defaultdict(list)
    for r in sorted(bomb_roots):
        parts = r.split(".")
        for i in range(len(parts)):
            suf = ".".join(parts[i:])
            if i == len(parts) - 1:
                if suf in GENERIC_SINGLE_SEGMENTS or len(suf) < 4:
                    continue
            suffix_to_roots[suf].append(r)
    return suffix_to_roots


def _parse_bare_simp_item(raw_item: str) -> tuple[str, bool] | None:
    """Parse a single `[...]` simp/dsimp/rw item into `(ident, is_root_qualified)` if bare."""
    s = raw_item.strip()
    if not s or s.startswith("-"):
        return None
    while True:
        if s.startswith(("←", "↑")):
            s = s[1:].lstrip()
        elif s.startswith("<-"):
            s = s[2:].lstrip()
        else:
            break
    m = IDENT_TOKEN_RE.fullmatch(s)
    if m is None:
        return None
    return (m.group(1), m.group(0).startswith("_root_."))


def _iter_bare_simp_tokens(bracket_body: str) -> Iterable[tuple[str, bool]]:
    """Yield `(ident, is_root_qualified)` for bare items in a Lean `[...]` simp/rw list."""
    inner = (
        bracket_body[1:-1]
        if bracket_body.startswith("[") and bracket_body.endswith("]")
        else bracket_body
    )
    depth = 0
    start = 0
    for i, ch in enumerate(inner):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            if depth > 0:
                depth -= 1
        elif ch == "," and depth == 0:
            parsed = _parse_bare_simp_item(inner[start:i])
            start = i + 1
            if parsed is not None:
                yield parsed
    if start < len(inner):
        parsed = _parse_bare_simp_item(inner[start:])
        if parsed is not None:
            yield parsed


def _build_scope_index(stripped: str) -> tuple[list[int], list[frozenset[str]]]:
    """Build per-offset active Lean namespace/`open` scope snapshots from stripped source."""
    offsets: list[int] = [0]
    snapshots: list[frozenset[str]] = [frozenset()]
    ns_stack: list[str] = []
    block_stack: list[tuple[str, list[str]]] = []
    opened_stack: list[set[str]] = [set()]

    def _current_scopes() -> frozenset[str]:
        active: set[str] = set()
        for i in range(1, len(ns_stack) + 1):
            active.add(".".join(ns_stack[:i]))
        for frame in opened_stack:
            active.update(frame)
        return frozenset(active)

    pos = 0
    for raw_line in stripped.splitlines(keepends=True):
        s = raw_line.strip()
        changed = False
        if s:
            m_ns = re.match(r"^namespace\s+([A-Za-z_][A-Za-z0-9_.]*)\b", s)
            if m_ns:
                parts = m_ns.group(1).split(".")
                block_stack.append(("namespace", parts))
                ns_stack.extend(parts)
                opened_stack.append(set())
                changed = True
            elif (
                m_sec := re.match(
                    r"^(?:@\[[^\]]*\]\s*)*(?:(?:public|private|noncomputable|meta)\s+)*"
                    r"section(?:\s+([A-Za-z_][A-Za-z0-9_.]*))?\s*$",
                    s,
                )
            ) is not None:
                sec_parts = m_sec.group(1).split(".") if m_sec.group(1) else []
                block_stack.append(("section", sec_parts))
                opened_stack.append(set())
                changed = True
            elif re.match(
                r"^(?:@\[[^\]]*\]\s*)*(?:(?:public|private|noncomputable|meta)\s+)*mutual\s*$",
                s,
            ):
                block_stack.append(("mutual", []))
                opened_stack.append(set())
                changed = True
            else:
                m_end = re.match(r"^end(?:\s+([A-Za-z_][A-Za-z0-9_.]*))?\s*$", s)
                if m_end:
                    if block_stack:
                        end_name = m_end.group(1)
                        if end_name is None:
                            kind, parts = block_stack.pop()
                            if kind == "namespace" and parts:
                                del ns_stack[-len(parts) :]
                            if len(opened_stack) > 1:
                                opened_stack.pop()
                            changed = True
                        else:
                            ep = end_name.split(".")
                            kind, parts = block_stack[-1]
                            if kind == "section" and parts == ep:
                                block_stack.pop()
                                if len(opened_stack) > 1:
                                    opened_stack.pop()
                                changed = True
                            elif kind == "namespace" and len(ep) <= len(ns_stack) and ns_stack[-len(ep) :] == ep:
                                del ns_stack[-len(ep) :]
                                if parts == ep:
                                    block_stack.pop()
                                    if len(opened_stack) > 1:
                                        opened_stack.pop()
                                elif len(ep) < len(parts) and parts[-len(ep) :] == ep:
                                    block_stack[-1] = ("namespace", parts[: -len(ep)])
                                else:
                                    rem = len(ep)
                                    while rem > 0 and block_stack and block_stack[-1][0] == "namespace":
                                        _, bparts = block_stack.pop()
                                        if len(opened_stack) > 1:
                                            opened_stack.pop()
                                        rem -= len(bparts)
                                changed = True
                else:
                    m_op = re.match(r"^(?:open(?:\s+scoped)?|export)\s+(.+)$", s)
                    if m_op:
                        rest = re.sub(r"\([^)]*\)", " ", m_op.group(1))
                        rest = re.split(r"\b(?:in|hiding|renaming)\b", rest, maxsplit=1)[0]
                        for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_.]*", rest):
                            opened_stack[-1].add(tok)
                            for i in range(1, len(ns_stack) + 1):
                                opened_stack[-1].add(".".join(ns_stack[:i]) + "." + tok)
                        changed = True
        if changed:
            offsets.append(pos)
            snapshots.append(_current_scopes())
        pos += len(raw_line)
    return offsets, snapshots


def _build_decl_index(stripped: str) -> tuple[list[int], list[str]]:
    """Index top-level declaration start offsets and names in stripped Lean source."""
    starts: list[int] = []
    names: list[str] = []
    for m in DECL_START_RE.finditer(stripped):
        starts.append(m.start())
        names.append(m.group(1) or "")
    return starts, names


def _collect_local_binders_before(
    stripped: str,
    decl_start: int,
    pos: int,
) -> set[str]:
    """Collect unqualified local binder names (`let`, `have`, `intro`, params, `fun`) before `pos`."""
    if pos <= decl_start:
        return set()
    seg = stripped[decl_start:pos]
    binders: set[str] = set()
    for m in LOCAL_LET_RE.finditer(seg):
        binders.add(m.group(1))
    for m in LOCAL_TUPLE_BINDER_RE.finditer(seg):
        for ident in SIMPLE_IDENT_RE.findall(m.group(1)):
            if ident not in ("_", "rfl"):
                binders.add(ident)
    for m in LOCAL_HAVE_RE.finditer(seg):
        binders.add(m.group(1))
    for m in LOCAL_INTRO_RE.finditer(seg):
        for tok in m.group(1).split():
            if SIMPLE_IDENT_RE.fullmatch(tok) and tok != "_":
                binders.add(tok)
            else:
                break
    for m in LOCAL_FUN_RE.finditer(seg):
        for ident in SIMPLE_IDENT_RE.findall(m.group(1)):
            if ident != "_":
                binders.add(ident)
    sig_end = seg.find(":=")
    sig = seg if sig_end == -1 else seg[:sig_end]
    for m in LOCAL_PARAM_RE.finditer(sig):
        for ident in SIMPLE_IDENT_RE.findall(m.group(1)):
            if ident != "_":
                binders.add(ident)
    return binders


def _resolve_bomb_token(
    tok: str,
    mod_name: str,
    suffix_to_roots: Mapping[str, list[str]],
    all_tails: Mapping[str, set[str]],
    *,
    active_scopes: frozenset[str] | set[str] | None = None,
    local_binders: set[str] | None = None,
    is_root_qualified: bool = False,
) -> str | None:
    if "." not in tok and not is_root_qualified and local_binders and tok in local_binders:
        return None
    cands = suffix_to_roots.get(tok)
    if not cands:
        return None
    if is_root_qualified:
        cands = [r for r in cands if r == tok]
        if not cands:
            return None
    elif "." not in tok and active_scopes is not None:
        cands = [
            r for r in cands if ("." not in r) or (r.rsplit(".", 1)[0] in active_scopes)
        ]
        if not cands:
            return None
    if len(cands) == 1:
        r = cands[0]
        if (
            active_scopes is None
            and "." not in tok
            and not is_root_qualified
            and len(all_tails.get(tok, ())) > 1
        ):
            mp = mod_name.split(".")[:2]
            if not any(c.split(".")[:2] == mp for c in cands):
                return None
        return r
    mp = mod_name.split(".")
    return max(cands, key=lambda r: sum(1 for a, b in zip(mp, r.split(".")) if a == b))


def find_split_bomb_hits(
    src: str,
    rel_path: str,
    bomb_roots: Mapping[str, MatcherRootCensus],
    *,
    all_tails: Mapping[str, set[str]] | None = None,
    _suffix_to_roots: Mapping[str, list[str]] | None = None,
) -> list[SplitBombHit]:
    """Flag `simp* [f]`, `delta f.match_N`, and `split` (after unfolding `f`) for bomb roots."""
    if not bomb_roots:
        return []
    suffix_to_roots = (
        _suffix_to_roots if _suffix_to_roots is not None else _build_bomb_lookup(bomb_roots)
    )
    tails = all_tails if all_tails is not None else {
        r.rsplit(".", 1)[-1]: {r} for r in bomb_roots
    }
    stripped = strip_lean_comments_and_strings(src)
    orig_lines = src.splitlines()
    mod_name = rel_path[:-5].replace("/", ".") if rel_path.endswith(".lean") else rel_path.replace("/", ".")
    hits: list[SplitBombHit] = []
    seen_sites: set[tuple[int, str, str]] = set()
    scope_index: tuple[list[int], list[frozenset[str]]] | None = None
    decl_index: tuple[list[int], list[str]] | None = None
    binders_cache: dict[tuple[int, int], set[str]] = {}

    def _resolve_at(pos: int, tok: str, is_root_qualified: bool = False) -> str | None:
        nonlocal scope_index, decl_index
        if tok not in suffix_to_roots:
            return None
        if "." in tok or is_root_qualified:
            return _resolve_bomb_token(
                tok,
                mod_name,
                suffix_to_roots,
                tails,
                is_root_qualified=is_root_qualified,
            )
        if scope_index is None:
            scope_index = _build_scope_index(stripped)
        if decl_index is None:
            decl_index = _build_decl_index(stripped)
        s_offs, s_snaps = scope_index
        s_idx = bisect.bisect_right(s_offs, pos) - 1
        active: set[str] = set(s_snaps[s_idx]) if s_idx >= 0 else set()
        d_starts, d_names = decl_index
        d_idx = bisect.bisect_right(d_starts, pos) - 1
        decl_start = d_starts[d_idx] if d_idx >= 0 else 0
        decl_name = d_names[d_idx] if d_idx >= 0 else ""
        if "." in decl_name:
            dparts = decl_name.split(".")[:-1]
            base_scopes = tuple(active)
            for i in range(1, len(dparts) + 1):
                sub = ".".join(dparts[:i])
                active.add(sub)
                for bs in base_scopes:
                    active.add(f"{bs}.{sub}")
        cache_key = (decl_start, pos)
        local_binders = binders_cache.get(cache_key)
        if local_binders is None:
            local_binders = _collect_local_binders_before(stripped, decl_start, pos)
            binders_cache[cache_key] = local_binders
        return _resolve_bomb_token(
            tok,
            mod_name,
            suffix_to_roots,
            tails,
            active_scopes=active,
            local_binders=local_binders,
            is_root_qualified=False,
        )

    def _add_hit(pos: int, tactic: str, symbol: str, root_nm: str) -> None:
        ln = stripped.count("\n", 0, pos) + 1
        key = (ln, tactic, root_nm)
        if key in seen_sites:
            return
        seen_sites.add(key)
        entry = bomb_roots[root_nm]
        snippet = orig_lines[ln - 1].strip() if 0 < ln <= len(orig_lines) else ""
        hits.append(
            SplitBombHit(
                file=rel_path,
                line=ln,
                tactic=tactic,
                symbol=symbol,
                root=root_nm,
                max_arms=entry.max_arms,
                has_str_lit=entry.has_str_lit,
                snippet=snippet,
            )
        )

    for m in SIMP_HEAD_RE.finditer(stripped):
        span = _parse_simp_bracket_span(stripped, m.end())
        if span is None:
            continue
        b_start, b_end = span
        body = stripped[b_start:b_end]
        for tok, is_root_q in _iter_bare_simp_tokens(body):
            r = _resolve_at(m.start(), tok, is_root_qualified=is_root_q)
            if r is not None:
                _add_hit(m.start(), m.group(1), tok, r)

    for m in DELTA_TACTIC_RE.finditer(stripped):
        for tm in IDENT_TOKEN_RE.finditer(m.group(1)):
            tok = tm.group(1)
            if ".match_" not in tok:
                continue
            base_tok = tok.split(".match_", 1)[0]
            r = _resolve_at(
                m.start(),
                base_tok,
                is_root_qualified=tm.group(0).startswith("_root_."),
            )
            if r is not None:
                _add_hit(m.start(), "delta", tok, r)

    for m in SPLIT_TACTIC_RE.finditer(stripped):
        win_start = max(0, m.start() - 180)
        win = stripped[win_start : m.start()]
        win_base = win_start
        for sep in ("\ntheorem ", "\nlemma ", "\ndef ", "·", " by ", "\nby "):
            idx = win.rfind(sep)
            if idx != -1:
                win_base += idx + len(sep)
                win = win[idx + len(sep) :]
        prev_split = None
        for sm in SPLIT_TACTIC_RE.finditer(win):
            prev_split = sm
        if prev_split is not None:
            win_base += prev_split.end()
            win = win[prev_split.end() :]
        for um in reversed(list(SPLIT_CONTEXT_KW_RE.finditer(win))):
            matched = False
            kw = um.group(1)
            arg_text = um.group(2)
            um_abs = win_base + um.start()
            cand_tokens: list[tuple[str, bool]] = []
            if kw in ("dsimp", "rw"):
                span = _parse_simp_bracket_span(win, um.end(1))
                if span is not None:
                    cand_tokens.extend(_iter_bare_simp_tokens(win[span[0] : span[1]]))
            else:
                before_at = re.split(r"\bat\b", arg_text, maxsplit=1)[0]
                for tm in IDENT_TOKEN_RE.finditer(before_at):
                    cand_tokens.append((tm.group(1), tm.group(0).startswith("_root_.")))
            for tok, is_root_q in cand_tokens:
                r = _resolve_at(um_abs, tok, is_root_qualified=is_root_q)
                if r is not None:
                    _add_hit(m.start(), "split", tok, r)
                    matched = True
                    break
            if matched:
                break

    hits.sort(key=lambda h: (h.line, h.tactic, h.root))
    return hits


def scan_split_bombs_in_files(
    root: Path,
    files: Iterable[Path],
    bomb_roots: Mapping[str, MatcherRootCensus],
    *,
    all_tails: Mapping[str, set[str]] | None = None,
) -> list[SplitBombHit]:
    """Scan `files` for census-discovered split/matcher bombs."""
    if not bomb_roots:
        return []
    suffix_to_roots = _build_bomb_lookup(bomb_roots)
    root_resolved = root.resolve()
    hits: list[SplitBombHit] = []
    for f in files:
        try:
            text = f.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        try:
            rel = f.resolve().relative_to(root_resolved).as_posix()
        except ValueError:
            rel = f.as_posix()
        hits.extend(
            find_split_bomb_hits(
                text,
                rel,
                bomb_roots,
                all_tails=all_tails,
                _suffix_to_roots=suffix_to_roots,
            )
        )
    return hits


def compute_changed_module_rdeps(root: Path, base_ref: str) -> list[str]:
    """Compute Lean reverse-dependency module closure of `.lean` files changed since `base_ref`."""
    changed_files = list_changed_lean_files(root, base_ref)
    if not changed_files:
        return []
    root_resolved = root.resolve()
    seeds: list[str] = []
    seed_edit_kinds: dict[str, str] = {}
    for p in changed_files:
        try:
            rel = p.resolve().relative_to(root_resolved)
        except ValueError:
            rel = p
        mod = rel_path_to_mod(rel)
        seeds.append(mod)
        seed_edit_kinds[mod] = classify_git_edit_kind(root_resolved, rel.as_posix(), base_ref)
    lean_rels = list_lean_files(root_resolved)
    # Include all local modules (empty `barrels`) so hub/barrel edits also propagate to `.olean` rdeps.
    rdeps = collect_lean_rdeps(
        root_resolved,
        seeds,
        lean_rel_paths=lean_rels,
        barrels=frozenset(),
        max_rdeps=None,
        trace_mode="lake",
        edit_kind="olean",
        seed_edit_kinds=seed_edit_kinds,
    )
    return rdeps if rdeps is not None else sorted(set(seeds))


def _load_base_bytes_from_json(json_path: Path, byte_field: str) -> dict[str, int]:
    """Load per-module byte sizes from a prior `audit_olean_bloat.py --json` report."""
    data = json.loads(json_path.read_text(encoding="utf-8"))
    out: dict[str, int] = {}
    for row in data.get("top_oleans", []):
        if (
            isinstance(row, dict)
            and isinstance(row.get("module"), str)
            and isinstance(row.get(byte_field), int)
        ):
            out[row["module"]] = row[byte_field]
    return out


def _load_base_pub_bytes_from_json(json_path: Path) -> dict[str, int]:
    return _load_base_bytes_from_json(json_path, "pub_bytes")


def _load_base_priv_bytes_from_json(json_path: Path) -> dict[str, int]:
    return _load_base_bytes_from_json(json_path, "priv_bytes")


def _module_existed_at_git_ref(root: Path, ref: str, module: str) -> bool:
    rel = module.replace(".", "/") + ".lean"
    proc = subprocess.run(
        ["git", "-C", str(root), "cat-file", "-e", f"{ref}:{rel}"],
        capture_output=True,
        check=False,
        timeout=GIT_SUBPROCESS_TIMEOUT_SEC,
    )
    return proc.returncode == 0


def _scan_dir_base_bytes(d: Path, rdep_set: set[str], byte_field: str) -> dict[str, int]:
    return {
        s.module: int(getattr(s, byte_field))
        for s in scan_olean_dir(d, source_root=None, fresh_only=False, module_filter=rdep_set)
    }


def _evaluate_regression(
    root: Path, base_ref: str, threshold_mb: float, cur_stats: Sequence[OleanStat], *,
    metric: str, report_cls, item_cls, olean_dirs: Sequence[tuple[str, Path]] = (),
    base_olean_dir: Path | None = None, base_json: Path | None = None,
    rdeps: Sequence[str] | None = None, missing_existing_base_zero: bool = True,
):
    """Shared implementation for `pub` and `priv` rdep regression checks."""
    eff_rdeps = list(compute_changed_module_rdeps(root, base_ref) if rdeps is None else rdeps)
    if not eff_rdeps:
        return report_cls(base_ref, threshold_mb, 0, 0, 0, "none", 0, 0, False, [])

    rdep_set = set(eff_rdeps)
    cur_by_mod = {s.module: s for s in cur_stats if s.module in rdep_set}
    byte_field = f"{metric}_bytes"

    bkind, base_map = "none", {}
    if base_json is not None and base_json.is_file():
        bkind, base_map = f"json:{base_json}", _load_base_bytes_from_json(base_json, byte_field)
    elif base_olean_dir is not None and base_olean_dir.is_dir():
        bkind, base_map = f"dir:{base_olean_dir}", _scan_dir_base_bytes(base_olean_dir, rdep_set, byte_field)
    else:
        dirs = {lbl: d for lbl, d in olean_dirs}
        local_d, warm_d = dirs.get("local"), dirs.get("warm")
        if local_d is not None and warm_d is not None and local_d.resolve() != warm_d.resolve():
            # Only trust an implicit warm-main-wt git worktree as baseline if its HEAD matches base_ref.
            warm_stale = False
            warm_root = warm_d.parent.parent.parent.parent  # <wt>/.lake/build/lib/lean -> <wt>
            if (warm_root / ".git").exists():
                try:
                    w_sha = subprocess.run(
                        ["git", "-C", str(warm_root), "rev-parse", "HEAD"],
                        capture_output=True, text=True, check=False, timeout=5,
                    ).stdout.strip()
                    b_sha = subprocess.run(
                        ["git", "-C", str(root), "rev-parse", f"{base_ref}^{{commit}}"],
                        capture_output=True, text=True, check=False, timeout=5,
                    ).stdout.strip()
                    if w_sha and b_sha and w_sha != b_sha:
                        warm_stale = True
                except subprocess.TimeoutExpired:
                    warm_stale = True
            if not warm_stale:
                bkind, base_map = f"warm:{warm_d}", _scan_dir_base_bytes(warm_d, rdep_set, byte_field)
            else:
                bkind = f"warm-stale:{warm_d}"

    raw_items: list[tuple[str, int, int | None, int, str]] = []
    unbaselined = total_delta = max_delta = 0
    for mod in sorted(cur_by_mod):
        cur = cur_by_mod[mod]
        cur_bytes = int(getattr(cur, byte_field))
        base_bytes: int | None = None
        if mod in base_map:
            base_bytes = base_map[mod]
        elif bkind.startswith("warm:") and cur.source == "warm":
            base_bytes = cur_bytes
        elif bkind != "none" and not bkind.startswith("warm-stale:") and not _module_existed_at_git_ref(root, base_ref, mod):
            base_bytes = 0
        elif missing_existing_base_zero and bkind.startswith(("dir:", "warm:")):
            base_bytes = 0
        if base_bytes is None:
            unbaselined += 1
            continue
        delta = cur_bytes - base_bytes
        total_delta += delta
        max_delta = max(max_delta, delta)
        raw_items.append((mod, cur_bytes, base_bytes, delta, cur.source))

    raw_items.sort(key=lambda it: (-it[3], -it[1], it[0]))
    items = [item_cls(m, cb, bb, d, s) for m, cb, bb, d, s in raw_items]
    return report_cls(
        base_ref, threshold_mb, len(eff_rdeps), len(items), unbaselined,
        bkind, total_delta, max_delta, (total_delta / 1_000_000.0) > threshold_mb, items,
    )


def check_pub_regression(
    root: Path, base_ref: str, threshold_mb: float, cur_stats: Sequence[OleanStat], *,
    olean_dirs: Sequence[tuple[str, Path]] = (), base_olean_dir: Path | None = None,
    base_json: Path | None = None, warm_dir: Path | None = None, rdeps: Sequence[str] | None = None,
) -> PubRegressionReport:
    """Measure public `.olean` byte regression over `git diff` rdeps against `base_ref`."""
    del warm_dir  # Kept in signature for caller compatibility.
    return _evaluate_regression(
        root, base_ref, threshold_mb, cur_stats, metric="pub",
        report_cls=PubRegressionReport, item_cls=PubRegressionItem, olean_dirs=olean_dirs,
        base_olean_dir=base_olean_dir, base_json=base_json, rdeps=rdeps,
        missing_existing_base_zero=True,
    )


def check_priv_regression(
    root: Path, base_ref: str, threshold_mb: float, cur_stats: Sequence[OleanStat], *,
    olean_dirs: Sequence[tuple[str, Path]] = (), base_olean_dir: Path | None = None,
    base_json: Path | None = None, warm_dir: Path | None = None, rdeps: Sequence[str] | None = None,
) -> PrivRegressionReport:
    """Measure `.olean.private` byte regression over `git diff` rdeps against `base_ref`."""
    del warm_dir
    return _evaluate_regression(
        root, base_ref, threshold_mb, cur_stats, metric="priv",
        report_cls=PrivRegressionReport, item_cls=PrivRegressionItem, olean_dirs=olean_dirs,
        base_olean_dir=base_olean_dir, base_json=base_json, rdeps=rdeps,
        missing_existing_base_zero=False,
    )


def build_arg_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        description=(
            "Audit Lean 4 `.olean*` bloat, constant-level census, public regressions, "
            "and simp/split bombs."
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
        default=_default_warm_olean_dir(),
        help="Warm-base `.lake/build/lib/lean` directory for fallback/freshness merging.",
    )
    p.add_argument(
        "--no-warm-fallback",
        action="store_true",
        help="Do not fall back to warm-base cache if local `.lake/build/lib/lean` is absent/empty.",
    )
    p.add_argument(
        "--fresh-only",
        action=argparse.BooleanOptionalAction,
        default=True,
        help=(
            "Exclude stale `.olean` modules (`artifact_mtime < source/git mtime` or missing source). "
            "Enabled by default; use `--no-fresh-only` or `--include-stale` to include stale artifacts."
        ),
    )
    p.add_argument(
        "--include-stale",
        action="store_false",
        dest="fresh_only",
        help="Include `[STALE]` `.olean` modules (alias for `--no-fresh-only`).",
    )
    p.add_argument(
        "--census",
        action=argparse.BooleanOptionalAction,
        default=None,
        help=(
            "Run multi-part constant-level `.olean*` census (enabled by default when `--top > 0`; "
            "pass `--no-census` to skip)."
        ),
    )
    p.add_argument(
        "--top",
        type=int,
        default=20,
        help="Number of top `.olean` modules/roots to display (0 skips module table; default: 20).",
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
        "--fail-on-pub-regression",
        type=float,
        default=None,
        metavar="MB",
        help=(
            "Fail (exit 1) if net public `.olean` growth across `git diff` Lake rdeps vs "
            "`--base` exceeds `<MB>` megabytes."
        ),
    )
    p.add_argument(
        "--fail-on-priv-regression",
        type=float,
        default=None,
        metavar="MB",
        help=(
            "Fail (exit 1) if net private `.olean.private` growth across `git diff` Lake rdeps "
            "vs `--base` exceeds `<MB>` megabytes."
        ),
    )
    p.add_argument(
        "--base-olean-dir",
        type=Path,
        default=None,
        help="Optional baseline `.lake/build/lib/lean` directory for `--fail-on-{pub,priv}-regression`.",
    )
    p.add_argument(
        "--base-json",
        type=Path,
        default=None,
        help="Optional baseline JSON output from `audit_olean_bloat.py --json`.",
    )
    p.add_argument(
        "--exclude-kraken",
        action="store_true",
        help="Skip `Kraken/`, `Kraken*.lean`, and `archive/` when running static bomb scans.",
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
        "--check-split-bombs",
        action="store_true",
        help=(
            "Run census-driven static scan for `split`, `simp* [f]`, and `delta f.match_N` "
            "against large (`>= K` arms) or string-literal matcher roots."
        ),
    )
    p.add_argument(
        "--fail-on-split-bombs",
        action="store_true",
        help="Implies `--check-split-bombs`; exit 1 if any split-bomb hit is found.",
    )
    p.add_argument(
        "--split-bomb-min-arms",
        type=int,
        default=DEFAULT_SPLIT_BOMB_MIN_ARMS,
        help=f"Minimum arm count threshold `K` for `--check-split-bombs` (default: {DEFAULT_SPLIT_BOMB_MIN_ARMS}).",
    )
    p.add_argument(
        "--base",
        type=str,
        default=None,
        help="Git ref for diff mode / regression checks: scan `.lean` files/rdeps changed since `<ref>`.",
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
        help="Optional explicit `.lean` files or directories to scan for simp/split bombs.",
    )
    return p


def _collect_static_files(
    root: Path, base_ref: str | None, paths: Sequence[Path], *, exclude_kraken: bool = False
) -> list[Path]:
    root_resolved = root.resolve()
    if paths:
        out: list[Path] = []
        for p in paths:
            full = p if p.is_absolute() else (root / p)
            if full.is_file() and full.suffix == ".lean":
                out.append(full)
            elif full.is_dir():
                out.extend(iter_lean_files(full))
        if not exclude_kraken:
            return out
        return [
            f for f in out
            if not _is_excluded_kraken_rel(
                f.resolve().relative_to(root_resolved).as_posix()
                if f.resolve().is_relative_to(root_resolved) else f.as_posix()
            )
        ]
    if base_ref is not None:
        return list_changed_lean_files(root, base_ref, exclude_kraken=exclude_kraken)
    return iter_lean_files(root, exclude_kraken=exclude_kraken)


def _print_regression_report(kind: str, report: _RegressionReportBase) -> None:
    status = "FAIL" if report.exceeded else "OK"
    print(
        f"{kind} regression check (base={report.base_ref}, "
        f"rdeps={report.rdeps_count}, checked={report.checked_count}, "
        f"unbaselined={report.unbaselined_count}, "
        f"baseline={report.baseline_kind}): {status} "
        f"(delta={report.total_delta_mb:+.2f} MB, limit={report.threshold_mb:.2f} MB)"
    )
    for it in report.items[:15]:
        cv = getattr(it, f"cur_{kind}_bytes")
        bv = getattr(it, f"base_{kind}_bytes")
        b_desc = "new" if bv is None else f"{bv / 1e6:.2f}"
        print(f"  {it.delta_bytes / 1e6:+7.2f} MB (cur={cv / 1e6:.2f}, base={b_desc})  {it.module}")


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
        or args.check_split_bombs
        or args.fail_on_split_bombs
    )
    want_pub_reg = args.fail_on_pub_regression is not None
    want_priv_reg = args.fail_on_priv_regression is not None
    want_reg = want_pub_reg or want_priv_reg
    implicit_static = (
        (not has_explicit_static)
        and (not want_reg)
        and (args.base is not None or bool(args.paths))
    )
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
    check_split_bombs = args.check_split_bombs or args.fail_on_split_bombs
    fail_opwp = args.fail_on_opwp or args.fail_on_simp_bombs
    fail_interp_simp = args.fail_on_interp_simp or args.fail_on_simp_bombs
    fail_arrset_simp = args.fail_on_arrset_simp or args.fail_on_simp_bombs
    fail_split_bombs = args.fail_on_split_bombs

    run_census = (args.top > 0) if args.census is None else bool(args.census)
    reg_base_ref = args.base if args.base is not None else "HEAD~1"
    only_reg_olean_scan = want_reg and not (args.top > 0 or run_census or check_split_bombs)
    precomputed_rdeps: list[str] | None = None
    reg_mod_filter: frozenset[str] | None = None
    if only_reg_olean_scan:
        precomputed_rdeps = compute_changed_module_rdeps(root, reg_base_ref)
        if precomputed_rdeps:
            reg_mod_filter = frozenset(precomputed_rdeps)
    need_olean_scan = (
        (args.top > 0)
        or run_census
        or check_split_bombs
        or (want_reg and (precomputed_rdeps is None or bool(precomputed_rdeps)))
    )

    olean_dirs: list[tuple[str, Path]] = []
    all_stats: list[OleanStat] = []
    top_stats: list[OleanStat] = []
    total_stale = 0
    census: CensusSummary | None = None
    decl_kinds: dict[str, int] = {}
    if need_olean_scan:
        olean_dirs = resolve_olean_dirs(
            root,
            args.olean_dir,
            allow_warm_fallback=not args.no_warm_fallback,
            warm_dir=args.warm_dir,
        )
        if olean_dirs:
            all_stats, total_stale, census, decl_kinds = _scan_and_census_olean_dirs(
                olean_dirs,
                min_pub_mb=args.min_pub_mb,
                min_congr=args.min_congr,
                sort_by=args.sort,
                source_root=root,
                fresh_only=args.fresh_only,
                run_census=run_census,
                count_objs=run_census,
                collect_matchers=check_split_bombs or run_census,
                module_filter=reg_mod_filter,
            )
            if args.top > 0:
                top_stats = all_stats[: args.top]

    opwp_hits: list[OpWpHit] = []
    interp_simp_hits: list[InterpSimpHit] = []
    arrset_simp_hits: list[ArrSetSimpHit] = []
    split_bomb_hits: list[SplitBombHit] = []
    bomb_roots: dict[str, MatcherRootCensus] = {}
    scanned_lean_count = 0
    if check_opwp or check_interp_simp or check_arrset_simp or check_split_bombs:
        lean_files = _collect_static_files(
            root,
            args.base,
            args.paths,
            exclude_kraken=args.exclude_kraken,
        )
        scanned_lean_count = len(lean_files)
        if check_opwp or check_interp_simp or check_arrset_simp:
            opwp_hits, interp_simp_hits, arrset_simp_hits = scan_simp_bombs_in_files(
                root,
                lean_files,
                check_opwp=check_opwp,
                check_interp_simp=check_interp_simp,
                check_arrset_simp=check_arrset_simp,
            )
        if check_split_bombs:
            bomb_roots, all_tails = build_bomb_roots_from_census(
                census,
                min_arms=args.split_bomb_min_arms,
                decl_kinds=decl_kinds,
            )
            split_bomb_hits = scan_split_bombs_in_files(
                root,
                lean_files,
                bomb_roots,
                all_tails=all_tails,
            )

    pub_reg_report: PubRegressionReport | None = None
    priv_reg_report: PrivRegressionReport | None = None
    if want_reg:
        if precomputed_rdeps is None:
            precomputed_rdeps = compute_changed_module_rdeps(root, reg_base_ref)
        reg_kw = dict(
            olean_dirs=olean_dirs, base_olean_dir=args.base_olean_dir,
            base_json=args.base_json, warm_dir=args.warm_dir, rdeps=precomputed_rdeps,
        )
        if want_pub_reg:
            pub_reg_report = check_pub_regression(
                root, reg_base_ref, float(args.fail_on_pub_regression), all_stats, **reg_kw
            )
        if want_priv_reg:
            priv_reg_report = check_priv_regression(
                root, reg_base_ref, float(args.fail_on_priv_regression), all_stats, **reg_kw
            )

    total_pub_bytes = sum(s.pub_bytes for s in all_stats)
    total_all_bytes = sum(s.total_bytes for s in all_stats)
    total_congr = sum(s.congr_eq_count for s in all_stats)

    if args.json:
        top_reg = args.top if args.top > 0 else 20
        payload: dict[str, object] = {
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
            "census_enabled": run_census,
            "census": census.to_dict(top_n=args.top) if (run_census and census is not None) else None,
            "pub_regression": pub_reg_report.to_dict(top_n=top_reg)
            if pub_reg_report is not None
            else None,
            "priv_regression": priv_reg_report.to_dict(top_n=top_reg)
            if priv_reg_report is not None
            else None,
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
            "split_bombs_checked": check_split_bombs,
            "split_bombs_scanned_files": scanned_lean_count if check_split_bombs else 0,
            "split_bombs_min_arms": args.split_bomb_min_arms,
            "split_bombs_root_count": len(bomb_roots),
            "split_bombs_hit_count": len(split_bomb_hits),
            "split_bombs_hits": [asdict(h) for h in split_bomb_hits],
            "simp_bombs_scanned_files": scanned_lean_count,
            "simp_bombs_hit_count": (
                len(opwp_hits) + len(interp_simp_hits) + len(arrset_simp_hits)
            ),
        }
        print(json.dumps(payload, indent=2))
    else:
        if args.top > 0 or run_census:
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
                if args.top > 0 and top_stats:
                    show_cen = bool(run_census and census is not None and census.binary_module_count > 0)
                    extra_hdr = f" {'RlzMB':>7} {'PubObj':>9} {'PrivObj':>9}" if show_cen else ""
                    print(f"{'Pub MB':>8} {'Tot MB':>8} {'Congr':>6}{extra_hdr}  Module")
                    for s in top_stats:
                        stale_tag = " [STALE]" if s.stale else ""
                        extra_col = (
                            f" {s.realized_pub_mb:7.2f} {s.pub_objs:9d} {s.priv_objs:9d}"
                            if show_cen
                            else ""
                        )
                        print(f"{s.pub_mb:8.2f} {s.total_mb:8.2f} {s.congr_eq_count:6d}{extra_col}  {s.module}{stale_tag}")
        if run_census and census is not None and census.binary_module_count > 0:
            print(
                f"olean census ({census.binary_module_count} binary modules): "
                f"pub=({census.pub_consts} consts, {census.pub_objs} objs), "
                f"priv=({census.priv_consts} consts, {census.priv_objs} objs)"
            )
            print(
                f"{'Class':<10} {'PubConst':>9} {'PubObjs':>11} {'Pub%':>6} {'PubMB':>7} "
                f"{'PrivConst':>10} {'PrivObjs':>11} {'Priv%':>6} {'PrivMB':>7}"
            )
            for cname in CENSUS_CLASSES:
                pc = census.pub_classes[cname]
                vc = census.priv_classes[cname]
                print(
                    f"{cname:<10} {pc['consts']:9d} {pc['objs']:11d} "
                    f"{100.0 * float(pc['share']):5.1f}% {float(pc['est_mb']):7.2f} "
                    f"{vc['consts']:10d} {vc['objs']:11d} "
                    f"{100.0 * float(vc['share']):5.1f}% {float(vc['est_mb']):7.2f}"
                )
            shown_roots = census.roots if args.top <= 0 else census.roots[: args.top]
            if shown_roots:
                print(
                    f"top matcher roots ({len(shown_roots)}/{len(census.roots)}): "
                    f"{'EstPub':>7} {'EstPrv':>7} {'PubObjs':>10} {'PrivObjs':>10} "
                    f"{'Consts':>7} {'Mods':>5} {'Arms':>4} {'Str':>3}  Root"
                )
                for r in shown_roots:
                    print(
                        f"  {r.est_pub_mb:6.2f}  {r.est_priv_mb:6.2f} "
                        f"{r.pub_objs:10d} {r.priv_objs:10d} "
                        f"{r.pub_consts + r.priv_consts:7d} {r.modules:5d} "
                        f"{r.max_arms:4d} {'Y' if r.has_str_lit else '.':>3}  {r.root}"
                    )
        if pub_reg_report is not None:
            _print_regression_report("pub", pub_reg_report)
        if priv_reg_report is not None:
            _print_regression_report("priv", priv_reg_report)
        scope = f"base={args.base}" if args.base else f"{scanned_lean_count} files"
        for flag, title, hits in (
            (check_opwp, "opwp simp check", opwp_hits),
            (check_interp_simp, "Operation.interp simp check", interp_simp_hits),
            (check_arrset_simp, "ArrVals/ArrayFieldTag simp check", arrset_simp_hits),
        ):
            if flag:
                print(f"{title} ({scope}): {len(hits)} hit(s)")
                for h in hits:
                    print(f"  {h.file}:{h.line} [{h.tactic}]: {h.snippet}")
        if check_split_bombs:
            print(
                f"split-bomb check ({scope}, roots={len(bomb_roots)}, "
                f"min_arms={args.split_bomb_min_arms}): {len(split_bomb_hits)} hit(s)"
            )
            for h in split_bomb_hits:
                str_tag = ",str" if h.has_str_lit else ""
                print(
                    f"  {h.file}:{h.line} [{h.tactic} {h.symbol} -> {h.root} "
                    f"(arms={h.max_arms}{str_tag})]: {h.snippet}"
                )

    if (
        (fail_opwp and opwp_hits)
        or (fail_interp_simp and interp_simp_hits)
        or (fail_arrset_simp and arrset_simp_hits)
        or (fail_split_bombs and split_bomb_hits)
        or (pub_reg_report is not None and pub_reg_report.exceeded)
        or (priv_reg_report is not None and priv_reg_report.exceeded)
    ):
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
