#!/usr/bin/env python3
"""Fast static + artifact auditor for Lean 4 `.olean*` bloat, census & regressions.

Provides five bloat diagnostics and CI regression guards:
  1. Static `OpCode.wp` check (`--check-opwp` / `--fail-on-opwp`): flags `simp` / `simpa` /
     `simp_all` / `simp_rw` / `simp_arith` / `attribute [... simp ...]` mentions of `OpCode.wp`
     (which forces Lean 4 to synthesize 67 `OpCode.wp.match_1.congr_eq_*` / `eq_*` lemmas into
     the module's public `.olean`, adding 5-10 MB per file). `dsimp` / `dsimp only` is safe.
  2. Static `Operation.interp` / `AvxOperation.interp` check (`--check-interp-simp` /
     `--fail-on-interp-simp`): flags `simp*` / `attribute [... simp ...]` mentions of
     `Operation.interp` (up to 95 arms) or `AvxOperation.interp` (61 arms). `dsimp` / `dsimp only`
     and non-matching names such as `Operation.interp_mono` or `AvxOperation.interp_mono` are
     ignored.
  3. Static `ArrVals.{set,get}` / `ArrayFieldTag.{elemTy,ptr}` check (`--check-arrset-simp` /
     `--fail-on-arrset-simp`): flags `simp*` / `attribute [... simp ...]` mentions of those
     41-arm `ArrayFieldTag` matchers (which forces Lean 4 to synthesize 41 `congr_eq_*` lemmas
     into the module's public `.olean`, adding ~1-2.1 MB per Kissat proof file). `dsimp` /
     `dsimp only` and rewrite lemmas such as `ArrVals.get_set_of_not_mem` or
     `ArrayFieldTag.ptr_congr_hdr` are ignored. Combined convenience flags `--check-simp-bombs` /
     `--fail-on-simp-bombs` run all three static checks.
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
import stat as stat_mod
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

from _audit_olean_regression import (  # noqa: E402
    ATTR_CMD_RE,
    DECL_START_RE,
    GIT_SUBPROCESS_TIMEOUT_SEC,
    GUILLEMET_RE,
    KRAKEN_EXCLUDE_DIRS,
    LOCAL_FUN_RE,
    LOCAL_HAVE_RE,
    LOCAL_INTRO_RE,
    LOCAL_LET_RE,
    LOCAL_PARAM_RE,
    LOCAL_TUPLE_BINDER_RE,
    OPEN_IN_RE,
    SIMPLE_IDENT_RE,
    PrivRegressionItem,
    PrivRegressionReport,
    PubRegressionItem,
    PubRegressionReport,
    _RegressionReportBase,
    _attr_adds_simp,
    _build_decl_index,
    _build_detailed_scope_index,
    _build_scope_index,
    _check_warm_root_stale,
    _collect_deleted_and_renamed_lean_modules,
    _collect_local_binders_before,
    _collect_open_in_spans,
    _evaluate_regression,
    _is_excluded_kraken_rel,
    _iter_attr_simp_targets,
    _load_base_bytes_from_json,
    _load_base_priv_bytes_from_json,
    _load_base_pub_bytes_from_json,
    _match_open_bomb,
    _module_existed_at_git_ref,
    _parse_open_clause,
    _print_regression_report,
    _reg_item_dict,
    _resolve_warm_root,
    _scan_dir_base_bytes,
    _skip_balanced,
    _skip_ws,
    _strip_guillemets,
    check_priv_regression,
    check_pub_regression,
    compute_changed_module_rdeps,
    list_changed_lean_files,
)
from _common import (  # noqa: E402
    GitFreshnessIndex,
    artifact_mtime,
    load_git_freshness_index,
    resolve_warm_main_wt,
    source_freshness_mtime,
    strip_lean_comments_and_strings,
)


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
PUB_EQ_DEF_RE = re.compile(rb"(?:^|[\x00.])eq_def(?![A-Za-z0-9_'])")
SIMP_HEAD_RE = re.compile(
    r"(?<![A-Za-z0-9_.])(simp_all|simp_rw|simp_arith|simpa|simp)(?![A-Za-z0-9_'])"
)
_IDENT_SEG = r"(?:«[^»\n]+»|[A-Za-z_][A-Za-z0-9_'?!]*)"
OPWP_RE = re.compile(
    r"(?<![A-Za-z0-9_«])(?:«OpCode»|OpCode)\.(?:«wp»|wp)(?![A-Za-z0-9_'»])"
)
OP_INTERP_RE = re.compile(
    r"(?<![A-Za-z0-9_«])"
    r"(?:(?:«Operation»|Operation)|(?:«AvxOperation»|AvxOperation))\.(?:«interp»|interp)"
    r"(?![A-Za-z0-9_.'»])"
)
ARRSET_SIMP_SUBSTRINGS = (
    "ArrVals.set",
    "ArrVals.get",
    "ArrayFieldTag.elemTy",
    "ArrayFieldTag.ptr",
)
ARRSET_SIMP_RE = re.compile(
    r"(?<![A-Za-z0-9_«])"
    r"(?:(?:«ArrVals»|ArrVals)\.(?:«set»|set|«get»|get)"
    r"|(?:«ArrayFieldTag»|ArrayFieldTag)\.(?:«elemTy»|elemTy|«ptr»|ptr))"
    r"(?![A-Za-z0-9_.'»])"
)
_OPWP_OPEN_MAP: dict[str, tuple[str, ...]] = {"OpCode": ("wp",)}
_INTERP_OPEN_MAP: dict[str, tuple[str, ...]] = {
    "Operation": ("interp",),
    "AvxOperation": ("interp",),
}
_ARRSET_OPEN_MAP: dict[str, tuple[str, ...]] = {
    "ArrVals": ("set", "get"),
    "ArrayFieldTag": ("elemTy", "ptr"),
}
EQ_SUFFIX_RE = re.compile(r"^(?:congr_eq|eq)_(\d+)$")
IDENT_TOKEN_RE = re.compile(
    rf"(?:(?:«_root_»|_root_)\.)?({_IDENT_SEG}(?:\.{_IDENT_SEG})*)"
)
DELTA_TACTIC_RE = re.compile(r"(?<![A-Za-z0-9_.])delta(?![A-Za-z0-9_'])([^\n;·⊢]*)")
SPLIT_TACTIC_RE = re.compile(r"(?<![A-Za-z0-9_.])split(?![A-Za-z0-9_'])")
SPLIT_CONTEXT_KW_RE = re.compile(
    r"(?<![A-Za-z0-9_.])(unfold|dsimp|rw)(?![A-Za-z0-9_'])([^\n;·⊢]*)"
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
    has_private: bool = True
    pub_eq_def_count: int = 0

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
            "pub_eq_def_count": self.pub_eq_def_count,
            "stale": self.stale,
            "has_private": self.has_private,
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
        if c in "+-" and pos + 1 < n and (
            stripped[pos + 1].isalpha() or stripped[pos + 1] in "_«"
        ):
            pos += 1
            while pos < n:
                if stripped[pos] == "«":
                    pos = _skip_balanced(stripped, pos, "«", "»")
                elif stripped[pos].isalnum() or stripped[pos] in "_'.":
                    pos += 1
                else:
                    break
            continue
        return None


def _find_simp_hits_with_symbol(
    src: str,
    stripped: str,
    target_re: re.Pattern[str],
    open_map: Mapping[str, tuple[str, ...]] | None = None,
) -> list[tuple[int, int, str, str, str]]:
    """Return `(simp_line, target_line, tactic, symbol, snippet)` for matching `simp*`/`attribute`."""
    orig_lines: list[str] | None = None
    hits: list[tuple[int, int, str, str, str]] = []
    bare_targets = (
        frozenset(m for members in open_map.values() for m in members)
        if open_map
        else frozenset()
    )
    want_open = bool(open_map) and any(
        (p in stripped) for p in (open_map or ())
    ) and ("open" in stripped or "namespace" in stripped)
    open_in_spans: list[tuple[int, int, list[tuple[str, frozenset[str] | None, frozenset[str]]]]] | None = None
    detailed_scopes: tuple[list[int], list[list[tuple[str, frozenset[str] | None, frozenset[str]]]]] | None = None
    decl_index: tuple[list[int], list[str]] | None = None
    binders_cache: dict[tuple[int, int], set[str]] = {}

    def _resolve_open_bare(pos: int, tok: str) -> str | None:
        nonlocal open_in_spans, detailed_scopes, decl_index
        if not want_open or tok not in bare_targets or open_map is None:
            return None
        if open_in_spans is None:
            open_in_spans = _collect_open_in_spans(stripped)
        if detailed_scopes is None:
            detailed_scopes = _build_detailed_scope_index(stripped)
        matched_sym = _match_open_bomb(pos, tok, open_map, open_in_spans, detailed_scopes)
        if matched_sym is None:
            return None
        if decl_index is None:
            decl_index = _build_decl_index(stripped)
        d_starts, _ = decl_index
        d_idx = bisect.bisect_right(d_starts, pos) - 1
        decl_start = d_starts[d_idx] if d_idx >= 0 else 0
        ck = (decl_start, pos)
        binders = binders_cache.get(ck)
        if binders is None:
            binders = _collect_local_binders_before(stripped, decl_start, pos)
            binders_cache[ck] = binders
        if tok in binders:
            return None
        return matched_sym

    def _record(head_pos: int, target_pos: int, tactic: str, symbol: str) -> None:
        nonlocal orig_lines
        if orig_lines is None:
            orig_lines = src.splitlines()
        simp_line = stripped.count("\n", 0, head_pos) + 1
        target_line = stripped.count("\n", 0, target_pos) + 1
        snippet = orig_lines[target_line - 1].strip() if 0 < target_line <= len(orig_lines) else ""
        hits.append((simp_line, target_line, tactic, _strip_guillemets(symbol), snippet))

    for m in SIMP_HEAD_RE.finditer(stripped):
        tactic = m.group(1)
        span = _parse_simp_bracket_span(stripped, m.end())
        if span is None:
            continue
        b_start, b_end = span
        bracket_body = stripped[b_start:b_end]
        target_m = target_re.search(bracket_body)
        if target_m is not None:
            _record(m.start(), b_start + target_m.start(), tactic, target_m.group(0))
            continue
        if want_open:
            for tok, is_root_q in _iter_bare_simp_tokens(bracket_body):
                if "." in tok or is_root_q:
                    continue
                sym = _resolve_open_bare(m.start(), tok)
                if sym is not None:
                    tm = re.search(rf"(?<![A-Za-z0-9_«])(?:«{re.escape(tok)}»|{re.escape(tok)})(?![A-Za-z0-9_.'»])", bracket_body)
                    t_pos = b_start + (tm.start() if tm is not None else 0)
                    _record(m.start(), t_pos, tactic, sym)
                    break

    for attr_pos, t_off, t_text in _iter_attr_simp_targets(stripped):
        target_m = target_re.search(t_text)
        if target_m is not None:
            _record(attr_pos, t_off + target_m.start(), "attribute[simp]", target_m.group(0))
            continue
        if want_open:
            for tm in IDENT_TOKEN_RE.finditer(t_text):
                if tm.group(0).startswith(("_root_.", "«_root_».")):
                    continue
                tok = _strip_guillemets(tm.group(1))
                if "." in tok:
                    continue
                sym = _resolve_open_bare(attr_pos, tok)
                if sym is not None:
                    _record(attr_pos, t_off + tm.start(), "attribute[simp]", sym)
                    break

    hits.sort(key=lambda h: (h[0], h[1], h[2]))
    return hits


def _find_simp_hits_from_stripped(
    src: str,
    stripped: str,
    target_re: re.Pattern[str],
    open_map: Mapping[str, tuple[str, ...]] | None = None,
) -> list[tuple[int, int, str, str]]:
    """Return `(simp_line, target_line, tactic, snippet)` for matching `simp*`/`attribute` calls."""
    return [
        (simp_line, target_line, tactic, snippet)
        for simp_line, target_line, tactic, _symbol, snippet in _find_simp_hits_with_symbol(
            src, stripped, target_re, open_map=open_map
        )
    ]


_OPEN_OPWP_RE = re.compile(
    r"(?<![A-Za-z0-9_.'])(?:open(?:\s+scoped)?|namespace)\b[^()\n]*(?:«OpCode»|OpCode)(?![A-Za-z0-9_'])"
)
_OPEN_INTERP_RE = re.compile(
    r"(?<![A-Za-z0-9_.'])(?:open(?:\s+scoped)?|namespace)\b[^()\n]*(?:«(?:Avx)?Operation»|(?:Avx)?Operation)(?![A-Za-z0-9_'])"
)
_OPEN_ARRSET_RE = re.compile(
    r"(?<![A-Za-z0-9_.'])(?:open(?:\s+scoped)?|namespace)\b[^()\n]*(?:«(?:ArrVals|ArrayFieldTag)»|ArrVals|ArrayFieldTag)(?![A-Za-z0-9_'])"
)


def _has_simp_or_attr_simp(text: str) -> bool:
    return "simp" in text and (
        SIMP_HEAD_RE.search(text) is not None or "attribute" in text
    )


def _has_opwp_candidate(text: str, *, simp_checked: bool = False) -> bool:
    return (
        "OpCode" in text
        and "wp" in text
        and (simp_checked or _has_simp_or_attr_simp(text))
        and ("OpCode." in text or "«OpCode»." in text or _OPEN_OPWP_RE.search(text) is not None)
    )


def _has_interp_candidate(text: str, *, simp_checked: bool = False) -> bool:
    return (
        "Operation" in text
        and "interp" in text
        and (simp_checked or _has_simp_or_attr_simp(text))
        and (
            "Operation." in text
            or "«Operation»." in text
            or "«AvxOperation»." in text
            or _OPEN_INTERP_RE.search(text) is not None
        )
    )


def _has_arrset_substring(text: str, *, simp_checked: bool = False) -> bool:
    has_arr = "ArrVals" in text and ("set" in text or "get" in text)
    has_tag = "ArrayFieldTag" in text and ("elemTy" in text or "ptr" in text)
    if not (has_arr or has_tag):
        return False
    if not (simp_checked or _has_simp_or_attr_simp(text)):
        return False
    return (
        "ArrVals." in text
        or "«ArrVals»." in text
        or "ArrayFieldTag." in text
        or "«ArrayFieldTag»." in text
        or _OPEN_ARRSET_RE.search(text) is not None
    )


def find_opwp_simp_hits(src: str, rel_path: str) -> list[OpWpHit]:
    """Return `simp*`/`attribute [simp]` hits mentioning `OpCode.wp`."""
    if not _has_opwp_candidate(src):
        return []
    stripped = strip_lean_comments_and_strings(src)
    if not _has_opwp_candidate(stripped):
        return []
    return [
        OpWpHit(file=rel_path, line=line, opwp_line=t_line, tactic=tactic, snippet=snippet)
        for line, t_line, tactic, snippet in _find_simp_hits_from_stripped(
            src, stripped, OPWP_RE, open_map=_OPWP_OPEN_MAP
        )
    ]


def find_interp_simp_hits(src: str, rel_path: str) -> list[InterpSimpHit]:
    """Return `simp*`/`attribute [simp]` hits mentioning `Operation.interp` or `AvxOperation.interp`."""
    if not _has_interp_candidate(src):
        return []
    stripped = strip_lean_comments_and_strings(src)
    if not _has_interp_candidate(stripped):
        return []
    return [
        InterpSimpHit(file=rel_path, line=line, interp_line=t_line, tactic=tactic, snippet=snippet)
        for line, t_line, tactic, snippet in _find_simp_hits_from_stripped(
            src, stripped, OP_INTERP_RE, open_map=_INTERP_OPEN_MAP
        )
    ]


def find_arrset_simp_hits(src: str, rel_path: str) -> list[ArrSetSimpHit]:
    """Return `simp*`/`attribute [simp]` hits mentioning `ArrVals.{set,get}` or `ArrayFieldTag.{elemTy,ptr}`."""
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
            src, stripped, ARRSET_SIMP_RE, open_map=_ARRSET_OPEN_MAP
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
        if "simp" not in text:
            continue
        w_opwp = check_opwp and ("OpCode" in text and "wp" in text)
        w_interp = check_interp_simp and ("Operation" in text and "interp" in text)
        w_arr = check_arrset_simp and (
            ("ArrVals" in text and ("set" in text or "get" in text))
            or ("ArrayFieldTag" in text and ("elemTy" in text or "ptr" in text))
        )
        if not (w_opwp or w_interp or w_arr):
            continue
        if not _has_simp_or_attr_simp(text):
            continue
        w_opwp = w_opwp and _has_opwp_candidate(text, simp_checked=True)
        w_interp = w_interp and _has_interp_candidate(text, simp_checked=True)
        w_arr = w_arr and _has_arrset_substring(text, simp_checked=True)
        if not (w_opwp or w_interp or w_arr):
            continue
        try:
            rel = f.resolve().relative_to(root_resolved).as_posix()
        except ValueError:
            rel = f.as_posix()
        stripped = strip_lean_comments_and_strings(text)
        if w_opwp and _has_opwp_candidate(stripped):
            opwp_hits.extend(
                OpWpHit(file=rel, line=ln, opwp_line=tl, tactic=tac, snippet=sn)
                for ln, tl, tac, sn in _find_simp_hits_from_stripped(
                    text, stripped, OPWP_RE, open_map=_OPWP_OPEN_MAP
                )
            )
        if w_interp and _has_interp_candidate(stripped):
            interp_hits.extend(
                InterpSimpHit(file=rel, line=ln, interp_line=tl, tactic=tac, snippet=sn)
                for ln, tl, tac, sn in _find_simp_hits_from_stripped(
                    text, stripped, OP_INTERP_RE, open_map=_INTERP_OPEN_MAP
                )
            )
        if w_arr and _has_arrset_substring(stripped):
            arrset_hits.extend(
                ArrSetSimpHit(file=rel, line=ln, arrset_line=tl, tactic=tac, symbol=sym, snippet=sn)
                for ln, tl, tac, sym, sn in _find_simp_hits_with_symbol(
                    text, stripped, ARRSET_SIMP_RE, open_map=_ARRSET_OPEN_MAP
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


def count_pub_eq_def_bytes(pub_data: bytes) -> int:
    """Count realized `.eq_def` constants in a public `.olean` buffer (`0` if absent)."""
    if b"eq_def" not in pub_data:
        return 0
    hdr = _parse_olean_header(pub_data)
    if hdr is None:
        return len(PUB_EQ_DEF_RE.findall(pub_data))
    _, base_addr, root = hdr
    reader = _OleanPartsReader(
        [(".olean", pub_data, memoryview(pub_data).cast("Q"), base_addr, base_addr + len(pub_data), root)]
    )
    return sum(
        1
        for _, _, nm, _, _ in reader.iter_part_constants(".olean")
        if nm == "eq_def" or nm.endswith(".eq_def")
    )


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
            "pub_eq_def_count": len(PUB_EQ_DEF_RE.findall(pub_data)) if b"eq_def" in pub_data else 0,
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
    pub_eq_def_cnt = 0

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
        if name == "eq_def" or name.endswith(".eq_def"):
            pub_eq_def_cnt += 1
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
        "pub_eq_def_count": pub_eq_def_cnt,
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
    has_private = False
    priv_bytes = 0
    try:
        st_priv = priv_path.lstat()
        if stat_mod.S_ISREG(st_priv.st_mode):
            priv_bytes = st_priv.st_size
            has_private = True
    except OSError:
        pass
    server_bytes = 0
    try:
        st_srv = srv_path.lstat()
        if stat_mod.S_ISREG(st_srv.st_mode):
            server_bytes = st_srv.st_size
    except OSError:
        pass

    if run_census or collect_matchers:
        info = inspect_olean_module(
            pub_path,
            count_objs=count_objs,
            collect_matchers=collect_matchers,
        )
        congr_cnt = int(info["congr_eq_count"])
        pub_eq_def_cnt = int(info["pub_eq_def_count"])
    else:
        try:
            pub_data = pub_path.read_bytes()
        except OSError:
            return None
        congr_cnt = len(CONGR_EQ_RE.findall(pub_data))
        pub_eq_def_cnt = count_pub_eq_def_bytes(pub_data)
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
        has_private=has_private,
        pub_eq_def_count=pub_eq_def_cnt,
    )
    return (stat, info)


def _is_non_symlink_olean(base_dir: Path, mod: str) -> Path | None:
    parts = mod.split(".")
    cur = base_dir
    for part in parts[:-1]:
        cur = cur / part
        try:
            if cur.is_symlink() or not cur.is_dir():
                return None
        except OSError:
            return None
    p = cur / (parts[-1] + ".olean")
    try:
        if p.is_symlink() or not p.is_file():
            return None
    except OSError:
        return None
    return p


def _iter_filtered_olean_files(d: Path, module_filter: frozenset[str] | None):
    if module_filter is not None and len(module_filter) <= 2048:
        for mod in sorted(module_filter):
            p = _is_non_symlink_olean(d, mod)
            if p is not None:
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
    prefer_local: bool = False,
) -> tuple[list[OleanStat], int, CensusSummary | None, dict[str, int]]:
    """Scan `.olean*` directories, preferring fresh local artifacts over warm fallback."""
    mod_filter = frozenset(module_filter) if module_filter is not None else None
    git_idx = (
        load_git_freshness_index(source_root)
        if source_root is not None
        else GitFreshnessIndex(False, None, frozenset(), {})
    )
    src_info_cache: dict[str, tuple[bool, float | None, bool]] = {}

    def _module_freshness(module: str, art_mtime: float, label: str) -> tuple[float | None, bool]:
        if source_root is None:
            return (None, False)
        cached = src_info_cache.get(module)
        if cached is None:
            rel = module.replace(".", "/") + ".lean"
            repo_rel = f"{git_idx.root_rel_prefix}/{rel}" if git_idx.root_rel_prefix else rel
            src_exists, src_mtime = source_freshness_mtime(
                source_root / rel, git_idx, repo_rel=repo_rel
            )
            is_dirty = git_idx.is_git_repo and (repo_rel in git_idx.dirty_paths)
            cached = (src_exists, src_mtime, is_dirty)
            src_info_cache[module] = cached
        src_exists, src_mtime, is_dirty = cached
        is_stale = (
            (not src_exists)
            or (src_mtime is not None and art_mtime < src_mtime)
            or (label == "warm" and is_dirty)
        )
        return (src_mtime, is_stale)

    chosen: dict[str, tuple[Path, float, str, float | None, bool]] = {}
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
                art_mtime = artifact_mtime(
                    pub_path, stem_trace=True, sidecars=(), require_sidecars_fresh=(".private",)
                )
            except OSError:
                continue
            src_mtime, is_stale = _module_freshness(module, art_mtime, label)
            prev = chosen.get(module)
            if prev is None:
                chosen[module] = (pub_path, art_mtime, label, src_mtime, is_stale)
                continue
            _, prev_mtime, prev_label, _, prev_stale = prev
            if prev_label == "local" and label == "warm":
                # Never let a newer `warm` timestamp override `local` unless `local` is stale
                # in a non-regression scan and `warm` is fresh for an unmodified file.
                if prefer_local or not prev_stale:
                    continue
                if not is_stale and art_mtime > prev_mtime:
                    chosen[module] = (pub_path, art_mtime, label, src_mtime, is_stale)
            elif prev_label == "warm" and label == "local":
                if prefer_local or not is_stale or prev_stale or art_mtime >= prev_mtime:
                    chosen[module] = (pub_path, art_mtime, label, src_mtime, is_stale)
            elif (not is_stale and prev_stale) or (
                is_stale == prev_stale and art_mtime > prev_mtime
            ):
                chosen[module] = (pub_path, art_mtime, label, src_mtime, is_stale)

    tasks: list[tuple[str, str, float, float | None, bool, str, bool, bool, bool]] = []
    stale_count = 0
    for module, (pub_path, art_mtime, label, src_mtime, is_stale) in chosen.items():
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
    return (_strip_guillemets(m.group(1)), m.group(0).startswith(("_root_.", "«_root_».")))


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
        if ch in "([{⟨«":
            depth += 1
        elif ch in ")]}⟩»":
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


def _resolve_bomb_token(
    tok: str,
    mod_name: str,
    suffix_to_roots: Mapping[str, list[str]],
    all_tails: Mapping[str, set[str]],
    *,
    active_scopes: frozenset[str] | set[str] | None = None,
    open_entries: Sequence[tuple[str, frozenset[str] | None, frozenset[str]]] | None = None,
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
    elif "." not in tok and (active_scopes is not None or open_entries is not None):
        if open_entries is not None:
            exact: list[str] = []
            suf_hits: list[str] = []
            for r in cands:
                if "." not in r:
                    exact.append(r)
                    continue
                parent = r.rsplit(".", 1)[0]
                if active_scopes and parent in active_scopes:
                    exact.append(r)
                    continue
                for ns, only, hidden in open_entries:
                    if (only is None or tok in only) and tok not in hidden:
                        if parent == ns or parent.endswith("." + ns):
                            suf_hits.append(r)
                            break
            cands = exact if exact else suf_hits
        else:
            cands = [
                r for r in cands if ("." not in r) or (r.rsplit(".", 1)[0] in (active_scopes or ()))
            ]
        if not cands:
            return None
    if len(cands) == 1:
        r = cands[0]
        if (
            active_scopes is None
            and open_entries is None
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
    """Flag `simp* [f]`, `attribute [simp] f`, `delta f.match_N`, and `split` for bomb roots."""
    if not bomb_roots:
        return []
    suffix_to_roots = (
        _suffix_to_roots if _suffix_to_roots is not None else _build_bomb_lookup(bomb_roots)
    )
    generic_tails: dict[str, list[str]] = collections.defaultdict(list)
    for r in sorted(bomb_roots):
        tail = r.rsplit(".", 1)[-1]
        if tail not in suffix_to_roots and "." in r:
            generic_tails[tail].append(r)
    tails = all_tails if all_tails is not None else {
        r.rsplit(".", 1)[-1]: {r} for r in bomb_roots
    }
    stripped = strip_lean_comments_and_strings(src)
    orig_lines = src.splitlines()
    mod_name = rel_path[:-5].replace("/", ".") if rel_path.endswith(".lean") else rel_path.replace("/", ".")
    hits: list[SplitBombHit] = []
    seen_sites: set[tuple[int, str, str]] = set()
    detailed_scopes: tuple[list[int], list[list[tuple[str, frozenset[str] | None, frozenset[str]]]]] | None = None
    open_in_spans: list[tuple[int, int, list[tuple[str, frozenset[str] | None, frozenset[str]]]]] | None = None
    decl_index: tuple[list[int], list[str]] | None = None
    binders_cache: dict[tuple[int, int], set[str]] = {}

    def _resolve_at(pos: int, tok: str, is_root_qualified: bool = False) -> str | None:
        nonlocal detailed_scopes, open_in_spans, decl_index
        tok = _strip_guillemets(tok)
        in_main = tok in suffix_to_roots
        in_generic = (not in_main) and ("." not in tok) and (not is_root_qualified) and (tok in generic_tails)
        if not in_main and not in_generic:
            return None
        if "." in tok or is_root_qualified:
            return _resolve_bomb_token(
                tok,
                mod_name,
                suffix_to_roots,
                tails,
                is_root_qualified=is_root_qualified,
            )
        if detailed_scopes is None:
            detailed_scopes = _build_detailed_scope_index(stripped)
        if open_in_spans is None:
            open_in_spans = _collect_open_in_spans(stripped)
        if decl_index is None:
            decl_index = _build_decl_index(stripped)
        s_offs, s_snaps = detailed_scopes
        s_idx = bisect.bisect_right(s_offs, pos) - 1
        entries: list[tuple[str, frozenset[str] | None, frozenset[str]]] = (
            list(s_snaps[s_idx]) if s_idx >= 0 else []
        )
        for sp_start, sp_end, opens in open_in_spans:
            if sp_start <= pos <= sp_end:
                entries.extend(opens)
        active: set[str] = {
            ns for ns, only, hidden in entries if (only is None or tok in only) and tok not in hidden
        }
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
        lookup = generic_tails if in_generic else suffix_to_roots
        return _resolve_bomb_token(
            tok,
            mod_name,
            lookup,
            tails,
            active_scopes=active,
            open_entries=entries,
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

    for attr_pos, _t_off, t_text in _iter_attr_simp_targets(stripped):
        for tm in IDENT_TOKEN_RE.finditer(t_text):
            tok = _strip_guillemets(tm.group(1))
            r = _resolve_at(
                attr_pos,
                tok,
                is_root_qualified=tm.group(0).startswith(("_root_.", "«_root_».")),
            )
            if r is not None:
                _add_hit(attr_pos, "attribute[simp]", tok, r)

    for m in DELTA_TACTIC_RE.finditer(stripped):
        for tm in IDENT_TOKEN_RE.finditer(m.group(1)):
            tok = _strip_guillemets(tm.group(1))
            if ".match_" not in tok:
                continue
            base_tok = tok.split(".match_", 1)[0]
            r = _resolve_at(
                m.start(),
                base_tok,
                is_root_qualified=tm.group(0).startswith(("_root_.", "«_root_».")),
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
                    cand_tokens.append(
                        (_strip_guillemets(tm.group(1)), tm.group(0).startswith(("_root_.", "«_root_».")))
                    )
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


@dataclass(frozen=True)
class PubEqDefRegressionItem:
    module: str
    cur_pub_eq_def: int
    base_pub_eq_def: int | None
    delta: int
    source: str

    def to_dict(self) -> dict[str, object]:
        return {
            "module": self.module,
            "cur_pub_eq_def": self.cur_pub_eq_def,
            "base_pub_eq_def": self.base_pub_eq_def,
            "delta": self.delta,
            "source": self.source,
        }


@dataclass(frozen=True)
class PubEqDefRegressionReport:
    base_ref: str
    threshold: int
    rdeps_count: int
    checked_count: int
    unbaselined_count: int
    baseline_kind: str
    total_delta: int
    max_delta: int
    exceeded: bool
    items: list[PubEqDefRegressionItem] = field(default_factory=list)
    new_modules_count: int = 0
    new_modules_eq_def: int = 0
    deleted_modules_count: int = 0
    deleted_credit: int = 0
    new_items: list[PubEqDefRegressionItem] = field(default_factory=list)
    unbuilt_rdeps_count: int = 0
    unbuilt_rdeps: list[str] = field(default_factory=list)

    def to_dict(self, *, top_n: int = 20) -> dict[str, object]:
        shown = self.items if top_n <= 0 else self.items[:top_n]
        shown_new = self.new_items if top_n <= 0 else self.new_items[:top_n]
        return {
            "base_ref": self.base_ref,
            "threshold": self.threshold,
            "rdeps_count": self.rdeps_count,
            "checked_count": self.checked_count,
            "unbaselined_count": self.unbaselined_count,
            "unbuilt_rdeps_count": self.unbuilt_rdeps_count,
            "unbuilt_rdeps": self.unbuilt_rdeps if top_n <= 0 else self.unbuilt_rdeps[:top_n],
            "new_modules_count": self.new_modules_count,
            "new_modules_eq_def": self.new_modules_eq_def,
            "deleted_modules_count": self.deleted_modules_count,
            "deleted_credit": self.deleted_credit,
            "baseline_kind": self.baseline_kind,
            "total_delta": self.total_delta,
            "max_delta": self.max_delta,
            "exceeded": self.exceeded,
            "items": [it.to_dict() for it in shown],
            "new_modules": [it.to_dict() for it in shown_new],
        }


def check_pub_eq_def_regression(
    root: Path,
    base_ref: str,
    threshold: int,
    cur_stats: Sequence[OleanStat],
    *,
    olean_dirs: Sequence[tuple[str, Path]] = (),
    base_olean_dir: Path | None = None,
    base_json: Path | None = None,
    warm_dir: Path | None = None,
    rdeps: Sequence[str] | None = None,
) -> PubEqDefRegressionReport:
    """Measure net-new public `.eq_def` constants across `git diff` rdeps vs `base_ref`."""
    del warm_dir
    eff_rdeps = list(compute_changed_module_rdeps(root, base_ref) if rdeps is None else rdeps)
    if not eff_rdeps:
        return PubEqDefRegressionReport(base_ref, threshold, 0, 0, 0, "none", 0, 0, False, [])
    rdep_set = set(eff_rdeps)
    deleted_mods, renamed_from = _collect_deleted_and_renamed_lean_modules(root, base_ref)
    base_lookup_mods = rdep_set | deleted_mods | set(renamed_from.values())

    dirs = {lbl: d for lbl, d in olean_dirs}
    local_d, warm_d = dirs.get("local"), dirs.get("warm")
    bkind, base_map = "none", {}
    if base_json is not None and base_json.is_file():
        bkind = f"json:{base_json}"
        base_map = _load_base_bytes_from_json(base_json, "pub_eq_def_count")
    elif base_olean_dir is not None and base_olean_dir.is_dir():
        bkind = f"dir:{base_olean_dir}"
        base_map = {
            s.module: s.pub_eq_def_count
            for s in scan_olean_dirs(
                [("explicit", base_olean_dir)], fresh_only=False, module_filter=base_lookup_mods
            )
        }
    elif local_d is not None and warm_d is not None:
        try:
            same_dir = local_d.resolve(strict=True) == warm_d.resolve(strict=True)
        except (OSError, RuntimeError):
            same_dir = False
        if not same_dir:
            warm_root = _resolve_warm_root(warm_d)
            if warm_root is not None and not _check_warm_root_stale(root, warm_d, base_ref):
                bkind = f"warm:{warm_d}"
                base_map = {
                    s.module: s.pub_eq_def_count
                    for s in scan_olean_dirs(
                        [("explicit", warm_d)],
                        source_root=warm_root,
                        fresh_only=True,
                        module_filter=base_lookup_mods,
                    )
                }
            else:
                bkind = f"warm-stale:{warm_d}"

    cur_by_mod = {s.module: s for s in cur_stats if s.module in rdep_set and s.source != "warm"}
    if local_d is not None and local_d.is_dir():
        missing_local = rdep_set - set(cur_by_mod)
        if missing_local:
            for s in scan_olean_dirs(
                [("local", local_d)], source_root=root, fresh_only=True, module_filter=missing_local
            ):
                cur_by_mod[s.module] = s

    has_baseline = bkind.startswith(("json:", "dir:", "warm:"))
    raw_items: list[tuple[str, int, int | None, int, str]] = []
    new_raw_items: list[tuple[str, int, int | None, int, str]] = []
    unbuilt_rdeps = sorted(rdep_set - set(cur_by_mod))
    unbaselined = len(unbuilt_rdeps)
    existing_delta = existing_shrink_credit = max_delta = 0
    new_modules_eq_def = deleted_credit = deleted_modules_count = 0
    consumed_renamed: set[str] = set()
    overwrite_deleted: set[str] = set()

    for mod in sorted(cur_by_mod):
        cur = cur_by_mod[mod]
        if cur.stale:
            unbuilt_rdeps.append(mod)
            unbaselined += 1
            continue
        cur_cnt = int(cur.pub_eq_def_count)
        orig_mod = renamed_from.get(mod)
        base_cnt: int | None = None
        if mod in base_map:
            base_cnt = base_map[mod]
            if orig_mod is not None and orig_mod != mod:
                overwrite_deleted.add(orig_mod)
        elif orig_mod is not None and orig_mod in base_map:
            base_cnt = base_map[orig_mod]
            consumed_renamed.add(orig_mod)
        elif has_baseline and orig_mod is None and not _module_existed_at_git_ref(root, base_ref, mod):
            new_modules_eq_def += cur_cnt
            new_raw_items.append((mod, cur_cnt, None, cur_cnt, cur.source))
            continue
        if base_cnt is None:
            unbaselined += 1
            continue
        delta = cur_cnt - base_cnt
        existing_delta += delta
        if delta < 0:
            existing_shrink_credit += -delta
        max_delta = max(max_delta, delta)
        raw_items.append((mod, cur_cnt, base_cnt, delta, cur.source))

    if has_baseline:
        skip_renamed = (set(renamed_from.values()) - overwrite_deleted) | consumed_renamed
        for dmod in sorted(deleted_mods | overwrite_deleted):
            if dmod not in cur_by_mod and dmod not in skip_renamed and dmod in base_map:
                d_base = base_map[dmod]
                deleted_credit += d_base
                deleted_modules_count += 1
                raw_items.append((dmod, 0, d_base, -d_base, "deleted"))

    if existing_shrink_credit + deleted_credit > 0:
        total_delta = existing_delta - deleted_credit + new_modules_eq_def
        if new_raw_items:
            max_delta = max(max_delta, *(it[3] for it in new_raw_items))
    else:
        total_delta = existing_delta

    unbuilt_rdeps.sort()
    raw_items.sort(key=lambda it: (-it[3], -it[1], it[0]))
    new_raw_items.sort(key=lambda it: (-it[1], it[0]))
    return PubEqDefRegressionReport(
        base_ref=base_ref,
        threshold=threshold,
        rdeps_count=len(eff_rdeps),
        checked_count=len(raw_items),
        unbaselined_count=unbaselined,
        baseline_kind=bkind,
        total_delta=total_delta,
        max_delta=max_delta,
        exceeded=total_delta > threshold,
        items=[PubEqDefRegressionItem(*it) for it in raw_items],
        new_modules_count=len(new_raw_items),
        new_modules_eq_def=new_modules_eq_def,
        deleted_modules_count=deleted_modules_count,
        deleted_credit=deleted_credit,
        new_items=[PubEqDefRegressionItem(*it) for it in new_raw_items],
        unbuilt_rdeps_count=len(unbuilt_rdeps),
        unbuilt_rdeps=unbuilt_rdeps,
    )


def _print_pub_eq_def_report(rep: PubEqDefRegressionReport) -> None:
    status = "FAIL" if rep.exceeded else "OK"
    new_part = f"new={rep.new_modules_count} (+{rep.new_modules_eq_def}), " if rep.new_modules_count else ""
    unb_part = f"unbuilt={rep.unbuilt_rdeps_count}, " if rep.unbuilt_rdeps_count else ""
    print(
        f"pub .eq_def regression check (base={rep.base_ref}, rdeps={rep.rdeps_count}, "
        f"checked={rep.checked_count}, {new_part}{unb_part}unbaselined={rep.unbaselined_count}, "
        f"baseline={rep.baseline_kind}): {status} (delta={rep.total_delta:+d}, limit={rep.threshold})"
    )
    for it in rep.items[:15]:
        if it.delta != 0 or rep.exceeded:
            b_desc = "new" if it.base_pub_eq_def is None else str(it.base_pub_eq_def)
            print(f"  {it.delta:+5d} (cur={it.cur_pub_eq_def}, base={b_desc})  {it.module}")


def build_arg_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        description="Audit Lean 4 `.olean*` bloat, constant-level census, regressions, and simp/split bombs."
    )
    p.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent)
    p.add_argument("--olean-dir", type=Path, default=None)
    p.add_argument("--warm-dir", type=Path, default=_default_warm_olean_dir())
    p.add_argument("--no-warm-fallback", action="store_true")
    p.add_argument("--fresh-only", action=argparse.BooleanOptionalAction, default=True)
    p.add_argument("--include-stale", action="store_false", dest="fresh_only")
    p.add_argument("--census", action=argparse.BooleanOptionalAction, default=None)
    p.add_argument("--top", type=int, default=20)
    p.add_argument("--sort", choices=("pub", "total", "congr"), default="pub")
    p.add_argument("--min-pub-mb", type=float, default=0.0)
    p.add_argument("--min-congr", type=int, default=0)
    p.add_argument("--fail-on-pub-regression", type=float, default=None, metavar="MB")
    p.add_argument("--fail-on-priv-regression", type=float, default=None, metavar="MB")
    p.add_argument(
        "--fail-on-pub-eq-def-regression",
        nargs="?",
        const=0,
        default=None,
        type=int,
        metavar="N",
        help="Fail (exit 1) if net-new public `.eq_def` constants across `git diff` rdeps exceed N (default: 0).",
    )
    p.add_argument("--base-olean-dir", type=Path, default=None)
    p.add_argument("--base-json", type=Path, default=None)
    p.add_argument("--exclude-kraken", action="store_true")
    for flag in (
        "--check-opwp", "--fail-on-opwp", "--check-interp-simp", "--fail-on-interp-simp",
        "--check-arrset-simp", "--fail-on-arrset-simp", "--check-simp-bombs",
        "--fail-on-simp-bombs", "--check-split-bombs", "--fail-on-split-bombs", "--json",
    ):
        p.add_argument(flag, action="store_true")
    p.add_argument("--split-bomb-min-arms", type=int, default=DEFAULT_SPLIT_BOMB_MIN_ARMS)
    p.add_argument("--base", type=str, default=None)
    p.add_argument("paths", nargs="*", type=Path)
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
    want_eq_def_reg = args.fail_on_pub_eq_def_regression is not None
    want_reg = want_pub_reg or want_priv_reg or want_eq_def_reg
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
    reg_stats: list[OleanStat] = []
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
            reg_stats, total_stale, census, decl_kinds = _scan_and_census_olean_dirs(
                olean_dirs,
                min_pub_mb=0.0 if want_reg else args.min_pub_mb,
                min_congr=0 if want_reg else args.min_congr,
                sort_by=args.sort,
                source_root=root,
                fresh_only=args.fresh_only,
                run_census=run_census,
                count_objs=run_census,
                collect_matchers=check_split_bombs or run_census,
                module_filter=reg_mod_filter,
                prefer_local=want_reg,
            )
            if want_reg and (args.min_pub_mb > 0.0 or args.min_congr > 0):
                min_pub_bytes = int(args.min_pub_mb * 1_000_000.0)
                all_stats = [
                    s
                    for s in reg_stats
                    if s.pub_bytes >= min_pub_bytes and s.congr_eq_count >= args.min_congr
                ]
            else:
                all_stats = reg_stats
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
    pub_eq_def_report: PubEqDefRegressionReport | None = None
    if want_reg:
        if precomputed_rdeps is None:
            precomputed_rdeps = compute_changed_module_rdeps(root, reg_base_ref)
        reg_kw = dict(
            olean_dirs=olean_dirs, base_olean_dir=args.base_olean_dir,
            base_json=args.base_json, warm_dir=args.warm_dir, rdeps=precomputed_rdeps,
            scan_olean_dirs_fn=scan_olean_dirs,
        )
        if want_pub_reg:
            pub_reg_report = check_pub_regression(
                root, reg_base_ref, float(args.fail_on_pub_regression), reg_stats, **reg_kw
            )
        if want_priv_reg:
            priv_reg_report = check_priv_regression(
                root, reg_base_ref, float(args.fail_on_priv_regression), reg_stats, **reg_kw
            )
        if want_eq_def_reg:
            pub_eq_def_report = check_pub_eq_def_regression(
                root,
                reg_base_ref,
                int(args.fail_on_pub_eq_def_regression),
                reg_stats,
                olean_dirs=olean_dirs,
                base_olean_dir=args.base_olean_dir,
                base_json=args.base_json,
                warm_dir=args.warm_dir,
                rdeps=precomputed_rdeps,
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
            "pub_eq_def_regression": pub_eq_def_report.to_dict(top_n=top_reg)
            if pub_eq_def_report is not None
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
        if pub_eq_def_report is not None:
            _print_pub_eq_def_report(pub_eq_def_report)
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
        or (pub_eq_def_report is not None and pub_eq_def_report.exceeded)
    ):
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
