#!/usr/bin/env python3
"""Shared Lean 4 module import, graph, and preflight hygiene utilities."""

from __future__ import annotations

import collections
import hashlib
import json
import multiprocessing
import os
import re
import subprocess
import sys
import threading
from collections.abc import Callable, Iterable, Mapping, Sequence
from collections.abc import Set as AbstractSet
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from typing import TypeVar

try:
    from scripts._lean_lexer import (  # type: ignore[import-not-found]
        ANY_ATTR_RE,
        ANY_IMPORT_ALL_RE,
        AXIOM_DECL_RE,
        BAD_IMPORT_ALL_RE,
        BANNED_ATTR_RE,
        BANNED_TOKEN_ALLOWLIST,
        BANNED_TOKEN_RE,
        CONFLICT_RE,
        DECL_RE,
        DEFAULT_MAX_COL,
        DEFAULT_MAX_DECL_LOC,
        DEFAULT_MAX_LOC,
        DEFAULT_MAX_PROOF_THM_LOC,
        END_SCOPE_RE,
        EXPOSE_ATTR_RE,
        EXTERN_C_INLINE_FFI_ALLOWLIST,
        EXTERN_C_INLINE_POLYFILL_ALLOWLIST,
        IMPORT_LINE_RE,
        IMPORT_RE,
        LONG_LINE_ALLOWLIST,
        MODIFIER_ONLY_RE,
        MUTUAL_OPEN_RE,
        NATIVE_CFG_PRE_RE_S,
        NATIVE_CFG_RE_S,
        NS_OPEN_RE,
        PROG_OVERRIDE_RE_S,
        PROOF_SHARD_PREFIXES,
        SEC_OPEN_RE,
        SKIP_KERNEL_TC_READONLY_FILES,
        SORRY_AX_NEGATIVE_TEST_ALLOWLIST,
        THM_DECL_RE,
        TOP_DECL_RE,
        UNSAFE_ALLOWLIST,
        UNSAFE_TOKEN_RE,
        BannedTokenScanner,
        ImportEntry,
        ImportStmt,
        ParsedLeanFile,
        _ATTR_BLOCK_RE,
        _AUDIT_BANNED_PRE_RE,
        _EXTERN_C_INLINE_ATTR_RE,
        _FAST_SINGLE_IMPORT_RE,
        _GUILLEMET_SANITIZE_RE,
        _HDR_MOD_TOKEN_RE,
        _IDENT_FIRST_RE_S,
        _IDENT_PART_RE_S,
        _IDENT_REST_RE_S,
        _MOD_IDENT_RE_S,
        _MULTILINE_NATIVE_CFG_RE,
        _MULTILINE_PROG_OVERRIDE_RE,
        _POLYFILL_OPAQUE_RE,
        _STRIP_COMMENT_RE,
        _STRIP_INTERP_CODE_RE,
        _STRIP_INTERP_STR_RE,
        _STRIP_NORMAL_RE,
        _STRIP_STR_RE,
        _UNQUOTED_IDENT_PART_RE_S,
        _UNQUOTED_MOD_IDENT_RE_S,
        _WEIRD_NEWLINES,
        _non_proof_code_lines,
        _parse_imports_lines,
        _pop_scope,
        _scan_lean_lines,
        _strip_lean_lines,
        advance_block_comment,
        audit_lean_source,
        classify_lean_diff_edit_kind,
        collect_hygiene_violations,
        is_allowed_banned_line,
        is_allowed_banned_match,
        is_allowed_extern_attr,
        is_proof_shard_path,
        iter_decide_config_matches,
        line_start_states,
        normalize_module_ident,
        parse_header_imports,
        parse_imports_text,
        scan_lean,
        seen_module_or_import,
        split_lean_file,
        strip_comments_and_strings,
        strip_comments_and_strings_checked,
        strip_comments_line,
        strip_comments_only,
        strip_lean_code,
        strip_lean_code_checked,
    )
except ImportError:
    from _lean_lexer import (  # type: ignore[import-not-found]
        ANY_ATTR_RE,
        ANY_IMPORT_ALL_RE,
        AXIOM_DECL_RE,
        BAD_IMPORT_ALL_RE,
        BANNED_ATTR_RE,
        BANNED_TOKEN_ALLOWLIST,
        BANNED_TOKEN_RE,
        CONFLICT_RE,
        DECL_RE,
        DEFAULT_MAX_COL,
        DEFAULT_MAX_DECL_LOC,
        DEFAULT_MAX_LOC,
        DEFAULT_MAX_PROOF_THM_LOC,
        END_SCOPE_RE,
        EXPOSE_ATTR_RE,
        EXTERN_C_INLINE_FFI_ALLOWLIST,
        EXTERN_C_INLINE_POLYFILL_ALLOWLIST,
        IMPORT_LINE_RE,
        IMPORT_RE,
        LONG_LINE_ALLOWLIST,
        MODIFIER_ONLY_RE,
        MUTUAL_OPEN_RE,
        NATIVE_CFG_PRE_RE_S,
        NATIVE_CFG_RE_S,
        NS_OPEN_RE,
        PROG_OVERRIDE_RE_S,
        PROOF_SHARD_PREFIXES,
        SEC_OPEN_RE,
        SKIP_KERNEL_TC_READONLY_FILES,
        SORRY_AX_NEGATIVE_TEST_ALLOWLIST,
        THM_DECL_RE,
        TOP_DECL_RE,
        UNSAFE_ALLOWLIST,
        UNSAFE_TOKEN_RE,
        BannedTokenScanner,
        ImportEntry,
        ImportStmt,
        ParsedLeanFile,
        _ATTR_BLOCK_RE,
        _AUDIT_BANNED_PRE_RE,
        _EXTERN_C_INLINE_ATTR_RE,
        _FAST_SINGLE_IMPORT_RE,
        _GUILLEMET_SANITIZE_RE,
        _HDR_MOD_TOKEN_RE,
        _IDENT_FIRST_RE_S,
        _IDENT_PART_RE_S,
        _IDENT_REST_RE_S,
        _MOD_IDENT_RE_S,
        _MULTILINE_NATIVE_CFG_RE,
        _MULTILINE_PROG_OVERRIDE_RE,
        _POLYFILL_OPAQUE_RE,
        _STRIP_COMMENT_RE,
        _STRIP_INTERP_CODE_RE,
        _STRIP_INTERP_STR_RE,
        _STRIP_NORMAL_RE,
        _STRIP_STR_RE,
        _UNQUOTED_IDENT_PART_RE_S,
        _UNQUOTED_MOD_IDENT_RE_S,
        _WEIRD_NEWLINES,
        _non_proof_code_lines,
        _parse_imports_lines,
        _pop_scope,
        _scan_lean_lines,
        _strip_lean_lines,
        advance_block_comment,
        audit_lean_source,
        classify_lean_diff_edit_kind,
        collect_hygiene_violations,
        is_allowed_banned_line,
        is_allowed_banned_match,
        is_allowed_extern_attr,
        is_proof_shard_path,
        iter_decide_config_matches,
        line_start_states,
        normalize_module_ident,
        parse_header_imports,
        parse_imports_text,
        scan_lean,
        seen_module_or_import,
        split_lean_file,
        strip_comments_and_strings,
        strip_comments_and_strings_checked,
        strip_comments_line,
        strip_comments_only,
        strip_lean_code,
        strip_lean_code_checked,
    )

LOCAL_MODULE_ROOTS: frozenset[str] = frozenset({
    "LeanQbe",
    "LeanQbeAmd64",
    "LeanQbeArm64",
    "LeanQbeBootstrap0",
    "LeanQbeTest",
    "LeanQbeBootstrap0Test",
    "Kraken",
    "KrakenAArch64",
    "KrakenRISCV",
    "LeanQbeBedrock2",
})
HUNK_NEW_RE = re.compile(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@")


def mod_to_rel_path(mod: str) -> Path:
    """Convert a Lean module name into its relative `.lean` path."""
    return Path(mod.replace(".", "/") + ".lean")


def rel_path_to_mod(rel: Path | str) -> str:
    """Convert a relative `.lean` path into its Lean module name."""
    if isinstance(rel, str):
        s = rel[:-5] if rel.endswith(".lean") else os.path.splitext(rel)[0]
        return s.replace("/", ".")
    s = rel.as_posix()
    if s.endswith(".lean"):
        return s[:-5].replace("/", ".")
    return ".".join(rel.with_suffix("").parts)


def module_to_path(root: Path, mod: str) -> Path | None:
    """Resolve a workspace-local Lean module name to a `.lean` path."""
    cand = os.path.join(os.fspath(root), mod.replace(".", "/") + ".lean")
    return Path(cand) if os.path.isfile(cand) else None


def parse_imports(path: Path | str) -> tuple[bool, list[ImportStmt]]:
    """Parse header import statements from a Lean file quickly.

    Stops immediately at the first non-comment, non-import line so large proof
    or data modules are scanned in microseconds.
    """
    with open(path, "r", encoding="utf-8") as fh:
        return _parse_imports_lines(fh)


def is_local_module(mod: str) -> bool:
    """Return True if `mod` belongs to a repo-local Lake library root."""
    return mod.split(".", 1)[0] in LOCAL_MODULE_ROOTS


def parse_diff_changed_lines(diff_text: str) -> dict[str, set[int]]:
    """Parse `git diff -U0 --no-renames` into `{rel_path: {1-based changed lines}}`."""
    out: dict[str, set[int]] = {}
    cur_file: str | None = None
    for raw in diff_text.splitlines():
        if raw.startswith("+++ "):
            if raw == "+++ /dev/null":
                cur_file = None
            elif raw.startswith("+++ b/"):
                cur_file = raw[6:]
                out.setdefault(cur_file, set())
            else:
                cur_file = None
            continue
        if cur_file is None:
            continue
        m = HUNK_NEW_RE.match(raw)
        if m:
            start = int(m.group(1))
            count = 1 if m.group(2) is None else int(m.group(2))
            if count > 0:
                out[cur_file].update(range(start, start + count))
    return out


def check_tracked_local_imports(
    root: Path,
    rel_path: str,
    text: str,
    tracked_files: AbstractSet[str],
) -> list[str]:
    """Verify every local `LeanQbe*`/`Kraken*` import in `text` is git-tracked and present."""
    errs: list[str] = []
    _, imps = parse_imports_text(text)
    for imp in imps:
        if not is_local_module(imp.module):
            continue
        imp_rel = mod_to_rel_path(imp.module).as_posix()
        on_disk = (root / imp_rel).is_file()
        if imp_rel not in tracked_files:
            if on_disk:
                errs.append(
                    f"{rel_path}:{imp.line}: imported local module `{imp.module}` "
                    f"({imp_rel}) is untracked (exists on disk but not git-tracked)"
                )
            else:
                errs.append(
                    f"{rel_path}:{imp.line}: imported local module `{imp.module}` "
                    f"({imp_rel}) is missing / not git-tracked"
                )
        elif not on_disk:
            errs.append(
                f"{rel_path}:{imp.line}: imported local module `{imp.module}` "
                f"({imp_rel}) is tracked in git but missing from working tree"
            )
    return errs


def expand_braces(pattern: str) -> list[str]:
    """Expand a single `{a,b}` brace group into concrete glob patterns."""
    m = re.search(r"\{([^{}]+)\}", pattern)
    if not m:
        return [pattern]
    prefix, suffix = pattern[: m.start()], pattern[m.end() :]
    out: list[str] = []
    for part in m.group(1).split(","):
        out.extend(expand_braces(f"{prefix}{part}{suffix}"))
    return out


_TIER1_HEADLINE_PKG_DIRS: tuple[tuple[str, ...], ...] = (
    ("tier1",),
    ("tier1", "Test"),
    ("tier1", "Examples", "PolyDenote"),
    ("examples", "native_lrat"),
    ("bv_decide_qbe",),
    ("attest", "Test"),
)
_TIER0_HEADLINE_ROOT_NS: frozenset[str] = LOCAL_MODULE_ROOTS | frozenset({
    "LeanQbeXed",
    "KrakenRunnerX64",
    "KrakenRunnerAArch64",
    "Main",
    "MainArm64",
    "Att2Intel",
    "Bedrock2C",
    "scripts",
})


def _is_tier0_headline_mod(mod: str) -> bool:
    root_ns = mod.split(".", 1)[0]
    return root_ns in _TIER0_HEADLINE_ROOT_NS or root_ns.startswith("LeanQbeClaims")


def _tier1_headline_mod_exists(root: Path, mod: str) -> bool:
    mod_rel = mod_to_rel_path(mod)
    return any(
        root.joinpath(*pkg_parts, mod_rel).is_file() for pkg_parts in _TIER1_HEADLINE_PKG_DIRS
    )


def check_headlines_static(root: Path) -> list[str]:
    """Verify every `<Module> <Const>` in `scripts/headlines.d/**/*.txt` exists & is unique."""
    hdir = root / "scripts" / "headlines.d"
    if not hdir.is_dir():
        return []
    errs: list[str] = []
    seen: dict[tuple[str, str], str] = {}
    for p in sorted(p for p in hdir.rglob("*.txt") if not p.name.startswith(".")):
        rel_h = p.relative_to(root).as_posix()
        in_tier1 = "tier1" in p.relative_to(hdir).parts
        saw_tier1_group = False
        for lineno, raw in enumerate(p.read_text(encoding="utf-8").splitlines(), 1):
            s = raw.strip()
            if not s or s.startswith("#"):
                continue
            parts = s.split()
            if in_tier1 and parts[0] == "GROUP":
                if len(parts) != 3 or parts[2] != "TIER1_ATTEST_OBS":
                    errs.append(
                        f"{rel_h}:{lineno}: expected `GROUP <suite> TIER1_ATTEST_OBS`, got `{s}`"
                    )
                else:
                    saw_tier1_group = True
                continue
            if len(parts) != 2 or parts[0] == "GROUP":
                errs.append(f"{rel_h}:{lineno}: expected `<Module> <Const>`, got `{s}`")
                continue
            mod, const = parts
            if in_tier1:
                if not saw_tier1_group:
                    errs.append(
                        f"{rel_h}:{lineno}: Tier-1 entry `{s}` missing preceding "
                        "`GROUP <suite> TIER1_ATTEST_OBS` header"
                    )
                if _is_tier0_headline_mod(mod):
                    errs.append(
                        f"{rel_h}:{lineno}: Tier-0 module `{mod}` forbidden in Tier-1 manifest"
                    )
                elif not _tier1_headline_mod_exists(root, mod):
                    errs.append(
                        f"{rel_h}:{lineno}: missing Tier-1 module `{mod}` "
                        f"(tier1/{mod_to_rel_path(mod).as_posix()})"
                    )
            else:
                mod_path = root / mod_to_rel_path(mod)
                if not mod_path.is_file():
                    errs.append(
                        f"{rel_h}:{lineno}: missing module `{mod}` "
                        f"({mod_to_rel_path(mod).as_posix()})"
                    )
            key = (mod, const)
            if key in seen:
                errs.append(
                    f"{rel_h}:{lineno}: duplicate headline `{mod} {const}` (also in {seen[key]})"
                )
            else:
                seen[key] = f"{rel_h}:{lineno}"
    return errs


_T = TypeVar("_T")
_R = TypeVar("_R")


def _fork_pool_workers(n_items: int, threshold: int = 32) -> int:
    """Return worker count for a Linux `fork` pool, or 0 for inline execution."""
    if n_items < threshold or threading.active_count() > 1:
        return 0
    if "fork" not in multiprocessing.get_all_start_methods():
        return 0
    workers = min(16, os.cpu_count() or 1)
    return workers if workers > 1 else 0


def _map_fork_or_inline(
    fn: Callable[[_T], _R],
    items: Sequence[_T],
    *,
    threshold: int = 32,
    chunksize: int = 1,
) -> list[_R]:
    """Map `fn` across `items` via a `fork` pool when large enough, else inline."""
    workers = _fork_pool_workers(len(items), threshold=threshold)
    if not workers:
        return [fn(item) for item in items]
    ctx = multiprocessing.get_context("fork")
    with ProcessPoolExecutor(max_workers=workers, mp_context=ctx) as pool:
        return list(pool.map(fn, items, chunksize=chunksize))


SUBSYSTEM_HUBS: tuple[str, ...] = (
    "LeanQbe.T.CoreHub",
    "LeanQbe.T.Wasm.Hub", "LeanQbe.T.Frontend.C0.Hub", "LeanQbe.T.LeanLCNF.Hub",
    "LeanQbe.T.FastInterp.Hub", "LeanQbe.T.Examples.Hub",
    "LeanQbe.T.Examples.BRep.Hub", "LeanQbe.T.Examples.BoringSsl.Hub",
    "LeanQbe.T.Examples.Flint.Hub", "LeanQbe.T.Examples.NumOpt.Hub",
    "LeanQbe.T.Examples.Quartz.Hub",
    "LeanQbe.T.Examples.LeanKernel.Hub",
    "LeanQbe.T.Examples.Kissat.BaseHub",
)
ROOT_LIBS: tuple[str, ...] = (
    "LeanQbe", "LeanQbeAmd64", "LeanQbeArm64", "LeanQbeBootstrap0",
)
ALL_HUBS: tuple[str, ...] = ROOT_LIBS + SUBSYSTEM_HUBS
BARRELS: frozenset[str] = frozenset(ALL_HUBS)
BARREL_PATHS: frozenset[str] = frozenset(mod_to_rel_path(m).as_posix() for m in ALL_HUBS)
KRAKEN_ROOT_FILES: frozenset[str] = frozenset({
    "Kraken.lean", "KrakenAArch64.lean", "KrakenRISCV.lean",
    "KrakenRunnerX64.lean", "KrakenRunnerAArch64.lean", "KrakenRunnerRISCV.lean",
    "Att2Intel.lean", "Bedrock2C.lean",
})
BEDROCK2_FROZEN_PREFIX = "LeanQbe/Bedrock2/"
BEDROCK2_ROOT_FILES: frozenset[str] = frozenset({"LeanQbeBedrock2.lean", "Bedrock2C.lean"})
STANDALONE_NON_LAKE_DIRS: frozenset[str] = frozenset(
    {"bv_decide_qbe", "tier1", "native", "attest", "archive", "test"}
)
KISSAT_X64_PFX: tuple[str, ...] = (
    "LeanQbe.T.Examples.Kissat.Build.Amd64.",
    "LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.",
)
KISSAT_ARM_PFX: tuple[str, ...] = (
    "LeanQbe.T.Examples.Kissat.Build.Arm64.",
    "LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.",
)
BITBLAST_X64_PFX: tuple[str, ...] = (
    "LeanQbe.T.Examples.Bitblast.Build.Amd64.",
    "LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.",
)
BITBLAST_ARM_PFX: tuple[str, ...] = (
    "LeanQbe.T.Examples.Bitblast.Build.Arm64.",
    "LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.",
)
ARISCA_X64_PFX: tuple[str, ...] = (
    "LeanQbe.T.Examples.Arisca.Build.Amd64.",
    "LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.",
)
ARISCA_ARM_PFX: tuple[str, ...] = (
    "LeanQbe.T.Examples.Arisca.Build.Arm64.",
    "LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.",
)
VIBESAT_X64_PFX: tuple[str, ...] = (
    "LeanQbe.T.Examples.Vibesat.Link.Amd64",
)
VIBESAT_ARM_PFX: tuple[str, ...] = (
    "LeanQbe.T.Examples.Vibesat.Link.Arm64",
)
CEC_X64_PFX: tuple[str, ...] = (
    "LeanQbe.T.Examples.Cec.Build.Amd64.",
    "LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.",
)
CEC_ARM_PFX: tuple[str, ...] = (
    "LeanQbe.T.Examples.Cec.Build.Arm64.",
    "LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.",
)
LEANKERNEL_AMD64_PFX: tuple[str, ...] = (
    "LeanQbe.T.Examples.LeanKernel.Accel.JitX64.",
    "LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.",
    "LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpX64",
)
LEANKERNEL_ARM_PFX: tuple[str, ...] = (
    "LeanQbe.T.Examples.LeanKernel.Accel.JitA64.",
    "LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.",
    "LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpA64",
)
NUMOPT_X64_PFX: tuple[str, ...] = (
    "LeanQbe.T.Examples.NumOpt.Amd64.",
)
NUMOPT_ARM_PFX: tuple[str, ...] = (
    "LeanQbe.T.Examples.NumOpt.Arm64.",
)
FLINT_X64_PFX: tuple[str, ...] = (
    "LeanQbe.T.Examples.Flint.Amd64.",
)
FLINT_ARM_PFX: tuple[str, ...] = (
    "LeanQbe.T.Examples.Flint.Arm64.",
)
BREP_X64_PFX: tuple[str, ...] = (
    "LeanQbe.T.Examples.BRep.Amd64.",
    "LeanQbe.T.Examples.BRep.Query.Amd64.",
)
BREP_ARM_PFX: tuple[str, ...] = (
    "LeanQbe.T.Examples.BRep.Arm64.",
    "LeanQbe.T.Examples.BRep.Query.Arm64.",
)
X64_PFX: tuple[str, ...] = (
    "Kraken.X64", "LeanQbe.T.Amd64.", *KISSAT_X64_PFX, *BITBLAST_X64_PFX, *ARISCA_X64_PFX,
    *VIBESAT_X64_PFX, *CEC_X64_PFX, *LEANKERNEL_AMD64_PFX, *NUMOPT_X64_PFX, *FLINT_X64_PFX,
    *BREP_X64_PFX,
)
ARM_PFX: tuple[str, ...] = (
    "Kraken.AArch64", "LeanQbe.T.Arm64.", *KISSAT_ARM_PFX, *BITBLAST_ARM_PFX, *ARISCA_ARM_PFX,
    *VIBESAT_ARM_PFX, *CEC_ARM_PFX, *LEANKERNEL_ARM_PFX, *NUMOPT_ARM_PFX, *FLINT_ARM_PFX,
    *BREP_ARM_PFX,
)
EXE_ROOT_TO_TARGET: dict[str, str] = {"Main": "leanqbe", "MainArm64": "leanqbe-arm64"}

FORBIDDEN_TOKENS_PRE_RE = re.compile(
    r"\b(?:sorry|sorryAx|mkSorry|evalNativeDecide|admit|bv_decide|native_decide"
    r"|ofReduceBool|ofReduceNat|trustCompiler|elabAxiom|axiom|implemented_by|extern)\b"
    rf"|{NATIVE_CFG_PRE_RE_S}"
)
FORBIDDEN_CLASS0_RE = re.compile(
    r"^(?:lakefile\.toml|lean-toolchain|lake-manifest\.json"
    r"|scripts/(?:check\.sh|common\.sh|_common\.py|_lean_lexer\.py|lean_imports\.py|headlines\.d/))"
)
CLASS0_RE = re.compile(
    r"^(?:(?:LeanQbe-)?README\.md|NOTES\.md|DEVELOPER\.md|CONTRIBUTING\.md|docs/.*|img/.*|bench/.*"
    r"|test/.*\.(?:c|h|py|sh|cnf|lrat)|scripts/(?:fast_land|all|preflight)\.sh"
    r"|scripts/(?:test_infra_speedup|select_tests)\.py)$"
)
X64_LEAN_RE = re.compile(
    r"^(?:LeanQbe/T/Amd64/.*"
    r"|LeanQbe/T/Examples/(?:Kissat|Bitblast|Arisca|Cec)/Build/(?:Oracle/)?Amd64/.*"
    r"|LeanQbe/T/Examples/Vibesat/Link/Amd64(?:/.*)?"
    r"|LeanQbe/T/Examples/LeanKernel/Accel/Jit(?:Wp)?X64/.*"
    r"|LeanQbe/T/Examples/LeanKernel/Accel/Hook/DispatchWpX64.*"
    r"|LeanQbe/T/Examples/NumOpt/Amd64/.*"
    r"|LeanQbe/T/Examples/Flint/Amd64/.*"
    r"|LeanQbe/T/Examples/BRep/(?:Query/)?Amd64/.*"
    r"|LeanQbeTest/T/[^/]*(?:X64|Amd64)[^/]*)\.lean$"
)
ARM64_LEAN_RE = re.compile(
    r"^(?:LeanQbe/T/Arm64/.*"
    r"|LeanQbe/T/Examples/(?:Kissat|Bitblast|Arisca|Cec)/Build/(?:Oracle/)?Arm64/.*"
    r"|LeanQbe/T/Examples/Vibesat/Link/Arm64(?:/.*)?"
    r"|LeanQbe/T/Examples/LeanKernel/Accel/Jit(?:Wp)?A64/.*"
    r"|LeanQbe/T/Examples/LeanKernel/Accel/Hook/DispatchWpA64.*"
    r"|LeanQbe/T/Examples/NumOpt/Arm64/.*"
    r"|LeanQbe/T/Examples/Flint/Arm64/.*"
    r"|LeanQbe/T/Examples/BRep/(?:Query/)?Arm64/.*"
    r"|LeanQbeTest/T/[^/]*(?:Arm64|A64)[^/]*)\.lean$"
)
_ARCH_NONLEAN_TAIL = r"(?:LeanQbe-)?README\.md|NOTES\.md|DEVELOPER\.md|CONTRIBUTING\.md|docs/.*"
X64_NONLEAN_RE = re.compile(rf"^(?:{_ARCH_NONLEAN_TAIL}|scripts/headlines\.d/amd64\.txt)$")
ARM64_NONLEAN_RE = re.compile(rf"^(?:{_ARCH_NONLEAN_TAIL}|scripts/headlines\.d/arm64\.txt)$")


def run_git(
    repo: Path, *args: str, check: bool = False, text: bool = True
) -> subprocess.CompletedProcess:
    """Execute `git -C <repo> <args...>` capturing stdout/stderr."""
    return subprocess.run(
        ["git", "-C", str(repo), *args], capture_output=True, text=text, check=check
    )


def is_kraken_path(rel: Path | str) -> bool:
    """Return True if `rel` resides under `Kraken/` or is a root Kraken file."""
    p = rel if isinstance(rel, Path) else Path(rel)
    return (bool(p.parts) and p.parts[0] == "Kraken") or (p.name in KRAKEN_ROOT_FILES)


def is_bedrock2_frozen_path(rel: Path | str) -> bool:
    """Return True if `rel` resides in the frozen Bedrock2 library/CLI."""
    s = rel.as_posix() if isinstance(rel, Path) else rel.replace("\\", "/")
    return s.startswith(BEDROCK2_FROZEN_PREFIX) or s in BEDROCK2_ROOT_FILES


def is_standalone_non_lake_path(rel: Path | str) -> bool:
    """Return True if `rel` is a standalone non-Lake script/fixture `.lean` file."""
    p = rel if isinstance(rel, Path) else Path(rel)
    if not p.parts:
        return False
    if p.parts[0] in STANDALONE_NON_LAKE_DIRS:
        return True
    if p.parts[0] == "scripts" and p.as_posix() not in (
        "scripts/AuditAxioms.lean",
        "scripts/AuditAxiomsIR.lean",
    ):
        return True
    return False


def modules_to_lake_targets(mods: Iterable[str]) -> list[str]:
    """Map executable root modules (`Main`, `MainArm64`) to Lake exe targets."""
    return sorted({EXE_ROOT_TO_TARGET.get(m, m) for m in mods})


def list_lean_file_strs(
    root: Path | str,
    *paths: str,
    include_untracked: bool = True,
    excludes: tuple[str, ...] = (),
) -> list[str]:
    """List `.lean` repo-relative POSIX paths via `git ls-files` (with `rglob` fallback)."""
    root_path = root if isinstance(root, Path) else Path(root)
    cmd = ["ls-files", "-z", "--cached"]
    if include_untracked:
        cmd.extend(["--others", "--exclude-standard"])
    cmd.extend(paths if paths else ("*.lean",))
    cmd.extend(f":(exclude){ex}" for ex in excludes)
    res = run_git(root_path, *cmd, text=False)
    if res.returncode == 0:
        rel_strs = {
            b.decode("utf-8")
            for b in res.stdout.split(b"\0")
            if b.endswith(b".lean") and b != b".lean" and not b.endswith(b"/.lean")
        }
        if not any("//" in s or s.startswith("./") for s in rel_strs):
            return sorted(rel_strs, key=lambda s: s.split("/"))
        return [p.as_posix() for p in sorted(Path(s) for s in rel_strs)]
    bases = [root_path / p for p in paths] if paths else [root_path]
    ex_parts = [Path(ex).parts for ex in excludes]
    out = {
        p.relative_to(root_path)
        for base in bases if base.is_dir()
        for p in base.rglob("*.lean")
        if not any(
            p.relative_to(root_path).parts[: len(ep)] == ep
            for ep in ex_parts
        )
    }
    return [p.as_posix() for p in sorted(out)]


def list_lean_files(
    root: Path, *paths: str, include_untracked: bool = True, excludes: tuple[str, ...] = ()
) -> list[Path]:
    """List `.lean` repo-relative paths via `git ls-files` (with `rglob` fallback)."""
    return [
        Path(s)
        for s in list_lean_file_strs(
            root, *paths, include_untracked=include_untracked, excludes=excludes
        )
    ]


def compute_import_closure(
    roots: Iterable[str], root: Path, *, import_cache: dict[str, list[ImportStmt]] | None = None
) -> set[str]:
    """Compute transitive import closure of `roots` across local `.lean` files."""
    cache = import_cache if import_cache is not None else {}
    root_str = os.fspath(root)
    seen: set[str] = set()
    stack = list(roots)
    while stack:
        mod = stack.pop()
        if mod in seen:
            continue
        seen.add(mod)
        imps = cache.get(mod)
        if imps is None:
            path_str = os.path.join(root_str, mod.replace(".", "/") + ".lean")
            if not os.path.isfile(path_str):
                continue
            with open(path_str, "r", encoding="utf-8") as fh:
                _, imps = _parse_imports_lines(fh)
            cache[mod] = imps
        for imp in imps:
            if imp.module not in seen:
                stack.append(imp.module)
    return seen


def bfs_rdeps(
    seeds: Iterable[str], rgraph: Mapping[str, Iterable[str]], *, max_rdeps: int | None = None
) -> list[str] | None:
    """Run BFS over `rgraph` from `seeds`, returning `None` if `max_rdeps` exceeded."""
    seed_list = sorted(set(seeds))
    if not seed_list:
        return []
    if max_rdeps is not None and len(seed_list) > max_rdeps:
        return None
    seen = set(seed_list)
    q: collections.deque[str] = collections.deque(seed_list)
    while q:
        cur = q.popleft()
        for nxt in rgraph.get(cur, ()):
            if nxt not in seen:
                seen.add(nxt)
                if max_rdeps is not None and len(seen) > max_rdeps:
                    return None
                q.append(nxt)
    return sorted(seen)


LAKE_TRACE_MODES: frozenset[str] = frozenset({"graph", "lake"})
LAKE_EDIT_KINDS: frozenset[str] = frozenset({"olean", "ir", "proof"})


def lake_trace_rdeps(
    seeds: Iterable[str],
    rev_imports: Mapping[str, Iterable[tuple[str, ImportStmt]]],
    is_module_map: Mapping[str, bool],
    *,
    edit_kind: str = "olean",
    seed_edit_kinds: Mapping[str, str] | None = None,
    max_rdeps: int | None = None,
) -> list[str] | None:
    """Compute exact Lean 4.37 / Lake 5.0 reverse rebuild closure for `seeds`."""
    if edit_kind not in LAKE_EDIT_KINDS:
        raise ValueError(
            f"invalid edit_kind {edit_kind!r}; expected one of {sorted(LAKE_EDIT_KINDS)}"
        )
    seed_list = sorted(set(seeds))
    if not seed_list:
        return []
    if max_rdeps is not None and len(seed_list) > max_rdeps:
        return None

    rebuilt: set[str] = set(seed_list)
    dirty_ch: set[tuple[str, str]] = set()
    q: collections.deque[tuple[str, str]] = collections.deque()

    def _add_ch(mod: str, ch: str) -> None:
        key = (mod, ch)
        if key not in dirty_ch:
            dirty_ch.add(key)
            q.append(key)

    for s in seed_list:
        sk = seed_edit_kinds.get(s, edit_kind) if seed_edit_kinds is not None else edit_kind
        if sk not in LAKE_EDIT_KINDS:
            raise ValueError(f"invalid seed edit_kind {sk!r} for {s}")
        if sk == "olean":
            _add_ch(s, "trans")
            _add_ch(s, "meta")
            _add_ch(s, "all")
            _add_ch(s, "legacy")
        elif sk == "ir":
            _add_ch(s, "meta")
            _add_ch(s, "all")
            _add_ch(s, "legacy")
        else:
            _add_ch(s, "all")
            _add_ch(s, "legacy")

    while q:
        b, ch = q.popleft()
        for a, imp in rev_imports.get(b, ()):
            a_is_mod = is_module_map.get(a, True)
            if ch == "legacy":
                _add_ch(a, "legacy")
                if not a_is_mod and a not in rebuilt:
                    rebuilt.add(a)
                    if max_rdeps is not None and len(rebuilt) > max_rdeps:
                        return None
            elif ch == "all":
                if imp.is_all:
                    _add_ch(a, "all")
                    if a_is_mod and a not in rebuilt:
                        rebuilt.add(a)
                        if max_rdeps is not None and len(rebuilt) > max_rdeps:
                            return None
            elif ch == "meta":
                _add_ch(a, "meta")
                if imp.is_meta:
                    if not imp.is_all:
                        _add_ch(a, "all")
                        if a_is_mod and a not in rebuilt:
                            rebuilt.add(a)
                            if max_rdeps is not None and len(rebuilt) > max_rdeps:
                                return None
                    if imp.is_public:
                        _add_ch(a, "trans")
            elif ch == "trans":
                if not imp.is_all and not imp.is_meta:
                    _add_ch(a, "all")
                    if a_is_mod and a not in rebuilt:
                        rebuilt.add(a)
                        if max_rdeps is not None and len(rebuilt) > max_rdeps:
                            return None
                    if imp.is_public:
                        _add_ch(a, "trans")

    return sorted(rebuilt)


def classify_git_edit_kind(root: Path, rel_str: str, base: str | None) -> str:
    """Classify a workspace `.lean` file against `base` as `'proof'` or `'olean'`."""
    if not base:
        return "olean"
    base_ref = base
    if run_git(root, "rev-parse", "--verify", f"{base}^{{commit}}").returncode != 0:
        return "olean"
    mb = run_git(root, "merge-base", base, "HEAD")
    if mb.returncode == 0 and mb.stdout.strip():
        base_ref = mb.stdout.strip()
    old = run_git(root, "show", f"{base_ref}:{rel_str}")
    if old.returncode != 0:
        return "olean"
    p = root / rel_str
    if not p.is_file():
        return "olean"
    return classify_lean_diff_edit_kind(old.stdout, p.read_text(encoding="utf-8"))


def classify_git_edit_kinds(
    root: Path, rel_strs: Sequence[str], base: str | None
) -> dict[str, str]:
    """Batch-classify workspace `.lean` files against `base` as `'proof'` or `'olean'`."""
    rels = list(rel_strs)
    out: dict[str, str] = {r: "olean" for r in rels}
    if not rels or not base:
        return out
    if run_git(root, "rev-parse", "--verify", f"{base}^{{commit}}").returncode != 0:
        return out
    base_ref = base
    mb = run_git(root, "merge-base", base, "HEAD")
    if mb.returncode == 0 and mb.stdout.strip():
        base_ref = mb.stdout.strip()
    payload = ("\n".join(f"{base_ref}:{r}" for r in rels) + "\n").encode("utf-8")
    proc = subprocess.run(
        ["git", "-C", str(root), "cat-file", "--batch"],
        input=payload,
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        return out
    raw = proc.stdout
    pos = 0
    for rel in rels:
        nl = raw.find(b"\n", pos)
        if nl == -1:
            break
        hdr = raw[pos:nl]
        pos = nl + 1
        if hdr.endswith(b" missing") or hdr.endswith(b" ambiguous"):
            continue
        parts = hdr.rsplit(b" ", 2)
        if len(parts) != 3:
            break
        obj_type, size_b = parts[1], parts[2]
        try:
            size = int(size_b)
        except ValueError:
            break
        body = raw[pos : pos + size]
        pos += size + 1
        if obj_type != b"blob":
            continue
        p = root / rel
        if not p.is_file():
            continue
        out[rel] = classify_lean_diff_edit_kind(
            body.decode("utf-8", errors="replace"), p.read_text(encoding="utf-8")
        )
    return out


def _scan_import_all_one(args: tuple[str, str]) -> list[tuple[str, ImportStmt]]:
    """Parse header imports of one file and return any `import all` statements."""
    root_str, rel_str = args
    full_str = os.path.join(root_str, rel_str)
    if not os.path.isfile(full_str):
        return []
    with open(full_str, "r", encoding="utf-8") as fh:
        _, imps = _parse_imports_lines(fh)
    return [(rel_str, imp) for imp in imps if imp.is_all]


_DEFAULT_MODSYS_IMPORT_ALL_ROOTS: tuple[str, ...] = (
    "LeanQbe",
    "LeanQbeTest",
    "LeanQbeBootstrap0Test",
)
_EXTRA_IMPORT_ALL_ROOTS: tuple[str, ...] = (
    "bv_decide_qbe",
    "tier1",
    "attest",
    "examples",
    "bench",
)
IMPORT_ALL_SCAN_ROOTS: tuple[str, ...] = (
    *_DEFAULT_MODSYS_IMPORT_ALL_ROOTS,
    *_EXTRA_IMPORT_ALL_ROOTS,
)


def scan_import_all_sites(
    root: Path,
    *,
    roots: tuple[str, ...] = IMPORT_ALL_SCAN_ROOTS,
    allowlist: AbstractSet[str] | Mapping[str, AbstractSet[str]] | None = None,
) -> list[tuple[str, ImportStmt]]:
    """Return `(rel_path, ImportStmt)` for every non-allowlisted `import all` under `roots`."""
    eff_roots = (
        IMPORT_ALL_SCAN_ROOTS
        if roots == _DEFAULT_MODSYS_IMPORT_ALL_ROOTS
        else roots
    )
    present_roots = tuple(r for r in eff_roots if (root / r).is_dir())
    if not present_roots:
        return []
    rel_paths = list_lean_files(
        root,
        *present_roots,
        excludes=(
            "Kraken", "LeanQbe/Bedrock2",
            "native", "archive", "third_party", ".lake", ".git",
        ),
    )
    root_str = os.fspath(root)
    work_items = [
        (root_str, rel.as_posix())
        for rel in rel_paths
        if ".lake" not in rel.parts and ".git" not in rel.parts
    ]
    raw_hits: list[tuple[str, ImportStmt]] = []
    for file_hits in _map_fork_or_inline(
        _scan_import_all_one, work_items, threshold=256, chunksize=128
    ):
        if file_hits:
            raw_hits.extend(file_hits)
    if allowlist is None:
        return raw_hits
    hits: list[tuple[str, ImportStmt]] = []
    for rel_str, imp in raw_hits:
        if isinstance(allowlist, Mapping):
            if imp.module in allowlist.get(rel_str, ()):
                continue
        elif rel_str in allowlist:
            continue
        hits.append((rel_str, imp))
    return hits


def collect_lean_rdeps(
    root: Path,
    seeds: Iterable[str],
    *,
    lean_rel_paths: Iterable[Path | str] | None = None,
    read_imports_fn: Callable[[Path], Iterable[str | ImportStmt]] | None = None,
    barrels: AbstractSet[str] = BARRELS,
    max_rdeps: int | None = None,
    trace_mode: str = "graph",
    edit_kind: str = "olean",
    seed_edit_kinds: Mapping[str, str] | None = None,
) -> list[str] | None:
    """Build non-barrel reverse-import closure of `seeds`."""
    if trace_mode not in LAKE_TRACE_MODES:
        raise ValueError(
            f"invalid trace_mode {trace_mode!r}; expected one of {sorted(LAKE_TRACE_MODES)}"
        )
    seed_set = set(seeds)
    if not seed_set:
        return []
    if max_rdeps is not None and len(seed_set) > max_rdeps:
        return None
    raw_paths = list(lean_rel_paths) if lean_rel_paths is not None else list_lean_files(root)

    if trace_mode == "lake":
        rev_imports: dict[str, list[tuple[str, ImportStmt]]] = collections.defaultdict(list)
        is_module_map: dict[str, bool] = {}
        for raw_rel in raw_paths:
            rel = raw_rel if isinstance(raw_rel, Path) else Path(raw_rel)
            if is_kraken_path(rel) or is_standalone_non_lake_path(rel):
                continue
            mod = rel_path_to_mod(rel)
            if mod in barrels:
                continue
            if read_imports_fn is not None:
                raw_imps = list(read_imports_fn(rel))
                if raw_imps and isinstance(raw_imps[0], ImportStmt):
                    is_module_map[mod] = True
                    stmts = [i for i in raw_imps if isinstance(i, ImportStmt)]
                else:
                    is_module_map[mod] = False
                    stmts = [
                        ImportStmt(line=0, module=str(i), is_public=True)
                        for i in raw_imps
                    ]
            else:
                full = root / rel
                if not full.is_file():
                    continue
                uses_mod, stmts = parse_imports(full)
                is_module_map[mod] = uses_mod
            for imp in stmts:
                if imp.module not in barrels:
                    rev_imports[imp.module].append((mod, imp))
        return lake_trace_rdeps(
            seed_set,
            rev_imports,
            is_module_map,
            edit_kind=edit_kind,
            seed_edit_kinds=seed_edit_kinds,
            max_rdeps=max_rdeps,
        )

    rgraph: dict[str, list[str]] = collections.defaultdict(list)
    for raw_rel in raw_paths:
        rel = raw_rel if isinstance(raw_rel, Path) else Path(raw_rel)
        if is_kraken_path(rel) or is_standalone_non_lake_path(rel):
            continue
        mod = rel_path_to_mod(rel)
        if mod in barrels:
            continue
        if read_imports_fn is not None:
            imps = (
                i.module if isinstance(i, ImportStmt) else str(i)
                for i in read_imports_fn(rel)
            )
        else:
            full = root / rel
            if not full.is_file():
                continue
            imps = (imp.module for imp in parse_imports(full)[1])
        for imp_mod in imps:
            if imp_mod not in barrels:
                rgraph[imp_mod].append(mod)
    return bfs_rdeps(seed_set, rgraph, max_rdeps=max_rdeps)


def classify_module_arch(
    root: Path,
    mod: str,
    cache: dict[str, str],
    stack: set[str] | None = None,
    *,
    c_gen: AbstractSet[str] = frozenset(),
    x64_only: AbstractSet[str] = frozenset(),
    arm_only: AbstractSet[str] = frozenset(),
    recurse_prefixes: tuple[str, ...] | None = None,
    missing_status: str = "generic",
    import_cache: dict[str, list[ImportStmt]] | None = None,
) -> str:
    """Classify a Lean module as `generic`, `x64`, `arm64`, or `conflict`."""
    if mod in cache:
        return cache[mod]
    if mod in c_gen:
        cache[mod] = "generic"
        return "generic"
    if mod in x64_only or mod == "LeanQbeAmd64" or mod.startswith(X64_PFX):
        cache[mod] = "x64"
        return "x64"
    if mod in arm_only or mod == "LeanQbeArm64" or mod.startswith(ARM_PFX):
        cache[mod] = "arm64"
        return "arm64"
    cur_stack = stack if stack is not None else set()
    if mod in cur_stack:
        return "generic"
    p = root / mod_to_rel_path(mod)
    if not p.is_file():
        return missing_status
    if import_cache is not None and mod in import_cache:
        imps = import_cache[mod]
    else:
        _, imps = parse_imports(p)
        if import_cache is not None:
            import_cache[mod] = imps

    arches: set[str] = set()
    nxt = cur_stack | {mod}
    for imp in imps:
        im = imp.module
        if im in c_gen:
            continue
        is_direct = (
            im in ("LeanQbeAmd64", "LeanQbeArm64") or im in x64_only or im in arm_only
            or im.startswith(X64_PFX) or im.startswith(ARM_PFX)
        )
        if recurse_prefixes is not None and not is_direct and not im.startswith(recurse_prefixes):
            continue
        sub = classify_module_arch(
            root, im, cache, nxt, c_gen=c_gen, x64_only=x64_only, arm_only=arm_only,
            recurse_prefixes=recurse_prefixes, missing_status=missing_status,
            import_cache=import_cache,
        )
        if sub in ("x64", "arm64", "conflict"):
            arches.add(sub)
    res = (
        "conflict" if ("conflict" in arches or {"x64", "arm64"} <= arches)
        else "x64" if "x64" in arches
        else "arm64" if "arm64" in arches
        else "generic"
    )
    cache[mod] = res
    return res


def read_headline_entries(lines: Iterable[str]) -> list[tuple[str, str]]:
    """Parse `<module> <constant>` pairs from headline lines."""
    entries: list[tuple[str, str]] = []
    for raw in lines:
        s = raw.strip()
        if s and not s.startswith("#"):
            parts = s.split()
            if parts[0] == "GROUP":
                continue
            if len(parts) >= 2:
                entries.append((parts[0], parts[1]))
    return entries


def collect_active_headlines(root: Path) -> list[tuple[str, str]]:
    """Collect Tier-0 `<module> <constant>` pairs from `scripts/headlines.d/` (non-`tier1/`)."""
    hdir = root / "scripts" / "headlines.d"
    files = (
        sorted(
            p
            for p in hdir.rglob("*.txt")
            if not p.name.startswith(".") and "tier1" not in p.relative_to(hdir).parts
        )
        if hdir.is_dir()
        else []
    )
    out: list[tuple[str, str]] = []
    for fp in files:
        out.extend(read_headline_entries(fp.read_text(encoding="utf-8").splitlines()))
    return out


def _scan_forbidden_one(args: tuple[str, str]) -> list[str]:
    """Scan one relative `.lean` file under `root_str` for banned tokens/axioms."""
    root_str, rel_str = args
    full_str = os.path.join(root_str, rel_str)
    if not os.path.isfile(full_str):
        return [f"{rel_str}: tracked file missing from working tree"]
    with open(full_str, "r", encoding="utf-8") as fh:
        raw_txt = fh.read()
    is_polyfill = rel_str.lstrip("./") in EXTERN_C_INLINE_POLYFILL_ALLOWLIST
    if not is_polyfill and not FORBIDDEN_TOKENS_PRE_RE.search(raw_txt):
        return []
    cleaned, unclosed_err = strip_lean_code_checked(raw_txt)
    if unclosed_err is not None:
        return [f"{rel_str}:{max(1, raw_txt.count(chr(10)) + 1)}: {unclosed_err}"]
    has_tok = bool(FORBIDDEN_TOKENS_PRE_RE.search(cleaned))
    has_opaque = is_polyfill and ("opaque" in cleaned)
    if not has_tok and not has_opaque:
        return []
    hits: list[str] = []
    for lineno, line in enumerate(cleaned.splitlines(), 1):
        if not line:
            continue
        if (
            (has_tok and (
                AXIOM_DECL_RE.search(line)
                or (BANNED_TOKEN_RE.search(line) and not is_allowed_banned_line(rel_str, line))
            ))
            or (has_opaque and _POLYFILL_OPAQUE_RE.search(line))
        ):
            hits.append(f"{rel_str}:{lineno}: {line.strip()}")
    if has_tok and ("native" in cleaned or "decide" in cleaned):
        for m in _MULTILINE_NATIVE_CFG_RE.finditer(cleaned):
            ln_no = cleaned.count(chr(10), 0, m.start()) + 1
            hit_str = f"{rel_str}:{ln_no}: {m.group(0).replace(chr(10), ' ')}"
            if hit_str not in hits:
                hits.append(hit_str)
    if has_tok:
        for m in _MULTILINE_PROG_OVERRIDE_RE.finditer(cleaned):
            if is_allowed_banned_match(rel_str, cleaned, m):
                continue
            ln_no = cleaned.count(chr(10), 0, m.start()) + 1
            if not any(h.startswith(f"{rel_str}:{ln_no}:") for h in hits):
                hits.append(f"{rel_str}:{ln_no}: {' '.join(m.group(0).split())}")
    if (
        has_tok
        and ("@[" in cleaned or "attribute" in cleaned)
        and ("extern" in cleaned or "implemented_by" in cleaned or "csimp" in cleaned)
    ):
        for m in BANNED_ATTR_RE.finditer(cleaned):
            full = _ATTR_BLOCK_RE.match(cleaned, m.start())
            if full is not None and is_allowed_extern_attr(rel_str, full.group(0)):
                continue
            hit_str = (
                f"{rel_str}:{cleaned.count(chr(10), 0, m.start()) + 1}: "
                f"{m.group(0).replace(chr(10), ' ')}"
            )
            if hit_str not in hits:
                hits.append(hit_str)
    return hits


_SCAN_CACHE_MAX_ENTRIES = 30000


def _scan_cache_version() -> str:
    """Return a short hash invalidating cached clean verdicts if scanner rules change."""
    h = hashlib.sha256()
    self_path = Path(__file__).resolve()
    lexer_mod = sys.modules.get(_strip_lean_lines.__module__)
    lexer_file = getattr(lexer_mod, "__file__", None)
    lexer_path = Path(lexer_file).resolve() if lexer_file else (self_path.parent / "_lean_lexer.py")
    for src_path in (lexer_path, self_path):
        h.update(src_path.read_bytes())
        h.update(b"\0")
    for pat in (
        FORBIDDEN_TOKENS_PRE_RE.pattern,
        BANNED_TOKEN_RE.pattern,
        BANNED_ATTR_RE.pattern,
        AXIOM_DECL_RE.pattern,
        _ATTR_BLOCK_RE.pattern,
        _EXTERN_C_INLINE_ATTR_RE.pattern,
        _POLYFILL_OPAQUE_RE.pattern,
        _MULTILINE_NATIVE_CFG_RE.pattern,
        _MULTILINE_PROG_OVERRIDE_RE.pattern,
    ):
        h.update(pat.encode("utf-8"))
        h.update(b"\0")
    for rel in sorted(EXTERN_C_INLINE_POLYFILL_ALLOWLIST):
        h.update(f"polyfill:{rel}\0".encode("utf-8"))
    for rel in sorted(EXTERN_C_INLINE_FFI_ALLOWLIST):
        h.update(f"ffi:{rel}\0".encode("utf-8"))
    for rel in sorted(SORRY_AX_NEGATIVE_TEST_ALLOWLIST):
        h.update(f"sorryax:{rel}\0".encode("utf-8"))
    for rel in sorted(SKIP_KERNEL_TC_READONLY_FILES):
        h.update(f"skiptc_ro:{rel}\0".encode("utf-8"))
    for rel, toks in sorted(BANNED_TOKEN_ALLOWLIST.items()):
        h.update(f"tok:{rel}:{','.join(sorted(toks))}\0".encode("utf-8"))
    return h.hexdigest()[:16]


def _forbidden_scan_cache_path() -> Path | None:
    """Return path to `~/.cache/lean-qbe/forbidden_scan.json`, or None if disabled."""
    if os.environ.get("LEANQBE_NO_SCAN_CACHE") == "1":
        return None
    xdg = os.environ.get("XDG_CACHE_HOME") or os.path.join(os.path.expanduser("~"), ".cache")
    return Path(xdg) / "lean-qbe" / "forbidden_scan.json"


def _load_clean_blob_cache(cache_path: Path | None, version: str) -> set[str]:
    """Load clean git-blob cache keys matching `version`."""
    if cache_path is None or not cache_path.is_file():
        return set()
    try:
        data = json.loads(cache_path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return set()
    if not isinstance(data, dict) or data.get("version") != version:
        return set()
    keys = data.get("clean")
    return {k for k in keys if isinstance(k, str)} if isinstance(keys, list) else set()


def _save_clean_blob_cache(
    cache_path: Path | None, version: str, known_clean: set[str], new_clean: set[str]
) -> None:
    """Atomically merge `new_clean` blob keys into the persistent scan cache."""
    if cache_path is None or not new_clean:
        return
    try:
        merged = _load_clean_blob_cache(cache_path, version) | known_clean | new_clean
        if len(merged) > _SCAN_CACHE_MAX_ENTRIES:
            keep = set(new_clean)
            for k in sorted(merged):
                if len(keep) >= _SCAN_CACHE_MAX_ENTRIES:
                    break
                keep.add(k)
            merged = keep
        cache_path.parent.mkdir(parents=True, exist_ok=True)
        tmp = cache_path.with_name(f"{cache_path.name}.tmp.{os.getpid()}")
        payload = json.dumps({"version": version, "clean": sorted(merged)}, separators=(",", ":"))
        tmp.write_text(payload, encoding="utf-8")
        os.replace(tmp, cache_path)
    except OSError:
        pass


def _scan_forbidden_git_index(
    root: Path, excludes: tuple[str, ...]
) -> tuple[list[str], dict[str, str], set[str]] | None:
    """Collect sorted `.lean` paths, clean tracked blob SHAs, and untracked/dirty exclusions."""
    ex_args = [f":(exclude){ex}" for ex in excludes]
    ls_res = run_git(root, "ls-files", "-s", "-z", "--cached", "*.lean", *ex_args, text=False)
    if ls_res.returncode != 0:
        return None
    diff_res = run_git(root, "diff-files", "--name-only", "-z", "*.lean", *ex_args, text=False)
    untr_res = run_git(
        root, "ls-files", "-z", "--others", "--exclude-standard", "*.lean", *ex_args, text=False
    )
    if diff_res.returncode != 0 or untr_res.returncode != 0:
        return None

    dirty_or_untracked: set[str] = set()
    for raw_b in diff_res.stdout.split(b"\0"):
        if raw_b and raw_b.endswith(b".lean"):
            dirty_or_untracked.add(raw_b.decode("utf-8"))
    untracked: set[str] = set()
    for raw_b in untr_res.stdout.split(b"\0"):
        if (
            raw_b
            and raw_b.endswith(b".lean")
            and raw_b != b".lean"
            and not raw_b.endswith(b"/.lean")
        ):
            rel = raw_b.decode("utf-8")
            untracked.add(rel)
            dirty_or_untracked.add(rel)

    blob_by_rel: dict[str, str] = {}
    all_rels: set[str] = set(untracked)
    for rec in ls_res.stdout.split(b"\0"):
        if not rec:
            continue
        meta, _, path_b = rec.partition(b"\t")
        if not path_b.endswith(b".lean") or path_b == b".lean" or path_b.endswith(b"/.lean"):
            continue
        rel = path_b.decode("utf-8")
        all_rels.add(rel)
        parts = meta.split()
        if len(parts) == 3 and parts[2] == b"0":
            sha = parts[1].decode("ascii")
            if rel in blob_by_rel:
                dirty_or_untracked.add(rel)
            else:
                blob_by_rel[rel] = sha
        else:
            dirty_or_untracked.add(rel)

    if not any("//" in s or s.startswith("./") for s in all_rels):
        sorted_rels = sorted(all_rels, key=lambda s: s.split("/"))
    else:
        sorted_rels = [p.as_posix() for p in sorted(Path(s) for s in all_rels)]
    return sorted_rels, blob_by_rel, dirty_or_untracked


def scan_forbidden_tokens_with_count(
    root: Path, *, subdir: str | None = None
) -> tuple[int, list[str]]:
    """Scan tracked/untracked non-Kraken `.lean` files (optionally restricted to `subdir`)."""
    excludes = (
        "Kraken", "Kraken*.lean", "bugfinders", "LeanQbe/Bedrock2", "LeanQbeBedrock2.lean",
        "Att2Intel.lean", "Bedrock2C.lean",
    )
    sub_norm = subdir.strip().strip("/") if subdir else ""
    sub_pfx = f"{sub_norm}/" if sub_norm else ""
    root_str = os.fspath(root)
    cache_path = _forbidden_scan_cache_path()
    cache_ver = _scan_cache_version() if cache_path is not None else ""
    git_info = _scan_forbidden_git_index(root, excludes) if cache_path is not None else None

    if git_info is None:
        all_rels = [rel.as_posix() for rel in list_lean_files(root, excludes=excludes)]
        if sub_pfx:
            all_rels = [r for r in all_rels if r.startswith(sub_pfx)]
        total_files = len(all_rels)
        items = [(root_str, r) for r in all_rels]
        clean_keys: set[str] = set()
        key_by_rel: dict[str, str] = {}
    else:
        sorted_rels, blob_by_rel, dirty_or_untracked = git_info
        if sub_pfx:
            sorted_rels = [r for r in sorted_rels if r.startswith(sub_pfx)]
        total_files = len(sorted_rels)
        clean_keys = _load_clean_blob_cache(cache_path, cache_ver)
        items = []
        key_by_rel = {}
        for rel_str in sorted_rels:
            sha = blob_by_rel.get(rel_str)
            if sha is not None and rel_str not in dirty_or_untracked:
                is_allowlisted = (
                    rel_str.lstrip("./") in EXTERN_C_INLINE_POLYFILL_ALLOWLIST
                    or rel_str.lstrip("./") in EXTERN_C_INLINE_FFI_ALLOWLIST
                    or rel_str.lstrip("./") in SORRY_AX_NEGATIVE_TEST_ALLOWLIST
                    or rel_str.lstrip("./") in SKIP_KERNEL_TC_READONLY_FILES
                    or rel_str.lstrip("./") in BANNED_TOKEN_ALLOWLIST
                )
                ckey = f"{sha}:{rel_str}" if is_allowlisted else sha
                if ckey in clean_keys and os.path.isfile(os.path.join(root_str, rel_str)):
                    continue
                key_by_rel[rel_str] = ckey
            items.append((root_str, rel_str))

    hits: list[str] = []
    dirty_hits_rels: set[str] = set()
    for (_, rel_str), file_hits in zip(
        items,
        _map_fork_or_inline(_scan_forbidden_one, items, threshold=64, chunksize=128),
    ):
        if file_hits:
            hits.extend(file_hits)
            dirty_hits_rels.add(rel_str)

    if key_by_rel:
        new_clean = {
            ckey for rel_str, ckey in key_by_rel.items()
            if rel_str not in dirty_hits_rels
        }
        _save_clean_blob_cache(cache_path, cache_ver, clean_keys, new_clean)

    return total_files, hits


def scan_forbidden_tokens(root: Path, *, subdir: str | None = None) -> list[str]:
    """Scan all tracked/untracked non-Kraken `.lean` files for banned tokens/axioms."""
    _, hits = scan_forbidden_tokens_with_count(root, subdir=subdir)
    return hits


def classify_scope_paths(files: Iterable[str]) -> str:
    """Classify changed paths into `class0`, `x64`, `arm64`, or `full`."""
    items = [ln.strip() for ln in files if ln.strip()]
    if not items:
        return "full"
    if all(
        (not f.endswith(".lean")) and (not FORBIDDEN_CLASS0_RE.match(f)) and CLASS0_RE.fullmatch(f)
        for f in items
    ):
        return "class0"
    lean_files = [f for f in items if f.endswith(".lean")]
    nonlean_files = [f for f in items if not f.endswith(".lean")]
    if (
        lean_files
        and all(X64_LEAN_RE.fullmatch(f) and "Arm64" not in f for f in lean_files)
        and all(X64_NONLEAN_RE.fullmatch(f) for f in nonlean_files)
    ):
        return "x64"
    if (
        lean_files
        and all(
            ARM64_LEAN_RE.fullmatch(f) and "X64" not in f and "Amd64" not in f for f in lean_files
        )
        and all(ARM64_NONLEAN_RE.fullmatch(f) for f in nonlean_files)
    ):
        return "arm64"
    return "full"


def _batch_read_git_blobs(root: Path, rev: str, rel_paths: list[str]) -> dict[str, str]:
    """Read tracked blobs at `rev` using one `git cat-file --batch` invocation."""
    out: dict[str, str] = {}
    if not rel_paths:
        return out
    newline_paths = [r for r in rel_paths if "\n" in r]
    batch_paths = [r for r in rel_paths if "\n" not in r]
    for rel in newline_paths:
        res = run_git(root, "show", f"{rev}:{rel}")
        if res.returncode == 0:
            out[rel] = res.stdout
    if not batch_paths:
        return out
    payload = "".join(f"{rev}:{rel}\n" for rel in batch_paths).encode("utf-8")
    proc = subprocess.run(
        ["git", "-C", str(root), "cat-file", "--batch"],
        input=payload,
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        for rel in batch_paths:
            res = run_git(root, "show", f"{rev}:{rel}")
            if res.returncode == 0:
                out[rel] = res.stdout
        return out
    buf = proc.stdout
    pos = 0
    for rel in batch_paths:
        nl = buf.find(b"\n", pos)
        if nl == -1:
            break
        hdr = buf[pos:nl].decode("utf-8", errors="replace")
        pos = nl + 1
        if hdr.endswith(" missing") or hdr.endswith(" ambiguous"):
            continue
        parts = hdr.rsplit(" ", 2)
        if len(parts) != 3:
            continue
        obj_type, size = parts[1], int(parts[2])
        raw_blob = buf[pos : pos + size]
        pos += size + 1
        if obj_type == "blob":
            out[rel] = raw_blob.decode("utf-8")
    return out


def _batch_diff_changed_lines(
    root: Path, base_ref: str, rel_paths: list[str]
) -> dict[str, set[int]]:
    """Run batched `git diff -U0` across `rel_paths` and return `{rel: {1-based lines}}`."""
    out: dict[str, set[int]] = {}
    if not rel_paths:
        return out
    if len(rel_paths) > 200:
        d_res = run_git(
            root, "-c", "core.quotepath=false", "diff", "-U0",
            "--no-renames", "--src-prefix=a/", "--dst-prefix=b/",
            base_ref, "--", "*.lean",
        )
        if d_res.returncode == 0:
            out.update(parse_diff_changed_lines(d_res.stdout))
        return out
    d_res = run_git(
        root, "-c", "core.quotepath=false", "diff", "-U0",
        "--no-renames", "--src-prefix=a/", "--dst-prefix=b/",
        base_ref, "--", *rel_paths,
    )
    if d_res.returncode == 0:
        out.update(parse_diff_changed_lines(d_res.stdout))
    return out


BARE_REPO_READ_FILE_RE = re.compile(
    r"\bIO\.FS\.read(?:Bin)?File\s*(?:\(\s*|\<\|\s*|\$\s*)?"
    r"(?:System\.FilePath\.mk\s+)?"
    r'(?<!\\)"((?:LeanQbe|tier1|native|attest|examples|tools)/[^"\n]*)"'
)


def check_bare_repo_read_file(rel_path: str, text: str) -> list[str]:
    """Reject bare CWD-relative `IO.FS.read[Bin]File "<repo-dir>/..."` in `LeanQbe/**/*.lean`."""
    norm = rel_path.lstrip("./")
    if not norm.startswith("LeanQbe/") or not norm.endswith(".lean"):
        return []
    if "IO.FS.read" not in text:
        return []
    no_cmts = strip_comments_only(text)
    if "IO.FS.read" not in no_cmts:
        return []
    errs: list[str] = []
    for m in BARE_REPO_READ_FILE_RE.finditer(no_cmts):
        lineno = no_cmts.count("\n", 0, m.start()) + 1
        bad_path = m.group(1)
        snippet = " ".join(m.group(0).split())
        errs.append(
            f"{rel_path}:{lineno}: bare CWD-relative file read `{snippet}` "
            f"(path `{bad_path}`); use `LeanQbe.T.Frontend.C0.resolveRepoFilePath` "
            "so sub-package builds (e.g. `cd tier1 && lake build ...`) work from any CWD"
        )
    return errs


def scan_bare_repo_read_files(root: Path) -> list[str]:
    """Scan all tracked/working-tree `LeanQbe/**/*.lean` files for bare CWD-relative reads."""
    errs: list[str] = []
    root_str = os.fspath(root)
    for rel_str in list_lean_file_strs(root, "LeanQbe"):
        full_str = os.path.join(root_str, rel_str)
        if not os.path.isfile(full_str):
            continue
        with open(full_str, "r", encoding="utf-8") as fh:
            text = fh.read()
        errs.extend(check_bare_repo_read_file(rel_str, text))
    return errs


def _hygiene_worker(
    args: tuple[str, str, set[str] | None],
) -> tuple[str, dict[str, object] | None, list[str]]:
    """Audit one changed `.lean` file and check its local imports."""
    root_str, rel_path, tracked_lean = args
    full_str = os.path.join(root_str, rel_path)
    if not os.path.isfile(full_str):
        return rel_path, None, []
    with open(full_str, "r", encoding="utf-8") as fh:
        text = fh.read()
    rep = audit_lean_source(
        rel_path, text, max_loc=DEFAULT_MAX_LOC, max_col=DEFAULT_MAX_COL,
        max_proof_thm_loc=DEFAULT_MAX_PROOF_THM_LOC,
        max_decl_loc=DEFAULT_MAX_DECL_LOC,
    )
    imp_errs = (
        check_tracked_local_imports(Path(root_str), rel_path, text, tracked_lean)
        if tracked_lean is not None
        else []
    )
    imp_errs.extend(check_bare_repo_read_file(rel_path, text))
    return rel_path, rep, imp_errs


def _audit_base_long_decls_worker(
    args: tuple[str, str],
) -> tuple[str, dict[tuple[str, str, str], int]]:
    """Audit `base_txt` to build the grandfathered long-decl baseline map."""
    rel_path, base_txt = args
    base_rep = audit_lean_source(
        rel_path, base_txt, max_loc=DEFAULT_MAX_LOC,
        max_col=DEFAULT_MAX_COL,
        max_proof_thm_loc=DEFAULT_MAX_PROOF_THM_LOC,
        max_decl_loc=DEFAULT_MAX_DECL_LOC,
    )
    base_long_decls: dict[tuple[str, str, str], int] = {}
    for bd in base_rep["long_decls"]:  # type: ignore[attr-defined]
        bname = str(bd["name"])
        if bname == "<anon>":
            continue
        bkey = (str(bd.get("ns", "")), str(bd["kind"]), bname)
        blines = int(bd["lines"])
        if blines > base_long_decls.get(bkey, 0):
            base_long_decls[bkey] = blines
    return rel_path, base_long_decls


_DELETED_MODULE_GUARD_PREFIXES: tuple[str, ...] = (
    "LeanQbe/",
    "LeanQbeTest/",
    "Kraken/",
    "tier1/",
)
_TIER1_SRCDIR_PREFIXES: tuple[str, ...] = (
    "Bench/GrindCheckers/field/",
    "Bench/GrindCheckers/",
    "Examples/PolyDenote/",
    "Examples/WasmSfiLz4/",
    "Test/",
)
_HYGIENE_CHANGED_EXCLUDES: tuple[str, ...] = ("bv_decide_qbe/", "tier1/", "native/", "bugfinders/")

LEGACY_RATCHET_CATEGORIES: tuple[str, ...] = (
    "legacy-sep-ac",
    "legacy-wp-stepper",
    "high-heartbeats-recdepth",
    "ad-hoc-peel-macro",
    "giant-tactic-macro-quotation",
)
LEGACY_RATCHET_HINTS: dict[str, str] = {
    "legacy-sep-ac": (
        "use FrameCalc 'fperm' (or 'sep_perm') instead of legacy 'sep_ac' / 'sep_cast ... ac_rfl'"
    ),
    "legacy-wp-stepper": (
        "use FrameCalc V2.9 'sym => fsteps' / 'fcall!' / 'fc_recipe!' instead of legacy "
        "'t_wp_unfold' / 'c0_hstraight'"
    ),
    "high-heartbeats-recdepth": (
        "split large WP proofs, switch to 'fsteps'/'fc_simp_set!'/'fc_recipe!', or add "
        "'-- preflight: allow-maxhb: <reason>' if genuinely required"
    ),
    "ad-hoc-peel-macro": (
        "import shared 'LeanQbe.T.Logic.PeelTactics' instead of defining ad-hoc local "
        "'peel*' macros"
    ),
    "giant-tactic-macro-quotation": (
        "giant tactic 'macro' quotations (>= 600 chars) bloat .olean/.ir closures by 0.4-1.3 MB; "
        "use zero-quotation FrameCalc V2.9 'fc_simp_set!' + 'fsimp'/'fleaf' or "
        "'fc_recipe!' + 'frecipe' instead"
    ),
}
LEGACY_RATCHET_ALLOWLIST_EXACT: frozenset[str] = frozenset({
    "LeanQbe/T/Logic/PeelTactics.lean",
    "LeanQbe/T/Logic/FrameCalc.lean",
    "LeanQbe/T/Logic/FrameCalcExt.lean",
    "LeanQbe/T/Logic/Rep/FrameCalcTactics.lean",
    "Kraken/SeparationTactics.lean",
})
LEGACY_RATCHET_ALLOWLIST_PREFIXES: tuple[str, ...] = (
    "LeanQbe/T/Logic/FrameCalc/",
    "LeanQbe/T/Logic/FrameCalcExt/",
    "LeanQbe/T/Logic/C0Step",
    "LeanQbeTest/T/FrameCalc",
)
GIANT_TACTIC_MACRO_CHAR_LIMIT = 600
MAX_HEARTBEATS_RATCHET_LIMIT = 800_000
MAX_REC_DEPTH_RATCHET_LIMIT = 100_000

_RATCHET_MACRO_DECL_PRE_RE = re.compile(
    r"(?:^|\n)[ \t]*(?:@\[[^\]]*\]\s*)*(?:(?:local|scoped|private|public|meta)\s+)*macro\b"
)
_RATCHET_ID_L = r"(?<![.\w'!?])"
_RATCHET_ID_R = r"(?![\w'!?])"
_LEGACY_SEP_AC_RE = re.compile(
    rf"{_RATCHET_ID_L}(?:sep_ac|sep_cast_ac){_RATCHET_ID_R}"
    rf"|{_RATCHET_ID_L}sep_cast{_RATCHET_ID_R}[^\n]*?{_RATCHET_ID_L}ac_rfl{_RATCHET_ID_R}"
)
_LEGACY_WP_STEPPER_RE = re.compile(
    rf"{_RATCHET_ID_L}(?:t_wp_unfold|c0_hstraight){_RATCHET_ID_R}"
)
_HIGH_HB_REC_RE = re.compile(
    rf"{_RATCHET_ID_L}set_option\s+(maxHeartbeats|maxRecDepth)\s+([0-9][0-9_]*){_RATCHET_ID_R}"
)
_ALLOW_MAXHB_COMMENT_RE = re.compile(r"--\s*preflight:\s*allow-maxhb:(.*)$")
_AD_HOC_PEEL_MACRO_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)*(?:(?:local|scoped|private|public|meta)\s+)*"
    r"(?:macro|elab)\b(?:\s+(?:\([^)\n]*\)|\[[^\]\n]*\]))*\s+\"peel[^\"\n]*\"",
    re.MULTILINE,
)
_MACRO_DECL_LINE_RE = re.compile(
    r"^([ \t]*)(?:@\[[^\]]*\]\s*)*(?:(?:local|scoped|private|public|meta)\s+)*(macro)\b"
)
_TACTIC_CAT_TAIL_RE = re.compile(r":\s*tactic\s*$")


def is_legacy_ratchet_allowlisted_path(rel_path: str) -> bool:
    """Return True if `rel_path` is an allowlisted tactic definition or FrameCalc test module."""
    norm = rel_path.replace("\\", "/").lstrip("./")
    return (
        norm in LEGACY_RATCHET_ALLOWLIST_EXACT
        or norm.startswith(LEGACY_RATCHET_ALLOWLIST_PREFIXES)
    )


def _is_legacy_ratchet_skipped_path(rel_path: str) -> bool:
    """Return True if `rel_path` is outside caller-ratchet scope or allowlisted."""
    norm = rel_path.replace("\\", "/").lstrip("./")
    if not norm.endswith(".lean"):
        return True
    if (
        norm.startswith("archive/")
        or norm.startswith(_HYGIENE_CHANGED_EXCLUDES)
        or is_kraken_path(norm)
        or is_bedrock2_frozen_path(norm)
    ):
        return True
    return is_legacy_ratchet_allowlisted_path(norm)


def _extract_raw_line_comment(raw_line: str, start_in_block_or_lit: bool) -> str | None:
    """Extract a trailing `-- ...` line comment from `raw_line` when outside strings/block cmts."""
    if start_in_block_or_lit or "--" not in raw_line:
        return None
    i = 0
    n = len(raw_line)
    depth = 0
    in_str = False
    while i < n:
        ch = raw_line[i]
        if depth > 0:
            if ch == "/" and i + 1 < n and raw_line[i + 1] == "-":
                depth += 1
                i += 2
                continue
            if ch == "-" and i + 1 < n and raw_line[i + 1] == "/":
                depth -= 1
                i += 2
                continue
            i += 1
            continue
        if in_str:
            if ch == "\\":
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            i += 1
            continue
        if ch == "«":
            end_g = raw_line.find("»", i + 1)
            i = (end_g + 1) if end_g != -1 else (i + 1)
            continue
        if ch == "/" and i + 1 < n and raw_line[i + 1] == "-":
            depth = 1
            i += 2
            continue
        if ch == "-" and i + 1 < n and raw_line[i + 1] == "-":
            return raw_line[i:]
        i += 1
    return None


def _has_allow_maxhb_escape(
    raw_lines: Sequence[str],
    line_states: Sequence[tuple[int, bool]],
    lineno: int,
) -> bool:
    """Return True iff `lineno` or `lineno - 1` has `-- preflight: allow-maxhb: <reason>`."""
    for check_ln in (lineno, lineno - 1):
        if check_ln < 1 or check_ln > len(raw_lines):
            continue
        in_blk_or_lit = False
        if check_ln - 1 < len(line_states):
            b_depth, in_lit = line_states[check_ln - 1]
            in_blk_or_lit = (b_depth > 0) or in_lit
        cmt = _extract_raw_line_comment(raw_lines[check_ln - 1], in_blk_or_lit)
        if cmt is None:
            continue
        m = _ALLOW_MAXHB_COMMENT_RE.match(cmt)
        if m is not None and m.group(1).strip():
            return True
    return False


def _scan_giant_tactic_macros(no_cmts: str) -> list[tuple[int, str]]:
    """Return `(1-based_line, summary)` for tactic `macro` declarations `>= 600` non-cmt chars."""
    if "macro" not in no_cmts or "tactic" not in no_cmts or "=>" not in no_cmts:
        return []
    lines = no_cmts.splitlines(keepends=True)
    line_offsets: list[int] = []
    pos = 0
    for ln in lines:
        line_offsets.append(pos)
        pos += len(ln)
    n_lines = len(lines)
    total_len = pos
    hits: list[tuple[int, str]] = []
    ln_idx = 0

    while ln_idx < n_lines:
        m_hdr = _MACRO_DECL_LINE_RE.match(lines[ln_idx])
        if m_hdr is None:
            ln_idx += 1
            continue
        decl_indent = len(m_hdr.group(1).expandtabs(2))
        macro_start = line_offsets[ln_idx] + m_hdr.start(2)
        start_lineno = ln_idx + 1

        bracket_depth = 0
        in_str = False
        arrow_pos: int | None = None
        last_nonws_end = macro_start
        cur_ln = ln_idx
        while cur_ln < n_lines:
            raw_ln = lines[cur_ln]
            stripped_ln = raw_ln.lstrip(" \t")
            has_content = bool(stripped_ln and stripped_ln not in ("\n", "\r\n"))
            if cur_ln > ln_idx and has_content and not in_str and bracket_depth == 0:
                cur_indent = len((raw_ln[: len(raw_ln) - len(stripped_ln)]).expandtabs(2))
                if cur_indent <= decl_indent:
                    break

            base_off = line_offsets[cur_ln]
            j = m_hdr.start(2) if cur_ln == ln_idx else 0
            ln_len = len(raw_ln)
            while j < ln_len:
                ch = raw_ln[j]
                if in_str:
                    last_nonws_end = base_off + j + 1
                    if ch == "\\":
                        if j + 1 < ln_len:
                            last_nonws_end = base_off + j + 2
                        j += 2
                        continue
                    if ch == '"':
                        in_str = False
                    j += 1
                    continue
                if ch.isspace():
                    j += 1
                    continue
                if ch == '"':
                    in_str = True
                    last_nonws_end = base_off + j + 1
                    j += 1
                    continue
                if ch == "«":
                    eg = raw_ln.find("»", j + 1)
                    if eg != -1:
                        last_nonws_end = base_off + eg + 1
                        j = eg + 1
                        continue
                if ch == "'" and (base_off + j == 0 or not raw_ln[j - 1].isalnum()):
                    if j + 2 < ln_len and raw_ln[j + 1] != "\\" and raw_ln[j + 2] == "'":
                        last_nonws_end = base_off + j + 3
                        j += 3
                        continue
                    if j + 3 < ln_len and raw_ln[j + 1] == "\\":
                        end_c = raw_ln.find("'", j + 3)
                        if end_c != -1 and end_c - j < 12:
                            last_nonws_end = base_off + end_c + 1
                            j = end_c + 1
                            continue
                if (
                    arrow_pos is None
                    and bracket_depth == 0
                    and ch == "="
                    and j + 1 < ln_len
                    and raw_ln[j + 1] == ">"
                ):
                    arrow_pos = base_off + j
                    last_nonws_end = base_off + j + 2
                    j += 2
                    continue
                if ch in "([{":
                    bracket_depth += 1
                elif ch in ")]}" and bracket_depth > 0:
                    bracket_depth -= 1
                last_nonws_end = base_off + j + 1
                j += 1
            cur_ln += 1

        decl_end = min(total_len, max(macro_start, last_nonws_end))
        if arrow_pos is not None and _TACTIC_CAT_TAIL_RE.search(no_cmts[macro_start:arrow_pos]):
            span_len = decl_end - macro_start
            if span_len >= GIANT_TACTIC_MACRO_CHAR_LIMIT:
                head_preview = " ".join(no_cmts[macro_start : arrow_pos + 2].split())[:72]
                hits.append((start_lineno, f"{head_preview} ({span_len} chars)"))
        ln_idx = max(ln_idx + 1, cur_ln)

    return hits


_FAST_HB_NUM_RE = re.compile(r"\b(maxHeartbeats|maxRecDepth)\b[^0-9\n]{0,32}([0-9][0-9_]*)")


def _has_high_hb_or_rec_candidate(text: str) -> bool:
    """Fast pre-check: True only if `text` contains a `>= 800k` HB or `>= 100k` RecDepth literal."""
    if "maxHeartbeats" not in text and "maxRecDepth" not in text:
        return False
    for m in _FAST_HB_NUM_RE.finditer(text):
        val = int(m.group(2).replace("_", ""))
        limit = (
            MAX_HEARTBEATS_RATCHET_LIMIT
            if m.group(1) == "maxHeartbeats"
            else MAX_REC_DEPTH_RATCHET_LIMIT
        )
        if val >= limit:
            return True
    return False


def scan_legacy_proof_ratchet_file(
    rel_path: str, text: str
) -> dict[str, list[tuple[int, str]]]:
    """Scan a single `.lean` source string for all 5 C191 legacy proof ratchet categories."""
    hits: dict[str, list[tuple[int, str]]] = {cat: [] for cat in LEGACY_RATCHET_CATEGORIES}
    if _is_legacy_ratchet_skipped_path(rel_path):
        return hits

    cand_sep = ("sep_ac" in text) or ("sep_cast_ac" in text) or (
        ("sep_cast" in text) and ("ac_rfl" in text)
    )
    cand_wp = ("t_wp_unfold" in text) or ("c0_hstraight" in text)
    cand_hb = _has_high_hb_or_rec_candidate(text)
    need_code = cand_sep or cand_wp or cand_hb
    need_peel = ('"peel' in text) and (("macro" in text) or ("elab" in text))
    need_giant_macro = (
        ("macro" in text)
        and ("tactic" in text)
        and ("=>" in text)
        and bool(_RATCHET_MACRO_DECL_PRE_RE.search(text))
    )
    if not (need_code or need_peel or need_giant_macro):
        return hits

    if need_code:
        cleaned = strip_lean_code(text)
        if "sep_ac" in cleaned or "sep_cast" in cleaned:
            for m in _LEGACY_SEP_AC_RE.finditer(cleaned):
                lineno = cleaned.count("\n", 0, m.start()) + 1
                snippet = " ".join(m.group(0).split())[:80]
                hits["legacy-sep-ac"].append((lineno, snippet))

        if "t_wp_unfold" in cleaned or "c0_hstraight" in cleaned:
            for m in _LEGACY_WP_STEPPER_RE.finditer(cleaned):
                lineno = cleaned.count("\n", 0, m.start()) + 1
                hits["legacy-wp-stepper"].append((lineno, m.group(0)))

        if "maxHeartbeats" in cleaned or "maxRecDepth" in cleaned:
            raw_lines: list[str] | None = None
            states: list[tuple[int, bool]] | None = None
            for m in _HIGH_HB_REC_RE.finditer(cleaned):
                opt_name = m.group(1)
                val = int(m.group(2).replace("_", ""))
                limit = (
                    MAX_HEARTBEATS_RATCHET_LIMIT
                    if opt_name == "maxHeartbeats"
                    else MAX_REC_DEPTH_RATCHET_LIMIT
                )
                if val < limit:
                    continue
                lineno = cleaned.count("\n", 0, m.start()) + 1
                if raw_lines is None:
                    raw_lines = text.splitlines()
                    states = line_start_states(text)
                assert states is not None
                if _has_allow_maxhb_escape(raw_lines, states, lineno):
                    continue
                hits["high-heartbeats-recdepth"].append(
                    (lineno, f"set_option {opt_name} {m.group(2)}")
                )

    if need_peel or need_giant_macro:
        no_cmts = strip_comments_only(text)
        if need_peel and "peel" in no_cmts and ("macro" in no_cmts or "elab" in no_cmts):
            for m in _AD_HOC_PEEL_MACRO_RE.finditer(no_cmts):
                lineno = no_cmts.count("\n", 0, m.start()) + 1
                snippet = " ".join(m.group(0).split())[:80]
                hits["ad-hoc-peel-macro"].append((lineno, snippet))
        if need_giant_macro and "macro" in no_cmts and "tactic" in no_cmts:
            hits["giant-tactic-macro-quotation"].extend(_scan_giant_tactic_macros(no_cmts))

    return hits


def count_legacy_proof_ratchet(rel_path: str, text: str) -> dict[str, int]:
    """Return per-category occurrence counts for a single `.lean` source string."""
    file_hits = scan_legacy_proof_ratchet_file(rel_path, text)
    return {cat: len(file_hits[cat]) for cat in LEGACY_RATCHET_CATEGORIES}


def _batch_read_git_blob_shas(root: Path, shas: Sequence[str]) -> dict[str, str]:
    """Read unique git blob objects by raw SHA in one `git cat-file --batch` invocation."""
    out: dict[str, str] = {}
    unique_shas = [s for s in dict.fromkeys(shas) if s and set(s) != {"0"}]
    if not unique_shas:
        return out
    payload = "".join(f"{s}\n" for s in unique_shas).encode("ascii")
    proc = subprocess.run(
        ["git", "-C", str(root), "cat-file", "--batch"],
        input=payload,
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        return out
    buf = proc.stdout
    pos = 0
    for sha in unique_shas:
        nl = buf.find(b"\n", pos)
        if nl == -1:
            break
        hdr = buf[pos:nl].decode("utf-8", errors="replace")
        pos = nl + 1
        if hdr.endswith(" missing") or hdr.endswith(" ambiguous"):
            continue
        parts = hdr.rsplit(" ", 2)
        if len(parts) != 3:
            continue
        obj_type, size = parts[1], int(parts[2])
        raw_blob = buf[pos : pos + size]
        pos += size + 1
        if obj_type == "blob":
            out[sha] = raw_blob.decode("utf-8")
    return out


def _parse_raw_diff_z(
    raw: bytes,
) -> tuple[dict[str, str], dict[str, str], set[str]]:
    """Parse `git diff-tree / diff-index -z` into `(before_shas, after_shas, after_paths)`."""
    before_sha_by_rel: dict[str, str] = {}
    after_sha_by_rel: dict[str, str] = {}
    after_paths: set[str] = set()
    tokens = raw.split(b"\0")
    idx = 0
    n = len(tokens)
    while idx + 1 < n:
        meta_b = tokens[idx]
        if not meta_b:
            idx += 1
            continue
        if not meta_b.startswith(b":"):
            idx += 1
            continue
        meta = meta_b[1:].decode("utf-8", errors="replace")
        rel = tokens[idx + 1].decode("utf-8", errors="surrogateescape")
        idx += 2
        if _is_legacy_ratchet_skipped_path(rel):
            continue
        parts = meta.split()
        if len(parts) < 5:
            continue
        old_sha, new_sha, status = parts[2], parts[3], parts[4]
        kind = status[0]
        if kind == "D":
            before_sha_by_rel[rel] = old_sha
        elif kind == "A":
            after_sha_by_rel[rel] = new_sha
            after_paths.add(rel)
        elif kind in ("M", "T"):
            before_sha_by_rel[rel] = old_sha
            after_sha_by_rel[rel] = new_sha
            after_paths.add(rel)
    return before_sha_by_rel, after_sha_by_rel, after_paths


def check_legacy_proof_ratchet(
    root: Path,
    base_ref: str | None,
    *,
    head_ref: str | None = None,
    untracked_lean: Iterable[str] | None = None,
) -> list[str]:
    """Enforce move/coalesce-safe `net_delta <= 0` across all 5 legacy proof ratchet categories."""
    if not base_ref:
        return []
    if head_ref is not None:
        diff_res = run_git(
            root, "-c", "core.quotepath=false",
            "diff-tree", "-r", "-z", "--no-renames", base_ref, head_ref,
            text=False,
        )
    else:
        diff_res = run_git(
            root, "-c", "core.quotepath=false",
            "diff-index", "-z", "--no-renames", base_ref,
            text=False,
        )
    if diff_res.returncode != 0:
        return []

    before_sha_by_rel, after_sha_by_rel, after_paths = _parse_raw_diff_z(diff_res.stdout)
    if head_ref is None:
        if untracked_lean is None:
            untr_res = run_git(
                root, "ls-files", "-z", "--others", "--exclude-standard", "--", "*.lean",
                text=False,
            )
            extra_untr = (
                [
                    b.decode("utf-8", errors="surrogateescape")
                    for b in untr_res.stdout.split(b"\0")
                    if b and b.endswith(b".lean")
                ]
                if untr_res.returncode == 0
                else []
            )
        else:
            extra_untr = list(untracked_lean)
        for rel in extra_untr:
            if not _is_legacy_ratchet_skipped_path(rel):
                after_paths.add(rel)

    if not before_sha_by_rel and not after_paths:
        return []

    shas_to_fetch = list(before_sha_by_rel.values())
    if head_ref is not None:
        shas_to_fetch.extend(after_sha_by_rel.values())
    blob_by_sha = _batch_read_git_blob_shas(root, shas_to_fetch)

    hits_by_sha: dict[str, dict[str, list[tuple[int, str]]]] = {}
    before_by_file: dict[str, dict[str, list[tuple[int, str]]]] = {}
    for rel, sha in before_sha_by_rel.items():
        txt = blob_by_sha.get(sha)
        if txt is None:
            continue
        cached = hits_by_sha.get(sha)
        if cached is None:
            cached = scan_legacy_proof_ratchet_file(rel, txt)
            hits_by_sha[sha] = cached
        before_by_file[rel] = cached

    after_by_file: dict[str, dict[str, list[tuple[int, str]]]] = {}
    if head_ref is not None:
        for rel, sha in after_sha_by_rel.items():
            txt = blob_by_sha.get(sha)
            if txt is None:
                continue
            cached = hits_by_sha.get(sha)
            if cached is None:
                cached = scan_legacy_proof_ratchet_file(rel, txt)
                hits_by_sha[sha] = cached
            after_by_file[rel] = cached
    else:
        root_str = os.fspath(root)
        for rel in sorted(after_paths):
            full_str = os.path.join(root_str, rel)
            if os.path.isfile(full_str):
                with open(full_str, "r", encoding="utf-8") as fh:
                    after_by_file[rel] = scan_legacy_proof_ratchet_file(rel, fh.read())

    errs: list[str] = []
    for cat in LEGACY_RATCHET_CATEGORIES:
        sum_before = sum(len(h[cat]) for h in before_by_file.values())
        sum_after = sum(len(h[cat]) for h in after_by_file.values())
        net_delta = sum_after - sum_before
        if net_delta <= 0:
            continue

        added_sites: list[tuple[str, int, str]] = []
        fallback_sites: list[tuple[str, int, str]] = []
        for rel in sorted(after_by_file):
            a_hits = after_by_file[rel][cat]
            if not a_hits:
                continue
            prev_snips = collections.Counter(
                snip for _, snip in before_by_file.get(rel, {}).get(cat, ())
            )
            for lineno, snip in a_hits:
                fallback_sites.append((rel, lineno, snip))
                if prev_snips[snip] > 0:
                    prev_snips[snip] -= 1
                else:
                    added_sites.append((rel, lineno, snip))

        sites = added_sites if added_sites else fallback_sites
        hint = LEGACY_RATCHET_HINTS[cat]
        for rel, lineno, snip in sites[: min(max(1, net_delta), 5)]:
            errs.append(
                f"{rel}:{lineno}: [{cat}] legacy proof ratchet net_delta=+{net_delta} "
                f"(before={sum_before}, after={sum_after}) at `{snip}` — {hint}"
            )
    return errs


def _deleted_lean_module_scope(rel_path: str) -> tuple[str, str | None] | None:
    """Map a deleted `.lean` path under guarded roots to `(module_name, scope_dir)`."""
    if not rel_path.endswith(".lean") or not rel_path.startswith(_DELETED_MODULE_GUARD_PREFIXES):
        return None
    if rel_path.startswith("tier1/"):
        sub = rel_path[len("tier1/") :]
        for sd in _TIER1_SRCDIR_PREFIXES:
            if sub.startswith(sd):
                return rel_path_to_mod(sub[len(sd) :]), f"tier1/{sd}"
        return rel_path_to_mod(sub), None
    return rel_path_to_mod(rel_path), None


def _parse_git_diff_name_status_z(raw: bytes) -> tuple[set[str], set[str]]:
    """Parse `git diff --name-status --no-renames -z` into `(touched_lean, deleted_lean)`."""
    touched: set[str] = set()
    deleted: set[str] = set()
    tokens = raw.split(b"\0")
    idx = 0
    n = len(tokens)
    while idx + 1 < n:
        st_b = tokens[idx]
        if not st_b:
            idx += 1
            continue
        st = st_b.decode("utf-8", errors="replace")
        if st[0] in ("R", "C"):
            if idx + 2 >= n:
                break
            old_rel = tokens[idx + 1].decode("utf-8", errors="surrogateescape")
            new_rel = tokens[idx + 2].decode("utf-8", errors="surrogateescape")
            idx += 3
            if old_rel.endswith(".lean"):
                deleted.add(old_rel)
                touched.add(old_rel)
            if new_rel.endswith(".lean"):
                touched.add(new_rel)
            continue
        rel = tokens[idx + 1].decode("utf-8", errors="surrogateescape")
        idx += 2
        if not rel.endswith(".lean"):
            continue
        touched.add(rel)
        if st.startswith("D"):
            deleted.add(rel)
    return touched, deleted


def _find_git_grep_import_candidates(
    root: Path,
    mods: list[str],
    scope_dir: str | None,
    tracked_lean: set[str] | None,
    untracked_lean: set[str],
) -> list[str]:
    """Use `git grep -Flz` to quickly locate surviving `.lean` files mentioning `mods`."""
    if not mods:
        return []
    pathspecs = (f"{scope_dir}*.lean",) if scope_dir is not None else ("*.lean", ":!archive/")
    candidates: set[str] = set()
    grep_failed = False
    for idx in range(0, len(mods), 128):
        chunk = mods[idx : idx + 128]
        args: list[str] = ["grep", "-Flz", "--threads=8"]
        for mod in chunk:
            args.extend(["-e", mod])
        args.extend(["--", *pathspecs])
        res = run_git(root, *args, text=False)
        if res.returncode == 0:
            for raw_b in res.stdout.split(b"\0"):
                if raw_b:
                    candidates.add(raw_b.decode("utf-8", errors="surrogateescape"))
        elif res.returncode != 1:
            grep_failed = True
            break

    if grep_failed:
        pool = tracked_lean if tracked_lean is not None else set(list_lean_file_strs(root))
        for rel in pool:
            if rel.startswith("archive/"):
                continue
            if scope_dir is not None and not rel.startswith(scope_dir):
                continue
            candidates.add(rel)

    for rel in untracked_lean:
        if rel.startswith("archive/"):
            continue
        if scope_dir is not None and not rel.startswith(scope_dir):
            continue
        candidates.add(rel)
    return sorted(candidates)


def _check_deleted_lean_importers(
    root: Path,
    deleted_candidates: AbstractSet[str],
    tracked_lean: set[str] | None,
    untracked_lean: set[str],
) -> list[str]:
    """Verify no surviving `.lean` file still imports a deleted module."""
    if not deleted_candidates:
        return []
    root_str = os.fspath(root)
    active_by_scope: dict[str | None, dict[str, str]] = collections.defaultdict(dict)
    for rel in sorted(deleted_candidates):
        if rel.startswith("archive/"):
            continue
        scope_info = _deleted_lean_module_scope(rel)
        if scope_info is None:
            continue
        on_disk = os.path.isfile(os.path.join(root_str, rel))
        is_tracked = tracked_lean is None or rel in tracked_lean
        if on_disk and is_tracked:
            continue
        mod, scope_dir = scope_info
        active_by_scope[scope_dir].setdefault(mod, rel)

    if not active_by_scope:
        return []

    errs: list[str] = []
    for scope_dir, mod_to_rel in active_by_scope.items():
        candidates = _find_git_grep_import_candidates(
            root, sorted(mod_to_rel), scope_dir, tracked_lean, untracked_lean
        )
        for cand_rel in candidates:
            if cand_rel.startswith("archive/"):
                continue
            if scope_dir is not None and not cand_rel.startswith(scope_dir):
                continue
            full_str = os.path.join(root_str, cand_rel)
            if not os.path.isfile(full_str):
                continue
            try:
                _, imps = parse_imports(full_str)
            except OSError:
                continue
            for imp in imps:
                del_rel = mod_to_rel.get(imp.module)
                if del_rel is not None:
                    errs.append(
                        f"{cand_rel}:{imp.line}: dangling import of deleted module "
                        f"`{imp.module}` (deleted: {del_rel})"
                    )
    return errs


def run_preflight_lean_hygiene(root: Path, base: str) -> tuple[int, list[str]]:
    """Run static `.lean` hygiene over files changed since `base` + working tree."""
    changed: set[str] = set()
    deleted_candidates: set[str] = set()
    untracked_lean: set[str] = set()
    diff_cmds: list[tuple[str, ...]] = [("diff", "--name-status", "--no-renames", "-z", "HEAD")]
    base_tree_ref: str | None = None
    if run_git(root, "rev-parse", "--verify", f"{base}^{{commit}}").returncode == 0:
        diff_cmds.insert(0, ("diff", "--name-status", "--no-renames", "-z", f"{base}...HEAD"))
        mb = run_git(root, "merge-base", base, "HEAD")
        base_tree_ref = mb.stdout.strip() if mb.returncode == 0 else base
    elif run_git(root, "rev-parse", "--verify", "HEAD^{commit}").returncode == 0:
        base_tree_ref = "HEAD"

    if base_tree_ref is not None:
        diff_cmds.append(
            ("diff", "--cached", "--name-status", "--no-renames", "-z", "--diff-filter=D", "HEAD")
        )

    for idx, git_args in enumerate(diff_cmds):
        r = run_git(root, *git_args, text=False)
        if r.returncode == 0:
            touched, deleted = _parse_git_diff_name_status_z(r.stdout)
            deleted_candidates.update(deleted)
            if not (base_tree_ref is not None and idx == len(diff_cmds) - 1):
                for rel in touched:
                    if not rel.startswith(_HYGIENE_CHANGED_EXCLUDES):
                        changed.add(rel)

    untr_res = run_git(root, "ls-files", "-z", "--others", "--exclude-standard", text=False)
    if untr_res.returncode == 0:
        for raw_b in untr_res.stdout.split(b"\0"):
            if not raw_b or not raw_b.endswith(b".lean"):
                continue
            rel = raw_b.decode("utf-8", errors="surrogateescape")
            untracked_lean.add(rel)
            if not rel.startswith(_HYGIENE_CHANGED_EXCLUDES):
                changed.add(rel)

    changed = {
        f for f in changed
        if not f.startswith("archive/")
        and not is_kraken_path(f)
        and not is_bedrock2_frozen_path(f)
    }

    tracked_lean: set[str] | None = None
    tr_res = run_git(root, "ls-files", "-z", "--cached", text=False)
    if tr_res.returncode == 0:
        tracked_lean = {
            b.decode("utf-8")
            for b in tr_res.stdout.split(b"\0")
            if b and b.endswith(b".lean")
        }

    del_errs = _check_deleted_lean_importers(
        root, deleted_candidates, tracked_lean, untracked_lean
    )

    sorted_changed = sorted(changed)
    root_str = os.fspath(root)
    worker_args = [(root_str, f, tracked_lean) for f in sorted_changed]
    file_results = _map_fork_or_inline(
        _hygiene_worker, worker_args, threshold=32, chunksize=16
    )

    needs_base_files: list[str] = []
    needs_diff_files: list[str] = []
    for f, rep, _ in file_results:
        if rep is None:
            continue
        if rep["over_loc"] or rep["long_lines"] or rep["long_decls"]:
            needs_base_files.append(f)
            if rep["long_lines"] or rep["long_decls"]:
                needs_diff_files.append(f)

    base_blobs: dict[str, str] = {}
    diff_lines_by_file: dict[str, set[int]] = {}
    base_long_decls_by_file: dict[str, dict[tuple[str, str, str], int]] = {}
    if needs_base_files and base_tree_ref is not None:
        base_blobs = _batch_read_git_blobs(root, base_tree_ref, needs_base_files)
        diff_targets = [f for f in needs_diff_files if f in base_blobs]
        if diff_targets:
            diff_lines_by_file = _batch_diff_changed_lines(root, base_tree_ref, diff_targets)
        long_decl_items = [
            (f, base_blobs[f])
            for f, rep, _ in file_results
            if rep is not None and rep["long_decls"] and f in base_blobs
        ]
        if long_decl_items:
            for rel_f, bmap in _map_fork_or_inline(
                _audit_base_long_decls_worker, long_decl_items, threshold=16
            ):
                base_long_decls_by_file[rel_f] = bmap

    errs: list[str] = list(del_errs)
    for f, rep, imp_errs in file_results:
        if rep is None:
            continue
        base_txt = base_blobs.get(f)
        base_loc = len(base_txt.splitlines()) if base_txt is not None else None
        changed_lines = (
            diff_lines_by_file.get(f, set())
            if (base_txt is not None and (rep["long_lines"] or rep["long_decls"]))
            else None
        )
        base_long_decls = base_long_decls_by_file.get(f)
        errs.extend(
            collect_hygiene_violations(
                f, rep, base_loc=base_loc, changed_lines=changed_lines,
                base_long_decls=base_long_decls,
            )
        )
        errs.extend(imp_errs)
    errs.extend(
        check_legacy_proof_ratchet(
            root, base_tree_ref, untracked_lean=untracked_lean
        )
    )
    return len(changed), errs


_FORK_CFN_CACHE: dict[tuple[str, str], frozenset[str] | None] | None = None


def _ensure_c0_layout():
    """Lazily import `c0_layout` while avoiding duplicate `lean_imports` loads."""
    sys.modules.setdefault("lean_imports", sys.modules[__name__])
    scripts_dir = str(Path(__file__).resolve().parent)
    if scripts_dir not in sys.path:
        sys.path.insert(0, scripts_dir)
    import c0_layout  # noqa: E402
    return c0_layout


def _tcb_c0_file_worker(
    args: tuple[str, str, set[int], str | None],
) -> list[str]:
    """Check P0-1 `unsafe` diff guard and C0 Spec/Proofs rules for one `.lean` file."""
    c0_layout = _ensure_c0_layout()

    root_str, rel, changed_lines, prefetched_text = args
    in_c0_scope = c0_layout.find_scope_for_new_tree(rel) is not None
    if not in_c0_scope and not changed_lines:
        return []
    if prefetched_text is not None:
        raw_text = prefetched_text
    else:
        full_str = os.path.join(root_str, rel)
        if not os.path.isfile(full_str):
            return []
        with open(full_str, "r", encoding="utf-8") as fh:
            raw_text = fh.read()

    if not in_c0_scope:
        if "unsafe" not in raw_text and "-/" not in raw_text:
            return []
        if not any(ch in raw_text for ch in _WEIRD_NEWLINES):
            raw_lines = raw_text.splitlines()
            if not any(
                1 <= ln <= len(raw_lines)
                and ("unsafe" in raw_lines[ln - 1] or "-/" in raw_lines[ln - 1])
                for ln in changed_lines
            ):
                return []
        else:
            raw_lines = raw_text.splitlines()
    else:
        raw_lines = raw_text.splitlines()

    cleaned, unclosed_err = strip_lean_code_checked(raw_text)
    cleaned_lines = cleaned.splitlines()
    while len(cleaned_lines) < len(raw_lines):
        cleaned_lines.append("")

    errs: list[str] = []
    if changed_lines and unclosed_err is not None:
        errs.append(f"{rel}:{max(1, len(raw_lines))}: {unclosed_err}")
    if changed_lines:
        n_clean = len(cleaned_lines)
        for ln in sorted(changed_lines):
            if 1 <= ln <= n_clean:
                code = cleaned_lines[ln - 1].strip()
                if code and "unsafe" in code and UNSAFE_TOKEN_RE.search(code):
                    if (
                        rel == "scripts/AuditAxioms.lean"
                        and "unsafe enableInitializersExecution" in code
                    ):
                        continue
                    if rel in UNSAFE_ALLOWLIST:
                        continue
                    errs.append(f"{rel}:{ln}: forbidden TCB token `unsafe` in `{code[:90]}`")

    if in_c0_scope:
        cfn_cache = _FORK_CFN_CACHE if _FORK_CFN_CACHE is not None else {}
        errs.extend(
            c0_layout.check_changed_file(
                rel,
                raw_text,
                cleaned_lines,
                changed_lines,
                Path(root_str),
                raw_lines=raw_lines,
                cfn_cache=cfn_cache,
                fail_on_gf_r7=True,
            )
        )
    return errs


def run_preflight_tcb_c0_guards(root: Path, base: str) -> tuple[int, list[str]]:
    """Run P0-1 TCB (`unsafe`) diff guard and C0 per-function Spec/Proofs guards."""
    global _FORK_CFN_CACHE
    c0_layout = _ensure_c0_layout()

    base_ref: str | None = None
    if run_git(root, "rev-parse", "--verify", f"{base}^{{commit}}").returncode == 0:
        mb = run_git(root, "merge-base", base, "HEAD")
        base_ref = mb.stdout.strip() if (mb.returncode == 0 and mb.stdout.strip()) else base
    elif run_git(root, "rev-parse", "--verify", "HEAD^{commit}").returncode == 0:
        base_ref = "HEAD"

    changed_lines_map: dict[str, set[int]] = {}
    prefetched: dict[str, str] = {}

    def _add_full_file_lines(*git_args: str) -> None:
        res = run_git(root, *git_args, text=False)
        if res.returncode != 0:
            return
        for raw_b in res.stdout.split(b"\0"):
            if not raw_b:
                continue
            rel = raw_b.decode("utf-8")
            if rel not in changed_lines_map:
                p = root / rel
                if p.is_file():
                    txt = p.read_text(encoding="utf-8")
                    prefetched[rel] = txt
                    changed_lines_map[rel] = set(range(1, len(txt.splitlines()) + 1))

    if base_ref is not None:
        diff_res = run_git(
            root, "-c", "core.quotepath=false",
            "diff", "-U0", "--no-renames", "--diff-filter=ACMR",
            "--src-prefix=a/", "--dst-prefix=b/",
            base_ref, "--", "*.lean",
        )
        if diff_res.returncode == 0:
            changed_lines_map.update(parse_diff_changed_lines(diff_res.stdout))
        name_res = run_git(
            root, "-c", "core.quotepath=false",
            "diff", "--name-only", "-z", "--no-renames", "--diff-filter=ACMR",
            base_ref, "--", "*.lean",
            text=False,
        )
        if name_res.returncode == 0:
            for raw_b in name_res.stdout.split(b"\0"):
                if raw_b:
                    changed_lines_map.setdefault(raw_b.decode("utf-8"), set())
    else:
        _add_full_file_lines("ls-files", "-z", "--cached", "--", "*.lean")

    _add_full_file_lines(
        "ls-files", "-z", "--others", "--exclude-standard", "--", "*.lean"
    )

    root_str = os.fspath(root)
    work_items: list[tuple[str, str, set[int], str | None]] = []
    touched_scopes: dict[str, object] = {}
    for rel in sorted(changed_lines_map):
        if rel.startswith(("archive/", "bugfinders/")) or is_kraken_path(rel):
            continue
        if not os.path.isfile(os.path.join(root_str, rel)):
            continue
        found = c0_layout.find_scope_for_new_tree(rel)
        if found is not None:
            touched_scopes[found[0].name] = found[0]
        work_items.append((root_str, rel, changed_lines_map[rel], prefetched.get(rel)))

    cfn_cache: dict[tuple[str, str], frozenset[str] | None] = {}
    for scope in touched_scopes.values():
        c0_layout.extract_scope_all_cfns(scope, root, cfn_cache)

    errs: list[str] = []
    prev_cache = _FORK_CFN_CACHE
    _FORK_CFN_CACHE = cfn_cache
    try:
        for file_errs in _map_fork_or_inline(
            _tcb_c0_file_worker, work_items, threshold=32, chunksize=16
        ):
            if file_errs:
                errs.extend(file_errs)
    finally:
        _FORK_CFN_CACHE = prev_cache

    errs.extend(
        c0_layout.check_legacy_ratchet(changed_lines_map, base_ref, root, cfn_cache=cfn_cache)
    )
    return len(changed_lines_map), errs


def _cli_main(argv: list[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if not args:
        print(
            "Usage: lean_imports.py "
            "<preflight-hygiene|preflight-tcb-c0|classify-stdin|scan-forbidden>",
            file=sys.stderr,
        )
        return 2
    cmd = args[0]
    if cmd == "preflight-hygiene":
        base_opt: str | None = None
        head_opt: str | None = None
        root_opt: str | None = None
        pos_hyg: list[str] = []
        rest_hyg = args[1:]
        i_hyg = 0
        while i_hyg < len(rest_hyg):
            tok = rest_hyg[i_hyg]
            if tok == "--base":
                if i_hyg + 1 >= len(rest_hyg):
                    print("preflight-hygiene: --base requires a git ref", file=sys.stderr)
                    return 2
                base_opt = rest_hyg[i_hyg + 1]
                i_hyg += 2
            elif tok.startswith("--base="):
                base_opt = tok.split("=", 1)[1]
                i_hyg += 1
            elif tok == "--head":
                if i_hyg + 1 >= len(rest_hyg):
                    print("preflight-hygiene: --head requires a git ref", file=sys.stderr)
                    return 2
                head_opt = rest_hyg[i_hyg + 1]
                i_hyg += 2
            elif tok.startswith("--head="):
                head_opt = tok.split("=", 1)[1]
                i_hyg += 1
            elif tok == "--root":
                if i_hyg + 1 >= len(rest_hyg):
                    print("preflight-hygiene: --root requires a directory", file=sys.stderr)
                    return 2
                root_opt = rest_hyg[i_hyg + 1]
                i_hyg += 2
            elif tok.startswith("--root="):
                root_opt = tok.split("=", 1)[1]
                i_hyg += 1
            else:
                pos_hyg.append(tok)
                i_hyg += 1
        if base_opt is not None:
            base = base_opt
            raw_root = root_opt if root_opt is not None else (pos_hyg[0] if pos_hyg else None)
        else:
            base = pos_hyg[0] if pos_hyg else "HEAD~1"
            raw_root = (
                root_opt
                if root_opt is not None
                else (pos_hyg[1] if len(pos_hyg) > 1 else None)
            )
        root = Path(raw_root).resolve() if raw_root is not None else Path.cwd()
        if head_opt is not None:
            errs = check_legacy_proof_ratchet(root, base, head_ref=head_opt)
            if errs:
                print("\n".join(f"FAIL: {e}" for e in errs[:40]), file=sys.stderr)
                return 1
            print(f"preflight legacy proof ratchet ({base}..{head_opt}): OK")
            return 0
        count, errs = run_preflight_lean_hygiene(root, base)
        if errs:
            print("\n".join(f"FAIL: {e}" for e in errs[:40]), file=sys.stderr)
            return 1
        print(f"preflight .lean hygiene: OK ({count} changed file(s))")
        return 0
    if cmd == "preflight-tcb-c0":
        base = args[1] if len(args) > 1 else "HEAD~1"
        root = Path(args[2]).resolve() if len(args) > 2 else Path.cwd()
        count, errs = run_preflight_tcb_c0_guards(root, base)
        if errs:
            print("\n".join(f"FAIL: {e}" for e in errs[:40]), file=sys.stderr)
            return 1
        print(f"preflight P0-1 / Kissat guards: OK ({count} changed .lean file(s))")
        return 0
    if cmd == "classify-stdin":
        print(classify_scope_paths(sys.stdin))
        return 0
    if cmd == "scan-forbidden":
        subdir: str | None = None
        rest = args[1:]
        pos_args: list[str] = []
        idx = 0
        while idx < len(rest):
            if rest[idx] == "--dir":
                if idx + 1 >= len(rest):
                    print("scan-forbidden: --dir requires a relative directory", file=sys.stderr)
                    return 2
                subdir = rest[idx + 1]
                idx += 2
            elif rest[idx].startswith("--dir="):
                subdir = rest[idx].split("=", 1)[1]
                idx += 1
            else:
                pos_args.append(rest[idx])
                idx += 1
        target_root = Path(pos_args[0]).resolve() if pos_args else Path.cwd()
        n_files, hits = scan_forbidden_tokens_with_count(target_root, subdir=subdir)
        if hits:
            print("\n".join(hits[:50]), file=sys.stderr)
            return 1
        if subdir:
            print(
                f"token scan ({subdir}): OK ({n_files} .lean files, "
                "0 axiom / 0 sorry / 0 native_decide)"
            )
        return 0
    print(f"unknown subcommand: {cmd}", file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(_cli_main())
