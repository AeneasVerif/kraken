"""Two-tier JIT/VM non-circularity firewall Rule `[J1]` (`J1-a` through `J1-e`)."""

from __future__ import annotations

import collections
import hashlib
import json
import os
import posixpath
import re
import subprocess
import sys
import tomllib
from collections.abc import Callable, Mapping, Set as AbstractSet
from pathlib import Path

from _lean_lexer import (
    BANNED_TOKEN_ALLOWLIST,
    DYNAMIC_SET_BOOL_TEST_ALLOWLIST,
    EXTERN_C_INLINE_FFI_ALLOWLIST,
    EXTERN_C_INLINE_POLYFILL_ALLOWLIST,
    SKIP_KERNEL_TC_READONLY_FILES,
)
from lean_imports import (
    ImportStmt,
    _ATTR_BLOCK_RE,
    _map_fork_or_inline,
    is_allowed_banned_match,
    is_allowed_extern_attr,
    list_lean_file_strs,
    rel_path_to_mod,
    run_git,
    strip_lean_code_checked,
)

from .allowlists import (
    J1_ALLOWED_ATTR_EXACT,
    J1_BANNED_TOKEN_PRE_RE,
    J1_BANNED_TOKEN_RE,
    J1_FORBIDDEN_IN_TIER0_MOD_PREFIXES,
    J1_NATIVE_DECIDE_ALLOWLIST,
    J1_PEDAGOGICAL_BASELINE_DIRS,
    J1_SORRY_AX_TEST_ALLOWLIST,
    J1_TIER0_EXCLUDED_SUBDIRS,
    J1_TIER0_ROOTS,
    J1_TIER0_TOP_FILES,
    J1_TIER1_ROOTS,
    J1_TOKEN_SCAN_EXCLUDED_FILES,
    J1_TOKEN_SCAN_EXCLUDED_PREFIXES,
    MODSYS_ROOTS,
)
from .models import Violation, load_imports, prewarm_import_cache, root_prefix
from .rules_modsys import _reverse_bfs_reach, _shortest_chain_from_imps

_SKIP_DIR_PARTS = frozenset({".lake", ".git", "archive", "third_party", "bugfinders"})
_TIER1_PKG_ROOTS = (
    "native/",
    "attest/",
    "bv_decide_qbe/",
    "tier1/",
    "bench/lcnf/",
    "bench/",
)
_TIER1_SRC_SUBDIRS = (
    "Test/",
    "field/",
    "Examples/PolyDenote/",
    "Examples/WasmSfiLz4/",
    "Bench/GrindCheckers/",
    "Bench/GrindCheckers/field/",
    "host/x64/",
    "host/arm64/",
    "host/none/",
)
_TIER0_OR_STD_MOD_PREFIXES = (
    "LeanQbe.",
    "LeanQbeAmd64",
    "LeanQbeArm64",
    "LeanQbeBootstrap0",
    "LeanQbeClaims",
    "LeanQbeBedrock2",
    "LeanQbeTest",
    "LeanQbeBootstrap0Test",
    "Kraken",
    "JasminRISCV",
    "PlvRISCV",
    "Main",
    "Att2Intel",
    "Bedrock2C",
    "Init",
    "Std",
    "Lean",
)
_TIER0_SUBPKG_ROOTS = ("float_soundness",)
_FORBIDDEN_LAKE_PREFIXES_LOWER = (
    "leanqbe_native",
    "leanqbe_attest",
    "leanqbenative",
    "leanqbeattest",
    "tier1",
    "bao1xattest",
    "bao1xnetlist",
    "sundance_tactic",
    "sundancetactic",
    "bv_decide_qbe",
    "bvdecideqbe",
)
_FORBIDDEN_SRC_DIRS = (
    "native",
    "attest",
    "tier1",
    "bv_decide_qbe",
    "sundance_tactic",
    "examples",
    "bench",
)
_J1_FORBIDDEN_MOD_RE = re.compile(
    r"^(?:"
    + "|".join(re.escape(p) for p in J1_FORBIDDEN_IN_TIER0_MOD_PREFIXES)
    + r")(?:\.|$)"
)
_TEST_MOD_RE = re.compile(r"^(?:LeanQbeTest|LeanQbeBootstrap0Test)(?:\.|$)")
_WORDLOOP_EXEC_RE = re.compile(r"^WordLoopExec(?:\.|$)")
_BANNED_PRE_BYTES_RE = re.compile(J1_BANNED_TOKEN_PRE_RE.pattern.encode("utf-8"))


def _is_active_path(rel: str) -> bool:
    """Return True if `rel` has no ignored build/VCS/archive directory component."""
    return not any(part in _SKIP_DIR_PARTS for part in rel.split("/"))


def _is_lakefile_lean(rel: str) -> bool:
    """Return True if `rel` is a Lake build script rather than a Lean module."""
    return rel == "lakefile.lean" or rel.endswith("/lakefile.lean")


def _is_under_dirs(rel: str, dirs: tuple[str, ...]) -> bool:
    """Return True if `rel` resides inside any relative directory in `dirs`."""
    return any(rel == d or rel.startswith(d + "/") for d in dirs)


def _matches_mod_prefix(mod: str, prefixes: tuple[str, ...]) -> bool:
    """Return True if `mod` equals or is a submodule of any prefix in `prefixes`."""
    return any(mod == pfx or mod.startswith(pfx + ".") for pfx in prefixes)


def _discover_lean_in_dirs(root: Path, dirs: tuple[str, ...]) -> list[str]:
    """List repo-relative active `.lean` files under existing directories in `dirs`."""
    pfx = root_prefix(root)
    present = tuple(d for d in dirs if os.path.isdir(pfx + d) and not os.path.islink(pfx + d))
    if not present:
        return []
    rels = list_lean_file_strs(
        root,
        *present,
        excludes=(".lake", ".git", "archive", "third_party"),
    )
    return [r for r in rels if _is_active_path(r)]


def _discover_tier0_files(
    root: Path, modsys_files: list[str] | None
) -> list[str]:
    """Collect all Tier-0 `.lean` paths under `root` (including excluded Wave-1 subdirs)."""
    pfx = root_prefix(root)
    if modsys_files is None:
        seen = set(_discover_lean_in_dirs(root, (*J1_TIER0_ROOTS, "Claims")))
    else:
        seen = set(modsys_files)
        non_modsys_roots = tuple(r for r in J1_TIER0_ROOTS if r not in MODSYS_ROOTS)
        extra_dirs = (
            *non_modsys_roots,
            "LeanQbe/Bedrock2",
            "Claims",
            *J1_TIER0_EXCLUDED_SUBDIRS,
        )
        seen.update(_discover_lean_in_dirs(root, extra_dirs))
    for rel in J1_TIER0_TOP_FILES:
        if os.path.isfile(pfx + rel):
            seen.add(rel)
    with os.scandir(root) as entries:
        for entry in entries:
            if (
                entry.name.endswith(".lean")
                and entry.name != "lakefile.lean"
                and entry.is_file(follow_symlinks=False)
            ):
                seen.add(entry.name)
    return sorted(seen, key=lambda s: s.split("/"))


def _discover_tier1_files(root: Path) -> list[str]:
    """Collect all Tier-1 and `native/` `.lean` paths under `root`."""
    return _discover_lean_in_dirs(root, (*J1_TIER1_ROOTS, "native"))


def _safe_tier1_mod(mod: str) -> str | None:
    """Filter out derived module names that could shadow Tier-0 or Lean core roots."""
    if not mod:
        return None
    for pfx in _TIER0_OR_STD_MOD_PREFIXES:
        root_name = pfx.rstrip(".")
        if mod == root_name or mod.startswith(root_name + "."):
            return None
    return mod


def _tier1_rel_candidates(rel: str) -> list[str]:
    """Return plausible Lake module names for a Tier-1 or `native/` source path."""
    cands: list[str] = [rel_path_to_mod(rel)]
    matched_pkg = False
    for pkg_pfx in _TIER1_PKG_ROOTS:
        if rel.startswith(pkg_pfx):
            matched_pkg = True
            sub = rel[len(pkg_pfx) :]
            cands.append(rel_path_to_mod(sub))
            for sd in _TIER1_SRC_SUBDIRS:
                if sub.startswith(sd):
                    cands.append(rel_path_to_mod(sub[len(sd) :]))
    if not matched_pkg and rel.startswith("examples/"):
        parts = rel.split("/")
        if len(parts) >= 3:
            cands.append(rel_path_to_mod("/".join(parts[2:])))
    return [m for m in (_safe_tier1_mod(c) for c in dict.fromkeys(cands)) if m is not None]


def _collect_tier1_source_mods(tier1_files: list[str]) -> set[str]:
    """Derive all module names defined inside `J1_TIER1_ROOTS` and `native/`."""
    mods: set[str] = set()
    for rel in tier1_files:
        if _is_lakefile_lean(rel):
            continue
        mods.update(_tier1_rel_candidates(rel))
    return mods


def _scan_j1_tokens_one(args: tuple[str, str, AbstractSet[str], bool]) -> list[Violation]:
    """Scan one `.lean` file for banned compiler-trust / incomplete proof / axiom tokens."""
    root_str, rel, allowed_toks, allow_quoted_sorry_ax = args
    full_str = os.path.join(root_str, rel)
    if not os.path.isfile(full_str):
        return []
    with open(full_str, "rb") as fh:
        raw_bytes = fh.read()
    if not _BANNED_PRE_BYTES_RE.search(raw_bytes):
        return []
    raw_text = raw_bytes.decode("utf-8")
    cleaned, unclosed_err = strip_lean_code_checked(raw_text)
    if unclosed_err is not None:
        return [
            Violation(
                leak_id="J1",
                file=rel,
                line=max(1, raw_bytes.count(b"\n") + 1),
                module="",
                kind="j1-banned-eval-token",
                detail=f"lexer desync: {unclosed_err}",
            )
        ]
    if not J1_BANNED_TOKEN_RE.search(cleaned):
        return []
    cleaned_lines = cleaned.splitlines()
    exact_attr_ok = J1_ALLOWED_ATTR_EXACT.get(rel.lstrip("./"))
    raw_lines = raw_text.splitlines() if exact_attr_ok else ()
    viols: list[Violation] = []
    seen_hits: set[tuple[int, str]] = set()
    for match in J1_BANNED_TOKEN_RE.finditer(cleaned):
        tok = " ".join(match.group(0).split())
        if is_allowed_banned_match(
            rel,
            cleaned,
            match,
            extra_allowed=allowed_toks,
            allow_quoted_sorry_ax=allow_quoted_sorry_ax,
        ):
            continue
        lineno = cleaned.count("\n", 0, match.start()) + 1
        if tok.startswith("@["):
            full = _ATTR_BLOCK_RE.match(cleaned, match.start())
            if full is not None and (
                is_allowed_extern_attr(rel, full.group(0))
                or (
                    exact_attr_ok is not None
                    and "\n" not in full.group(0)
                    and 1 <= lineno <= len(raw_lines)
                    and raw_lines[lineno - 1].strip() in exact_attr_ok
                )
            ):
                continue
        if (lineno, tok) in seen_hits:
            continue
        seen_hits.add((lineno, tok))
        snippet = (
            cleaned_lines[lineno - 1].strip()[:90]
            if 1 <= lineno <= len(cleaned_lines)
            else tok
        )
        viols.append(
            Violation(
                leak_id="J1",
                file=rel,
                line=lineno,
                module="",
                kind="j1-banned-eval-token",
                detail=f"forbidden token `{tok}` in `{snippet}`",
            )
        )
    return viols


_J1B_CACHE_MAX_ENTRIES = 30000


def _j1b_cache_path() -> Path | None:
    """Return path to `~/.cache/lean-qbe/firewall_j1b_scan_v1.json`, or None if disabled."""
    if os.environ.get("LEANQBE_NO_SCAN_CACHE") == "1":
        return None
    xdg = os.environ.get("XDG_CACHE_HOME") or os.path.join(os.path.expanduser("~"), ".cache")
    return Path(xdg) / "lean-qbe" / "firewall_j1b_scan_v1.json"


def _j1b_cache_version() -> str:
    """Return a short hash invalidating cached clean J1-b verdicts if rules/lexer change."""
    h = hashlib.sha256()
    this_path = Path(__file__).resolve()
    allowlists_path = this_path.parent / "allowlists.py"
    lean_imports_mod = sys.modules.get("lean_imports")
    lean_imports_file = getattr(lean_imports_mod, "__file__", None)
    lean_imports_path = (
        Path(lean_imports_file).resolve()
        if lean_imports_file
        else (this_path.parent.parent / "lean_imports.py")
    )
    lexer_mod = sys.modules.get("_lean_lexer") or sys.modules.get(
        strip_lean_code_checked.__module__
    )
    lexer_file = getattr(lexer_mod, "__file__", None)
    lexer_path = (
        Path(lexer_file).resolve()
        if lexer_file
        else (this_path.parent.parent / "_lean_lexer.py")
    )
    seen_paths: set[Path] = set()
    for src_path in (this_path, allowlists_path, lean_imports_path, lexer_path):
        if src_path in seen_paths:
            continue
        seen_paths.add(src_path)
        try:
            h.update(src_path.read_bytes())
        except OSError:
            return ""
        h.update(b"\0")
    h.update(_BANNED_PRE_BYTES_RE.pattern)
    h.update(b"\0")
    for pat in (
        J1_BANNED_TOKEN_PRE_RE.pattern,
        J1_BANNED_TOKEN_RE.pattern,
        _ATTR_BLOCK_RE.pattern,
    ):
        h.update(pat.encode("utf-8"))
        h.update(b"\0")
    for rel, attrs in sorted(J1_ALLOWED_ATTR_EXACT.items()):
        h.update(f"j1attr:{rel}:{','.join(sorted(attrs))}\0".encode("utf-8"))
    for label, entries in (
        ("j1sa", J1_SORRY_AX_TEST_ALLOWLIST),
        ("polyfill", EXTERN_C_INLINE_POLYFILL_ALLOWLIST),
        ("ffi", EXTERN_C_INLINE_FFI_ALLOWLIST),
        ("dynbool", DYNAMIC_SET_BOOL_TEST_ALLOWLIST),
        ("skiptc_ro", SKIP_KERNEL_TC_READONLY_FILES),
    ):
        for rel in sorted(entries):
            h.update(f"{label}:{rel}\0".encode("utf-8"))
    for rel, toks in sorted(BANNED_TOKEN_ALLOWLIST.items()):
        h.update(f"tok:{rel}:{','.join(sorted(toks))}\0".encode("utf-8"))
    return h.hexdigest()[:16]


def _j1b_path_allowlisted(norm_rel: str, allowlist: AbstractSet[str]) -> bool:
    """Return True if `norm_rel` has any path-sensitive J1-b allowlist exemption."""
    return (
        norm_rel in allowlist
        or norm_rel in J1_ALLOWED_ATTR_EXACT
        or norm_rel in J1_SORRY_AX_TEST_ALLOWLIST
        or norm_rel in BANNED_TOKEN_ALLOWLIST
        or norm_rel in DYNAMIC_SET_BOOL_TEST_ALLOWLIST
        or norm_rel in EXTERN_C_INLINE_POLYFILL_ALLOWLIST
        or norm_rel in EXTERN_C_INLINE_FFI_ALLOWLIST
        or norm_rel in SKIP_KERNEL_TC_READONLY_FILES
    )


def _load_j1b_clean_blob_cache(cache_path: Path | None, version: str) -> set[str]:
    """Load clean git-blob SHAs matching `version`."""
    if cache_path is None or not version or not cache_path.is_file():
        return set()
    try:
        data = json.loads(cache_path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return set()
    if not isinstance(data, dict) or data.get("version") != version:
        return set()
    keys = data.get("clean")
    return {k for k in keys if isinstance(k, str)} if isinstance(keys, list) else set()


def _save_j1b_clean_blob_cache(
    cache_path: Path | None, version: str, known_clean: set[str], new_clean: set[str]
) -> None:
    """Atomically merge `new_clean` blob SHAs into the persistent J1-b scan cache."""
    if cache_path is None or not version or not new_clean:
        return
    try:
        merged = _load_j1b_clean_blob_cache(cache_path, version) | known_clean | new_clean
        if len(merged) > _J1B_CACHE_MAX_ENTRIES:
            keep = set(new_clean)
            for k in sorted(merged):
                if len(keep) >= _J1B_CACHE_MAX_ENTRIES:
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


def _j1b_git_blob_index(root: Path) -> tuple[dict[str, str], set[str]] | None:
    """Return `(stage0_blob_sha_by_rel, dirty_rels)` when `root` is a git repo toplevel."""
    env = {**os.environ, "GIT_OPTIONAL_LOCKS": "0"}
    root_str = os.fspath(root)
    top_res = subprocess.run(
        ["git", "-C", root_str, "rev-parse", "--show-toplevel"],
        capture_output=True,
        text=True,
        check=False,
        env=env,
    )
    if top_res.returncode != 0:
        return None
    top_str = top_res.stdout.strip()
    if not top_str or os.path.realpath(top_str) != os.path.realpath(root_str):
        return None
    ls_res = subprocess.run(
        ["git", "-C", root_str, "ls-files", "-s", "-v", "-z", "--cached", "--", "*.lean"],
        capture_output=True,
        check=False,
        env=env,
    )
    if ls_res.returncode != 0:
        return None
    diff_res = subprocess.run(
        ["git", "-C", root_str, "diff-files", "--name-only", "-z", "--", "*.lean"],
        capture_output=True,
        check=False,
        env=env,
    )
    if diff_res.returncode != 0:
        return None
    dirty: set[str] = set()
    for raw_b in diff_res.stdout.split(b"\0"):
        if raw_b and raw_b.endswith(b".lean"):
            dirty.add(raw_b.decode("utf-8"))
    blob_by_rel: dict[str, str] = {}
    for rec in ls_res.stdout.split(b"\0"):
        if not rec:
            continue
        meta, _, path_b = rec.partition(b"\t")
        if not path_b.endswith(b".lean"):
            continue
        rel = path_b.decode("utf-8")
        parts = meta.split()
        if (
            len(parts) == 4
            and parts[0] == b"H"
            and parts[1] in (b"100644", b"100755")
            and parts[3] == b"0"
            and rel not in blob_by_rel
        ):
            blob_by_rel[rel] = parts[2].decode("ascii")
        else:
            dirty.add(rel)
    return blob_by_rel, dirty


def _check_j1b_tokens(
    root: Path,
    candidate_files: list[str],
    allowlist: AbstractSet[str],
) -> list[Violation]:
    """[J1-b] Ban `native_decide`/`+native`/`bv_decide`/`ofReduce*`/`trustCompiler`/`sorry*`/`axiom`."""
    root_str = os.fspath(root)
    cache_path = _j1b_cache_path()
    cache_ver = _j1b_cache_version() if cache_path is not None else ""
    git_info = _j1b_git_blob_index(root) if (cache_path is not None and cache_ver) else None
    clean_shas = (
        _load_j1b_clean_blob_cache(cache_path, cache_ver) if git_info is not None else set()
    )
    blob_by_rel, dirty_rels = git_info if git_info is not None else ({}, set())

    work_items: list[tuple[str, str, AbstractSet[str], bool]] = []
    cacheable_key_by_rel: dict[str, str] = {}
    for rel in candidate_files:
        if _is_lakefile_lean(rel):
            continue
        if rel.startswith(J1_TOKEN_SCAN_EXCLUDED_PREFIXES) or rel in J1_TOKEN_SCAN_EXCLUDED_FILES:
            continue
        norm = rel.lstrip("./")
        in_nd_allow = rel in allowlist
        if git_info is not None:
            sha = blob_by_rel.get(norm)
            if sha is not None and norm not in dirty_rels:
                if in_nd_allow or _j1b_path_allowlisted(norm, allowlist):
                    ckey = f"{sha}:{norm}:nd={int(in_nd_allow)}"
                else:
                    ckey = sha
                if ckey in clean_shas:
                    continue
                cacheable_key_by_rel[rel] = ckey
        allowed = frozenset({"native_decide"}) if in_nd_allow else frozenset()
        allow_quoted_sa = rel in J1_SORRY_AX_TEST_ALLOWLIST
        work_items.append((root_str, rel, allowed, allow_quoted_sa))

    out: list[Violation] = []
    viol_rels: set[str] = set()
    for (_, rel, _, _), file_viols in zip(
        work_items,
        _map_fork_or_inline(_scan_j1_tokens_one, work_items, threshold=64, chunksize=128),
    ):
        if file_viols:
            out.extend(file_viols)
            viol_rels.add(rel)

    if cacheable_key_by_rel:
        new_clean = {
            ckey
            for rel, ckey in cacheable_key_by_rel.items()
            if rel not in viol_rels and os.path.isfile(os.path.join(root_str, rel))
        }
        _save_j1b_clean_blob_cache(cache_path, cache_ver, clean_shas, new_clean)
    return out


def _discover_toolchains_and_lakefiles(root: Path) -> tuple[list[str], list[str]]:
    """Collect active repo-relative `lean-toolchain` and `lakefile.{toml,lean}` paths."""
    res = run_git(
        root,
        "ls-files",
        "-z",
        "--cached",
        "--others",
        "--exclude-standard",
        "--",
        "lean-toolchain",
        "**/lean-toolchain",
        "lakefile.toml",
        "lakefile.lean",
        "**/lakefile.toml",
        "**/lakefile.lean",
        text=False,
    )
    toolchains: set[str] = set()
    lakefiles: set[str] = set()
    if res.returncode == 0:
        for raw_b in res.stdout.split(b"\0"):
            if not raw_b:
                continue
            rel = raw_b.decode("utf-8")
            if not _is_active_path(rel):
                continue
            name = rel.rsplit("/", 1)[-1]
            if name == "lean-toolchain":
                toolchains.add(rel)
            elif name in ("lakefile.toml", "lakefile.lean"):
                lakefiles.add(rel)
        return sorted(toolchains), sorted(lakefiles)

    root_str = os.fspath(root)
    for dirpath, dirnames, filenames in os.walk(root_str, followlinks=False):
        dirnames[:] = sorted(
            d
            for d in dirnames
            if d not in _SKIP_DIR_PARTS and not os.path.islink(os.path.join(dirpath, d))
        )
        rel_dir = os.path.relpath(dirpath, root_str).replace(os.sep, "/")
        for fname in filenames:
            if fname not in ("lean-toolchain", "lakefile.toml", "lakefile.lean"):
                continue
            fpath = os.path.join(dirpath, fname)
            if os.path.islink(fpath):
                continue
            rel = fname if rel_dir == "." else f"{rel_dir}/{fname}"
            if fname == "lean-toolchain":
                toolchains.add(rel)
            else:
                lakefiles.add(rel)
    return sorted(toolchains), sorted(lakefiles)


def _check_j1d_toolchain_parity(root: Path) -> list[Violation]:
    """[J1-d] Enforce byte-for-byte `lean-toolchain` parity across all repo packages."""
    toolchains, lakefiles = _discover_toolchains_and_lakefiles(root)
    if not toolchains:
        return []
    root_tc = root / "lean-toolchain"
    if not root_tc.is_file():
        return [
            Violation(
                leak_id="J1",
                file="lean-toolchain",
                line=1,
                module="",
                kind="j1-missing-root-toolchain",
                detail="missing root `lean-toolchain` while subpackage toolchains exist",
            )
        ]

    expected = root_tc.read_bytes()
    expected_str = expected.decode("utf-8", errors="replace").strip()
    tc_set = set(toolchains)
    viols: list[Violation] = []
    for rel in toolchains:
        if rel == "lean-toolchain":
            continue
        actual = (root / rel).read_bytes()
        if actual != expected:
            actual_str = actual.decode("utf-8", errors="replace").strip()
            viols.append(
                Violation(
                    leak_id="J1",
                    file=rel,
                    line=1,
                    module="",
                    kind="j1-toolchain-mismatch",
                    detail=(
                        f"lean-toolchain `{actual_str}` differs byte-for-byte from "
                        f"root `{expected_str}`"
                    ),
                )
            )
    for lake_rel in lakefiles:
        if lake_rel in ("lakefile.toml", "lakefile.lean"):
            continue
        pkg_dir = lake_rel.rsplit("/", 1)[0]
        expected_sub_tc = f"{pkg_dir}/lean-toolchain"
        if expected_sub_tc not in tc_set and not (root / expected_sub_tc).is_file():
            viols.append(
                Violation(
                    leak_id="J1",
                    file=expected_sub_tc,
                    line=1,
                    module="",
                    kind="j1-missing-subpkg-toolchain",
                    detail=(
                        f"subpackage `{pkg_dir}/` declares `{lake_rel}` without "
                        "matching `lean-toolchain`"
                    ),
                )
            )
    return viols


def _is_forbidden_lake_target(name: str) -> bool:
    """Return True if a Lake target/module name refers to TCB-Attest/Native or Tier 1."""
    clean = name.strip().rstrip(".+")
    if _matches_mod_prefix(clean, J1_FORBIDDEN_IN_TIER0_MOD_PREFIXES):
        return True
    low = clean.lower()
    return any(
        low == pfx or low.startswith((pfx + ".", pfx + "_", pfx + "-"))
        for pfx in _FORBIDDEN_LAKE_PREFIXES_LOWER
    )


def _is_forbidden_src_dir(src_dir: str) -> bool:
    """Return True if `srcDir` normalizes into TCB-Attest/Native, Tier-1, or outside root."""
    raw = src_dir.strip().replace("\\", "/")
    if not raw:
        return False
    if raw.startswith("/"):
        return True
    norm = posixpath.normpath(raw)
    if norm == ".." or norm.startswith("../"):
        return True
    return any(norm == d or norm.startswith(d + "/") for d in _FORBIDDEN_SRC_DIRS)


def _find_line(text: str, *needles: str) -> int:
    """Return first 1-based line number containing any non-empty needle, else 1."""
    for needle in needles:
        if not needle:
            continue
        for idx, line in enumerate(text.splitlines(), 1):
            if needle in line:
                return idx
    return 1


def _check_j1e_root_lakefile(root: Path) -> list[Violation]:
    """[J1-e] Guard root `lakefile.{toml,lean}` against `[[require]]`, plugins, or TCB/Tier-1 targets."""
    viols: list[Violation] = []
    lake_lean_path = root / "lakefile.lean"
    if lake_lean_path.is_file():
        viols.append(
            Violation(
                leak_id="J1",
                file="lakefile.lean",
                line=1,
                module="",
                kind="j1-root-lakefile-lean",
                detail=(
                    "root package must use `lakefile.toml` only "
                    "(found `lakefile.lean`, which can shadow or bypass TOML `[J1-e]` checks)"
                ),
            )
        )

    lake_path = root / "lakefile.toml"
    if not lake_path.is_file():
        if (root / "LeanQbe.lean").is_file() and not lake_lean_path.is_file():
            viols.append(
                Violation(
                    leak_id="J1",
                    file="lakefile.toml",
                    line=1,
                    module="",
                    kind="j1-missing-root-lakefile",
                    detail="missing root `lakefile.toml`",
                )
            )
        return viols

    txt = lake_path.read_text(encoding="utf-8")
    data = tomllib.loads(txt)
    pkg_src_dir = str(data.get("srcDir", ""))
    if pkg_src_dir and _is_forbidden_src_dir(pkg_src_dir):
        viols.append(
            Violation(
                leak_id="J1",
                file="lakefile.toml",
                line=_find_line(txt, pkg_src_dir, "srcDir"),
                module="",
                kind="j1-root-lakefile-srcdir",
                detail=(
                    f"root `lakefile.toml` top-level `srcDir = {pkg_src_dir!r}` "
                    "exposes forbidden TCB/Tier-1 or external directory"
                ),
            )
        )
    for top_key in ("plugins", "dynlibs", "precompileModules"):
        top_val = data.get(top_key)
        if top_key in ("plugins", "dynlibs") and top_val:
            viols.append(
                Violation(
                    leak_id="J1",
                    file="lakefile.toml",
                    line=_find_line(txt, top_key),
                    module="",
                    kind="j1-root-lakefile-plugin",
                    detail=f"root `lakefile.toml` must not declare top-level `{top_key}`",
                )
            )

    for req in data.get("require", ()):
        rname = req.get("name", "<unknown>") if isinstance(req, dict) else str(req)
        viols.append(
            Violation(
                leak_id="J1",
                file="lakefile.toml",
                line=_find_line(txt, str(rname), "[[require]]"),
                module=str(rname),
                kind="j1-root-lakefile-require",
                detail=(
                    f"root `lakefile.toml` must declare zero `[[require]]` entries "
                    f"(found `{rname}`)"
                ),
            )
        )

    for tgt in data.get("defaultTargets", ()):
        tgt_s = str(tgt)
        if _is_forbidden_lake_target(tgt_s):
            viols.append(
                Violation(
                    leak_id="J1",
                    file="lakefile.toml",
                    line=_find_line(txt, tgt_s, "defaultTargets"),
                    module=tgt_s,
                    kind="j1-root-default-target",
                    detail=(
                        f"root `defaultTargets` includes forbidden TCB/Tier-1 "
                        f"target `{tgt_s}`"
                    ),
                )
            )

    for section, kind in (
        ("lean_plugin", "j1-root-lakefile-plugin"),
        ("extern_lib", "j1-root-lakefile-extern-lib"),
    ):
        for entry in data.get(section, ()):
            ename = (
                str(entry.get("name", "<unnamed>"))
                if isinstance(entry, dict)
                else str(entry)
            )
            viols.append(
                Violation(
                    leak_id="J1",
                    file="lakefile.toml",
                    line=_find_line(txt, ename, f"[[{section}]]"),
                    module=ename,
                    kind=kind,
                    detail=(
                        f"root `lakefile.toml` must declare zero `[[{section}]]` targets "
                        f"(found `{ename}`)"
                    ),
                )
            )

    for section in ("lean_lib", "lean_exe"):
        for entry in data.get(section, ()):
            if not isinstance(entry, dict):
                continue
            ename = str(entry.get("name", ""))
            src_dir = str(entry.get("srcDir", ""))
            refs = [
                ename,
                str(entry.get("root", "")),
                *(str(x) for x in entry.get("roots", ())),
                *(str(x) for x in entry.get("globs", ())),
            ]
            bad_ref = next((r for r in refs if r and _is_forbidden_lake_target(r)), None)
            combined_src = (
                posixpath.join(pkg_src_dir, src_dir)
                if (pkg_src_dir and src_dir)
                else src_dir
            )
            bad_src = bool(src_dir and _is_forbidden_src_dir(src_dir)) or bool(
                combined_src and _is_forbidden_src_dir(combined_src)
            )
            bad_plug = bool(entry.get("plugins") or entry.get("dynlibs"))
            if bad_ref is not None or bad_src or bad_plug:
                why = (
                    f"`srcDir = {src_dir!r}`"
                    if bad_src
                    else ("`plugins`/`dynlibs`" if bad_plug else f"target `{bad_ref}`")
                )
                viols.append(
                    Violation(
                        leak_id="J1",
                        file="lakefile.toml",
                        line=_find_line(txt, ename, bad_ref or "", src_dir, f"[[{section}]]"),
                        module=ename,
                        kind="j1-root-lakefile-tier1-target",
                        detail=(
                            f"root `lakefile.toml` `[[{section}]]` `{ename}` exposes "
                            f"TCB/Tier-1 {why}"
                        ),
                    )
                )

    manifest_path = root / "lake-manifest.json"
    if manifest_path.is_file():
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        pkgs = manifest.get("packages", [])
        if pkgs:
            viols.append(
                Violation(
                    leak_id="J1",
                    file="lake-manifest.json",
                    line=1,
                    module="",
                    kind="j1-root-manifest-packages",
                    detail=(
                        f"root `lake-manifest.json` must keep `packages = []` "
                        f"(found {len(pkgs)} package(s))"
                    ),
                )
            )
    return viols


def _collect_reach_violations(
    targets: AbstractSet[str],
    graph_rels: list[str],
    check_rels: list[str],
    imps_by_rel: Mapping[str, list[ImportStmt]],
    mods_for_rel: Callable[[str], list[str]],
    emit_for_hit: Callable[[str, ImportStmt, str, list[str]], Violation],
) -> list[Violation]:
    """Build reverse-import adjacency for `graph_rels` and emit violations for `check_rels`."""
    if not targets:
        return []
    rev_adj: dict[str, list[str]] = collections.defaultdict(list)
    for rel in graph_rels:
        mods = mods_for_rel(rel)
        for imp in imps_by_rel[rel]:
            for mod in mods:
                rev_adj[imp.module].append(mod)
    dist = _reverse_bfs_reach(targets, rev_adj)
    out: list[Violation] = []
    for rel in check_rels:
        hit = _shortest_chain_from_imps(imps_by_rel[rel], dist)
        if hit is not None:
            first_imp, sink, chain = hit
            out.append(emit_for_hit(rel, first_imp, sink, chain))
    return out


def _is_test_or_driver_rel(rel: str) -> bool:
    """Return True for test/driver `.lean` files permitted to import `LeanQbeTest.*`."""
    return rel.startswith(("LeanQbeTest/", "LeanQbeBootstrap0Test/", "test/", "tools/")) or (
        rel.startswith("scripts/")
        and rel not in ("scripts/AuditAxioms.lean", "scripts/AuditAxiomsIR.lean")
    )


def _check_j1a_and_j1c_imports(
    tier0_all: list[str],
    tier0_checked: list[str],
    verified_tier1: list[str],
    tier1_source_mods: AbstractSet[str],
    pfx: str,
    cache: dict[str, list[ImportStmt]],
    mod_by_rel: Mapping[str, str] | None,
    excluded_subdirs: tuple[str, ...] = (),
) -> list[Violation]:
    """Enforce `[J1-a]` Tier-0->Tier-1 import ban and `[J1-c]` test/WordLoopExec isolation."""
    j1a_targets: set[str] = set()
    test_targets: set[str] = set()
    wl_targets: set[str] = set()
    imps_by_rel: dict[str, list[ImportStmt]] = {}
    t0_mods_all = [r for r in tier0_all if not _is_lakefile_lean(r)]
    t0_mods_checked = [r for r in tier0_checked if not _is_lakefile_lean(r)]
    forbid_match = _J1_FORBIDDEN_MOD_RE.match
    test_match = _TEST_MOD_RE.match
    wl_match = _WORDLOOP_EXEC_RE.match

    for rel in t0_mods_all:
        imps = load_imports(pfx + rel, cache)
        imps_by_rel[rel] = imps
        is_pure_test_lib = rel.startswith(("LeanQbeTest/", "LeanQbeBootstrap0Test/"))
        for imp in imps:
            m = imp.module
            if forbid_match(m) or m in tier1_source_mods:
                j1a_targets.add(m)
            if wl_match(m):
                wl_targets.add(m)
            if not is_pure_test_lib and test_match(m):
                test_targets.add(m)

    for rel in verified_tier1:
        imps = load_imports(pfx + rel, cache)
        imps_by_rel[rel] = imps
        for imp in imps:
            if wl_match(imp.module):
                wl_targets.add(imp.module)

    if not (j1a_targets or test_targets or wl_targets):
        return []

    def _t0_mods(rel: str) -> list[str]:
        mod = (
            mod_by_rel[rel]
            if (mod_by_rel is not None and rel in mod_by_rel)
            else rel_path_to_mod(rel)
        )
        out = [mod]
        for ex in (*excluded_subdirs, *_TIER0_SUBPKG_ROOTS):
            ex_pfx = ex.rstrip("/") + "/"
            if rel.startswith(ex_pfx):
                sub_mod = _safe_tier1_mod(rel_path_to_mod(rel[len(ex_pfx) :]))
                if sub_mod is not None and sub_mod not in out:
                    out.append(sub_mod)
        return out

    t1_set = set(verified_tier1)

    def _wl_mods(rel: str) -> list[str]:
        if rel in t1_set:
            return _tier1_rel_candidates(rel) or [rel_path_to_mod(rel)]
        return _t0_mods(rel)

    nontest_graph = [
        rel
        for rel in t0_mods_all
        if not rel.startswith(("LeanQbeTest/", "LeanQbeBootstrap0Test/"))
    ]
    nontest_checked = [
        rel
        for rel in t0_mods_checked
        if not _is_test_or_driver_rel(rel)
    ]
    wl_graph = sorted([*t0_mods_all, *verified_tier1], key=lambda s: s.split("/"))
    wl_rels = sorted([*t0_mods_checked, *verified_tier1], key=lambda s: s.split("/"))

    violations: list[Violation] = []
    violations.extend(
        _collect_reach_violations(
            j1a_targets,
            t0_mods_all,
            t0_mods_checked,
            imps_by_rel,
            _t0_mods,
            lambda rel, imp, sink, chain: Violation(
                leak_id="J1",
                file=rel,
                line=imp.line,
                module=sink,
                kind="j1-tier0-to-tier1-import",
                detail=(
                    f"Tier-0 module reaches forbidden TCB/Tier-1 `{sink}` "
                    f"(via `{rel}:{imp.line} -> {' -> '.join(chain)}`)"
                ),
            ),
        )
    )
    violations.extend(
        _collect_reach_violations(
            test_targets,
            nontest_graph,
            nontest_checked,
            imps_by_rel,
            _t0_mods,
            lambda rel, imp, sink, chain: Violation(
                leak_id="J1",
                file=rel,
                line=imp.line,
                module=sink,
                kind=(
                    "j1-claims-to-test-import"
                    if rel.startswith(("LeanQbe/Claims/", "Claims/", "LeanQbeClaims"))
                    else "j1-leanqbe-to-test-import"
                ),
                detail=(
                    f"{'LeanQbe/Claims' if rel.startswith(('LeanQbe/Claims/', 'Claims/', 'LeanQbeClaims')) else 'Tier-0 LeanQbe'} "
                    f"module reaches test module `{sink}` (via `{' -> '.join(chain)}`)"
                ),
            ),
        )
    )
    violations.extend(
        _collect_reach_violations(
            wl_targets,
            wl_graph,
            wl_rels,
            imps_by_rel,
            _wl_mods,
            lambda rel, imp, sink, chain: Violation(
                leak_id="J1",
                file=rel,
                line=imp.line,
                module=sink,
                kind="j1-wordloop-exec-import",
                detail=(
                    f"Tier-0/verified Tier-1 module reaches `native_decide` baseline "
                    f"`{sink}` (via `{' -> '.join(chain)}`)"
                ),
            ),
        )
    )
    return violations


def check_j1_jit_tier_firewall(
    root: Path,
    cache: dict[str, list[ImportStmt]],
    *,
    modsys_files: list[str] | None = None,
    excluded_subdirs: tuple[str, ...] | None = None,
    native_decide_allowlist: AbstractSet[str] | None = None,
    mod_by_rel: Mapping[str, str] | None = None,
) -> tuple[list[str], list[Violation]]:
    """Enforce Rule `[J1]` (`J1-a`..`J1-e`) Tier-0/TCB-Attest/Tier-1 non-circularity."""
    pfx = root_prefix(root)
    eff_excl = J1_TIER0_EXCLUDED_SUBDIRS if excluded_subdirs is None else excluded_subdirs
    eff_nd_allow = (
        J1_NATIVE_DECIDE_ALLOWLIST
        if native_decide_allowlist is None
        else native_decide_allowlist
    )

    tier0_all = _discover_tier0_files(root, modsys_files)
    tier1_all = _discover_tier1_files(root)
    prewarm_import_cache(pfx, [*tier0_all, *tier1_all], cache, threshold=512)

    tier0_checked = [r for r in tier0_all if not _is_under_dirs(r, eff_excl)]
    verified_tier1 = [
        r
        for r in tier1_all
        if not _is_lakefile_lean(r) and not _is_under_dirs(r, J1_PEDAGOGICAL_BASELINE_DIRS)
    ]
    tier1_source_mods = _collect_tier1_source_mods(tier1_all)

    violations = _check_j1a_and_j1c_imports(
        tier0_all,
        tier0_checked,
        verified_tier1,
        tier1_source_mods,
        pfx,
        cache,
        mod_by_rel,
        eff_excl,
    )
    all_scan_files = sorted(set(tier0_all) | set(tier1_all), key=lambda s: s.split("/"))
    violations.extend(_check_j1b_tokens(root, all_scan_files, eff_nd_allow))
    violations.extend(_check_j1d_toolchain_parity(root))
    violations.extend(_check_j1e_root_lakefile(root))
    return all_scan_files, violations
