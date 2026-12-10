"""Boundary firewall checks L1-L5 (MainLemmas, Targ, TargLemmas, Main/Isa, Param/CompileGuard)."""

from __future__ import annotations

import collections
import os
from collections.abc import Callable
from pathlib import Path

from lean_imports import ImportStmt, parse_imports

from .allowlists import (
    AMD64_PREFIXES,
    ARCH_PREFIXES,
    ARM64_PREFIXES,
    CERT_ELAB_MODS,
    CERT_MOD_RE,
    COMPILER_SPEC_MOD_RE,
    GUARD_LEAF_RE,
    GUARD_TARG_PROOF_RE,
    INL_MOD_RE,
    PARAM_FILE_RE,
    TARG_MOD_RE,
    TARG_SUFFIX_RE,
)
from .models import Violation, load_imports, load_module_imports, root_prefix


def find_transitive_leaks(
    root: Path,
    start_imports: list[ImportStmt],
    cache: dict[str, list[ImportStmt]],
    skip_prefixes: tuple[str, ...] = (),
    *,
    path_exists: dict[str, bool] | None = None,
) -> list[tuple[str, list[str]]]:
    """Find shortest public-import paths from `start_imports` to `*Lemmas*`."""
    pfx = root_prefix(root)
    queue: collections.deque[tuple[str, list[str]]] = collections.deque(
        (imp.module, [imp.module])
        for imp in start_imports
        if imp.is_public and not imp.module.startswith(skip_prefixes)
    )
    visited: set[str] = set()
    hits: list[tuple[str, list[str]]] = []

    while queue:
        mod, chain = queue.popleft()
        if mod in visited:
            continue
        visited.add(mod)

        if "Lemmas" in mod or COMPILER_SPEC_MOD_RE.match(mod):
            hits.append((mod, chain))
            continue

        imps = load_module_imports(pfx, mod, cache, path_exists)
        if imps is None:
            continue
        for nxt in imps:
            if nxt.is_public and nxt.module not in visited:
                queue.append((nxt.module, [*chain, nxt.module]))
    return hits


def check_direct_lemmas(
    root: Path,
    leak_id: str,
    rel_files: list[str],
    allowlist: dict[str, set[str]],
    cache: dict[str, list[ImportStmt]],
) -> list[Violation]:
    """Flag direct `public import`s matching `*Lemmas*` outside `allowlist`."""
    pfx = root_prefix(root)
    violations: list[Violation] = []
    for rel in rel_files:
        path_str = pfx + rel
        if path_str not in cache and not os.path.isfile(path_str):
            continue
        _, imps = parse_imports(path_str)
        cache[path_str] = imps
        allowed = allowlist.get(rel, set())
        for imp in imps:
            if not imp.is_public:
                continue
            if (
                "Lemmas" in imp.module or COMPILER_SPEC_MOD_RE.match(imp.module)
            ) and imp.module not in allowed:
                violations.append(
                    Violation(
                        leak_id=leak_id,
                        file=rel,
                        line=imp.line,
                        module=imp.module,
                        kind="direct-lemmas",
                        detail=f"public import of `{imp.module}` matches `*Lemmas*`/`*Spec`",
                    )
                )
    return violations


def check_boundary_files(
    root: Path,
    leak_id: str,
    rel_files: list[str],
    cache: dict[str, list[ImportStmt]],
    *,
    path_exists: dict[str, bool] | None = None,
) -> tuple[list[str], list[Violation]]:
    """Check pure-ISA / executable entry files (`Main`, `MainArm64`, `Isa`)."""
    pfx = root_prefix(root)
    eff_exists = path_exists if path_exists is not None else {}
    missing: list[str] = []
    violations: list[Violation] = []

    for rel in rel_files:
        path_str = pfx + rel
        if path_str not in cache and not os.path.isfile(path_str):
            missing.append(rel)
            continue
        _, imps = parse_imports(path_str)
        cache[path_str] = imps

        for imp in imps:
            if not imp.is_public:
                continue
            if "Lemmas" in imp.module or COMPILER_SPEC_MOD_RE.match(imp.module):
                violations.append(
                    Violation(
                        leak_id=leak_id,
                        file=rel,
                        line=imp.line,
                        module=imp.module,
                        kind="direct-lemmas",
                        detail=f"public import of `{imp.module}` matches `*Lemmas*`/`*Spec`",
                    )
                )
            elif TARG_MOD_RE.match(imp.module):
                violations.append(
                    Violation(
                        leak_id=leak_id,
                        file=rel,
                        line=imp.line,
                        module=imp.module,
                        kind="targ-boundary",
                        detail=(
                            f"public import `{imp.module}` leaks target proof "
                            f"modules (expected `*.Isa`)"
                        ),
                    )
                )

        # Also catch hidden transitive `*Lemmas*` leaks on backend/ISA paths
        # (`Driver` is the shared compiler/example CLI hub outside the target ISA
        # boundary, whereas `Isa.lean` and non-Driver target imports must stay
        # 100% `*Lemmas*`-free).
        already_flagged = {(v.file, v.module) for v in violations}
        skip = ("LeanQbe.T.Driver",) if not rel.endswith("/Isa.lean") else ()
        for mod, chain in find_transitive_leaks(
            root, imps, cache, skip_prefixes=skip, path_exists=eff_exists
        ):
            if (rel, chain[0]) in already_flagged:
                continue
            imp_line = next(
                (imp.line for imp in imps if imp.is_public and imp.module == chain[0]),
                1,
            )
            violations.append(
                Violation(
                    leak_id=leak_id,
                    file=rel,
                    line=imp_line,
                    module=mod,
                    kind="transitive-lemmas",
                    detail="transitive public import path: " + " -> ".join(chain),
                )
            )

    return missing, violations


def _walk_all_imports(
    root: Path,
    start_imports: list[ImportStmt],
    cache: dict[str, list[ImportStmt]],
    stop_bridge: bool = False,
    *,
    root_pfx: str | None = None,
    path_exists: dict[str, bool] | None = None,
) -> dict[str, tuple[list[str], int]]:
    """Return shortest import chains across all import edges (`public`, private, `meta`).

    When `stop_bridge` is True, traversal does not expand through allowlisted
    metaprogramming bridge modules (`Kraken.*`, `*Lemmas*`, or proof kits).
    """
    pfx = root_prefix(root) if root_pfx is None else root_pfx
    queue: collections.deque[tuple[str, list[str], int]] = collections.deque(
        (imp.module, [imp.module], imp.line) for imp in start_imports
    )
    reached: dict[str, tuple[list[str], int]] = {}
    while queue:
        mod, chain, first_line = queue.popleft()
        if mod in reached:
            continue
        reached[mod] = (chain, first_line)
        if stop_bridge and (
            mod
            in {
                "LeanQbe.T.Logic.C0Grind",
                "LeanQbe.T.Logic.ProofKit",
                "Kraken.Attribute",
                "LeanQbe.Bedrock2.Notation",
                "Kraken.ForLean",
            }
            or "Lemmas" in mod
        ):
            continue
        imps = load_module_imports(pfx, mod, cache, path_exists)
        if imps is None:
            continue
        for nxt in imps:
            if nxt.module not in reached:
                queue.append((nxt.module, [*chain, nxt.module], first_line))
    return reached


def _l5_arch_prefixes(rel: str) -> tuple[str, ...]:
    """Return cross-arch module prefixes forbidden for a param or guard file."""
    if "/Amd64/" in rel or rel.endswith("X64.lean"):
        return ARM64_PREFIXES
    if "/Arm64/" in rel or rel.endswith("Arm64.lean"):
        return AMD64_PREFIXES
    return ()


def _is_cert_elab_mod(mod: str) -> bool:
    """Return True if `mod` is an elaboration/chunk/splice cert module."""
    return mod in CERT_ELAB_MODS or mod.startswith("LeanQbe.T.MainCertSlices")


def _discover_l5_files(root: Path) -> tuple[list[str], list[str], list[str]]:
    """Collect existing L5 parametric, pure guard, and guard-leaf files under `root`."""
    param_files: list[str] = []
    for arch in ("Amd64", "Arm64"):
        d = root / "LeanQbe" / "T" / arch
        if d.is_dir():
            for p in sorted(d.glob("*Param.lean")):
                rel = p.relative_to(root).as_posix()
                if PARAM_FILE_RE.match(rel):
                    param_files.append(rel)

    guard_core = (
        ["LeanQbe/T/CompileGuard.lean"]
        if (root / "LeanQbe/T/CompileGuard.lean").is_file()
        else []
    )

    guard_leaves: list[str] = []
    test_dir = root / "LeanQbeTest" / "T"
    if test_dir.is_dir():
        for p in sorted(test_dir.glob("*CompileGuard*.lean")):
            rel = p.relative_to(root).as_posix()
            if GUARD_LEAF_RE.match(rel):
                guard_leaves.append(rel)
    return param_files, guard_core, guard_leaves


def _flag_chain_violations(
    rel: str,
    reached: dict[str, tuple[list[str], int]],
    predicate: Callable[[str], bool],
    kind: str,
    reason: str,
) -> list[Violation]:
    """Build deterministic violations for every reached module matching `predicate`."""
    out: list[Violation] = []
    for mod in sorted(reached):
        if not predicate(mod):
            continue
        chain, line = reached[mod]
        out.append(
            Violation(
                leak_id="L5",
                file=rel,
                line=line,
                module=mod,
                kind=kind,
                detail=f"{reason}: {' -> '.join(chain)}",
            )
        )
    return out


def check_l5_param_and_guards(
    root: Path,
    cache: dict[str, list[ImportStmt]],
    *,
    path_exists: dict[str, bool] | None = None,
) -> tuple[list[str], list[Violation]]:
    """Verify Tier-1 `*Param.lean`, `CompileGuard.lean`, and Tier-2 `*CompileGuard*.lean`."""
    pfx = root_prefix(root)
    eff_exists = path_exists if path_exists is not None else {}
    param_files, guard_core, guard_leaves = _discover_l5_files(root)
    violations: list[Violation] = []

    for rel in param_files:
        imps = load_imports(pfx + rel, cache)
        reached = _walk_all_imports(
            root, imps, cache, root_pfx=pfx, path_exists=eff_exists
        )
        unbridged = _walk_all_imports(
            root, imps, cache, stop_bridge=True, root_pfx=pfx, path_exists=eff_exists
        )
        bad_arch = _l5_arch_prefixes(rel)

        violations.extend(
            _flag_chain_violations(
                rel,
                reached,
                lambda m: bool(CERT_MOD_RE.match(m)) or _is_cert_elab_mod(m),
                "param-cert-leak",
                "Tier-1 *Param module pulls cert/elab module",
            )
        )
        violations.extend(
            _flag_chain_violations(
                rel,
                reached,
                lambda m: bool(INL_MOD_RE.match(m)),
                "param-inl-leak",
                "Tier-1 *Param module pulls materialized *Inl* AST module",
            )
        )
        if bad_arch:
            violations.extend(
                _flag_chain_violations(
                    rel,
                    reached,
                    lambda m, p=bad_arch: m.startswith(p),
                    "param-cross-arch",
                    "Tier-1 *Param module pulls opposite-arch module",
                )
            )
        violations.extend(
            _flag_chain_violations(
                rel,
                unbridged,
                lambda m: m == "Lean",
                "param-lean-meta",
                "Tier-1 *Param module pulls un-allowlisted `Lean` meta module",
            )
        )

    for rel in guard_core:
        imps = load_imports(pfx + rel, cache)
        reached = _walk_all_imports(
            root, imps, cache, root_pfx=pfx, path_exists=eff_exists
        )
        unbridged = _walk_all_imports(
            root, imps, cache, stop_bridge=True, root_pfx=pfx, path_exists=eff_exists
        )
        forbidden = (
            lambda m: "Lemmas" in m
            or "Proof" in m
            or "Cert" in m
            or m == "LeanQbe.T.MainInline"
            or m.startswith("LeanQbe.T.MainCert")
            or bool(TARG_SUFFIX_RE.search(m))
            or m.startswith(ARCH_PREFIXES)
        )
        violations.extend(
            _flag_chain_violations(
                rel,
                reached,
                forbidden,
                "compile-guard-core-leak",
                "pure `CompileGuard` module pulls forbidden proof/target/meta module",
            )
        )
        violations.extend(
            _flag_chain_violations(
                rel,
                unbridged,
                lambda m: m == "Lean",
                "compile-guard-core-leak",
                "pure `CompileGuard` module pulls un-allowlisted `Lean` meta module",
            )
        )

    for rel in guard_leaves:
        imps = load_imports(pfx + rel, cache)
        bad_arch = _l5_arch_prefixes(rel)
        for imp in imps:
            if imp.is_public:
                violations.append(
                    Violation(
                        leak_id="L5",
                        file=rel,
                        line=imp.line,
                        module=imp.module,
                        kind="guard-public-import",
                        detail=f"Tier-2 guard leaf must use `meta import` (not `public import {imp.module}`)",
                    )
                )
            if (
                "Lemmas" in imp.module
                or "Proof" in imp.module
                or "Cert" in imp.module
                or bool(TARG_SUFFIX_RE.search(imp.module))
                or imp.module == "LeanQbe.T.MainInline"
                or imp.module.startswith("LeanQbe.T.MainCert")
                or imp.module == "Lean"
            ):
                violations.append(
                    Violation(
                        leak_id="L5",
                        file=rel,
                        line=imp.line,
                        module=imp.module,
                        kind="guard-direct-forbidden",
                        detail=f"Tier-2 guard leaf directly imports forbidden module `{imp.module}`",
                    )
                )

        reached = _walk_all_imports(
            root, imps, cache, root_pfx=pfx, path_exists=eff_exists
        )
        unbridged = _walk_all_imports(
            root, imps, cache, stop_bridge=True, root_pfx=pfx, path_exists=eff_exists
        )
        violations.extend(
            _flag_chain_violations(
                rel,
                reached,
                lambda m: (
                    "Cert" in m
                    or _is_cert_elab_mod(m)
                    or bool(INL_MOD_RE.match(m))
                    or bool(GUARD_TARG_PROOF_RE.match(m))
                ),
                "guard-transitive-leak",
                "Tier-2 guard leaf transitively pulls forbidden cert/inl/target-proof module",
            )
        )
        if bad_arch:
            violations.extend(
                _flag_chain_violations(
                    rel,
                    reached,
                    lambda m, p=bad_arch: m.startswith(p),
                    "guard-cross-arch",
                    "Tier-2 guard leaf pulls opposite-arch module",
                )
            )
        violations.extend(
            _flag_chain_violations(
                rel,
                unbridged,
                lambda m: m == "Lean",
                "guard-lean-meta",
                "Tier-2 guard leaf pulls un-allowlisted `Lean` meta module",
            )
        )

    return [*param_files, *guard_core, *guard_leaves], violations
