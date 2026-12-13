"""Data-proof and C0 purity firewall checks: D1-D2, P-Ref, and P-Spec."""

from __future__ import annotations

import collections
import os
import re
from collections.abc import Mapping, Set as AbstractSet
from pathlib import Path

from lean_imports import (
    ANY_ATTR_RE,
    DECL_RE,
    ImportStmt,
    _map_fork_or_inline,
    module_to_path,
    strip_lean_code,
)

from .allowlists import (
    DATA_PROOF_ALLOWED_LEMMAS,
    DATA_PROOF_EXCLUDED_TOKENS,
    DATA_PROOF_SCOPED_PREFIXES,
    PROOF_TOKEN_RE,
    PURITY_FORBIDDEN_DECL_RE,
    PURITY_REF_FORBIDDEN_IMP_RE,
    PURITY_REF_GF_THEOREMS,
    PURITY_REF_PATH_RE,
    PURITY_SPEC_DEPS_RE,
    PURITY_SPEC_FIELD_START_RE,
    PURITY_SPEC_FORBIDDEN_EXACT,
    PURITY_SPEC_GF_MAX_VIOLS,
    PURITY_SPEC_LEGACY_RE,
    PURITY_SPEC_NEXT_FIELD_RE,
    PURITY_SPEC_PATH_RE,
    PURITY_SPEC_RAW_IDX_RE,
    PURITY_SPEC_SHARED_LEAVES,
    PURITY_SPEC_TOP_END_RE,
)
from .models import Violation, load_imports, prewarm_import_cache, root_prefix


def discover_data_proof_files(root: Path) -> list[str]:
    """Collect canonical `Kissat/Src/*.lean` AST/Data modules subject to `--data-proof`."""
    src_dir = root / "LeanQbe" / "T" / "Examples" / "Kissat" / "Src"
    if not src_dir.is_dir():
        return []
    out: list[str] = []
    for p in sorted(src_dir.glob("*.lean")):
        stem = p.stem
        if any(tok in stem for tok in DATA_PROOF_EXCLUDED_TOKENS):
            continue
        out.append(p.relative_to(root).as_posix())
    return out


def _is_proof_module(mod: str) -> bool:
    """Return True if `mod` is a proof/lemmas/audit/spec module outside the allowlist."""
    if mod in DATA_PROOF_ALLOWED_LEMMAS:
        return False
    leaf = mod.rsplit(".", 1)[-1]
    return bool(PROOF_TOKEN_RE.search(leaf))


def check_data_proof_files(
    root: Path,
    rel_files: list[str],
    cache: dict[Path, list[ImportStmt]],
) -> tuple[list[Violation], list[Violation]]:
    """Check `Kissat/Src/*.lean` AST/Data modules for proof & meta leaks.

    Returns `(proof_violations, meta_violations)`:
      - `D1` (`proof_violations`): direct `public`/`meta` imports of `*Proof*`/`*Lemmas*`/
        `*Audit*`/`*Spec*` modules, plus transitive `public import` paths inside
        `Kissat/Src/*` reaching any proof module.
      - `D2` (`meta_violations`): spurious `meta import` of `PrintC`, `PrintCpp`,
        `PrintQbe`, or `Legal` on AST/Data modules.
    """
    from .allowlists import SPURIOUS_META_MODS

    proof_viols: list[Violation] = []
    meta_viols: list[Violation] = []

    for rel in rel_files:
        path = root / rel
        if not path.is_file():
            continue
        imps = load_imports(path, cache)

        direct_flagged: set[str] = set()
        for imp in imps:
            if imp.is_meta and imp.module in SPURIOUS_META_MODS:
                meta_viols.append(
                    Violation(
                        leak_id="D2",
                        file=rel,
                        line=imp.line,
                        module=imp.module,
                        kind="spurious-meta-import",
                        detail=(
                            f"spurious `meta import {imp.module}` in AST/Data module "
                            "(move `#guard` checks to `LeanQbeTest/T/`)"
                        ),
                    )
                )
            if (imp.is_public or imp.is_meta) and _is_proof_module(imp.module):
                direct_flagged.add(imp.module)
                vis = "public import" if imp.is_public else "meta import"
                proof_viols.append(
                    Violation(
                        leak_id="D1",
                        file=rel,
                        line=imp.line,
                        module=imp.module,
                        kind="data-to-proof",
                        detail=f"{vis} of `{imp.module}` leaks proof module into AST/Data",
                    )
                )

        # Transitive public-import check scoped to `Kissat/Src/*` AST/Data modules.
        queue: collections.deque[tuple[str, list[str]]] = collections.deque(
            (imp.module, [imp.module])
            for imp in imps
            if imp.is_public and imp.module.startswith(DATA_PROOF_SCOPED_PREFIXES)
        )
        visited: set[str] = set()
        while queue:
            mod, chain = queue.popleft()
            if mod in visited:
                continue
            visited.add(mod)
            if _is_proof_module(mod):
                if chain[0] not in direct_flagged:
                    imp_line = next(
                        (i.line for i in imps if i.is_public and i.module == chain[0]),
                        1,
                    )
                    proof_viols.append(
                        Violation(
                            leak_id="D1",
                            file=rel,
                            line=imp_line,
                            module=mod,
                            kind="transitive-data-to-proof",
                            detail="transitive public import path: " + " -> ".join(chain),
                        )
                    )
                continue
            if not mod.startswith(DATA_PROOF_SCOPED_PREFIXES):
                continue
            mpath = module_to_path(root, mod)
            if mpath is None:
                continue
            for nxt in load_imports(mpath, cache):
                if nxt.is_public and nxt.module not in visited:
                    if nxt.module.startswith(DATA_PROOF_SCOPED_PREFIXES) or _is_proof_module(
                        nxt.module
                    ):
                        queue.append((nxt.module, [*chain, nxt.module]))

    return proof_viols, meta_viols


_LEAN_WALK_SKIP_DIRS: frozenset[str] = frozenset(
    {
        ".lake",
        ".git",
        "native",
        "third_party",
        ".beam",
        "__pycache__",
        "node_modules",
    }
)


def _walk_lean_files(root: Path, path_re: re.Pattern[str]) -> list[str]:
    """Collect relative `.lean` paths under `root` matching `path_re` via pruned `os.walk`."""
    out: list[str] = []
    root_str = os.fspath(root).rstrip(os.sep) or os.sep
    for dirpath, dirnames, filenames in os.walk(root_str, followlinks=False):
        dirnames[:] = [
            d
            for d in dirnames
            if d not in _LEAN_WALK_SKIP_DIRS and not os.path.islink(os.path.join(dirpath, d))
        ]
        if dirpath == root_str:
            rel_dir = ""
        elif root_str == os.sep:
            rel_dir = dirpath[1:].replace(os.sep, "/")
        else:
            rel_dir = dirpath[len(root_str) + 1 :].replace(os.sep, "/")
        for fn in filenames:
            if not fn.endswith(".lean"):
                continue
            rel = f"{rel_dir}/{fn}" if rel_dir else fn
            if path_re.search(rel):
                full = os.path.join(dirpath, fn)
                if not os.path.islink(full) and os.path.isfile(full):
                    out.append(rel)
    out.sort(key=lambda s: s.split("/"))
    return out


def discover_purity_ref_files(root: Path) -> list[str]:
    """Collect `<scope.root>Ref/*.lean` files across all C0 scopes for Rule `P-Ref`."""
    return _walk_lean_files(root, PURITY_REF_PATH_RE)


def discover_purity_spec_files(root: Path) -> list[str]:
    """Collect `<scope.root>Spec/*.lean` and `Proof/Spec*` files across C0 scopes (`P-Spec`)."""
    return _walk_lean_files(root, PURITY_SPEC_PATH_RE)


def extract_purity_decl(code: str) -> tuple[str, str | None] | None:
    """Return `(keyword, decl_name)` when `code` begins a forbidden purity declaration."""
    m = PURITY_FORBIDDEN_DECL_RE.match(code)
    if not m:
        return None
    dm = DECL_RE.match(code)
    return m.group(1), (dm.group(2) if dm else None)


def check_purity_ref_files(
    root: Path,
    rel_files: list[str],
    cache: dict[Path, list[ImportStmt]],
    gf_theorems: Mapping[str, AbstractSet[str]] | None = None,
) -> list[Violation]:
    """Enforce Rule `P-Ref` (`0` proofs/tactics/`meta import`, `0` C0/Kraken/Spec/Proof imports)."""
    eff_gf = PURITY_REF_GF_THEOREMS if gf_theorems is None else gf_theorems
    viols: list[Violation] = []
    for rel in rel_files:
        path = root / rel
        if not path.is_file():
            continue
        imps = load_imports(path, cache)
        for imp in imps:
            if imp.is_meta:
                viols.append(
                    Violation(
                        leak_id="P-Ref",
                        file=rel,
                        line=imp.line,
                        module=imp.module,
                        kind="ref-meta-import",
                        detail=f"forbidden `meta import {imp.module}` in pure `Ref/` module",
                    )
                )
            if PURITY_REF_FORBIDDEN_IMP_RE.search(imp.module):
                viols.append(
                    Violation(
                        leak_id="P-Ref",
                        file=rel,
                        line=imp.line,
                        module=imp.module,
                        kind="ref-forbidden-import",
                        detail=(
                            f"forbidden import `{imp.module}` in `Ref/` "
                            "(no `Kraken`, `Frontend.C0`, `T.Logic`, `Src`, `Spec`, `Proof`)"
                        ),
                    )
                )
        allowed_thms = eff_gf.get(rel, frozenset())
        seen_gf_thms: set[str] = set()
        cleaned = strip_lean_code(path.read_text(encoding="utf-8"))
        for lineno, raw_line in enumerate(cleaned.splitlines(), start=1):
            code = ANY_ATTR_RE.sub("", raw_line).strip()
            if not code:
                continue
            decl = extract_purity_decl(code)
            if decl is None:
                continue
            decl_kind, decl_name = decl
            if (
                decl_kind == "theorem"
                and decl_name is not None
                and decl_name in allowed_thms
                and decl_name not in seen_gf_thms
            ):
                seen_gf_thms.add(decl_name)
                continue
            viols.append(
                Violation(
                    leak_id="P-Ref",
                    file=rel,
                    line=lineno,
                    module="",
                    kind="ref-forbidden-decl",
                    detail=f"forbidden `{decl_kind}` declaration in pure `Ref/` module",
                )
            )
    return viols


def _is_forbidden_spec_import(mod: str) -> tuple[str, str] | None:
    """Return `(kind, detail)` if `mod` violates Rule `P-Spec` import restrictions."""
    if mod in PURITY_SPEC_FORBIDDEN_EXACT:
        return ("spec-forbidden-import", f"forbidden import `{mod}` in pure `Spec/` module")
    m_spec = re.search(r"(?:^|\.)(?:Proof\.)?Spec\.([^.]+)$", mod)
    if m_spec:
        leaf = m_spec.group(1)
        if leaf not in PURITY_SPEC_SHARED_LEAVES:
            return (
                "spec-cross-spec-import",
                f"cross-subsystem `Spec` import `{mod}` (only shared `Spec.{{Core,Layout,HdrView,Header,Inv,Solver}}` allowed)",
            )
        return None
    if re.search(r"(?:^|\.)Proof(?:\.|$)", mod):
        return ("spec-proof-import", f"forbidden `Proof.*` import `{mod}` in pure `Spec/` module")
    return None


def _strip_outer_parens(expr: str) -> str:
    """Strip a single balanced outer `(...)` pair if it wraps the whole expression."""
    s = expr.strip()
    while len(s) >= 2 and s[0] == "(" and s[-1] == ")":
        depth = 0
        wraps_all = True
        for i, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and i < len(s) - 1:
                    wraps_all = False
                    break
        if wraps_all and depth == 0:
            s = s[1:-1].strip()
        else:
            break
    return s


def _update_delim_clamped(ch: str, dp: int, db: int, dc: int) -> tuple[int, int, int]:
    """Update `(paren, bracket, brace)` nesting counts without underflowing zero."""
    if ch == "(":
        return dp + 1, db, dc
    if ch == ")":
        return max(0, dp - 1), db, dc
    if ch == "[":
        return dp, db + 1, dc
    if ch == "]":
        return dp, max(0, db - 1), dc
    if ch == "{":
        return dp, db, dc + 1
    if ch == "}":
        return dp, db, max(0, dc - 1)
    return dp, db, dc


def _count_pre_post_conjuncts(cleaned: str) -> list[tuple[int, str, int]]:
    """Return `(line, field_name, conjunct_count)` for every `pre`/`post` body with > 12 conjuncts."""
    hits: list[tuple[int, str, int]] = []
    n = len(cleaned)
    for m in PURITY_SPEC_FIELD_START_RE.finditer(cleaned):
        field_name = m.group(1)
        pos = m.end()
        start_line = cleaned[: m.start(1)].count("\n") + 1
        dp = db = dc = 0
        end = pos
        while end < n:
            ch = cleaned[end]
            if (ch == ")" and dp == 0) or (ch == "]" and db == 0) or (ch == "}" and dc == 0):
                break
            if ch == "," and dp == 0 and db == 0 and dc == 0:
                break
            if ch == "\n" and dp == 0 and db == 0 and dc == 0:
                rest = cleaned[end + 1 :]
                if PURITY_SPEC_NEXT_FIELD_RE.match(rest) or PURITY_SPEC_TOP_END_RE.match(rest):
                    break
            dp, db, dc = _update_delim_clamped(ch, dp, db, dc)
            end += 1
        body = cleaned[pos:end].strip()
        if "=>" in body:
            # Advance past top-level `fun ... =>` header if present before outer grouping.
            p_dp = p_db = p_dc = 0
            i = 0
            while i + 1 < len(body):
                c = body[i]
                if body[i : i + 2] == "=>" and p_dp == 0 and p_db == 0 and p_dc == 0:
                    body = body[i + 2 :].strip()
                    break
                p_dp, p_db, p_dc = _update_delim_clamped(c, p_dp, p_db, p_dc)
                i += 1
        body = _strip_outer_parens(body)
        if not body:
            continue
        p_dp = p_db = p_dc = 0
        ands = 0
        i = 0
        blen = len(body)
        while i < blen:
            c = body[i]
            if p_dp == 0 and p_db == 0 and p_dc == 0:
                if c == "∧":
                    ands += 1
                elif body[i : i + 2] == "/\\":
                    ands += 1
                    i += 1
            p_dp, p_db, p_dc = _update_delim_clamped(c, p_dp, p_db, p_dc)
            i += 1
        conjuncts = ands + 1
        if conjuncts > 12:
            hits.append((start_line, field_name, conjuncts))
    return hits


_SPEC_CTX: tuple[str, dict[str, list[ImportStmt]], Mapping[str, int]] = ("", {}, {})


def _check_one_purity_spec_file(
    rel: str,
    full_path: str,
    imps: list[ImportStmt],
    cap: int,
) -> list[Violation]:
    f_viols: list[Violation] = []
    for imp in imps:
        if imp.is_meta:
            f_viols.append(
                Violation(
                    "P-Spec", rel, imp.line, imp.module, "spec-meta-import",
                    f"forbidden `meta import {imp.module}` in pure `Spec/` module",
                )
            )
        if imp.is_all:
            f_viols.append(
                Violation(
                    "P-Spec", rel, imp.line, imp.module, "spec-import-all",
                    f"forbidden `import all {imp.module}` in pure `Spec/` module",
                )
            )
        bad = _is_forbidden_spec_import(imp.module)
        if bad is not None:
            f_viols.append(Violation("P-Spec", rel, imp.line, imp.module, bad[0], bad[1]))

    cleaned = strip_lean_code(Path(full_path).read_text(encoding="utf-8"))
    for lineno, raw_line in enumerate(cleaned.splitlines(), start=1):
        code = ANY_ATTR_RE.sub("", raw_line).strip()
        if not code:
            continue
        m_decl = PURITY_FORBIDDEN_DECL_RE.match(code)
        if m_decl:
            f_viols.append(
                Violation(
                    "P-Spec", rel, lineno, "", "spec-forbidden-decl",
                    f"forbidden `{m_decl.group(1)}` declaration in pure `Spec/` module",
                )
            )
        if PURITY_SPEC_DEPS_RE.match(code):
            f_viols.append(
                Violation(
                    "P-Spec", rel, lineno, "", "spec-deps-decl",
                    "forbidden `deps` declaration in `Spec/` (move to `Proof/<Sub>/Cert.lean`)",
                )
            )
        m_d = DECL_RE.match(code)
        if m_d and m_d.group(2) and PURITY_SPEC_LEGACY_RE.search(m_d.group(2)):
            f_viols.append(
                Violation(
                    "P-Spec", rel, lineno, "", "spec-legacy-ident",
                    f"legacy identifier in declaration `{m_d.group(2)}`",
                )
            )
        m_idx = PURITY_SPEC_RAW_IDX_RE.search(code)
        if m_idx:
            f_viols.append(
                Violation(
                    "P-Spec", rel, lineno, "", "spec-raw-index",
                    f"raw positional header/array index `{m_idx.group(0)}` (use `HdrView`/`HdrWordField`)",
                )
            )
    for lineno, fname, cnt in _count_pre_post_conjuncts(cleaned):
        f_viols.append(
            Violation(
                "P-Spec", rel, lineno, "", "spec-conjunct-cap",
                f"`{fname}` body has {cnt} > 12 conjuncts (factor into `<Fn>Pre`/`<Fn>Post`)",
            )
        )
    if cap <= 0:
        return f_viols
    if len(f_viols) <= cap:
        return []
    tag = f" [P-Spec ratchet: {len(f_viols)} > {cap} grandfathered]"
    return [
        Violation(v.leak_id, v.file, v.line, v.module, v.kind, v.detail + tag)
        for v in f_viols
    ]


def _spec_worker(rel: str) -> list[Violation]:
    pfx, cache, eff_gf = _SPEC_CTX
    full = pfx + rel
    imps = cache.get(full)
    if imps is None:
        imps = load_imports(full, {})
    return _check_one_purity_spec_file(rel, full, imps, eff_gf.get(rel, 0))


def check_purity_spec_files(
    root: Path,
    rel_files: list[str],
    cache: dict[Path, list[ImportStmt]] | dict[str, list[ImportStmt]],
    gf_max_viols: Mapping[str, int] | None = None,
) -> list[Violation]:
    """Enforce Rule `P-Spec` on C0 scope `Spec/*` and legacy `Proof/*/Spec*` modules."""
    global _SPEC_CTX
    eff_gf = PURITY_SPEC_GF_MAX_VIOLS if gf_max_viols is None else gf_max_viols
    pfx = root_prefix(root)
    existing = [rel for rel in rel_files if os.path.isfile(pfx + rel)]
    if not existing:
        return []
    str_cache: dict[str, list[ImportStmt]] = cache  # type: ignore[assignment]
    if len(existing) < 64:
        viols: list[Violation] = []
        for rel in existing:
            full = pfx + rel
            imps = load_imports(full if (not cache or full in cache) else (root / rel), cache)  # type: ignore[arg-type]
            viols.extend(_check_one_purity_spec_file(rel, full, imps, eff_gf.get(rel, 0)))
        return viols
    prewarm_import_cache(pfx, existing, str_cache, threshold=256)
    prev_ctx = _SPEC_CTX
    _SPEC_CTX = (pfx, str_cache, eff_gf)
    try:
        chunks = _map_fork_or_inline(_spec_worker, existing, threshold=64, chunksize=64)
    finally:
        _SPEC_CTX = prev_ctx
    return [v for chunk in chunks for v in chunk]
