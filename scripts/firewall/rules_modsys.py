"""Hints (H1), RB64 A7-cleanliness (A7), and Lean 4.37 module-system (M1-M7) firewall checks."""

from __future__ import annotations

import collections
import os
import re
from collections.abc import Mapping, Set as AbstractSet
from pathlib import Path

from _lean_lexer import scan_lean
from lean_imports import (
    BARRELS,
    ImportStmt,
    _map_fork_or_inline,
    list_lean_file_strs,
    rel_path_to_mod,
    scan_import_all_sites,
)

from .allowlists import (
    COMPILER_SPEC_MOD_RE,
    H1_BRIDGE_FORBIDDEN_MODS,
    H1_CLAIMS_GF,
    H1_CORE_FORBIDDEN_MODS,
    H1_SCOPE_RE,
    M1_DIRECT_EXEC_ROOTS,
    M1_EXTRA_CERT_ELAB_FILES,
    M1_VERIFIED_EXEC_ALLOWLIST,
    M2_SCOPE_RE,
    M3_ALLOWLIST_EXACT_PATHS,
    M3_ALLOWLIST_EXACT_STEMS,
    M3_EXACT_PAIR_ALLOWLIST,
    M4_PROOF_EXACT_MODS,
    M4_PROOF_PREFIXES,
    M5_KRAKEN_READONLY_ALLOWLIST,
    M7_FQN_COLLISION_ALLOWLIST,
    MODSYS_ROOTS,
)
from .models import Violation, load_imports, load_module_imports, rel_stem, root_prefix
from .rules_data_purity import _walk_lean_files

_CERT_ELAB_REL_RE = re.compile(r"(?:^|/)[^/]*Cert[^/]*Elab[^/]*\.lean$")
_ANY_LEAN_RE = re.compile(r"\.lean$")
_M3_FORBIDDEN_PUBLIC_LEAN_MOD_RE = re.compile(
    r"^(?:Lean|Lean\.(?:Meta|Elab|Compiler|Server|Widget|Linter|PrettyPrinter)(?:\..+)?)$"
)


def _discover_modsys_files(
    root: Path, roots: tuple[str, ...] = MODSYS_ROOTS
) -> list[str]:
    """List repo-relative `.lean` paths under `roots`, excluding `.lake`/`.git`/`Kraken`."""
    pfx = root_prefix(root)
    present = tuple(r for r in roots if os.path.isdir(pfx + r))
    if not present:
        return []
    rels = list_lean_file_strs(
        root,
        *present,
        excludes=(
            "Kraken",
            "LeanQbe/Bedrock2",
            "bv_decide_qbe",
            "tier1",
            "native",
            "archive",
            ".lake",
            ".git",
        ),
    )
    return [
        r
        for r in rels
        if (".lake" not in r and ".git" not in r)
        or (".lake" not in r.split("/") and ".git" not in r.split("/"))
    ]


def _is_m1_proof_module(mod: str) -> bool:
    """Return True if `mod` is a proof/lemma/spec/check/tactic module banned from `metaTransTrace`."""
    leaf = mod.rsplit(".", 1)[-1]
    if "Lemmas" in mod or "Check" in leaf or COMPILER_SPEC_MOD_RE.match(mod):
        return True
    if ".Proof." in mod or mod.endswith(".Proof"):
        return True
    if mod == "Kraken.SeparationTactics":
        return True
    if mod.startswith(("LeanQbe.T.Logic.C0Step", "LeanQbe.T.Logic.ProofKit")):
        return True
    return False


def _walk_m1_shortest_proof_hits(
    root: Path,
    start_imports: list[ImportStmt],
    cache: dict[str, list[ImportStmt]],
    *,
    root_pfx: str | None = None,
    path_exists: dict[str, bool] | None = None,
) -> list[tuple[str, list[str], int]]:
    """BFS over ALL import edges (public, private, meta, all) stopping at proof hits."""
    pfx = root_prefix(root) if root_pfx is None else root_pfx
    q: collections.deque[tuple[str, list[str], int]] = collections.deque(
        (imp.module, [imp.module], imp.line) for imp in start_imports
    )
    visited: set[str] = set()
    hits: list[tuple[str, list[str], int]] = []
    while q:
        mod, chain, first_line = q.popleft()
        if mod in visited:
            continue
        visited.add(mod)
        if _is_m1_proof_module(mod):
            hits.append((mod, chain, first_line))
            continue
        imps = load_module_imports(pfx, mod, cache, path_exists)
        if imps is None:
            continue
        for nxt in imps:
            if nxt.module not in visited:
                q.append((nxt.module, [*chain, nxt.module], first_line))
    return hits


def check_m1_exec_meta_firewall(
    root: Path,
    cache: dict[str, list[ImportStmt]],
    *,
    all_files: list[str] | None = None,
    path_exists: dict[str, bool] | None = None,
) -> tuple[list[str], list[Violation]]:
    """M1: Executable-root zero-proof `metaTransTrace` firewall (walks private imports!)."""
    pfx = root_prefix(root)
    eff_exists = path_exists if path_exists is not None else {}
    exec_files = [
        rel
        for rel in M1_DIRECT_EXEC_ROOTS
        if rel not in M1_VERIFIED_EXEC_ALLOWLIST
        and ((pfx + rel) in cache or os.path.isfile(pfx + rel))
    ]
    cert_elab_set: set[str] = set()
    if all_files is not None:
        for rel in all_files:
            if rel.startswith("LeanQbe/T/") and rel.endswith(".lean"):
                name = rel.rsplit("/", 1)[-1]
                if "Cert" in name and "Elab" in name:
                    cert_elab_set.add(rel)
    else:
        t_dir = root / "LeanQbe" / "T"
        if t_dir.is_dir() and not t_dir.is_symlink():
            for rel in _walk_lean_files(t_dir, _CERT_ELAB_REL_RE):
                cert_elab_set.add(f"LeanQbe/T/{rel}")
    for rel in M1_EXTRA_CERT_ELAB_FILES:
        if (pfx + rel) in cache or os.path.isfile(pfx + rel):
            cert_elab_set.add(rel)
    cert_elab_files = sorted(cert_elab_set)

    violations: list[Violation] = []
    for rel in exec_files:
        imps = load_imports(pfx + rel, cache)
        for mod, chain, line in _walk_m1_shortest_proof_hits(
            root, imps, cache, root_pfx=pfx, path_exists=eff_exists
        ):
            violations.append(
                Violation(
                    leak_id="M1",
                    file=rel,
                    line=line,
                    module=mod,
                    kind="m1-exec-proof-leak",
                    detail=(
                        "executable root reaches proof module via metaTransTrace "
                        "(including private imports): " + " -> ".join(chain)
                    ),
                )
            )

    for rel in cert_elab_files:
        imps = load_imports(pfx + rel, cache)
        meta_imps = [imp for imp in imps if imp.is_meta]
        for mod, chain, line in _walk_m1_shortest_proof_hits(
            root, meta_imps, cache, root_pfx=pfx, path_exists=eff_exists
        ):
            violations.append(
                Violation(
                    leak_id="M1",
                    file=rel,
                    line=line,
                    module=mod,
                    kind="m1-cert-elab-meta-proof-leak",
                    detail=(
                        "cert elaborator `meta import` reaches proof module via "
                        "metaTransTrace: " + " -> ".join(chain)
                    ),
                )
            )

    return [*exec_files, *cert_elab_files], violations


def check_m2_build_cert_imports(
    root: Path,
    all_files: list[str],
    cache: dict[str, list[ImportStmt]],
) -> tuple[list[str], list[Violation]]:
    """M2: `Build/*` & `*Cert*` elaborator (`import *Elab`) and target (`meta import *.Isa`) firewall."""
    pfx = root_prefix(root)
    scoped = [rel for rel in all_files if M2_SCOPE_RE.match(rel)]
    violations: list[Violation] = []
    for rel in scoped:
        imps = load_imports(pfx + rel, cache)
        for imp in imps:
            if not imp.is_meta:
                continue
            leaf = imp.module.rsplit(".", 1)[-1]
            if leaf.endswith("Elab"):
                violations.append(
                    Violation(
                        leak_id="M2",
                        file=rel,
                        line=imp.line,
                        module=imp.module,
                        kind="m2-meta-elab-import",
                        detail=(
                            f"forbidden `meta import {imp.module}` in Build/Cert module "
                            f"(use plain private `import {imp.module}`)"
                        ),
                    )
                )
            elif imp.module.endswith(".Targ"):
                violations.append(
                    Violation(
                        leak_id="M2",
                        file=rel,
                        line=imp.line,
                        module=imp.module,
                        kind="m2-meta-targ-import",
                        detail=(
                            f"forbidden `meta import {imp.module}` walks Targ private "
                            "proof imports (use `meta import *.Isa`)"
                        ),
                    )
                )
    return scoped, violations


def _is_m3_allowlisted(rel: str, stem: str | None = None) -> bool:
    """Return True if `rel` is allowlisted to use `public meta import`."""
    if rel.startswith(("LeanQbeTest/", "LeanQbeBootstrap0Test/")):
        return False
    if rel.endswith("/Src/Header.lean") or rel == "Src/Header.lean":
        return False
    if "/Proof/" in f"/{rel}":
        return False
    eff_stem = rel_stem(rel) if stem is None else stem
    if "Lemmas" in eff_stem or eff_stem.startswith(("Wp", "Helpers")):
        return False
    if rel in M3_ALLOWLIST_EXACT_PATHS:
        return True
    if eff_stem in M3_ALLOWLIST_EXACT_STEMS:
        return True
    if eff_stem.endswith(("Elab", "Attr", "Syntax")) or eff_stem.startswith("Notation"):
        return True
    if "Tactics" in eff_stem or "Splice" in eff_stem:
        return True
    return False


_M3_PUBLIC_ELAB_PAIR_ALLOWLIST: dict[str, frozenset[str]] = {
    # Intentional umbrella re-export facades and exact legacy test callers.
    "LeanQbe/T/Frontend/C0.lean": frozenset(
        {
            "LeanQbe.T.Frontend.C0.BlobElab",
            "LeanQbe.T.Frontend.C0.ConstTableElab",
            "LeanQbe.T.Frontend.C0.Elab",
            "LeanQbe.T.Frontend.C0.LayoutElab",
        }
    ),
    "LeanQbe/T/Native/ExecConfig.lean": frozenset({"LeanQbe.T.Native.ExecConfigElab"}),
    "LeanQbe/T/Native/Std3Guard.lean": frozenset({"LeanQbe.T.Native.Std3GuardElab"}),
    "LeanQbeTest/T/FrameCalc/RecordBytesTest.lean": frozenset(
        {"LeanQbe.T.Frontend.C0.RecordBytesElab"}
    ),
    "LeanQbeTest/T/GrindCheckersACX64.lean": frozenset(
        {"LeanQbe.T.Amd64.AsmV2.ImageCheckElab"}
    ),
}


def check_m3_public_meta_allowlist(
    root: Path,
    all_files: list[str],
    cache: dict[str, list[ImportStmt]],
    *,
    mod_by_rel: Mapping[str, str] | None = None,
) -> list[Violation]:
    """M3: Ban `public meta import` outside allowlisted modules, non-meta `public import Lean.(Meta|Elab|...)`, and `public import *Elab`."""
    pfx = root_prefix(root)
    violations: list[Violation] = []
    for rel in all_files:
        stem = rel_stem(rel)
        mod = mod_by_rel[rel] if (mod_by_rel is not None and rel in mod_by_rel) else rel_path_to_mod(rel)
        imps = load_imports(pfx + rel, cache)
        if rel.startswith("LeanQbe/"):
            for imp in imps:
                if (
                    imp.is_public
                    and not imp.is_meta
                    and _M3_FORBIDDEN_PUBLIC_LEAN_MOD_RE.match(imp.module)
                ):
                    violations.append(
                        Violation(
                            leak_id="M3",
                            file=rel,
                            line=imp.line,
                            module=imp.module,
                            kind="m3-public-lean-meta-import",
                            detail=(
                                f"forbidden non-meta `public import {imp.module}` in `LeanQbe/` "
                                "(use `public meta import` or private `meta import`)"
                            ),
                        )
                    )
        if not _is_m3_allowlisted(rel, stem=stem):
            allowed_mods = M3_EXACT_PAIR_ALLOWLIST.get(rel, frozenset())
            for imp in imps:
                if imp.is_public and imp.is_meta and imp.module not in allowed_mods:
                    violations.append(
                        Violation(
                            leak_id="M3",
                            file=rel,
                            line=imp.line,
                            module=imp.module,
                            kind="m3-public-meta-import",
                            detail=(
                                f"forbidden `public meta import {imp.module}` outside "
                                "allowlisted meta/elab modules"
                            ),
                        )
                    )
        if mod in BARRELS or stem.endswith(("Elab", "Hub", "Syntax")):
            continue
        allowed_elab = _M3_PUBLIC_ELAB_PAIR_ALLOWLIST.get(rel, frozenset())
        for imp in imps:
            if (
                imp.is_public
                and not imp.is_meta
                and imp.module.endswith("Elab")
                and imp.module not in allowed_elab
            ):
                violations.append(
                    Violation(
                        leak_id="M3",
                        file=rel,
                        line=imp.line,
                        module=imp.module,
                        kind="m3-public-elab-import",
                        detail=(
                            f"forbidden `public import {imp.module}` outside "
                            "`*Elab.lean`/`*Hub.lean` (use private `import`)"
                        ),
                    )
                )
    return violations


def _is_m4_proof_tactic_module(mod: str) -> bool:
    """Return True if `mod` is a proof-automation/tactic module banned from `public import`."""
    if mod in M4_PROOF_EXACT_MODS:
        return True
    if mod.endswith(".Proof.Lib.ContractLemmas"):
        return True
    if not mod.endswith("Rules") and mod.startswith(M4_PROOF_PREFIXES):
        return True
    leaf = mod.rsplit(".", 1)[-1]
    if "Tactics" in leaf:
        return True
    return False


def check_m4_proof_public_imports(
    root: Path,
    all_files: list[str],
    cache: dict[str, list[ImportStmt]],
) -> tuple[list[str], list[Violation]]:
    """M4: Ban `public import` of pure tactic/proof-automation modules in `Proof/` & `*Lemmas*`."""
    pfx = root_prefix(root)
    scoped = [
        rel
        for rel in all_files
        if rel.startswith("LeanQbe/")
        and ("/Proof/" in rel or "Lemmas" in rel_stem(rel))
    ]
    violations: list[Violation] = []
    for rel in scoped:
        imps = load_imports(pfx + rel, cache)
        for imp in imps:
            if imp.is_public and _is_m4_proof_tactic_module(imp.module):
                violations.append(
                    Violation(
                        leak_id="M4",
                        file=rel,
                        line=imp.line,
                        module=imp.module,
                        kind="m4-proof-public-import",
                        detail=(
                            f"proof-only module `{imp.module}` must use private "
                            "`import`, not `public import`"
                        ),
                    )
                )
    return scoped, violations


def format_m5_violation(
    rel: str,
    imp: ImportStmt,
    eff_allowlist: AbstractSet[str] | Mapping[str, AbstractSet[str]],
) -> Violation | None:
    """Return M5 `Violation` for `imp` if `imp.is_all` and not allowlisted, else `None`."""
    if not imp.is_all:
        return None
    if not imp.is_public and not imp.is_meta:
        if isinstance(eff_allowlist, Mapping):
            if imp.module in eff_allowlist.get(rel, ()):
                return None
        elif rel in eff_allowlist:
            return None
    is_bad = imp.is_public or imp.is_meta or imp.module.startswith("LeanQbe")
    prefix = f"{'public ' if imp.is_public else ''}{'meta ' if imp.is_meta else ''}"
    detail = f"forbidden `{prefix}import all {imp.module}`" + (
        " (BAD_IMPORT_ALL)" if is_bad else " (M5 repo-wide ban)"
    )
    return Violation(
        "M5", rel, imp.line, imp.module, "bad-import-all" if is_bad else "import-all", detail
    )


def check_m5_import_all_repo_wide(
    root: Path,
    allowlist: AbstractSet[str] | Mapping[str, AbstractSet[str]] | None = None,
) -> list[Violation]:
    """M5: Repo-wide strict zero `import all` rule across `LeanQbe*` / `LeanQbe*Test`."""
    eff_allowlist = M5_KRAKEN_READONLY_ALLOWLIST if allowlist is None else allowlist
    out: list[Violation] = []
    for rel, imp in scan_import_all_sites(root, roots=MODSYS_ROOTS, allowlist=None):
        v = format_m5_violation(rel, imp, eff_allowlist)
        if v is not None:
            out.append(v)
    return out


def check_m6_hub_and_leaf_tests(
    root: Path,
    all_files: list[str],
    cache: dict[str, list[ImportStmt]],
    *,
    mod_by_rel: Mapping[str, str] | None = None,
) -> list[Violation]:
    """M6: Ban `*Hub` imports in library/test modules and `public [meta] import` in leaf tests."""
    pfx = root_prefix(root)
    rdep_counts: dict[str, int] = collections.defaultdict(int)
    file_imps: list[tuple[str, str, list[ImportStmt]]] = []
    for rel in all_files:
        mod = mod_by_rel[rel] if (mod_by_rel is not None and rel in mod_by_rel) else rel_path_to_mod(rel)
        imps = load_imports(pfx + rel, cache)
        file_imps.append((rel, mod, imps))
        if mod in BARRELS:
            continue
        for imp in imps:
            rdep_counts[imp.module] += 1
    scripts_dir = root / "scripts"
    if scripts_dir.is_dir() and not scripts_dir.is_symlink():
        for rel in _walk_lean_files(scripts_dir, _ANY_LEAN_RE):
            sp = scripts_dir / rel
            for imp in load_imports(os.fspath(sp), cache):
                rdep_counts[imp.module] += 1

    violations: list[Violation] = []
    for rel, mod, imps in file_imps:
        if mod in BARRELS:
            continue
        is_test = rel.startswith(("LeanQbeTest/", "LeanQbeBootstrap0Test/"))
        is_leaf_test = is_test and rdep_counts.get(mod, 0) == 0
        for imp in imps:
            if imp.module in BARRELS:
                violations.append(
                    Violation(
                        leak_id="M6",
                        file=rel,
                        line=imp.line,
                        module=imp.module,
                        kind="m6-hub-import",
                        detail=(
                            f"forbidden hub/barrel import `{imp.module}` "
                            "(replace with minimal direct imports)"
                        ),
                    )
                )
            if is_leaf_test and imp.is_public:
                if imp.is_meta:
                    violations.append(
                        Violation(
                            leak_id="M6",
                            file=rel,
                            line=imp.line,
                            module=imp.module,
                            kind="m6-leaf-test-public-meta-import",
                            detail=(
                                f"leaf test (`rdeps == 0`) uses `public meta import "
                                f"{imp.module}` (use `meta import`)"
                            ),
                        )
                    )
                else:
                    violations.append(
                        Violation(
                            leak_id="M6",
                            file=rel,
                            line=imp.line,
                            module=imp.module,
                            kind="m6-leaf-test-public-import",
                            detail=(
                                f"leaf test (`rdeps == 0`) uses `public import "
                                f"{imp.module}` (use private `import`)"
                            ),
                        )
                    )
    return violations


_M7_IDENT_SEG = r'(?:«[^»]+»|[^\s.:({\[⦃⦄,=<>@"`]+)'
_M7_IDENT = rf"(?:{_M7_IDENT_SEG}(?:\.{_M7_IDENT_SEG})*)"
_M7_UNIV_OPT = r"(?:\.\{[^}]*\})?"
_M7_MOD_WORD = r"(?:public|private|protected|noncomputable|unsafe|partial|local|scoped|meta|nonrec)"
_M7_MODS = rf"(?:{_M7_MOD_WORD}\s+)*"
_M7_MODS_ONLY_RE = re.compile(rf"^{_M7_MOD_WORD}(?:\s+{_M7_MOD_WORD})*$")
_M7_DECL_KW = (
    r"class\s+inductive|def|abbrev|theorem|lemma|structure|"
    r"coinductive|inductive|class|opaque|axiom|initialize"
)
_M7_DECL_RE = re.compile(
    rf"^(?P<mods>{_M7_MODS})"
    rf"(?P<kw>{_M7_DECL_KW})\s+"
    rf"(?P<name>{_M7_IDENT}){_M7_UNIV_OPT}"
)
_M7_DECL_KW_ONLY_RE = re.compile(rf"^(?P<mods>{_M7_MODS})(?P<kw>{_M7_DECL_KW})\s*$")
_M7_INST_HEAD_RE = re.compile(rf"^(?P<mods>{_M7_MODS})instance(?=\s|\(|$)")
_M7_IDENT_HEAD_RE = re.compile(rf"^(?P<name>{_M7_IDENT}){_M7_UNIV_OPT}")
_M7_NON_DECL_NAMES: frozenset[str] = frozenset({"where", ":=", "by", "|"})
_M7_NS_RE = re.compile(rf"^namespace\s+({_M7_IDENT})\s*$")
_M7_SEC_RE = re.compile(
    rf"^(?P<mods>(?:(?:public|private|meta|noncomputable)\s+)*)"
    rf"section(?:\s+(?P<name>{_M7_IDENT}))?\s*$"
)
_M7_MUT_RE = re.compile(
    r"^(?P<mods>(?:(?:public|private|meta|noncomputable)\s+)*)mutual\s*$"
)
_M7_END_RE = re.compile(rf"^end(?:\s+({_M7_IDENT}))?\s*$")
_M7_MOD_RE = re.compile(r"^module\s*$")
_M7_SCOPED_IN_PFX_RE = re.compile(
    r"^(?:(?:open|set_option|attribute|universe|variable|include|omit)\s+"
    r"|(?:local|scoped)\s+(?:attribute|notation|infix[lr]?|prefix|postfix|syntax|macro|elab|open|set_option)\b\s*)"
)
_M7_FIRST_CHARS = frozenset("@acdilmnopstuv")


def _split_m7_ident(raw: str) -> list[str]:
    """Split a Lean dotted identifier outside `«...»` and unquote guillemets per segment."""
    if "«" not in raw:
        return raw.split(".")
    segs: list[str] = []
    cur: list[str] = []
    i = 0
    n = len(raw)
    while i < n:
        ch = raw[i]
        if ch == "«":
            eg = raw.find("»", i + 1)
            if eg != -1:
                cur.append(raw[i + 1 : eg])
                i = eg + 1
                continue
        if ch == ".":
            segs.append("".join(cur))
            cur = []
            i += 1
            continue
        cur.append(ch)
        i += 1
    segs.append("".join(cur))
    return segs


def _normalize_m7_ident(raw: str) -> str:
    """Normalize a Lean identifier by unquoting guillemets per segment."""
    return ".".join(_split_m7_ident(raw)) if "«" in raw else raw


def _consume_attr_brackets(s: str, start: int, depth: int) -> tuple[int, int]:
    """Scan `[` / `]` in `s[start:]` skipping `«...»`; return `(new_depth, next_idx)`."""
    i = start
    n = len(s)
    while i < n:
        ch = s[i]
        if ch == "«":
            eg = s.find("»", i + 1)
            if eg == -1:
                return depth, n
            i = eg + 1
            continue
        if ch == "[":
            depth += 1
        elif ch == "]":
            depth -= 1
            if depth == 0:
                return 0, i + 1
        i += 1
    return depth, n


def _strip_cmd_prefixes(s: str) -> tuple[str, int, bool]:
    """Strip balanced `@[...]` attrs and `... in` prefixes; return `(rest, unclosed_attr_depth, stripped)`."""
    stripped = False
    while s:
        if s.startswith("@["):
            depth, nxt = _consume_attr_brackets(s, 1, 0)
            if depth > 0:
                return "", depth, True
            s = s[nxt:].lstrip()
            stripped = True
            continue
        m_in = _M7_SCOPED_IN_PFX_RE.match(s)
        if m_in:
            i = m_in.end()
            n = len(s)
            depth = 0
            found_after = -1
            is_local_syntax = s.startswith(("local ", "scoped "))
            while i < n:
                ch = s[i]
                if ch == "«":
                    eg = s.find("»", i + 1)
                    if eg == -1:
                        break
                    i = eg + 1
                    continue
                if ch in "([{⦃":
                    depth += 1
                elif ch in ")]}⦄":
                    if depth > 0:
                        depth -= 1
                elif depth == 0 and not is_local_syntax and ch == ":" and i + 1 < n and s[i + 1] == "=":
                    break
                elif (
                    depth == 0
                    and ch == "i"
                    and i + 1 < n
                    and s[i + 1] == "n"
                    and (i + 2 == n or s[i + 2].isspace())
                    and (i == 0 or s[i - 1].isspace() or s[i - 1] in ")]}⦄»")
                ):
                    found_after = i + 2
                    break
                i += 1
            if found_after != -1:
                s = s[found_after:].lstrip()
                stripped = True
                continue
        break
    return s, 0, stripped


def _consume_parens(s: str, start: int, depth: int) -> tuple[int, int]:
    """Scan `(` / `)` in `s[start:]` skipping `«...»`; return `(new_depth, next_idx)`."""
    i = start
    n = len(s)
    while i < n:
        ch = s[i]
        if ch == "«":
            eg = s.find("»", i + 1)
            if eg == -1:
                return depth, n
            i = eg + 1
            continue
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0:
                return 0, i + 1
        i += 1
    return depth, n


def _strip_instance_priority(rest: str) -> tuple[str, int]:
    """Strip an optional leading `(priority := ...)` clause; return `(rest, unclosed_paren_depth)`."""
    s = rest.lstrip()
    if not s.startswith("("):
        return s, 0
    if not re.match(r"^\(\s*priority\s*:=", s):
        return s, 0
    depth, nxt = _consume_parens(s, 0, 0)
    if depth > 0:
        return "", depth
    return s[nxt:].lstrip(), 0


def _classify_instance_head(raw_name: str, tail: str) -> str:
    """Classify `instance <raw_name> <tail>` as `'named'`, `'anon'`, or `'defer'`."""
    if raw_name in _M7_NON_DECL_NAMES:
        return "anon"
    if not tail:
        return "defer"
    if tail.startswith(":"):
        return "anon" if tail.startswith(":=") else "named"
    if tail.startswith(("where", ":=")) or tail[0] not in "({[⦃":
        return "anon"
    i = 0
    n = len(tail)
    saw_binder = False
    while i < n:
        while i < n and tail[i].isspace():
            i += 1
        if i >= n or tail[i] not in "({[⦃":
            break
        open_ch = tail[i]
        if open_ch in "{[⦃":
            saw_binder = True
        close_ch = {"(": ")", "{": "}", "[": "]", "⦃": "⦄"}[open_ch]
        depth = 0
        j = i
        closed = False
        while j < n:
            ch = tail[j]
            if ch == "«":
                eg = tail.find("»", j + 1)
                if eg == -1:
                    break
                j = eg + 1
                continue
            if ch == open_ch:
                depth += 1
            elif ch == close_ch:
                depth -= 1
                if depth == 0:
                    j += 1
                    closed = True
                    break
            elif open_ch == "(" and depth == 1 and ch == ":":
                if not (j + 1 < n and tail[j + 1] == "="):
                    saw_binder = True
            j += 1
        if not closed:
            return "named" if saw_binder else "defer"
        i = j
    after = tail[i:].lstrip()
    if after.startswith(":"):
        return "anon" if after.startswith(":=") else "named"
    if not after:
        return "named" if saw_binder else "defer"
    return "anon"


def _update_syntax_quote_depth(ln: str, q_depth: int) -> int:
    """Track unclosed Lean syntax quotations `` `( ... ) `` across lines (outside `«...»`)."""
    if q_depth == 0 and "`(" not in ln:
        return 0
    i = 0
    n = len(ln)
    while i < n:
        ch = ln[i]
        if ch == "«":
            eg = ln.find("»", i + 1)
            if eg == -1:
                break
            i = eg + 1
            continue
        if q_depth == 0:
            if ch == "`" and i + 1 < n and ln[i + 1] == "(":
                q_depth = 1
                i += 2
                continue
        else:
            if ch == "(":
                q_depth += 1
            elif ch == ")":
                q_depth -= 1
        i += 1
    return q_depth


def extract_public_fqns(src: str) -> list[tuple[str, int]]:
    """Extract `(fqn, line_no)` for all top-level/mutual public declarations in Lean source."""
    if "/-" not in src and '"' not in src and "--" not in src and "'" not in src and "«" not in src:
        clean = src
        states: list[tuple[int, bool]] | None = None
    else:
        clean, states, _, _ = scan_lean(
            src, keep_strings=False, track_states=True, preserve_guillemets=True
        )
    raw_lines = src.splitlines()
    lines = clean.splitlines()
    is_module = False
    for ln in lines:
        s = ln.strip()
        if not s:
            continue
        is_module = bool(_M7_MOD_RE.match(s))
        break
    # Scope stack entries: (kind, seg_parts, prev_in_pub_sec)
    stack: list[tuple[str, list[str], bool]] = []
    ns: list[str] = []
    in_pub_sec = not is_module
    in_mutual = 0
    in_attr_depth = 0
    pending_mods: list[str] = []
    pending_top_cmd = False
    pending_decl_kw: tuple[set[str], str] | None = None
    pending_inst: set[str] | None = None
    pending_inst_prio_depth = 0
    pending_inst_defer: tuple[set[str], str, int] | None = None
    q_depth = 0
    out: list[tuple[str, int]] = []
    n_raw = len(raw_lines)
    n_states = len(states) if states is not None else 0

    def _emit_fqn(raw_name: str, lno: int) -> None:
        name = _normalize_m7_ident(raw_name)
        if name.startswith("$"):
            return
        if name.startswith("_root_."):
            fqn = name[len("_root_.") :]
        elif ns:
            fqn = ".".join(ns) + "." + name
        else:
            fqn = name
        out.append((fqn, lno))

    def _is_visible(mods: set[str]) -> bool:
        return "private" not in mods and (not is_module or in_pub_sec or "public" in mods)

    for idx, clean_ln in enumerate(lines):
        line_q_depth = q_depth
        q_depth = _update_syntax_quote_depth(clean_ln, q_depth)
        if not clean_ln:
            continue
        s = clean_ln.strip()
        if not s:
            continue
        lno = idx + 1
        if in_attr_depth > 0:
            in_attr_depth, nxt = _consume_attr_brackets(s, 0, in_attr_depth)
            if in_attr_depth > 0:
                continue
            s = s[nxt:].lstrip()
            if not s:
                pending_top_cmd = True
                continue
            # Remainder of line after closing multiline `@[...]` is treated as top-level.
            is_col0 = True
        else:
            is_col0 = clean_ln[0] not in " \t"
            if not is_col0:
                raw_orig = raw_lines[idx] if idx < n_raw else ""
                if (raw_orig and raw_orig[0] not in " \t") or (
                    states is not None and idx < n_states and states[idx][0] > 0
                ):
                    is_col0 = True

        if pending_inst_defer is not None:
            d_mods, d_name, d_lno = pending_inst_defer
            pending_inst_defer = None
            cls = _classify_instance_head(d_name, s)
            if cls == "named":
                if _is_visible(d_mods):
                    _emit_fqn(d_name, d_lno)
                continue
            if cls == "defer" and s[0] in "({[⦃":
                pending_inst_defer = (d_mods, d_name, d_lno)
                continue
            if not is_col0:
                continue

        if pending_inst is not None:
            saved_mods = pending_inst
            if pending_inst_prio_depth > 0:
                pending_inst_prio_depth, nxt = _consume_parens(s, 0, pending_inst_prio_depth)
                if pending_inst_prio_depth > 0:
                    continue
                inst_rest = s[nxt:].lstrip()
                if not inst_rest:
                    continue
            else:
                inst_rest, prio_d = _strip_instance_priority(s)
                if prio_d > 0:
                    pending_inst_prio_depth = prio_d
                    continue
                if not inst_rest:
                    continue
            pending_inst = None
            m_ih = _M7_IDENT_HEAD_RE.match(inst_rest)
            if m_ih:
                raw_name = m_ih.group("name")
                tail = inst_rest[m_ih.end() :].lstrip()
                cls = _classify_instance_head(raw_name, tail)
                if cls == "named":
                    if _is_visible(saved_mods):
                        _emit_fqn(raw_name, lno)
                    continue
                if cls == "defer":
                    pending_inst_defer = (saved_mods, raw_name, lno)
                    continue
            if not is_col0:
                continue

        if pending_decl_kw is not None:
            saved_mods, saved_kw = pending_decl_kw
            pending_decl_kw = None
            pending_top_cmd = False
            m_ih = _M7_IDENT_HEAD_RE.match(s)
            if m_ih:
                raw_name = m_ih.group("name")
                tail = s[m_ih.end() :].lstrip()
                if raw_name not in _M7_NON_DECL_NAMES:
                    if saved_kw == "initialize" and (
                        raw_name == "do" or not tail.startswith((":", "←"))
                    ):
                        continue
                    if _is_visible(saved_mods):
                        _emit_fqn(raw_name, lno)
                    continue
            if not is_col0:
                continue

        # `end` (including indented `end` or `/- doc -/ end`) closes scopes unconditionally.
        if line_q_depth == 0 and (s == "end" or s.startswith("end ")):
            m_end = _M7_END_RE.match(s)
            if m_end:
                pending_mods.clear()
                pending_top_cmd = False
                raw_ename = m_end.group(1)
                if stack:
                    if raw_ename is None:
                        kind, parts, prev_pub = stack.pop()
                        if kind == "ns":
                            del ns[-len(parts) :]
                        elif kind == "mut":
                            in_mutual = max(0, in_mutual - 1)
                        in_pub_sec = prev_pub
                    else:
                        eparts = _split_m7_ident(raw_ename)
                        while stack:
                            kind, parts, prev_pub = stack.pop()
                            if kind == "mut":
                                in_mutual = max(0, in_mutual - 1)
                                in_pub_sec = prev_pub
                                continue
                            if kind == "sec":
                                if not parts:
                                    in_pub_sec = prev_pub
                                    continue
                                if parts == eparts:
                                    in_pub_sec = prev_pub
                                    break
                                if len(parts) > len(eparts) and parts[-len(eparts) :] == eparts:
                                    rem = parts[: -len(eparts)]
                                    stack.append(("sec", rem, prev_pub))
                                    break
                                if len(eparts) > len(parts) and eparts[-len(parts) :] == parts:
                                    eparts = eparts[: -len(parts)]
                                    in_pub_sec = prev_pub
                                    continue
                                in_pub_sec = prev_pub
                                continue
                            del ns[-len(parts) :]
                            in_pub_sec = prev_pub
                            if parts == eparts:
                                break
                            if len(parts) > len(eparts) and parts[-len(eparts) :] == eparts:
                                rem = parts[: -len(eparts)]
                                stack.append(("ns", rem, prev_pub))
                                ns.extend(rem)
                                break
                            if len(eparts) > len(parts) and eparts[-len(parts) :] == parts:
                                eparts = eparts[: -len(parts)]
                                continue
                            break
                continue
        if line_q_depth > 0:
            continue
        if not is_col0 and in_mutual == 0 and not stack and not pending_top_cmd and not pending_mods:
            continue
        if s[0] not in _M7_FIRST_CHARS:
            pending_mods.clear()
            pending_top_cmd = False
            continue
        cmd, unclosed_attr, stripped_pfx = _strip_cmd_prefixes(s) if s[0] in "@ailosuv" else (s, 0, False)
        if unclosed_attr > 0:
            in_attr_depth = unclosed_attr
            continue
        if not cmd:
            # Pure `@[...]` attr or `open ... in` line preserves preceding modifiers & allows indented decl.
            if stripped_pfx:
                pending_top_cmd = True
            continue
        if _M7_MODS_ONLY_RE.match(cmd):
            pending_mods.extend(cmd.split())
            pending_top_cmd = True
            continue
        carry_mods = pending_mods
        pending_mods = []
        was_top_cont = pending_top_cmd
        pending_top_cmd = False
        if is_col0 or stack or was_top_cont:
            if cmd.startswith("namespace "):
                m_ns = _M7_NS_RE.match(cmd)
                if m_ns:
                    parts = _split_m7_ident(m_ns.group(1))
                    stack.append(("ns", parts, in_pub_sec))
                    ns.extend(parts)
                    continue
            if "section" in cmd:
                m_sec = _M7_SEC_RE.match(cmd)
                if m_sec:
                    mods = set(carry_mods) | set(m_sec.group("mods").split())
                    if "private" in mods:
                        new_pub = False
                    elif "public" in mods:
                        new_pub = True
                    else:
                        new_pub = in_pub_sec
                    raw_sname = m_sec.group("name")
                    sparts = _split_m7_ident(raw_sname) if raw_sname else []
                    stack.append(("sec", sparts, in_pub_sec))
                    in_pub_sec = new_pub
                    continue
            if "mutual" in cmd:
                m_mut = _M7_MUT_RE.match(cmd)
                if m_mut:
                    mods = set(carry_mods) | set(m_mut.group("mods").split())
                    if "private" in mods:
                        new_pub = False
                    elif "public" in mods:
                        new_pub = True
                    else:
                        new_pub = in_pub_sec
                    stack.append(("mut", [], in_pub_sec))
                    in_pub_sec = new_pub
                    in_mutual += 1
                    continue
        m_inst = _M7_INST_HEAD_RE.match(cmd)
        if m_inst:
            mods = set(carry_mods) | set(m_inst.group("mods").split())
            rest_inst, prio_d = _strip_instance_priority(cmd[m_inst.end() :])
            if prio_d > 0:
                pending_inst = mods
                pending_inst_prio_depth = prio_d
                continue
            if not rest_inst:
                pending_inst = mods
                continue
            if not _is_visible(mods):
                continue
            m_ih = _M7_IDENT_HEAD_RE.match(rest_inst)
            if not m_ih:
                continue
            raw_name = m_ih.group("name")
            tail = rest_inst[m_ih.end() :].lstrip()
            cls = _classify_instance_head(raw_name, tail)
            if cls == "named":
                _emit_fqn(raw_name, lno)
            elif cls == "defer":
                pending_inst_defer = (mods, raw_name, lno)
            continue
        m_d = _M7_DECL_RE.match(cmd)
        if not m_d:
            m_kw = _M7_DECL_KW_ONLY_RE.match(cmd)
            if m_kw:
                mods = set(carry_mods) | set(m_kw.group("mods").split())
                kw_norm = " ".join(m_kw.group("kw").split())
                pending_decl_kw = (mods, kw_norm)
            continue
        mods = set(carry_mods) | set(m_d.group("mods").split())
        if not _is_visible(mods):
            continue
        raw_name = m_d.group("name")
        if m_d.group("kw") == "initialize":
            tail = cmd[m_d.end() :].lstrip()
            if raw_name == "do" or not tail.startswith((":", "←")):
                continue
        _emit_fqn(raw_name, lno)
    return out


def _extract_public_fqns_file(item: tuple[str, str]) -> tuple[str, list[tuple[str, int]]]:
    abs_path, rel = item
    try:
        src = Path(abs_path).read_text(encoding="utf-8", errors="ignore")
    except OSError:
        return rel, []
    return rel, extract_public_fqns(src)


def check_m7_hub_fqn_collisions(
    root: Path,
    all_files: list[str],
    cache: dict[str, list[ImportStmt]],
    *,
    mod_by_rel: Mapping[str, str] | None = None,
    allowlist: AbstractSet[str] | None = None,
) -> tuple[list[str], list[Violation]]:
    """M7: Ban cross-file public FQN collisions within any hub's `public import` closure."""
    pfx = root_prefix(root)
    eff_allow = M7_FQN_COLLISION_ALLOWLIST if allowlist is None else allowlist

    rel_by_mod: dict[str, str] = {}
    for rel in all_files:
        mod = (
            mod_by_rel[rel]
            if (mod_by_rel is not None and rel in mod_by_rel)
            else rel_path_to_mod(rel)
        )
        rel_by_mod[mod] = rel
    for hub in sorted(BARRELS):
        if hub not in rel_by_mod:
            hrel = hub.replace(".", "/") + ".lean"
            if os.path.isfile(pfx + hrel):
                rel_by_mod[hub] = hrel

    present_hubs = [hub for hub in sorted(BARRELS) if hub in rel_by_mod]
    if not present_hubs:
        return [], []

    pub_imps: dict[str, list[str]] = {}
    for mod, rel in rel_by_mod.items():
        imps = load_imports(pfx + rel, cache)
        pub_imps[mod] = [imp.module for imp in imps if imp.is_public]

    hub_closures: dict[str, set[str]] = {}
    all_hub_mods: set[str] = set()
    for hub in present_hubs:
        vis: set[str] = {hub}
        q: collections.deque[str] = collections.deque([hub])
        while q:
            cur = q.popleft()
            for nxt in pub_imps.get(cur, ()):
                if nxt in rel_by_mod and nxt not in vis:
                    vis.add(nxt)
                    q.append(nxt)
        hub_closures[hub] = vis
        all_hub_mods |= vis

    work = [(pfx + rel_by_mod[m], rel_by_mod[m]) for m in sorted(all_hub_mods)]
    fqns_by_rel = dict(_map_fork_or_inline(_extract_public_fqns_file, work, chunksize=64))

    collisions: dict[tuple[str, str, int, str, int], list[str]] = collections.defaultdict(list)
    seen_allow: set[str] = set()
    for hub, mods in sorted(hub_closures.items()):
        owner: dict[str, tuple[str, int]] = {}
        for mod in sorted(mods):
            rel = rel_by_mod[mod]
            for fqn, lno in fqns_by_rel.get(rel, ()):
                prev = owner.get(fqn)
                if prev is None:
                    owner[fqn] = (mod, lno)
                elif prev[0] != mod:
                    if fqn in eff_allow:
                        seen_allow.add(fqn)
                        continue
                    (m1, l1), (m2, l2) = sorted([(prev[0], prev[1]), (mod, lno)])
                    key = (fqn, rel_by_mod[m1], l1, rel_by_mod[m2], l2)
                    collisions[key].append(hub)

    violations: list[Violation] = []
    for (fqn, rel1, l1, rel2, l2), hubs in sorted(collisions.items()):
        hubs_s = ", ".join(hubs[:4]) + (f", +{len(hubs) - 4} more" if len(hubs) > 4 else "")
        violations.append(
            Violation(
                leak_id="M7",
                file=rel1,
                line=l1,
                module=fqn,
                kind="m7-hub-fqn-collision",
                detail=(
                    f"duplicate public FQN `{fqn}` also exported by `{rel2}:{l2}` "
                    f"(shared hub(s): {hubs_s})"
                ),
            )
        )
    if allowlist is None and len(present_hubs) == len(BARRELS):
        for stale in sorted(eff_allow - seen_allow):
            violations.append(
                Violation(
                    leak_id="M7",
                    file="scripts/firewall/allowlists.py",
                    line=1,
                    module=stale,
                    kind="m7-stale-allowlist",
                    detail=f"stale M7_FQN_COLLISION_ALLOWLIST entry `{stale}` (no longer collides; remove it)",
                )
            )
    return sorted(rel_by_mod[m] for m in all_hub_mods), violations


def _reverse_bfs_reach(
    targets: AbstractSet[str],
    rev_adj: Mapping[str, list[str]],
) -> dict[str, tuple[int, str | None, str]]:
    """Compute shortest `(hops, next_hop, sink)` from each module reaching `targets`."""
    dist: dict[str, tuple[int, str | None, str]] = {
        t: (0, None, t) for t in sorted(targets)
    }
    queue: collections.deque[str] = collections.deque(sorted(targets))
    while queue:
        cur = queue.popleft()
        hops, _, sink = dist[cur]
        for caller in rev_adj.get(cur, ()):
            if caller not in dist:
                dist[caller] = (hops + 1, cur, sink)
                queue.append(caller)
    return dist


def _shortest_chain_from_imps(
    imps: list[ImportStmt],
    dist: Mapping[str, tuple[int, str | None, str]],
) -> tuple[ImportStmt, str, list[str]] | None:
    """Return `(first_imp, sink, chain)` minimizing hop count to `dist`, breaking ties by line."""
    best: tuple[int, int, ImportStmt, str] | None = None
    for imp in imps:
        hit = dist.get(imp.module)
        if hit is None:
            continue
        cand = (hit[0], imp.line, imp, hit[2])
        if best is None or (cand[0], cand[1]) < (best[0], best[1]):
            best = cand
    if best is None:
        return None
    _, _, first_imp, sink = best
    chain: list[str] = [first_imp.module]
    nxt = dist[first_imp.module][1]
    while nxt is not None:
        chain.append(nxt)
        nxt = dist[nxt][1]
    return first_imp, sink, chain


def check_h1_hints_firewall(
    root: Path,
    all_files: list[str],
    cache: dict[str, list[ImportStmt]],
    *,
    scoped_files: list[str] | None = None,
    gf_claims: AbstractSet[str] | None = None,
    mod_by_rel: Mapping[str, str] | None = None,
) -> tuple[list[str], list[Violation]]:
    """H1: Ban `{Build/*, Vibesat/Link/*, MainCert*, Claims/*}` transitive paths to Live/Spill."""
    pfx = root_prefix(root)
    eff_gf = H1_CLAIMS_GF if gf_claims is None else gf_claims
    graph_files = (
        all_files
        if scoped_files is None
        else sorted(set(all_files) | set(_discover_modsys_files(root, ("LeanQbe",))))
    )
    scoped = sorted(
        rel
        for rel in (all_files if scoped_files is None else scoped_files)
        if H1_SCOPE_RE.match(rel)
    )
    rev_adj: dict[str, list[str]] = collections.defaultdict(list)
    imps_by_rel: dict[str, list[ImportStmt]] = {}
    for rel in graph_files:
        mod = mod_by_rel[rel] if (mod_by_rel is not None and rel in mod_by_rel) else rel_path_to_mod(rel)
        imps = load_imports(pfx + rel, cache)
        imps_by_rel[rel] = imps
        for imp in imps:
            rev_adj[imp.module].append(mod)

    core_dist = _reverse_bfs_reach(H1_CORE_FORBIDDEN_MODS, rev_adj)
    bridge_dist = _reverse_bfs_reach(H1_BRIDGE_FORBIDDEN_MODS, rev_adj)
    violations: list[Violation] = []
    for rel in scoped:
        if rel in eff_gf:
            continue
        imps = imps_by_rel.get(rel)
        if imps is None:
            imps = load_imports(pfx + rel, cache)
        hit = _shortest_chain_from_imps(imps, core_dist) or _shortest_chain_from_imps(
            imps, bridge_dist
        )
        if hit is None:
            continue
        first_imp, sink, chain = hit
        violations.append(
            Violation(
                leak_id="H1",
                file=rel,
                line=first_imp.line,
                module=sink,
                kind="h1-hints-firewall-leak",
                detail=(
                    f"transitive path to `{sink}` (via `{' -> '.join(chain)}`; "
                    "keep live hints behind `MainHints`)"
                ),
            )
        )
    return scoped, violations


RB64_A7_BRIDGE_ALLOWLIST: frozenset[str] = frozenset(
    {
        "LeanQbe/T/FastInterp/RB64/ToFI.lean",
        "LeanQbe/T/FastInterp/RB64/VM.lean",
        "LeanQbe/T/FastInterp/RB64/E2ELemmas.lean",
        "LeanQbe/T/FastInterp/RB64/KernelParityLemmas.lean",
    }
)
RB64_A7_FORBIDDEN_MOD_RE = re.compile(
    r"^LeanQbe\.T\.FastInterp\.(?:Instr|CallBank|Fuse.*|Pack64.*)$"
)


def check_rb64_a7_firewall(
    root: Path,
    all_files: list[str],
    cache: dict[str, list[ImportStmt]],
    *,
    bridge_allowlist: AbstractSet[str] | None = None,
) -> tuple[list[str], list[Violation]]:
    """A7: Ban `FastInterp.{Instr,CallBank,Fuse*,Pack64*}` imports in `RB64/*.lean` outside bridges."""
    pfx = root_prefix(root)
    eff_allowlist = RB64_A7_BRIDGE_ALLOWLIST if bridge_allowlist is None else bridge_allowlist
    scoped = sorted(
        rel
        for rel in all_files
        if rel.startswith("LeanQbe/T/FastInterp/RB64/") and rel.endswith(".lean")
    )
    violations: list[Violation] = []
    for rel in scoped:
        if rel in eff_allowlist:
            continue
        for imp in load_imports(pfx + rel, cache):
            if RB64_A7_FORBIDDEN_MOD_RE.match(imp.module):
                violations.append(
                    Violation(
                        leak_id="A7",
                        file=rel,
                        line=imp.line,
                        module=imp.module,
                        kind="rb64-a7-leak",
                        detail=(
                            f"forbidden FastInterp import `{imp.module}` in A7-clean RB64 module "
                            "(keep `FastInterp.{Instr,CallBank,Fuse*,Pack64*}` behind bridge allowlist)"
                        ),
                    )
                )
    return scoped, violations
