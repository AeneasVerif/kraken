#!/usr/bin/env python3
"""Verify LeanQbe-README.md links, live counts, denylist, manifest claims, and Claims/ hygiene.

Modes:
  --fast              Fast (<0.5s) preflight checks:
                        1. Relative markdown link resolution in README
                        2. Live count tags <!-- count:<id> -->N<!-- /count --> vs manifest globs
                        3. Unlanded premature-claim denylist above WIP section
                        4. Manifest claim files, theorem signatures, arbitrary_host, ModuleOk
                        5. LeanQbe/Claims/**/*.lean hygiene (<=400 lines, 0 sorry/axiom/unsafe, ISA isolation)
  --verify-headlines  Verify every std3 manifest theorem with headlines_file exists in headlines.d/**/*.txt.

If neither --fast nor --verify-headlines is passed, runs both.
"""

from __future__ import annotations

import argparse
import json
import os
import posixpath
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

_SCRIPTS_DIR = Path(__file__).resolve().parent
if str(_SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPTS_DIR))

from lean_imports import (  # noqa: E402
    ANY_IMPORT_ALL_RE,
    AXIOM_DECL_RE,
    BANNED_ATTR_RE,
    BANNED_TOKEN_RE,
    expand_braces as _expand_braces,
    parse_imports_text,
    strip_lean_code as strip_lean_comments_and_strings,
    strip_lean_code_checked as strip_lean_comments_and_strings_checked,
)


MANIFEST_REL_PATH = Path("docs/claims_manifest.json")
CLAIMS_META_REL_PATH = Path("docs/claims_meta.json")
CLAIMS_DIR_REL_PATH = Path("docs/claims.d")
CLAIMS_MAX_LINES = 400

_LINK_RE = re.compile(r"!?\[[^\]]*\]\(([^)\n]+)\)")
_COUNT_TAG_RE = re.compile(
    r"<!--\s*count:([A-Za-z0-9_.-]+)\s*-->\s*([0-9]+)\s*<!--\s*/count(?::[A-Za-z0-9_.-]+)?\s*-->"
)
_WIP_HEADING_RE = re.compile(
    r"^\s*#{1,6}\s+(?:work\s+in\s+progress|active\s+workstreams)\b", re.IGNORECASE
)
_IN_PROGRESS_SENTENCE_RE = re.compile(
    r"\b(?:is|are)\s+(?:currently\s+)?(?:in\s+progress|work\s+in\s+progress|wip|unlanded|"
    r"not\s+yet\s+(?:landed|proved|verified|completed?))\b",
    re.IGNORECASE,
)
_POSITIVE_CLAIM_RE = re.compile(
    r"\b(?:proved|proven|verified|landed|established|discharged|completed)\b",
    re.IGNORECASE,
)
_CLAIMS_EXTRA_FORBIDDEN_RE = re.compile(
    r"\b(?:unsafe|opaque|partial|macro|macro_rules|elab|elab_rules)\b"
)
_BARE_PRINT_AXIOMS_ALLOWLIST: frozenset[str] = frozenset()
_KEY_DEFINITIONS_RE = re.compile(r"\bsection\s+KeyDefinitions\b")
_ANY_PRINT_AXIOMS_RE = re.compile(r"#print\s+axioms\b")
_GUARDED_PRINT_AXIOMS_RE = re.compile(
    r"#guard_msgs(?:\s*\([^)]*\))?\s+in\s+#print\s+axioms\b"
)
_VALID_CLAIM_LEVELS = frozenset({"QBE", "Assembly"})
_VALID_CLAIM_ARCHES = frozenset({"core", "x64", "arm64"})
_VALID_CLAIM_AXIOMS = frozenset({"std3", "attest_obs"})
_VALID_CLAIM_STATUSES = frozenset(
    {"landed", "parametric", "compilation_only", "metatheory_only", "ir_conditional"}
)
_TIER0_CLAIM_ROOT_NAMESPACES = frozenset(
    {
        "LeanQbe",
        "LeanQbeAmd64",
        "LeanQbeArm64",
        "LeanQbeBootstrap0",
        "LeanQbeBedrock2",
        "LeanQbeXed",
        "LeanQbeTest",
        "LeanQbeBootstrap0Test",
        "Claims",
        "Kraken",
        "KrakenAArch64",
        "KrakenRunnerX64",
        "KrakenRunnerAArch64",
        "Main",
        "MainArm64",
        "Att2Intel",
        "Bedrock2C",
        "scripts",
    }
)
_CORE_LEAN_ROOT_NAMESPACES = frozenset({"Init", "Std", "Lean"})
_TIER1_CLAIM_PKG_PREFIXES: tuple[str, ...] = (
    "native/",
    "attest/",
    "bv_decide_qbe/",
    "tier1/",
)
_TIER1_CLAIM_SRC_SUBDIRS: tuple[str, ...] = (
    "Test/",
    "field/",
    "Examples/PolyDenote/",
    "Examples/WasmSfiLz4/",
    "Bench/GrindCheckers/",
    "Bench/GrindCheckers/field/",
)
_IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_.']*")
_THEOREM_DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(public|protected|private)\s+)?theorem\s+([^\s:(\[{⟨]+)"
)
_SCOPE_CMD_RE = re.compile(r"^(namespace|section|end)(?:\s+([^\s]+))?\b")
_VARIABLE_CMD_RE = re.compile(r"^variable\b(.*)$")
_REPO_LEAN_REF_RE = re.compile(
    r"(?<![A-Za-z0-9_/.])"
    r"((?:\.\./)?(?:LeanQbe|LeanQbeTest|tier1|bv_decide_qbe|attest|native|examples|Kraken|Claims)/"
    r"[A-Za-z0-9_./{},-]+?\.lean)"
    r"(?![A-Za-z0-9_/])"
)
_FORBIDDEN_DOC_TERMS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("Axion", re.compile(r"\bAxion\b", re.IGNORECASE)),
    ("Bare-Metal", re.compile(r"\bBare-?Metal\b", re.IGNORECASE)),
    ("Baochip", re.compile(r"\bBaochip\b", re.IGNORECASE)),
    ("TSMC", re.compile(r"\bTSMC\b", re.IGNORECASE)),
    ("sky130", re.compile(r"\bsky130\b", re.IGNORECASE)),
    ("AsmAndJit", re.compile(r"\bAsmAndJit\b")),
)
_DUAL_STACK_RE = re.compile(
    r"`?([0-9][0-9,]*)\s*B`?\s*/\s*`?([0-9][0-9,]*)\s*B`?(?:\s+host)?\s+stack"
)
_SINGLE_STACK_RE = re.compile(r"`?([0-9][0-9,]*)\s*B`?\s+stack")
_EXACT_SINGLE_STACK_RE = re.compile(
    r"(`?[≤<≥>]?\s*`?)([0-9][0-9,]*)\s*B`?(?:\s+host)?\s+stack"
)
_CLAIMS_BOUND_THEOREM_RE = re.compile(
    r"theorem\s+(\S*(?:entry_bound|bound_eq)\S*)\s*:[^:=]*?=\s*(\d+)", re.S
)


def _strip_inline_code(line: str) -> str:
    """Replace markdown inline backtick spans with spaces so code examples are ignored cleanly."""
    out: list[str] = []
    i = 0
    n = len(line)
    while i < n:
        if line[i] == "`":
            tick_len = 1
            while i + tick_len < n and line[i + tick_len] == "`":
                tick_len += 1
            closer = "`" * tick_len
            end = line.find(closer, i + tick_len)
            if end != -1:
                out.append(" " * (end + tick_len - i))
                i = end + tick_len
                continue
        out.append(line[i])
        i += 1
    return "".join(out)


def _iter_readme_lines_outside_fences(text: str) -> list[tuple[int, str]]:
    """Return 1-based (lineno, line) pairs outside fenced markdown code blocks."""
    result: list[tuple[int, str]] = []
    in_fence = False
    fence_char = ""
    fence_len = 0
    for lineno, line in enumerate(text.splitlines(), 1):
        stripped = line.lstrip()
        m = re.match(r"^(`{3,}|~{3,})", stripped)
        if m:
            marker = m.group(1)
            if not in_fence:
                in_fence = True
                fence_char = marker[0]
                fence_len = len(marker)
            elif marker[0] == fence_char and len(marker) >= fence_len:
                in_fence = False
            continue
        if not in_fence:
            result.append((lineno, line))
    return result


def check_readme_links(root: Path, readme_path: Path, readme_text: str) -> list[str]:
    """Check 1: Verify relative markdown links resolve on HEAD and reject `file://` URIs."""
    errors: list[str] = []
    rel_doc = readme_path.relative_to(root)
    for lineno, line in _iter_readme_lines_outside_fences(readme_text):
        cleaned = _strip_inline_code(line)
        seen_file_uri = False
        for m in _LINK_RE.finditer(cleaned):
            raw_target = m.group(1).strip()
            if not raw_target:
                continue
            if raw_target.startswith("<") and ">" in raw_target:
                raw_target = raw_target[1 : raw_target.index(">")].strip()
            else:
                # Strip optional markdown link title: path "title" or path 'title'
                raw_target = raw_target.split()[0]
            if not raw_target:
                continue
            lower = raw_target.lower()
            if lower.startswith("file://"):
                errors.append(
                    f"{rel_doc}:{lineno}: forbidden local file:// URI '{raw_target}'"
                )
                seen_file_uri = True
                continue
            if (
                lower.startswith("http://")
                or lower.startswith("https://")
                or lower.startswith("mailto:")
                or raw_target.startswith("#")
            ):
                continue
            rel_part = raw_target.split("#", 1)[0].split("?", 1)[0]
            if not rel_part:
                continue
            target = (readme_path.parent / rel_part).resolve()
            try:
                target.relative_to(root.resolve())
            except ValueError:
                errors.append(
                    f"{rel_doc}:{lineno}: relative link escapes repo root: {raw_target}"
                )
                continue
            if not target.exists():
                errors.append(
                    f"{rel_doc}:{lineno}: broken relative link '{raw_target}' "
                    f"(missing {rel_part})"
                )
        if not seen_file_uri and re.search(r"file://", cleaned, re.IGNORECASE):
            errors.append(f"{rel_doc}:{lineno}: forbidden local file:// URI")
    return errors


def compute_glob_count(root: Path, pattern: str) -> int:
    """Count unique existing regular files matched by a manifest glob pattern."""
    matched: set[Path] = set()
    for subpat in _expand_braces(pattern):
        for hit in root.glob(subpat):
            if hit.is_file():
                matched.add(hit.resolve())
    return len(matched)


def check_live_counts(
    root: Path, readme_path: Path, readme_text: str, counts_cfg: dict[str, str]
) -> list[str]:
    """Check 2: Verify any <!-- count:<id> -->N<!-- /count --> tags match live glob counts."""
    errors: list[str] = []
    rel_readme = readme_path.relative_to(root)
    cache: dict[str, int] = {}
    for lineno, line in _iter_readme_lines_outside_fences(readme_text):
        for m in _COUNT_TAG_RE.finditer(line):
            cid = m.group(1)
            declared = int(m.group(2))
            if cid not in counts_cfg:
                errors.append(f"{rel_readme}:{lineno}: unknown count tag id '{cid}'")
                continue
            if cid not in cache:
                cache[cid] = compute_glob_count(root, counts_cfg[cid])
            actual = cache[cid]
            if declared != actual:
                errors.append(
                    f"{rel_readme}:{lineno}: stale count tag '{cid}': README says {declared}, "
                    f"live glob '{counts_cfg[cid]}' matched {actual}"
                )
    return errors


_CLAIMS_HEADLINES_DEFAULTS: tuple[tuple[str, str], ...] = (
    ("LeanQbe/Claims/Core/", "scripts/headlines.d/claims/core/"),
    ("LeanQbe/Claims/X64/", "scripts/headlines.d/claims/x64/"),
    ("LeanQbe/Claims/Arm64/", "scripts/headlines.d/claims/arm64/"),
)

_LEGACY_CLAIMS_HEADLINES_FILES: dict[str, str] = {
    "LeanQbe/Claims/Core/": "scripts/headlines.d/claims_core.txt",
    "LeanQbe/Claims/X64/": "scripts/headlines.d/claims_x64.txt",
    "LeanQbe/Claims/Arm64/": "scripts/headlines.d/claims_arm64.txt",
}


def _normalize_rel_lean_path(rel_file: str) -> str | None:
    """Normalize a repo-relative `.lean` path; return None if empty, absolute, or escaping."""
    if not isinstance(rel_file, str):
        return None
    s = rel_file.strip().replace("\\", "/")
    if not s or s.startswith("/"):
        return None
    norm = posixpath.normpath(s)
    if norm in ("", ".", "..") or norm.startswith("../"):
        return None
    return norm


def derive_module_from_file(rel_file: str) -> str:
    """Derive Lean module name from a repo-relative `.lean` path."""
    norm = _normalize_rel_lean_path(rel_file)
    if norm is not None and norm.endswith(".lean"):
        return norm[:-5].replace("/", ".")
    return ""


def _is_tier0_single_mod(mod: str) -> bool:
    """Return True if a single module string belongs to a Tier-0 namespace."""
    if not isinstance(mod, str):
        return False
    s = mod.strip().lstrip(".")
    if not s:
        return False
    root_ns = s.split(".", 1)[0].strip("«»")
    return (
        root_ns in _TIER0_CLAIM_ROOT_NAMESPACES
        or root_ns.startswith("LeanQbeClaims")
        or root_ns.startswith("Main")
    )


def _is_core_or_tier0_mod(mod: str) -> bool:
    if not mod:
        return True
    if _is_tier0_single_mod(mod):
        return True
    root_ns = mod.split(".", 1)[0].strip("«»")
    return root_ns in _CORE_LEAN_ROOT_NAMESPACES


def is_tier0_claim_module(mod: str, rel_file: str = "") -> bool:
    """Return True if either `mod` or `rel_file` belongs to a Tier-0 namespace."""
    mod_s = mod if isinstance(mod, str) else ""
    file_mod = derive_module_from_file(rel_file) if isinstance(rel_file, str) else ""
    return _is_tier0_single_mod(mod_s) or _is_tier0_single_mod(file_mod)


def valid_modules_for_claim_file(rel_file: str) -> tuple[str, ...]:
    """Return valid canonical Lean module name(s) corresponding to repo-relative `rel_file`."""
    norm = _normalize_rel_lean_path(rel_file)
    if norm is None or not norm.endswith(".lean"):
        return ()
    direct = derive_module_from_file(norm)
    if not direct:
        return ()
    if _is_tier0_single_mod(direct):
        return (direct,)
    out: list[str] = [direct]

    def _add_sub(sub_path: str) -> None:
        cand = derive_module_from_file(sub_path)
        if cand and not _is_core_or_tier0_mod(cand) and cand not in out:
            out.append(cand)

    for pfx in _TIER1_CLAIM_PKG_PREFIXES:
        if norm.startswith(pfx):
            sub = norm[len(pfx) :]
            _add_sub(sub)
            for sd in _TIER1_CLAIM_SRC_SUBDIRS:
                if sub.startswith(sd):
                    _add_sub(sub[len(sd) :])
            return tuple(out)
    if norm.startswith("examples/"):
        parts = norm.split("/")
        if len(parts) >= 3:
            _add_sub("/".join(parts[2:]))
            if parts[1] == "_common" and len(parts) >= 5 and parts[2] == "host":
                _add_sub("/".join(parts[4:]))
    return tuple(out)


def _check_claim_file_module_agreement(
    cid: str, raw_file: Any, raw_mod: Any
) -> list[str]:
    """Verify `file` and `module` types and exact module-to-path agreement."""
    errs: list[str] = []
    if not isinstance(raw_file, str) or not raw_file.strip():
        return errs
    if raw_mod is not None and not isinstance(raw_mod, str):
        errs.append(f"claim '{cid}': 'module' must be a string, got {raw_mod!r}")
        return errs
    valid_mods = valid_modules_for_claim_file(raw_file)
    if not valid_mods:
        errs.append(
            f"claim '{cid}': invalid 'file' path {raw_file!r} "
            "(expected repo-relative '.lean' path)"
        )
        return errs
    mod_str = (raw_mod or "").strip()
    if mod_str and mod_str not in valid_mods:
        exp = (
            f"'{valid_mods[0]}'"
            if len(valid_mods) == 1
            else ", ".join(f"'{m}'" for m in valid_mods)
        )
        errs.append(
            f"claim '{cid}': module '{mod_str}' does not match file '{raw_file}' "
            f"(expected {exp})"
        )
    return errs


def default_headlines_file_for_path(rel_file: str) -> str:
    """Return the per-module default headlines file for a `LeanQbe/Claims/{Core,X64,Arm64}/` path, or ''."""
    for prefix, hdir_prefix in _CLAIMS_HEADLINES_DEFAULTS:
        if rel_file.startswith(prefix) and rel_file.endswith(".lean"):
            sub = rel_file[len(prefix) : -len(".lean")]
            return f"{hdir_prefix}{sub}.txt"
    return ""


def resolve_claim_defaults(claim: dict[str, Any]) -> dict[str, Any]:
    """Return a copy of `claim` with schema defaults applied (module, axioms, forbid_hypotheses, headlines_file)."""
    out = dict(claim)
    raw_file = out.get("file", "")
    rel_file = raw_file if isinstance(raw_file, str) else ""
    if "module" not in out or out.get("module") == "":
        if rel_file:
            out["module"] = derive_module_from_file(rel_file)
    if "axioms" not in out:
        out["axioms"] = "std3"
    if "forbid_hypotheses" not in out:
        out["forbid_hypotheses"] = ["ModuleOk"]
    if "headlines_file" not in out:
        out["headlines_file"] = default_headlines_file_for_path(rel_file)
    return out


def compact_claim(claim: dict[str, Any]) -> dict[str, Any]:
    """Strip redundant default fields and `module.` theorem prefixes from a claim dict."""
    resolved = resolve_claim_defaults(claim)
    out = dict(claim)
    rel_file = resolved.get("file", "")
    mod = resolved.get("module", "")
    if rel_file and out.get("module") == derive_module_from_file(rel_file):
        out.pop("module", None)
    if out.get("axioms") == "std3":
        out.pop("axioms", None)
    if out.get("forbid_hypotheses") == ["ModuleOk"]:
        out.pop("forbid_hypotheses", None)
    default_hl = default_headlines_file_for_path(rel_file)
    legacy_hl = next(
        (hfile for prefix, hfile in _LEGACY_CLAIMS_HEADLINES_FILES.items() if rel_file.startswith(prefix)),
        "",
    )
    if out.get("headlines_file") and out.get("headlines_file") in (default_hl, legacy_hl):
        out.pop("headlines_file", None)
    if mod and isinstance(out.get("theorems"), list):
        prefix = mod + "."
        out["theorems"] = [
            t[len(prefix) :] if isinstance(t, str) and t.startswith(prefix) else t
            for t in out["theorems"]
        ]
    return out


def format_meta_json(meta: dict[str, Any]) -> str:
    """Serialize top-level claims metadata (`docs/claims_meta.json`) cleanly."""
    clean = {k: v for k, v in meta.items() if k != "claims"}
    return json.dumps(clean, ensure_ascii=True, indent=2) + "\n"


def format_group_compact(claims: list[dict[str, Any]]) -> str:
    """Serialize one `docs/claims.d/<group>.json` file with 1-line-per-claim JSON."""
    lines: list[str] = ['{', '  "claims": [']
    compacted = [compact_claim(c) for c in claims]
    for c_idx, claim in enumerate(compacted):
        c_comma = "," if c_idx + 1 < len(compacted) else ""
        c_json = json.dumps(claim, ensure_ascii=True, separators=(",", ":"))
        lines.append(f"    {c_json}{c_comma}")
    lines.extend(["  ]", "}"])
    return "\n".join(lines) + "\n"


def workstream_group_filename(workstream: str) -> str:
    """Map a claim `workstream` string to its canonical `docs/claims.d/<group>.json` filename."""
    s = re.sub(r"([a-z0-9])([A-Z])", r"\1_\2", (workstream or "misc").strip())
    s = re.sub(r"[^A-Za-z0-9_]+", "_", s).strip("_").lower()
    return f"{s or 'misc'}.json"


def _collect_claims_with_dup_check(
    claims: list[Any],
    rel_src: Path,
    seen_ids: dict[str, Path],
    out_claims: list[dict[str, Any]],
    errors: list[str],
) -> None:
    for idx, item in enumerate(claims):
        if not isinstance(item, dict):
            errors.append(f"{rel_src}: claim[{idx}] must be an object")
            continue
        cid = item.get("id")
        if isinstance(cid, str) and cid:
            if cid in seen_ids:
                errors.append(
                    f"{rel_src}: duplicate claim id '{cid}' (already defined in {seen_ids[cid]})"
                )
            else:
                seen_ids[cid] = rel_src
        out_claims.append(item)


def load_manifest(root: Path) -> tuple[dict[str, Any], list[Path], list[str]]:
    """Load claims manifest from split `docs/claims_meta.json` + `docs/claims.d/*.json` or legacy JSON.

    Returns `(merged_manifest, source_files, errors)`.
    """
    meta_path = root / CLAIMS_META_REL_PATH
    claims_dir = root / CLAIMS_DIR_REL_PATH
    legacy_path = root / MANIFEST_REL_PATH

    if meta_path.exists() or claims_dir.exists():
        errors: list[str] = []
        source_files: list[Path] = []
        if not meta_path.is_file():
            return {}, [], [f"missing claims metadata file: {CLAIMS_META_REL_PATH}"]
        if not claims_dir.is_dir():
            return {}, [meta_path], [f"missing claims group directory: {CLAIMS_DIR_REL_PATH}"]
        try:
            meta_raw = json.loads(meta_path.read_text(encoding="utf-8"))
        except json.JSONDecodeError as exc:
            return {}, [meta_path], [f"invalid JSON in {CLAIMS_META_REL_PATH}: {exc}"]
        if not isinstance(meta_raw, dict):
            return {}, [meta_path], [f"{CLAIMS_META_REL_PATH}: expected top-level JSON object"]
        if "claims" in meta_raw:
            errors.append(
                f"{CLAIMS_META_REL_PATH}: unexpected 'claims' key in metadata file "
                f"(claims belong in {CLAIMS_DIR_REL_PATH}/*.json)"
            )
        source_files.append(meta_path)

        group_paths = sorted(
            p for p in claims_dir.glob("*.json") if not p.name.startswith(".")
        )
        if not group_paths:
            errors.append(f"no *.json group files found in {CLAIMS_DIR_REL_PATH}")

        merged_claims: list[dict[str, Any]] = []
        seen_ids: dict[str, Path] = {}
        for gp in group_paths:
            rel_gp = gp.relative_to(root)
            source_files.append(gp)
            try:
                graw = json.loads(gp.read_text(encoding="utf-8"))
            except json.JSONDecodeError as exc:
                errors.append(f"invalid JSON in {rel_gp}: {exc}")
                continue
            if isinstance(graw, dict):
                gclaims = graw.get("claims")
                if not isinstance(gclaims, list):
                    errors.append(f"{rel_gp}: expected list under 'claims'")
                    continue
            elif isinstance(graw, list):
                gclaims = graw
            else:
                errors.append(f"{rel_gp}: expected JSON object with 'claims' list or JSON list")
                continue
            _collect_claims_with_dup_check(gclaims, rel_gp, seen_ids, merged_claims, errors)

        manifest = dict(meta_raw)
        manifest["claims"] = merged_claims
        return manifest, source_files, errors

    if legacy_path.is_file():
        try:
            manifest = json.loads(legacy_path.read_text(encoding="utf-8"))
        except json.JSONDecodeError as exc:
            return {}, [legacy_path], [f"invalid JSON in {MANIFEST_REL_PATH}: {exc}"]
        if not isinstance(manifest, dict):
            return {}, [legacy_path], [f"{MANIFEST_REL_PATH}: expected top-level JSON object"]
        errors = []
        raw_claims = manifest.get("claims", [])
        if not isinstance(raw_claims, list):
            errors.append(f"{MANIFEST_REL_PATH}: 'claims' must be a list")
        else:
            seen_ids = {}
            validated: list[dict[str, Any]] = []
            _collect_claims_with_dup_check(
                raw_claims, MANIFEST_REL_PATH, seen_ids, validated, errors
            )
        return manifest, [legacy_path], errors

    return (
        {},
        [],
        [
            f"missing manifest file(s): expected {CLAIMS_META_REL_PATH} + {CLAIMS_DIR_REL_PATH}/ "
            f"(or {MANIFEST_REL_PATH})"
        ],
    )


def write_split_manifest(
    root: Path, manifest: dict[str, Any]
) -> tuple[Path, list[Path]]:
    """Write split `docs/claims_meta.json` + `docs/claims.d/<group>.json` grouped by workstream."""
    meta_path = root / CLAIMS_META_REL_PATH
    claims_dir = root / CLAIMS_DIR_REL_PATH
    meta_path.parent.mkdir(parents=True, exist_ok=True)
    claims_dir.mkdir(parents=True, exist_ok=True)

    meta_path.write_text(format_meta_json(manifest), encoding="utf-8")

    grouped: dict[str, list[dict[str, Any]]] = {}
    for raw_claim in manifest.get("claims", []):
        ws = str(raw_claim.get("workstream") or "misc")
        fname = workstream_group_filename(ws)
        grouped.setdefault(fname, []).append(raw_claim)

    for existing in claims_dir.glob("*.json"):
        if existing.name.startswith("."):
            continue
        if existing.name not in grouped:
            existing.unlink()

    written_groups: list[Path] = []
    for fname in sorted(grouped):
        gp = claims_dir / fname
        gp.write_text(format_group_compact(grouped[fname]), encoding="utf-8")
        written_groups.append(gp)
    return meta_path, written_groups


def format_manifest_compact(manifest: dict[str, Any]) -> str:
    """Serialize manifest with compact 1-line-per-claim JSON (`separators=(',', ':')`)."""
    compacted = dict(manifest)
    compacted["claims"] = [compact_claim(c) for c in manifest.get("claims", [])]
    lines: list[str] = ["{"]
    keys = list(compacted.keys())
    for idx, k in enumerate(keys):
        comma = "," if idx + 1 < len(keys) else ""
        v = compacted[k]
        if k == "claims":
            lines.append('  "claims": [')
            for c_idx, claim in enumerate(v):
                c_comma = "," if c_idx + 1 < len(v) else ""
                c_json = json.dumps(claim, ensure_ascii=True, separators=(",", ":"))
                lines.append(f"    {c_json}{c_comma}")
            lines.append(f"  ]{comma}")
        elif isinstance(v, (dict, list)):
            formatted = json.dumps(v, ensure_ascii=True, indent=2)
            indented = "\n".join(
                ("  " + ln if i > 0 else ln) for i, ln in enumerate(formatted.splitlines())
            )
            lines.append(f'  {json.dumps(k)}: {indented}{comma}')
        else:
            lines.append(f'  {json.dumps(k)}: {json.dumps(v, ensure_ascii=True)}{comma}')
    lines.append("}")
    return "\n".join(lines) + "\n"


def _landed_identifiers(root: Path, claims: list[dict[str, Any]]) -> set[str]:
    """Collect theorem identifiers backed by a 'landed' claim whose file exists on disk."""
    landed: set[str] = set()
    for raw_claim in claims:
        claim = resolve_claim_defaults(raw_claim)
        if claim.get("status") != "landed":
            continue
        rel_file = claim.get("file", "")
        if not isinstance(rel_file, str) or not rel_file or not (root / rel_file).is_file():
            continue
        raw_mod = claim.get("module")
        if not isinstance(raw_mod, str):
            continue
        mod = raw_mod.strip()
        valid_mods = valid_modules_for_claim_file(rel_file)
        if not valid_mods or (mod and mod not in valid_mods):
            continue
        for thm in claim.get("theorems", []):
            landed.add(thm)
            landed.add(thm.rsplit(".", 1)[-1])
            if mod and not thm.startswith(mod + "."):
                landed.add(f"{mod}.{thm}")
        for extra in claim.get("satisfies_identifiers", []):
            landed.add(extra)
    return landed


def _sentence_for_match(line: str, start: int, end: int) -> str:
    """Extract the containing sentence substring on a line around [start, end)."""
    left_dot = max(line.rfind(". ", 0, start), line.rfind("; ", 0, start))
    s_start = 0 if left_dot == -1 else left_dot + 2
    right_candidates = [idx for idx in (line.find(". ", end), line.find("; ", end)) if idx != -1]
    s_end = len(line) if not right_candidates else min(right_candidates) + 1
    return line[s_start:s_end]


def check_unlanded_denylist(
    root: Path,
    readme_path: Path,
    readme_text: str,
    denylist: list[str],
    claims: list[dict[str, Any]],
) -> list[str]:
    """Check 3: Fail if unlanded denylist terms appear above WIP without a landed manifest entry."""
    if not denylist:
        return []
    errors: list[str] = []
    rel_readme = readme_path.relative_to(root)
    landed = _landed_identifiers(root, claims)

    wip_line: int | None = None
    lines_outside = _iter_readme_lines_outside_fences(readme_text)
    for lineno, line in lines_outside:
        if _WIP_HEADING_RE.match(line):
            wip_line = lineno
            break

    active_denylist = [ident for ident in denylist if ident not in landed]
    if not active_denylist:
        return []

    patterns = [
        (ident, re.compile(rf"(?<![A-Za-z0-9_.]){re.escape(ident)}(?![A-Za-z0-9_])"))
        for ident in active_denylist
    ]

    for lineno, line in lines_outside:
        if wip_line is not None and lineno >= wip_line:
            break
        is_table_row = line.lstrip().startswith("|")
        for ident, pat in patterns:
            for m in pat.finditer(line):
                if not is_table_row:
                    sentence = _sentence_for_match(line, m.start(), m.end())
                    if (
                        _IN_PROGRESS_SENTENCE_RE.search(sentence)
                        and not _POSITIVE_CLAIM_RE.search(sentence)
                    ):
                        continue
                errors.append(
                    f"{rel_readme}:{lineno}: unlanded identifier '{ident}' appears above "
                    f"Work-in-Progress section without a matching landed manifest entry"
                )
    return errors


def _extract_balanced_sig(lines: list[str], start_idx: int, col_offset: int) -> tuple[str, int]:
    """Collect a declaration signature starting at (start_idx, col_offset) up to top-level ':=' or 'where'."""
    depth = 0
    chunks: list[str] = []
    n_lines = len(lines)
    for idx in range(start_idx, n_lines):
        line = lines[idx]
        j = col_offset if idx == start_idx else 0
        line_buf: list[str] = []
        m_len = len(line)
        while j < m_len:
            ch = line[j]
            nxt = line[j + 1] if j + 1 < m_len else ""
            if depth == 0:
                if ch == ":" and nxt == "=":
                    chunks.append("".join(line_buf))
                    return "\n".join(chunks), idx
                if line[j : j + 5] == "where":
                    prev_ok = j == 0 or not (line[j - 1].isalnum() or line[j - 1] in "_'.")
                    next_ok = j + 5 == m_len or not (line[j + 5].isalnum() or line[j + 5] in "_'.")
                    if prev_ok and next_ok:
                        chunks.append("".join(line_buf))
                        return "\n".join(chunks), idx
            if ch in "([{⟨":
                depth += 1
            elif ch in ")]}⟩" and depth > 0:
                depth -= 1
            line_buf.append(ch)
            j += 1
        chunks.append("".join(line_buf))
    return "\n".join(chunks), n_lines - 1


def _split_sig_params_and_return(sig: str) -> tuple[str, str]:
    """Split a Lean signature at the first top-level ':' (not ':=') into (params, return_type)."""
    depth = 0
    n = len(sig)
    for i, ch in enumerate(sig):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩" and depth > 0:
            depth -= 1
        elif ch == ":" and depth == 0:
            nxt = sig[i + 1] if i + 1 < n else ""
            if nxt != "=":
                return sig[:i], sig[i + 1 :]
    return sig, ""


def _parse_theorems_in_file(src: str) -> list[dict[str, Any]]:
    """Parse theorem/public theorem declarations with active section variables and signatures."""
    stripped = strip_lean_comments_and_strings(src)
    lines = stripped.splitlines()
    scopes: list[tuple[str, str | None, list[str]]] = [("file", None, [])]
    decls: list[dict[str, Any]] = []

    i = 0
    n_lines = len(lines)
    while i < n_lines:
        raw_line = lines[i]
        s = raw_line.strip()
        if not s:
            i += 1
            continue

        # Handle attribute lines preceding a theorem declaration (`@[simp]\ntheorem ...`)
        if s.startswith("@[") and "]" in s and not _THEOREM_DECL_RE.match(s):
            i += 1
            continue

        m_scope = _SCOPE_CMD_RE.match(s)
        if m_scope and raw_line == raw_line.lstrip():
            kind, name = m_scope.group(1), m_scope.group(2)
            if kind in ("namespace", "section"):
                scopes.append((kind, name, []))
            elif kind == "end":
                if len(scopes) > 1:
                    if name is None:
                        scopes.pop()
                    else:
                        for idx in range(len(scopes) - 1, 0, -1):
                            if scopes[idx][1] == name:
                                del scopes[idx:]
                                break
                        else:
                            scopes.pop()
            i += 1
            continue

        m_var = _VARIABLE_CMD_RE.match(s)
        if m_var and raw_line == raw_line.lstrip():
            scopes[-1][2].append(m_var.group(1).strip())
            i += 1
            continue

        m_thm = _THEOREM_DECL_RE.match(s)
        if m_thm and (len(raw_line) - len(raw_line.lstrip()) <= 2):
            vis = m_thm.group(1) or "public"
            decl_name = m_thm.group(2)
            col_after_name = (len(raw_line) - len(raw_line.lstrip())) + m_thm.end(2)
            sig, end_idx = _extract_balanced_sig(lines, i, col_after_name)
            params, ret_type = _split_sig_params_and_return(sig)
            ns_parts = [sc[1] for sc in scopes if sc[0] == "namespace" and sc[1]]
            active_vars = [v for sc in scopes for v in sc[2]]
            fqn = ".".join(ns_parts + [decl_name]) if ns_parts else decl_name
            decls.append(
                {
                    "lineno": i + 1,
                    "visibility": vis,
                    "raw_name": decl_name,
                    "leaf": decl_name.rsplit(".", 1)[-1],
                    "fqn": fqn,
                    "params": "\n".join(active_vars + ([params] if params else [])),
                    "return_type": ret_type,
                    "sig": sig,
                }
            )
            i = max(i + 1, end_idx + 1)
            continue

        i += 1

    return decls


_FORALL_KW_RE = re.compile(r"∀|(?<![A-Za-z0-9_.'])forall(?![A-Za-z0-9_.'])")


def _extract_forall_binders(expr: str) -> list[str]:
    """Return binder-header slices `∀ <binders>,` in positive/top-level positions of `expr`."""
    arrow_parts = _split_top_level_arrows(expr)
    binders: list[str] = []
    for part_idx, part in enumerate(arrow_parts):
        is_conclusion = part_idx == len(arrow_parts) - 1
        part_len = len(part)
        cur_depth = 0
        forall_spans = {m.start(): m.end() for m in _FORALL_KW_RE.finditer(part)}
        i = 0
        while i < part_len:
            if i in forall_spans and (is_conclusion or cur_depth == 0):
                b_depth = 0
                start = forall_spans[i]
                for j in range(start, part_len):
                    ch = part[j]
                    if ch in "([{⟨":
                        b_depth += 1
                    elif ch in ")]}⟩":
                        if b_depth == 0:
                            break
                        b_depth -= 1
                    elif ch == "," and b_depth == 0:
                        binders.append(part[start:j])
                        break
                i = start
                continue
            ch = part[i]
            if ch in "([{⟨":
                cur_depth += 1
            elif ch in ")]}⟩" and cur_depth > 0:
                cur_depth -= 1
            i += 1
    return binders


def _has_unbracketed_host_binder(binders_text: str) -> bool:
    """Check whether `binders_text` has a top-level `ident : ...Host` binder."""
    depth = 0
    for idx, ch in enumerate(binders_text):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩" and depth > 0:
            depth -= 1
        elif ch == ":" and depth == 0:
            ty_part = binders_text[idx + 1 :]
            if re.search(r"\bHost\b", ty_part):
                return True
            break
    return False


def _has_host_quantifier(params_text: str, *, require_forall: bool = False) -> bool:
    """Check whether signature/section binders (or `∀` binders when `require_forall`) bind Host."""
    if require_forall:
        return any(
            _has_host_quantifier(binders, require_forall=False)
            or _has_unbracketed_host_binder(binders)
            for binders in _extract_forall_binders(params_text)
        )
    # Match binders in [...], (...), or {...}
    for open_c, close_c in (("[", "]"), ("(", ")"), ("{", "}")):
        depth = 0
        start = -1
        for idx, ch in enumerate(params_text):
            if ch == open_c:
                if depth == 0:
                    start = idx + 1
                depth += 1
            elif ch == close_c and depth > 0:
                depth -= 1
                if depth == 0 and start != -1:
                    inner = params_text[start:idx].strip()
                    # [Host] or [Kraken.X64.Host]
                    if open_c == "[" and re.fullmatch(r"(?:[A-Za-z0-9_.]+\.)?Host", inner):
                        return True
                    # [... : ...Host] or (... : ...Host) or {... : ...Host}
                    if ":" in inner:
                        ty_part = inner.split(":", 1)[1]
                        if re.search(r"\bHost\b", ty_part):
                            return True
                    start = -1
    return False


def _concludes_concrete_fnspec_host(return_type: str) -> str | None:
    """Detect whether return_type applies FnSpec to a concrete `*.host` expression."""
    for m in re.finditer(r"\bFnSpec\b", return_type):
        pos = m.end()
        n = len(return_type)
        while pos < n and return_type[pos].isspace():
            pos += 1
        if pos >= n:
            continue
        atom_start = pos
        depth = 0
        while pos < n:
            ch = return_type[pos]
            if ch in "([{⟨":
                depth += 1
                pos += 1
                continue
            if ch in ")]}⟩":
                if depth > 0:
                    depth -= 1
                    pos += 1
                    continue
                break
            if depth == 0 and (ch.isspace() or ch in ",;:=∧"):
                break
            pos += 1
        atom = return_type[atom_start:pos]
        if atom.strip("()").endswith(".host"):
            return atom
    return None


def _split_top_level_arrows(expr: str) -> list[str]:
    """Split a Lean type expression on top-level '→' or '->' arrows."""
    parts: list[str] = []
    depth = 0
    start = 0
    i = 0
    n = len(expr)
    while i < n:
        ch = expr[i]
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩" and depth > 0:
            depth -= 1
        elif depth == 0:
            if ch == "→":
                parts.append(expr[start:i])
                start = i + 1
            elif ch == "-" and i + 1 < n and expr[i + 1] == ">":
                parts.append(expr[start:i])
                start = i + 2
                i += 1
        i += 1
    parts.append(expr[start:])
    return parts


def _signature_takes_hypothesis(decl: dict[str, Any], hyp_name: str) -> bool:
    """Return True if declaration parameters (or arrow antecedents) take `hyp_name`."""
    pat = re.compile(rf"\b{re.escape(hyp_name)}\b")
    if pat.search(decl["params"]):
        return True
    arrow_parts = _split_top_level_arrows(decl["return_type"])
    for antecedent in arrow_parts[:-1]:
        if pat.search(antecedent):
            return True
    return False


def _match_declaration(decls: list[dict[str, Any]], theorem_name: str) -> dict[str, Any] | None:
    """Find matching public/protected theorem declaration by FQN, raw name, or stripped leaf."""
    public_decls = [d for d in decls if d["visibility"] != "private"]
    leaf = theorem_name.rsplit(".", 1)[-1]
    for d in public_decls:
        if d["fqn"] == theorem_name or d["raw_name"] == theorem_name:
            return d
    for d in public_decls:
        if theorem_name.endswith("." + d["raw_name"]) or d["fqn"].endswith("." + theorem_name):
            return d
    for d in public_decls:
        if d["leaf"] == leaf:
            return d
    return None


def check_manifest_claims(
    root: Path, claims: list[dict[str, Any]], *, require_v2_meta: bool = False
) -> list[str]:
    """Check 4: Validate claim files, metadata, theorem existence, arbitrary_host, and hyps."""
    errors: list[str] = []
    parsed_cache: dict[Path, list[dict[str, Any]]] = {}

    for raw_claim in claims:
        claim = resolve_claim_defaults(raw_claim)
        cid = claim.get("id", "<unknown>")
        status = claim.get("status", "")
        axioms_kind = claim.get("axioms")
        raw_mod = claim.get("module")
        raw_file = claim.get("file")
        mod_str = raw_mod.strip() if isinstance(raw_mod, str) else ""
        file_str = raw_file.strip() if isinstance(raw_file, str) else ""
        if not isinstance(axioms_kind, str) or axioms_kind not in _VALID_CLAIM_AXIOMS:
            errors.append(
                f"claim '{cid}': invalid 'axioms' ({axioms_kind!r}); "
                "expected 'std3' or 'attest_obs'"
            )
        elif axioms_kind == "attest_obs" and is_tier0_claim_module(mod_str, file_str):
            bad_t0 = mod_str if _is_tier0_single_mod(mod_str) else derive_module_from_file(file_str)
            errors.append(
                f"claim '{cid}': axioms='attest_obs' is forbidden on Tier-0 module "
                f"'{bad_t0}' (must be 'std3')"
            )
        errors.extend(_check_claim_file_module_agreement(cid, raw_file, raw_mod))
        if require_v2_meta or "status" in claim:
            if status not in _VALID_CLAIM_STATUSES:
                errors.append(f"claim '{cid}': invalid status '{status}'")
        if require_v2_meta or "level" in claim:
            if claim.get("level") not in _VALID_CLAIM_LEVELS:
                errors.append(f"claim '{cid}': invalid or missing 'level' ({claim.get('level')!r})")
        if require_v2_meta or "arch" in claim:
            if claim.get("arch") not in _VALID_CLAIM_ARCHES:
                errors.append(f"claim '{cid}': invalid or missing 'arch' ({claim.get('arch')!r})")
        if require_v2_meta or "verdicts" in claim:
            verdicts = claim.get("verdicts")
            if not isinstance(verdicts, list) or not verdicts or not all(
                isinstance(v, str) and v for v in verdicts
            ):
                errors.append(f"claim '{cid}': 'verdicts' must be a non-empty list of strings")
        if require_v2_meta or "witness" in claim:
            witness = claim.get("witness")
            if not isinstance(witness, str) or not witness.strip():
                errors.append(f"claim '{cid}': 'witness' must be a non-empty string")
        if status == "parametric":
            undisch = claim.get("undischarged_for_shipped")
            if not isinstance(undisch, list) or not undisch:
                errors.append(
                    f"claim '{cid}': parametric claim must declare non-empty 'undischarged_for_shipped'"
                )
        rel_file = claim.get("file", "")
        if not isinstance(rel_file, str) or not rel_file.strip():
            errors.append(f"claim '{cid}': missing 'file'")
            continue
        norm_rel = _normalize_rel_lean_path(rel_file)
        if norm_rel is None:
            continue
        file_path = root / norm_rel
        try:
            file_path.resolve().relative_to(root.resolve())
        except ValueError:
            errors.append(f"claim '{cid}': file escapes repo root: {rel_file}")
            continue
        if not file_path.is_file():
            errors.append(f"claim '{cid}': file does not exist: {rel_file}")
            continue
        if file_path not in parsed_cache:
            parsed_cache[file_path] = _parse_theorems_in_file(
                file_path.read_text(encoding="utf-8")
            )
        decls = parsed_cache[file_path]

        theorems = claim.get("theorems", [])
        if not theorems:
            errors.append(f"claim '{cid}': 'theorems' list is empty")
            continue

        layout = claim.get("layout", "")
        status = claim.get("status", "")
        forbid_hyps = claim.get("forbid_hypotheses", []) or []

        for thm in theorems:
            decl = _match_declaration(decls, thm)
            if decl is None:
                errors.append(
                    f"claim '{cid}' ({rel_file}): theorem '{thm}' not found as "
                    f"theorem/public theorem"
                )
                continue

            if layout == "arbitrary_host":
                if not (_has_host_quantifier(decl["params"]) or
                        _has_host_quantifier(decl["return_type"], require_forall=True)):
                    errors.append(
                        f"claim '{cid}' ({rel_file}:{decl['lineno']}): '{thm}' is marked "
                        f"layout='arbitrary_host' but does not quantify over a Host binder"
                    )
                bad_host = _concludes_concrete_fnspec_host(decl["return_type"])
                if bad_host is not None:
                    errors.append(
                        f"claim '{cid}' ({rel_file}:{decl['lineno']}): '{thm}' is marked "
                        f"layout='arbitrary_host' but concludes FnSpec over concrete '{bad_host}'"
                    )

            if status == "landed" and forbid_hyps:
                for hyp in forbid_hyps:
                    if _signature_takes_hypothesis(decl, hyp):
                        errors.append(
                            f"claim '{cid}' ({rel_file}:{decl['lineno']}): landed theorem '{thm}' "
                            f"takes forbidden hypothesis '{hyp}'"
                        )

    return errors


def check_claims_dir_hygiene(root: Path) -> list[str]:
    """Check 5: Enforce <=400 lines, TCB bans, KeyDefinitions, #guard_msgs, and ISA isolation."""
    claims_dir = root / "LeanQbe" / "Claims"
    if not claims_dir.is_dir():
        return []
    errors: list[str] = []
    for path in sorted(claims_dir.rglob("*.lean")):
        rel = path.relative_to(root)
        rel_posix = rel.as_posix()
        raw = path.read_text(encoding="utf-8")
        lines = raw.splitlines()
        if len(lines) > CLAIMS_MAX_LINES:
            errors.append(
                f"{rel}: Claims/ file has {len(lines)} lines (limit <= {CLAIMS_MAX_LINES})"
            )

        stripped, unclosed_err = strip_lean_comments_and_strings_checked(raw)
        if unclosed_err is not None:
            errors.append(f"{rel}: {unclosed_err}")
        rel_parts = path.relative_to(claims_dir).parts
        dir_parts = rel_parts[:-1]

        if not _KEY_DEFINITIONS_RE.search(stripped):
            errors.append(f"{rel}: Claims/ file missing 'section KeyDefinitions'")

        any_pa = len(_ANY_PRINT_AXIOMS_RE.findall(stripped))
        guarded_pa = len(_GUARDED_PRINT_AXIOMS_RE.findall(stripped))
        if rel_posix in _BARE_PRINT_AXIOMS_ALLOWLIST:
            if any_pa == 0:
                errors.append(f"{rel}: Claims/ file missing '#print axioms'")
        else:
            if guarded_pa == 0:
                errors.append(f"{rel}: Claims/ file missing '#guard_msgs in #print axioms'")
            elif any_pa != guarded_pa:
                errors.append(
                    f"{rel}: Claims/ file has {any_pa - guarded_pa} bare '#print axioms' "
                    f"without '#guard_msgs'"
                )

        try:
            _uses_mod, parsed_imports = parse_imports_text(raw)
        except ValueError as exc:
            errors.append(f"{rel}: header import parse error ({exc})")
            parsed_imports = []

        for imp in parsed_imports:
            lineno, mod = imp.line, imp.module
            if imp.is_all:
                errors.append(
                    f"{rel}:{lineno}: forbidden token 'import all {mod}' in LeanQbe/Claims/"
                )
            if "Core" in dir_parts:
                if re.search(
                    r"\bKraken\.(?:X64|AArch64)\b|\b(?:X64|Amd64|Arm64|AArch64)\b|Audit(?:X64|Arm64)\b",
                    mod,
                ):
                    errors.append(
                        f"{rel}:{lineno}: Core/ Claims file must not import ISA module '{mod}'"
                    )
            if "X64" in dir_parts or "Amd64" in dir_parts:
                if re.search(r"Arm64|AArch64", mod, re.IGNORECASE):
                    errors.append(
                        f"{rel}:{lineno}: X64/ Claims file must not import Arm64/AArch64 module '{mod}'"
                    )
            if "Arm64" in dir_parts or "AArch64" in dir_parts:
                if re.search(r"X64|Amd64", mod, re.IGNORECASE):
                    errors.append(
                        f"{rel}:{lineno}: Arm64/ Claims file must not import X64/Amd64 module '{mod}'"
                    )

        for lineno, sline in enumerate(stripped.splitlines(), 1):
            if ANY_IMPORT_ALL_RE.match(sline):
                errors.append(
                    f"{rel}:{lineno}: forbidden token 'import all' in LeanQbe/Claims/"
                )

        for tok_pat in (BANNED_TOKEN_RE, AXIOM_DECL_RE, _CLAIMS_EXTRA_FORBIDDEN_RE):
            for tok_m in tok_pat.finditer(stripped):
                lineno = stripped.count("\n", 0, tok_m.start()) + 1
                tok = " ".join(tok_m.group(0).split())
                errors.append(
                    f"{rel}:{lineno}: forbidden token '{tok}' in LeanQbe/Claims/"
                )
        for attr_m in BANNED_ATTR_RE.finditer(stripped):
            lineno = stripped.count("\n", 0, attr_m.start()) + 1
            attr = " ".join(attr_m.group(0).split())
            errors.append(
                f"{rel}:{lineno}: forbidden attribute '{attr}' in LeanQbe/Claims/"
            )

    return errors


def _read_headlines_set(headlines_path: Path) -> set[tuple[str, str]]:
    """Parse `<Module> <constant>` pairs from a scripts/headlines.d/*.txt file."""
    entries: set[tuple[str, str]] = set()
    for raw in headlines_path.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split()
        if parts[0] == "GROUP":
            continue
        if len(parts) >= 2:
            entries.add((parts[0], parts[1]))
    return entries


def check_headlines(root: Path, claims: list[dict[str, Any]]) -> list[str]:
    """Check 6: Fail-closed axioms check + verify headlines_file entries for claims."""
    errors: list[str] = []
    cache: dict[Path, set[tuple[str, str]]] = {}

    for raw_claim in claims:
        claim = resolve_claim_defaults(raw_claim)
        cid = claim.get("id", "<unknown>")
        axioms_kind = claim.get("axioms")
        raw_mod = claim.get("module")
        raw_file = claim.get("file")
        mod = raw_mod.strip() if isinstance(raw_mod, str) else ""
        rel_file = raw_file.strip() if isinstance(raw_file, str) else ""
        if not isinstance(axioms_kind, str) or axioms_kind not in _VALID_CLAIM_AXIOMS:
            errors.append(
                f"claim '{cid}': invalid 'axioms' ({axioms_kind!r}); "
                "expected 'std3' or 'attest_obs'"
            )
            continue
        claim_bad = False
        if axioms_kind == "attest_obs" and is_tier0_claim_module(mod, rel_file):
            bad_t0 = mod if _is_tier0_single_mod(mod) else derive_module_from_file(rel_file)
            errors.append(
                f"claim '{cid}': axioms='attest_obs' is forbidden on Tier-0 module "
                f"'{bad_t0}' (must be 'std3')"
            )
            claim_bad = True
        if not isinstance(raw_file, str) or not rel_file:
            errors.append(f"claim '{cid}': missing 'file'")
            claim_bad = True
        else:
            agree_errs = _check_claim_file_module_agreement(cid, raw_file, raw_mod)
            if agree_errs:
                errors.extend(agree_errs)
                claim_bad = True
        if claim_bad:
            continue
        raw_hfile = claim.get("headlines_file")
        if raw_hfile is not None and not isinstance(raw_hfile, str):
            errors.append(
                f"claim '{cid}': 'headlines_file' must be a string, got {raw_hfile!r}"
            )
            continue
        hfile = (raw_hfile or "").strip()
        if not hfile:
            errors.append(f"claim '{cid}': {axioms_kind} claim has empty 'headlines_file'")
            continue
        hpath = root / hfile
        if not hpath.is_file():
            errors.append(f"claim '{cid}': missing headlines_file '{hfile}'")
            continue
        if hpath not in cache:
            cache[hpath] = _read_headlines_set(hpath)
        entries = cache[hpath]

        mod = (claim.get("module") or "").strip()
        for thm in claim.get("theorems", []):
            if mod:
                if "." in thm:
                    found = (mod, thm) in entries or (mod, f"{mod}.{thm}") in entries
                else:
                    found = (
                        (mod, thm) in entries
                        or (mod, f"{mod}.{thm}") in entries
                        or any(m == mod and c.endswith("." + thm) for m, c in entries)
                    )
            else:
                found = any(
                    c == thm or c.endswith("." + thm) for _, c in entries
                )
            if not found:
                errors.append(
                    f"claim '{cid}': theorem '{thm}' (module '{mod or '*'}') missing from {hfile}"
                )

    return errors


def check_doc_lean_paths(root: Path, doc_paths: list[Path]) -> list[str]:
    """Check 7: Verify repo-relative .lean path refs in README/docs resolve on disk."""
    errors: list[str] = []
    root_resolved = root.resolve()
    for doc_path in doc_paths:
        if not doc_path.is_file():
            continue
        rel_doc = doc_path.relative_to(root)
        text = doc_path.read_text(encoding="utf-8")
        lines = (
            _iter_readme_lines_outside_fences(text)
            if doc_path.suffix == ".md"
            else list(enumerate(text.splitlines(), 1))
        )
        for lineno, line in lines:
            for m in _REPO_LEAN_REF_RE.finditer(line):
                raw_ref = m.group(1)
                for expanded in _expand_braces(raw_ref):
                    candidate = expanded
                    if candidate.startswith("../"):
                        target = (doc_path.parent / candidate).resolve()
                    elif candidate.startswith("Claims/"):
                        target = (root / "LeanQbe" / candidate).resolve()
                    else:
                        target = (root / candidate).resolve()
                    try:
                        target.relative_to(root_resolved)
                    except ValueError:
                        errors.append(f"{rel_doc}:{lineno}: .lean path escapes root: {expanded}")
                        continue
                    if not target.is_file():
                        errors.append(
                            f"{rel_doc}:{lineno}: stale or missing .lean path '{expanded}'"
                        )
    return errors


def check_forbidden_doc_terms(root: Path, doc_paths: list[Path]) -> list[str]:
    """Check 8: Reject forbidden hardware/vendor/foundry and stale module terms in docs."""
    errors: list[str] = []
    for doc_path in doc_paths:
        if not doc_path.is_file():
            continue
        rel_doc = doc_path.relative_to(root)
        for lineno, line in enumerate(doc_path.read_text(encoding="utf-8").splitlines(), 1):
            for label, pat in _FORBIDDEN_DOC_TERMS:
                if pat.search(line):
                    errors.append(f"{rel_doc}:{lineno}: forbidden term '{label}'")
    return errors


def _extract_claims_stack_bounds(root: Path) -> dict[tuple[str, str], int]:
    """Extract exact `(arch_dir, module_stem) -> bound_bytes` from LeanQbe/Claims/{X64,Arm64}."""
    bounds: dict[tuple[str, str], int] = {}
    for arch in ("X64", "Arm64"):
        arch_dir = root / "LeanQbe" / "Claims" / arch
        if not arch_dir.is_dir():
            continue
        for lean_file in sorted(arch_dir.glob("*.lean")):
            txt = strip_lean_comments_and_strings(lean_file.read_text(encoding="utf-8"))
            for m in _CLAIMS_BOUND_THEOREM_RE.finditer(txt):
                bounds[(arch, lean_file.stem)] = int(m.group(2))
    return bounds


def _scope_stack_line(mod_stem: str, line: str) -> str | None:
    """Return the slice of `line` relevant to `mod_stem`, or None if `mod_stem` is absent."""
    if mod_stem == "Cec" and ("CecFrontDoor" in line or "CecHybrid" in line):
        m_plain = re.search(
            r"(?<![A-Za-z])(?:cecCert|Claims/X64/Cec\.lean|Claims/Arm64/Cec\.lean)", line
        )
        if not m_plain:
            return None
        if "CecHybrid" in line:
            m_hyb = re.search(r"\b(?:CecHybrid|Hybrid)\b", line[m_plain.end() :])
            if m_hyb:
                return line[: m_plain.end() + m_hyb.start()]
        return line
    if not re.search(
        rf"\b{re.escape(mod_stem)}\b|Claims/(?:X64|Arm64)/{re.escape(mod_stem)}\.lean", line
    ):
        return None
    if mod_stem == "CecHybrid":
        m_cec = re.search(
            r"(?<![A-Za-z])(?:cecCert|Claims/(?:X64|Arm64)/Cec\.lean)", line
        )
        if m_cec:
            m_hyb = re.search(r"\b(?:CecHybrid|Hybrid)\b", line[m_cec.end() :])
            if m_hyb:
                return line[m_cec.end() + m_hyb.start() :]
    return line


def check_readme_stack_bounds(root: Path, readme_path: Path, readme_text: str) -> list[str]:
    """Check 9: Verify README stack bounds match exact `*_bound_eq` / `*_entry_bound` in Claims/."""
    claims_bounds = _extract_claims_stack_bounds(root)
    if not claims_bounds:
        return []
    errors: list[str] = []
    rel_readme = readme_path.relative_to(root)
    dual_specs = (
        ("KissatFidelity", "KissatFidelity"),
        ("Arisca", "Arisca"),
        ("CecFrontDoor", "CecFrontDoor"),
        ("Vibesat", "Vibesat"),
        ("Cec", "Cec"),
        ("CecHybrid", "CecHybrid"),
    )
    cur_bullet_indent = -1
    cur_bullet_header = ""
    for lineno, line in _iter_readme_lines_outside_fences(readme_text):
        stripped = line.lstrip()
        indent = len(line) - len(stripped)
        if not stripped or stripped.startswith("#") or stripped.startswith("|"):
            cur_bullet_indent = -1
            cur_bullet_header = ""
        elif (m_li := re.match(r"^(\s*)[-*]\s+(.*)$", line)) is not None:
            cur_bullet_indent = len(m_li.group(1))
            cur_bullet_header = m_li.group(2)
        elif cur_bullet_header and indent <= cur_bullet_indent:
            cur_bullet_indent = -1
            cur_bullet_header = ""

        for mod_stem, label in dual_specs:
            x64_exp = claims_bounds.get(("X64", mod_stem))
            arm_exp = claims_bounds.get(("Arm64", mod_stem))
            if x64_exp is None or arm_exp is None:
                continue
            scan_line = _scope_stack_line(mod_stem, line)
            via_bullet = False
            if scan_line is None:
                if (
                    cur_bullet_header
                    and (x64_exp == arm_exp or mod_stem == "CecHybrid")
                    and _scope_stack_line(mod_stem, cur_bullet_header) is not None
                ):
                    scan_line = line
                    via_bullet = True
                else:
                    continue
            if not via_bullet:
                m_dual = _DUAL_STACK_RE.search(scan_line)
                if m_dual:
                    got_x64 = int(m_dual.group(1).replace(",", ""))
                    got_arm = int(m_dual.group(2).replace(",", ""))
                    if got_x64 != x64_exp or got_arm != arm_exp:
                        errors.append(
                            f"{rel_readme}:{lineno}: {label} stack bound mismatch: README says "
                            f"{got_x64} B / {got_arm} B, Claims/ has {x64_exp} B / {arm_exp} B"
                        )
                    continue
                m_x64 = re.search(
                    rf"Claims/X64/{re.escape(mod_stem)}\.lean[^\n]{{0,40}}?\(\s*{_SINGLE_STACK_RE.pattern}\s*\)",
                    scan_line,
                )
                if m_x64:
                    got_x64 = int(m_x64.group(1).replace(",", ""))
                    if got_x64 != x64_exp:
                        errors.append(
                            f"{rel_readme}:{lineno}: X64/{mod_stem} stack bound mismatch: README says "
                            f"{got_x64} B, Claims/ has {x64_exp} B"
                        )
                m_arm = re.search(
                    rf"Claims/Arm64/{re.escape(mod_stem)}\.lean[^\n]{{0,40}}?\(\s*{_SINGLE_STACK_RE.pattern}\s*\)",
                    scan_line,
                )
                if m_arm:
                    got_arm = int(m_arm.group(1).replace(",", ""))
                    if got_arm != arm_exp:
                        errors.append(
                            f"{rel_readme}:{lineno}: Arm64/{mod_stem} stack bound mismatch: README says "
                            f"{got_arm} B, Claims/ has {arm_exp} B"
                        )
                if m_x64 or m_arm:
                    continue
            if x64_exp == arm_exp or mod_stem == "CecHybrid":
                for m_single in _EXACT_SINGLE_STACK_RE.finditer(scan_line):
                    if any(ch in m_single.group(1) for ch in "≤<≥>"):
                        continue
                    if via_bullet and "host" not in m_single.group(0):
                        continue
                    got = int(m_single.group(2).replace(",", ""))
                    if got != x64_exp or got != arm_exp:
                        errors.append(
                            f"{rel_readme}:{lineno}: {label} stack bound mismatch: README says "
                            f"{got} B, Claims/ has {x64_exp} B / {arm_exp} B"
                        )
    return errors


def check_manifest_sync(
    root: Path,
    manifest: dict[str, Any],
    *,
    max_behind: int = 50,
    source_label: str | None = None,
) -> list[str]:
    """Check 10 (`--check-sync`): Verify `base_commit` is valid, an ancestor of HEAD, and not stale."""
    errors: list[str] = []
    if source_label is None:
        source_label = (
            str(CLAIMS_META_REL_PATH)
            if (root / CLAIMS_META_REL_PATH).is_file()
            else str(MANIFEST_REL_PATH)
        )
    base = (manifest.get("base_commit") or "").strip()
    if not base:
        return [f"{source_label}: missing or empty 'base_commit'"]

    def _run_git(*args: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            ["git", "-C", str(root), *args],
            capture_output=True,
            text=True,
            check=False,
        )

    if _run_git("rev-parse", "--verify", f"{base}^{{commit}}").returncode != 0:
        return [f"{source_label}: base_commit '{base}' is not a valid commit in git history"]
    if _run_git("merge-base", "--is-ancestor", base, "HEAD").returncode != 0:
        return [f"{source_label}: base_commit '{base}' is not an ancestor of HEAD"]
    cnt_res = _run_git("rev-list", "--count", f"{base}..HEAD")
    if cnt_res.returncode != 0 or not cnt_res.stdout.strip().isdigit():
        return [f"{source_label}: failed to count commits from base_commit '{base}' to HEAD"]
    behind = int(cnt_res.stdout.strip())
    if behind > max_behind:
        errors.append(
            f"{source_label}: stale base_commit '{base[:12]}' is {behind} commits behind "
            f"HEAD (limit <= {max_behind}); refresh base_commit"
        )
    return errors


_MD_WALK_SKIP_DIRS = frozenset({
    ".git",
    ".lake",
    ".beam",
    "__pycache__",
    ".venv",
    "build",
    "node_modules",
})


def _iter_repo_markdown_files(root: Path) -> list[Path]:
    """List non-ignored repository `.md` files via `git ls-files` or pruned `os.walk`."""
    try:
        res = subprocess.run(
            [
                "git",
                "-C",
                str(root),
                "ls-files",
                "-z",
                "--cached",
                "--others",
                "--exclude-standard",
                "--",
                "*.md",
            ],
            capture_output=True,
            timeout=10,
            check=False,
        )
    except OSError:
        res = None
    if res is not None and res.returncode == 0:
        files: list[Path] = []
        for raw_rel in res.stdout.split(b"\x00"):
            if not raw_rel:
                continue
            cand = root / raw_rel.decode("utf-8", errors="surrogateescape")
            if not cand.is_symlink() and cand.is_file():
                files.append(cand)
        return sorted(files)

    files = []
    for cur_dir, dirnames, filenames in os.walk(root):
        dirnames[:] = sorted(
            d
            for d in dirnames
            if d not in _MD_WALK_SKIP_DIRS and not (Path(cur_dir) / d).is_symlink()
        )
        for fname in sorted(filenames):
            if fname.endswith(".md"):
                cand = Path(cur_dir) / fname
                if not cand.is_symlink() and cand.is_file():
                    files.append(cand)
    return files


def run_checks(
    root: Path,
    fast: bool,
    verify_headlines: bool,
    *,
    check_sync: bool = False,
    max_behind: int = 50,
) -> list[str]:
    """Run requested README/claims checks against `root` and return list of error strings."""
    manifest, manifest_files, load_errors = load_manifest(root)
    if load_errors:
        return load_errors

    claims = [resolve_claim_defaults(c) for c in manifest.get("claims", [])]
    errors: list[str] = []

    if fast:
        readme_rel = manifest.get("readme", "LeanQbe-README.md")
        readme_path = root / readme_rel
        if not readme_path.is_file():
            errors.append(f"missing README file: {readme_rel}")
        else:
            readme_text = readme_path.read_text(encoding="utf-8")
            errors.extend(check_readme_links(root, readme_path, readme_text))
            errors.extend(
                check_live_counts(root, readme_path, readme_text, manifest.get("counts", {}))
            )
            errors.extend(
                check_unlanded_denylist(
                    root,
                    readme_path,
                    readme_text,
                    manifest.get("unlanded_denylist_in_status_table", []),
                    claims,
                )
            )
            doc_targets = [
                readme_path,
                *manifest_files,
                root / "docs" / "benchmark_provenance.md",
            ]
            errors.extend(check_doc_lean_paths(root, doc_targets))
            errors.extend(check_forbidden_doc_terms(root, doc_targets))
            errors.extend(check_readme_stack_bounds(root, readme_path, readme_text))
        readme_resolved = readme_path.resolve() if readme_path.exists() else None
        for md_path in _iter_repo_markdown_files(root):
            if readme_resolved is not None and md_path.resolve() == readme_resolved:
                continue
            errors.extend(
                check_readme_links(root, md_path, md_path.read_text(encoding="utf-8"))
            )
        require_v2 = int(manifest.get("schema_version", 1)) >= 2
        errors.extend(check_manifest_claims(root, claims, require_v2_meta=require_v2))
        errors.extend(check_claims_dir_hygiene(root))

    if verify_headlines:
        errors.extend(check_headlines(root, claims))

    if check_sync:
        source_label = (
            str(manifest_files[0].relative_to(root)) if manifest_files else str(MANIFEST_REL_PATH)
        )
        errors.extend(
            check_manifest_sync(root, manifest, max_behind=max_behind, source_label=source_label)
        )

    return errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Check LeanQbe-README.md claims and manifest.")
    parser.add_argument(
        "--root",
        default=str(Path(__file__).resolve().parent.parent),
        help="Repository root directory (defaults to parent of scripts/)",
    )
    parser.add_argument("--fast", action="store_true", help="Run fast preflight checks (1-5)")
    parser.add_argument(
        "--verify-headlines",
        action="store_true",
        help="Verify std3 manifest theorems appear in scripts/headlines.d/**/*.txt",
    )
    parser.add_argument(
        "--check-sync",
        action="store_true",
        help="Verify manifest base_commit is an ancestor of HEAD and not stale",
    )
    parser.add_argument(
        "--max-behind",
        type=int,
        default=50,
        help="Maximum commits base_commit may trail HEAD under --check-sync (default: 50)",
    )
    parser.add_argument(
        "--compact",
        action="store_true",
        help="Rewrite split claims_meta/claims.d (or claims_manifest.json) in canonical compact form and exit",
    )
    parser.add_argument(
        "--write-split",
        action="store_true",
        help="Write split docs/claims_meta.json + docs/claims.d/<group>.json from manifest and exit",
    )
    parser.add_argument(
        "--export-manifest",
        nargs="?",
        const="-",
        default=None,
        metavar="PATH",
        help="Merge split claims into compact single-file JSON ('-' for stdout) and exit",
    )
    args = parser.parse_args(argv)

    root = Path(args.root).resolve()
    if args.write_split:
        legacy_path = root / MANIFEST_REL_PATH
        if legacy_path.is_file() and not (root / CLAIMS_DIR_REL_PATH).is_dir():
            manifest = json.loads(legacy_path.read_text(encoding="utf-8"))
        else:
            manifest, _, load_errs = load_manifest(root)
            if load_errs:
                for err in load_errs:
                    print(f"ERROR: {err}", file=sys.stderr)
                return 1
        meta_path, group_files = write_split_manifest(root, manifest)
        total_claims = len(manifest.get("claims", []))
        print(
            f"wrote split claims: {meta_path.relative_to(root)} + "
            f"{len(group_files)} group files ({total_claims} claims) in {CLAIMS_DIR_REL_PATH}/"
        )
        return 0

    if args.export_manifest is not None:
        manifest, _, load_errs = load_manifest(root)
        if load_errs:
            for err in load_errs:
                print(f"ERROR: {err}", file=sys.stderr)
            return 1
        out_text = format_manifest_compact(manifest)
        if args.export_manifest == "-":
            sys.stdout.write(out_text)
        else:
            out_path = Path(args.export_manifest)
            out_path.parent.mkdir(parents=True, exist_ok=True)
            out_path.write_text(out_text, encoding="utf-8")
            print(f"exported {out_path} ({len(manifest.get('claims', []))} claims, {len(out_text.encode('utf-8'))} B)")
        return 0

    if args.compact:
        if (root / CLAIMS_META_REL_PATH).is_file() or (root / CLAIMS_DIR_REL_PATH).is_dir():
            manifest, _, load_errs = load_manifest(root)
            if load_errs:
                for err in load_errs:
                    print(f"ERROR: {err}", file=sys.stderr)
                return 1
            meta_path, group_files = write_split_manifest(root, manifest)
            total_bytes = sum(p.stat().st_size for p in [meta_path, *group_files])
            print(
                f"compacted {CLAIMS_META_REL_PATH} + {len(group_files)} {CLAIMS_DIR_REL_PATH}/*.json files: {total_bytes} B"
            )
            return 0
        manifest_path = root / MANIFEST_REL_PATH
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        out_text = format_manifest_compact(manifest)
        manifest_path.write_text(out_text, encoding="utf-8")
        print(f"compacted {MANIFEST_REL_PATH}: {len(out_text.encode('utf-8'))} B")
        return 0

    explicit_mode = args.fast or args.verify_headlines or args.check_sync
    run_fast = args.fast or not explicit_mode
    run_headlines = args.verify_headlines or not explicit_mode
    run_sync = args.check_sync

    errors = run_checks(
        root,
        fast=run_fast,
        verify_headlines=run_headlines,
        check_sync=run_sync,
        max_behind=args.max_behind,
    )
    if errors:
        for err in errors:
            print(f"ERROR: {err}", file=sys.stderr)
        print(
            f"check_readme_claims: FAILED ({len(errors)} error(s))",
            file=sys.stderr,
        )
        return 1

    modes = []
    if run_fast:
        modes.append("fast")
    if run_headlines:
        modes.append("verify-headlines")
    if run_sync:
        modes.append("check-sync")
    print(f"check_readme_claims ({'+'.join(modes)}): OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
