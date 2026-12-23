#!/usr/bin/env python3
"""Check and generate LeanQbe barrel and subsystem hub modules.

Inspects tracked `.lean` files under `LeanQbe/` and validates or generates the
11 pure re-export barrel/hub files (`LeanQbe.lean`, `LeanQbeAmd64.lean`,
`LeanQbeArm64.lean`, `LeanQbeBootstrap0.lean`, and the 7 subsystem `*Hub.lean`
files), respecting the exact arch-isolation partition from `lakefile.toml` and
`scripts/check.sh`.

Usage:
  python3 -B scripts/sync_hubs.py --check [--strict] [--root .]
  python3 -B scripts/sync_hubs.py --write [--root .]
  python3 -B scripts/sync_hubs.py --list-hubs
  python3 -B scripts/sync_hubs.py --merge-driver BASE OURS THEIRS [PATH]
"""

from __future__ import annotations

import argparse
import re
import subprocess
import sys
import tomllib
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from lean_imports import (
    ALL_HUBS,
    ARISCA_ARM_PFX,
    ARISCA_X64_PFX,
    ARM_PFX,
    BARREL_PATHS,
    BITBLAST_ARM_PFX,
    BITBLAST_X64_PFX,
    BREP_ARM_PFX,
    BREP_X64_PFX,
    CEC_ARM_PFX,
    CEC_X64_PFX,
    FLINT_ARM_PFX,
    FLINT_X64_PFX,
    IMPORT_LINE_RE,
    KISSAT_ARM_PFX,
    KISSAT_X64_PFX,
    LEANKERNEL_AMD64_PFX,
    LEANKERNEL_ARM_PFX,
    NUMOPT_ARM_PFX,
    NUMOPT_X64_PFX,
    ROOT_LIBS,
    SUBSYSTEM_HUBS,
    VIBESAT_ARM_PFX,
    VIBESAT_X64_PFX,
    X64_PFX,
    ImportStmt,
    compute_import_closure,
    mod_to_rel_path,
    rel_path_to_mod,
    strip_comments_line,
)

HUB_PATHS: tuple[str, ...] = tuple(mod_to_rel_path(h).as_posix() for h in ALL_HUBS)

HUB_DOCSTRINGS: dict[str, str] = {
    "LeanQbe": (
        "/-! Root of the generic library. Imports neither `Kraken.X64` nor "
        "`Kraken.AArch64`. -/"
    ),
    "LeanQbeAmd64": (
        "/-! Root of the x64 library: imports `Kraken.X64` and "
        "`LeanQbe.T.Amd64.*` modules. -/"
    ),
    "LeanQbeArm64": (
        "/-!\nRoot of the AArch64 library: imports `Kraken.AArch64` and "
        "`LeanQbe.T.Arm64.*`\nmodules.\n-/"
    ),
    "LeanQbeBootstrap0": (
        "/-! Root of the optional Stage-A bootstrap compiler library "
        "(`LeanQbe.T.Bootstrap0.*`). -/"
    ),
    "LeanQbe.T.CoreHub": (
        "/-! Subsystem hub re-exporting core compiler IR, passes, lemmas, "
        "linking, and driver modules. -/"
    ),
    "LeanQbe.T.Wasm.Hub": (
        "/-! Subsystem hub re-exporting WebAssembly AST, decoder, lowering, and "
        "safety modules (`LeanQbe.T.Wasm.*`). -/"
    ),
    "LeanQbe.T.Frontend.C0.Hub": (
        "/-! Subsystem hub re-exporting C0 frontend modules "
        "(`LeanQbe.T.Frontend.C0.*`). -/"
    ),
    "LeanQbe.T.LeanLCNF.Hub": (
        "/-! Subsystem hub re-exporting LeanLCNF frontend and coverage "
        "modules. -/"
    ),
    "LeanQbe.T.FastInterp.Hub": (
        "/-!\nSubsystem hub re-exporting FastInterp VM, bytecode, compiler, and\n"
        "verified execution modules (`LeanQbe.T.FastInterp.*`).\n-/"
    ),
    "LeanQbe.T.Examples.Hub": (
        "/-! Subsystem hub re-exporting non-Kissat, non-Flint, non-XED example and\n"
        "benchmark program modules. -/"
    ),
    "LeanQbe.T.Examples.BRep.Hub": (
        "/-!\nSubsystem hub re-exporting arch-free verified B-Rep CAD kernel modules\n"
        "(`LeanQbe.T.Examples.BRep.*`, excluding `Amd64.*` and `Arm64.*`).\n-/"
    ),
    "LeanQbe.T.Examples.BoringSsl.Hub": (
        "/-!\nSubsystem hub re-exporting arch-free verified BoringSSL TLS 1.3 / libcrypto\n"
        "modules (`LeanQbe.T.Examples.BoringSsl.*`).\n-/"
    ),
    "LeanQbe.T.Examples.Flint.Hub": (
        "/-! Subsystem hub re-exporting verified FLINT/Calcium CAS modules "
        "(`LeanQbe.T.Examples.Flint.*`). -/"
    ),
    "LeanQbe.T.Examples.NumOpt.Hub": (
        "/-!\nSubsystem hub re-exporting arch-free verified NumOpt modules\n"
        "(`LeanQbe.T.Examples.NumOpt.*`, excluding `Amd64.*` and `Arm64.*`).\n-/"
    ),
    "LeanQbe.T.Examples.Quartz.Hub": (
        "/-!\nSubsystem hub re-exporting arch-free verified Quartz HDL, Bao1x,\n"
        "TinySilicon, and QuartzSim modules (`LeanQbe.T.Examples.Quartz.*`).\n-/"
    ),
    "LeanQbe.T.Examples.LeanKernel.Hub": (
        "/-!\nSubsystem hub re-exporting arch-free verified LeanKernel and SingleFile\n"
        "modules (`LeanQbe.T.Examples.LeanKernel.*`, excluding `Amd64.*` and `Arm64.*`).\n-/"
    ),
    "LeanQbe.T.Examples.Kissat.BaseHub": (
        "/-!\nSubsystem hub re-exporting Kissat Src, Proof, Ref, Build, "
        "Dimacs,\nSolver, and ExportCnf modules.\n-/"
    ),
}


def parse_barrel_text(
    text: str, label: str | Path = "<hub>"
) -> tuple[list[ImportStmt], list[str]]:
    """Validate that `text` is a pure re-export barrel/hub file."""
    imports: list[ImportStmt] = []
    errors: list[str] = []
    seen_module = False
    depth = 0
    seen_mods: set[str] = set()

    for lineno, raw_line in enumerate(text.splitlines(keepends=True), start=1):
        s, depth, _ = strip_comments_line(raw_line, depth)
        if not s:
            continue
        if s == "module":
            if seen_module:
                errors.append(f"{label}:{lineno}: duplicate `module` line")
            seen_module = True
            continue
        if s == "set_option autoImplicit false":
            continue
        m = IMPORT_LINE_RE.match(s)
        if m:
            vis, is_meta, is_all, mod = (
                m.group(1),
                m.group(2),
                m.group(3),
                m.group(4),
            )
            if vis != "public" or is_meta is not None or is_all is not None:
                errors.append(
                    f"{label}:{lineno}: hub import `{s}` must be plain "
                    f"`public import {mod}`"
                )
            if mod in seen_mods:
                errors.append(
                    f"{label}:{lineno}: duplicate import `{mod}`"
                )
            seen_mods.add(mod)
            imports.append(
                ImportStmt(
                    line=lineno,
                    module=mod,
                    is_public=(vis == "public"),
                    is_meta=(is_meta is not None),
                    is_all=(is_all is not None),
                )
            )
            continue
        errors.append(
            f"{label}:{lineno}: non-barrel statement in hub file: `{s}`"
        )
    if not seen_module:
        errors.append(f"{label}: missing `module` header")
    if depth != 0:
        errors.append(f"{label}: unclosed block comment")
    return imports, errors


def parse_barrel_file(path: Path) -> tuple[list[ImportStmt], list[str]]:
    """Validate that `path` is a pure re-export barrel/hub file."""
    return parse_barrel_text(path.read_text(encoding="utf-8"), path)


def _order_hub_imports(hub: str | None, mods: set[str]) -> list[str]:
    if hub == "LeanQbe":
        sub_order = {m: idx for idx, m in enumerate(SUBSYSTEM_HUBS)}
        return sorted(mods, key=lambda m: (sub_order.get(m, len(SUBSYSTEM_HUBS)), m))
    if hub in ("LeanQbeAmd64", "LeanQbeArm64") and "LeanQbe.T.CoreHub" in mods:
        return ["LeanQbe.T.CoreHub", *sorted(mods - {"LeanQbe.T.CoreHub"})]
    return sorted(mods)


def merge_barrel_texts(
    base_txt: str,
    ours_txt: str,
    theirs_txt: str,
    *,
    rel_path: str = "",
    hub: str | None = None,
) -> tuple[str | None, list[str]]:
    """Perform semantic 3-way set merge of pure-barrel hub files.

    Returns `(merged_text, errors)`. If any side has non-barrel statements
    (other than an empty `base_txt` in add/add conflicts), returns `(None, errors)`.
    """
    all_errs: list[str] = []
    if base_txt.strip():
        base_imps, base_errs = parse_barrel_text(base_txt, f"{rel_path or 'hub'}:base")
        all_errs.extend(base_errs)
    else:
        base_imps = []
    ours_imps, ours_errs = parse_barrel_text(ours_txt, f"{rel_path or 'hub'}:ours")
    all_errs.extend(ours_errs)
    theirs_imps, theirs_errs = parse_barrel_text(theirs_txt, f"{rel_path or 'hub'}:theirs")
    all_errs.extend(theirs_errs)
    if all_errs:
        return None, all_errs

    base_set = {i.module for i in base_imps}
    ours_set = {i.module for i in ours_imps}
    theirs_set = {i.module for i in theirs_imps}
    merged_set = ((ours_set | theirs_set) - (base_set - ours_set) - (base_set - theirs_set))

    hub_name = hub
    if hub_name is None and rel_path:
        cand = rel_path_to_mod(Path(rel_path))
        if cand in HUB_DOCSTRINGS:
            hub_name = cand

    ordered = _order_hub_imports(hub_name, merged_set)
    if hub_name in HUB_DOCSTRINGS:
        return render_hub(hub_name, ordered), []

    doc_match = re.search(r"/-!.*?-/", ours_txt, flags=re.DOTALL)
    doc = doc_match.group(0) if doc_match else "/-! Auto-merged pure re-export hub. -/"
    lines: list[str] = ["module", ""]
    for mod in ordered:
        lines.append(f"public import {mod}")
    lines.extend(["", "set_option autoImplicit false", "", doc, ""])
    return "\n".join(lines), []


def run_merge_driver(args: list[str]) -> int:
    """Git custom merge driver (`merge.leanqbe-hub.driver`) entrypoint: `BASE OURS THEIRS [PATH]`."""
    if len(args) not in (3, 4):
        print(
            "ERROR: --merge-driver requires 3 or 4 args: BASE OURS THEIRS [PATH]",
            file=sys.stderr,
        )
        return 2
    base_p, ours_p, theirs_p = Path(args[0]), Path(args[1]), Path(args[2])
    rel_path = args[3] if len(args) == 4 else ""
    merged, errs = merge_barrel_texts(
        base_p.read_text(encoding="utf-8"),
        ours_p.read_text(encoding="utf-8"),
        theirs_p.read_text(encoding="utf-8"),
        rel_path=rel_path,
    )
    if merged is not None:
        ours_p.write_text(merged, encoding="utf-8")
        return 0
    fallback = subprocess.run(
        ["git", "merge-file", str(ours_p), str(base_p), str(theirs_p)],
        check=False,
    )
    if errs and fallback.returncode != 0:
        for e in errs[:5]:
            print(f"sync_hubs --merge-driver fallback ({e})", file=sys.stderr)
    return fallback.returncode if fallback.returncode != 0 else 1


ARCH_CORE_EXCLUDE_RE = re.compile(
    r"^(?:Aiger(?:Witness|Bmc)Cert.*|Arisca(?:Cert.*)?|Bitblast(?:FidelityParam|PlanFidelity|Arisca(?:Native)?Cert|KbNv.*)"
    r"|Cec(?:FrontDoor(?:19)?)?(?:Cert.*|Hyb(?:Guest)?Cert.*|NvTier2.*)?|Determinism"
    r"|Examples\.Native(?:AriscaCheck|AriscaWasm.*|BvSolve.*|Cec.*|CheckCoreExt.*|HmacHkdf)|Kissat.*|LcnfC0.*Cert.*)$"
)

CORE_LIBS: tuple[str, ...] = (
    "LeanQbeCore",
    "LeanQbeAmd64Core",
    "LeanQbeArm64Core",
)


def _expand_lib_seeds(entry: dict[str, object], tracked: dict[str, Path]) -> list[str]:
    """Expand `roots` and `globs` of a `lakefile.toml` `lean_lib` entry to module names."""
    seeds: list[str] = []
    seen: set[str] = set()
    for field in ("roots", "globs"):
        vals = entry.get(field, [])
        if not isinstance(vals, list):
            continue
        for pat in vals:
            if not isinstance(pat, str):
                continue
            if pat.endswith(".*"):
                base = pat[:-2]
                pfx = base + "."
                matched = sorted(m for m in tracked if m == base or m.startswith(pfx))
            elif pat.endswith(".+"):
                pfx = pat[:-1]
                matched = sorted(m for m in tracked if m.startswith(pfx))
            else:
                matched = [pat]
            for mod in matched:
                if mod not in seen:
                    seen.add(mod)
                    seeds.append(mod)
    return seeds


def check_core_lib_isolation(
    root: Path,
    tracked: dict[str, Path],
    import_cache: dict[str, list[ImportStmt]],
) -> list[str]:
    """Verify `*Core` libraries have 0 Kissat modules in their transitive closures."""
    lakefile = root / "lakefile.toml"
    if not lakefile.is_file():
        return []
    data = tomllib.loads(lakefile.read_text(encoding="utf-8"))
    entries = {entry.get("name"): entry for entry in data.get("lean_lib", [])}
    errors: list[str] = []
    for lib_name in CORE_LIBS:
        entry = entries.get(lib_name)
        if not entry:
            continue
        seeds = _expand_lib_seeds(entry, tracked)
        if not seeds:
            continue
        closure = compute_import_closure(seeds, root, import_cache=import_cache)
        bad_kissat = sorted(m for m in closure if "kissat" in m.lower())
        if bad_kissat:
            errors.append(
                f"lakefile.toml {lib_name} closure leaks {len(bad_kissat)} Kissat "
                f"module(s): {', '.join(bad_kissat[:5])}"
            )
    return errors


def verify_lakefile(
    root: Path, tracked: dict[str, Path] | None = None
) -> list[str]:
    """Verify `lakefile.toml` root libraries and arch core globs."""
    lakefile = root / "lakefile.toml"
    if not lakefile.is_file():
        return ["missing lakefile.toml"]
    data = tomllib.loads(lakefile.read_text(encoding="utf-8"))
    entries = {entry.get("name"): entry for entry in data.get("lean_lib", [])}
    missing = [lib for lib in ROOT_LIBS if lib not in entries]
    if missing:
        return [f"lakefile.toml missing [[lean_lib]] target(s): {', '.join(missing)}"]
    errors: list[str] = []
    if tracked and any(m.startswith("LeanQbe.T.Examples.Xed.") for m in tracked):
        if "LeanQbeXed" not in entries:
            errors.append("lakefile.toml missing [[lean_lib]] target: LeanQbeXed")
        elif "LeanQbeXed" in data.get("defaultTargets", []):
            errors.append("lakefile.toml LeanQbeXed must not be in defaultTargets")
    if tracked and any(m.startswith("LeanQbe.T.Rv32.") for m in tracked):
        if "LeanQbeRv32" not in entries:
            errors.append("lakefile.toml missing [[lean_lib]] target: LeanQbeRv32")
        elif "LeanQbeRv32" in data.get("defaultTargets", []):
            errors.append("lakefile.toml LeanQbeRv32 must not be in defaultTargets")
    if tracked and any(m.startswith("LeanQbe.Bedrock2.") for m in tracked):
        if "LeanQbeBedrock2" not in entries:
            errors.append("lakefile.toml missing [[lean_lib]] target: LeanQbeBedrock2")
        elif "LeanQbeBedrock2" in data.get("defaultTargets", []):
            errors.append("lakefile.toml LeanQbeBedrock2 must not be in defaultTargets")
    core_entry = entries.get("LeanQbeCore")
    if core_entry:
        for field in ("roots", "globs"):
            vals = core_entry.get(field, [])
            if isinstance(vals, list):
                for bad_pat in ("LeanQbe.T.Examples.Hub", "LeanQbe.T.Examples.Kissat"):
                    if any(
                        v == bad_pat or (isinstance(v, str) and v.startswith(bad_pat + "."))
                        for v in vals
                    ):
                        errors.append(
                            f"lakefile.toml LeanQbeCore.{field} must not include `{bad_pat}`"
                        )
    if tracked:
        for lib_name, pfx in (
            ("LeanQbeAmd64Core", "LeanQbe.T.Amd64."),
            ("LeanQbeArm64Core", "LeanQbe.T.Arm64."),
        ):
            entry = entries.get(lib_name)
            if not entry:
                continue
            globs = entry.get("globs", [])
            if not isinstance(globs, list) or not globs:
                continue
            expanded = _expand_lib_seeds(entry, tracked)
            glob_set = set(expanded)
            want = {
                mod
                for mod in tracked
                if mod.startswith(pfx)
                and not ARCH_CORE_EXCLUDE_RE.match(mod[len(pfx):])
            }
            if not want:
                continue
            missing_globs = sorted(want - glob_set)
            stale_globs = sorted(
                g for g in globs if not g.endswith((".*", ".+")) and g not in tracked
            )
            empty_wildcards = sorted(
                g
                for g in globs
                if g.endswith((".*", ".+"))
                and not _expand_lib_seeds({"globs": [g]}, tracked)
            )
            excluded_matched = sorted(
                mod
                for mod in glob_set
                if mod.startswith(pfx) and ARCH_CORE_EXCLUDE_RE.match(mod[len(pfx):])
            )
            if missing_globs:
                errors.append(
                    f"lakefile.toml {lib_name}.globs missing module(s): "
                    + ", ".join(missing_globs)
                )
            if stale_globs:
                errors.append(
                    f"lakefile.toml {lib_name}.globs has non-existent module(s): "
                    + ", ".join(stale_globs)
                )
            if empty_wildcards:
                errors.append(
                    f"lakefile.toml {lib_name}.globs wildcard(s) match no modules: "
                    + ", ".join(empty_wildcards)
                )
            if excluded_matched:
                errors.append(
                    f"lakefile.toml {lib_name}.globs matched excluded cert/Kissat module(s): "
                    + ", ".join(excluded_matched)
                )
    return errors


def list_tracked_lean_modules(root: Path) -> dict[str, Path]:
    """Return `{module_name: abs_path}` for tracked `.lean` files under `LeanQbe/`."""
    inside_git = subprocess.run(
        ["git", "-C", str(root), "rev-parse", "--is-inside-work-tree"],
        capture_output=True,
        text=True,
        check=False,
    )
    rel_paths: list[Path] = []
    if inside_git.returncode == 0 and inside_git.stdout.strip() == "true":
        res = subprocess.run(
            ["git", "-C", str(root), "ls-files", "--cached", "-z", "--", "LeanQbe"],
            capture_output=True,
            check=True,
        )
        for raw in res.stdout.split(b"\0"):
            if not raw:
                continue
            rel = Path(raw.decode("utf-8"))
            if rel.suffix == ".lean":
                rel_paths.append(rel)
    else:
        lean_dir = root / "LeanQbe"
        if lean_dir.is_dir():
            for p in sorted(lean_dir.rglob("*.lean")):
                rel_paths.append(p.relative_to(root))

    out: dict[str, Path] = {}
    for rel in sorted(set(rel_paths)):
        out[rel_path_to_mod(rel)] = root / rel
    return out


# Standalone verified FastInterp benchmark executable root under `LeanQbe/T/` that imports
# solver instances (`SolverInstances` / `Kissat` / `Wasm`). Routed to `LeanQbe.T.Examples.Hub`
# instead of `LeanQbe.T.CoreHub` so `CoreHub` stays free of `Wasm.*` and `Examples.Kissat.*`
# while preserving full `LeanQbe.lean` reachability (`_common.check_import_closures`).
EXAMPLE_EXE_MODULES: frozenset[str] = frozenset(
    {
        "LeanQbe.T.FastInterp.BenchMain",
    }
)


def classify_module(mod: str) -> str | None:
    """Assign a tracked `LeanQbe.*` module to its exact hub/barrel partition."""
    if mod in SUBSYSTEM_HUBS:
        return None
    if mod.startswith("LeanQbe.Claims."):
        return None
    if mod.startswith("LeanQbe.Bedrock2."):
        return None
    if mod.startswith("LeanQbe.T.Examples.Xed."):
        return None
    if mod.startswith("LeanQbe.T.Rv32."):
        return None
    if mod in EXAMPLE_EXE_MODULES:
        return "LeanQbe.T.Examples.Hub"
    if mod.startswith((
        "LeanQbe.T.Amd64.", *KISSAT_X64_PFX, *BITBLAST_X64_PFX, *ARISCA_X64_PFX,
        *VIBESAT_X64_PFX, *CEC_X64_PFX, *LEANKERNEL_AMD64_PFX, *NUMOPT_X64_PFX, *FLINT_X64_PFX,
        *BREP_X64_PFX,
    )):
        return "LeanQbeAmd64"
    if mod.startswith((
        "LeanQbe.T.Arm64.", *KISSAT_ARM_PFX, *BITBLAST_ARM_PFX, *ARISCA_ARM_PFX,
        *VIBESAT_ARM_PFX, *CEC_ARM_PFX, *LEANKERNEL_ARM_PFX, *NUMOPT_ARM_PFX, *FLINT_ARM_PFX,
        *BREP_ARM_PFX,
    )):
        return "LeanQbeArm64"
    if mod.startswith("LeanQbe.T.Wasm."):
        return "LeanQbe.T.Wasm.Hub"
    if mod == "LeanQbe.T.Frontend.C0" or mod.startswith("LeanQbe.T.Frontend.C0."):
        return "LeanQbe.T.Frontend.C0.Hub"
    if mod.startswith("LeanQbe.T.LeanLCNF."):
        return "LeanQbe.T.LeanLCNF.Hub"
    if mod.startswith("LeanQbe.T.FastInterp."):
        return "LeanQbe.T.FastInterp.Hub"
    if mod.startswith("LeanQbe.T.Examples.Kissat."):
        return "LeanQbe.T.Examples.Kissat.BaseHub"
    if mod.startswith("LeanQbe.T.Examples.BRep."):
        return "LeanQbe.T.Examples.BRep.Hub"
    if mod.startswith("LeanQbe.T.Examples.BoringSsl."):
        return "LeanQbe.T.Examples.BoringSsl.Hub"
    if mod.startswith("LeanQbe.T.Examples.Flint."):
        return "LeanQbe.T.Examples.Flint.Hub"
    if mod.startswith("LeanQbe.T.Examples.NumOpt."):
        return "LeanQbe.T.Examples.NumOpt.Hub"
    if mod.startswith("LeanQbe.T.Examples.Quartz."):
        return "LeanQbe.T.Examples.Quartz.Hub"
    if mod.startswith("LeanQbe.T.Examples.LeanKernel."):
        return "LeanQbe.T.Examples.LeanKernel.Hub"
    if mod.startswith("LeanQbe.T.Examples."):
        return "LeanQbe.T.Examples.Hub"
    if mod.startswith("LeanQbe.T.Bootstrap0."):
        return "LeanQbeBootstrap0"
    if mod.startswith("LeanQbe.T."):
        return "LeanQbe.T.CoreHub"
    return "E1_FORBIDDEN"


def compute_closure(
    root_mod: str,
    root: Path,
    import_cache: dict[str, list[ImportStmt]],
) -> set[str]:
    """Compute transitive import closure of `root_mod` across local files."""
    return compute_import_closure([root_mod], root, import_cache=import_cache)


ARCH_FORBIDDEN: dict[str, tuple[str, tuple[str, ...]]] = {
    "LeanQbeAmd64": ("x64", ARM_PFX),
    "LeanQbeBootstrap0": ("x64", ARM_PFX),
    "LeanQbeArm64": ("Arm64", X64_PFX),
}


def check_isolation(hub: str, closure: set[str]) -> list[str]:
    """Enforce arch isolation invariants on `closure`."""
    errors: list[str] = []
    if hub in ("LeanQbe", *SUBSYSTEM_HUBS):
        bad = sorted(m for m in closure if m.startswith((*X64_PFX, *ARM_PFX)))
        if bad:
            errors.append(
                f"{hub}: generic closure leaks arch module(s): "
                + ", ".join(bad[:5])
            )
        return errors

    if hub in ARCH_FORBIDDEN:
        label, opp_prefixes = ARCH_FORBIDDEN[hub]
        opp_name = "Arm64" if label == "x64" else "x64"
        bad_arch = sorted(m for m in closure if m.startswith(opp_prefixes))
        if bad_arch:
            errors.append(
                f"{hub}: {label} closure leaks {opp_name} module(s): "
                + ", ".join(bad_arch[:5])
            )
    return errors


def build_partitions(
    tracked: dict[str, Path],
) -> tuple[dict[str, list[str]], list[str]]:
    """Partition all tracked `LeanQbe.*` modules into their designated hubs."""
    partitions: dict[str, list[str]] = {h: [] for h in ALL_HUBS if h != "LeanQbe"}
    errors: list[str] = []
    for mod in sorted(tracked):
        dest = classify_module(mod)
        if dest is None:
            continue
        if dest == "E1_FORBIDDEN":
            errors.append(
                f"untyped E1 module outside LeanQbe/T/: {mod_to_rel_path(mod)}"
            )
            continue
        partitions[dest].append(mod)
    return partitions, errors


def expected_direct_imports(
    hub: str, partitions: dict[str, list[str]]
) -> list[str]:
    """Return canonical sorted direct imports for `hub`."""
    if hub == "LeanQbe":
        return list(SUBSYSTEM_HUBS)
    if hub in ("LeanQbeAmd64", "LeanQbeArm64"):
        return ["LeanQbe.T.CoreHub", *sorted(partitions[hub])]
    return sorted(partitions[hub])


def render_hub(hub: str, imports: list[str]) -> str:
    """Render deterministic canonical Lean source text for `hub`."""
    lines: list[str] = ["module", ""]
    for mod in imports:
        lines.append(f"public import {mod}")
    lines.extend(["", "set_option autoImplicit false", "", HUB_DOCSTRINGS[hub], ""])
    return "\n".join(lines)


def run_check(root: Path, strict: bool) -> int:
    """Verify all 11 hub/barrel files against tracked modules and invariants."""
    tracked = list_tracked_lean_modules(root)
    errors = verify_lakefile(root, tracked)
    partitions, part_errors = build_partitions(tracked)
    errors.extend(part_errors)

    import_cache: dict[str, list[ImportStmt]] = {}
    summary: list[str] = []

    for hub in ALL_HUBS:
        hub_path = root / mod_to_rel_path(hub)
        if not hub_path.is_file():
            errors.append(f"missing hub file: {mod_to_rel_path(hub)}")
            continue
        direct_imps, parse_errs = parse_barrel_file(hub_path)
        errors.extend(parse_errs)
        import_cache[hub] = direct_imps
        direct_mods = [imp.module for imp in direct_imps]
        direct_set = set(direct_mods)

        if hub == "LeanQbe":
            want = set(SUBSYSTEM_HUBS)
            missing = sorted(want - direct_set)
            extra = sorted(direct_set - want)
            if missing:
                errors.append(f"{hub}: missing subsystem hub(s): {', '.join(missing)}")
            if extra:
                errors.append(f"{hub}: unexpected direct import(s): {', '.join(extra)}")
        else:
            if hub in ("LeanQbeAmd64", "LeanQbeArm64"):
                if "LeanQbe.T.CoreHub" not in direct_set:
                    errors.append(
                        f"{hub}: missing required `public import LeanQbe.T.CoreHub`"
                    )
                allowed_base = {"LeanQbe.T.CoreHub"}
            else:
                allowed_base = set()
            for mod in direct_mods:
                if mod in allowed_base:
                    continue
                if mod not in tracked:
                    errors.append(
                        f"{hub}: extra/non-existent tracked module `{mod}`"
                    )
                    continue
                owner = classify_module(mod)
                if owner != hub:
                    errors.append(
                        f"{hub}: misplaced module `{mod}` (belongs to `{owner}`)"
                    )

            closure = compute_closure(hub, root, import_cache)
            missing_cov = [m for m in partitions[hub] if m not in closure]
            if missing_cov:
                errors.append(
                    f"{hub}: missing {len(missing_cov)} module(s) from closure: "
                    + ", ".join(missing_cov[:8])
                )
            errors.extend(check_isolation(hub, closure))

        if strict:
            want_txt = render_hub(hub, expected_direct_imports(hub, partitions))
            got_txt = hub_path.read_text(encoding="utf-8")
            if got_txt != want_txt:
                errors.append(
                    f"{hub}: non-canonical direct imports/formatting (--strict)"
                )

        summary.append(f"{hub} ({len(direct_mods)} direct)")

    errors.extend(check_core_lib_isolation(root, tracked, import_cache))

    if errors:
        for err in errors:
            print(f"FAIL: {err}", file=sys.stderr)
        print(
            f"sync_hubs --check: FAILED ({len(errors)} error(s))",
            file=sys.stderr,
        )
        return 1

    print(
        f"sync_hubs --check: OK ({len(ALL_HUBS)} hubs, "
        f"{len(tracked)} tracked modules): " + ", ".join(summary)
    )
    return 0


def run_write(root: Path) -> int:
    """Regenerate all 11 hub/barrel files deterministically from tracked files."""
    errors = verify_lakefile(root)
    tracked = list_tracked_lean_modules(root)
    partitions, part_errors = build_partitions(tracked)
    errors.extend(part_errors)
    if errors:
        for err in errors:
            print(f"FAIL: {err}", file=sys.stderr)
        return 1

    updated = 0
    for hub in ALL_HUBS:
        hub_path = root / mod_to_rel_path(hub)
        hub_path.parent.mkdir(parents=True, exist_ok=True)
        imps = expected_direct_imports(hub, partitions)
        new_txt = render_hub(hub, imps)
        old_txt = hub_path.read_text(encoding="utf-8") if hub_path.is_file() else None
        if old_txt != new_txt:
            hub_path.write_text(new_txt, encoding="utf-8")
            updated += 1
            print(f"UPDATED {mod_to_rel_path(hub)} ({len(imps)} imports)")
        else:
            print(f"OK      {mod_to_rel_path(hub)} ({len(imps)} imports)")

    print(f"sync_hubs --write: {updated}/{len(ALL_HUBS)} hub file(s) updated")
    return 0


def default_root() -> Path:
    """Resolve repo root, preferring cwd when inside a checkout copy."""
    cwd = Path.cwd()
    if (cwd / "lakefile.toml").is_file() and (cwd / "LeanQbe").is_dir():
        return cwd
    return Path(__file__).resolve().parent.parent


def main(argv: list[str] | None = None) -> int:
    """CLI entrypoint for `sync_hubs.py`."""
    ap = argparse.ArgumentParser(
        description="Check or generate LeanQbe barrel and subsystem hub files."
    )
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument(
        "--check",
        action="store_true",
        help="Validate hub files against tracked modules and exit 0/1.",
    )
    mode.add_argument(
        "--write",
        action="store_true",
        help="Deterministically write sorted pure re-export hub files.",
    )
    mode.add_argument(
        "--list-hubs",
        action="store_true",
        help="Print the repo-relative paths of all 11 generated hub files and exit.",
    )
    mode.add_argument(
        "--merge-driver",
        nargs="+",
        metavar="ARG",
        help="Git 3-way custom merge driver: BASE OURS THEIRS [PATH].",
    )
    ap.add_argument(
        "--strict",
        action="store_true",
        help="With --check, require byte-identical canonical sorted output.",
    )
    ap.add_argument(
        "--root",
        default=None,
        help="Repository root (default: cwd if LeanQbe checkout, else script parent).",
    )
    args = ap.parse_args(argv)
    if args.list_hubs:
        for hp in HUB_PATHS:
            print(hp)
        return 0
    if args.merge_driver is not None:
        return run_merge_driver(args.merge_driver)
    root = Path(args.root).resolve() if args.root else default_root()

    if args.check:
        return run_check(root, strict=args.strict)
    return run_write(root)


if __name__ == "__main__":
    sys.exit(main())
