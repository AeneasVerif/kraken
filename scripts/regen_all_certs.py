#!/usr/bin/env python3
"""Unified dual-arch Oracle, CrossOracle, Build Seg, KissatFidelityObj & DetReloc driver (`P0-07`).

Accelerates WS5 compiler and WS2/Kissat C0 performance PRs by automating single-window regeneration
and `<1s` dual-arch (`Amd64` + `Arm64`) parity/drift verification across:
  1. `kissat-plans`        : `Oracle/<S>.lean` inline plans, `Inl/<S>/Exports.lean`, `manifest.json`
  2. `kissat-oracle`       : `Inl/CrossOracleS00..S<NN>.lean` + `Oracle/{Amd64,Arm64}/<S>.lean` +
                             `profile_merged.json` (parallelized via `Task.spawn`)
  3. `kissat-segs`         : `Build/{Inl,Amd64,Arm64}/*` (`gen_build_segs.py` + stale heavy cleanup)
  4. `kissat-fidelity-obj` : `Build/{Amd64,Arm64}/FEmitData.lean` +
                             `T/{Amd64,Arm64}/KissatFidelityObj{,S0..S7}.lean` (`20` files)
  5. `kissat-detreloc`     : `Kissat/DetReloc/{Check01..12,All}.lean` (`inferBlockHints` +
                             symbol-keyed entry wrappers, `0` positional `fns[i]` indices)
  6. `downstream`          : dual-arch `GenOracle` targets (`arisca` + `Ext`, `bitblast`, `cec`,
                             `cec-art`, `cec-frontdoor`, `vibesat`, `lcnf-c0`)

Usage examples:
  # Fast (<1s) dual-arch structural, CrossOracle, DetReloc, and byte-exact KissatFidelityObj check:
  python3 scripts/regen_all_certs.py --check

  # Regenerate FEmitData + KissatFidelityObj{,S0..S7} across Amd64 & Arm64:
  python3 scripts/regen_all_certs.py --stage kissat-fidelity-obj

  # Full Kissat dual-arch regeneration (Plans + CrossOracle + Oracles + Segs + FidelityObj + DetReloc):
  python3 scripts/regen_all_certs.py --stage kissat

  # Regenerate everything including downstream solvers + sync hubs:
  python3 scripts/regen_all_certs.py --stage all
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path

_SCRIPT_DIR = Path(__file__).resolve().parent
if str(_SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPT_DIR))

import gen_build_segs as gbs  # noqa: E402

MAX_COL = 100
MAX_CROSS_SHARD_LINES = 1500
MAX_CROSS_SHARD_BYTES = 256 * 1024

DEFAULT_FIDELITY_SHARDS: tuple[tuple[str, ...], ...] = (
    (
        "Float64",
        "Dimacs",
        "Limits",
        "Arena",
        "Watch",
        "Heap",
        "Backtrack",
        "Clause",
        "Tiers",
        "Bump",
        "Internal",
        "PropSearch",
        "Parse",
    ),
    (
        "Collect",
        "Compact",
        "Reduce",
        "Deduce",
        "Minimize",
        "Learn",
        "Analyze",
        "Decide",
        "Restart",
        "Extend",
        "Lucky",
    ),
    ("Vivify", "Backbone", "Transitive", "Substitute", "Dense"),
    ("Congruence",),
    ("Kitten", "Sweep"),
    ("Forward", "Gates"),
    ("Definition",),
    ("Eliminate", "Factor", "Reorder", "Probe", "Walk", "Search"),
)

DOWNSTREAM_TARGETS: tuple[str, ...] = (
    "arisca",
    "bitblast",
    "cec",
    "cec-art",
    "cec-frontdoor",
    "vibesat",
    "lcnf-c0",
)

ARCH_TO_SCRIPT: dict[str, str] = {
    "common": "scripts/GenOracleCommon.lean",
    "x64": "scripts/GenOracleX64.lean",
    "arm64": "scripts/GenOracleArm64.lean",
}

ARCH_TO_EXE: dict[str, str] = {
    "common": "gen_oracle_common",
    "x64": "gen_oracle_x64",
    "arm64": "gen_oracle_arm64",
}

INTERPRETED_BUILD_LIBS: tuple[str, ...] = (
    "LeanQbeTest.T.SegCertOracleCommon",
    "LeanQbeTest.T.SegCertCrossOracle",
    "LeanQbeTest.T.SegCertOracleDriver",
    "LeanQbeTest.T.DetRelocOracle",
    "LeanQbeTest.T.KissatOracleSegs",
)

HINT_DEF_RE = re.compile(r"@\[expose\]\s+def\s+hint_([A-Za-z0-9_]+)\s*:")
EXT_DEF_RE = re.compile(r"@\[expose\]\s+def\s+ext_([A-Za-z0-9_]+)\s*:")
EXCLUDE_RE = re.compile(r"\(exclude\s*:=\s*\[(.*?)\]\)", re.S)
CROSS_IMPORT_RE = re.compile(
    r"^public\s+import\s+LeanQbe\.T\.Examples\.Kissat\.Build\.Inl\.(CrossOracleS\d+)\s*$", re.M
)
CROSS_REF_RE = re.compile(r"\b(CrossOracleS\d+)\.(cd_(?:x64|arm)_[A-Za-z0-9_]+)\b")
CROSS_DEF_RE = re.compile(r"^@\[expose\]\s+def\s+(cd_(?:x64|arm)_[A-Za-z0-9_]+)\s*:\s*List\s+Nat\s*:=", re.M)
C0_FN_LIST_RE = re.compile(r"\bdef\s+fns\s*:\s*List\s+Fn\s*:=\s*\[(.*?)\]", re.S)
C0_FN_SYM_RE = re.compile(r'"([A-Za-z0-9_]+)"')
SIG_ENTRY_RE = re.compile(r'\(\s*"([A-Za-z0-9_]+)"\s*,')
FN_HINT_REF_RE = re.compile(r"\(hints\s*:=\s*[^)]*\.hint_([A-Za-z0-9_]+)\)")
FNG_STEM_RE = re.compile(r"^FnG(\d+)$")


@dataclass(frozen=True)
class KissatLayoutSnapshot:
    """Live snapshot of Kissat subsystems, ordered functions, and per-ISA heavy splits."""

    subsystems: tuple[str, ...]
    seg_fns: dict[str, tuple[str, ...]]
    seg_heavy: dict[str, tuple[str, ...]]
    seg_heavy_mods: dict[str, tuple[str, ...]]
    seg_heavy_fn_map: dict[str, dict[str, str]]

    @property
    def total_fns(self) -> int:
        return sum(len(self.seg_fns[s]) for s in self.subsystems)


# ---------------------------------------------------------------------------
# 1. Snapshot Loading & Shard Partitioning
# ---------------------------------------------------------------------------


def _scan_heavy_sub_dir(
    sub_dir: Path, heavy: tuple[str, ...]
) -> tuple[dict[str, str], tuple[str, ...], list[str]]:
    """Inspect on-disk `Build/<Arch>/<Sub>/*.lean` leaves (`<Fn>.lean` and/or `FnG*.lean`).

    Returns `(fn_to_mod_stem, ordered_unique_mod_stems, errors)`.
    """
    heavy_set = set(heavy)
    ident_to_fn = {gbs.to_lean_ident(fn): fn for fn in heavy}
    fn_to_mod: dict[str, str] = {}
    errs: list[str] = []
    if not sub_dir.is_dir():
        if heavy:
            errs.append(f"missing directory for {len(heavy)} excluded heavy fn(s)")
        return fn_to_mod, tuple(gbs.to_lean_ident(fn) for fn in heavy), errs

    actual_files = sorted(sub_dir.glob("*.lean"))
    if not heavy:
        if actual_files:
            errs.append(
                f"on-disk fn_cert! leaves {[p.name for p in actual_files]} != expected []"
            )
        return fn_to_mod, (), errs

    orphan_files: list[str] = []
    dup_fns: list[str] = []
    stale_fn_refs: list[str] = []
    for p in actual_files:
        txt = p.read_text(encoding="utf-8")
        refs = FN_HINT_REF_RE.findall(txt)
        if not refs:
            # Lightweight stub fixture compatibility (e.g. single-fn `<FnId>.lean` in unit tests).
            if not FNG_STEM_RE.match(p.stem) and p.stem in ident_to_fn:
                refs = [ident_to_fn[p.stem]]
            else:
                orphan_files.append(p.name)
                continue
        for fn in refs:
            if fn not in heavy_set:
                stale_fn_refs.append(f"{p.name}:{fn}")
            elif fn in fn_to_mod:
                dup_fns.append(f"{fn} ({fn_to_mod[fn]} vs {p.stem})")
            else:
                fn_to_mod[fn] = p.stem

    missing_fns = [fn for fn in heavy if fn not in fn_to_mod]
    if orphan_files or stale_fn_refs or dup_fns or missing_fns:
        details: list[str] = []
        if orphan_files:
            details.append(f"orphan={orphan_files}")
        if stale_fn_refs:
            details.append(f"stale_refs={stale_fn_refs}")
        if dup_fns:
            details.append(f"dup={dup_fns}")
        if missing_fns:
            details.append(f"missing={missing_fns}")
        errs.append(f"on-disk fn_cert! leaves mismatch ({', '.join(details)})")

    ordered_mods: list[str] = []
    for fn in heavy:
        m_stem = fn_to_mod.get(fn, gbs.to_lean_ident(fn))
        if m_stem not in ordered_mods:
            ordered_mods.append(m_stem)
    return fn_to_mod, tuple(ordered_mods), errs


def load_kissat_snapshot(root: Path, arch_dir: str = "Amd64") -> KissatLayoutSnapshot:
    """Load ordered Kissat subsystems, per-subsystem fn names, and `exclude` heavy splits."""
    src_full = root / "LeanQbe/T/Examples/Kissat/Src/Full.lean"
    subs = tuple(gbs.parse_src_full_subsystems(src_full))
    seg_fns: dict[str, tuple[str, ...]] = {}
    seg_heavy: dict[str, tuple[str, ...]] = {}
    seg_heavy_mods: dict[str, tuple[str, ...]] = {}
    seg_heavy_fn_map: dict[str, dict[str, str]] = {}
    for sub in subs:
        oracle_p = root / f"LeanQbe/T/Examples/Kissat/Build/Oracle/{arch_dir}/{sub}.lean"
        if not oracle_p.is_file():
            raise ValueError(f"missing Kissat oracle file: {oracle_p}")
        otxt = oracle_p.read_text(encoding="utf-8")
        fns = tuple(HINT_DEF_RE.findall(otxt))
        if not fns:
            raise ValueError(f"no `hint_<fn>` definitions found in {oracle_p}")
        seg_fns[sub] = fns

        build_p = root / f"LeanQbe/T/Examples/Kissat/Build/{arch_dir}/{sub}.lean"
        if not build_p.is_file():
            raise ValueError(f"missing Kissat build segment file: {build_p}")
        btxt = build_p.read_text(encoding="utf-8")
        m = EXCLUDE_RE.search(btxt)
        heavy = tuple(re.findall(r'"([^"]+)"', m.group(1))) if m else ()
        seg_heavy[sub] = heavy
        sub_dir = root / f"LeanQbe/T/Examples/Kissat/Build/{arch_dir}/{sub}"
        fn_map, mods, _ = _scan_heavy_sub_dir(sub_dir, heavy)
        seg_heavy_mods[sub] = mods
        seg_heavy_fn_map[sub] = fn_map
    return KissatLayoutSnapshot(
        subsystems=subs,
        seg_fns=seg_fns,
        seg_heavy=seg_heavy,
        seg_heavy_mods=seg_heavy_mods,
        seg_heavy_fn_map=seg_heavy_fn_map,
    )


def partition_fidelity_shards(subsystems: tuple[str, ...]) -> list[tuple[str, ...]]:
    """Partition `subsystems` into 8 `KissatFidelityObjS0..S7` groups (preserving canonical V2)."""
    default_flat = tuple(s for grp in DEFAULT_FIDELITY_SHARDS for s in grp)
    if subsystems == default_flat:
        return list(DEFAULT_FIDELITY_SHARDS)
    known_map = {s: idx for idx, grp in enumerate(DEFAULT_FIDELITY_SHARDS) for s in grp}
    buckets: list[list[str]] = [[] for _ in range(8)]
    for s in subsystems:
        b_idx = known_map.get(s, 7)
        buckets[b_idx].append(s)
    non_empty = [tuple(b) for b in buckets if b]
    if len(non_empty) == 8:
        return non_empty
    # Fallback balanced 8-way partition for arbitrary custom subsystem lists
    eff = min(8, len(subsystems))
    base, rem = divmod(len(subsystems), eff)
    out: list[tuple[str, ...]] = []
    pos = 0
    for idx in range(eff):
        sz = base + (1 if idx < rem else 0)
        out.append(subsystems[pos : pos + sz])
        pos += sz
    return out


# ---------------------------------------------------------------------------
# 2. Deterministic `FEmitData` & `KissatFidelityObj{,S0..S7}` Generator
# ---------------------------------------------------------------------------


def _seg_run_details(
    snap: KissatLayoutSnapshot, dir_nm: str, seg: str
) -> list[tuple[str, str, tuple[str, ...]]]:
    """Return ordered `('seg'|'part'|'heavy', cert_expr, fn_tuple)` runs for `seg`."""
    fns = snap.seg_fns[seg]
    heavy = snap.seg_heavy[seg]
    if not heavy:
        return [("seg", f"{dir_nm}.{seg}.cert", fns)]
    heavy_set = set(heavy)
    out: list[tuple[str, str, tuple[str, ...]]] = []
    part_idx = 0
    cur_fns: list[str] = []
    for fn in fns:
        if fn in heavy_set:
            if cur_fns:
                out.append(("part", f"{dir_nm}.{seg}.cert.part{part_idx}", tuple(cur_fns)))
                part_idx += 1
                cur_fns = []
            fn_id = gbs.to_lean_ident(fn)
            out.append(("heavy", f"{dir_nm}.{seg}.{fn_id}.cert", (fn,)))
        else:
            cur_fns.append(fn)
    if cur_fns:
        out.append(("part", f"{dir_nm}.{seg}.cert.part{part_idx}", tuple(cur_fns)))
    return out


def _pack_bracket_items(
    open_pfx: str,
    cont_indent: str,
    items: list[str],
    close_sfx: str,
    *,
    mid_cap: int = 91,
) -> list[str]:
    """Pack `[item0, item1, ...]<close_sfx>` strictly within `<= 99` columns."""
    out: list[str] = []
    cur = f"{open_pfx}[{items[0]}"
    for el in items[1:]:
        cand = f"{cur}, {el}"
        if len(cand) <= mid_cap:
            cur = cand
        else:
            out.append(cur + ",")
            cur = f"{cont_indent}{el}"
    if len(cur) + 1 + len(close_sfx) <= MAX_COL:
        out.append(f"{cur}]{close_sfx}")
    else:
        out.append(f"{cur}]")
        out.append(f"{cont_indent}{close_sfx.lstrip()}")
    return out


def render_femit_data(snap: KissatLayoutSnapshot, arch_key: str) -> str:
    """Render `LeanQbe/T/Examples/Kissat/Build/{Amd64,Arm64}/FEmitData.lean`."""
    is_x64 = arch_key == "amd64"
    dir_nm = "Amd64" if is_x64 else "Arm64"
    isa_title = "SysV x64" if is_x64 else "AAPCS64 Arm64"
    isa_expr = "x64Isa" if is_x64 else "armIsa"
    fid_thm = "fid_x64_emit_eq" if is_x64 else "fid_arm64_emit_eq"
    subs = snap.subsystems
    total_fns = snap.total_fns

    imports = [
        "public import LeanQbe.T.Main",
        f"public import LeanQbe.T.{dir_nm}.Isa",
        "public import LeanQbe.T.Examples.Kissat.Src.Full",
        "public import LeanQbe.T.Examples.Kissat.Build.Inl.Full",
        *[f"public import LeanQbe.T.Examples.Kissat.Build.Oracle.{dir_nm}.{s}" for s in subs],
    ]
    hint_terms = [f"{s}.hints" for s in subs]
    hint_lines: list[str] = []
    for i in range(0, len(hint_terms), 4):
        if i + 5 == len(hint_terms) and len("  " + " ++ ".join(hint_terms[i:])) <= MAX_COL:
            hint_lines.append("  " + " ++ ".join(hint_terms[i:]))
            break
        chunk = hint_terms[i : i + 4]
        sfx = " ++" if i + 4 < len(hint_terms) else ""
        hint_lines.append("  " + " ++ ".join(chunk) + sfx)

    return "\n".join(
        [
            "/-",
            "Copyright (c) 2026 LeanQbe Contributors. All rights reserved.",
            "Released under Apache 2.0 license as described in the file LICENSE.",
            "-/",
            "module",
            "",
            *imports,
            "",
            "/-!",
            f"# Computable Emission Data for Kissat `fullCert` on {isa_title} (`FEmitData`)",
            "",
            f"Pure computable function list `fns` (`= Full.inlMod.fns`, `{total_fns}` fns) and oracle hint list `hints`",
            f"(`{total_fns}` entries, exact `Kissat.Build.{dir_nm}.Full.fullCert` chunk order) with zero arch cert imports",
            f"(`0` `Kissat.Build.{dir_nm}.*` deps). Consumed by `bench/kissat/build_solver.sh --emit obj-certified`",
            f"and linked to `Full.fullCert` via `KissatFidelityObj.{fid_thm}`.",
            "-/",
            "",
            "set_option autoImplicit false",
            "",
            "public section",
            "",
            f"namespace LeanQbe.T.Examples.Kissat.Build.{dir_nm}.FEmitData",
            "",
            f"open LeanQbe.T LeanQbe.T.{dir_nm}",
            f"open LeanQbe.T.Examples.Kissat.Build.Oracle.{dir_nm}",
            "",
            f"/-- Plan-inlined Kissat function list (`Full.inlMod.fns`, `{total_fns}` fns). -/",
            "@[expose] def fns : List Fn :=",
            "  (LeanQbe.T.Examples.Kissat.Src.Full.kissatModule.inlinePlan",
            "    LeanQbe.T.Examples.Kissat.Build.Inl.Full.fullPlan).fns",
            "",
            f"/-- Kissat hint list (`{total_fns}` entries) in exact `Kissat.Build.{dir_nm}.Full.fullCert` order. -/",
            f"@[expose] def hints : List {isa_expr}.Hints :=",
            *hint_lines,
            "",
            f"end LeanQbe.T.Examples.Kissat.Build.{dir_nm}.FEmitData",
            "",
        ]
    )


def render_fidelity_obj_shard(
    snap: KissatLayoutSnapshot, arch_key: str, shard_idx: int, shard_segs: tuple[str, ...]
) -> str:
    """Render `LeanQbe/T/{Amd64,Arm64}/KissatFidelityObjS<shard_idx>.lean`."""
    is_x64 = arch_key == "amd64"
    dir_nm = "Amd64" if is_x64 else "Arm64"
    targ = "x64Target" if is_x64 else "armTarget"
    imports = [
        "public import LeanQbe.T.MainCertSegApi",
        f"public import LeanQbe.T.{dir_nm}.TargLemmas",
    ]
    has_heavy = False
    for s in shard_segs:
        imports.append(f"public import LeanQbe.T.Examples.Kissat.Build.Oracle.{dir_nm}.{s}")
        imports.append(f"public import LeanQbe.T.Examples.Kissat.Build.{dir_nm}.{s}")
        for mod_id in snap.seg_heavy_mods[s]:
            has_heavy = True
            imports.append(f"public import LeanQbe.T.Examples.Kissat.Build.{dir_nm}.{s}.{mod_id}")
    imports.append("import LeanQbe.T.FlatLemmas")
    if has_heavy:
        imports.append("import LeanQbe.T.MainChunkHints")

    body: list[str] = []
    for s in shard_segs:
        runs = _seg_run_details(snap, dir_nm, s)
        if len(runs) == 1 and runs[0][0] == "seg":
            body.extend(
                [
                    f"theorem h_sub_{s} :",
                    f"    Oracle.{dir_nm}.{s}.hints =",
                    f"      chunksHints {dir_nm}.{s}.cert.chunks := by",
                    "  t_kernel_rfl",
                    "",
                ]
            )
        else:
            cert_exprs = [ce for _, ce, _ in runs]
            n_runs = len(runs)
            run_offs: list[int] = []
            acc = 0
            for _, _, fn_list in runs:
                run_offs.append(acc)
                acc += len(fn_list)
            chunk_sz = 12
            if n_runs > 20:
                starts = list(range(0, n_runs, chunk_sz))
                for g_idx in range(len(starts) - 1, 0, -1):
                    st = starts[g_idx]
                    en = starts[g_idx + 1] if g_idx + 1 < len(starts) else n_runs
                    body.extend(
                        [
                            f"private theorem h_{s}_t{g_idx} :",
                            f"    Oracle.{dir_nm}.{s}.hints.drop {run_offs[st]} =",
                            "      chunksHints (SegChunks.allChunks",
                        ]
                    )
                    body.extend(_pack_bracket_items("      ", "        ", cert_exprs[st:], ") := by"))
                    for r_idx in range(st, en):
                        cnt = len(runs[r_idx][2])
                        if r_idx < n_runs - 1:
                            body.append(
                                f"  refine hints_drop_cons {targ} {run_offs[r_idx]} {cnt} ?_ ?_; t_kernel_rfl"
                            )
                        else:
                            body.append(f"  refine hints_singleton_eq (T := {targ}) ?_; t_kernel_rfl")
                    if g_idx + 1 < len(starts):
                        body.append(f"  exact h_{s}_t{g_idx + 1}")
                    body.append("")
                head_en = starts[1]
            else:
                head_en = n_runs
            body.extend(
                [
                    f"theorem h_sub_{s} :",
                    f"    Oracle.{dir_nm}.{s}.hints =",
                    "      chunksHints (SegChunks.allChunks",
                ]
            )
            body.extend(_pack_bracket_items("      ", "        ", cert_exprs, ") := by"))
            if n_runs == 1:
                body.append(f"  refine hints_singleton_eq (T := {targ}) ?_; t_kernel_rfl")
            else:
                for r_idx in range(head_en):
                    cnt = len(runs[r_idx][2])
                    if r_idx == 0:
                        body.append(f"  refine hints_take_drop_cons {targ} {cnt} ?_ ?_; t_kernel_rfl")
                    elif r_idx < n_runs - 1:
                        body.append(
                            f"  refine hints_drop_cons {targ} {run_offs[r_idx]} {cnt} ?_ ?_; t_kernel_rfl"
                        )
                    else:
                        body.append(f"  refine hints_singleton_eq (T := {targ}) ?_; t_kernel_rfl")
                if n_runs > 20:
                    body.append(f"  exact h_{s}_t1")
            body.append("")

    if body and body[-1] == "":
        body.pop()

    open_lines = [
        f"open LeanQbe.T LeanQbe.T.{dir_nm}",
        *(["open LeanQbe.T.MainChunkHints"] if has_heavy else []),
        "open LeanQbe.T.Examples.Kissat.Build",
        f"open LeanQbe.T.Examples.Kissat.Build.{dir_nm}",
    ]

    return "\n".join(
        [
            "/-",
            "Copyright (c) 2026 LeanQbe Contributors. All rights reserved.",
            "Released under Apache 2.0 license as described in the file LICENSE.",
            "-/",
            "module",
            "",
            *imports,
            "",
            "/-!",
            f"# Kissat Hint-Equality Shard `S{shard_idx}` for `{dir_nm}.KissatFidelityObj`",
            "-/",
            "",
            "set_option autoImplicit false",
            "",
            "public section",
            "",
            f"namespace LeanQbe.T.{dir_nm}.KissatFidelityObjS{shard_idx}",
            "",
            *open_lines,
            "",
            *body,
            "",
            f"end LeanQbe.T.{dir_nm}.KissatFidelityObjS{shard_idx}",
            "",
        ]
    )


def render_fidelity_obj_master(
    snap: KissatLayoutSnapshot, arch_key: str, shard_groups: list[tuple[str, ...]]
) -> str:
    """Render `LeanQbe/T/{Amd64,Arm64}/KissatFidelityObj.lean`."""
    is_x64 = arch_key == "amd64"
    dir_nm = "Amd64" if is_x64 else "Arm64"
    targ = "x64Target" if is_x64 else "armTarget"
    short = "x64" if is_x64 else "arm64"
    total_fns = snap.total_fns
    subs = snap.subsystems

    seg_to_shard = {s: idx for idx, grp in enumerate(shard_groups) for s in grp}
    shard_imps = [
        f"import LeanQbe.T.{dir_nm}.KissatFidelityObjS{i}" for i in range(len(shard_groups))
    ]

    sub_spans: list[tuple[int, int, bool, int, str]] = []
    pos = 0
    for s in subs:
        runs = _seg_run_details(snap, dir_nm, s)
        is_single_seg = len(runs) == 1 and runs[0][0] == "seg"
        sub_spans.append((pos, len(runs), is_single_seg, seg_to_shard[s], s))
        pos += len(runs)
    total_segs = pos

    proof_lines: list[str] = [
        f"  refine hints_of_take_eq {targ} {total_segs} ?_ ?_; t_kernel_rfl",
    ]
    for start, length, is_single_seg, s_idx, s in reversed(sub_spans[1:]):
        h_ref = f"KissatFidelityObjS{s_idx}.h_sub_{s}"
        if is_single_seg:
            cand = f"  refine hints_take_split1 {targ} {start} {h_ref} ?_ ?_; t_kernel_rfl"
            if len(cand) <= MAX_COL:
                proof_lines.append(cand)
            else:
                proof_lines.append(f"  refine hints_take_split1 {targ} {start}")
                proof_lines.append(f"    {h_ref} ?_ ?_; t_kernel_rfl")
        else:
            cand = f"  refine hints_take_split {targ} {start} {length} {h_ref} ?_ ?_; t_kernel_rfl"
            if len(cand) <= MAX_COL:
                proof_lines.append(cand)
            else:
                proof_lines.append(f"  refine hints_take_split {targ} {start} {length}")
                proof_lines.append(f"    {h_ref} ?_ ?_; t_kernel_rfl")
    _, first_len, first_single, first_sidx, first_s = sub_spans[0]
    first_ref = f"KissatFidelityObjS{first_sidx}.h_sub_{first_s}"
    if first_single:
        proof_lines.append(f"  refine hints_take_init1 {targ} {first_ref} ?_; t_kernel_rfl")
    else:
        proof_lines.append(
            f"  refine hints_take_init {targ} {first_len} {first_ref} ?_; t_kernel_rfl"
        )

    if is_x64:
        hdr_doc = [
            "/-!",
            "# Certified `.o` Byte Provenance for Kissat `fullCert` on SysV x86-64 (`KissatFidelityObj`)",
            "",
            "1. `fid_x64_emit_eq`: kernel `compileModule` equality linking computable",
            "   `FEmitData.{fns, hints}` (used by `bench/kissat/build_solver.sh --emit obj-certified`) to",
            f"   `(Full.fullCert.code, Full.fullCert.bounds)` (`{total_fns}` fns, `0` `Proofs.*` imports).",
            "2. `fid_x64_obj_sound`: closed-module (`loopAlign = false`, `relocs = []`) instantiation of",
            "   `AsmV2.lowerDirectives_closed_sound` on `Full.fullCert.code`: the emitted `.text` bytes are",
            "   exactly `assembleX64With rc fullCert.code` and refine the directive program",
            "   (`CodeBlobRefinesProg XedKrakenDecodeRel`).",
            "3. `fid_x64_obj_sound_aligned`: closed-module (`loopAlign = true`, `relocs = []`) instantiation of",
            "   `AsmV2.lowerDirectives_closed_sound_aligned` on `Full.fullCert.code`: exposes `DirsNopPadded`",
            "   and full `CodeBlobRefinesProg XedKrakenDecodeRel` refinement for the loop-aligned `.text` bytes.",
            "-/",
        ]
        tail_thms = [
            "/-- `FEmitData.fns` is exactly the function list of `Full.fullCert.chunks`. -/",
            "theorem fid_x64_fns_eq : FEmitData.fns = chunksFns Full.fullCert.chunks :=",
            "  Full.fullCert.fns_eq",
            "",
            "/-- Kernel-proven bridge connecting `FEmitData.{fns, hints}` directly to `Full.fullCert`. -/",
            "theorem fid_x64_emit_eq :",
            "    compileModule x64Isa x64LegalTarget x64Target.frame.raBytes [] [] 0",
            "        FEmitData.fns FEmitData.hints =",
            "      Except.ok (Full.fullCert.code, Full.fullCert.bounds) := by",
            "  rw [fid_x64_fns_eq, fid_x64_hints_eq]",
            "  exact Full.fullCert.compiled.compileModule_eq",
            "",
            "/-- Closed-module (`loopAlign = false`, `relocs = []`) `.text` soundness of",
            "`Full.fullCert.code`. -/",
            "theorem fid_x64_obj_sound (globals : List String) (lm : ElfLoweredModule)",
            "    (h : lowerDirectives globals Full.fullCert.code false true = .ok lm)",
            "    (hno : lm.relocs = []) (baseAddr : Int64) :",
            "    ∃ rc : RelaxChoices,",
            "      assembleX64With rc Full.fullCert.code none = .ok (CodeBlob.mkChecked .x86_64 lm.bytes) ∧",
            "      let blob := CodeBlob.mkChecked .x86_64 lm.bytes",
            "      let layout := mkX64V2Layout rc Full.fullCert.code baseAddr",
            "      let exe := layout.apply Full.fullCert.code",
            "      (∃ hsmall : exe.sizeBefore Full.fullCert.code.length < 2 ^ 64,",
            "        @_root_.Host.LabelsUnique (mkX64V2Host Full.fullCert.code layout hsmall)) ∧",
            "      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf",
            "        Full.fullCert.code layout blob :=",
            "  lowerDirectives_closed_sound globals Full.fullCert.code true lm h hno baseAddr",
            "",
            "/-- Closed-module (`loopAlign = true`, `relocs = []`) `.text` soundness of",
            "`Full.fullCert.code`: exposes `DirsNopPadded` and `CodeBlobRefinesProg XedKrakenDecodeRel`. -/",
            "theorem fid_x64_obj_sound_aligned (globals : List String) (lm : ElfLoweredModule)",
            "    (h : lowerDirectives globals Full.fullCert.code true true = .ok lm)",
            "    (hno : lm.relocs = []) (baseAddr : Int64) :",
            "    ∃ (rc : RelaxChoices) (dirsAligned : List _root_.Directive),",
            "      DirsNopPadded Full.fullCert.code dirsAligned ∧",
            "      assembleX64With rc dirsAligned none = .ok (CodeBlob.mkChecked .x86_64 lm.bytes) ∧",
            "      let blob := CodeBlob.mkChecked .x86_64 lm.bytes",
            "      let layout := mkX64V2Layout rc dirsAligned baseAddr",
            "      let exe := layout.apply dirsAligned",
            "      (∃ hsmall : exe.sizeBefore dirsAligned.length < 2 ^ 64,",
            "        @_root_.Host.LabelsUnique (mkX64V2Host dirsAligned layout hsmall)) ∧",
            "      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf",
            "        dirsAligned layout blob :=",
            "  lowerDirectives_closed_sound_aligned globals Full.fullCert.code true lm h hno baseAddr",
        ]
    else:
        hdr_doc = [
            "/-!",
            "# Certified `.o` Byte Provenance for Kissat `fullCert` on AAPCS64 Arm64 (`KissatFidelityObj`)",
            "",
            "1. `fid_arm64_emit_eq`: kernel `compileModule` equality linking computable",
            "   `FEmitData.{fns, hints}` (used by `bench/kissat/build_solver.sh --emit obj-certified`) to",
            f"   `(Full.fullCert.code, Full.fullCert.bounds)` (`{total_fns}` fns, `0` `Proofs.*` imports).",
            "2. `fid_arm64_obj_sound` & `fid_arm64_obj_sound_aligned`: closed-module (`loopAlign = false` /",
            "   `true`, `relocs = []`) instantiations of `AsmV2.lowerDirectives_closed_sound` on",
            "   `Full.fullCert.code`: the emitted `.text` blob is exactly `assembleArm64 fullCert.code choices`",
            "   and every directive's bytes are sound (`DirsBytesSound`, grounded in `ArmXmlSpec` +",
            "   `ArmMatchesKraken`).",
            "-/",
        ]
        tail_thms = [
            "/-- `FEmitData.fns` is exactly the function list of `Full.fullCert.chunks`. -/",
            "theorem fid_arm64_fns_eq : FEmitData.fns = chunksFns Full.fullCert.chunks :=",
            "  Full.fullCert.fns_eq",
            "",
            "/-- Kernel-proven bridge connecting `FEmitData.{fns, hints}` directly to `Full.fullCert`. -/",
            "theorem fid_arm64_emit_eq :",
            "    compileModule armIsa armLegalTarget armTarget.frame.raBytes [] [] 0",
            "        FEmitData.fns FEmitData.hints =",
            "      Except.ok (Full.fullCert.code, Full.fullCert.bounds) := by",
            "  rw [fid_arm64_fns_eq, fid_arm64_hints_eq]",
            "  exact Full.fullCert.compiled.compileModule_eq",
            "",
            "/-- Closed-module (`loopAlign = false`, `relocs = []`) `.text` soundness of",
            "`Full.fullCert.code`. -/",
            "theorem fid_arm64_obj_sound (globals : List String) (lm : ElfLoweredModule)",
            "    (h : lowerDirectives globals Full.fullCert.code false true = .ok lm)",
            "    (hno : lm.relocs = []) :",
            "    ∃ choices : AsmV2.RelaxChoices,",
            "      assembleArm64 Full.fullCert.code choices = .ok lm.blob ∧",
            "      lm.blob.bytes.size = lm.blob.poolStart + 8 * lm.blob.poolEntries.length ∧",
            "      lm.blob.codeEnd % 4 = 0 ∧",
            "      (lm.blob.poolEntries ≠ [] → lm.blob.poolStart % 8 = 0) ∧",
            "      (lm.blob.labels.map Prod.fst).Nodup ∧",
            "      DirsBytesSound choices lm.blob.bytes",
            "        (lookupLabel lm.blob.labels) (lookupPoolAddr lm.blob) Full.fullCert.code 0 ∧",
            "      (∀ (s : Nat) (hs : s < lm.blob.poolEntries.length),",
            "        readU64LE lm.blob.bytes (lm.blob.poolStart + 8 * s) = lm.blob.poolEntries[s]) :=",
            "  lowerDirectives_closed_sound globals Full.fullCert.code false true lm h hno",
            "",
            "/-- Closed-module (`loopAlign = true`, `relocs = []`) `.text` soundness of",
            "`Full.fullCert.code`. -/",
            "theorem fid_arm64_obj_sound_aligned (globals : List String) (lm : ElfLoweredModule)",
            "    (h : lowerDirectives globals Full.fullCert.code true true = .ok lm)",
            "    (hno : lm.relocs = []) :",
            "    ∃ choices : AsmV2.RelaxChoices,",
            "      assembleArm64 Full.fullCert.code choices = .ok lm.blob ∧",
            "      lm.blob.bytes.size = lm.blob.poolStart + 8 * lm.blob.poolEntries.length ∧",
            "      lm.blob.codeEnd % 4 = 0 ∧",
            "      (lm.blob.poolEntries ≠ [] → lm.blob.poolStart % 8 = 0) ∧",
            "      (lm.blob.labels.map Prod.fst).Nodup ∧",
            "      DirsBytesSound choices lm.blob.bytes",
            "        (lookupLabel lm.blob.labels) (lookupPoolAddr lm.blob) Full.fullCert.code 0 ∧",
            "      (∀ (s : Nat) (hs : s < lm.blob.poolEntries.length),",
            "        readU64LE lm.blob.bytes (lm.blob.poolStart + 8 * s) = lm.blob.poolEntries[s]) :=",
            "  lowerDirectives_closed_sound globals Full.fullCert.code true true lm h hno",
        ]

    return "\n".join(
        [
            "/-",
            "Copyright (c) 2026 LeanQbe Contributors. All rights reserved.",
            "Released under Apache 2.0 license as described in the file LICENSE.",
            "-/",
            "module",
            "",
            f"public import LeanQbe.T.{dir_nm}.AsmV2.ElfLower",
            *(
                [f"public import LeanQbe.T.{dir_nm}.AsmV2.ElfLowerSound"]
                if is_x64
                else []
            ),
            f"public import LeanQbe.T.Examples.Kissat.Build.{dir_nm}.FEmitData",
            f"public import LeanQbe.T.Examples.Kissat.Build.{dir_nm}.Full",
            *shard_imps,
            "import LeanQbe.T.FlatLemmas",
            "import LeanQbe.T.MainChunkHints",
            "",
            *hdr_doc,
            "",
            "set_option autoImplicit false",
            "",
            "public section",
            "",
            f"namespace LeanQbe.T.{dir_nm}.KissatFidelityObj",
            "",
            f"open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.{dir_nm} LeanQbe.T.{dir_nm}.AsmV2",
            "open LeanQbe.T.MainChunkHints",
            "open LeanQbe.T.Examples.Kissat.Build",
            f"open LeanQbe.T.Examples.Kissat.Build.{dir_nm}",
            "",
            "/-- `FEmitData.hints` is exactly the hint list of `Full.fullCert.chunks`. -/",
            f"theorem fid_{short}_hints_eq : FEmitData.hints = chunksHints Full.fullCert.chunks := by",
            "  change FEmitData.hints = chunksHints (SegChunks.allChunks Full.allSegChunks)",
            "  unfold FEmitData.hints",
            *proof_lines,
            "",
            *tail_thms,
            "",
            f"end LeanQbe.T.{dir_nm}.KissatFidelityObj",
            "",
        ]
    )


def plan_fidelity_obj_files(
    root: Path, arches: tuple[str, ...] = ("amd64", "arm64")
) -> list[tuple[str, str]]:
    """Build deterministic `(rel_path, content)` pairs for `FEmitData` + `KissatFidelityObj*`."""
    files: list[tuple[str, str]] = []
    for arch_key in arches:
        dir_nm = "Amd64" if arch_key == "amd64" else "Arm64"
        snap = load_kissat_snapshot(root, dir_nm)
        shard_groups = partition_fidelity_shards(snap.subsystems)
        files.append(
            (
                f"LeanQbe/T/Examples/Kissat/Build/{dir_nm}/FEmitData.lean",
                render_femit_data(snap, arch_key),
            )
        )
        for idx, grp in enumerate(shard_groups):
            files.append(
                (
                    f"LeanQbe/T/{dir_nm}/KissatFidelityObjS{idx}.lean",
                    render_fidelity_obj_shard(snap, arch_key, idx, grp),
                )
            )
        files.append(
            (
                f"LeanQbe/T/{dir_nm}/KissatFidelityObj.lean",
                render_fidelity_obj_master(snap, arch_key, shard_groups),
            )
        )
    for rel, content in files:
        for ln_no, ln in enumerate(content.splitlines(), 1):
            if len(ln) > MAX_COL:
                raise ValueError(f"{rel}:{ln_no}: {len(ln)} cols > {MAX_COL}: {ln}")
    return files


# ---------------------------------------------------------------------------
# 3. `<1s` Dual-Arch Parity, CrossOracle, FidelityObj & DetReloc Checker
# ---------------------------------------------------------------------------


def _parse_kissat_src_fns(root: Path, subsystems: tuple[str, ...]) -> dict[str, tuple[str, ...]]:
    """Extract ordered C0 function names from `LeanQbe/T/Examples/Kissat/Src/<S>.lean`."""
    out: dict[str, tuple[str, ...]] = {}
    for sub in subsystems:
        src_p = root / f"LeanQbe/T/Examples/Kissat/Src/{sub}.lean"
        if not src_p.is_file():
            continue
        txt = src_p.read_text(encoding="utf-8")
        # Extract `"<fn>"` symbols from `@[expose] def <fn>_fn : Fn` or `c0_file!`/`c0_module!`
        fn_defs = re.findall(r'\bname\s*:=\s*"([A-Za-z0-9_]+)"', txt)
        if fn_defs:
            out[sub] = tuple(fn_defs)
        else:
            c_defs = re.findall(
                r"(?:^|\n)\s*(?:static\s+|inline\s+)*(?:u8|u16|u32|u64|i32|i64|bool|void|"
                r"[A-Za-z0-9_]+\s*\*?)\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(",
                txt,
            )
            if c_defs:
                out[sub] = tuple(dict.fromkeys(c_defs))
    return out


def check_kissat_dual_oracle_and_build_parity(root: Path) -> list[str]:
    """Verify Amd64 vs Arm64 parity across Kissat `Oracle/`, `CrossOracleS*`, and `Build/`."""
    errs: list[str] = []
    try:
        snap_x64 = load_kissat_snapshot(root, "Amd64")
        snap_arm = load_kissat_snapshot(root, "Arm64")
    except ValueError as exc:
        return [str(exc)]

    if snap_x64.subsystems != snap_arm.subsystems:
        errs.append("Kissat subsystem list mismatch between Amd64 and Arm64")
        return errs

    used_cross_refs: set[tuple[str, str]] = set()
    for sub in snap_x64.subsystems:
        if snap_x64.seg_fns[sub] != snap_arm.seg_fns[sub]:
            errs.append(
                f"Oracle/{sub}: function list mismatch between Amd64 "
                f"({len(snap_x64.seg_fns[sub])}) and Arm64 ({len(snap_arm.seg_fns[sub])})"
            )
        if snap_x64.seg_heavy[sub] != snap_arm.seg_heavy[sub]:
            errs.append(
                f"Build/{sub}: heavy_fns `exclude` mismatch between Amd64 "
                f"{snap_x64.seg_heavy[sub]} and Arm64 {snap_arm.seg_heavy[sub]}"
            )
        if snap_x64.seg_heavy_mods[sub] != snap_arm.seg_heavy_mods[sub]:
            errs.append(
                f"Build/{sub}: heavy fn_cert! module batch mismatch between Amd64 "
                f"{snap_x64.seg_heavy_mods[sub]} and Arm64 {snap_arm.seg_heavy_mods[sub]}"
            )
        if snap_x64.seg_heavy_fn_map[sub] != snap_arm.seg_heavy_fn_map[sub]:
            errs.append(
                f"Build/{sub}: heavy fn-to-module mapping mismatch between Amd64 and Arm64"
            )
        for arch_dir in ("Amd64", "Arm64"):
            op = root / f"LeanQbe/T/Examples/Kissat/Build/Oracle/{arch_dir}/{sub}.lean"
            otxt = op.read_text(encoding="utf-8")
            hints = HINT_DEF_RE.findall(otxt)
            exts = EXT_DEF_RE.findall(otxt)
            if hints != exts:
                errs.append(f"{op.relative_to(root)}: hint_<fn> vs ext_<fn> mismatch")
            imp_shards = set(CROSS_IMPORT_RE.findall(otxt))
            refs = CROSS_REF_RE.findall(otxt)
            ref_shards = {s for s, _ in refs}
            if imp_shards != ref_shards:
                errs.append(
                    f"{op.relative_to(root)}: imported CrossOracle shards {sorted(imp_shards)} "
                    f"!= referenced shards {sorted(ref_shards)}"
                )
            for s_mod, d_nm in refs:
                used_cross_refs.add((s_mod, d_nm))

            # Verify heavy fn_cert! leaves (single-fn and/or FnG* batches) match `exclude` 1-to-1
            sub_dir = root / f"LeanQbe/T/Examples/Kissat/Build/{arch_dir}/{sub}"
            _, _, scan_errs = _scan_heavy_sub_dir(sub_dir, snap_x64.seg_heavy[sub])
            for se in scan_errs:
                errs.append(f"Build/{arch_dir}/{sub}/: {se}")

    # Verify CrossOracleS*.lean definitions, size caps, and BaseHub.lean imports
    inl_dir = root / "LeanQbe/T/Examples/Kissat/Build/Inl"
    shard_files = sorted(inl_dir.glob("CrossOracleS*.lean"))
    defined_cross: set[tuple[str, str]] = set()
    shard_mods_on_disk = {p.stem for p in shard_files}
    for sp in shard_files:
        stxt = sp.read_text(encoding="utf-8")
        slines = stxt.splitlines()
        if len(slines) > MAX_CROSS_SHARD_LINES:
            errs.append(
                f"{sp.relative_to(root)}: {len(slines)} lines > {MAX_CROSS_SHARD_LINES}"
            )
        if sp.stat().st_size > MAX_CROSS_SHARD_BYTES:
            errs.append(
                f"{sp.relative_to(root)}: {sp.stat().st_size} B > {MAX_CROSS_SHARD_BYTES} B"
            )
        for idx, ln in enumerate(slines, 1):
            if len(ln) > MAX_COL:
                errs.append(f"{sp.relative_to(root)}:{idx}: {len(ln)} cols > {MAX_COL}")
                break
        for d_nm in CROSS_DEF_RE.findall(stxt):
            if not re.search(r"_c\d+$", d_nm):
                defined_cross.add((sp.stem, d_nm))

    missing_refs = sorted(used_cross_refs - defined_cross)
    for s_mod, d_nm in missing_refs[:10]:
        errs.append(f"CrossOracle: missing definition `{s_mod}.{d_nm}` referenced by Oracle")
    unused_defs = sorted(defined_cross - used_cross_refs)
    for s_mod, d_nm in unused_defs[:10]:
        errs.append(f"CrossOracle: unused dead definition `{s_mod}.{d_nm}` in {s_mod}.lean")

    base_hub = root / "LeanQbe/T/Examples/Kissat/BaseHub.lean"
    if base_hub.is_file():
        hub_shards = set(CROSS_IMPORT_RE.findall(base_hub.read_text(encoding="utf-8")))
        if hub_shards != shard_mods_on_disk:
            errs.append(
                f"BaseHub.lean CrossOracle imports {sorted(hub_shards)} != "
                f"disk shards {sorted(shard_mods_on_disk)} (run sync_hubs.py --write)"
            )

    return errs


def check_fidelity_obj_drift(root: Path) -> list[str]:
    """Verify all `20` `FEmitData` + `KissatFidelityObj{,S0..S7}` files match disk byte-for-byte."""
    errs: list[str] = []
    try:
        planned = plan_fidelity_obj_files(root)
    except ValueError as exc:
        return [str(exc)]
    for rel, expected in planned:
        dest = root / rel
        if not dest.is_file():
            errs.append(f"{rel}: missing generated file")
            continue
        actual = dest.read_text(encoding="utf-8")
        if actual != expected:
            errs.append(
                f"{rel}: drifted from Build/Oracle layout "
                "(re-run `python3 scripts/regen_all_certs.py --stage kissat-fidelity-obj`)"
            )
    return errs


def check_kissat_detreloc_parity(root: Path) -> list[str]:
    """Verify Kissat `DetReloc/{Cfg,Check01..12,All}.lean` function accounting & hint validity."""
    errs: list[str] = []
    try:
        snap = load_kissat_snapshot(root, "Amd64")
    except ValueError as exc:
        return [str(exc)]

    all_fns = [fn for s in snap.subsystems for fn in snap.seg_fns[s]]
    all_fn_set = set(all_fns)

    cfg_p = root / "LeanQbe/T/Examples/Kissat/DetReloc/Cfg.lean"
    all_p = root / "LeanQbe/T/Examples/Kissat/DetReloc/All.lean"
    if not cfg_p.is_file() or not all_p.is_file():
        return ["Kissat/DetReloc/{Cfg,All}.lean missing"]

    cfg_txt = cfg_p.read_text(encoding="utf-8")
    # Split Cfg.lean before `def kissatEntryWrapperSigs` to separate phase vs entry/carve tables
    phase_part, _, entry_part = cfg_txt.partition("def kissatEntryWrapperSigs")
    phase_syms = SIG_ENTRY_RE.findall(phase_part)
    entry_syms = SIG_ENTRY_RE.findall(entry_part)

    if len(phase_syms) != len(set(phase_syms)):
        dups = sorted({x for x in phase_syms if phase_syms.count(x) > 1})
        errs.append(f"DetReloc/Cfg.lean: duplicate phase sig(s): {dups}")

    unknown_phase = sorted(set(phase_syms) - all_fn_set)
    if unknown_phase:
        errs.append(f"DetReloc/Cfg.lean: stale phase sig(s) not in Kissat: {unknown_phase[:10]}")
    unknown_entry = sorted(set(entry_syms) - all_fn_set)
    if unknown_entry:
        errs.append(f"DetReloc/Cfg.lean: stale entry sig(s) not in Kissat: {unknown_entry[:10]}")

    overlap = sorted(set(phase_syms) & set(entry_syms))
    if overlap:
        errs.append(f"DetReloc/Cfg.lean: sig(s) in both phase and entry tables: {overlap}")

    carved = {"kissat_init_ptrs"} if "kissat_init_ptrs" in all_fn_set else set()
    uncovered = sorted(all_fn_set - set(phase_syms) - set(entry_syms) - carved)
    if uncovered:
        errs.append(
            f"DetReloc/Cfg.lean: Kissat fn(s) missing from kissatPhaseTbl/kissatEntryTbl: "
            f"{uncovered[:10]}"
        )

    # Check All.lean counts & Check*.lean hint keys
    all_txt = all_p.read_text(encoding="utf-8")
    m_cnt = re.search(r"kissatShardSubsets_count\s*:.*?=\s*(\d+)\s*:=", all_txt, re.S)
    if m_cnt and int(m_cnt.group(1)) != len(phase_syms):
        errs.append(
            f"DetReloc/All.lean: kissatShardSubsets_count = {m_cnt.group(1)} != "
            f"len(kissatPhaseTbl) = {len(phase_syms)}"
        )
    m_pcnt = re.search(r"kissatPhaseFns_count\s*:.*?=\s*(\d+)\s*:=", all_txt, re.S)
    if m_pcnt and int(m_pcnt.group(1)) != len(phase_syms):
        errs.append(
            f"DetReloc/All.lean: kissatPhaseFns_count = {m_pcnt.group(1)} != "
            f"len(kissatPhaseTbl) = {len(phase_syms)}"
        )

    det_dir = root / "LeanQbe/T/Examples/Kissat/DetReloc"
    check_files = sorted(det_dir.glob("Check*.lean"))
    if not check_files:
        errs.append("DetReloc: no Check*.lean shard files found")
    for cp in check_files:
        ctxt = cp.read_text(encoding="utf-8")
        hinted_fns = re.findall(r'^\s*\|\s*"([A-Za-z0-9_]+)"\s*=>', ctxt, re.M)
        stale_hints = sorted(set(hinted_fns) - set(phase_syms))
        if stale_hints:
            errs.append(
                f"{cp.relative_to(root)}: stale BlockHints arm(s) not in kissatPhaseTbl: "
                f"{stale_hints}"
            )

    return errs


def check_oracle_driver_parity(root: Path) -> list[str]:
    """Verify bootstrap-free `GenOracle*` imports and Vibesat guest-bound parity when present."""
    driver_p = root / "LeanQbeTest/T/SegCertOracleDriver.lean"
    if not driver_p.is_file():
        return []
    errs: list[str] = []
    check_rels = (
        "LeanQbeTest/T/SegCertOracleDriver.lean",
        "scripts/GenOracleX64.lean",
        "scripts/GenOracleArm64.lean",
        "scripts/GenOracleCommon.lean",
    )
    imp_re = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+([A-Za-z0-9_.]+)", re.M)
    for rel in check_rels:
        p = root / rel
        if not p.is_file():
            continue
        for mod in imp_re.findall(p.read_text(encoding="utf-8")):
            if ".Build." in mod:
                errs.append(f"{rel}: forbidden bootstrap import `{mod}`")
    dtxt = driver_p.read_text(encoding="utf-8")
    for const_nm, link_rel in (
        ("vibesatX64GuestBound", "LeanQbe/T/Examples/Vibesat/Link/Amd64.lean"),
        ("vibesatArm64GuestBound", "LeanQbe/T/Examples/Vibesat/Link/Arm64.lean"),
    ):
        lp = root / link_rel
        if not lp.is_file():
            continue
        m_drv = re.search(rf"\bdef\s+{const_nm}\s*:\s*Nat\s*:=\s*(\d+)", dtxt)
        m_lnk = re.search(r"\(guestBound\s*:=\s*(\d+)\)", lp.read_text(encoding="utf-8"))
        if not m_drv or not m_lnk or m_drv.group(1) != m_lnk.group(1):
            errs.append(
                f"SegCertOracleDriver.{const_nm} ({m_drv.group(1) if m_drv else 'missing'}) != "
                f"{link_rel} guestBound ({m_lnk.group(1) if m_lnk else 'missing'})"
            )
    return errs


def run_all_checks(root: Path) -> int:
    """Run all `<1s` static dual-arch parity, CrossOracle, FidelityObj, and DetReloc checks."""
    errs: list[str] = []
    errs.extend(check_kissat_dual_oracle_and_build_parity(root))
    errs.extend(check_fidelity_obj_drift(root))
    errs.extend(check_kissat_detreloc_parity(root))
    errs.extend(check_oracle_driver_parity(root))
    if errs:
        print(f"regen_all_certs (--check): FAILED ({len(errs)} issue(s)):", file=sys.stderr)
        for e in errs[:40]:
            print(f"  [parity/drift] {e}", file=sys.stderr)
        return 1
    snap = load_kissat_snapshot(root, "Amd64")
    heavy_cnt = sum(len(snap.seg_heavy[s]) for s in snap.subsystems)
    shards = len(list((root / "LeanQbe/T/Examples/Kissat/Build/Inl").glob("CrossOracleS*.lean")))
    print(
        f"regen_all_certs (--check): OK (segs={len(snap.subsystems)}, fns={snap.total_fns}, "
        f"heavy={heavy_cnt}, cross_shards={shards}, fidelity_obj=20, detreloc=OK)"
    )
    return 0


# ---------------------------------------------------------------------------
# 4. Stage Execution Helpers (`--write` / `--dry-run` / `--out-dir`)
# ---------------------------------------------------------------------------


def _run_cmd(cmd: list[str], *, cwd: Path, jobs: int, dry_run: bool) -> None:
    env = dict(os.environ)
    env["LEAN_NUM_THREADS"] = str(jobs)
    pretty = " ".join(cmd)
    if dry_run:
        print(f"  [dry-run] {pretty}")
        return
    print(f"  [exec] {pretty}", flush=True)
    subprocess.run(cmd, cwd=cwd, env=env, check=True)


def _run_parallel_cmds(
    cmds: list[list[str]], *, cwd: Path, jobs: int, dry_run: bool
) -> None:
    """Run independent oracle commands concurrently (up to `max(2, jobs * 2)` processes)."""
    if not cmds:
        return
    if dry_run:
        for cmd in cmds:
            print(f"  [dry-run-par] {' '.join(cmd)}")
        return
    if len(cmds) == 1:
        _run_cmd(cmds[0], cwd=cwd, jobs=jobs, dry_run=False)
        return
    env = dict(os.environ)
    env["LEAN_NUM_THREADS"] = str(jobs)
    max_workers = max(2, min(len(cmds), jobs * 2))
    first_err: subprocess.CalledProcessError | None = None
    with concurrent.futures.ThreadPoolExecutor(max_workers=max_workers) as pool:
        futures = []
        for cmd in cmds:
            print(f"  [exec-par] {' '.join(cmd)}", flush=True)
            futures.append(pool.submit(subprocess.run, cmd, cwd=cwd, env=env, check=True))
        for fut in futures:
            try:
                fut.result()
            except subprocess.CalledProcessError as err:
                if first_err is None:
                    first_err = err
    if first_err is not None:
        raise first_err


def needed_build_targets(
    *,
    want_plans: bool,
    want_oracle: bool,
    want_det: bool,
    want_down: bool,
    interpreted: bool,
) -> list[str]:
    """Return Lake build targets required before running the requested stages."""
    if not (want_plans or want_oracle or want_det or want_down):
        return []
    if interpreted:
        return list(INTERPRETED_BUILD_LIBS)
    targets: list[str] = []
    if want_plans or want_oracle or want_det:
        targets.append(ARCH_TO_EXE["common"])
    if want_oracle or want_down:
        targets.extend([ARCH_TO_EXE["x64"], ARCH_TO_EXE["arm64"]])
    return targets


def _resolve_oracle_cmd(
    root: Path,
    arch: str,
    target: str,
    *extra: str,
    interpreted: bool,
    dry_run: bool,
) -> list[str]:
    """Resolve compiled `.lake/build/bin/gen_oracle_*` command or `lake env lean --run`."""
    exe_rel = f".lake/build/bin/{ARCH_TO_EXE[arch]}"
    if not interpreted and (dry_run or (root / exe_rel).is_file()):
        return [exe_rel, target, *extra]
    return ["lake", "env", "lean", "--run", ARCH_TO_SCRIPT[arch], target, *extra]


def _write_if_changed(dest: Path, content: str, *, dry_run: bool) -> bool:
    if dest.is_file() and dest.read_text(encoding="utf-8") == content:
        return False
    if dry_run:
        print(f"  [plan] {dest}")
        return True
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(content, encoding="utf-8")
    print(f"  [wrote] {dest}")
    return True


def _sync_tree_files(
    src_dir: Path,
    dst_dir: Path,
    *,
    dry_run: bool,
    prune_glob: str | None = None,
) -> tuple[int, int]:
    """Copy changed files from `src_dir` into `dst_dir` and optionally prune removed matches."""
    wrote = 0
    pruned = 0
    if not src_dir.is_dir():
        return 0, 0
    rel_set: set[Path] = set()
    for p in sorted(src_dir.rglob("*.lean")):
        rel = p.relative_to(src_dir)
        rel_set.add(rel)
        if _write_if_changed(dst_dir / rel, p.read_text(encoding="utf-8"), dry_run=dry_run):
            wrote += 1
    if prune_glob and dst_dir.is_dir():
        for existing in sorted(dst_dir.glob(prune_glob)):
            rel = existing.relative_to(dst_dir)
            if rel not in rel_set:
                pruned += 1
                if dry_run:
                    print(f"  [plan-prune] {existing}")
                else:
                    existing.unlink()
                    print(f"  [pruned] {existing}")
    return wrote, pruned


def clean_stale_heavy_fn_files(out_root: Path, *, dry_run: bool) -> int:
    """Delete stale `Build/{Amd64,Arm64}/<S>/<OldHeavy|OldFnG>.lean` leaves."""
    pruned = 0
    for arch_dir in ("Amd64", "Arm64"):
        base = out_root / f"LeanQbe/T/Examples/Kissat/Build/{arch_dir}"
        if not base.is_dir():
            continue
        full_p = base / "Full.lean"
        full_sub_mods: dict[str, set[str]] = {}
        if full_p.is_file():
            imp_re = re.compile(
                rf"^public\s+import\s+LeanQbe\.T\.Examples\.Kissat\.Build\.{arch_dir}\."
                r"([A-Z][A-Za-z0-9_]*)\.([A-Za-z0-9_]+)\s*$",
                re.M,
            )
            for seg_nm, mod_id in imp_re.findall(full_p.read_text(encoding="utf-8")):
                full_sub_mods.setdefault(seg_nm, set()).add(mod_id)

        for seg_file in sorted(base.glob("*.lean")):
            if seg_file.name in ("Full.lean", "FEmitData.lean", "PlainMode.lean"):
                continue
            seg = seg_file.stem
            sub_dir = base / seg
            if not sub_dir.is_dir():
                continue
            m = EXCLUDE_RE.search(seg_file.read_text(encoding="utf-8"))
            heavy = tuple(re.findall(r'"([^"]+)"', m.group(1))) if m else ()
            heavy_set = set(heavy)
            active_fng = {m_id for m_id in full_sub_mods.get(seg, set()) if FNG_STEM_RE.match(m_id)}

            keep: set[str] = set()
            covered_by_batch: set[str] = set()
            cands = sorted(sub_dir.glob("*.lean"))
            for cand in cands:
                if not FNG_STEM_RE.match(cand.stem):
                    continue
                if active_fng and cand.stem not in active_fng:
                    continue
                refs = FN_HINT_REF_RE.findall(cand.read_text(encoding="utf-8"))
                if refs and all(fn in heavy_set for fn in refs) and not (set(refs) & covered_by_batch):
                    keep.add(cand.name)
                    covered_by_batch.update(refs)

            for fn in heavy:
                if fn not in covered_by_batch:
                    keep.add(f"{gbs.to_lean_ident(fn)}.lean")

            for cand in cands:
                if cand.name not in keep:
                    pruned += 1
                    if dry_run:
                        print(f"  [plan-prune] {cand}")
                    else:
                        cand.unlink()
                        print(f"  [pruned] {cand}")
            if not dry_run and not any(sub_dir.iterdir()):
                sub_dir.rmdir()
    return pruned


def merge_profiles_json(x64_path: Path, arm_path: Path, out_path: Path) -> None:
    """Combine `profile_x64.json` and `profile_arm64.json` taking `max` size & stack bound."""
    x_rows = json.loads(x64_path.read_text(encoding="utf-8")) if x64_path.is_file() else []
    a_rows = json.loads(arm_path.read_text(encoding="utf-8")) if arm_path.is_file() else []
    arm_map = {str(r["name"]): r for r in a_rows if isinstance(r, dict) and "name" in r}
    merged = []
    for r in x_rows:
        nm = str(r["name"])
        ar = arm_map.get(nm, {})
        b = max(int(r.get("bound", 0)), int(ar.get("bound", 0)))
        sz = max(int(r.get("flat_size", 0)), int(ar.get("flat_size", 0)))
        merged.append({"name": nm, "bound": b, "flat_size": sz})
    out_path.write_text(json.dumps(merged, indent=2) + "\n", encoding="utf-8")


def run_regeneration(args: argparse.Namespace) -> int:
    """Execute requested regeneration stage(s)."""
    root = Path(args.root).resolve()
    out_root = Path(args.out_dir).resolve() if args.out_dir else root
    stage = args.stage
    dry_run = args.dry_run
    jobs = args.jobs
    interpreted = bool(getattr(args, "interpreted", False))

    want_plans = stage in ("all", "kissat", "kissat-plans")
    want_oracle = stage in ("all", "kissat", "kissat-oracle")
    want_segs = stage in ("all", "kissat", "kissat-segs")
    want_fid = stage in ("all", "kissat", "kissat-fidelity-obj")
    want_det = stage in ("all", "kissat", "kissat-detreloc")
    want_down = stage in ("all", "downstream")

    build_targets = needed_build_targets(
        want_plans=want_plans,
        want_oracle=want_oracle,
        want_det=want_det,
        want_down=want_down,
        interpreted=interpreted,
    )
    if build_targets and not args.skip_build:
        _run_cmd(
            ["bash", "scripts/build_bounded.sh", *build_targets],
            cwd=root,
            jobs=jobs,
            dry_run=dry_run,
        )

    tmp_ctx = (
        tempfile.TemporaryDirectory(prefix="kissat-regen-")
        if not args.stage_dir
        else None
    )
    try:
        stage_dir = Path(args.stage_dir).resolve() if args.stage_dir else Path(tmp_ctx.name)
        kissat_build_dst = out_root / "LeanQbe/T/Examples/Kissat/Build"

        if want_plans:
            print("== regen_all_certs: 1. Kissat arch-neutral plans & Exports ==")
            _run_cmd(
                _resolve_oracle_cmd(
                    root,
                    "common",
                    "kissat-plans",
                    str(stage_dir),
                    interpreted=interpreted,
                    dry_run=dry_run,
                ),
                cwd=root,
                jobs=jobs,
                dry_run=dry_run,
            )
            if not dry_run:
                _sync_tree_files(
                    stage_dir / "Oracle",
                    kissat_build_dst / "Oracle",
                    dry_run=False,
                )
                # Sync Exports.lean leaves and prune stale `<Seg>/Exports.lean`
                exp_src = stage_dir / "Inl"
                exp_dst = kissat_build_dst / "Inl"
                _sync_tree_files(exp_src, exp_dst, dry_run=False)
                if exp_dst.is_dir():
                    valid_exp = (
                        {p.relative_to(exp_src) for p in exp_src.rglob("Exports.lean")}
                        if exp_src.is_dir()
                        else set()
                    )
                    for old_exp in sorted(exp_dst.glob("*/Exports.lean")):
                        if old_exp.relative_to(exp_dst) not in valid_exp:
                            old_exp.unlink()
                            print(f"  [pruned] {old_exp}")

        if want_oracle:
            print("== regen_all_certs: 2. Dual-arch Kissat Oracles + CrossOracleS00..S<NN> ==")
            extra_flags = ["--fresh-cross"] if args.fresh_cross else []
            _run_parallel_cmds(
                [
                    _resolve_oracle_cmd(
                        root,
                        arch,
                        "kissat",
                        str(stage_dir),
                        *extra_flags,
                        "--no-finalize",
                        interpreted=interpreted,
                        dry_run=dry_run,
                    )
                    for arch in ("x64", "arm64")
                ],
                cwd=root,
                jobs=jobs,
                dry_run=dry_run,
            )
            _run_cmd(
                _resolve_oracle_cmd(
                    root,
                    "common",
                    "kissat-finalize",
                    str(stage_dir),
                    interpreted=interpreted,
                    dry_run=dry_run,
                ),
                cwd=root,
                jobs=jobs,
                dry_run=dry_run,
            )
            if not dry_run:
                _sync_tree_files(
                    stage_dir / "Inl",
                    kissat_build_dst / "Inl",
                    dry_run=False,
                    prune_glob="CrossOracleS*.lean",
                )
                for arch_dir in ("Amd64", "Arm64"):
                    _sync_tree_files(
                        stage_dir / "Oracle" / arch_dir,
                        kissat_build_dst / "Oracle" / arch_dir,
                        dry_run=False,
                    )
                if not (stage_dir / "profile_merged.json").is_file():
                    merge_profiles_json(
                        stage_dir / "profile_x64.json",
                        stage_dir / "profile_arm64.json",
                        stage_dir / "profile_merged.json",
                    )

        if want_segs:
            print("== regen_all_certs: 3. Dual-arch Kissat Build/ segments (`gen_build_segs.py`) ==")
            mf_path = stage_dir / "manifest.json"
            prof_path = stage_dir / "profile_merged.json"
            gbs_argv = ["--root", str(root), "--out-dir", str(out_root)]
            if mf_path.is_file():
                gbs_argv.extend(["--manifest", str(mf_path)])
            if prof_path.is_file():
                gbs_argv.extend(["--profile", str(prof_path)])
            if args.tree_groups > 0:
                gbs_argv.extend(["--tree-groups", str(args.tree_groups)])
            if dry_run:
                gbs_argv.append("--dry-run")
            rc = gbs.main(gbs_argv)
            if rc != 0:
                return rc
            clean_stale_heavy_fn_files(out_root, dry_run=dry_run)

        if want_fid:
            print("== regen_all_certs: 4. Dual-arch FEmitData + KissatFidelityObj{,S0..S7} ==")
            snap_root = out_root if (out_root / "LeanQbe/T/Examples/Kissat/Build").is_dir() else root
            planned = plan_fidelity_obj_files(snap_root)
            wrote = 0
            unchanged = 0
            for rel, content in planned:
                if _write_if_changed(out_root / rel, content, dry_run=dry_run):
                    wrote += 1
                else:
                    unchanged += 1
            print(f"  KissatFidelityObj summary: wrote={wrote} unchanged={unchanged}")

        if want_det:
            print("== regen_all_certs: 5. Kissat DetReloc (`inferBlockHints` + symbol-keyed) ==")
            det_out = out_root / "LeanQbe/T/Examples/Kissat/DetReloc"
            _run_cmd(
                _resolve_oracle_cmd(
                    root,
                    "common",
                    "kissat-detreloc",
                    str(det_out),
                    interpreted=interpreted,
                    dry_run=dry_run,
                ),
                cwd=root,
                jobs=jobs,
                dry_run=dry_run,
            )

        if want_down:
            print("== regen_all_certs: 6. Downstream dual-arch solver & runtime Oracles ==")
            down_extra = ["--out-root", str(out_root)] if out_root != root else []
            _run_parallel_cmds(
                [
                    _resolve_oracle_cmd(
                        root,
                        arch,
                        "all-downstream",
                        *down_extra,
                        interpreted=interpreted,
                        dry_run=dry_run,
                    )
                    for arch in ("x64", "arm64")
                ],
                cwd=root,
                jobs=jobs,
                dry_run=dry_run,
            )

        sync_script = root / "scripts/sync_hubs.py"
        if (
            out_root == root
            and not dry_run
            and sync_script.is_file()
            and (want_oracle or want_segs or want_fid or want_det)
        ):
            print("== regen_all_certs: 7. Syncing module hubs (`sync_hubs.py --write`) ==")
            _run_cmd(
                [sys.executable, str(sync_script), "--root", str(root), "--write"],
                cwd=root,
                jobs=jobs,
                dry_run=False,
            )
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()

    return 0


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    ap = argparse.ArgumentParser(
        description="Unified dual-arch Oracle, CrossOracle, DetReloc & KissatFidelityObj driver."
    )
    ap.add_argument("--root", default=".", help="Repository root (default: .).")
    ap.add_argument(
        "--out-dir",
        default=None,
        help="Optional output root directory (default: in-place at --root).",
    )
    ap.add_argument(
        "--stage-dir",
        default=None,
        help="Optional directory to persist intermediate manifest/profile/TSV artifacts.",
    )
    ap.add_argument(
        "--check",
        action="store_true",
        help="Run fast (<1s) dual-arch parity, CrossOracle, FidelityObj, and DetReloc checks.",
    )
    ap.add_argument(
        "--stage",
        choices=(
            "all",
            "kissat",
            "kissat-plans",
            "kissat-oracle",
            "kissat-segs",
            "kissat-fidelity-obj",
            "kissat-detreloc",
            "downstream",
        ),
        default="kissat",
        help="Regeneration stage to execute when --check is not set (default: kissat).",
    )
    ap.add_argument(
        "--jobs",
        type=int,
        default=int(os.environ.get("LEAN_NUM_THREADS", "4")),
        help="Worker thread count for LEAN_NUM_THREADS (default: 4).",
    )
    ap.add_argument(
        "--tree-groups",
        type=int,
        default=0,
        help="Pass --tree-groups N to gen_build_segs.py (0 = flat ofSegs).",
    )
    ap.add_argument(
        "--fresh-cross",
        action="store_true",
        help="Recompute CrossOracle membership purely from size threshold instead of preserving.",
    )
    ap.add_argument(
        "--skip-build",
        action="store_true",
        help="Skip initial build_bounded.sh of gen_oracle binaries / Lean oracle libs.",
    )
    ap.add_argument(
        "--interpreted",
        action="store_true",
        help="Force interpreted `lake env lean --run` instead of compiled `gen_oracle*` binaries.",
    )
    ap.add_argument(
        "--dry-run",
        action="store_true",
        help="Print planned commands and file updates without modifying disk.",
    )
    return ap.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    if args.jobs < 1:
        print(f"error: --jobs must be >= 1, got {args.jobs}", file=sys.stderr)
        return 2
    root = Path(args.root).resolve()
    if args.check:
        return run_all_checks(root)
    try:
        return run_regeneration(args)
    except (ValueError, subprocess.CalledProcessError) as err:
        print(f"error: {err}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
