#!/usr/bin/env python3
"""Sundance Cross-Lane FNV-64 Event-Hash Lockstep Harness (`SUN-ROAD-8` / `SUN-FID-4`).

Compiles `Sundance.Src.Driver.sundanceSolverMod` into isolated scratch binaries across:
  - `c0`       : `C0-direct` (`PrintC` C99 -> `clang -O3 -fwrapv -fno-strict-aliasing`)
  - `asan`     : `PrintC-ASan` (`PrintC` C99 -> `clang -O1 -fsanitize=address,undefined`)
  - `qbe_x64`  : `LeanQbe-x64` (`Driver.compileFnFlatWith` -> `toATTAligned` native x86-64 ELF)
  - `qbe_arm64`: `LeanQbe-arm64` (`Driver.compileFnFlatWith` -> `toAsmAligned` AArch64 `.s`/`.o`/ELF)
with symmetric zero-perturbation boundary symbol wrapping (`<fn>` -> `__real_<fn>`) linked
against a shared C99 FNV-1a 64-bit trace shim (`SUN1` tab-separated records).

Verifies bit-exact `"SUND"` output parity and event-by-event FNV-64 trajectory lockstep across all
enabled lanes, and provides an O(log N) / O(N) first-divergence bisector plus deterministic 1-bit
fault injection (`--inject-fault`) to validate exact event-index localization.

Pure Python 3 stdlib only; never modifies repository source files.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
import pathlib
import platform
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any, Iterable, Sequence

sys.dont_write_bytecode = True

PERF_DIR = pathlib.Path(__file__).resolve().parent
ROOT = PERF_DIR.parents[1]
for _p in (
    str(PERF_DIR),
    str(ROOT / "test/common"),
    str(ROOT / "bench/sundance"),
    str(ROOT / "scripts/sundance"),
):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import asm_census as ac  # noqa: E402
import curate_smtlib  # noqa: E402
import link_native  # noqa: E402
from _lockstep_common import (  # noqa: E402
    FNV64_OFFSET_BASIS,
    FNV64_PRIME,
    MASK64,
    c_fnv1a_64_helpers,
    diff_record_fields,
    fnv1a_64_bytes,
    fnv1a_64_u64,
    parse_kv_trace_line,
)

DEFAULT_CACHE_DIR = pathlib.Path(
    os.environ.get("SUNDANCE_LOCKSTEP_CACHE") or "/tmp/sundance_lockstep_cache_v1"
)
DEFAULT_OUT_CAP = 512 * 1024
DEFAULT_WORK_CAP = 16 * 1024 * 1024
DEFAULT_MAX_EVENTS = 2_000_000
DEFAULT_TIMEOUT_S = 20.0

SUPPORTED_LANES: tuple[str, ...] = ("c0", "asan", "qbe_x64", "qbe_arm64")

# (event_name, symbol_name, arg_c_types, ret_c_type)
TRACED_BOUNDARY_SPECS: tuple[tuple[str, str, tuple[str, ...], str], ...] = (
    ("FE_PROB", "sundance_frontend_query_bytes", ("uint64_t",) * 6, "uint64_t"),
    ("CDCL_DECIDE", "kissat_next_decision_variable", ("uint64_t",), "uint64_t"),
    ("KISSAT_SOLVE", "kissat_solve_bytes", ("uint64_t",) * 5, "uint64_t"),
    ("PROP_CLOSE", "sundance_prop_close_frontend", ("uint64_t",) * 6, "uint64_t"),
    ("BV_POLY", "sundance_bvpoly_try_emit", ("uint64_t",) * 6, "uint64_t"),
    ("BV_LOWER", "sundance_bv_lower_prob", ("uint64_t",) * 6, "uint64_t"),
    ("BV_SOLVE", "bv_solve_bytes", ("uint64_t",) * 5, "uint64_t"),
    ("CDCLT_LOAD", "sundance_cdclt_load_prob_bytes", ("uint64_t",) * 5, "uint32_t"),
    ("CDCLT_BACKTRACK", "sundance_cdclt_backtrack", ("uint64_t", "uint32_t"), "void"),
    ("CDCLT_SOLVE", "sundance_cdclt_solve", ("uint64_t", "uint32_t"), "uint64_t"),
    ("CDCLT_FE", "sundance_cdclt_solve_fe_bytes", ("uint64_t",) * 6, "uint64_t"),
    ("LIRA_PUSH", "sundance_lira_push", ("uint64_t",), "uint32_t"),
    ("LIRA_BACKTRACK", "sundance_lira_backtrack", ("uint64_t", "uint32_t"), "void"),
    ("LIRA_CHECK", "sundance_lira_check_lira", ("uint64_t",), "uint64_t"),
    (
        "LIRA_CONFLICT",
        "sundance_lira_extract_conflict_lits",
        ("uint64_t", "uint64_t", "uint32_t"),
        "uint32_t",
    ),
    ("LIRA_STEP_AUX", "sundance_lira_emit_step_aux", ("uint64_t",) * 5, "uint64_t"),
    ("LIRA_CPCP", "sundance_lira_solve_cpcp", ("uint64_t",) * 6, "uint64_t"),
    ("CHK_TSEITIN", "cpc_check_tseitin", ("uint64_t",) * 3, "uint64_t"),
    ("CHK_DT_QUANT", "cpc_check_dt_quant", ("uint64_t",) * 3, "uint64_t"),
    ("CHK_ARRAY", "cpc_check_array", ("uint64_t",) * 3, "uint64_t"),
    ("CHK_SUB_CC", "cpc_check_sub_cc", ("uint64_t", "uint64_t"), "uint64_t"),
    ("CHK_SUB_LFK", "cpc_check_sub_lfk", ("uint64_t",) * 3, "uint64_t"),
    ("CHK_SUB_BVP", "cpc_check_sub_bvp", ("uint64_t", "uint64_t"), "uint64_t"),
    ("CHK_SUB_LIA", "cpc_check_sub_lia_bb", ("uint64_t", "uint64_t"), "uint64_t"),
    ("CHK_SUB_ART", "cpc_check_sub_art", ("uint64_t", "uint64_t"), "uint64_t"),
    ("CHK_SUB_LRAT", "cpc_check_sub_lrat", ("uint64_t", "uint64_t"), "uint64_t"),
    ("CHK_DONE", "cpc_check_sundance_core_bytes", ("uint64_t",) * 6, "uint64_t"),
    ("MDL_VALID", "sundance_validate_model_bytes", ("uint64_t",) * 6, "uint64_t"),
    ("SUND_DONE", "sundance_solve_and_check", ("uint64_t",) * 6, "uint64_t"),
)

COMPARE_FIELDS: tuple[str, ...] = ("ev", "rc", "a0", "a1", "h_pay", "h_run")
_SUN_INT_FIELDS: frozenset[str] = frozenset({"seq", "rc", "a0", "a1"})
_SUN_LOWER_FIELDS: frozenset[str] = frozenset({"h_pay", "h_run"})
_SUN_ALLOWED_FIELDS: frozenset[str] = _SUN_INT_FIELDS | _SUN_LOWER_FIELDS | frozenset({"ev"})


def classify_subsystem(ev: str) -> str:
    """Map an event tag `ev` to its Sundance subsystem classification."""
    if ev.startswith("FE_"):
        return "FRONTEND"
    if ev in ("CDCL_DECIDE", "KISSAT_SOLVE", "PROP_CLOSE"):
        return "CDCL_PROP"
    if ev.startswith("BV_"):
        return "BV_ENGINE"
    if ev.startswith("CDCLT_"):
        return "EGRAPH_CDCLT"
    if ev.startswith("LIRA_"):
        return "LIRA_SIMPLEX_BB"
    if ev.startswith("CHK_"):
        return "PROOF_CHECKER"
    if ev in ("MDL_VALID", "SUND_DONE"):
        return "DRIVER_GATE"
    return "UNKNOWN"


def parse_trace_line(line: str) -> dict[str, Any] | None:
    """Parse one `SUN1\\t...` trace line into a typed dictionary; ignore non-trace lines."""
    return parse_kv_trace_line(
        line,
        prefix="SUN1\t",
        int_fields=_SUN_INT_FIELDS,
        lower_fields=_SUN_LOWER_FIELDS,
        allowed_fields=_SUN_ALLOWED_FIELDS,
        required_fields=("seq", *COMPARE_FIELDS),
    )


def compare_trace_records(
    ref_rec: dict[str, Any],
    cand_rec: dict[str, Any],
    ref_label: str = "ref",
    cand_label: str = "cand",
) -> list[dict[str, Any]]:
    """Return field-level differences between two parsed `SUN1` records."""
    return diff_record_fields(ref_rec, cand_rec, COMPARE_FIELDS, ref_label, cand_label)


def bisect_first_divergence(
    ref_records: Sequence[dict[str, Any]],
    cand_records: Sequence[dict[str, Any]],
    ref_label: str = "ref",
    cand_label: str = "cand",
) -> int | None:
    """O(log N) binary-search bisector over cumulative `h_run` FNV-64 prefixes.

    Because `h_run` chains `(ev, rc, a0, a1, h_pay)` monotonically across `1..seq`,
    any prefix `0..mid` agrees iff `ref_records[mid]['h_run'] == cand_records[mid]['h_run']`
    (with full field equality verified at the located boundary).
    Returns 0-based index of the first diverging record, or `None` if identical.
    """
    n_common = min(len(ref_records), len(cand_records))
    if n_common == 0:
        return 0 if (len(ref_records) != len(cand_records)) else None

    if (
        ref_records[n_common - 1]["h_run"] == cand_records[n_common - 1]["h_run"]
        and not compare_trace_records(
            ref_records[n_common - 1], cand_records[n_common - 1], ref_label, cand_label
        )
    ):
        # Fast cumulative check succeeded; fallback linear check only if hash collision suspected.
        for idx in range(n_common):
            if compare_trace_records(ref_records[idx], cand_records[idx], ref_label, cand_label):
                return idx
        return n_common if len(ref_records) != len(cand_records) else None

    lo = 0
    hi = n_common - 1
    while lo < hi:
        mid = (lo + hi) // 2
        if ref_records[mid]["h_run"] == cand_records[mid]["h_run"] and not compare_trace_records(
            ref_records[mid], cand_records[mid], ref_label, cand_label
        ):
            lo = mid + 1
        else:
            hi = mid
    # Verify no earlier hash collision before `lo`.
    for idx in range(lo + 1):
        if compare_trace_records(ref_records[idx], cand_records[idx], ref_label, cand_label):
            return idx
    return lo


def find_first_divergence(
    ref_lines: Iterable[str],
    cand_lines: Iterable[str],
    ref_label: str = "ref",
    cand_label: str = "cand",
) -> dict[str, Any]:
    """Compare two `SUN1` trace streams and isolate the exact first divergence via bisection."""
    ref_recs = [r for ln in ref_lines if (r := parse_trace_line(ln)) is not None]
    cand_recs = [r for ln in cand_lines if (r := parse_trace_line(ln)) is not None]

    div_idx = bisect_first_divergence(ref_recs, cand_recs, ref_label=ref_label, cand_label=cand_label)
    if div_idx is None:
        return {
            "lockstep": True,
            "ref_lane": ref_label,
            "cand_lane": cand_label,
            "matched_events": len(ref_recs),
            "ref_total_events": len(ref_recs),
            "cand_total_events": len(cand_recs),
            "first_div_seq": None,
            "last_good_seq": len(ref_recs) if ref_recs else 0,
            "subsystem": None,
            "ref_event": None,
            "cand_event": None,
            "field_diffs": [],
        }

    ref_ev = ref_recs[div_idx] if div_idx < len(ref_recs) else None
    cand_ev = cand_recs[div_idx] if div_idx < len(cand_recs) else None
    if ref_ev is not None and cand_ev is not None:
        fdiffs = compare_trace_records(ref_ev, cand_ev, ref_label=ref_label, cand_label=cand_label)
        seq = int(ref_ev["seq"])
        subsys = classify_subsystem(str(ref_ev["ev"]))
    elif ref_ev is not None:
        fdiffs = [{"field": "EOF", ref_label: ref_ev["ev"], cand_label: "<missing>"}]
        seq = int(ref_ev["seq"])
        subsys = classify_subsystem(str(ref_ev["ev"]))
    else:
        assert cand_ev is not None
        fdiffs = [{"field": "EOF", ref_label: "<missing>", cand_label: cand_ev["ev"]}]
        seq = int(cand_ev["seq"])
        subsys = classify_subsystem(str(cand_ev["ev"]))

    return {
        "lockstep": False,
        "ref_lane": ref_label,
        "cand_lane": cand_label,
        "matched_events": div_idx,
        "ref_total_events": len(ref_recs),
        "cand_total_events": len(cand_recs),
        "first_div_seq": seq,
        "last_good_seq": seq - 1,
        "subsystem": subsys,
        "ref_event": ref_ev,
        "cand_event": cand_ev,
        "field_diffs": fdiffs,
    }


NUM_SHARDS = 16


def _build_emitter_lean_source(arch: str = "x86_64") -> str:
    """Return per-ISA Lean source for parallel 16-shard emission of instrumented C99 + `.s`.

    Strictly imports only one ISA (`Amd64` OR `Arm64`) per Lean file so `Kraken.X64.Syntax`
    and `Kraken.AArch64.Syntax` never collide in the same Lean environment.
    """
    traced_list_lit = ", ".join(f'"{sym}"' for _, sym, _, _ in TRACED_BOUNDARY_SPECS)
    if arch == "aarch64":
        isa_imports = "import LeanQbe.T.Arm64.Isa\nimport LeanQbe.T.Arm64.PrintAlign"
        compile_one = """private def fastMegaCfg : OptConfig :=
  { enableEarly := false, enableLate := true, dceP := false, dcePRounds := 0,
    ifOpt := false, simplifyGroup := true, peel := false, zeroPeel := false,
    divConst := false, memLoad := false, loadGather := false, assumeBits := false,
    assumeElim := false, deadLoadElim := false, copyWiden := false, addrRange := false,
    gvn := false, licm := false, loopRotate := false, pathCond := false,
    condThread := false, tailDup := false, mergeRets := false }
private def rawArmIsa : Isa := { Arm64.armIsa with postPair? := none }
private def compileOneAsm (f : Fn) : Except String String :=
  let cLen := (PrintC.ppFn (fun s => s) f).utf8ByteSize
  let res := if cLen > 25000 then
    let ff := Driver.toFlatFn f
    let mf := midStageFlatWithCfg fastMegaCfg Arm64.armLegalTarget [] (earlyOptFlatWith fastMegaCfg ff)
    let h := Spill.hints rawArmIsa mf.toFn [] Spill.Cfg.legacy
    Rega.lowerFlatFn rawArmIsa h (TFlat.ext mf.body) mf
  else
    Driver.compileFnFlatWith {} Arm64.armIsa Arm64.armLegalTarget f
  match res with
  | .ok code =>
    let body := if cLen > 25000 then
      ".p2align 2\\n" ++ Arm64.toAsmWithAlign none code (some Arm64.entryAlignDirective)
    else
      ".p2align 2\\n" ++ Arm64.toAsmAligned code
    .ok (".globl " ++ f.name ++ "\\n" ++ body ++ "\\n")
  | .error e => .error s!"{f.name}: {e}" """
        asm_pfx = "sundance_inst_aarch64"
    else:
        isa_imports = "import LeanQbe.T.Amd64.Isa\nimport LeanQbe.T.Amd64.PrintATTAlign"
        compile_one = """private def fastMegaCfg : OptConfig :=
  { enableEarly := false, enableLate := true, dceP := false, dcePRounds := 0,
    ifOpt := false, simplifyGroup := true, peel := false, zeroPeel := false,
    divConst := false, memLoad := false, loadGather := false, assumeBits := false,
    assumeElim := false, deadLoadElim := false, copyWiden := false, addrRange := false,
    gvn := false, licm := false, loopRotate := false, pathCond := false,
    condThread := false, tailDup := false, mergeRets := false }
private def rawX64Isa : Isa := { Amd64.x64Isa with postPair? := none }
private def compileOneAsm (f : Fn) : Except String String :=
  let cLen := (PrintC.ppFn (fun s => s) f).utf8ByteSize
  let res := if cLen > 25000 then
    let ff := Driver.toFlatFn f
    let mf := midStageFlatWithCfg fastMegaCfg Amd64.x64LegalTarget [] (earlyOptFlatWith fastMegaCfg ff)
    let h := Spill.hints rawX64Isa mf.toFn [] Spill.Cfg.legacy
    Rega.lowerFlatFn rawX64Isa h (TFlat.ext mf.body) mf
  else
    Driver.compileFnFlatWith {} Amd64.x64Isa Amd64.x64LegalTarget f
  match res with
  | .ok code =>
    let body := if cLen > 25000 then
      Amd64.toATTWithAlign none code (some Amd64.entryAlignDirective) none
    else
      Amd64.toATTAligned code
    .ok (".globl " ++ f.name ++ "\\n" ++ body ++ "\\n")
  | .error e => .error s!"{f.name}: {e}" """
        asm_pfx = "sundance_inst_x86_64"

    return f"""import LeanQbe.T.Flat
import LeanQbe.T.Inline
import LeanQbe.T.MainFlat
import LeanQbe.T.MainInline
import LeanQbe.T.Driver
import LeanQbe.T.PrintC
{isa_imports}
import LeanQbe.T.Examples.Sundance.Src.Driver

set_option autoImplicit false

open LeanQbe.T
open LeanQbe.T.Examples.Sundance.Src.Driver

private def tracedNames : List String := [{traced_list_lit}]
private def numShards : Nat := {NUM_SHARDS}

mutual
private def mapTFlatSyms (m : Sym → Sym) {{rs : List Ty}} : TFlat rs → TFlat rs
  | .let_ op k => .let_ op (mapTFlatSyms m k)
  | .roAddr sym k => .roAddr (m sym) (mapTFlatSyms m k)
  | .load t a k => .load t a (mapTFlatSyms m k)
  | .store v a k => .store v a (mapTFlatSyms m k)
  | .call f bs args k hint => .call (m f) bs args (mapTFlatSyms m k) hint
  | .callTable tbl bs idx args k =>
    .callTable {{ tbl with name := m tbl.name, targets := tbl.targets.map m }} bs idx args
      (mapTFlatSyms m k)
  | .stackalloc sz al ts body k =>
    .stackalloc sz al ts (mapTFlatSyms m body) (mapTFlatSyms m k)
  | .jnz c t e => .jnz c (mapTFlatSyms m t) (mapTFlatSyms m e)
  | .jump j args => .jump j args
  | .ret vs => .ret vs
  | .exit f args => .exit (m f) args
  | .hlt => .hlt
  | .group bodies k => .group (mapTBlocksSyms m bodies) (mapTFlatSyms m k)

private def mapTBlocksSyms (m : Sym → Sym) {{rs : List Ty}} :
    {{sig : List (List Ty)}} → TBlocks rs sig → TBlocks rs sig
  | _, .nil => .nil
  | _, .cons b bs => .cons (mapTFlatSyms m b) (mapTBlocksSyms m bs)
end

private def sanitizeFn (m : Sym → Sym) (fn : Fn) : Fn :=
  let tf := mapTFlatSyms m (reifyFunc fn.body)
  {{ name := m fn.name, as := fn.as, rs := fn.rs, body := denoteFunc tf }}

{compile_one}

def main (args : List String) : IO Unit := do
  let [modeCsv, outDir] := args
    | throw (IO.userError "usage: EmitSundanceLockstep <modes_csv> <out_dir>")
  let modes := modeCsv.splitOn ","
  let rawFns := sundanceSolverMod.fns
  let symMap ← match PrintC.buildSymMap rawFns with
    | .ok m => pure m
    | .error e => throw (IO.userError s!"buildSymMap: {{e}}")
  let sanFns := rawFns.map (sanitizeFn symMap)
  let over6 := sanFns.filterMap fun f => if f.as.length > 6 then some f.name else none
  let abiPol : InlinePolicy := {{ budget := fun s => if over6.contains s then 1000000 else 0 }}
  let abiFns := (({{ fns := sanFns, externs := [], exits := [] }} : Module).optInlinePolicy abiPol).fns.filter
    (fun f => f.as.length <= 6)
  let instFns := abiFns.map fun f =>
    if tracedNames.contains f.name then {{ f with name := "__real_" ++ f.name }} else f
  let extDecls : List Extern := abiFns.filterMap fun f =>
    if tracedNames.contains f.name then some {{ name := f.name, as := f.as, rs := f.rs }} else none
  let instMod : Module := {{ fns := instFns, externs := extDecls, exits := [] }}

  if modes.contains "c99" then
    let hdr ← match PrintC.ppTHeader instMod with
      | .ok h => pure h
      | .error e => throw (IO.userError s!"ppTHeader: {{e}}")
    let extStr := String.join (extDecls.map (PrintC.ppExternDecl (fun s => s)))
    IO.FS.writeFile s!"{{outDir}}/sundance_inst_decls.h" (hdr ++ "\\n" ++ extStr)
    let cTasks := instFns.map fun f => Task.spawn fun _ => PrintC.ppFn (fun s => s) f
    let mut shards : Array (Array String) := Array.replicate numShards #[]
    let mut idx := 0
    for tk in cTasks do
      let si := idx % numShards
      shards := shards.set! si (shards[si]!.push tk.get)
      idx := idx + 1
    for si in [0:numShards] do
      let body := "#include \\"tqbe_rt.h\\"\\n#include \\"sundance_inst_decls.h\\"\\n\\n" ++
                  String.intercalate "\\n" shards[si]!.toList
      IO.FS.writeFile s!"{{outDir}}/sundance_inst_{{si}}.c" body

  if modes.contains "asm" then
    let aTasks := instFns.map fun f => Task.spawn fun _ => compileOneAsm f
    let mut aShards : Array (Array String) := Array.replicate numShards #[".text\\n"]
    let mut idx := 0
    for tk in aTasks do
      match tk.get with
      | .ok s =>
        let si := idx % numShards
        aShards := aShards.set! si (aShards[si]!.push s)
        idx := idx + 1
      | .error e => throw (IO.userError s!"compile asm failed: {{e}}")
    for si in [0:numShards] do
      IO.FS.writeFile s!"{{outDir}}/{asm_pfx}_{{si}}.s" (String.join aShards[si]!.toList)
"""


SUN_TRACE_HOOKS_C = (
    r"""
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static FILE *g_sun_fp = NULL;
static int g_sun_inited = 0;
static uint64_t g_sun_seq = 0ULL;
static uint64_t g_sun_max_events = 2000000ULL;
static uint64_t g_sun_h_run = 14695981039346656037ULL;

static uint64_t g_cnt_decide = 0ULL;
static uint64_t g_cnt_lira_push = 0ULL;
static uint64_t g_cnt_lira_bt = 0ULL;
static uint64_t g_cnt_lira_chk = 0ULL;

/* Optional deterministic 1-bit fault injection:
 * SUN_FAULT_SPEC="<EV>:<OCC>:<FIELD>:<BIT>" where FIELD in {rc, a0, a1, pay, ret}
 * - FIELD == "ret": genuinely flips bit <BIT> of the live function return value / output byte
 *   on the <OCC>-th (1-based) invocation of <EV>, exercising downstream propagation!
 * - FIELD in {rc, a0, a1, pay}: flips bit <BIT> of the recorded scalar/hash at <EV> #<OCC>.
 */
static int g_fault_active = 0;
static char g_fault_ev[32];
static uint64_t g_fault_occ = 0ULL;
static char g_fault_field[16];
static unsigned g_fault_bit = 0u;
static uint64_t g_fault_seen = 0ULL;

"""
    + c_fnv1a_64_helpers("sun")
    + r"""
static inline uint32_t sun_rd32(const uint8_t *p, size_t o) {
  return (uint32_t)p[o] | ((uint32_t)p[o + 1u] << 8) |
         ((uint32_t)p[o + 2u] << 16) | ((uint32_t)p[o + 3u] << 24);
}

static void sun_trace_init_once(void) {
  if (g_sun_inited) return;
  g_sun_inited = 1;
  const char *out_p = getenv("SUN_TRACE_OUT");
  if (out_p && out_p[0]) {
    g_sun_fp = (strcmp(out_p, "-") == 0) ? stdout : fopen(out_p, "w");
    if (g_sun_fp) setvbuf(g_sun_fp, NULL, _IOFBF, 65536);
  }
  const char *mx = getenv("SUN_MAX_EVENTS");
  if (mx && mx[0]) g_sun_max_events = (uint64_t)strtoull(mx, NULL, 10);

  const char *fs = getenv("SUN_FAULT_SPEC");
  if (fs && fs[0]) {
    char buf[128];
    strncpy(buf, fs, sizeof(buf) - 1u);
    buf[sizeof(buf) - 1u] = '\0';
    char *p1 = strchr(buf, ':');
    char *p2 = p1 ? strchr(p1 + 1, ':') : NULL;
    char *p3 = p2 ? strchr(p2 + 1, ':') : NULL;
    if (p1 && p2 && p3) {
      *p1 = '\0'; *p2 = '\0'; *p3 = '\0';
      strncpy(g_fault_ev, buf, sizeof(g_fault_ev) - 1u);
      g_fault_occ = (uint64_t)strtoull(p1 + 1, NULL, 10);
      strncpy(g_fault_field, p2 + 1, sizeof(g_fault_field) - 1u);
      g_fault_bit = (unsigned)strtoul(p3 + 1, NULL, 10) & 63u;
      if (g_fault_occ >= 1ULL) g_fault_active = 1;
    }
  }
}

static int sun_check_fault_hit(const char *ev) {
  sun_trace_init_once();
  if (!g_fault_active) return 0;
  if (strcmp(g_fault_ev, ev) != 0 && strcmp(g_fault_ev, "*") != 0) return 0;
  g_fault_seen += 1ULL;
  return (g_fault_seen == g_fault_occ) ? 1 : 0;
}

static void sun_emit_ev(const char *ev, uint64_t rc, uint64_t a0, uint64_t a1,
                        uint64_t h_pay, int fault_hit) {
  sun_trace_init_once();
  if (!g_sun_fp) return;
  if (g_sun_seq >= g_sun_max_events) return;
  g_sun_seq += 1ULL;
  if (fault_hit) {
    uint64_t mask = 1ULL << g_fault_bit;
    if (strcmp(g_fault_field, "rc") == 0) rc ^= mask;
    else if (strcmp(g_fault_field, "a0") == 0) a0 ^= mask;
    else if (strcmp(g_fault_field, "a1") == 0) a1 ^= mask;
    else if (strcmp(g_fault_field, "pay") == 0) h_pay ^= mask;
  }
  uint64_t hr = g_sun_h_run;
  hr = sun_fnv_str(hr, ev);
  hr = sun_fnv_u64(hr, rc);
  hr = sun_fnv_u64(hr, a0);
  hr = sun_fnv_u64(hr, a1);
  hr = sun_fnv_u64(hr, h_pay);
  g_sun_h_run = hr;
  fprintf(g_sun_fp,
          "SUN1\tseq=%" PRIu64 "\tev=%s\trc=%" PRIu64 "\ta0=%" PRIu64 "\ta1=%" PRIu64
          "\th_pay=%016" PRIx64 "\th_run=%016" PRIx64 "\n",
          g_sun_seq, ev, rc, a0, a1, h_pay, hr);
}

static uint64_t sun_hash_scpr(uint64_t rc, uint64_t out_p, uint64_t out_cap,
                              uint64_t *out_plen, uint64_t *out_paylen) {
  *out_plen = 0ULL;
  *out_paylen = 0ULL;
  uint64_t h = sun_fnv_u64(sun_fnv_init(), rc);
  if ((rc == 10ULL || rc == 20ULL) && out_p != 0ULL && out_cap >= 32ULL) {
    const uint8_t *b = (const uint8_t *)(uintptr_t)out_p;
    if (sun_rd32(b, 0u) == 0x52504353u) {
      uint64_t plen = (uint64_t)sun_rd32(b, 12u);
      uint64_t pay_off = (uint64_t)sun_rd32(b, 16u);
      uint64_t pay_len = (uint64_t)sun_rd32(b, 20u);
      uint64_t tot = pay_off + pay_len;
      *out_plen = plen;
      *out_paylen = pay_len;
      if (tot <= out_cap) {
        h = sun_fnv_bytes(h, b, (size_t)tot);
      }
    }
  }
  return h;
}

/* External helper queries inside CdclT (not wrapped, safe to read directly). */
extern uint32_t sundance_cdclt_num_steps(uint64_t st_h);
extern uint32_t sundance_cdclt_num_cc01(uint64_t st_h);
extern uint64_t sundance_cdclt_cc01_ptr(uint64_t st_h, uint32_t idx);
extern uint32_t sundance_cdclt_cc01_len(uint64_t st_h, uint32_t idx);

/* `__real_*` prototypes */
extern uint64_t __real_sundance_frontend_query_bytes(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
extern uint64_t __real_kissat_next_decision_variable(uint64_t);
extern uint64_t __real_kissat_solve_bytes(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
extern uint64_t __real_sundance_prop_close_frontend(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
extern uint64_t __real_sundance_bvpoly_try_emit(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
extern uint64_t __real_sundance_bv_lower_prob(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
extern uint64_t __real_bv_solve_bytes(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
extern uint32_t __real_sundance_cdclt_load_prob_bytes(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
extern void     __real_sundance_cdclt_backtrack(uint64_t,uint32_t);
extern uint64_t __real_sundance_cdclt_solve(uint64_t,uint32_t);
extern uint64_t __real_sundance_cdclt_solve_fe_bytes(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
extern uint32_t __real_sundance_lira_push(uint64_t);
extern void     __real_sundance_lira_backtrack(uint64_t,uint32_t);
extern uint64_t __real_sundance_lira_check_lira(uint64_t);
extern uint32_t __real_sundance_lira_extract_conflict_lits(uint64_t,uint64_t,uint32_t);
extern uint64_t __real_sundance_lira_emit_step_aux(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
extern uint64_t __real_sundance_lira_solve_cpcp(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
extern uint64_t __real_cpc_check_tseitin(uint64_t,uint64_t,uint64_t);
extern uint64_t __real_cpc_check_dt_quant(uint64_t,uint64_t,uint64_t);
extern uint64_t __real_cpc_check_array(uint64_t,uint64_t,uint64_t);
extern uint64_t __real_cpc_check_sub_cc(uint64_t,uint64_t);
extern uint64_t __real_cpc_check_sub_lfk(uint64_t,uint64_t,uint64_t);
extern uint64_t __real_cpc_check_sub_bvp(uint64_t,uint64_t);
extern uint64_t __real_cpc_check_sub_lia_bb(uint64_t,uint64_t);
extern uint64_t __real_cpc_check_sub_art(uint64_t,uint64_t);
extern uint64_t __real_cpc_check_sub_lrat(uint64_t,uint64_t);
extern uint64_t __real_cpc_check_sundance_core_bytes(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
extern uint64_t __real_sundance_validate_model_bytes(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
extern uint64_t __real_sundance_solve_and_check(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);

uint64_t sundance_frontend_query_bytes(uint64_t p0, uint64_t p1, uint64_t p2, uint64_t p3,
                                       uint64_t p4, uint64_t p5) {
  int fh = sun_check_fault_hit("FE_PROB");
  uint64_t rc = __real_sundance_frontend_query_bytes(p0, p1, p2, p3, p4, p5);
  if (fh && strcmp(g_fault_field, "ret") == 0) rc ^= (1ULL << g_fault_bit);
  uint64_t a0 = p1 & 0xFFFFFFFFULL, a1 = p1 >> 32;
  uint64_t h = sun_fnv_u64(sun_fnv_init(), rc);
  if (rc == 1ULL && p2 != 0ULL && p3 >= 104ULL) {
    const uint8_t *fe = (const uint8_t *)(uintptr_t)p2;
    uint32_t tmask = sun_rd32(fe, 40u);
    uint64_t poff = (uint64_t)sun_rd32(fe, 48u), plen = (uint64_t)sun_rd32(fe, 52u);
    uint64_t doff = (uint64_t)sun_rd32(fe, 64u), dlen = (uint64_t)sun_rd32(fe, 68u);
    uint32_t lid = sun_rd32(fe, 80u), unsup = sun_rd32(fe, 84u);
    a0 = (uint64_t)tmask;
    a1 = plen;
    h = sun_fnv_u64(h, (uint64_t)tmask);
    h = sun_fnv_u64(h, (uint64_t)lid);
    h = sun_fnv_u64(h, (uint64_t)unsup);
    if (poff + plen <= p3) h = sun_fnv_bytes(h, fe + poff, (size_t)plen);
    if (doff + dlen <= p3) h = sun_fnv_bytes(h, fe + doff, (size_t)dlen);
  }
  sun_emit_ev("FE_PROB", rc, a0, a1, h, fh);
  return rc;
}

uint64_t kissat_next_decision_variable(uint64_t p0) {
  int fh = sun_check_fault_hit("CDCL_DECIDE");
  uint64_t rc = __real_kissat_next_decision_variable(p0);
  if (fh && strcmp(g_fault_field, "ret") == 0) rc ^= (1ULL << g_fault_bit);
  uint64_t cnt = ++g_cnt_decide;
  uint64_t h = sun_fnv_u64(sun_fnv_u64(sun_fnv_init(), rc), cnt);
  sun_emit_ev("CDCL_DECIDE", rc, rc, cnt, h, fh);
  return rc;
}

uint64_t kissat_solve_bytes(uint64_t p0, uint64_t p1, uint64_t p2, uint64_t p3, uint64_t p4) {
  int fh = sun_check_fault_hit("KISSAT_SOLVE");
  uint64_t rc = __real_kissat_solve_bytes(p0, p1, p2, p3, p4);
  if (fh && strcmp(g_fault_field, "ret") == 0) rc ^= (1ULL << g_fault_bit);
  uint64_t h = sun_fnv_u64(sun_fnv_init(), rc);
  if (p0 != 0ULL && p1 > 0ULL) h = sun_fnv_bytes(h, (const void *)(uintptr_t)p0, (size_t)p1);
  sun_emit_ev("KISSAT_SOLVE", rc, p1, p4, h, fh);
  return rc;
}

uint64_t sundance_prop_close_frontend(uint64_t p0, uint64_t p1, uint64_t p2, uint64_t p3,
                                      uint64_t p4, uint64_t p5) {
  int fh = sun_check_fault_hit("PROP_CLOSE");
  uint64_t rc = __real_sundance_prop_close_frontend(p0, p1, p2, p3, p4, p5);
  if (fh && strcmp(g_fault_field, "ret") == 0) rc ^= (1ULL << g_fault_bit);
  uint64_t plen = 0ULL, paylen = 0ULL;
  uint64_t h = sun_hash_scpr(rc, p2, p3, &plen, &paylen);
  sun_emit_ev("PROP_CLOSE", rc, plen, paylen, h, fh);
  return rc;
}

uint64_t sundance_bvpoly_try_emit(uint64_t p0, uint64_t p1, uint64_t p2, uint64_t p3,
                                  uint64_t p4, uint64_t p5) {
  int fh = sun_check_fault_hit("BV_POLY");
  uint64_t rc = __real_sundance_bvpoly_try_emit(p0, p1, p2, p3, p4, p5);
  if (fh && strcmp(g_fault_field, "ret") == 0) rc ^= (1ULL << g_fault_bit);
  uint64_t h = sun_fnv_u64(sun_fnv_init(), rc);
  if (rc > 0ULL && rc <= p3 && p2 != 0ULL) {
    h = sun_fnv_bytes(h, (const void *)(uintptr_t)p2, (size_t)rc);
  }
  sun_emit_ev("BV_POLY", rc, p1, rc, h, fh);
  return rc;
}

uint64_t sundance_bv_lower_prob(uint64_t p0, uint64_t p1, uint64_t p2, uint64_t p3,
                                uint64_t p4, uint64_t p5) {
  int fh = sun_check_fault_hit("BV_LOWER");
  uint64_t rc = __real_sundance_bv_lower_prob(p0, p1, p2, p3, p4, p5);
  if (fh && strcmp(g_fault_field, "ret") == 0) rc ^= (1ULL << g_fault_bit);
  uint64_t h = sun_fnv_u64(sun_fnv_init(), rc);
  if (rc > 0ULL && rc <= p3 && p2 != 0ULL) {
    h = sun_fnv_bytes(h, (const void *)(uintptr_t)p2, (size_t)rc);
  }
  sun_emit_ev("BV_LOWER", rc, p1, rc, h, fh);
  return rc;
}

uint64_t bv_solve_bytes(uint64_t p0, uint64_t p1, uint64_t p2, uint64_t p3, uint64_t p4) {
  int fh = sun_check_fault_hit("BV_SOLVE");
  uint64_t rc = __real_bv_solve_bytes(p0, p1, p2, p3, p4);
  if (fh && strcmp(g_fault_field, "ret") == 0) rc ^= (1ULL << g_fault_bit);
  uint64_t h = sun_fnv_u64(sun_fnv_init(), rc);
  if (p0 != 0ULL && p1 > 0ULL) h = sun_fnv_bytes(h, (const void *)(uintptr_t)p0, (size_t)p1);
  sun_emit_ev("BV_SOLVE", rc, p1, p4, h, fh);
  return rc;
}

uint32_t sundance_cdclt_load_prob_bytes(uint64_t p0, uint64_t p1, uint64_t p2,
                                        uint64_t p3, uint64_t p4) {
  int fh = sun_check_fault_hit("CDCLT_LOAD");
  uint32_t rc = __real_sundance_cdclt_load_prob_bytes(p0, p1, p2, p3, p4);
  if (fh && strcmp(g_fault_field, "ret") == 0) rc ^= (uint32_t)(1u << (g_fault_bit & 31u));
  uint64_t h = sun_fnv_u64(sun_fnv_init(), (uint64_t)rc);
  if (p1 != 0ULL && p2 > 0ULL) h = sun_fnv_bytes(h, (const void *)(uintptr_t)p1, (size_t)p2);
  if (p3 != 0ULL && p4 > 0ULL) h = sun_fnv_bytes(h, (const void *)(uintptr_t)p3, (size_t)p4);
  sun_emit_ev("CDCLT_LOAD", (uint64_t)rc, p2, p4, h, fh);
  return rc;
}

void sundance_cdclt_backtrack(uint64_t p0, uint32_t p1) {
  int fh = sun_check_fault_hit("CDCLT_BACKTRACK");
  __real_sundance_cdclt_backtrack(p0, p1);
  uint64_t ns = (uint64_t)sundance_cdclt_num_steps(p0);
  uint64_t h = sun_fnv_u64(sun_fnv_u64(sun_fnv_init(), (uint64_t)p1), ns);
  sun_emit_ev("CDCLT_BACKTRACK", 0ULL, (uint64_t)p1, ns, h, fh);
}

uint64_t sundance_cdclt_solve(uint64_t p0, uint32_t p1) {
  int fh = sun_check_fault_hit("CDCLT_SOLVE");
  uint64_t rc = __real_sundance_cdclt_solve(p0, p1);
  if (fh && strcmp(g_fault_field, "ret") == 0) rc ^= (1ULL << g_fault_bit);
  uint32_t ns = sundance_cdclt_num_steps(p0);
  uint32_t ncc = sundance_cdclt_num_cc01(p0);
  uint64_t h = sun_fnv_u64(sun_fnv_init(), rc);
  h = sun_fnv_u64(h, (uint64_t)ns);
  h = sun_fnv_u64(h, (uint64_t)ncc);
  for (uint32_t i = 0u; i < ncc; i++) {
    uint64_t cp = sundance_cdclt_cc01_ptr(p0, i);
    uint32_t cl = sundance_cdclt_cc01_len(p0, i);
    if (cp != 0ULL && cl > 0u) h = sun_fnv_bytes(h, (const void *)(uintptr_t)cp, (size_t)cl);
  }
  sun_emit_ev("CDCLT_SOLVE", rc, (uint64_t)ns, (uint64_t)ncc, h, fh);
  return rc;
}

uint64_t sundance_cdclt_solve_fe_bytes(uint64_t p0, uint64_t p1, uint64_t p2, uint64_t p3,
                                       uint64_t p4, uint64_t p5) {
  int fh = sun_check_fault_hit("CDCLT_FE");
  uint64_t rc = __real_sundance_cdclt_solve_fe_bytes(p0, p1, p2, p3, p4, p5);
  if (fh && strcmp(g_fault_field, "ret") == 0) rc ^= (1ULL << g_fault_bit);
  uint64_t plen = 0ULL, paylen = 0ULL;
  uint64_t h = sun_hash_scpr(rc, p2, p3, &plen, &paylen);
  sun_emit_ev("CDCLT_FE", rc, plen, paylen, h, fh);
  return rc;
}

uint32_t sundance_lira_push(uint64_t p0) {
  int fh = sun_check_fault_hit("LIRA_PUSH");
  uint32_t rc = __real_sundance_lira_push(p0);
  if (fh && strcmp(g_fault_field, "ret") == 0) rc ^= (uint32_t)(1u << (g_fault_bit & 31u));
  uint64_t cnt = ++g_cnt_lira_push;
  uint64_t h = sun_fnv_u64(sun_fnv_u64(sun_fnv_init(), (uint64_t)rc), cnt);
  sun_emit_ev("LIRA_PUSH", (uint64_t)rc, (uint64_t)rc, cnt, h, fh);
  return rc;
}

void sundance_lira_backtrack(uint64_t p0, uint32_t p1) {
  int fh = sun_check_fault_hit("LIRA_BACKTRACK");
  __real_sundance_lira_backtrack(p0, p1);
  uint64_t cnt = ++g_cnt_lira_bt;
  uint64_t h = sun_fnv_u64(sun_fnv_u64(sun_fnv_init(), (uint64_t)p1), cnt);
  sun_emit_ev("LIRA_BACKTRACK", 0ULL, (uint64_t)p1, cnt, h, fh);
}

uint64_t sundance_lira_check_lira(uint64_t p0) {
  int fh = sun_check_fault_hit("LIRA_CHECK");
  uint64_t rc = __real_sundance_lira_check_lira(p0);
  if (fh && strcmp(g_fault_field, "ret") == 0) rc ^= (1ULL << g_fault_bit);
  uint64_t cnt = ++g_cnt_lira_chk;
  uint64_t h = sun_fnv_u64(sun_fnv_u64(sun_fnv_init(), rc), cnt);
  sun_emit_ev("LIRA_CHECK", rc, rc, cnt, h, fh);
  return rc;
}

uint32_t sundance_lira_extract_conflict_lits(uint64_t p0, uint64_t p1, uint32_t p2) {
  int fh = sun_check_fault_hit("LIRA_CONFLICT");
  uint32_t nc = __real_sundance_lira_extract_conflict_lits(p0, p1, p2);
  if (fh && strcmp(g_fault_field, "ret") == 0 && nc > 0u && p1 != 0ULL) {
    uint32_t *arr = (uint32_t *)(uintptr_t)p1;
    arr[0] ^= (uint32_t)(1u << (g_fault_bit & 31u));
  }
  uint64_t h = sun_fnv_u64(sun_fnv_init(), (uint64_t)nc);
  if (p1 != 0ULL && nc > 0u && nc <= p2) {
    h = sun_fnv_bytes(h, (const void *)(uintptr_t)p1, (size_t)nc * 4u);
  }
  sun_emit_ev("LIRA_CONFLICT", (uint64_t)nc, (uint64_t)nc, (uint64_t)p2, h, fh);
  return nc;
}

uint64_t sundance_lira_emit_step_aux(uint64_t p0, uint64_t p1, uint64_t p2,
                                     uint64_t p3, uint64_t p4) {
  (void)p3;
  int fh = sun_check_fault_hit("LIRA_STEP_AUX");
  uint64_t alen = __real_sundance_lira_emit_step_aux(p0, p1, p2, p3, p4);
  if (fh && strcmp(g_fault_field, "ret") == 0) alen ^= (1ULL << g_fault_bit);
  uint32_t opc_fl = (p4 != 0ULL && alen > 0ULL) ? sun_rd32((const uint8_t *)(uintptr_t)p4, 0u) : 0u;
  uint32_t na = (p4 != 0ULL && alen > 0ULL) ? sun_rd32((const uint8_t *)(uintptr_t)p4, 4u) : 0u;
  uint64_t h = sun_fnv_u64(sun_fnv_init(), (uint64_t)opc_fl);
  h = sun_fnv_u64(h, (uint64_t)na);
  if (alen > 0ULL && alen <= p2 && p1 != 0ULL) {
    h = sun_fnv_bytes(h, (const void *)(uintptr_t)p1, (size_t)alen);
  }
  sun_emit_ev("LIRA_STEP_AUX", alen, (uint64_t)opc_fl, alen, h, fh);
  return alen;
}

uint64_t sundance_lira_solve_cpcp(uint64_t p0, uint64_t p1, uint64_t p2, uint64_t p3,
                                  uint64_t p4, uint64_t p5) {
  int fh = sun_check_fault_hit("LIRA_CPCP");
  uint64_t rc = __real_sundance_lira_solve_cpcp(p0, p1, p2, p3, p4, p5);
  if (fh && strcmp(g_fault_field, "ret") == 0) rc ^= (1ULL << g_fault_bit);
  uint64_t plen = 0ULL, paylen = 0ULL;
  uint64_t h = sun_hash_scpr(rc, p2, p3, &plen, &paylen);
  sun_emit_ev("LIRA_CPCP", rc, plen, paylen, h, fh);
  return rc;
}

static inline uint64_t sun_step_word_off(uint64_t work_ptr, uint64_t step_ptr) {
  if (work_ptr == 0ULL || step_ptr == 0ULL) return 0ULL;
  const uint8_t *st = (const uint8_t *)(uintptr_t)work_ptr;
  uint64_t cert_ptr = (uint64_t)sun_rd32(st, 16u) | ((uint64_t)sun_rd32(st, 20u) << 32);
  return (step_ptr >= cert_ptr) ? ((step_ptr - cert_ptr) >> 2) : 0ULL;
}

#define WRAP_CHK_RULE3(EV_STR, FN_SYM) \
  uint64_t FN_SYM(uint64_t p0, uint64_t p1, uint64_t p2) { \
    int fh = sun_check_fault_hit(EV_STR); \
    uint64_t ok = __real_##FN_SYM(p0, p1, p2); \
    if (fh && strcmp(g_fault_field, "ret") == 0) ok ^= (1ULL << g_fault_bit); \
    uint64_t h = sun_fnv_u64(sun_fnv_u64(sun_fnv_init(), p2), ok); \
    sun_emit_ev(EV_STR, ok, p2, ok, h, fh); \
    return ok; \
  }

#define WRAP_CHK_SUB2(EV_STR, FN_SYM) \
  uint64_t FN_SYM(uint64_t p0, uint64_t p1) { \
    int fh = sun_check_fault_hit(EV_STR); \
    uint64_t ok = __real_##FN_SYM(p0, p1); \
    if (fh && strcmp(g_fault_field, "ret") == 0) ok ^= (1ULL << g_fault_bit); \
    uint64_t woff = sun_step_word_off(p0, p1); \
    uint64_t h = sun_fnv_u64(sun_fnv_u64(sun_fnv_init(), woff), ok); \
    sun_emit_ev(EV_STR, ok, woff, ok, h, fh); \
    return ok; \
  }

#define WRAP_CHK_SUB3(EV_STR, FN_SYM) \
  uint64_t FN_SYM(uint64_t p0, uint64_t p1, uint64_t p2) { \
    int fh = sun_check_fault_hit(EV_STR); \
    uint64_t ok = __real_##FN_SYM(p0, p1, p2); \
    if (fh && strcmp(g_fault_field, "ret") == 0) ok ^= (1ULL << g_fault_bit); \
    uint64_t woff = sun_step_word_off(p0, p1); \
    uint64_t h = sun_fnv_u64(sun_fnv_u64(sun_fnv_u64(sun_fnv_init(), woff), p2), ok); \
    sun_emit_ev(EV_STR, ok, woff, p2, h, fh); \
    return ok; \
  }

WRAP_CHK_RULE3("CHK_TSEITIN",  cpc_check_tseitin)
WRAP_CHK_RULE3("CHK_DT_QUANT", cpc_check_dt_quant)
WRAP_CHK_RULE3("CHK_ARRAY",    cpc_check_array)
WRAP_CHK_SUB2("CHK_SUB_CC",    cpc_check_sub_cc)
WRAP_CHK_SUB3("CHK_SUB_LFK",   cpc_check_sub_lfk)
WRAP_CHK_SUB2("CHK_SUB_BVP",   cpc_check_sub_bvp)
WRAP_CHK_SUB2("CHK_SUB_LIA",   cpc_check_sub_lia_bb)
WRAP_CHK_SUB2("CHK_SUB_ART",   cpc_check_sub_art)
WRAP_CHK_SUB2("CHK_SUB_LRAT",  cpc_check_sub_lrat)

uint64_t cpc_check_sundance_core_bytes(uint64_t p0, uint64_t p1, uint64_t p2, uint64_t p3,
                                       uint64_t p4, uint64_t p5) {
  int fh = sun_check_fault_hit("CHK_DONE");
  uint64_t rc = __real_cpc_check_sundance_core_bytes(p0, p1, p2, p3, p4, p5);
  if (fh && strcmp(g_fault_field, "ret") == 0) rc ^= (1ULL << g_fault_bit);
  uint64_t h = sun_fnv_u64(sun_fnv_init(), rc);
  if (p0 != 0ULL && p1 > 0ULL) h = sun_fnv_bytes(h, (const void *)(uintptr_t)p0, (size_t)p1);
  if (p2 != 0ULL && p3 > 0ULL) h = sun_fnv_bytes(h, (const void *)(uintptr_t)p2, (size_t)p3);
  sun_emit_ev("CHK_DONE", rc, p1, p3, h, fh);
  return rc;
}

uint64_t sundance_validate_model_bytes(uint64_t p0, uint64_t p1, uint64_t p2, uint64_t p3,
                                       uint64_t p4, uint64_t p5) {
  int fh = sun_check_fault_hit("MDL_VALID");
  uint64_t rc = __real_sundance_validate_model_bytes(p0, p1, p2, p3, p4, p5);
  if (fh && strcmp(g_fault_field, "ret") == 0) rc ^= (1ULL << g_fault_bit);
  uint64_t h = sun_fnv_u64(sun_fnv_init(), rc);
  if (p0 != 0ULL && p1 > 0ULL) h = sun_fnv_bytes(h, (const void *)(uintptr_t)p0, (size_t)p1);
  if (p2 != 0ULL && p3 > 0ULL) h = sun_fnv_bytes(h, (const void *)(uintptr_t)p2, (size_t)p3);
  sun_emit_ev("MDL_VALID", rc, p1, p3, h, fh);
  return rc;
}

uint64_t sundance_solve_and_check(uint64_t p0, uint64_t p1, uint64_t p2, uint64_t p3,
                                  uint64_t p4, uint64_t p5) {
  int fh = sun_check_fault_hit("SUND_DONE");
  uint64_t rc = __real_sundance_solve_and_check(p0, p1, p2, p3, p4, p5);
  if (fh && strcmp(g_fault_field, "ret") == 0) rc ^= (1ULL << g_fault_bit);
  uint64_t ocap = p3 & 0xFFFFFFFFULL;
  uint64_t eng = 0ULL, nsteps = 0ULL;
  uint64_t h = sun_fnv_u64(sun_fnv_init(), rc);
  if (p2 != 0ULL && ocap >= 64ULL) {
    const uint8_t *ob = (const uint8_t *)(uintptr_t)p2;
    eng = (uint64_t)sun_rd32(ob, 12u);
    nsteps = (uint64_t)sun_rd32(ob, 60u);
    size_t pe = sun_rd32(ob, 40u) ? (size_t)sun_rd32(ob, 36u) + (size_t)sun_rd32(ob, 40u) : 64u;
    size_t ce = sun_rd32(ob, 48u) ? (size_t)sun_rd32(ob, 44u) + (size_t)sun_rd32(ob, 48u) : pe;
    size_t me = sun_rd32(ob, 56u) ? (size_t)sun_rd32(ob, 52u) + (size_t)sun_rd32(ob, 56u) : ce;
    size_t tot = pe > ce ? (pe > me ? pe : me) : (ce > me ? ce : me);
    if (tot <= (size_t)ocap) h = sun_fnv_bytes(h, ob, tot);
  }
  sun_emit_ev("SUND_DONE", rc, eng, nsteps, h, fh);
  return rc;
}

extern uint64_t sundance_solve_smt2_bytes(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);

static uint8_t *rd_file_all(const char *path, size_t *out_len) {
  FILE *f = fopen(path, "rb");
  if (!f) { perror(path); exit(2); }
  if (fseek(f, 0, SEEK_END) != 0) exit(2);
  long sz = ftell(f);
  if (sz < 0 || fseek(f, 0, SEEK_SET) != 0) exit(2);
  uint8_t *buf = (uint8_t *)calloc((size_t)(sz > 0 ? sz : 1), 1u);
  if (!buf) exit(3);
  if (sz > 0 && fread(buf, 1u, (size_t)sz, f) != (size_t)sz) exit(3);
  fclose(f);
  *out_len = (size_t)sz;
  return buf;
}

int main(int argc, char **argv) {
  if (argc < 5) {
    fprintf(stderr, "usage: %s <smt2_path> <out_cap> <work_cap> <sund_out_path>\n", argv[0]);
    return 2;
  }
  sun_trace_init_once();
  size_t ilen = 0u;
  uint8_t *ib = rd_file_all(argv[1], &ilen);
  size_t ocap = (size_t)strtoull(argv[2], NULL, 10);
  size_t wcap = (size_t)strtoull(argv[3], NULL, 10);
  uint8_t *ob = (uint8_t *)calloc(ocap, 1u);
  uint8_t *wb = (uint8_t *)calloc(wcap, 1u);
  if (!ob || !wb) return 3;

  uint64_t rc = sundance_solve_smt2_bytes(
      (uint64_t)(uintptr_t)ib, (uint64_t)ilen,
      (uint64_t)(uintptr_t)ob, (uint64_t)ocap,
      (uint64_t)(uintptr_t)wb, (uint64_t)wcap);

  size_t tot = 0u;
  if (ocap >= 64u && sun_rd32(ob, 0u) == 0x444E5553u) {
    size_t pe = sun_rd32(ob, 40u) ? (size_t)sun_rd32(ob, 36u) + (size_t)sun_rd32(ob, 40u) : 64u;
    size_t ce = sun_rd32(ob, 48u) ? (size_t)sun_rd32(ob, 44u) + (size_t)sun_rd32(ob, 48u) : pe;
    size_t me = sun_rd32(ob, 56u) ? (size_t)sun_rd32(ob, 52u) + (size_t)sun_rd32(ob, 56u) : ce;
    tot = pe > ce ? (pe > me ? pe : me) : (ce > me ? ce : me);
    if (tot > ocap) tot = 64u;
  }
  FILE *fo = fopen(argv[4], "wb");
  if (!fo) return 4;
  if (tot > 0u && fwrite(ob, 1u, tot, fo) != tot) return 4;
  fclose(fo);

  if (g_sun_fp && g_sun_fp != stdout) {
    fflush(g_sun_fp);
    fclose(g_sun_fp);
    g_sun_fp = NULL;
  }
  printf("RC=%" PRIu64 " BYTES=%zu\n", rc, tot);
  free(ib);
  free(ob);
  free(wb);
  return 0;
}
"""
)


DEFAULT_LANES: str = (
    "c0,asan,qbe_arm64" if platform.machine().lower() in ("aarch64", "arm64") else "c0,asan,qbe_x64"
)
TIER1_THEORIES: tuple[str, ...] = tuple(curate_smtlib.THEORIES)


def default_lanes_for_host(machine: str | None = None) -> tuple[str, ...]:
    """Return host-native runnable lockstep lanes for x86_64 or aarch64."""
    arch = (machine or platform.machine()).lower()
    if arch in ("aarch64", "arm64"):
        return ("c0", "asan", "qbe_arm64")
    return ("c0", "asan", "qbe_x64")


def parse_lanes(raw: str) -> list[str]:
    out: list[str] = []
    for tok in raw.split(","):
        k = tok.strip().lower()
        if not k:
            continue
        alias = {
            "c0-direct": "c0",
            "c0_direct": "c0",
            "printc-asan": "asan",
            "printc_asan": "asan",
            "leanqbe-x64": "qbe_x64",
            "leanqbe_x64": "qbe_x64",
            "leanqbe-arm64": "qbe_arm64",
            "leanqbe_arm64": "qbe_arm64",
        }.get(k, k)
        if alias not in SUPPORTED_LANES:
            raise ValueError(f"Unsupported lane {tok!r}; expected subset of {SUPPORTED_LANES}")
        if alias not in out:
            out.append(alias)
    if not out:
        raise ValueError("At least one lane must be specified")
    return out


def _sundance_source_fingerprint(root: pathlib.Path) -> str:
    h = hashlib.sha256()
    h.update(_build_emitter_lean_source("x86_64").encode("utf-8"))
    h.update(_build_emitter_lean_source("aarch64").encode("utf-8"))
    for sub in ("LeanQbe/T/Examples/Sundance/Src", "LeanQbe/T/Examples/Cpc/CheckCore/Src"):
        d = root / sub
        if d.is_dir():
            for fp in sorted(d.glob("*.lean")):
                h.update(fp.name.encode("utf-8"))
                h.update(hashlib.sha256(fp.read_bytes()).digest())
    return h.hexdigest()[:20]


def _run_checked(
    cmd: list[str],
    cwd: pathlib.Path | None = None,
    env: dict[str, str] | None = None,
    timeout: float = 600.0,
) -> subprocess.CompletedProcess[str]:
    res = subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        env=env,
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )
    if res.returncode != 0:
        raise RuntimeError(
            f"Command failed (rc={res.returncode}): {' '.join(cmd)}\n"
            f"stdout:\n{res.stdout}\nstderr:\n{res.stderr}"
        )
    return res


def _find_host_c_compiler(want_asan: bool = False) -> str:
    """Locate a working host C99 compiler (supporting ASan+UBSan when `want_asan=True`)."""
    candidates: list[str] = []
    crosstool = "/google/src/head/depot/google3/third_party/crosstool/v18/stable/installs/llvm/bin/clang"
    for c in ("/usr/bin/clang", "/usr/bin/gcc", crosstool, shutil.which("clang") or "", shutil.which("gcc") or ""):
        if c and pathlib.Path(c).is_file() and c not in candidates:
            candidates.append(c)
    if not want_asan:
        return candidates[0] if candidates else ac.find_cc("x86_64")
    for cc in candidates:
        probe = subprocess.run(
            [cc, "-x", "c", "-fsanitize=address,undefined", "-", "-o", "/dev/null"],
            input="int main(void){return 0;}\n",
            capture_output=True,
            text=True,
            check=False,
        )
        if probe.returncode == 0:
            return cc
    raise RuntimeError(f"No ASan+UBSan-capable compiler found among {candidates}")


def prepare_and_build_lanes(
    work_dir: pathlib.Path = DEFAULT_CACHE_DIR,
    root: pathlib.Path = ROOT,
    lanes: Sequence[str] = ("c0", "asan", "qbe_x64"),
    jobs: int = 16,
    force_rebuild: bool = False,
) -> dict[str, pathlib.Path]:
    """Emit instrumented sources once and compile requested lockstep lanes in parallel."""
    fp = _sundance_source_fingerprint(root)
    bdir = work_dir.resolve() / f"build_{fp}"
    bdir.mkdir(parents=True, exist_ok=True)
    bin_dir = bdir / "bin"
    bin_dir.mkdir(parents=True, exist_ok=True)

    need_x64_modes: list[str] = []
    if any(l in lanes for l in ("c0", "asan")) and (
        force_rebuild or not (bdir / f"sundance_inst_{NUM_SHARDS - 1}.c").is_file()
    ):
        need_x64_modes.append("c99")
    if "qbe_x64" in lanes and (
        force_rebuild or not (bdir / f"sundance_inst_x86_64_{NUM_SHARDS - 1}.s").is_file()
    ):
        need_x64_modes.append("asm")
    need_arm64 = "qbe_arm64" in lanes and (
        force_rebuild or not (bdir / f"sundance_inst_aarch64_{NUM_SHARDS - 1}.s").is_file()
    )

    if need_x64_modes:
        emit_bin = bin_dir / "EmitSundanceLockstep_x86_64"
        if force_rebuild or not emit_bin.is_file():
            emit_lean = bdir / "EmitSundanceLockstep_x86_64.lean"
            emit_lean.write_text(_build_emitter_lean_source("x86_64"), encoding="utf-8")
            link_native.link_executables(
                root,
                bin_dir,
                [("EmitSundanceLockstep_x86_64", str(emit_lean))],
                obj_dir=bdir / "lean_obj",
                skip_build=False,
                use_build_bounded=True,
                jobs=jobs,
            )
        env = dict(os.environ)
        env["LEAN_NUM_THREADS"] = str(max(1, jobs))
        _run_checked([str(emit_bin), ",".join(need_x64_modes), str(bdir)], cwd=root, env=env, timeout=600.0)

    if need_arm64:
        emit_bin_arm = bin_dir / "EmitSundanceLockstep_aarch64"
        if force_rebuild or not emit_bin_arm.is_file():
            emit_lean_arm = bdir / "EmitSundanceLockstep_aarch64.lean"
            emit_lean_arm.write_text(_build_emitter_lean_source("aarch64"), encoding="utf-8")
            link_native.link_executables(
                root,
                bin_dir,
                [("EmitSundanceLockstep_aarch64", str(emit_lean_arm))],
                obj_dir=bdir / "lean_obj",
                skip_build=False,
                use_build_bounded=True,
                jobs=jobs,
            )
        env = dict(os.environ)
        env["LEAN_NUM_THREADS"] = str(max(1, jobs))
        _run_checked([str(emit_bin_arm), "asm", str(bdir)], cwd=root, env=env, timeout=600.0)

    hooks_c = bdir / "sun_trace_hooks.c"
    hooks_changed = force_rebuild or (not hooks_c.is_file()) or (hooks_c.read_text(encoding="utf-8") != SUN_TRACE_HOOKS_C)
    if hooks_changed:
        hooks_c.write_text(SUN_TRACE_HOOKS_C, encoding="utf-8")

    rt_inc = f"-I{root / 'LeanQbe/T/Runtime'}"
    bdir_inc = f"-I{bdir}"
    cc_fast = _find_host_c_compiler(want_asan=False)
    cc_asan = _find_host_c_compiler(want_asan=True) if "asan" in lanes else cc_fast

    obj_dir = bdir / "objs"
    obj_dir.mkdir(parents=True, exist_ok=True)
    obj_tasks: list[list[str]] = []
    link_tasks: list[list[str]] = []
    out_bins: dict[str, pathlib.Path] = {}

    if "c0" in lanes:
        exe = bin_dir / "sundance_lockstep_c0"
        out_bins["c0"] = exe
        if force_rebuild or hooks_changed or not exe.is_file():
            c0_objs = [obj_dir / f"c0_{si}.o" for si in range(NUM_SHARDS)]
            for si, o_p in enumerate(c0_objs):
                if force_rebuild or not o_p.is_file():
                    obj_tasks.append([
                        cc_fast, "-std=c99", "-O2", "-fwrapv", "-fno-strict-aliasing",
                        "-Wno-unused-variable", "-Wno-unused-parameter", "-Wno-unused-label",
                        rt_inc, bdir_inc, "-c", str(bdir / f"sundance_inst_{si}.c"), "-o", str(o_p),
                    ])
            hk_o = obj_dir / "c0_hooks.o"
            obj_tasks.append([cc_fast, "-std=c99", "-O2", "-c", str(hooks_c), "-o", str(hk_o)])
            link_tasks.append([cc_fast, *[str(o) for o in c0_objs], str(hk_o), "-lm", "-o", str(exe)])

    if "asan" in lanes:
        exe = bin_dir / "sundance_lockstep_asan"
        out_bins["asan"] = exe
        if force_rebuild or hooks_changed or not exe.is_file():
            asan_objs = [obj_dir / f"asan_{si}.o" for si in range(NUM_SHARDS)]
            for si, o_p in enumerate(asan_objs):
                if force_rebuild or not o_p.is_file():
                    obj_tasks.append([
                        cc_asan, "-std=c99", "-O1", "-fsanitize=address,undefined",
                        "-fno-sanitize-recover=all",
                        "-Wno-unused-variable", "-Wno-unused-parameter", "-Wno-unused-label",
                        rt_inc, bdir_inc, "-c", str(bdir / f"sundance_inst_{si}.c"), "-o", str(o_p),
                    ])
            hk_o = obj_dir / "asan_hooks.o"
            obj_tasks.append([
                cc_asan, "-std=c99", "-O1", "-fsanitize=address,undefined",
                "-fno-sanitize-recover=all", "-c", str(hooks_c), "-o", str(hk_o),
            ])
            link_tasks.append([
                cc_asan, "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                *[str(o) for o in asan_objs], str(hk_o), "-lm", "-o", str(exe),
            ])

    if "qbe_x64" in lanes:
        exe = bin_dir / "sundance_lockstep_qbe_x64"
        out_bins["qbe_x64"] = exe
        if force_rebuild or hooks_changed or not exe.is_file():
            qbe_objs = [obj_dir / f"qbe_x64_{si}.o" for si in range(NUM_SHARDS)]
            for si, o_p in enumerate(qbe_objs):
                if force_rebuild or not o_p.is_file():
                    obj_tasks.append([
                        cc_fast, "-c", str(bdir / f"sundance_inst_x86_64_{si}.s"), "-o", str(o_p),
                    ])
            hk_o = obj_dir / "qbe_x64_hooks.o"
            obj_tasks.append([cc_fast, "-std=c99", "-O2", "-c", str(hooks_c), "-o", str(hk_o)])
            link_tasks.append([cc_fast, *[str(o) for o in qbe_objs], str(hk_o), "-lm", "-o", str(exe)])

    if "qbe_arm64" in lanes:
        cc_arm = ac.find_cc("aarch64")
        arm_objs = [obj_dir / f"qbe_arm64_{si}.o" for si in range(NUM_SHARDS)]
        out_bins["qbe_arm64"] = arm_objs[0]
        for si, o_p in enumerate(arm_objs):
            if force_rebuild or not o_p.is_file():
                arm_cmd = [cc_arm]
                if "clang" in pathlib.Path(cc_arm).name:
                    arm_cmd.append("-Wno-unused-command-line-argument")
                arm_cmd.extend(["-c", str(bdir / f"sundance_inst_aarch64_{si}.s"), "-o", str(o_p)])
                obj_tasks.append(arm_cmd)
        if platform.machine() in ("aarch64", "arm64"):
            exe_arm = bin_dir / "sundance_lockstep_qbe_arm64"
            out_bins["qbe_arm64"] = exe_arm
            if force_rebuild or not exe_arm.is_file():
                hk_o = obj_dir / "qbe_arm64_hooks.o"
                obj_tasks.append([cc_arm, "-std=c99", "-O2", "-c", str(hooks_c), "-o", str(hk_o)])
                link_tasks.append([cc_arm, *[str(o) for o in arm_objs], str(hk_o), "-lm", "-o", str(exe_arm)])

    if obj_tasks:
        with ThreadPoolExecutor(max_workers=min(len(obj_tasks), max(1, jobs))) as ex:
            for fut in [ex.submit(_run_checked, cmd, root, None, 600.0) for cmd in obj_tasks]:
                fut.result()
    if link_tasks:
        with ThreadPoolExecutor(max_workers=min(len(link_tasks), max(1, jobs))) as ex:
            for fut in [ex.submit(_run_checked, cmd, root, None, 600.0) for cmd in link_tasks]:
                fut.result()

    return out_bins


def run_lane_trace(
    exe: pathlib.Path,
    smt2_path: pathlib.Path,
    trace_out: pathlib.Path,
    sund_out: pathlib.Path,
    *,
    out_cap: int = DEFAULT_OUT_CAP,
    work_cap: int = DEFAULT_WORK_CAP,
    max_events: int = DEFAULT_MAX_EVENTS,
    fault_spec: str | None = None,
    timeout_s: float = DEFAULT_TIMEOUT_S,
) -> dict[str, Any]:
    """Execute one instrumented lane binary on `smt2_path` and capture trace + SUND bytes."""
    env = dict(os.environ)
    env["SUN_TRACE_OUT"] = str(trace_out)
    env["SUN_MAX_EVENTS"] = str(max_events)
    if "asan" in exe.name:
        env["ASAN_OPTIONS"] = "detect_leaks=0:halt_on_error=1"
        env["UBSAN_OPTIONS"] = "halt_on_error=1:print_stacktrace=1"
    if fault_spec:
        env["SUN_FAULT_SPEC"] = fault_spec
    else:
        env.pop("SUN_FAULT_SPEC", None)

    t0 = time.monotonic()
    proc = subprocess.run(
        [str(exe), str(smt2_path), str(out_cap), str(work_cap), str(sund_out)],
        env=env,
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        timeout=timeout_s,
        check=False,
    )
    elapsed_ms = (time.monotonic() - t0) * 1000.0
    if proc.returncode != 0:
        raise RuntimeError(
            f"Lane {exe.name} failed (exit={proc.returncode}) on {smt2_path}:\n"
            f"stdout: {proc.stdout}\nstderr: {proc.stderr}"
        )
    sund_bytes = sund_out.read_bytes() if sund_out.is_file() else b""
    trace_lines = (
        trace_out.read_text(encoding="utf-8").splitlines() if trace_out.is_file() else []
    )
    return {
        "exit_code": proc.returncode,
        "stdout": proc.stdout.strip(),
        "elapsed_ms": round(elapsed_ms, 3),
        "sund_sha256": hashlib.sha256(sund_bytes).hexdigest(),
        "sund_bytes_len": len(sund_bytes),
        "verdict_u32": int.from_bytes(sund_bytes[8:12], "little") if len(sund_bytes) >= 64 else -1,
        "engine_id": int.from_bytes(sund_bytes[12:16], "little") if len(sund_bytes) >= 64 else -1,
        "trace_lines": trace_lines,
    }


def diagnose_instance(
    case_id: str,
    theory: str,
    smt2_text: str,
    bins: dict[str, pathlib.Path],
    lanes: Sequence[str] = ("c0", "asan", "qbe_x64"),
    *,
    fault_lane: str | None = None,
    fault_spec: str | None = None,
    timeout_s: float = DEFAULT_TIMEOUT_S,
) -> dict[str, Any]:
    """Run all runnable lanes on one SMT-LIB2 instance and compare every lane vs reference."""
    runnable = [l for l in lanes if l in bins and not bins[l].name.endswith(".o")]
    obj_only = [l for l in lanes if l in bins and bins[l].name.endswith(".o")]
    if len(runnable) < 2 and fault_spec is None:
        raise ValueError(f"Need >= 2 runnable lanes for lockstep diff, got {runnable}")

    with tempfile.TemporaryDirectory(prefix=f"sun_ls_{case_id}_") as td:
        tdir = pathlib.Path(td)
        smt2_p = tdir / f"{case_id}.smt2"
        smt2_p.write_text(smt2_text, encoding="utf-8")

        lane_runs: dict[str, dict[str, Any]] = {}
        for ln in runnable:
            fspec = fault_spec if (fault_lane == ln) else None
            lane_runs[ln] = run_lane_trace(
                bins[ln],
                smt2_p,
                tdir / f"{ln}.trace",
                tdir / f"{ln}.sund",
                fault_spec=fspec,
                timeout_s=timeout_s,
            )

    ref_lane = runnable[0]
    ref_run = lane_runs[ref_lane]
    comparisons: list[dict[str, Any]] = []
    all_lockstep = True
    all_sund_exact = True

    for cand_lane in runnable[1:]:
        cand_run = lane_runs[cand_lane]
        diff = find_first_divergence(
            ref_run["trace_lines"],
            cand_run["trace_lines"],
            ref_label=ref_lane,
            cand_label=cand_lane,
        )
        sund_match = ref_run["sund_sha256"] == cand_run["sund_sha256"]
        diff["sund_bytes_equal"] = sund_match
        if not diff["lockstep"]:
            all_lockstep = False
        if not sund_match:
            all_sund_exact = False
        comparisons.append(diff)

    return {
        "case_id": case_id,
        "theory": theory,
        "lockstep": all_lockstep and all_sund_exact,
        "trace_lockstep": all_lockstep,
        "sund_bytes_lockstep": all_sund_exact,
        "ref_lane": ref_lane,
        "runnable_lanes": runnable,
        "assembled_only_lanes": obj_only,
        "verdict_u32": ref_run["verdict_u32"],
        "engine_id": ref_run["engine_id"],
        "event_count": len(ref_run["trace_lines"]),
        "sund_sha256": ref_run["sund_sha256"],
        "lane_elapsed_ms": {ln: lane_runs[ln]["elapsed_ms"] for ln in runnable},
        "comparisons": comparisons,
    }


def select_smoke_entries(
    manifest_entries: Sequence[dict[str, Any]],
    per_theory: int = 2,
    limit: int | None = None,
) -> list[dict[str, Any]]:
    """Select a stratified fast smoke subset covering SAT + UNSAT across every theory."""
    by_theory: dict[str, list[dict[str, Any]]] = {}
    for ent in manifest_entries:
        # Prefer fast `<10ms` and `10-200ms` tiers in smoke mode so all 12 theories run in <2s.
        if ent.get("t") in ("<10ms", "10-200ms"):
            by_theory.setdefault(ent["theory"], []).append(ent)
    selected: list[dict[str, Any]] = []
    for th in sorted(by_theory.keys()):
        rows = by_theory[th]
        sats = [r for r in rows if r.get("expected_status") == "sat"]
        unsats = [r for r in rows if r.get("expected_status") == "unsat"]
        picks: list[dict[str, Any]] = []
        for idx in range(max(len(sats), len(unsats))):
            if len(picks) >= per_theory:
                break
            if idx < len(unsats):
                picks.append(unsats[idx])
            if len(picks) < per_theory and idx < len(sats):
                picks.append(sats[idx])
        selected.extend(picks)
    if limit is not None:
        selected = selected[:limit]
    return selected


def select_tier1_entries(
    manifest_entries: Sequence[dict[str, Any]],
    theories: Sequence[str] = TIER1_THEORIES,
    limit: int | None = None,
) -> list[dict[str, Any]]:
    """Select 1 fast SAT + 1 fast UNSAT case across every Tier-1 core theory (`24` cases)."""
    selected: list[dict[str, Any]] = []
    tier_rank = {"<10ms": 0, "10-200ms": 1, "0.2-5s": 2, "5-30s": 3}
    for th in theories:
        th_rows = sorted(
            (e for e in manifest_entries if e.get("theory") == th),
            key=lambda e: (tier_rank.get(str(e.get("t", "")), 9), 0 if e.get("s") == "smt" else 1),
        )
        sat_pick = next((e for e in th_rows if e.get("expected_status") == "sat"), None)
        unsat_pick = next((e for e in th_rows if e.get("expected_status") == "unsat"), None)
        if sat_pick is None or unsat_pick is None:
            raise ValueError(f"Tier-1 manifest missing SAT/UNSAT coverage for theory {th!r}")
        selected.extend((unsat_pick, sat_pick))
    if limit is not None:
        selected = selected[:limit]
    return selected


def format_lockstep_markdown(reports: Sequence[dict[str, Any]]) -> str:
    """Render a concise Markdown summary table of cross-lane FNV-64 lockstep results."""
    total = len(reports)
    ok_cnt = sum(1 for r in reports if r["lockstep"])
    lines = [
        "# Sundance Cross-Lane FNV-64 Lockstep Report",
        "",
        f"- **Instances Checked:** `{total}`",
        f"- **Exact Event + SUND Byte Lockstep:** `{ok_cnt} / {total}`",
        "",
        "| Case ID | Theory | Engine | Verdict | Events | Status | First Divergence |",
        "|---|---|---:|---:|---:|---|---|",
    ]
    for rep in reports:
        if rep["lockstep"]:
            status = "LOCKSTEP"
            div_desc = "-"
        else:
            status = "DIVERGED"
            bad = next((c for c in rep["comparisons"] if not c["lockstep"]), None)
            if bad is not None:
                flds = ",".join(d["field"] for d in bad["field_diffs"])
                div_desc = (
                    f"{bad['cand_lane']} seq={bad['first_div_seq']} "
                    f"({bad['subsystem']}: {flds})"
                )
            else:
                div_desc = "SUND output byte mismatch"
        lines.append(
            f"| `{rep['case_id']}` | `{rep['theory']}` | `{rep['engine_id']}` | "
            f"`{rep['verdict_u32']}` | `{rep['event_count']}` | **{status}** | {div_desc} |"
        )
    return "\n".join(lines) + "\n"


def load_cases_from_arg(
    path: pathlib.Path,
    smoke: bool,
    limit: int | None,
    *,
    tier1: bool = False,
) -> list[tuple[str, str, str]]:
    """Load `(case_id, theory, smt2_text)` tuples from a manifest JSON or `.smt2` file."""
    if path.suffix == ".json":
        data = json.loads(path.read_text(encoding="utf-8"))
        entries = data["entries"]
        if tier1:
            chosen = select_tier1_entries(entries, limit=limit)
        elif smoke:
            chosen = select_smoke_entries(entries, per_theory=2, limit=limit)
        else:
            chosen = entries[:limit] if limit is not None else entries
        return [(e["id"], e["theory"], curate_smtlib.materialize_entry(e)) for e in chosen]
    return [(path.stem, "SMT2", path.read_text(encoding="utf-8"))]


def build_arg_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        description="Sundance FNV-64 cross-lane event-hash lockstep harness (C0-direct vs PrintC-ASan vs LeanQbe)."
    )
    ap.add_argument(
        "inputs",
        nargs="*",
        type=pathlib.Path,
        help="Manifest JSON (`bench/sundance/manifest_dev.json`) or `.smt2` file(s).",
    )
    ap.add_argument(
        "--smoke",
        nargs="?",
        const="__DEFAULT_MANIFEST__",
        default=None,
        help="Run stratified fast smoke lockstep gate across all theories in manifest_dev.json.",
    )
    ap.add_argument(
        "--tier1",
        nargs="?",
        const="__DEFAULT_MANIFEST__",
        default=None,
        help="Run <5s Tier-1 12-theory CI lockstep sentinel across SAT+UNSAT pairs in manifest_dev.json.",
    )
    ap.add_argument(
        "--lanes",
        default=DEFAULT_LANES,
        help=(
            f"Comma-separated lanes to compare (host default: {DEFAULT_LANES}; "
            f"supported: {', '.join(SUPPORTED_LANES)})."
        ),
    )
    ap.add_argument("--limit", type=int, default=None, help="Cap number of instances run.")
    ap.add_argument("--timeout", type=float, default=DEFAULT_TIMEOUT_S, help="Per-lane timeout (s).")
    ap.add_argument("--work-dir", type=pathlib.Path, default=DEFAULT_CACHE_DIR)
    ap.add_argument("--jobs", type=int, default=16)
    ap.add_argument("--force-rebuild", action="store_true")
    ap.add_argument(
        "--inject-fault",
        default=None,
        help="Optional fault spec `<EV>:<OCC>:<FIELD>:<BIT>` injected into the last lane.",
    )
    ap.add_argument("--json-out", type=pathlib.Path, default=None)
    ap.add_argument("--markdown-out", type=pathlib.Path, default=None)
    return ap


def main(argv: Sequence[str] | None = None) -> int:
    t_total0 = time.monotonic()
    ap = build_arg_parser()
    args = ap.parse_args(argv)
    lanes = parse_lanes(args.lanes)

    tier1_mode = args.tier1 is not None
    smoke_mode = (args.smoke is not None) and not tier1_mode
    targets: list[pathlib.Path] = list(args.inputs)
    if args.tier1 and args.tier1 != "__DEFAULT_MANIFEST__":
        targets.insert(0, pathlib.Path(args.tier1))
    elif args.smoke and args.smoke != "__DEFAULT_MANIFEST__":
        targets.insert(0, pathlib.Path(args.smoke))
    if not targets:
        targets = [ROOT / "bench/sundance/manifest_dev.json"]

    cases: list[tuple[str, str, str]] = []
    for tgt in targets:
        cases.extend(load_cases_from_arg(tgt, smoke=smoke_mode, limit=args.limit, tier1=tier1_mode))
    if args.limit is not None:
        cases = cases[: args.limit]
    if not cases:
        raise ValueError("No SMT-LIB2 cases selected")

    bins = prepare_and_build_lanes(
        work_dir=args.work_dir,
        root=ROOT,
        lanes=lanes,
        jobs=args.jobs,
        force_rebuild=args.force_rebuild,
    )

    runnable = [l for l in lanes if l in bins and not bins[l].name.endswith(".o")]
    fault_lane = runnable[-1] if (args.inject_fault and runnable) else None

    t_exec0 = time.monotonic()
    max_workers = min(len(cases), max(1, args.jobs))

    def _run_case(item: tuple[str, str, str]) -> dict[str, Any]:
        cid, theory, smt2 = item
        return diagnose_instance(
            cid,
            theory,
            smt2,
            bins=bins,
            lanes=lanes,
            fault_lane=fault_lane,
            fault_spec=args.inject_fault,
            timeout_s=args.timeout,
        )

    if max_workers > 1:
        with ThreadPoolExecutor(max_workers=max_workers) as ex:
            reports = list(ex.map(_run_case, cases))
    else:
        reports = [_run_case(item) for item in cases]

    exec_ms = (time.monotonic() - t_exec0) * 1000.0
    total_ms = (time.monotonic() - t_total0) * 1000.0
    covered_theories = sorted({r["theory"] for r in reports})
    missing_tier1: list[str] = []
    if tier1_mode and args.limit is None:
        missing_tier1 = [th for th in TIER1_THEORIES if th not in covered_theories]

    diverged = [r for r in reports if not r["lockstep"]]
    empty_traces = [r for r in reports if r["event_count"] <= 0]
    summary = {
        "schema": "sundance_lockstep_v1",
        "tier": "tier1" if tier1_mode else ("smoke" if smoke_mode else "custom"),
        "lanes": lanes,
        "total_cases": len(reports),
        "lockstep_cases": len(reports) - len(diverged),
        "diverged_cases": len(diverged),
        "theory_count": len(covered_theories),
        "theories_covered": covered_theories,
        "missing_tier1_theories": missing_tier1,
        "total_events_verified": sum(r["event_count"] for r in reports),
        "exec_ms": round(exec_ms, 2),
        "total_ms": round(total_ms, 2),
        "inject_fault": args.inject_fault,
        "reports": reports,
    }

    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    if args.markdown_out is not None:
        args.markdown_out.parent.mkdir(parents=True, exist_ok=True)
        args.markdown_out.write_text(format_lockstep_markdown(reports), encoding="utf-8")

    print(
        json.dumps(
            {
                "tier": summary["tier"],
                "lanes": lanes,
                "total_cases": summary["total_cases"],
                "lockstep_cases": summary["lockstep_cases"],
                "diverged_cases": summary["diverged_cases"],
                "theory_count": summary["theory_count"],
                "theories_covered": covered_theories,
                "total_events_verified": summary["total_events_verified"],
                "exec_ms": summary["exec_ms"],
                "total_ms": summary["total_ms"],
            }
        )
    )
    ok = (not diverged) and (not missing_tier1) and (not empty_traces)
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
