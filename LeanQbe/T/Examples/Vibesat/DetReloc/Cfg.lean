/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg

/-!
# Vibesat 5-Region Relocation Configuration & Signature Tables (`Vibesat.DetReloc.Cfg`)

Extends Kissat's 3-region `kissatRelocCfg` (`R_IN`, `R_HDR`, `R_DATA`) with two trailing regions:
- Region `3` (`R_WASM`): aligned 16 (`alignLog2 = 4`), pure scalar linear memory (`struct? = none`),
- Region `4` (`R_VMCTX`): aligned 32 (`alignLog2 = 5`), `vmCtxDesc` (`24` B) holding
  `vm[0] = mem_base` at slot `0` with `CellKind.ptr 3 true` (`0`-slack `.ptr 3 (.bnd 0 0)` so
  `mem_base == 0ULL` passes `boundedPtrRegion?`).

Zero `Kissat.Proof.*`, `Vibesat.Proofs.*`, `Amd64`, or `Arm64` imports (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.DetReloc

@[expose] public section

/-! ## 1. 5-Region Layout (`vibesatRelocCfg`) -/

/-- Slot `0` of `WasmVmCtx` (`vm[0] = mem_base`) points to base of Region `3` (`R_WASM`, zero slack
so `mem_base == 0ULL` passes `boundedPtrRegion?`); slots `1..2` (`mem_len`, `mem_cap`) are
scalar. -/
def vmCtxPtrCells : Trie CellKind :=
  Trie.empty.insert 0 (.ptr 3 true)

/-- `StructDesc` for `WasmVmCtx` (`24` bytes at base of Region `4`). Any trailing padding bytes
`[24, size)` are scalar by `StructDesc.isScalarByte`. -/
def vmCtxDesc : StructDesc :=
  { size := 24, ptrCells := vmCtxPtrCells, fieldRanges := [] }

/-- Trailing 2 region specs appended onto `kissatRelocCfg.regions`. -/
def vibesatExtraRegions : List RegionSpec :=
  [ { alignLog2 := 4, struct? := none }
  , { alignLog2 := 5, struct? := some vmCtxDesc } ]

/-- Combined 5-region Vibesat relocation configuration (`R_IN, R_HDR, R_DATA, R_WASM, R_VMCTX`). -/
def vibesatRelocCfg : RelocCfg :=
  { regions := kissatRelocCfg.regions ++ vibesatExtraRegions }

/-! ## 2. Vibesat Signature Shorthands -/

abbrev kWasmBase : RKind := .ptr 3 (.bnd 0 0)
abbrev kWasmPtr : RKind := .ptr 3 .unbnd
abbrev kWasmOptOff : RKind := .optPtrOff 3
abbrev kVmCtx : RKind := .hdr 4 0 0 0
abbrev kOptVmCtx : RKind := .optHdr 4 0

/-- Canonical `RelocSig` of lowered Wasm entry `vibesat_wasm_xorgauss(vm_ctx, fuel, in_off, out_off,
out_max) → (status, rem_fuel, out_len)`. -/
def wasmExtRelocSig : RelocSig :=
  mkSig [kVmCtx, kScal, kScal, kScal, kScal] [kScal, kScal, kScal]

/-- Signature of `vibesat_solve_bytes_wasm(cnf_ptr, cnf_len, work_ptr, work_cap, fuel, vm_ctx)`. -/
def vibesatSolveBytesWasmSig : RelocSig :=
  mkSig [kInBase, .scal (.regCap 0 0), kWork, .scal (.baseCap 1 0), kScal, kOptVmCtx] [kScal]

/-! ## 3. Vibesat-Only `24`-Function Phase Table & Entry Table -/

/-- `24` new phase signatures: `vibesat_wasm_xorgauss` guest entry + `18` `XorGaussWasm` host fns +
`2` `Cardinality` host fns + `3` `Vibesat.Src.Search` phase fns. -/
def vibesatNewPhaseTbl : SigTable := [
  ("vibesat_wasm_xorgauss", wasmExtRelocSig),
  ("vg_rd32", mkSig [kWasmPtr, kScal] [kScal]),
  ("vg_wr32", mkSig [kWasmPtr, kScal, kScal] []),
  ("vg_rd16", mkSig [kWasmPtr, kScal] [kScal]),
  ("vg_wr16", mkSig [kWasmPtr, kScal, kScal] []),
  ("vg_rd8", mkSig [kWasmPtr, kScal] [kScal]),
  ("vg_wr8", mkSig [kWasmPtr, kScal, kScal] []),
  ("vg_popcnt32", pureScalSig 1 1),
  ("vg_expected_mask", pureScalSig 2 1),
  ("vg_clear_marks", mkSig [kDataPtr, kWasmPtr, kScal] []),
  ("vibesat_export_vin1", mkSig [kHdr, kWasmPtr, kScal] [kScal, kScal, kScal]),
  ("vg_check_base_recs", mkSig [kHdr, kWasmPtr, kScal, kScal, kWasmPtr] [kScal]),
  ("vg_check_clause_evs", mkSig [kHdr, kWasmPtr, kScal, kWasmPtr] [kScal]),
  ("vg_check_bin_evs", mkSig [kHdr, kWasmPtr, kScal, kWasmPtr] [kScal]),
  ("vg_check_deriv_steps", mkSig [kHdr, kWasmPtr, kScal, kScal] [kScal]),
  ("vibesat_verify_vxg1", mkSig [kHdr, kWasmPtr, kScal, kScal, kScal] [kScal, kWasmOptOff, kScal]),
  ("vibesat_commit_vxg1", mkSig [kHdr, kWasmPtr, kWasmOptOff, kScal, kScal] [kScal]),
  ("vibesat_xorgauss_wasm_fuel", mkSig [kHdr, kOptVmCtx, kScal] [kScal]),
  ("vibesat_xorgauss_wasm", mkSig [kHdr, kOptVmCtx] [kScal]),
  ("vibesat_card_uf_find", mkSig [kDataPtr, kScal] [kScal]),
  ("vibesat_card_refute", hdrScalSig 0 1),
  ("vibesat_preprocess_m6", mkSig [kHdr, kOptVmCtx] [kScal]),
  ("vibesat_simplify_m6", hdrScalSig 3 1),
  ("vibesat_search_m6", hdrScalSig 1 1)
]

/-- Combined host + guest-entry phase signature table (`vibesatNewPhaseTbl ++ kissatPhaseTbl`). -/
def vibesatBasePhaseTbl : SigTable :=
  vibesatNewPhaseTbl ++ kissatPhaseTbl

/-- Callee table for `Fn.relocCheckEntry` verification of `vibesat_solve_bytes_wasm`. -/
def vibesatEntryTbl : SigTable :=
  [("vibesat_solve_bytes_wasm", vibesatSolveBytesWasmSig)] ++
  kissatEntryWrapperSigs ++ vibesatBasePhaseTbl

theorem vibesatRelocCfg_numRegions : vibesatRelocCfg.numRegions = 5 := rfl

theorem vibesat_lt_numRegions {r : Nat} (h : r < 5) : r < vibesatRelocCfg.numRegions :=
  vibesatRelocCfg_numRegions.symm ▸ h

theorem vibesatRelocCfg_maxAlignLog2 : 2 ^ vibesatRelocCfg.maxAlignLog2 = 64 := by decide

end

end LeanQbe.T.Examples.Vibesat.DetReloc
