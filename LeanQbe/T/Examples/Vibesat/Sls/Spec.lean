/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Wasm.Contract
public import LeanQbe.T.Examples.Kissat.Spec.Search.Base
public import LeanQbe.T.Examples.Vibesat.Spec.Lib.Wasm

/-!
# FrameCalc Specifications for Paradigm-C Wasm-SFI `CCAnr`/SLS (`Vibesat.Sls.Spec`)

Defines `XFree` contracts for:
- `vibesatSlsExternSpec`: Wasm-SFI guest contract (`WasmMemInv` / `WasmPost`, preserving arbitrary
  host frame `R`).
- `slsExportVsl1Spec`: read-only export of Kissat state into `wasm_mem` (`VSL1`).
- `slsApplyVso1Spec`: writes only `phases`, `phases_target`, `phases_best`, `walk_vals` from
  `VSO1` output (preserving `FullHdr` and all core solver arrays untouched!).
- `slsWasmFuelSpec` / `slsWasmSpec`: end-to-end `SearchMem` + `wasmOptFrame` contracts preserving
  `FullHdr`, `SearchSparseInv`, `ArrLensOk`, `M6Geom`, and `WasmVmCellMem` on both `1#64`
  (phase-seeded) and `10#64` (SAT candidate written to `walk_vals` for `kissat_check_model`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Sls.Spec

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Spec
open Kraken.Bedrock2.Test

/-- Exact `5`-array read-only footprint of `vibesat_sls_export_vsl1`. -/
@[expose] def slsExportArrs : List ArrayFieldTag :=
  [.values, .phases, .watch_vec, .arena, .watch_stk]

/-- Exact `4`-array write footprint of `vibesat_sls_apply_vso1`. -/
@[expose] def slsApplyArrs : List ArrayFieldTag :=
  [.walk_vals, .phases, .phases_target, .phases_best]

/-- Canonical `XFree` Wasm-SFI extern contract for `vibesat_wasm_sls`. -/
@[expose] def vibesatSlsExternSpec : Spec [i64, i64, i32, i32, i32] [i32, i64, i32] :=
  vibesatWasmExternSpec

/-- Read-only export contract for `vibesat_sls_export_vsl1(h, mem_base, mem_bytes)`. -/
@[expose] def slsExportVsl1Spec : Spec [i64, i64, i64] [.bool, i32, i32] :=
  fun (hp, memBase, memBytes, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (wmem : List UInt8) (R : Mem 64 → Prop),
      SearchHdrBounds h ∧
      ArrLensOk h slsExportArrs vs ∧
      wmem.length = memBytes.toNat ∧
      memBytes.toNat < 2 ^ 32 ∧
      (Eq (h.At hp) ⋆ ArrSet h slsExportArrs vs ⋆ bytes memBase wmem ⋆ R) m ∧
      ∀ (ok : Bool) (outOff maxFlips : BitVec 32) (wmem' : List UInt8) (m' : Mem 64),
        wmem'.length = memBytes.toNat →
        (Eq (h.At hp) ⋆ ArrSet h slsExportArrs vs ⋆ bytes memBase wmem' ⋆ R) m' →
        Q (ok, outOff, maxFlips, ()) m'

/-- Phase-seeding & `walk_vals` candidate contract for `vibesat_sls_apply_vso1`. -/
@[expose] def slsApplyVso1Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun (hp, memBase, memBytes, _outOff, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (wmem : List UInt8) (R : Mem 64 → Prop),
      SearchHdrBounds h ∧
      ArrLensOk h slsApplyArrs vs ∧
      wmem.length = memBytes.toNat ∧
      memBytes.toNat < 2 ^ 32 ∧
      (Eq (h.At hp) ⋆ ArrSet h slsApplyArrs vs ⋆ bytes memBase wmem ⋆ R) m ∧
      ∀ (r : BitVec 64) (wv' ph' pt' pb' : List (BitVec 8)) (m' : Mem 64),
        (r = 1#64 ∨ r = 10#64) →
        wv'.length = vs.walk_vals.length →
        ph'.length = vs.phases.length →
        pt'.length = vs.phases_target.length →
        pb'.length = vs.phases_best.length →
        let vs' := (((vs.set .walk_vals wv').set .phases ph').set .phases_target pt').set
          .phases_best pb'
        (Eq (h.At hp) ⋆ ArrSet h slsApplyArrs vs' ⋆ bytes memBase wmem ⋆ R) m' →
        Q (r, ()) m'

/-- Full `SearchMem` + `wasmOptFrame` contract for `vibesat_sls_wasm_fuel(h, vm_ctx, fuel)`.
Preserves `FullHdr`, `SearchSparseInv`, `ArrLensOk`, and `M6Geom` identically on both `1#64`
(phase-seeded) and `10#64` (candidate assignment stored in `walk_vals`). -/
@[expose] def slsWasmFuelSpec : Spec [i64, i64, i64] [i64] :=
  fun (hp, vmCtx, _wasmFuel, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
      (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h searchArrs vs ∧
      SearchSparseInv F0 h vs ∧
      (vmCtx ≠ 0#64 → memLen.toNat ≤ memCap.toNat ∧ memCap.toNat < 2 ^ 32) ∧
      (SearchMem hp h ext vs ⋆ wasmOptFrame vmCtx memBase memLen memCap R) m ∧
      ∀ (r : BitVec 64) (vs' : ArrVals) (memLen' : BitVec 64) (m' : Mem 64),
        (r = 1#64 ∨ r = 10#64) →
        ArrLensOk h searchArrs vs' →
        SearchSparseInv F0 h vs' →
        memLen.toNat ≤ memLen'.toNat →
        (vmCtx ≠ 0#64 → memLen'.toNat ≤ memCap.toNat) →
        (SearchMem hp h ext vs' ⋆ wasmOptFrame vmCtx memBase memLen' memCap R) m' →
        Q (r, ()) m'

/-- Default-fuel `SearchMem` + `wasmOptFrame` contract for `vibesat_sls_wasm(h, vm_ctx)`. -/
@[expose] def slsWasmSpec : Spec [i64, i64] [i64] :=
  fun (hp, vmCtx, ()) m Q X =>
    slsWasmFuelSpec (hp, vmCtx, 80000000#64, ()) m Q X

theorem vibesatSlsExternSpec_xfree : Spec.XFree vibesatSlsExternSpec := by
  unfold vibesatSlsExternSpec vibesatWasmExternSpec; xfree

theorem slsExportVsl1Spec_xfree : Spec.XFree slsExportVsl1Spec := by
  unfold slsExportVsl1Spec; xfree

theorem slsApplyVso1Spec_xfree : Spec.XFree slsApplyVso1Spec := by
  unfold slsApplyVso1Spec; xfree

theorem slsWasmFuelSpec_xfree : Spec.XFree slsWasmFuelSpec := by
  unfold slsWasmFuelSpec; xfree

theorem slsWasmSpec_xfree : Spec.XFree slsWasmSpec := by
  unfold slsWasmSpec slsWasmFuelSpec; xfree

/-- Canonical `4`-row `SpecEntry` table matching `Vibesat.Sls.Src.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"vibesat_sls_export_vsl1", [i64, i64, i64], [.bool, i32, i32], slsExportVsl1Spec, true⟩
  , ⟨"vibesat_sls_apply_vso1", [i64, i64, i64, i64], [i64], slsApplyVso1Spec, true⟩
  , ⟨"vibesat_sls_wasm_fuel", [i64, i64, i64], [i64], slsWasmFuelSpec, true⟩
  , ⟨"vibesat_sls_wasm", [i64, i64], [i64], slsWasmSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

end LeanQbe.T.Examples.Vibesat.Sls.Spec
