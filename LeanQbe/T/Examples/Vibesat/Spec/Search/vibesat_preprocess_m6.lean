/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.Search.Base

/-!
# Specification of `vibesat_preprocess_m6` (`Vibesat.Spec.Search.vibesat_preprocess_m6`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Spec.Search

open Std.Internal.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Search

/-- FrameCalc-native specification of `vibesat_preprocess_m6(h, vm_ctx)`:
mirrors `Kissat.Spec.Search.preprocessSpec` with optional `WasmMemInv (vmCtx != 0#64)`
framing around `SearchPrepMem` (`39` arrays + `M6HdrExt`) and monotone `memLen ≤ memLen'`. -/
@[expose] def vibesatPreprocessSpec : Spec [i64, i64] [i64] :=
  fun (hp, vmCtx, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
      (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
      SearchSparseInv F0 h vs ∧ h.cur_level = 0#64 ∧
      WasmMemInv (vmCtx != 0#64) vmCtx memBase memLen memCap
        (fun hm => (SearchPrepMem hp h ext vs ⋆ R) hm) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (memLen' : BitVec 64) (m' : Mem 64),
        M6Geom hp ext' → CompactCfgCompat h h' →
        SearchHdrBounds h' → ArrLensOk h' preprocessArrs vs' →
        memLen.toNat ≤ memLen'.toNat →
        (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 20#64 → F0.Unsat) →
        (r = 1#64 → SearchSparseInv F0 h' vs' ∧ h'.cur_level = 0#64) →
        (r = 10#64 → h'.extend_len.toNat ≤ h'.extend_cap.toNat) →
        WasmMemInv (vmCtx != 0#64) vmCtx memBase memLen' memCap
          (fun hm => (SearchPrepMem hp h' ext' vs' ⋆ R) hm) m' →
        Q (r, ()) m'

theorem vibesatPreprocessSpec_xfree : Spec.XFree vibesatPreprocessSpec := by
  unfold vibesatPreprocessSpec
  xfree

end LeanQbe.T.Examples.Vibesat.Spec.Search
