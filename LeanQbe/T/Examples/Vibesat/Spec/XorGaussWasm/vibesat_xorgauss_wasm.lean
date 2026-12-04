/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.Base

/-!
# Specification of `vibesat_xorgauss_wasm` (`Vibesat.Spec.XorGaussWasm.vibesat_xorgauss_wasm`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Search

/-- Default-fuel (`200000000ULL`) Wasm XorGauss driver over `SearchPrepMem` and `WasmVmFrame`. -/
@[expose] def vibesatXorgaussWasmSpec : Spec [i64, i64] [i64] :=
  fun (hp, vmCtx, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
      (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
      vmCtx ≠ 0#64 ∧
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
      SearchSparseInv F0 h vs ∧ h.cur_level = 0#64 ∧
      WasmVmFrame vmCtx memBase memLen memCap (fun hm => (SearchPrepMem hp h ext vs ⋆ R) hm) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (memLen' : BitVec 64) (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' →
        ArrLensOk h' preprocessArrs vs' →
        memLen.toNat ≤ memLen'.toNat →
        (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) →
        h'.cur_level = 0#64 → h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 20#64 → F0.Unsat) →
        (r = 1#64 → SearchSparseInv F0 h' vs' ∧ h'.cur_level = 0#64) →
        (r = 10#64 → h'.extend_len.toNat ≤ h'.extend_cap.toNat) →
        WasmVmFrame vmCtx memBase memLen' memCap
          (fun hm => (SearchPrepMem hp h' ext' vs' ⋆ R) hm) m' →
        Q (r, ()) m'

theorem vibesatXorgaussWasmSpec_xfree : Spec.XFree vibesatXorgaussWasmSpec := by xfree

end LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
