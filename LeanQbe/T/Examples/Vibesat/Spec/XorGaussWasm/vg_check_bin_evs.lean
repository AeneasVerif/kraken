/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.Base

/-!
# Specification of `vg_check_bin_evs` (`Vibesat.Spec.XorGaussWasm.vg_check_bin_evs`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Search

/-- Validates binary-watch parity-mask evidence records (`0 ..< nBev`) and updates
`got_mask[0 ..< nBase)` while preserving `GotMaskSound`. -/
@[expose] def vgCheckBinEvsSpec : Spec [i64, i64, i64, i64] [.bool] :=
  fun (hp, memBase, outOff, gotMaskAddr, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (wmem : List UInt8) (memCap gmOff : Nat) (R : Mem 64 → Prop),
      XgHdrInv F0 F_cur hp h ext vs ∧
      wmem.length = memCap ∧ memCap < 2 ^ 32 ∧
      let nBase := vxgNBase wmem outOff.toNat
      let nCev := vxgNCev wmem outOff.toNat
      let nBev := vxgNBev wmem outOff.toNat
      gotMaskAddr = memBase + BitVec.ofNat 64 gmOff ∧
      vxgBevOff outOff.toNat nBase nCev + 16 * nBev ≤ gmOff ∧
      gmOff + 4 * nBase ≤ memCap ∧
      (∀ b < nBase, BaseRecWf wmem (vxgBaseOff outOff.toNat) h.cur_vars.toNat vs.values b) ∧
      GotMaskSound wmem (vxgBaseOff outOff.toNat) gmOff nBase F_cur ∧
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m ∧
      ∀ (ok : Bool) wmem' m', wmem'.length = wmem.length →
        (∀ i < gmOff, wmem'[i]? = wmem[i]?) →
        (∀ i, gmOff + 4 * nBase ≤ i → i < memCap → wmem'[i]? = wmem[i]?) →
        (ok = true → GotMaskSound wmem' (vxgBaseOff outOff.toNat) gmOff nBase F_cur) →
        (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ R) m' →
        Q (ok, ()) m'

theorem vgCheckBinEvsSpec_xfree : Spec.XFree vgCheckBinEvsSpec := by xfree

end LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
