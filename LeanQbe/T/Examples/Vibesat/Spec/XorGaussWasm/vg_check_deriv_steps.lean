/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.Base

/-!
# Specification of `vg_check_deriv_steps` (`Vibesat.Spec.XorGaussWasm.vg_check_deriv_steps`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Ref

/-- Verifies all `nSteps` GF(2) derivation steps via sparse `h->mark` parity toggling
(restoring `h->mark = 0` on both accept and reject) and establishes `XorRowPoolInv`. -/
@[expose] def vgCheckDerivStepsSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (hp, memBase, memBytes, outOff, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (wmem : List UInt8) (R : Mem 64 → Prop),
      let outLen := vxgOutLen wmem outOff.toNat
      let nb := vxgNBase wmem outOff.toNat
      let ns := vxgNSteps wmem outOff.toNat
      let roOff := vxgRowOkOff outOff.toNat outLen nb
      let soOff := vxgStepOffOff outOff.toNat outLen nb ns
      XgHdrInv F0 F_cur hp h ext vs ∧
      wmem.length < 2 ^ 32 ∧ Vxg1Layout wmem memBytes.toNat wmem.length outOff.toNat outLen ∧
      (∀ b < nb,
        (rdU8 wmem (roOff + b)).toNat = 1 →
        1 ≤ baseRecK wmem (vxgBaseOff outOff.toNat) b ∧
        baseRecK wmem (vxgBaseOff outOff.toNat) b ≤ 5 ∧
        (baseRecRhs wmem (vxgBaseOff outOff.toNat) b).toNat ≤ 1 ∧
        (∀ v ∈ baseRecVars wmem (vxgBaseOff outOff.toNat) b, v < h.cur_vars.toNat) ∧
        XorVarsSound (cnfOfClauses F_cur) (baseRecVars wmem (vxgBaseOff outOff.toNat) b)
          (baseRecRhs wmem (vxgBaseOff outOff.toNat) b == 1#8)) ∧
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m ∧
      ∀ (res : BitVec 32) wmem' m', wmem'.length = wmem.length →
        (∀ i < roOff + nb, wmem'[i]? = wmem[i]?) →
        (res = 0#32 ∨ res = 1#32 ∨ res = 2#32) →
        (res ≠ 0#32 →
          XorRowPoolInv wmem' (vxgBaseOff outOff.toNat) roOff soOff
            (outOff.toNat + outLen) h.cur_vars.toNat nb ns F_cur ∧
          (res = 2#32 → ∃ st < ns,
            let sc := (rdU32At wmem' (soOff + 4 * st)).toNat
            derivStepOutK wmem' sc = 0 ∧ derivStepRhs wmem' sc = 1#8 ∧
            (cnfOfClauses F_cur).Unsat)) →
        (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ R) m' →
        Q (res, ()) m'

theorem vgCheckDerivStepsSpec_xfree : Spec.XFree vgCheckDerivStepsSpec := by xfree

end LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
