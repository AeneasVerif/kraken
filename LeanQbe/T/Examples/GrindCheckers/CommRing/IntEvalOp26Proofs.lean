/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntEvalOp01Proofs

/-!
# `GrindCheckers.CommRing.IntEvalOp26Proofs`: Profile B Arithmetic Opcode (`op ∈ 2..6`) WP Proofs

Specializes `CrpRpnKit.eval_step_ge2_wp` (`RpnEvalStepKit`) via
`func_wp_eval_step_ge2_renameCalls` to prove `eval_step_ge2_int_wp` (`op >= 2`) and
`eval_step_op26_wp` (`2 <= op < 7`, `<= std3`, `0` sorry).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Lean.Grind LeanQbe.T

private theorem func_wp_eval_step_ge2_renameCalls (Γ : Env)
    (work unit w allow_cert : BitVec 64) (mem : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hopGe2 : 2 ≤ (w &&& 255#64).toNat)
    (hwp : Func.wp (fun s => Γ (bv64ToIntSym s)) crp_bv64_eval_step_body
      (work, unit, w, allow_cert, ()) mem Q X) :
    Func.wp Γ crp_int_eval_step_body (work, unit, w, allow_cert, ()) mem Q X := by
  have hc0 : decide ((w &&& 255) = 0) = false :=
    decide_eq_false fun h => by
      rw [show (w &&& 255#64) = (w &&& 255) from rfl, h] at hopGe2; simp at hopGe2
  have hc1 : decide ((w &&& 255) = 1) = false :=
    decide_eq_false fun h => by
      rw [show (w &&& 255#64) = (w &&& 255) from rfl, h] at hopGe2; simp at hopGe2
  unfold Func.wp crp_bv64_eval_step_body at hwp
  unfold Func.wp crp_int_eval_step_body
  have htail := (hwp.2 hc0).2 hc1
  exact ⟨fun ht => absurd (hc0.symm.trans ht) Bool.false_ne_true,
    fun _ => ⟨fun ht => absurd (hc1.symm.trans ht) Bool.false_ne_true,
      fun _ => (wp_renameCalls bv64ToIntSym Γ Q X _ mem).mpr htail⟩⟩

public theorem eval_step_ge2_int_wp (Γ : Env)
    (hAdd : Γ.Has "crp_int_op_addsub" intOpAddSubSpec)
    (hNeg : Γ.Has "crp_int_op_neg" intOpNegSpec)
    (hMul : Γ.Has "crp_int_mul_slices" intMulSlicesSpec)
    (hPow : Γ.Has "crp_int_op_pow" intOpPowSpec)
    (work unit w allow_cert : BitVec 64) (mem : Mem 64)
    (Q : Tup Val [i64] → Mem 64 → Prop) (X : XPost)
    (hopGe2 : 2 ≤ (w &&& 255#64).toNat)
    (hspec : intEvalStepSpec (work, unit, w, allow_cert, ()) mem Q X) :
    Func.wp Γ crp_int_eval_step_body (work, unit, w, allow_cert, ()) mem Q X := by
  rcases hspec with ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut,
    R, hs⟩
  rcases hs with ⟨hm, hwf, hideal, hQ⟩
  refine func_wp_eval_step_ge2_renameCalls Γ work unit w allow_cert mem Q X hopGe2 ?_
  refine intRpnKit.eval_step_ge2_wp (fun s => Γ (bv64ToIntSym s)) (int_has_opAddSub hAdd)
    (int_has_opNeg hNeg) (int_has_mulSlices hMul) (int_has_opPow hPow)
    work unit w allow_cert mem Q X hopGe2
    ⟨hdr, ⟨pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut⟩, R,
      hm, hwf, (intRpnKit_ideal_iff _ _).mpr hideal,
      fun r hdr' st' m' hm' hpost =>
        hQ r hdr' st'.pool st'.tmon st'.tcoef st'.tmpMon st'.tmpCoef
          st'.ix st'.ix2 st'.bnPool st'.bnA st'.bnB st'.bnOut m' hm' fun hr => ?_⟩
  obtain ⟨hwf', hideal', hext', hrpn⟩ := hpost hr
  exact ⟨hwf', (intRpnKit_ideal_iff _ _).mp hideal', hext', fun h0 =>
    ⟨(hrpn h0).1, fun {α : Type} [inst : CommRing α] ctx => by
      have h := (hrpn h0).2 ⟨α, inst⟩ ctx
      rwa [intRpnKit_stkList_eq, intRpnKit_stkList_eq] at h⟩⟩

public theorem eval_step_op26_wp (Γ : Env)
    (hAdd : Γ.Has "crp_int_op_addsub" intOpAddSubSpec)
    (hNeg : Γ.Has "crp_int_op_neg" intOpNegSpec)
    (hMul : Γ.Has "crp_int_mul_slices" intMulSlicesSpec)
    (hPow : Γ.Has "crp_int_op_pow" intOpPowSpec)
    (work unit w allow_cert : BitVec 64) (mem : Mem 64)
    (Q : Tup Val [i64] → Mem 64 → Prop) (X : XPost)
    (hopGe2 : 2 ≤ (w &&& 255#64).toNat) (_hopLt7 : (w &&& 255#64).toNat < 7)
    (hspec : intEvalStepSpec (work, unit, w, allow_cert, ()) mem Q X) :
    Func.wp Γ crp_int_eval_step_body (work, unit, w, allow_cert, ()) mem Q X :=
  eval_step_ge2_int_wp Γ hAdd hNeg hMul hPow work unit w allow_cert mem Q X hopGe2 hspec

end LeanQbe.T.Examples.GrindCheckers.CommRing
