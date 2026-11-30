/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.lcnf_int_op
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.lcnf_int_conv
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.lcnf_int_addsub_cmp
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.lcnf_int_muldiv
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `lcnf_int_op` (`Runtime.Proofs.BigNum.lcnf_int_op`)

Zero `public section`, zero `public meta import`, zero legacy `LcnfC0*Proof/Spec` imports,
zero hub imports, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.ProofKit
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

/-- `Γ`-parametric WP soundness proof for `lcnf_int_op` against `lcnfIntOpSpec`. -/
public theorem lcnf_int_op_wp (Γ : Env)
    (hConv : Γ.Has "lcnf_int_conv" lcnfIntConvSpec)
    (hAddSub : Γ.Has "lcnf_int_addsub_cmp" lcnfIntAddSubCmpSpec)
    (hMulDiv : Γ.Has "lcnf_int_muldiv" lcnfIntMulDivSpec) :
    ∀ xs m Q X, lcnfIntOpSpec xs m Q X → Func.wp Γ lcnf_int_op.body xs m Q X := by
  rintro ⟨rt, op, a, b, ⟨⟩⟩ m Q X ⟨st, scr, scrLimbs, objs, R, hWf, hm, hOp⟩
  have hQeq : (fun (p : Tup Val [i64]) (m' : Mem 64) =>
      wp Γ Q X (Expr.ret (Arg.var p.fst, ())) m') = Q := by
    funext ⟨res, ⟨⟩⟩ m'
    rw [wp_ret]
    rfl
  dsimp only [Func.wp, lcnf_int_op, lcnf_int_op_body]
  refine wp_join_group
    (fun _ m' => m' = m ∧ op.toNat ∈ [1, 2, 3, 9, 13, 16]) ?_ ?_
  · rintro J_conv ⟨⟩ m' ⟨rfl, hop⟩
    simp only [hop, ↓reduceIte] at hOp
    simp only [Blocks.get]
    refine wp_call_of_spec (Arg.var rt, Arg.var op, Arg.var a, ()) _ (hConv _ _ _ _ ?_)
    dsimp only [vals, Arg.val]
    rw [hQeq]
    exact lcnfIntConvSpec_xfree _ _ _ _ _ hOp
  · intro J_conv hJ_conv
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hop : op.toNat = 1 := by c0_bv_omega
          exact ⟨rfl, by simp [hop]⟩
      · ftactic =>
          have hop : op.toNat = 2 := by c0_bv_omega
          exact ⟨rfl, by simp [hop]⟩
      · ftactic =>
          have hop : op.toNat = 3 := by c0_bv_omega
          exact ⟨rfl, by simp [hop]⟩
      · ftactic =>
          have hop : op.toNat = 9 := by c0_bv_omega
          exact ⟨rfl, by simp [hop]⟩
      · ftactic =>
          have hop : op.toNat = 13 := by c0_bv_omega
          exact ⟨rfl, by simp [hop]⟩
      · ftactic =>
          have hop : op.toNat = 16 := by c0_bv_omega
          exact ⟨rfl, by simp [hop]⟩
      · ftactic =>
          have hne1 : op.toNat ≠ 1 := by c0_bv_omega
          have hne2 : op.toNat ≠ 2 := by c0_bv_omega
          have hne3 : op.toNat ≠ 3 := by c0_bv_omega
          have hne9 : op.toNat ≠ 9 := by c0_bv_omega
          have hne13 : op.toNat ≠ 13 := by c0_bv_omega
          have hne16 : op.toNat ≠ 16 := by c0_bv_omega
          have hnotConv : op.toNat ∉ [1, 2, 3, 9, 13, 16] := by
            simp [hne1, hne2, hne3, hne9, hne13, hne16]
          simp only [hnotConv, ↓reduceIte] at hOp
          refine wp_join_group
            (fun _ m' => m' = m ∧ op.toNat ∈ [4, 5, 10, 11, 12]) ?_ ?_
          · rintro J_add ⟨⟩ m' ⟨hm', hop⟩
            rw [hm']
            simp only [hop, ↓reduceIte] at hOp
            simp only [Blocks.get]
            refine wp_call_of_spec (as := [i64, i64, i64, i64])
              (Arg.var rt, Arg.var op, Arg.var a, Arg.var b, ()) _ ?_
            dsimp only [vals, Arg.val]
            rw [hQeq]
            exact hAddSub _ _ _ _ (lcnfIntAddSubCmpSpec_xfree _ _ _ _ _ hOp)
          · intro J_add hJ_add
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hop : op.toNat = 4 := by c0_bv_omega
                  exact ⟨rfl, by simp [hop]⟩
              · ftactic =>
                  have hop : op.toNat = 5 := by c0_bv_omega
                  exact ⟨rfl, by simp [hop]⟩
              · ftactic =>
                  have hne4 : op.toNat ≠ 4 := by c0_bv_omega
                  have hne5 : op.toNat ≠ 5 := by c0_bv_omega
                  refine wp_join_group
                    (fun _ m' => m' = m ∧ op.toNat ∉ [4, 5, 10, 11, 12]) ?_ ?_
                  · rintro J_else ⟨⟩ m1 ⟨hm1, hnotAdd⟩
                    rw [hm1]
                    simp only [hnotAdd, ↓reduceIte] at hOp
                    simp only [Blocks.get]
                    refine wp_join_group
                      (fun _ m' => m' = m ∧ op.toNat ∈ [6, 7, 8, 14, 15]) ?_ ?_
                    · rintro J_mul ⟨⟩ m2 ⟨hm2, hop⟩
                      rw [hm2]
                      simp only [hop, ↓reduceIte] at hOp
                      simp only [Blocks.get]
                      refine wp_call_of_spec (as := [i64, i64, i64, i64])
                        (Arg.var rt, Arg.var op, Arg.var a, Arg.var b, ()) _ ?_
                      dsimp only [vals, Arg.val]
                      rw [hQeq]
                      exact hMulDiv _ _ _ _ (lcnfIntMulDivSpec_xfree _ _ _ _ _ hOp)
                    · intro J_mul hJ_mul
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hop : op.toNat = 6 := by c0_bv_omega
                            exact ⟨rfl, by simp [hop]⟩
                        · ftactic =>
                            have hop : op.toNat = 7 := by c0_bv_omega
                            exact ⟨rfl, by simp [hop]⟩
                        · ftactic =>
                            have hop : op.toNat = 8 := by c0_bv_omega
                            exact ⟨rfl, by simp [hop]⟩
                        · ftactic =>
                            have hop : op.toNat = 14 := by c0_bv_omega
                            exact ⟨rfl, by simp [hop]⟩
                        · ftactic =>
                            have hop : op.toNat = 15 := by c0_bv_omega
                            exact ⟨rfl, by simp [hop]⟩
                        · ftactic =>
                            have hne6 : op.toNat ≠ 6 := by c0_bv_omega
                            have hne7 : op.toNat ≠ 7 := by c0_bv_omega
                            have hne8 : op.toNat ≠ 8 := by c0_bv_omega
                            have hne14 : op.toNat ≠ 14 := by c0_bv_omega
                            have hne15 : op.toNat ≠ 15 := by c0_bv_omega
                            have hnotMul : op.toNat ∉ [6, 7, 8, 14, 15] := by
                              simp [hne6, hne7, hne8, hne14, hne15]
                            simp only [hnotMul, ↓reduceIte] at hOp
                  · intro J_else hJ_else
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have h10 : 10 ≤ op.toNat := by c0_bv_omega
                          have h12 : op.toNat ≤ 12 := by c0_bv_omega
                          exact ⟨rfl, by simp; omega⟩
                      · ftactic =>
                          have hgt12 : ¬ op.toNat ≤ 12 := by c0_bv_omega
                          exact ⟨rfl, by simp [hne4, hne5]; omega⟩
                      · ftactic =>
                          have hlt10 : ¬ 10 ≤ op.toNat := by c0_bv_omega
                          exact ⟨rfl, by simp [hne4, hne5]; omega⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
