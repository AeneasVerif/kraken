/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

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
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

private theorem mem_of_bv (k : Nat) {op : BitVec 64} {xs : List Nat}
    (heq : op = BitVec.ofNat 64 k) (hk : k < 2 ^ 64 := by decide)
    (h : xs.contains k = true := by rfl) : op.toNat ∈ xs := by
  subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]; exact List.contains_iff_mem.mp h

private def AllNe (op : BitVec 64) : List Nat → Prop
  | [] => True
  | k :: xs => op ≠ BitVec.ofNat 64 k ∧ AllNe op xs

private theorem not_mem_of_allNe {op : BitVec 64} :
    ∀ {xs : List Nat}, AllNe op xs → op.toNat ∉ xs
  | [], _, h => List.not_mem_nil h
  | k :: xs, ⟨h0, htl⟩, h => (List.mem_cons.mp h).elim
      (fun hk => h0 (by rw [← hk]; simp)) (not_mem_of_allNe htl)

private theorem mem_addsub {n : Nat} (h10 : 10 ≤ n) (h12 : n ≤ 12) :
    n ∈ [4, 5, 10, 11, 12] := by simp; omega

private theorem not_mem_addsub {op : BitVec 64} (h4 : op ≠ 4#64) (h5 : op ≠ 5#64)
    (h : ¬ op.toNat ≤ 12 ∨ ¬ 10 ≤ op.toNat) : op.toNat ∉ [4, 5, 10, 11, 12] := by
  have hn4 : op.toNat ≠ 4 := fun e => h4 (by rw [← e]; simp)
  have hn5 : op.toNat ≠ 5 := fun e => h5 (by rw [← e]; simp)
  simp [hn4, hn5]; omega

/-- `Γ`-parametric WP soundness proof for `lcnf_int_op` against `lcnfIntOpSpec`. -/
public theorem lcnf_int_op_wp (Γ : Env)
    (hConv : Γ.Has "lcnf_int_conv" lcnfIntConvSpec)
    (hAddSub : Γ.Has "lcnf_int_addsub_cmp" lcnfIntAddSubCmpSpec)
    (hMulDiv : Γ.Has "lcnf_int_muldiv" lcnfIntMulDivSpec) :
    ∀ xs m Q X, lcnfIntOpSpec xs m Q X → Func.wp Γ lcnf_int_op.body xs m Q X := by
  rintro ⟨rt, op, a, b, ⟨⟩⟩ m Q X ⟨st, scr, scrLimbs, objs, R, hWf, hm, hOp⟩
  have hQeq : (fun (p : Tup Val [i64]) (m' : Mem 64) =>
      wp Γ Q X (Expr.ret (Arg.var p.fst, ())) m') = Q := by
    funext ⟨res, ⟨⟩⟩ m'; rw [wp_ret]; rfl
  dsimp only [Func.wp, lcnf_int_op, lcnf_int_op_body]
  fjoin0 (fun (m' : Mem 64) => m' = m ∧ op.toNat ∈ [1, 2, 3, 9, 13, 16])
  · rename_i m' hmEq hop; subst m'
    simp only [hop, ↓reduceIte] at hOp
    refine wp_call_of_spec (Arg.var rt, Arg.var op, Arg.var a, ()) _ (hConv _ _ _ _ ?_)
    dsimp only [vals, Arg.val]; rw [hQeq]
    exact lcnfIntConvSpec_xfree _ _ _ _ _ hOp
  · sym =>
      fsteps_nogrp
      · ftactic => exact ⟨rfl, mem_of_bv 1 ‹_›⟩
      · ftactic => exact ⟨rfl, mem_of_bv 2 ‹_›⟩
      · ftactic => exact ⟨rfl, mem_of_bv 3 ‹_›⟩
      · ftactic => exact ⟨rfl, mem_of_bv 9 ‹_›⟩
      · ftactic => exact ⟨rfl, mem_of_bv 13 ‹_›⟩
      · ftactic => exact ⟨rfl, mem_of_bv 16 ‹_›⟩
      · ftactic =>
          have hnotConv : op.toNat ∉ [1, 2, 3, 9, 13, 16] :=
            not_mem_of_allNe ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, trivial⟩
          simp only [hnotConv, ↓reduceIte] at hOp
          fjoin0 (fun (m' : Mem 64) => m' = m ∧ op.toNat ∈ [4, 5, 10, 11, 12])
          · rename_i m' hmEq hop; subst m'
            simp only [hop, ↓reduceIte] at hOp
            refine wp_call_of_spec (as := [i64, i64, i64, i64])
              (Arg.var rt, Arg.var op, Arg.var a, Arg.var b, ()) _ ?_
            dsimp only [vals, Arg.val]; rw [hQeq]
            exact hAddSub _ _ _ _ (lcnfIntAddSubCmpSpec_xfree _ _ _ _ _ hOp)
          · sym =>
              fsteps_nogrp
              · ftactic => exact ⟨rfl, mem_of_bv 4 ‹_›⟩
              · ftactic => exact ⟨rfl, mem_of_bv 5 ‹_›⟩
              · ftactic =>
                  fjoin0 (fun (m' : Mem 64) => m' = m ∧ op.toNat ∉ [4, 5, 10, 11, 12])
                  · rename_i m1 hmEq hnotAdd; subst m1
                    simp only [hnotAdd, ↓reduceIte] at hOp
                    fjoin0 (fun (m' : Mem 64) => m' = m ∧ op.toNat ∈ [6, 7, 8, 14, 15])
                    · rename_i m2 hmEq hop; subst m2
                      simp only [hop, ↓reduceIte] at hOp
                      refine wp_call_of_spec (as := [i64, i64, i64, i64])
                        (Arg.var rt, Arg.var op, Arg.var a, Arg.var b, ()) _ ?_
                      dsimp only [vals, Arg.val]; rw [hQeq]
                      exact hMulDiv _ _ _ _ (lcnfIntMulDivSpec_xfree _ _ _ _ _ hOp)
                    · sym =>
                        fsteps_nogrp
                        · ftactic => exact ⟨rfl, mem_of_bv 6 ‹_›⟩
                        · ftactic => exact ⟨rfl, mem_of_bv 7 ‹_›⟩
                        · ftactic => exact ⟨rfl, mem_of_bv 8 ‹_›⟩
                        · ftactic => exact ⟨rfl, mem_of_bv 14 ‹_›⟩
                        · ftactic => exact ⟨rfl, mem_of_bv 15 ‹_›⟩
                        · ftactic =>
                            have hnotMul : op.toNat ∉ [6, 7, 8, 14, 15] :=
                              not_mem_of_allNe ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, trivial⟩
                            simp only [hnotMul, ↓reduceIte] at hOp
                  · sym =>
                      fsteps_nogrp
                      · ftactic => exact ⟨rfl, mem_addsub ‹_› ‹_›⟩
                      · ftactic => exact ⟨rfl, not_mem_addsub ‹_› ‹_› (Or.inl ‹_›)⟩
                      · ftactic => exact ⟨rfl, not_mem_addsub ‹_› ‹_› (Or.inr ‹_›)⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
