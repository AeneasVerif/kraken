/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Spectral.ApplyVecAndTail`: WP Proofs for Banded Apply & Tail Copy (`<= std3`)

Verifies two Part-A functions of `bwen_spectral_cond.h`:
1. `bwen_sc_apply_vec_banded_wp`: banded `dst = L^T diag(w) src` with `iv64.h` outward-rounded
   error enclosure (`err_sq` and `max_e`).
2. `bwen_sc_validate_and_copy_tail_wp`: `BWN1` regularizer/box/group tail validation and verbatim
   header + tail word copy.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.ApplyVecAndTail

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.Spectral
open LeanQbe.T.Examples.NumOpt.Src.Spectral
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Helpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

public section

/-! ## 1. Pure Arithmetic, Float & List Helpers -/

private theorem bv64_toNat_zero : ((0 : BitVec 64)).toNat = 0 := rfl
private theorem bv64_toNat_maxDim : ((1048576 : BitVec 64)).toNat = 1048576 := rfl
private theorem bv64_toNat_maxBw : ((64 : BitVec 64)).toNat = 64 := rfl
private theorem f64ValRat_zero' : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero

private theorem bv64_and_lo32_toNat (x : BitVec 64) :
    (x &&& 0xFFFFFFFF#64).toNat = x.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem bv64_ushiftRight32_toNat (x : BitVec 64) :
    (x >>> 32#64).toNat = x.toNat / 2 ^ 32 := by
  change (x >>> 32).toNat = x.toNat / 2 ^ 32
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem mul_lo_pos {lv wv xv wxLo pLo : Rat}
    (hl : 0 ≤ lv) (h1 : pLo ≤ lv * wxLo) (h2 : wxLo ≤ wv * xv) :
    pLo ≤ lv * (wv * xv) :=
  Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_left h2 hl)

private theorem mul_hi_pos {lv wv xv wxHi pHi : Rat}
    (hl : 0 ≤ lv) (h1 : lv * wxHi ≤ pHi) (h2 : wv * xv ≤ wxHi) :
    lv * (wv * xv) ≤ pHi :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h2 hl) h1

private theorem mul_lo_neg {lv wv xv wxHi pLo : Rat}
    (hl : ¬(0 ≤ lv)) (h1 : pLo ≤ lv * wxHi) (h2 : wv * xv ≤ wxHi) :
    pLo ≤ lv * (wv * xv) := by
  have hnl : 0 ≤ -lv := by grind
  have hm := Rat.mul_le_mul_of_nonneg_left h2 hnl
  grind

private theorem mul_hi_neg {lv wv xv wxLo pHi : Rat}
    (hl : ¬(0 ≤ lv)) (h1 : lv * wxLo ≤ pHi) (h2 : wxLo ≤ wv * xv) :
    lv * (wv * xv) ≤ pHi := by
  have hnl : 0 ≤ -lv := by grind
  have hm := Rat.mul_le_mul_of_nonneg_left h2 hnl
  grind

private theorem ratSq_le_of_abs_le {x y : Rat} (h : x.abs ≤ y) :
    ratSq x ≤ y * y := by
  have hnn : 0 ≤ x.abs := rat_abs_nonneg x
  have hy : 0 ≤ y := Rat.le_trans hnn h
  have hsq : ratSq x = x.abs * x.abs := by
    unfold ratSq Rat.abs; split <;> grind
  rw [hsq]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h hnn)
    (Rat.mul_le_mul_of_nonneg_right h hy)

private theorem foldl_range_congr {k : Nat} {f g : Nat → Rat}
    (h : ∀ t < k, f t = g t) :
    (List.range k).foldl (fun acc t => acc + f t) 0 =
      (List.range k).foldl (fun acc t => acc + g t) 0 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [foldl_range_add_step, foldl_range_add_step, ih (fun t ht => h t (by omega)),
      h m (Nat.lt_succ_self m)]

private theorem normSq_vecSub_eq_foldl {n : Nat} (a b : RVec n) :
    normSq (vecSub a b) =
      (List.range n).foldl (fun acc t =>
        acc + if h : t < n then ratSq (a ⟨t, h⟩ - b ⟨t, h⟩) else 0) 0 := by
  unfold normSq vecSub
  refine Helpers.finSum_eq_foldl_range _ _ fun i => ?_
  rw [dite_eq_left i.isLt]

private theorem f64_not_nan_cases (b : BitVec 64)
    (hnn : ¬((9218868437227405312 : BitVec 64).toNat < (b &&& 9223372036854775807).toNat)) :
    f64IsFinite b = true ∨ b = ivPInfBits ∨ b = ivNInfBits := by
  have hexpLt := f64Exp_lt b
  have hmanLt := f64Mant_lt b
  by_cases hfin : f64Exp b < 2047
  · exact Or.inl ((f64IsFinite_iff_exp_lt b).mpr hfin)
  · right
    have he2047 : f64Exp b = 2047 := by omega
    have hnotLt : ¬(2047 * 2 ^ 52 < (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat) := hnn
    rw [f64AbsBits_eq_exp_mant, he2047] at hnotLt
    have hm0 : f64Mant b = 0 := by omega
    have hdec := f64_toNat_decomp b
    rw [he2047, hm0, Nat.add_zero] at hdec
    cases hs : f64Sign b
    · left; apply BitVec.eq_of_toNat_eq
      rw [hdec, hs]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; rfl
    · right; apply BitVec.eq_of_toNat_eq
      rw [hdec, hs]; simp only [↓reduceIte]; rfl

private theorem bv64_and_absMask_toNat (b : BitVec 64) :
    (b &&& (9223372036854775807 : BitVec 64)).toNat = b.toNat % 2 ^ 63 := by
  rw [BitVec.toNat_and, show ((9223372036854775807 : BitVec 64)).toNat = 2 ^ 63 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem lo_hi_decoded_of_checks {lj hj : BitVec 64}
    (hnl : lj.toNat % 2 ^ 63 ≤ 9218868437227405312)
    (hnh : hj.toNat % 2 ^ 63 ≤ 9218868437227405312)
    (hle : fcmpLeaf .le .d lj hj = true)
    (hlne : fcmpLeaf .eq .d lj 9218868437227405312 = false)
    (hhne : fcmpLeaf .eq .d hj 18442240474082181120 = false) :
    ∃ loO hiO, decodeLoBound lj = some loO ∧ decodeHiBound hj = some hiO ∧
      optBoundLe loO hiO = true := by
  have hnl' : ¬((9218868437227405312 : BitVec 64).toNat <
      (lj &&& 9223372036854775807).toNat) := by
    rw [bv64_and_absMask_toNat]; change ¬(9218868437227405312 < _); omega
  have hnh' : ¬((9218868437227405312 : BitVec 64).toNat <
      (hj &&& 9223372036854775807).toNat) := by
    rw [bv64_and_absMask_toNat]; change ¬(9218868437227405312 < _); omega
  have hlCases : f64IsFinite lj = true ∨ lj = ivNInfBits := by
    rcases f64_not_nan_cases lj hnl' with hf | rfl | rfl
    · exact Or.inl hf
    · exfalso
      have h1 := (fcmpLeaf_eq_pinf_iff ivPInfBits).mpr rfl
      exact Bool.false_ne_true (hlne.symm.trans h1)
    · exact Or.inr rfl
  have hhCases : f64IsFinite hj = true ∨ hj = ivPInfBits := by
    rcases f64_not_nan_cases hj hnh' with hf | rfl | rfl
    · exact Or.inl hf
    · exact Or.inr rfl
    · exfalso
      have h1 := (fcmpLeaf_eq_ninf_iff ivNInfBits).mpr rfl
      exact Bool.false_ne_true (hhne.symm.trans h1)
  have hiff := (f64_le_of_lo_hi_bounds hlCases hhCases).mp hle
  cases hdl : decodeLoBound lj with
  | none => rw [hdl] at hiff; cases hiff
  | some loO =>
    cases hdh : decodeHiBound hj with
    | none => rw [hdl, hdh] at hiff; cases hiff
    | some hiO => rw [hdl, hdh] at hiff; exact ⟨loO, hiO, rfl, rfl, hiff⟩

private theorem decodeBlockKind_isSome_of_le_two {k : Nat} (hk : k ≤ 2) :
    (decodeBlockKind k).isSome = true := by
  match k with
  | 0 | 1 | 2 => rfl
  | _ + 3 => omega

/-! ## 2. Structural Sub-ASTs (`c0_subexpr!`) -/

private c0_subexpr! applyOuterSub from bwen_sc_apply_vec_banded_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF,
   to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzT]

private c0_subexpr! applyInnerSub from applyOuterSub at
  [to_group 1, body 0, to_jnz 1, jnzT, to_group 1, body 0]

private c0_subexpr! applyPostInnerSub from applyInnerSub at
  [to_group 1, body 0, to_jnz 1, jnzF]

private c0_subexpr! tailLoop1Sub from bwen_sc_validate_and_copy_tail_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF]

private c0_subexpr! tailGrpSub from tailLoop1Sub at
  [to_group 1, body 0, to_jnz 1, jnzF]

private c0_subexpr! tailCopySub from tailGrpSub at
  [to_group 1, body 0]

private c0_subexpr! tailCopy2Sub from tailCopySub at
  [to_group 1, body 0, to_jnz 1, jnzF]

private c0_subexpr! tailLoop1CoreSub from tailLoop1Sub at [to_group 1]

private c0_subexpr! tailGrpCoreSub from tailGrpSub at
  [to_group 1, entry, to_jnz 1, jnzT, to_load 1]

/-! ## 3. `bwen_sc_apply_vec_banded_wp` -/

private theorem apply_post_inner_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    {dstPtr : BitVec 64} {oJs : Tup Cont [[f64, f64, i64]]}
    {errSq maxE i sRn sLo sHi : BitVec 64}
    {n : Nat} {dstCur : List (BitVec 64)} {Rrest : Mem 64 → Prop} {ml : Mem 64} {exI : Rat}
    (hiLt : i.toNat < n) (hdstL : dstCur.length = n)
    (hm : (array64 dstPtr dstCur ⋆ Rrest) ml)
    (hLo : f64IsFinite sLo = true → f64ValRat sLo ≤ exI)
    (hHi : f64IsFinite sHi = true → exI ≤ f64ValRat sHi)
    (herrSqF : f64IsFinite errSq = true) (herrSqNN : 0 ≤ f64ValRat errSq)
    (hmaxEF : f64IsFinite maxE = true)
    (hFalse : ∀ (dst' : List (BitVec 64)) (m' : Mem 64),
      dst'.length = n → (array64 dstPtr dst' ⋆ Rrest) m' → Q (false, ()) m')
    (hNext : ∀ (errSq' maxE' : BitVec 64) (m' : Mem 64),
      f64IsFinite sRn = true →
      f64IsFinite errSq' = true → 0 ≤ f64ValRat errSq' →
      f64IsFinite maxE' = true → f64ValRat maxE ≤ f64ValRat maxE' →
      (f64ValRat sRn - exI).abs ≤ f64ValRat maxE' →
      f64ValRat errSq + ratSq (f64ValRat sRn - exI) ≤ f64ValRat errSq' →
      (array64 dstPtr (dstCur.set i.toNat sRn) ⋆ Rrest) m' →
      oJs.1 (errSq', maxE', i + 1#64, ()) m') :
    wp Γ Q X (applyPostInnerSub dstPtr oJs errSq maxE i sRn sLo sHi) ml := by
  unfold applyPostInnerSub
  sym =>
    fsteps_nogrp
    · fcall hSubHi; rename_i e1 he1
      fcall hSubHi; rename_i e2 he2
      fsteps_nogrp
      · ftactic =>
          have hsRnF : f64IsFinite sRn = true := (f64IsFinite_iff_expMask sRn).mpr (by assumption)
          have hsLoF : f64IsFinite sLo = true := (f64IsFinite_iff_expMask sLo).mpr (by assumption)
          have hsHiF : f64IsFinite sHi = true := (f64IsFinite_iff_expMask sHi).mpr (by assumption)
          have he1F : f64IsFinite e1 = true := (f64IsFinite_iff_expMask e1).mpr (by assumption)
          have he2F : f64IsFinite e2 = true := (f64IsFinite_iff_expMask e2).mpr (by assumption)
          have he1Bd : f64ValRat sRn - f64ValRat sLo ≤ f64ValRat e1 := (he1 he1F).2.2
          have he2Bd : f64ValRat sHi - f64ValRat sRn ≤ f64ValRat e2 := (he2 he2F).2.2
          refine wp_join_same (ts := [f64])
            (fun (ei0, ()) => f64IsFinite ei0 = true ∧
              f64ValRat e1 ≤ f64ValRat ei0 ∧ f64ValRat e2 ≤ f64ValRat ei0)
            (fun _ (ei0, ()) ⟨hei0F, hei01, hei02⟩ => ?_)
            (fun _ hJ => by
              sym =>
                fsteps_nogrp
                · tactic =>
                    have hgt : f64ValRat e2 < f64ValRat e1 :=
                      (fcmpLeaf_eq_rat_gt he1F he2F).mp (by assumption)
                    exact ⟨he1F, Rat.le_refl, by grind⟩
                · tactic =>
                    have hnot : ¬(f64ValRat e2 < f64ValRat e1) := fun h => by
                      have ht := (fcmpLeaf_eq_rat_gt he1F he2F).mpr h
                      have hf : fcmpLeaf .gt .d e1 e2 = false := by assumption
                      rw [hf] at ht; cases ht
                    exact ⟨he2F, by grind, Rat.le_refl⟩)
          refine wp_join_same (ts := [f64])
            (fun (ei, ()) => f64IsFinite ei = true ∧
              f64ValRat e1 ≤ f64ValRat ei ∧ f64ValRat e2 ≤ f64ValRat ei ∧ 0 ≤ f64ValRat ei)
            (fun _ (ei, ()) ⟨heiF, hei1, hei2, heiNN⟩ => ?_)
            (fun _ hJ => by
              sym =>
                fsteps_nogrp
                · tactic =>
                    have hlt : f64ValRat ei0 < 0 :=
                      (fcmpLeaf_lt_zero_iff hei0F).mp (by assumption)
                    refine ⟨f64IsFinite_zero, ?_, ?_, ?_⟩ <;>
                      rw [f64ValRat_zero'] <;> grind
                · tactic =>
                    have hge : 0 ≤ f64ValRat ei0 := by
                      by_cases h0 : 0 ≤ f64ValRat ei0
                      · exact h0
                      · exfalso
                        have ht := (fcmpLeaf_lt_zero_iff hei0F).mpr (by grind)
                        have hf : fcmpLeaf .lt .d ei0 0#64 = false := by assumption
                        rw [hf] at ht; cases ht
                    exact ⟨hei0F, hei01, hei02, hge⟩)
          obtain ⟨habs, _⟩ := apply_entry_err_bound (hLo hsLoF) (hHi hsHiF) he1Bd he2Bd hei1 hei2
          sym =>
            fsteps_nogrp
            fcall hMulHi; rename_i eiSq heiSq
            fcall hAddHi; rename_i errSq' herrSq'
            fsteps_nogrp
            · ftactic =>
                have herrSq'F : f64IsFinite errSq' = true :=
                  (f64IsFinite_iff_expMask errSq').mpr (by assumption)
                obtain ⟨_, heiSqF, haddBd⟩ := herrSq' herrSq'F
                have hmulBd : f64ValRat ei * f64ValRat ei ≤ f64ValRat eiSq := (heiSq heiSqF).2.2
                have hsqBd : ratSq (f64ValRat sRn - exI) ≤ f64ValRat eiSq :=
                  Rat.le_trans (ratSq_le_of_abs_le habs) hmulBd
                have hsqNN : 0 ≤ ratSq (f64ValRat sRn - exI) := ratSq_nonneg _
                have herrSq'NN : 0 ≤ f64ValRat errSq' := by grind
                have herrSq'Step : f64ValRat errSq + ratSq (f64ValRat sRn - exI) ≤
                    f64ValRat errSq' := by grind
                refine wp_join_same (ts := [f64])
                  (fun (maxE', ()) => f64IsFinite maxE' = true ∧
                    f64ValRat maxE ≤ f64ValRat maxE' ∧ f64ValRat ei ≤ f64ValRat maxE')
                  (fun _ (maxE', ()) ⟨hmaxE'F, hmeLe, heiLe⟩ => by
                    sym =>
                      fsteps_nogrp
                      tactic =>
                        exact hNext errSq' maxE' _ hsRnF herrSq'F herrSq'NN hmaxE'F hmeLe
                          (Rat.le_trans habs heiLe) herrSq'Step (by framecalc))
                  (fun _ hJ => by
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          have hgt : f64ValRat maxE < f64ValRat ei :=
                            (fcmpLeaf_eq_rat_gt heiF hmaxEF).mp (by assumption)
                          exact ⟨heiF, by grind, Rat.le_refl⟩
                      · tactic =>
                          have hnot : ¬(f64ValRat maxE < f64ValRat ei) := fun h => by
                            have ht := (fcmpLeaf_eq_rat_gt heiF hmaxEF).mpr h
                            have hf : fcmpLeaf .gt .d ei maxE = false := by assumption
                            rw [hf] at ht; cases ht
                          exact ⟨hmaxEF, Rat.le_refl, by grind⟩)
            · tactic =>
                exact hFalse (dstCur.set i.toNat sRn) _ (by simp [hdstL]) (by framecalc)
      · tactic => exact hFalse dstCur ml hdstL hm
      · tactic => exact hFalse dstCur ml hdstL hm
    · tactic => exact hFalse dstCur ml hdstL hm
    · tactic => exact hFalse dstCur ml hdstL hm
    · tactic => exact hFalse dstCur ml hdstL hm

private theorem apply_inner_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    {lPtr wPtr srcPtr dstPtr nBV : BitVec 64} {oJs : Tup Cont [[f64, f64, i64]]}
    {errSq maxE i dMax : BitVec 64}
    {n b : Nat} {lws wws srcWs dstCur : List (BitVec 64)}
    {Rother : Mem 64 → Prop} {ml : Mem 64}
    (hnEq : nBV.toNat = n) (hnM : n ≤ bwenMaxDim) (hbM : b ≤ spcMaxBw)
    (hiLt : i.toNat < n) (hdMaxEq : dMax.toNat = min b (n - 1 - i.toNat))
    (hlL : lws.length = (b + 1) * n) (hsrcL : srcWs.length = n) (hdstL : dstCur.length = n)
    (hwSpec : wPtr ≠ 0#64 → wws.length = n ∧
      ∀ k : Fin n, f64IsFinite (wws.getD k.val 0#64) = true)
    (hlFin : ∀ k : Fin ((b + 1) * n), f64IsFinite (lws.getD k.val 0#64) = true)
    (herrSqF : f64IsFinite errSq = true) (herrSqNN : 0 ≤ f64ValRat errSq)
    (hmaxEF : f64IsFinite maxE = true)
    (hm : (array64 dstPtr dstCur ⋆ array64 lPtr lws ⋆ array64 srcPtr srcWs ⋆
      (if wPtr = 0#64 then emp else array64 wPtr wws) ⋆ Rother) ml)
    (hFalse : ∀ (dst' : List (BitVec 64)) (m' : Mem 64), dst'.length = n →
      (array64 dstPtr dst' ⋆ array64 lPtr lws ⋆ array64 srcPtr srcWs ⋆
        (if wPtr = 0#64 then emp else array64 wPtr wws) ⋆ Rother) m' → Q (false, ()) m')
    (hNext : ∀ (sRn errSq' maxE' : BitVec 64) (m' : Mem 64),
      let L := decodeLowerBand n b lws
      let w := decodeDiagWeights n (wPtr != 0#64) wws
      let sVec : RVec n := fun k => f64ValRat (srcWs.getD k.val 0#64)
      let exI : Rat := L.applyLTDiag w sVec ⟨i.toNat, hiLt⟩
      f64IsFinite sRn = true →
      f64IsFinite errSq' = true → 0 ≤ f64ValRat errSq' →
      f64IsFinite maxE' = true → f64ValRat maxE ≤ f64ValRat maxE' →
      (f64ValRat sRn - exI).abs ≤ f64ValRat maxE' →
      f64ValRat errSq + ratSq (f64ValRat sRn - exI) ≤ f64ValRat errSq' →
      (array64 dstPtr (dstCur.set i.toNat sRn) ⋆ array64 lPtr lws ⋆ array64 srcPtr srcWs ⋆
        (if wPtr = 0#64 then emp else array64 wPtr wws) ⋆ Rother) m' →
      oJs.1 (errSq', maxE', i + 1#64, ()) m') :
    wp Γ Q X (applyInnerSub lPtr wPtr srcPtr dstPtr nBV oJs errSq maxE i dMax) ml := by
  unfold applyInnerSub
  let L := decodeLowerBand n b lws
  let w := decodeDiagWeights n (wPtr != 0#64) wws
  let sVec : RVec n := fun k => f64ValRat (srcWs.getD k.val 0#64)
  let term : Nat → Rat := fun d =>
    if h : i.toNat + d < n then
      L.band d i.toNat * (w ⟨i.toNat + d, h⟩ * sVec ⟨i.toNat + d, h⟩)
    else 0
  let partSum : Nat → Rat := fun m => (List.range m).foldl (fun acc d => acc + term d) 0
  have hdMaxLeB : dMax.toNat ≤ b := by omega
  have hbMax : b ≤ 64 := hbM
  have hnMax : n ≤ 1048576 := hnM
  refine wp_loop_inv_same (ts := [f64, f64, f64, i64])
    (fun (_, sLo, sHi, d, ()) =>
      d.toNat ≤ dMax.toNat + 1 ∧
      (f64IsFinite sLo = true → f64ValRat sLo ≤ partSum d.toNat) ∧
      (f64IsFinite sHi = true → partSum d.toNat ≤ f64ValRat sHi))
    (fun (_, _, _, d, ()) => dMax.toNat + 1 - d.toNat)
    (fun _ hJ => by
      sym =>
        fsteps_nogrp
        tactic =>
          refine ⟨Nat.zero_le _, ?_, ?_⟩
          · intro _; rw [f64ValRat_zero', bv64_toNat_zero]; exact Rat.le_refl
          · intro _; rw [f64ValRat_zero', bv64_toNat_zero]; exact Rat.le_refl)
    (fun _ (sRn, sLo, sHi, d, ()) ⟨hdLe, hsLoBd, hsHiBd⟩ ih => ?_)
  sym =>
    fstep; fstep
    · ftactic =>
        have hdLeM : d.toNat ≤ dMax.toNat := by assumption
        have hdLeB : d.toNat ≤ b := by omega
        have hidLt : i.toNat + d.toNat < n := by omega
        have hdnLt : d.toNat * n + i.toNat < (b + 1) * n := by
          have h1 : (d.toNat + 1) * n ≤ (b + 1) * n := Nat.mul_le_mul_right n (by omega)
          rw [Nat.succ_mul] at h1; omega
        have hdnLtL : i.toNat + nBV.toNat * d.toNat < lws.length := by
          rw [hnEq, Nat.mul_comm, hlL]; omega
        have hidLtS : i.toNat + d.toNat < srcWs.length := by omega
        have hlvEq : lws[i.toNat + nBV.toNat * d.toNat]'hdnLtL =
            lws.getD (d.toNat * n + i.toNat) 0#64 :=
          getElem_eq_getD lws 0#64 hdnLtL (by rw [hnEq, Nat.mul_comm, Nat.add_comm])
        have hxvEq : srcWs[i.toNat + d.toNat]'hidLtS = srcWs.getD (i.toNat + d.toNat) 0#64 :=
          getElem_eq_getD srcWs 0#64 hidLtS rfl
        have hlvF : f64IsFinite (lws[i.toNat + nBV.toNat * d.toNat]'hdnLtL) = true := by
          rw [hlvEq]; exact hlFin ⟨d.toNat * n + i.toNat, hdnLt⟩
        have htermEq : term d.toNat =
            f64ValRat (lws[i.toNat + nBV.toNat * d.toNat]'hdnLtL) *
              (w ⟨i.toNat + d.toNat, hidLt⟩ *
                f64ValRat (srcWs[i.toNat + d.toNat]'hidLtS)) := by
          dsimp only [term, L, sVec, decodeLowerBand]
          rw [dite_eq_left hidLt, ite_eq_left ⟨hdLeB, hiLt⟩, hlvEq, hxvEq]
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_same (ts := [f64, f64, f64])
              (fun (_, pLo, pHi, ()) =>
                (f64IsFinite pLo = true → f64ValRat pLo ≤ term d.toNat) ∧
                (f64IsFinite pHi = true → term d.toNat ≤ f64ValRat pHi))
              (fun _ (sRn', pLo, pHi, ()) ⟨hpLoBd, hpHiBd⟩ => ?_)
              (fun _ hJw => ?_)
            · sym =>
                fsteps_nogrp
                fcall hAddLo; rename_i sLo' hsLo'
                fcall hAddHi; rename_i sHi' hsHi'
                fsteps_nogrp
                · tactic =>
                    have hd1 : (d + 1).toNat = d.toNat + 1 := bv64_add1_toNat d (by omega)
                    rw [hd1]; omega
                · tactic =>
                    have hd1 : (d + 1).toNat = d.toNat + 1 := bv64_add1_toNat d (by omega)
                    refine ⟨by rw [hd1]; omega, ?_, ?_⟩
                    · intro hf
                      obtain ⟨hsF, hpF, hadd⟩ := hsLo' hf
                      rw [hd1]; dsimp only [partSum]; rw [foldl_range_add_step]
                      have h1 := hsLoBd hsF; have h2 := hpLoBd hpF; grind
                    · intro hf
                      obtain ⟨hsF, hpF, hadd⟩ := hsHi' hf
                      rw [hd1]; dsimp only [partSum]; rw [foldl_range_add_step]
                      have h1 := hsHiBd hsF; have h2 := hpHiBd hpF; grind
            · sym =>
                fstep; fstep
                · ftactic =>
                    have hwNe : wPtr ≠ 0#64 := by assumption
                    obtain ⟨hwL, hwFin⟩ := hwSpec hwNe
                    have hidLtW : i.toNat + d.toNat < wws.length := by omega
                    have hwvEq : wws[i.toNat + d.toNat]'hidLtW =
                        wws.getD (i.toNat + d.toNat) 0#64 :=
                      getElem_eq_getD wws 0#64 hidLtW rfl
                    have hwVal : w ⟨i.toNat + d.toNat, hidLt⟩ =
                        f64ValRat (wws[i.toNat + d.toNat]'hidLtW) := by
                      dsimp only [w, decodeDiagWeights]
                      rw [ite_eq_left (bne_iff_ne.mpr hwNe), hwvEq]
                    have hmW : (array64 dstPtr dstCur ⋆ array64 lPtr lws ⋆ array64 srcPtr srcWs ⋆
                        array64 wPtr wws ⋆ Rother) ml := by
                      simp only [hwNe, ↓reduceIte] at hm; exact hm
                    clear hm
                    sym =>
                      fsteps_nogrp
                      fcall hMulLo; rename_i wxLo hwxLo
                      fcall hMulHi; rename_i wxHi hwxHi
                      ftactic =>
                        refine wp_join_same (ts := [f64, f64])
                          (fun (pLo, pHi, ()) =>
                            (f64IsFinite pLo = true → f64ValRat pLo ≤ term d.toNat) ∧
                            (f64IsFinite pHi = true → term d.toNat ≤ f64ValRat pHi))
                          (fun _ (pLo, pHi, ()) hp => by
                            sym => fsteps_nogrp; tactic => exact hp)
                          (fun _ hJp => by
                            sym =>
                              fsteps_nogrp
                              · fcall hMulLo; rename_i pLo hpLo
                                fcall hMulHi; rename_i pHi hpHi
                                fsteps_nogrp
                                tactic =>
                                  have hlvNN : 0 ≤ f64ValRat
                                      (lws[i.toNat + nBV.toNat * d.toNat]'hdnLtL) :=
                                    (fcmpLeaf_ge_zero_iff hlvF).mp (by assumption)
                                  refine ⟨fun hf => ?_, fun hf => ?_⟩
                                  · rw [htermEq, hwVal]
                                    obtain ⟨_, hwxF, hmul⟩ := hpLo hf
                                    exact mul_lo_pos hlvNN hmul (hwxLo hwxF).2.2
                                  · rw [htermEq, hwVal]
                                    obtain ⟨_, hwxF, hmul⟩ := hpHi hf
                                    exact mul_hi_pos hlvNN hmul (hwxHi hwxF).2.2
                              · fcall hMulLo; rename_i pLo hpLo
                                fcall hMulHi; rename_i pHi hpHi
                                fsteps_nogrp
                                tactic =>
                                  have hlvNeg : ¬(0 ≤ f64ValRat
                                      (lws[i.toNat + nBV.toNat * d.toNat]'hdnLtL)) :=
                                    fun h => by
                                      have ht := (fcmpLeaf_ge_zero_iff hlvF).mpr h
                                      have hf : fcmpLeaf .ge .d
                                          (lws[i.toNat + nBV.toNat * d.toNat]'hdnLtL) 0#64 =
                                          false := by assumption
                                      rw [hf] at ht; cases ht
                                  refine ⟨fun hf => ?_, fun hf => ?_⟩
                                  · rw [htermEq, hwVal]
                                    obtain ⟨_, hwxF, hmul⟩ := hpLo hf
                                    exact mul_lo_neg hlvNeg hmul (hwxHi hwxF).2.2
                                  · rw [htermEq, hwVal]
                                    obtain ⟨_, hwxF, hmul⟩ := hpHi hf
                                    exact mul_hi_neg hlvNeg hmul (hwxLo hwxF).2.2)
                · ftactic =>
                    have hwEq : wPtr = 0#64 := by assumption
                    have hwVal : w ⟨i.toNat + d.toNat, hidLt⟩ = 1 := by
                      dsimp only [w, decodeDiagWeights]
                      rw [ite_eq_right (by rw [hwEq]; decide)]
                    sym =>
                      fsteps_nogrp
                      fcall hMulLo; rename_i pLo hpLo
                      fcall hMulHi; rename_i pHi hpHi
                      fsteps_nogrp
                      tactic =>
                        refine ⟨fun hf => ?_, fun hf => ?_⟩
                        · rw [htermEq, hwVal, Rat.one_mul]; exact (hpLo hf).2.2
                        · rw [htermEq, hwVal, Rat.one_mul]; exact (hpHi hf).2.2
    · ftactic =>
        have hdEq : d.toNat = dMax.toNat + 1 := by omega
        have hexEq : L.applyLTDiag w sVec ⟨i.toNat, hiLt⟩ = partSum d.toNat := by
          rw [hdEq, hdMaxEq]
          exact applyLTDiag_eq_band_foldl L w sVec ⟨i.toNat, hiLt⟩
        exact apply_post_inner_wp hAddHi hSubHi hMulHi hiLt hdstL
          (sep_cast hm (by fperm))
          (fun hf => by rw [hexEq]; exact hsLoBd hf)
          (fun hf => by rw [hexEq]; exact hsHiBd hf)
          herrSqF herrSqNN hmaxEF
          (fun dst' m' hlen hm' => hFalse dst' m' hlen (sep_cast hm' (by fperm)))
          (fun errSq' maxE' m' hsRnF herrF herrNN hmaxF hmeLe habs hstep hm' =>
            hNext sRn errSq' maxE' m' hsRnF herrF herrNN hmaxF hmeLe habs hstep
              (sep_cast hm' (by fperm)))

private theorem apply_outer_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    {lPtr wPtr srcPtr dstPtr errPairPtr nBV bBV e0 e1 : BitVec 64}
    {n b : Nat} {lws wws srcWs dstWs : List (BitVec 64)} {R : Mem 64 → Prop} {mem : Mem 64}
    (hnEq : nBV.toNat = n) (hbEq : bBV.toNat = b)
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hbM : b ≤ spcMaxBw)
    (hlL : lws.length = (b + 1) * n) (hsrcL : srcWs.length = n) (hdstL : dstWs.length = n)
    (hwSpec : wPtr ≠ 0#64 → wws.length = n ∧
      ∀ k : Fin n, f64IsFinite (wws.getD k.val 0#64) = true)
    (hlFin : ∀ k : Fin ((b + 1) * n), f64IsFinite (lws.getD k.val 0#64) = true)
    (hsrcFin : ∀ k : Fin n, f64IsFinite (srcWs.getD k.val 0#64) = true)
    (he0F : f64IsFinite e0 = true) (he0NN : 0 ≤ f64ValRat e0)
    (he1F : f64IsFinite e1 = true) (he1NN : 0 ≤ f64ValRat e1)
    (hm : (array64 dstPtr dstWs ⋆ cell64 errPairPtr e0 ⋆ cell64 (errPairPtr + 8#64) e1 ⋆
      array64 lPtr lws ⋆ array64 srcPtr srcWs ⋆
      (if wPtr = 0#64 then emp else array64 wPtr wws) ⋆ R) mem)
    (hQ : ∀ (ok : Bool) (dstWs' : List (BitVec 64)) (e0' e1' : BitVec 64) (m' : Mem 64),
      dstWs'.length = n →
      (array64 dstPtr dstWs' ⋆ cell64 errPairPtr e0' ⋆ cell64 (errPairPtr + 8#64) e1' ⋆
        array64 lPtr lws ⋆ array64 srcPtr srcWs ⋆
        (if wPtr = 0#64 then emp else array64 wPtr wws) ⋆ R) m' →
      (ok = true →
        f64IsFinite e0 = true ∧ 0 ≤ f64ValRat e0 ∧
        f64IsFinite e1 = true ∧ 0 ≤ f64ValRat e1 ∧
        f64IsFinite e0' = true ∧ 0 ≤ f64ValRat e0' ∧
        f64IsFinite e1' = true ∧ f64ValRat e1 ≤ f64ValRat e1' ∧
        (∀ i : Fin n, f64IsFinite (srcWs.getD i.val 0#64) = true ∧
          f64IsFinite (dstWs'.getD i.val 0#64) = true) ∧
        let L := decodeLowerBand n b lws
        let w := decodeDiagWeights n (wPtr != 0#64) wws
        let sVec : RVec n := fun i => f64ValRat (srcWs.getD i.val 0#64)
        let dVec : RVec n := fun i => f64ValRat (dstWs'.getD i.val 0#64)
        let exVec : RVec n := L.applyLTDiag w sVec
        f64ValRat e0 + normSq (vecSub dVec exVec) ≤ f64ValRat e0' ∧
        (∀ i : Fin n, (dVec i - exVec i).abs ≤ f64ValRat e1')) →
      Q (ok, ()) m') :
    wp Γ Q X (applyOuterSub lPtr wPtr srcPtr dstPtr errPairPtr nBV bBV e0 e1) mem := by
  unfold applyOuterSub
  let L := decodeLowerBand n b lws
  let w := decodeDiagWeights n (wPtr != 0#64) wws
  let sVec : RVec n := fun k => f64ValRat (srcWs.getD k.val 0#64)
  let exVec : RVec n := L.applyLTDiag w sVec
  let Rcells : Mem 64 → Prop := cell64 errPairPtr e0 ⋆ cell64 (errPairPtr + 8#64) e1 ⋆ R
  let Inv : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop := fun errSq maxE i ml =>
    ∃ dstCur : List (BitVec 64),
      dstCur.length = n ∧
      (array64 dstPtr dstCur ⋆ array64 lPtr lws ⋆ array64 srcPtr srcWs ⋆
        (if wPtr = 0#64 then emp else array64 wPtr wws) ⋆ Rcells) ml ∧
      i.toNat ≤ n ∧
      f64IsFinite errSq = true ∧ 0 ≤ f64ValRat errSq ∧
      f64IsFinite maxE = true ∧ f64ValRat e1 ≤ f64ValRat maxE ∧
      (∀ k : Fin n, k.val < i.toNat →
        f64IsFinite (dstCur.getD k.val 0#64) = true ∧
        (f64ValRat (dstCur.getD k.val 0#64) - exVec k).abs ≤ f64ValRat maxE) ∧
      f64ValRat e0 +
        (List.range i.toNat).foldl (fun acc t =>
          acc + if h : t < n then
            ratSq (f64ValRat (dstCur.getD t 0#64) - exVec ⟨t, h⟩) else 0) 0 ≤
        f64ValRat errSq
  refine wp_loop_vars3 (fun _ _ i => n - i.toNat) Inv
    (fun oJ errSq maxE i ml ih
      ⟨dstCur, hdstL', hmL, hiLe, herrF, herrNN, hmaxF, hmeLe, hprev, hsq⟩ => ?_)
    (fun _ hJ => by
      sym =>
        fsteps_nogrp
        tactic =>
          refine ⟨dstWs, hdstL, sep_cast hm (by fperm), Nat.zero_le _,
            he0F, he0NN, he1F, Rat.le_refl, fun _ h => by simp at h, ?_⟩
          simp only [bv64_toNat_zero, List.range_zero, List.foldl_nil]; grind)
  sym =>
    fstep; fstep
    · ftactic =>
        have hiLt : i.toNat < n := by
          have hc : i.toNat < nBV.toNat := by assumption
          omega
        have hremEq : (nBV - 1#64 - i).toNat = n - 1 - i.toNat := by
          have h1 : (nBV - 1#64).toNat = n - 1 := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hnEq]; exact hn1))]
            simp [hnEq]
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h1]; omega)), h1]
        refine wp_join_same (ts := [i64])
          (fun (dMax, ()) => dMax.toNat = min b (n - 1 - i.toNat))
          (fun _ (dMax, ()) hdMaxEq => ?_)
          (fun _ hJd => by
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hlt : bBV.toNat < (nBV - 1#64 - i).toNat := by assumption
                  rw [hbEq, hremEq] at hlt
                  rw [hbEq]; omega
              · tactic =>
                  have hle : (nBV - 1#64 - i).toNat ≤ bBV.toNat := by assumption
                  rw [hbEq, hremEq] at hle
                  change (nBV - 1#64 - i).toNat = min b (n - 1 - i.toNat)
                  rw [hremEq]; omega)
        exact apply_inner_loop_wp hAddLo hAddHi hSubHi hMulLo hMulHi
          hnEq hnM hbM hiLt hdMaxEq hlL hsrcL hdstL' hwSpec hlFin
          herrF herrNN hmaxF hmL
          (fun dst' m' hlen hm' =>
            hQ false dst' e0 e1 m' hlen (sep_cast hm' (by fperm)) (fun h => nomatch h))
          (fun sRn errSq' maxE' m' hsRnF herrF' herrNN' hmaxF' hmeLe' habs' hstep' hm' => by
            have hi1 : (i + 1#64).toNat = i.toNat + 1 :=
              bv64_add1_toNat i (by unfold bwenMaxDim at hnM; omega)
            refine ih errSq' maxE' (i + 1#64) m' (by rw [hi1]; omega)
              ⟨dstCur.set i.toNat sRn, by simp [hdstL'], hm', by rw [hi1]; omega,
               herrF', herrNN', hmaxF', Rat.le_trans hmeLe hmeLe', ?_, ?_⟩
            · intro k hk
              rw [hi1] at hk
              by_cases hki : k.val = i.toNat
              · have hget : (dstCur.set i.toNat sRn).getD k.val 0#64 = sRn := by
                  rw [hki, List.getD_eq_getElem?_getD,
                    List.getElem?_set_self (by omega)]; rfl
                have hfinEq : k = ⟨i.toNat, hiLt⟩ := Fin.ext hki
                rw [hget, hfinEq]; exact ⟨hsRnF, habs'⟩
              · have hget : (dstCur.set i.toNat sRn).getD k.val 0#64 = dstCur.getD k.val 0#64 := by
                  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                    List.getElem?_set_ne (by omega)]
                rw [hget]
                obtain ⟨hkF, hkA⟩ := hprev k (by omega)
                exact ⟨hkF, Rat.le_trans hkA hmeLe'⟩
            · rw [hi1, foldl_range_add_step]
              have hcongr :
                  (List.range i.toNat).foldl (fun acc t =>
                    acc + if h : t < n then
                      ratSq (f64ValRat ((dstCur.set i.toNat sRn).getD t 0#64) - exVec ⟨t, h⟩)
                    else 0) 0 =
                  (List.range i.toNat).foldl (fun acc t =>
                    acc + if h : t < n then
                      ratSq (f64ValRat (dstCur.getD t 0#64) - exVec ⟨t, h⟩) else 0) 0 := by
                refine foldl_range_congr fun t ht => ?_
                have hget : (dstCur.set i.toNat sRn).getD t 0#64 = dstCur.getD t 0#64 := by
                  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                    List.getElem?_set_ne (by omega)]
                rw [hget]
              have hgetI : (dstCur.set i.toNat sRn).getD i.toNat 0#64 = sRn := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl
              rw [hcongr, dite_eq_left hiLt, hgetI]
              grind)
    · ftactic =>
        have hiEq : i.toNat = n := by
          have hnot : ¬(i.toNat < nBV.toNat) := by assumption
          omega
        have hmCells : (cell64 errPairPtr e0 ⋆ cell64 (errPairPtr + 8#64) e1 ⋆
            array64 dstPtr dstCur ⋆ array64 lPtr lws ⋆ array64 srcPtr srcWs ⋆
            (if wPtr = 0#64 then emp else array64 wPtr wws) ⋆ R) ml :=
          sep_cast hmL (by unfold Rcells; fperm)
        clear hmL
        sym =>
          fsteps_nogrp
          tactic =>
            refine hQ true dstCur errSq maxE _ hdstL' (by framecalc) fun _ => ?_
            refine ⟨he0F, he0NN, he1F, he1NN, herrF, herrNN, hmaxF, hmeLe,
              fun k => ⟨hsrcFin k, (hprev k (by omega)).1⟩, ?_,
              fun k => (hprev k (by omega)).2⟩
            rw [normSq_vecSub_eq_foldl]
            rwa [hiEq] at hsq

/-- Verified WP for `bwen_sc_apply_vec_banded` (`bwen_spectral_cond.h:266-338`). -/
public theorem bwen_sc_apply_vec_banded_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec) (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec) :
    ∀ xs m Q X, bwenScApplyVecBandedSpec xs m Q X →
      Func.wp Γ bwen_sc_apply_vec_banded_body xs m Q X := by
  rintro ⟨lPtr, wPtr, srcPtr, dstPtr, nAndB, errPairPtr, ⟨⟩⟩ mem Q X ⟨hBad, hGood⟩
  unfold Func.wp bwen_sc_apply_vec_banded_body
  let nBV : BitVec 64 := nAndB &&& 0xFFFFFFFF#64
  let bBV : BitVec 64 := nAndB >>> 32#64
  let n : Nat := nBV.toNat
  let b : Nat := bBV.toNat
  have hnMod : n = nAndB.toNat % 2 ^ 32 := bv64_and_lo32_toNat nAndB
  have hbDiv : b = nAndB.toNat / 2 ^ 32 := bv64_ushiftRight32_toNat nAndB
  sym =>
    fsteps_nogrp
    · tactic => exact Or.inl (by assumption)
    · tactic => exact Or.inr (Or.inl (by assumption))
    · tactic => exact Or.inr (Or.inr (Or.inl (by assumption)))
    · tactic => exact Or.inr (Or.inr (Or.inr (Or.inl (by assumption))))
    · tactic =>
        have h0 : n = 0 := by
          have hz : nBV = 0#64 := by assumption
          dsimp only [n]; rw [hz]; rfl
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h0))))
    · tactic =>
        have hgt : bwenMaxDim < n := by
          have h1 : 1048576 < nAndB.toNat % 2 ^ 32 := by assumption
          unfold bwenMaxDim; omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hgt)))))
    · tactic =>
        have hgt : spcMaxBw < b := by
          have h1 : 64 < nAndB.toNat / 2 ^ 32 := by assumption
          unfold spcMaxBw; omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hgt))))))
    · tactic =>
        have hge : n ≤ b := by
          have h1 : nAndB.toNat % 2 ^ 32 ≤ nAndB.toNat / 2 ^ 32 := by assumption
          omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hge))))))
    · ftactic =>
        have hlNe : lPtr ≠ 0#64 := by assumption
        have hsNe : srcPtr ≠ 0#64 := by assumption
        have hdNe : dstPtr ≠ 0#64 := by assumption
        have heNe : errPairPtr ≠ 0#64 := by assumption
        have hn1 : 1 ≤ n := by
          have hne : nBV ≠ 0#64 := by assumption
          have : nBV.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
          omega
        have hnM : n ≤ bwenMaxDim := by
          have hle : nAndB.toNat % 2 ^ 32 ≤ 1048576 := by assumption
          unfold bwenMaxDim; omega
        have hbM : b ≤ spcMaxBw := by
          have hle : nAndB.toNat / 2 ^ 32 ≤ 64 := by assumption
          unfold spcMaxBw; omega
        have hbn : b < n := by
          have hlt : nAndB.toNat / 2 ^ 32 < nAndB.toNat % 2 ^ 32 := by assumption
          omega
        obtain ⟨lws, wws, srcWs, dstWs, e0, e1, R, hm, hlL, hsrcL, hdstL, hwSpec, hlFin, hQ⟩ :=
          hGood hlNe hsNe hdNe heNe hn1 hnM hbM hbn
        have hRetFalse0 : Q (false, ()) mem :=
          hQ false dstWs e0 e1 mem hdstL hm (fun h => nomatch h)
        refine wp_loop_inv_same (ts := [i64])
          (fun (chk, ()) => chk.toNat ≤ n ∧
            ∀ k : Fin n, k.val < chk.toNat → f64IsFinite (srcWs.getD k.val 0#64) = true)
          (fun (chk, ()) => n - chk.toNat)
          (fun _ hJ => by
            sym =>
              fsteps_nogrp
              tactic => exact ⟨Nat.zero_le _, fun _ h => by simp at h⟩)
          (fun _ (chk, ()) ⟨hchkLe, hchkInv⟩ ih => ?_)
        sym =>
          fstep; fstep
          · fsteps_nogrp
            · tactic =>
                have hchkLt : chk.toNat < n := by
                  have hc : chk.toNat < nAndB.toNat % 2 ^ 32 := by assumption
                  omega
                have hchk1 := bv64_add1_toNat chk (by unfold bwenMaxDim at hnM; omega)
                rw [hchk1]; omega
            · tactic =>
                have hchkLt : chk.toNat < n := by
                  have hc : chk.toNat < nAndB.toNat % 2 ^ 32 := by assumption
                  omega
                have hchk1 := bv64_add1_toNat chk (by unfold bwenMaxDim at hnM; omega)
                refine ⟨by rw [hchk1]; omega, fun k hk => ?_⟩
                rw [hchk1] at hk
                by_cases hkc : k.val = chk.toNat
                · have hge := getElem_eq_getD srcWs 0#64 (i := chk.toNat) (j := k.val)
                    (by rw [hsrcL]; exact hchkLt) hkc.symm
                  rw [← hge]; exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                · exact hchkInv k (by omega)
            · tactic => exact hRetFalse0
          · ftactic =>
              have hsrcFin : ∀ k : Fin n, f64IsFinite (srcWs.getD k.val 0#64) = true :=
                fun k => hchkInv k (by
                  have hge : nAndB.toNat % 2 ^ 32 ≤ chk.toNat := by assumption
                  omega)
              sym =>
                fsteps_nogrp
                all_goals ftactic => try exact hRetFalse0
                ftactic =>
                  have he0F : f64IsFinite e0 = true :=
                    (f64IsFinite_iff_expMask e0).mpr (by assumption)
                  have he0NN : 0 ≤ f64ValRat e0 :=
                    (fcmpLeaf_ge_zero_iff he0F).mp (by assumption)
                  have he1F : f64IsFinite e1 = true :=
                    (f64IsFinite_iff_expMask e1).mpr (by assumption)
                  have he1NN : 0 ≤ f64ValRat e1 :=
                    (fcmpLeaf_ge_zero_iff he1F).mp (by assumption)
                  exact apply_outer_loop_wp hAddLo hAddHi hSubHi hMulLo hMulHi
                    rfl rfl hn1 hnM hbM hlL hsrcL hdstL hwSpec hlFin hsrcFin
                    he0F he0NN he1F he1NN hm hQ

/-! ## 4. Pure Helpers & Framing Lemmas for `bwen_sc_validate_and_copy_tail` -/

private theorem probNonnegVecOk_of_forall {pws : List (BitVec 64)} {p off : Nat}
    (h : ∀ j : Fin p,
      f64IsFinite (pws.getD (off + j.val) 0#64) = true ∧
      0 ≤ f64ValRat (pws.getD (off + j.val) 0#64)) :
    probNonnegVecOk pws p off = true := by
  unfold probNonnegVecOk
  exact List.all_eq_true.mpr fun j _ =>
    Bool.and_eq_true_iff.mpr ⟨(h j).1, decide_eq_true (h j).2⟩

private theorem probBoxOk_of_forall {pws : List (BitVec 64)} {p offLo offHi : Nat}
    (h : ∀ j : Fin p,
      ∃ loO hiO,
        decodeLoBound (pws.getD (offLo + j.val) 0#64) = some loO ∧
        decodeHiBound (pws.getD (offHi + j.val) 0#64) = some hiO ∧
        optBoundLe loO hiO = true) :
    probBoxOk pws p offLo offHi = true := by
  unfold probBoxOk
  refine List.all_eq_true.mpr fun j _ => ?_
  obtain ⟨loO, hiO, hl, hh, hob⟩ := h j
  rw [hl, hh]; exact hob

private theorem probGrpOk_zero (pws : List (BitVec 64)) {p offGp offGk offGw : Nat}
    (hp1 : 1 ≤ p) :
    probGrpOk pws p 0 offGp offGk offGw = true := by
  unfold probGrpOk probGPtrFn probGKindOpt
  have h00 : (0 == 0) = true := rfl
  have h10 : (1 == 0) = false := rfl
  simp only [h00, h10, ↓reduceIte, Bool.false_eq_true, decide_true, Bool.true_and, Bool.and_true]
  refine List.all_eq_true.mpr fun g _ => ?_
  have hg0 : g.val = 0 := by
    have hlt := g.isLt; simp only [h00, ↓reduceIte] at hlt; omega
  have hcs : (g.castSucc.val == 0) = true := by rw [Fin.val_castSucc, hg0]; rfl
  have hs : (g.succ.val == 0) = false := by rw [Fin.val_succ, hg0]; rfl
  simp only [hcs, hs, ↓reduceIte, Bool.false_eq_true, Option.isSome_some, Bool.and_true]
  exact decide_eq_true (by omega)

private theorem probGrpOk_pos {pws : List (BitVec 64)} {p ng offGp offGk offGw : Nat}
    (hng : 0 < ng)
    (h0 : getU32Word pws offGp 0 = 0)
    (hLast : getU32Word pws offGp ng = p)
    (hAll : ∀ g : Fin ng,
      getU32Word pws offGp g.val < getU32Word pws offGp (g.val + 1) ∧
      getU32Word pws offGk g.val ≤ 2 ∧
      f64IsFinite (pws.getD (offGw + g.val) 0#64) = true ∧
      0 ≤ f64ValRat (pws.getD (offGw + g.val) 0#64)) :
    probGrpOk pws p ng offGp offGk offGw = true := by
  have hne : (ng == 0) = false := beq_false_of_ne (by omega)
  unfold probGrpOk probGPtrFn probGKindOpt
  simp only [hne, Bool.false_eq_true, ↓reduceIte, h0, hLast, decide_true, Bool.true_and]
  refine List.all_eq_true.mpr fun g _ => ?_
  have hgLt : g.val < ng := by
    have h := g.isLt; simp only [hne, Bool.false_eq_true, ↓reduceIte] at h; exact h
  obtain ⟨hlt, hk2, hwf, hwnn⟩ := hAll ⟨g.val, hgLt⟩
  simp only [Fin.val_castSucc, Fin.val_succ, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hlt, decodeBlockKind_isSome_of_le_two hk2⟩, hwf, hwnn⟩

private theorem pws_len_of_valid {pws : List (BitVec 64)} {n p ng : Nat}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ bwenMaxDim) (hng : ng ≤ p)
    (hlen : pws.length * 8 = bwenProbBytesSize n p ng) :
    let offLp := 8 + n * p + n
    let offGp := offLp + 5 * p
    let wGp := bwenAlign8 ((ng + 1) * 4) / 8
    let wGk := bwenAlign8 (ng * 4) / 8
    (ng = 0 → pws.length = offGp) ∧
    (0 < ng → pws.length = offGp + wGp + wGk + ng) ∧
    offGp ≤ pws.length ∧
    pws.length * 8 < 2 ^ 60 := by
  have hsz := bwenProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hng
  have hlt := bwenProbBytesSize_lt_2_60 n p ng
  have hlen60 : pws.length * 8 < 2 ^ 60 := by omega
  rw [hsz] at hlen
  unfold bwenWireHdrBytes at hlen
  have ha1 := bwenAlign8_div8_mul8 ((ng + 1) * 4)
  have ha2 := bwenAlign8_div8_mul8 (ng * 4)
  dsimp only
  refine ⟨fun h0 => ?_, fun hpos => ?_, ?_, hlen60⟩
  · have hnot : ¬(ng > 0) := by omega
    simp only [hnot, ↓reduceIte] at hlen; omega
  · simp only [hpos, ↓reduceIte] at hlen; omega
  · by_cases hpos : ng > 0 <;> simp only [hpos, ↓reduceIte] at hlen <;> omega

private theorem tail_vecs_split (probPtr : BitVec 64) (pws : List (BitVec 64))
    (offLp p : Nat) (hfit : offLp + 5 * p ≤ pws.length) :
    array64 probPtr pws =
      (array64 probPtr (pws.take offLp) ⋆
        array64 (probPtr + BitVec.ofNat 64 (8 * offLp)) ((pws.drop offLp).take p) ⋆
        array64 (probPtr + BitVec.ofNat 64 (8 * (offLp + p)))
          ((pws.drop (offLp + p)).take p) ⋆
        array64 (probPtr + BitVec.ofNat 64 (8 * (offLp + 2 * p)))
          ((pws.drop (offLp + 2 * p)).take p) ⋆
        array64 (probPtr + BitVec.ofNat 64 (8 * (offLp + 3 * p)))
          ((pws.drop (offLp + 3 * p)).take p) ⋆
        array64 (probPtr + BitVec.ofNat 64 (8 * (offLp + 4 * p)))
          ((pws.drop (offLp + 4 * p)).take p) ⋆
        array64 (probPtr + BitVec.ofNat 64 (8 * (offLp + 5 * p)))
          (pws.drop (offLp + 5 * p))) := by
  have h6 := array64_split6 probPtr pws offLp p p p p (by omega)
  have h5 := array64_split_add probPtr (pws.drop (offLp + p + p + p + p))
    (offLp + p + p + p + p) p (by rw [List.length_drop]; omega)
  rw [List.drop_drop] at h5
  rw [h6, h5]
  have e5 : offLp + p + p + p + p + p = offLp + 5 * p := by omega
  have e4 : offLp + p + p + p + p = offLp + 4 * p := by omega
  have e3 : offLp + p + p + p = offLp + 3 * p := by omega
  have e2 : offLp + p + p = offLp + 2 * p := by omega
  rw [e5, e4, e3, e2]; fperm

private theorem tail_grp_split (probPtr : BitVec 64) (pws : List (BitVec 64))
    (offGp wGp wGk ng : Nat) (hfit : offGp + wGp + wGk + ng ≤ pws.length) :
    array64 probPtr pws =
      (array64 probPtr (pws.take offGp) ⋆
        array (t := i32) (probPtr + BitVec.ofNat 64 (8 * offGp))
          (unpackU64ToU32 ((pws.drop offGp).take wGp)) ⋆
        array (t := i32) (probPtr + BitVec.ofNat 64 (8 * (offGp + wGp)))
          (unpackU64ToU32 ((pws.drop (offGp + wGp)).take wGk)) ⋆
        array64 (probPtr + BitVec.ofNat 64 (8 * (offGp + wGp + wGk)))
          ((pws.drop (offGp + wGp + wGk)).take ng) ⋆
        array64 (probPtr + BitVec.ofNat 64 (8 * (offGp + wGp + wGk + ng)))
          (pws.drop (offGp + wGp + wGk + ng))) := by
  rw [array64_split5 probPtr pws offGp wGp wGk ng (by omega)]
  rw [array64_eq_array_i32_unpack (probPtr + BitVec.ofNat 64 (8 * offGp))
        ((pws.drop offGp).take wGp),
      array64_eq_array_i32_unpack (probPtr + BitVec.ofNat 64 (8 * (offGp + wGp)))
        ((pws.drop (offGp + wGp)).take wGk)]

private theorem getElem_drop_take_eq_getD (pws : List (BitVec 64)) (off len idx : Nat)
    (hidx : idx < len) (hfit : off + len ≤ pws.length) :
    ((pws.drop off).take len)[idx]'(by simp; omega) = pws.getD (off + idx) 0#64 := by
  rw [List.getElem_take, List.getElem_drop, getElem_eq_getD pws 0#64 (by omega) rfl]

private theorem take_set_succ_eq {ows pws : List (BitVec 64)} {k : Nat}
    (hlen : ows.length = pws.length) (hk : k < pws.length)
    (hprev : ows.take k = pws.take k) :
    (ows.set k (pws[k]'hk)).take (k + 1) = pws.take (k + 1) := by
  refine List.ext_getElem (by simp; omega) fun idx hi1 hi2 => ?_
  rw [List.getElem_take, List.getElem_take]
  by_cases hlt : idx < k
  · rw [List.getElem_set_ne (by omega)]
    have h1 := congrArg (fun l => l[idx]?) hprev
    rw [List.getElem?_take_of_lt hlt, List.getElem?_take_of_lt hlt,
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
    exact Option.some.inj h1
  · have heq : idx = k := by simp only [List.length_take, List.length_set] at hi1; omega
    subst heq; rw [List.getElem_set_self (by simp [hlen]; omega)]

private theorem take_set_ge_eq {ows : List (BitVec 64)} {m k : Nat} {v : BitVec 64}
    (hmk : m ≤ k) : (ows.set k v).take m = ows.take m := by
  refine List.ext_getElem (by simp) fun idx hi1 hi2 => ?_
  rw [List.getElem_take, List.getElem_take, List.getElem_set_ne (by simp at hi1; omega)]

private theorem drop_eq_of_forall_getD {ows pws : List (BitVec 64)} {off : Nat}
    (hlen : ows.length = pws.length)
    (hall : ∀ t : Nat, off ≤ t → t < pws.length → ows.getD t 0#64 = pws.getD t 0#64) :
    ows.drop off = pws.drop off := by
  refine List.ext_getElem (by simp [hlen]) fun idx hi1 hi2 => ?_
  rw [List.getElem_drop, List.getElem_drop]
  have ht : off + idx < pws.length := by simp at hi2; omega
  have h1 := hall (off + idx) (by omega) ht
  rwa [← getElem_eq_getD ows 0#64 (by omega) rfl,
    ← getElem_eq_getD pws 0#64 ht rfl] at h1

/-! ## 5. `bwen_sc_validate_and_copy_tail_wp` -/

private theorem tail_copy2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr outPtr plen offLpBV : BitVec 64}
    {pws ows1 : List (BitVec 64)} {R : Mem 64 → Prop} {m1 : Mem 64} {offLp : Nat}
    (hoffLpEq : offLpBV.toNat = 8 * offLp) (hplenEq : plen.toNat = pws.length * 8)
    (hplen60 : plen.toNat < 2 ^ 60) (h8Le : 8 ≤ offLp) (hoffLe : offLp ≤ pws.length)
    (howsL : ows1.length = pws.length) (hhdr : ows1.take 8 = pws.take 8)
    (hm1 : (array64 probPtr pws ⋆ array64 outPtr ows1 ⋆ R) m1)
    (hDone : ∀ (ows' : List (BitVec 64)) (m' : Mem 64),
      ows'.length = pws.length →
      (array64 probPtr pws ⋆ array64 outPtr ows' ⋆ R) m' →
      ows'.take 8 = pws.take 8 →
      ows'.drop offLp = pws.drop offLp →
      Q (true, ()) m') :
    wp Γ Q X (tailCopy2Sub probPtr outPtr plen offLpBV) m1 := by
  unfold tailCopy2Sub
  let Inv : BitVec 64 → Mem 64 → Prop := fun off ml =>
    ∃ owsCur : List (BitVec 64),
      owsCur.length = pws.length ∧
      (array64 probPtr pws ⋆ array64 outPtr owsCur ⋆ R) ml ∧
      off.toNat % 8 = 0 ∧
      offLp ≤ off.toNat / 8 ∧ off.toNat / 8 ≤ pws.length ∧
      owsCur.take 8 = pws.take 8 ∧
      ∀ t : Nat, offLp ≤ t → t < off.toNat / 8 → owsCur.getD t 0#64 = pws.getD t 0#64
  refine wp_loop_vars1 (fun off => pws.length - off.toNat / 8) Inv
    (fun _ off ml ih ⟨owsCur, howsCurL, hmL, hmod8, hgeOff, hleLen, htake8, hcopied⟩ => ?_)
    (fun _ hJ => by
      sym =>
        fsteps_nogrp
        tactic =>
          exact ⟨ows1, howsL, hm1, by rw [hoffLpEq]; omega, by rw [hoffLpEq]; omega,
            by rw [hoffLpEq]; omega, hhdr, fun _ h1 h2 => by rw [hoffLpEq] at h2; omega⟩)
  sym =>
    fstep; fstep
    · ftactic =>
        have hoffLt : off.toNat < plen.toNat := by assumption
        let k : Nat := off.toNat / 8
        have hkLt : k < pws.length := by dsimp only [k]; omega
        let kBV : BitVec 64 := BitVec.ofNat 64 k
        have hkBV : kBV.toNat = k := by
          dsimp only [kBV]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hoffEq : off = kBV * 8#64 := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_mul, hkBV, show (8#64 : BitVec 64).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by omega)]
          dsimp only [k]; omega
        rw [hoffEq]
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join0
              (fun m' => (array64 probPtr pws ⋆
                array64 outPtr (owsCur.set k (pws[k]'hkLt)) ⋆ R) m')
              (fun _ m' hm' => by
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have hoff8 : (kBV * 8#64 + 8).toNat = 8 * (k + 1) := by
                        rw [← hoffEq, BitVec.toNat_add,
                          show (8 : BitVec 64).toNat = 8 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                        dsimp only [k]; omega
                      rw [hoff8]; dsimp only [k]; omega
                  · tactic =>
                      have hoff8 : (kBV * 8#64 + 8).toNat = 8 * (k + 1) := by
                        rw [← hoffEq, BitVec.toNat_add,
                          show (8 : BitVec 64).toNat = 8 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                        dsimp only [k]; omega
                      refine ⟨owsCur.set k (pws[k]'hkLt), by simp [howsCurL], hm',
                        by rw [hoff8]; omega, by rw [hoff8]; dsimp only [k]; omega,
                        by rw [hoff8]; dsimp only [k]; omega, ?_, fun t ht1 ht2 => ?_⟩
                      · rw [take_set_ge_eq (by dsimp only [k]; omega)]; exact htake8
                      · rw [hoff8] at ht2
                        by_cases htk : t = k
                        · subst htk
                          rw [List.getD_eq_getElem?_getD,
                            List.getElem?_set_self (by omega),
                            getElem_eq_getD pws 0#64 hkLt rfl]; rfl
                        · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                            List.getElem?_set_ne (by omega)]
                          exact hcopied t ht1 (by omega))
              (fun _ hJ => by
                sym =>
                  fsteps_nogrp
                  tactic => framecalc)
    · ftactic =>
        have hoffGe : plen.toNat ≤ off.toNat := Nat.le_of_not_lt (by assumption)
        have hkEq : off.toNat / 8 = pws.length := by omega
        sym =>
          fsteps_nogrp
          tactic =>
            exact hDone owsCur ml howsCurL hmL htake8
              (drop_eq_of_forall_getD howsCurL fun t ht1 ht2 => hcopied t ht1 (by omega))

private theorem tail_copy_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr outPtr plen offLpBV : BitVec 64}
    {pws ows : List (BitVec 64)} {R : Mem 64 → Prop} {mem : Mem 64} {offLp : Nat}
    (hoffLpEq : offLpBV.toNat = 8 * offLp) (hplenEq : plen.toNat = pws.length * 8)
    (hplen60 : plen.toNat < 2 ^ 60) (h8Le : 8 ≤ offLp) (hoffLe : offLp ≤ pws.length)
    (howsL : ows.length = pws.length)
    (hm : (array64 probPtr pws ⋆ array64 outPtr ows ⋆ R) mem)
    (hDone : ∀ (ows' : List (BitVec 64)) (m' : Mem 64),
      ows'.length = pws.length →
      (array64 probPtr pws ⋆ array64 outPtr ows' ⋆ R) m' →
      ows'.take 8 = pws.take 8 →
      ows'.drop offLp = pws.drop offLp →
      Q (true, ()) m') :
    wp Γ Q X (tailCopySub probPtr outPtr plen offLpBV) mem := by
  unfold tailCopySub
  let Inv : BitVec 64 → Mem 64 → Prop := fun hw ml =>
    ∃ owsCur : List (BitVec 64),
      owsCur.length = pws.length ∧
      (array64 probPtr pws ⋆ array64 outPtr owsCur ⋆ R) ml ∧
      hw.toNat ≤ 8 ∧ owsCur.take hw.toNat = pws.take hw.toNat
  refine wp_loop_vars1 (fun hw => 8 - hw.toNat) Inv
    (fun _ hw ml ih ⟨owsCur, howsCurL, hmL, hhwLe, htake⟩ => ?_)
    (fun _ hJ => by
      sym =>
        fsteps_nogrp
        tactic => exact ⟨ows, howsL, hm, Nat.zero_le _, rfl⟩)
  sym =>
    fstep; fstep
    · ftactic =>
        have hhwLt : hw.toNat < 8 := by assumption
        have hhwP : hw.toNat < pws.length := by omega
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join0
              (fun m' => (array64 probPtr pws ⋆
                array64 outPtr (owsCur.set hw.toNat (pws[hw.toNat]'hhwP)) ⋆ R) m')
              (fun _ m' hm' => by
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have hw1 := bv64_add1_toNat hw (by omega)
                      rw [hw1]; omega
                  · tactic =>
                      have hw1 := bv64_add1_toNat hw (by omega)
                      refine ⟨owsCur.set hw.toNat (pws[hw.toNat]'hhwP),
                        by simp [howsCurL], hm', by rw [hw1]; omega, ?_⟩
                      rw [hw1]
                      exact take_set_succ_eq howsCurL hhwP htake)
              (fun _ hJ => by
                sym =>
                  fsteps_nogrp
                  tactic => framecalc)
    · ftactic =>
        have hhwEq : hw.toNat = 8 := by
          have hnot : ¬(hw.toNat < (8 : BitVec 64).toNat) := by assumption
          change ¬(hw.toNat < 8) at hnot; omega
        rw [hhwEq] at htake
        exact tail_copy2_wp hoffLpEq hplenEq hplen60 h8Le hoffLe howsCurL htake hmL hDone

private theorem tail_grp_core_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {p ng : BitVec 64} {Js : Tup Cont [[]]} {pGp pGk pGw pGp0 : BitVec 64}
    {gpWs gkWs : List (BitVec 32)} {gwWs : List (BitVec 64)}
    {Rsh : Mem 64 → Prop} {mem : Mem 64}
    (hpM : p.toNat ≤ bwenMaxDim) (hngPos : 0 < ng.toNat) (hngLe : ng.toNat ≤ p.toNat)
    (hpGp0 : pGp0 = pGp)
    (hgpL : ng.toNat + 1 ≤ gpWs.length) (hgkL : ng.toNat ≤ gkWs.length)
    (hgwL : gwWs.length = ng.toNat)
    (hm : (array (t := i32) pGp gpWs ⋆ array (t := i32) pGk gkWs ⋆
      array64 pGw gwWs ⋆ Rsh) mem)
    (hFalse : Q (false, ()) mem)
    (hOk :
      (gpWs.getD 0 0#32).toNat = 0 →
      (gpWs.getD ng.toNat 0#32).toNat = p.toNat →
      (∀ k : Fin ng.toNat,
        (gpWs.getD k.val 0#32).toNat < (gpWs.getD (k.val + 1) 0#32).toNat ∧
        (gkWs.getD k.val 0#32).toNat ≤ 2 ∧
        f64IsFinite (gwWs.getD k.val 0#64) = true ∧
        0 ≤ f64ValRat (gwWs.getD k.val 0#64)) →
      Js.1 () mem) :
    wp Γ Q X (tailGrpCoreSub p ng Js pGp pGk pGw pGp0) mem := by
  unfold tailGrpCoreSub
  rw [hpGp0]
  have hpM' : p.toNat ≤ 1048576 := hpM
  have hgp0 : 0 < gpWs.length := by omega
  have hm0 : (cell (t := i32) pGp (gpWs[0]'hgp0) ⋆
      (array (t := i32) (pGp + 4#64) (gpWs.drop 1) ⋆ array (t := i32) pGk gkWs ⋆
        array64 pGw gwWs ⋆ Rsh)) mem := by
    have h1 := array_i32_split_at pGp gpWs 1 hgp0
    have htk : gpWs.take 1 = [gpWs[0]'hgp0] := by
      cases gpWs with
      | nil => cases hgp0
      | cons _ _ => rfl
    rw [htk] at h1
    change array (t := i32) pGp gpWs =
      ((cell (t := i32) pGp (gpWs[0]'hgp0) ⋆ emp) ⋆
        array (t := i32) (pGp + 4#64) (gpWs.drop 1)) at h1
    rw [sep_emp] at h1
    have hm' := hm
    rw [h1] at hm'
    exact sep_cast hm' (by fperm)
  sym =>
    fsteps_nogrp
    ftactic =>
      clear hm0
      have hg0Eq : (gpWs.getD 0 0#32).toNat = 0 := by
        have h0 : BitVec.setWidth 64 (gpWs[0]'hgp0) = 0#64 := by assumption
        have h0n := congrArg BitVec.toNat h0
        rwa [setWidth64_toNat_32, getElem_eq_getD gpWs 0#32 hgp0 rfl] at h0n
      refine wp_loop_inv_same (ts := [i64])
        (fun (g, ()) => g.toNat ≤ ng.toNat ∧
          ∀ k : Fin ng.toNat, k.val < g.toNat →
            (gpWs.getD k.val 0#32).toNat < (gpWs.getD (k.val + 1) 0#32).toNat ∧
            (gkWs.getD k.val 0#32).toNat ≤ 2 ∧
            f64IsFinite (gwWs.getD k.val 0#64) = true ∧
            0 ≤ f64ValRat (gwWs.getD k.val 0#64))
        (fun (g, ()) => ng.toNat - g.toNat)
        (fun _ _ => by
          sym => fsteps_nogrp; tactic => exact ⟨Nat.zero_le _, fun _ h => by simp at h⟩)
        (fun _ (g, ()) ⟨hgLe, hgInv⟩ ih => ?_)
      sym =>
        fstep; fstep
        · ftactic =>
            have hgLt : g.toNat < ng.toNat := by assumption
            sym =>
              fsteps_nogrp
              all_goals ftactic => try exact hFalse
              · tactic =>
                  have hg1 := bv64_add1_toNat g (by omega)
                  rw [hg1]; omega
              · tactic =>
                  have hg1 := bv64_add1_toNat g (by omega)
                  refine ⟨by rw [hg1]; omega, fun k hk => ?_⟩
                  rw [hg1] at hk
                  by_cases hkg : k.val = g.toNat
                  · have h0 := getElem_eq_getD gpWs 0#32 (i := g.toNat) (j := k.val)
                      (by omega) hkg.symm
                    have h1 := getElem_eq_getD gpWs 0#32 (i := g.toNat + 1) (j := k.val + 1)
                      (by omega) (by omega)
                    have hkW := getElem_eq_getD gkWs 0#32 (i := g.toNat) (j := k.val)
                      (by omega) hkg.symm
                    have hwW := getElem_eq_getD gwWs 0#64 (i := g.toNat) (j := k.val)
                      (by omega) hkg.symm
                    have hltG : (gpWs.getD k.val 0#32).toNat <
                        (gpWs.getD (k.val + 1) 0#32).toNat := by
                      have hlt : (BitVec.setWidth 64 (gpWs[g.toNat]'(by omega))).toNat <
                          (BitVec.setWidth 64 (gpWs[g.toNat + 1]'(by omega))).toNat := by assumption
                      rwa [setWidth64_toNat_32, setWidth64_toNat_32, h0, h1] at hlt
                    have hkd2 : (gkWs.getD k.val 0#32).toNat ≤ 2 := by
                      rw [← hkW]; assumption
                    have hwf : f64IsFinite (gwWs.getD k.val 0#64) = true := by
                      rw [← hwW]; exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                    have hwnn : 0 ≤ f64ValRat (gwWs.getD k.val 0#64) :=
                      (fcmpLeaf_ge_zero_iff hwf).mp (by rw [← hwW]; assumption)
                    exact ⟨hltG, hkd2, hwf, hwnn⟩
                  · exact hgInv k (by omega)
        · ftactic =>
            have hgEq : g.toNat = ng.toNat := by
              have hge : ng.toNat ≤ g.toNat := Nat.le_of_not_lt (by assumption)
              omega
            sym =>
              fsteps_nogrp
              all_goals ftactic => try exact hFalse
              tactic =>
                have hgLast : (gpWs.getD ng.toNat 0#32).toNat = p.toNat := by
                  have hL : BitVec.setWidth 64 (gpWs[ng.toNat]'(by omega)) = p := by assumption
                  have hLn := congrArg BitVec.toNat hL
                  rwa [setWidth64_toNat_32, getElem_eq_getD gpWs 0#32 (by omega) rfl] at hLn
                exact hOk hg0Eq hgLast fun k => hgInv k (by omega)

private theorem tail_grp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr outPtr p ng plen offLpBV : BitVec 64}
    {pws ows : List (BitVec 64)} {R : Mem 64 → Prop} {mem : Mem 64} {offLp : Nat}
    (hp1 : 1 ≤ p.toNat) (hpM : p.toNat ≤ bwenMaxDim) (hngLe : ng.toNat ≤ p.toNat)
    (hoffLpEq : offLpBV.toNat = 8 * offLp) (hplenEq : plen.toNat = pws.length * 8)
    (hplen60 : plen.toNat < 2 ^ 60) (h8Le : 8 ≤ offLp)
    (hLenZero : ng.toNat = 0 → pws.length = offLp + 5 * p.toNat)
    (hLenPos : 0 < ng.toNat →
      pws.length = offLp + 5 * p.toNat + bwenAlign8 ((ng.toNat + 1) * 4) / 8 +
        bwenAlign8 (ng.toNat * 4) / 8 + ng.toNat)
    (howsL : ows.length = pws.length)
    (hm : (array64 probPtr pws ⋆ array64 outPtr ows ⋆ R) mem)
    (hFalse : Q (false, ()) mem)
    (hDone : ∀ (ows' : List (BitVec 64)) (m' : Mem 64),
      let offGp := offLp + 5 * p.toNat
      let offGk := offGp + bwenAlign8 ((ng.toNat + 1) * 4) / 8
      let offGw := offGk + bwenAlign8 (ng.toNat * 4) / 8
      ows'.length = pws.length →
      (array64 probPtr pws ⋆ array64 outPtr ows' ⋆ R) m' →
      probGrpOk pws p.toNat ng.toNat offGp offGk offGw = true →
      ows'.take 8 = pws.take 8 →
      ows'.drop offLp = pws.drop offLp →
      Q (true, ()) m') :
    wp Γ Q X (tailGrpSub probPtr outPtr p ng plen offLpBV) mem := by
  unfold tailGrpSub
  let offGp := offLp + 5 * p.toNat
  let wGp := bwenAlign8 ((ng.toNat + 1) * 4) / 8
  let wGk := bwenAlign8 (ng.toNat * 4) / 8
  let offGk := offGp + wGp
  let offGw := offGk + wGk
  have hoffLe : offLp ≤ pws.length := by
    by_cases h0 : ng.toNat = 0
    · have := hLenZero h0; omega
    · have := hLenPos (by omega); omega
  refine wp_join0_same (probGrpOk pws p.toNat ng.toNat offGp offGk offGw = true)
    (fun _ hGrpOk =>
      tail_copy_wp hoffLpEq hplenEq hplen60 h8Le hoffLe howsL hm
        (fun ows' m' hl hm' ht hd => hDone ows' m' hl hm' hGrpOk ht hd))
    (fun J hJ => ?_)
  sym =>
    fstep; fstep
    · ftactic =>
        have hngPos : 0 < ng.toNat := by assumption
        have hpLen := hLenPos hngPos
        have hpM' : p.toNat ≤ 1048576 := hpM
        have hng1 : (ng + (1 : BitVec 64)).toNat = ng.toNat + 1 := bv64_add1_toNat ng (by omega)
        have hng1_4 : ((ng + (1 : BitVec 64)) * 4).toNat = (ng.toNat + 1) * 4 := by
          rw [BitVec.toNat_mul, hng1, show (4 : BitVec 64).toNat = 4 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hng_4 : (ng * (4 : BitVec 64)).toNat = ng.toNat * 4 := by
          rw [BitVec.toNat_mul, show (4 : BitVec 64).toNat = 4 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have haGp : (((ng + (1 : BitVec 64)) * 4 + 7) &&& ~~~(7 : BitVec 64)).toNat = 8 * wGp := by
          have h1 := bwenAlign8_bv_eq ((ng + (1 : BitVec 64)) * 4) (by rw [hng1_4]; omega)
          rw [hng1_4] at h1
          have h2 := bwenAlign8_div8_mul8 ((ng.toNat + 1) * 4)
          rw [Nat.mul_comm] at h2; dsimp only [wGp]; exact h1.trans h2.symm
        have haGk : ((ng * (4 : BitVec 64) + 7) &&& ~~~(7 : BitVec 64)).toNat = 8 * wGk := by
          have h1 := bwenAlign8_bv_eq (ng * (4 : BitVec 64)) (by rw [hng_4]; omega)
          rw [hng_4] at h1
          have h2 := bwenAlign8_div8_mul8 (ng.toNat * 4)
          rw [Nat.mul_comm] at h2; dsimp only [wGk]; exact h1.trans h2.symm
        have h5p : ((5 : BitVec 64) * p).toNat = 5 * p.toNat := by
          rw [BitVec.toNat_mul, show (5 : BitVec 64).toNat = 5 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have h5p8 : ((5 : BitVec 64) * p * 8).toNat = 5 * p.toNat * 8 := by
          rw [BitVec.toNat_mul, h5p, show (8 : BitVec 64).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hoffGpBV : offLpBV + 5 * p * 8 = BitVec.ofNat 64 (8 * offGp) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, hoffLpEq, h5p8, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          dsimp only [offGp]; omega
        have hoffGkBV : (offLpBV + 5 * p * 8) +
            (((ng + 1) * 4 + 7) &&& ~~~(7 : BitVec 64)) = BitVec.ofNat 64 (8 * offGk) := by
          rw [hoffGpBV]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, haGp,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]
          dsimp only [offGk]; omega
        have hoffGwBV : ((offLpBV + 5 * p * 8) +
            (((ng + 1) * 4 + 7) &&& ~~~(7 : BitVec 64))) +
            ((ng * 4 + 7) &&& ~~~(7 : BitVec 64)) = BitVec.ofNat 64 (8 * offGw) := by
          rw [hoffGkBV]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, haGk,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]
          dsimp only [offGw]; omega
        have hSplit := tail_grp_split probPtr pws offGp wGp wGk ng.toNat (by omega)
        have hgpBound : ng.toNat + 1 ≤ 2 * wGp := by
          have h1 := bwenAlign8_div8_mul8 ((ng.toNat + 1) * 4)
          dsimp only [wGp, bwenAlign8] at h1 ⊢; omega
        have hgkBound : ng.toNat ≤ 2 * wGk := by
          have h1 := bwenAlign8_div8_mul8 (ng.toNat * 4)
          dsimp only [wGk, bwenAlign8] at h1 ⊢; omega
        have hgpL : (unpackU64ToU32 ((pws.drop offGp).take wGp)).length = 2 * wGp := by
          rw [unpackU64ToU32_length, List.length_take, List.length_drop]; omega
        have hgkL : (unpackU64ToU32 ((pws.drop offGk).take wGk)).length = 2 * wGk := by
          rw [unpackU64ToU32_length, List.length_take, List.length_drop]; omega
        have hgwL : ((pws.drop offGw).take ng.toNat).length = ng.toNat := by
          rw [List.length_take, List.length_drop]; omega
        let pGp := probPtr + (offLpBV + 5 * p * 8)
        let pGk := probPtr + (offLpBV + 5 * p * 8 +
          (((ng + 1) * 4 + 7) &&& ~~~(7 : BitVec 64)))
        let pGw := probPtr + (offLpBV + 5 * p * 8 +
          (((ng + 1) * 4 + 7) &&& ~~~(7 : BitVec 64)) +
          ((ng * 4 + 7) &&& ~~~(7 : BitVec 64)))
        have hmGrp : (array (t := i32) pGp (unpackU64ToU32 ((pws.drop offGp).take wGp)) ⋆
            array (t := i32) pGk (unpackU64ToU32 ((pws.drop offGk).take wGk)) ⋆
            array64 pGw ((pws.drop offGw).take ng.toNat) ⋆
            (array64 probPtr (pws.take offGp) ⋆
              array64 (probPtr + BitVec.ofNat 64 (8 * (offGw + ng.toNat)))
                (pws.drop (offGw + ng.toNat)) ⋆
              array64 outPtr ows ⋆ R)) mem := by
          dsimp only [pGp, pGk, pGw]
          rw [hoffGwBV, hoffGkBV, hoffGpBV]
          rw [hSplit] at hm; exact sep_cast hm (by fperm)
        have hCore := tail_grp_core_wp (Γ := Γ) (X := X) (Js := (J, ()))
          (pGp0 := pGp + (0 : BitVec 64) * 4)
          hpM hngPos hngLe (by simp [pGp]) (by omega) (by omega) hgwL hmGrp hFalse
          (fun hg0 hgLast hgAll => hJ (probGrpOk_pos hngPos
            (by rw [← unpackU64ToU32_getD_eq_getU32Word pws offGp wGp 0 (by omega) (by omega)]
                exact hg0)
            (by rw [← unpackU64ToU32_getD_eq_getU32Word pws offGp wGp ng.toNat
                  (by omega) (by omega)]
                exact hgLast)
            fun k => by
              obtain ⟨hlt, hk2, hwf, hwnn⟩ := hgAll k
              have hgwEq : ((pws.drop offGw).take ng.toNat).getD k.val 0#64 =
                  pws.getD (offGw + k.val) 0#64 := by
                rw [← getElem_eq_getD _ 0#64 (by omega) rfl]
                exact getElem_drop_take_eq_getD pws offGw ng.toNat k.val k.isLt (by omega)
              rw [hgwEq] at hwf hwnn
              refine ⟨?_, ?_, hwf, hwnn⟩
              · rw [← unpackU64ToU32_getD_eq_getU32Word pws offGp wGp k.val (by omega) (by omega),
                  ← unpackU64ToU32_getD_eq_getU32Word pws offGp wGp (k.val + 1)
                    (by omega) (by omega)]
                exact hlt
              · rw [← unpackU64ToU32_getD_eq_getU32Word pws offGk wGk k.val (by omega) (by omega)]
                exact hk2))
        clear hm hmGrp hSplit
        sym =>
          fsteps_nogrp
          tactic => exact hCore
    · fsteps_nogrp
      tactic =>
        have hnot : ¬((0 : BitVec 64).toNat < ng.toNat) := by assumption
        rw [bv64_toNat_zero] at hnot
        have hng0 : ng.toNat = 0 := by omega
        rw [hng0]
        exact probGrpOk_zero pws hp1

private theorem tail_loop1_core_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr outPtr p ng plen offLpBV pLp pLn pRho pLo pHi : BitVec 64}
    {lpWs lnWs rhoWs loWs hiWs : List (BitVec 64)}
    {Rsh : Mem 64 → Prop} {mem : Mem 64}
    (hpM : p.toNat ≤ bwenMaxDim)
    (hlpL : lpWs.length = p.toNat) (hlnL : lnWs.length = p.toNat)
    (hrhoL : rhoWs.length = p.toNat) (hloL : loWs.length = p.toNat)
    (hhiL : hiWs.length = p.toNat)
    (hm : (array64 pLp lpWs ⋆ array64 pLn lnWs ⋆ array64 pRho rhoWs ⋆
      array64 pLo loWs ⋆ array64 pHi hiWs ⋆ Rsh) mem)
    (hFalse : Q (false, ()) mem)
    (hAfter :
      (∀ k : Fin p.toNat,
        f64IsFinite (lpWs.getD k.val 0#64) = true ∧
        0 ≤ f64ValRat (lpWs.getD k.val 0#64) ∧
        f64IsFinite (lnWs.getD k.val 0#64) = true ∧
        0 ≤ f64ValRat (lnWs.getD k.val 0#64) ∧
        f64IsFinite (rhoWs.getD k.val 0#64) = true ∧
        0 ≤ f64ValRat (rhoWs.getD k.val 0#64) ∧
        ∃ loO hiO,
          decodeLoBound (loWs.getD k.val 0#64) = some loO ∧
          decodeHiBound (hiWs.getD k.val 0#64) = some hiO ∧
          optBoundLe loO hiO = true) →
      wp Γ Q X (tailGrpSub probPtr outPtr p ng plen offLpBV) mem) :
    wp Γ Q X
      (tailLoop1CoreSub probPtr outPtr p ng plen offLpBV pLp pLn pRho pLo pHi) mem := by
  unfold tailLoop1CoreSub
  have hpM' : p.toNat ≤ 1048576 := hpM
  refine wp_loop_inv_same (ts := [i64])
    (fun (j, ()) => j.toNat ≤ p.toNat ∧
      ∀ k : Fin p.toNat, k.val < j.toNat →
        f64IsFinite (lpWs.getD k.val 0#64) = true ∧
        0 ≤ f64ValRat (lpWs.getD k.val 0#64) ∧
        f64IsFinite (lnWs.getD k.val 0#64) = true ∧
        0 ≤ f64ValRat (lnWs.getD k.val 0#64) ∧
        f64IsFinite (rhoWs.getD k.val 0#64) = true ∧
        0 ≤ f64ValRat (rhoWs.getD k.val 0#64) ∧
        ∃ loO hiO,
          decodeLoBound (loWs.getD k.val 0#64) = some loO ∧
          decodeHiBound (hiWs.getD k.val 0#64) = some hiO ∧
          optBoundLe loO hiO = true)
    (fun (j, ()) => p.toNat - j.toNat)
    (fun _ _ => by
      sym => fsteps_nogrp; tactic => exact ⟨Nat.zero_le _, fun _ h => by simp at h⟩)
    (fun _ (j, ()) ⟨hjLe, hjInv⟩ ih => ?_)
  sym =>
    fstep; fstep
    · ftactic =>
        have hjLt : j.toNat < p.toNat := by assumption
        sym =>
          fsteps_nogrp
          all_goals ftactic => try exact hFalse
          · tactic =>
              have hj1 := bv64_add1_toNat j (by omega)
              rw [hj1]; omega
          · tactic =>
              have hj1 := bv64_add1_toNat j (by omega)
              refine ⟨by rw [hj1]; omega, fun k hk => ?_⟩
              rw [hj1] at hk
              by_cases hkj : k.val = j.toNat
              · have hlpE := getElem_eq_getD lpWs 0#64 (i := j.toNat) (j := k.val)
                  (by omega) hkj.symm
                have hlnE := getElem_eq_getD lnWs 0#64 (i := j.toNat) (j := k.val)
                  (by omega) hkj.symm
                have hrhoE := getElem_eq_getD rhoWs 0#64 (i := j.toNat) (j := k.val)
                  (by omega) hkj.symm
                have hloE := getElem_eq_getD loWs 0#64 (i := j.toNat) (j := k.val)
                  (by omega) hkj.symm
                have hhiE := getElem_eq_getD hiWs 0#64 (i := j.toNat) (j := k.val)
                  (by omega) hkj.symm
                have hlpF : f64IsFinite (lpWs.getD k.val 0#64) = true := by
                  rw [← hlpE]; exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                have hlpN : 0 ≤ f64ValRat (lpWs.getD k.val 0#64) :=
                  (fcmpLeaf_ge_zero_iff hlpF).mp (by rw [← hlpE]; assumption)
                have hlnF : f64IsFinite (lnWs.getD k.val 0#64) = true := by
                  rw [← hlnE]; exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                have hlnN : 0 ≤ f64ValRat (lnWs.getD k.val 0#64) :=
                  (fcmpLeaf_ge_zero_iff hlnF).mp (by rw [← hlnE]; assumption)
                have hrhoF : f64IsFinite (rhoWs.getD k.val 0#64) = true := by
                  rw [← hrhoE]; exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                have hrhoN : 0 ≤ f64ValRat (rhoWs.getD k.val 0#64) :=
                  (fcmpLeaf_ge_zero_iff hrhoF).mp (by rw [← hrhoE]; assumption)
                have hbox : ∃ loO hiO,
                    decodeLoBound (loWs.getD k.val 0#64) = some loO ∧
                    decodeHiBound (hiWs.getD k.val 0#64) = some hiO ∧
                    optBoundLe loO hiO = true := by
                  rw [← hloE, ← hhiE]
                  exact lo_hi_decoded_of_checks (by assumption) (by assumption)
                    (by assumption) (by assumption) (by assumption)
                exact ⟨hlpF, hlpN, hlnF, hlnN, hrhoF, hrhoN, hbox⟩
              · exact hjInv k (by omega)
    · ftactic =>
        have hjEq : j.toNat = p.toNat := by
          have hge : p.toNat ≤ j.toNat := Nat.le_of_not_lt (by assumption)
          omega
        exact hAfter fun k => hjInv k (by omega)

private theorem tail_loop1_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr outPtr n p ng plen : BitVec 64}
    {pws ows : List (BitVec 64)} {R : Mem 64 → Prop} {mem : Mem 64}
    (hn1 : 1 ≤ n.toNat) (hnM : n.toNat ≤ bwenMaxDim)
    (hp1 : 1 ≤ p.toNat) (hpM : p.toNat ≤ bwenMaxDim) (hngLe : ng.toNat ≤ p.toNat)
    (hplenSz : plen.toNat = bwenProbBytesSize n.toNat p.toNat ng.toNat)
    (hpLen8 : pws.length * 8 = plen.toNat) (howsL : ows.length = pws.length)
    (hm : (array64 probPtr pws ⋆ array64 outPtr ows ⋆ R) mem)
    (hQ : ∀ (ok : Bool) (ows' : List (BitVec 64)) (m' : Mem 64),
      ows'.length = pws.length →
      (array64 probPtr pws ⋆ array64 outPtr ows' ⋆ R) m' →
      (ok = true →
        let offLp := 8 + n.toNat * p.toNat + n.toNat
        let offLn := offLp + p.toNat
        let offRho := offLn + p.toNat
        let offLo := offRho + p.toNat
        let offHi := offLo + p.toNat
        let offGp := offHi + p.toNat
        let offGk := offGp + bwenAlign8 ((ng.toNat + 1) * 4) / 8
        let offGw := offGk + bwenAlign8 (ng.toNat * 4) / 8
        probNonnegVecOk pws p.toNat offLp = true ∧
        probNonnegVecOk pws p.toNat offLn = true ∧
        probNonnegVecOk pws p.toNat offRho = true ∧
        probBoxOk pws p.toNat offLo offHi = true ∧
        probGrpOk pws p.toNat ng.toNat offGp offGk offGw = true ∧
        ows'.take 8 = pws.take 8 ∧
        ows'.drop offLp = pws.drop offLp) →
      Q (ok, ()) m') :
    wp Γ Q X (tailLoop1Sub probPtr outPtr n p ng plen) mem := by
  unfold tailLoop1Sub
  let offLp := 8 + n.toNat * p.toNat + n.toNat
  let offLn := offLp + p.toNat
  let offRho := offLn + p.toNat
  let offLo := offRho + p.toNat
  let offHi := offLo + p.toNat
  let offGp := offHi + p.toNat
  obtain ⟨hLenZero, hLenPos, hGpLe, hlen60⟩ :=
    pws_len_of_valid hn1 hnM hp1 hpM hngLe (hpLen8.trans hplenSz)
  have hFalse : Q (false, ()) mem := hQ false ows mem howsL hm (fun h => nomatch h)
  have hnp : n.toNat * p.toNat ≤ 1048576 * 1048576 := Nat.mul_le_mul hnM hpM
  have hnM' : n.toNat ≤ 1048576 := hnM
  have hpM' : p.toNat ≤ 1048576 := hpM
  have hoffLpBV : ((64 : BitVec 64) + n * p * 8 + n * 8).toNat = 8 * offLp := by
    have hnpB : (n * p).toNat = n.toNat * p.toNat := by
      rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
    have hnp8 : (n * p * (8 : BitVec 64)).toNat = n.toNat * p.toNat * 8 := by
      rw [BitVec.toNat_mul, hnpB, show (8 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hn8 : (n * (8 : BitVec 64)).toNat = n.toNat * 8 := by
      rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have h64np : ((64 : BitVec 64) + n * p * 8).toNat = 64 + n.toNat * p.toNat * 8 := by
      rw [BitVec.toNat_add, show (64 : BitVec 64).toNat = 64 from rfl, hnp8,
        Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, h64np, hn8, Nat.mod_eq_of_lt (by omega)]
    dsimp only [offLp]; omega
  have hSplit := tail_vecs_split probPtr pws offLp p.toNat (by omega)
  have h8 : (8 : BitVec 64).toNat = 8 := rfl
  have hp8 : (p * (8 : BitVec 64)).toNat = p.toNat * 8 := by
    rw [BitVec.toNat_mul, h8, Nat.mod_eq_of_lt (by omega)]
  have h2p8 : ((2 : BitVec 64) * p * 8).toNat = 2 * p.toNat * 8 := by
    have h2p : ((2 : BitVec 64) * p).toNat = 2 * p.toNat := by
      rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_mul, h2p, h8, Nat.mod_eq_of_lt (by omega)]
  have h3p8 : ((3 : BitVec 64) * p * 8).toNat = 3 * p.toNat * 8 := by
    have h3p : ((3 : BitVec 64) * p).toNat = 3 * p.toNat := by
      rw [BitVec.toNat_mul, show (3 : BitVec 64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_mul, h3p, h8, Nat.mod_eq_of_lt (by omega)]
  have h4p8 : ((4 : BitVec 64) * p * 8).toNat = 4 * p.toNat * 8 := by
    have h4p : ((4 : BitVec 64) * p).toNat = 4 * p.toNat := by
      rw [BitVec.toNat_mul, show (4 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_mul, h4p, h8, Nat.mod_eq_of_lt (by omega)]
  have ha0 : (64 : BitVec 64) + n * p * 8 + n * 8 = BitVec.ofNat 64 (8 * offLp) := by
    apply BitVec.eq_of_toNat_eq; rw [hoffLpBV, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ha1 : probPtr + ((64 : BitVec 64) + n * p * 8 + n * 8) + p * 8 =
      probPtr + BitVec.ofNat 64 (8 * (offLp + p.toNat)) := by
    rw [ha0, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hp8, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have ha2 : probPtr + ((64 : BitVec 64) + n * p * 8 + n * 8) + 2 * p * 8 =
      probPtr + BitVec.ofNat 64 (8 * (offLp + 2 * p.toNat)) := by
    rw [ha0, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, h2p8, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have ha3 : probPtr + ((64 : BitVec 64) + n * p * 8 + n * 8) + 3 * p * 8 =
      probPtr + BitVec.ofNat 64 (8 * (offLp + 3 * p.toNat)) := by
    rw [ha0, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, h3p8, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have ha4 : probPtr + ((64 : BitVec 64) + n * p * 8 + n * 8) + 4 * p * 8 =
      probPtr + BitVec.ofNat 64 (8 * (offLp + 4 * p.toNat)) := by
    rw [ha0, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, h4p8, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have hlpL : ((pws.drop offLp).take p.toNat).length = p.toNat := by
    rw [List.length_take, List.length_drop]; omega
  have hlnL : ((pws.drop offLn).take p.toNat).length = p.toNat := by
    rw [List.length_take, List.length_drop]; omega
  have hrhoL : ((pws.drop offRho).take p.toNat).length = p.toNat := by
    rw [List.length_take, List.length_drop]; omega
  have hloL : ((pws.drop offLo).take p.toNat).length = p.toNat := by
    rw [List.length_take, List.length_drop]; omega
  have hhiL : ((pws.drop offHi).take p.toNat).length = p.toNat := by
    rw [List.length_take, List.length_drop]; omega
  have hmVecs : (array64 (probPtr + ((64 : BitVec 64) + n * p * 8 + n * 8))
        ((pws.drop offLp).take p.toNat) ⋆
      array64 (probPtr + ((64 : BitVec 64) + n * p * 8 + n * 8) + p * 8)
        ((pws.drop offLn).take p.toNat) ⋆
      array64 (probPtr + ((64 : BitVec 64) + n * p * 8 + n * 8) + 2 * p * 8)
        ((pws.drop offRho).take p.toNat) ⋆
      array64 (probPtr + ((64 : BitVec 64) + n * p * 8 + n * 8) + 3 * p * 8)
        ((pws.drop offLo).take p.toNat) ⋆
      array64 (probPtr + ((64 : BitVec 64) + n * p * 8 + n * 8) + 4 * p * 8)
        ((pws.drop offHi).take p.toNat) ⋆
      (array64 probPtr (pws.take offLp) ⋆
        array64 (probPtr + BitVec.ofNat 64 (8 * (offLp + 5 * p.toNat)))
          (pws.drop (offLp + 5 * p.toNat)) ⋆
        array64 outPtr ows ⋆ R)) mem := by
    rw [ha4, ha3, ha2, ha1, ha0]
    have h0 := hm
    rw [hSplit] at h0
    have e2 : offLp + 2 * p.toNat = offRho := by dsimp only [offRho, offLn]; omega
    have e3 : offLp + 3 * p.toNat = offLo := by dsimp only [offLo, offRho, offLn]; omega
    have e4 : offLp + 4 * p.toNat = offHi := by dsimp only [offHi, offLo, offRho, offLn]; omega
    rw [← e2, ← e3, ← e4]
    exact sep_cast h0 (by fperm)
  have hCore := tail_loop1_core_wp (Γ := Γ) (X := X)
    hpM hlpL hlnL hrhoL hloL hhiL hmVecs hFalse fun hAll => by
    have hSlice : ∀ (off : Nat) (k : Fin p.toNat), off + p.toNat ≤ pws.length →
        ((pws.drop off).take p.toNat).getD k.val 0#64 = pws.getD (off + k.val) 0#64 :=
      fun off k hfit => by
        rw [← getElem_eq_getD _ 0#64 (by rw [List.length_take, List.length_drop]; omega) rfl]
        exact getElem_drop_take_eq_getD pws off p.toNat k.val k.isLt hfit
    have hLpOk : probNonnegVecOk pws p.toNat offLp = true :=
      probNonnegVecOk_of_forall fun k => by
        have h := hAll k; rw [hSlice offLp k (by omega)] at h; exact ⟨h.1, h.2.1⟩
    have hLnOk : probNonnegVecOk pws p.toNat offLn = true :=
      probNonnegVecOk_of_forall fun k => by
        have h := hAll k; rw [hSlice offLn k (by omega)] at h; exact ⟨h.2.2.1, h.2.2.2.1⟩
    have hRhoOk : probNonnegVecOk pws p.toNat offRho = true :=
      probNonnegVecOk_of_forall fun k => by
        have h := hAll k; rw [hSlice offRho k (by omega)] at h; exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩
    have hBoxOk : probBoxOk pws p.toNat offLo offHi = true :=
      probBoxOk_of_forall fun k => by
        have h := (hAll k).2.2.2.2.2.2
        rwa [hSlice offLo k (by omega), hSlice offHi k (by omega)] at h
    exact tail_grp_wp hp1 hpM hngLe hoffLpBV hpLen8.symm (by omega) (by omega)
      hLenZero hLenPos howsL hm hFalse
      (fun ows' m' hl hm' hGrpOk ht hd =>
        hQ true ows' m' hl hm' fun _ => by
          have h5p : offLp + 5 * p.toNat =
              offLp + p.toNat + p.toNat + p.toNat + p.toNat + p.toNat := by omega
          rw [h5p] at hGrpOk
          exact ⟨hLpOk, hLnOk, hRhoOk, hBoxOk, hGrpOk, ht, hd⟩)
  clear hm hmVecs hSplit
  sym =>
    fsteps_nogrp
    tactic => exact hCore

/-- Verified WP for `bwen_sc_validate_and_copy_tail` (`bwen_spectral_cond.h:341-395`). -/
public theorem bwen_sc_validate_and_copy_tail_wp (Γ : Env) :
    ∀ xs m Q X, bwenScValidateAndCopyTailSpec xs m Q X →
      Func.wp Γ bwen_sc_validate_and_copy_tail_body xs m Q X := by
  rintro ⟨probPtr, outPtr, n, p, ng, plen, ⟨⟩⟩ mem Q X ⟨hBad, hGood⟩
  unfold Func.wp bwen_sc_validate_and_copy_tail_body
  sym =>
    fsteps_nogrp
    · tactic => exact Or.inl (by assumption)
    · tactic => exact Or.inr (by assumption)
    · ftactic =>
        obtain ⟨hn1, hnM, hp1, hpM, hngLe, hplenSz, pws, ows, R, hm, hpLen8, howsL, hQ⟩ :=
          hGood (by assumption) (by assumption)
        exact tail_loop1_wp hn1 hnM hp1 hpM hngLe hplenSz hpLen8 howsL hm hQ

#assert_std3 bwen_sc_apply_vec_banded_wp
#assert_std3 bwen_sc_validate_and_copy_tail_wp

end

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.ApplyVecAndTail
