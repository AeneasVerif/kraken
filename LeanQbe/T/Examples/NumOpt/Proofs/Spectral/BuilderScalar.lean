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
import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Spectral.BuilderScalar`: Pure Memory-Safety WP Proofs (`5` Scalar Builder Fns)

Proves pure memory-safety + termination WP theorems (`<= std3`, zero `sorry`) for the first `5`
Part-B builder functions in `bwen_spectral_cond.h`:
1. `bwen_sc_exp`
2. `bwen_sc_sin_cos`
3. `bwen_sc_sort_f64`
4. `bwen_sc_ms_smooth_kernel`
5. `bwen_sc_ms_deriv_kernels`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.BuilderScalar

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.Spectral
open LeanQbe.T.Examples.NumOpt.Src.Spectral
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Helpers
open LeanQbe.T.Examples.NumOpt.Proofs.Tactics
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

public section

/-! ## 1. `bwen_sc_exp` -/

public theorem bwen_sc_exp_wp (Γ : Env) :
    ∀ xs m Q X, bwenScExpSpec xs m Q X → Func.wp Γ bwen_sc_exp_body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X hQ
  unfold Func.wp bwen_sc_exp_body
  sym =>
    fsteps
    all_goals tactic => exact hQ _

/-! ## 2. `bwen_sc_sin_cos` -/

public theorem bwen_sc_sin_cos_wp (Γ : Env) :
    ∀ xs m Q X, bwenScSinCosSpec xs m Q X → Func.wp Γ bwen_sc_sin_cos_body xs m Q X := by
  rintro ⟨x, wantCos, ⟨⟩⟩ m Q X hQ
  unfold Func.wp bwen_sc_sin_cos_body
  sym =>
    fsteps
    all_goals tactic => exact hQ _

/-! ## 3. `bwen_sc_sort_f64` -/
private theorem bv64_ushr1_toNat (x : BitVec 64) : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
private theorem bv_ne0_pos {x : BitVec 64} (h : x ≠ 0#64) : 0 < x.toNat :=
  Nat.pos_of_ne_zero fun h0 => h (BitVec.eq_of_toNat_eq h0)
private theorem bv_inc_lt {x : BitVec 64} {n : Nat} (hx : x.toNat < n) (hn : n < 2 ^ 64) :
    (x + 1).toNat = x.toNat + 1 := bv64_add1_toNat x (Nat.lt_of_le_of_lt hx hn)
private theorem bv_inc_max {x : BitVec 64} {n : Nat} (hx : x.toNat < n) (hn : n ≤ bwenMaxDim) :
    (x + 1).toNat = x.toNat + 1 := bv_inc_lt hx (Nat.lt_of_le_of_lt hn (by decide))
private theorem bv_inc_le65 {x : BitVec 64} {n : Nat} (hx : x.toNat < n) (hn : n ≤ 65) :
    (x + 1).toNat = x.toNat + 1 := bv_inc_lt hx (Nat.lt_of_le_of_lt hn (by decide))
private theorem bv_inc_le5 {x : BitVec 64} {n : Nat} (hx : x.toNat < n) (hn : n ≤ 5) :
    (x + 1).toNat = x.toNat + 1 := bv_inc_lt hx (Nat.lt_of_le_of_lt hn (by decide))
private theorem dec_sub {t : BitVec 64} {n : Nat}
    (h1 : (t + 1).toNat = t.toNat + 1) (ht : t.toNat < n) : n - (t + 1).toNat < n - t.toNat :=
  h1 ▸ Nat.sub_lt_sub_left ht (Nat.lt_succ_self _)
private theorem inc_le {t : BitVec 64} {n : Nat}
    (h1 : (t + 1).toNat = t.toNat + 1) (ht : t.toNat < n) : (t + 1).toNat ≤ n := h1 ▸ ht
private theorem dec_sub_65 {t : BitVec 64} {n : Nat} (ht : t.toNat < n) (hn : n ≤ 65) :
    n - (t + 1).toNat < n - t.toNat := dec_sub (bv_inc_le65 ht hn) ht
private theorem inc_le_65 {t : BitVec 64} {n : Nat} (ht : t.toNat < n) (hn : n ≤ 65) :
    (t + 1).toNat ≤ n := inc_le (bv_inc_le65 ht hn) ht
private theorem bv_sub1_toNat {x : BitVec 64} (hx : 1 ≤ x.toNat) :
    (x - 1).toNat = x.toNat - 1 := BitVec.toNat_sub_of_le (BitVec.le_def.mpr hx)
private theorem mul2_add1_toNat {m : BitVec 64} (hm : m.toNat ≤ 32) :
    (2 * m + 1 : BitVec 64).toNat = 2 * m.toNat + 1 := by
  have h1 : 2 * m.toNat ≤ 64 := Nat.mul_le_mul_left 2 hm
  rw [BitVec.toNat_add, BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl,
    show (1 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h1 (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right h1 1) (by decide))]
private theorem len_drop_take {α : Type} {xs : List α} {a b : Nat} (h : a + b ≤ xs.length) :
    ((xs.drop a).take b).length = b := by
  rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' h)]
private theorem add_two_mul_self (n : Nat) : 2 * n + n = 3 * n := by rw [Nat.succ_mul 2 n]

public theorem bwen_sc_sort_f64_wp (Γ : Env) :
    ∀ xs m Q X, bwenScSortF64Spec xs m Q X → Func.wp Γ bwen_sc_sort_f64_body xs m Q X := by
  rintro ⟨arrPtr, n, ⟨⟩⟩ m Q X ⟨hEarly, hMain⟩
  unfold Func.wp bwen_sc_sort_f64_body
  sym =>
    fsteps_nogrp
    · tactic => exact Or.inl (by assumption)
    · tactic => exact Or.inr (by assumption)
    · ftactic =>
        have hArrNe : arrPtr ≠ 0#64 := by assumption
        have hNgt1 : 1 < n.toNat := Nat.lt_of_not_le (by assumption)
        obtain ⟨hnMax, ws0, R, hm0, hlen0, hQ⟩ := hMain hArrNe hNgt1
        refine wp_loop_inv (ts := [i64]) (fun (gap, ()) m1 => gap.toNat ≤ n.toNat ∧
            ∃ ws : List (BitVec 64), ws.length = n.toNat ∧ (array64 arrPtr ws ⋆ R) m1)
          (fun (gap, ()) _ => gap.toNat) (fun Jt hJt => ?_) (fun Jt (gap, ()) m1 hinv1 ih1 => ?_)
        · sym =>
            fsteps
            tactic => exact ⟨bv64_ushr1_toNat n ▸ Nat.div_le_self n.toNat 2, ws0, hlen0, hm0⟩
        · rcases hinv1 with ⟨hgapLe, ws1, hlen1, hm1⟩
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hgapPos : 0 < gap.toNat := by assumption
                refine wp_loop_inv (ts := [i64]) (fun (i, ()) m2 => i.toNat ≤ n.toNat ∧
                    ∃ ws : List (BitVec 64), ws.length = n.toNat ∧ (array64 arrPtr ws ⋆ R) m2)
                  (fun (i, ()) _ => n.toNat - i.toNat) (fun J2 hJ2 => ?_)
                  (fun J2 (i, ()) m2 hinv2 ih2 => ?_)
                · sym => fsteps; tactic => exact ⟨hgapLe, ws1, hlen1, hm1⟩
                · rcases hinv2 with ⟨hiLe, ws2, hlen2, hm2⟩
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hiLt : i.toNat < n.toNat := by assumption
                        have hi1 := bv_inc_max hiLt hnMax
                        refine wp_loop_inv (ts := [i64]) (fun (j, ()) m3 => j.toNat < n.toNat ∧
                            ∃ ws : List (BitVec 64), ws.length = n.toNat ∧
                              (array64 arrPtr ws ⋆ R) m3)
                          (fun (j, ()) _ => j.toNat) (fun J3 hJ3 => ?_)
                          (fun J3 (j, ()) m3 hinv3 ih3 => ?_)
                        · sym => fsteps; tactic => exact ⟨hiLt, ws2, hlen2, hm2⟩
                        · rcases hinv3 with ⟨hjLt, ws3, hlen3, hm3⟩
                          refine wp_join0_same_unit (fun Jex => ?_) (fun Jex hJex => ?_)
                          · sym =>
                              fsteps_nogrp
                              · tactic => exact dec_sub hi1 hiLt
                              · tactic =>
                                  refine ⟨inc_le hi1 hiLt, _, ?_, by assumption⟩
                                  exact Eq.trans (by assumption) hlen3
                          · sym =>
                              fstep; fstep
                              · ftactic =>
                                  have hge : gap.toNat ≤ j.toNat := by assumption
                                  have hsub : (j - gap).toNat = j.toNat - gap.toNat :=
                                    BitVec.toNat_sub_of_le (BitVec.le_def.mpr hge)
                                  sym =>
                                    fsteps_nogrp
                                    · tactic =>
                                        exact hsub ▸ Nat.sub_lt
                                          (Nat.lt_of_lt_of_le hgapPos hge) hgapPos
                                    · tactic =>
                                        refine ⟨hsub ▸ Nat.lt_of_le_of_lt (Nat.sub_le _ _) hjLt,
                                          _, ?_, by assumption⟩
                                        exact Eq.trans (by assumption) hlen3
                              · tactic => exact hJex
                    · tactic => exact bv64_ushr1_toNat gap ▸ Nat.div_lt_self hgapPos (by decide)
                    · tactic =>
                        exact ⟨bv64_ushr1_toNat gap ▸ Nat.le_trans (Nat.div_le_self _ 2) hgapLe,
                          ws2, hlen2, hm2⟩
            · tactic => exact hQ ws1 m1 hlen1 hm1

/-! ## 4. Shared Array-Slice & BitVec Helpers for Part-B Kernel Builders -/
private theorem bv64_mul_add_small (a b c : BitVec 64) (h : a.toNat * b.toNat + c.toNat < 1000) :
    (a * b + c).toNat = a.toNat * b.toNat + c.toNat := by
  have h1 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h
  rw [BitVec.toNat_add, BitVec.toNat_mul, Nat.mod_eq_of_lt (Nat.lt_trans h1 (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]
private theorem mul5_add_lt {r nc c : Nat} (hr : r < nc) (hnc : nc ≤ 5) (hc : c < nc) :
    r * nc + c < 25 :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc _)
    (Nat.le_trans (Nat.succ_mul r nc ▸ Nat.mul_le_mul_right nc hr) (Nat.mul_le_mul hnc hnc))
private theorem mul65_add_lt {j L t : Nat} (hj : j < 5) (hL : L ≤ 65) (ht : t < L) :
    j * L + t < 325 :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht _) (Nat.succ_mul j L ▸ Nat.mul_le_mul hj hL)
private theorem idx5_eq {r nc c : BitVec 64} {ncn : Nat}
    (hnc : nc.toNat = ncn) (hr : r.toNat < ncn) (hncLe : ncn ≤ 5) (hc : c.toNat < ncn) :
    (r * nc + c).toNat = r.toNat * ncn + c.toNat := by
  rw [bv64_mul_add_small _ _ _ (hnc.symm ▸ Nat.lt_trans (mul5_add_lt hr hncLe hc) (by decide)), hnc]
private theorem idx5_lt {r nc c : BitVec 64} {ncn : Nat}
    (hnc : nc.toNat = ncn) (hr : r.toNat < ncn) (hncLe : ncn ≤ 5) (hc : c.toNat < ncn) :
    (r * nc + c).toNat < 40 :=
  idx5_eq hnc hr hncLe hc ▸ Nat.lt_trans (mul5_add_lt hr hncLe hc) (by decide)
private theorem idx65_eq {j L t : BitVec 64} {ncn Ln : Nat} (hL : L.toNat = Ln)
    (hj : j.toNat < ncn) (hncLe : ncn ≤ 5) (hLle : Ln ≤ 65) (ht : t.toNat < Ln) :
    (j * L + t).toNat = j.toNat * Ln + t.toNat := by
  have h := Nat.lt_trans (mul65_add_lt (Nat.lt_of_lt_of_le hj hncLe) hLle ht)
    (by decide : 325 < 1000)
  rw [bv64_mul_add_small _ _ _ (hL.symm ▸ h), hL]
private theorem idx65_lt {j L t : BitVec 64} {ncn Ln : Nat} (hL : L.toNat = Ln)
    (hj : j.toNat < ncn) (hncLe : ncn ≤ 5) (hLle : Ln ≤ 65) (ht : t.toNat < Ln) :
    (j * L + t).toNat < 344 :=
  idx65_eq hL hj hncLe hLle ht ▸
    Nat.lt_trans (mul65_add_lt (Nat.lt_of_lt_of_le hj hncLe) hLle ht) (by decide)
private theorem bv64_add_const_toNat (x : BitVec 64) (c : Nat)
    (h : x.toNat + c < 2 ^ 64) : (x + BitVec.ofNat 64 c).toNat = x.toNat + c := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h), Nat.mod_eq_of_lt h]
private theorem array64_split3_out (p : BitVec 64) (xs : List (BitVec 64)) (L : Nat)
    (hL : 3 * L ≤ xs.length) :
    array64 p xs =
      (array64 p (xs.take L) ⋆ array64 (p + BitVec.ofNat 64 (8 * L)) ((xs.drop L).take L) ⋆
        array64 (p + BitVec.ofNat 64 (8 * (2 * L))) ((xs.drop (2 * L)).take L) ⋆
        array64 (p + BitVec.ofNat 64 (8 * (3 * L))) (xs.drop (3 * L))) := by
  have h2L : 2 * L + L = 3 * L := add_two_mul_self L
  have h2le : 2 * L ≤ xs.length := Nat.le_trans (h2L ▸ Nat.le_add_right _ _) hL
  have h1le : L ≤ xs.length := Nat.le_trans (Nat.two_mul L ▸ Nat.le_add_right _ _) h2le
  rw [array64_split_at p xs L h1le, array64_split_add p (xs.drop L) L L
      (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' (Nat.two_mul L ▸ h2le)),
    List.drop_drop, (Nat.two_mul L).symm,
    array64_split_add p (xs.drop (2 * L)) (2 * L) L
      (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' (h2L ▸ hL)),
    List.drop_drop, h2L]
  sep_perm
private theorem array64_join3_out (p : BitVec 64) {L : Nat} (l0 l1 l2 l3 : List (BitVec 64))
    (h0 : l0.length = L) (h1 : l1.length = L) (h2 : l2.length = L) :
    (array64 p l0 ⋆ array64 (p + BitVec.ofNat 64 (8 * L)) l1 ⋆
      array64 (p + BitVec.ofNat 64 (8 * (2 * L))) l2 ⋆
      array64 (p + BitVec.ofNat 64 (8 * (3 * L))) l3) =
      array64 p (l0 ++ l1 ++ l2 ++ l3) := by
  rw [array64_append, array64_append, array64_append]
  simp only [List.length_append, h0, h1, h2, (Nat.two_mul L).symm, add_two_mul_self L, sep_assoc]
private theorem array64_split3_scr (p : BitVec 64) (xs : List (BitVec 64)) (h : 700 ≤ xs.length) :
    array64 p xs =
      (array64 p (xs.take 600) ⋆ array64 (p + BitVec.ofNat 64 (8 * 600)) ((xs.drop 600).take 100) ⋆
        array64 (p + BitVec.ofNat 64 (8 * 700)) (xs.drop 700)) := by
  rw [array64_split_at p xs 600 (Nat.le_trans (by decide) h),
    array64_split_add p (xs.drop 600) 600 100
      (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' h),
    List.drop_drop]
  sep_perm
private theorem array64_join3_scr (p : BitVec 64) (s0 s1 s2 : List (BitVec 64))
    (h0 : s0.length = 600) (h1 : s1.length = 100) :
    (array64 p s0 ⋆ array64 (p + BitVec.ofNat 64 (8 * 600)) s1 ⋆
      array64 (p + BitVec.ofNat 64 (8 * 700)) s2) =
      array64 p (s0 ++ s1 ++ s2) := by
  rw [array64_append, array64_append]
  simp only [List.length_append, h0, h1, sep_assoc]

/-! ## 5. `bwen_sc_ms_deriv_kernels` (`c0_subexpr!`-Sliced Phases) -/
private c0_subexpr! derivLoops13Sub from bwen_sc_ms_deriv_kernels_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzT, to_jnz 1, jnzF,
   to_call "bwen_sc_ms_smooth_kernel", callSkip 1, to_jnz 1, jnzT,
   to_call "bwen_sc_ms_smooth_kernel", callSkip 1, to_jnz 1, jnzT]
private c0_subexpr! derivLoop4Sub from derivLoops13Sub at
  [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF]
private c0_subexpr! derivNormSub from derivLoop4Sub at [to_group 1, body 0, to_jnz 1, jnzF]
private theorem deriv_norm_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {dx mBV LBV k1Ptr k2Ptr wpPtr tDead s1 sk2 swp : BitVec 64}
    {Ln wpLen : Nat} {k1W k2W wpW : List (BitVec 64)} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hLn : LBV.toNat = Ln) (hLnLe : Ln ≤ 65) (hwpGe : 324 ≤ wpLen)
    (hk1L : k1W.length = Ln) (hk2L : k2W.length = Ln) (hwpL : wpW.length = wpLen)
    (hm0 : (array64 k1Ptr k1W ⋆ (array64 k2Ptr k2W ⋆ (array64 wpPtr wpW ⋆ R))) m0)
    (hQ : ∀ (k1U k2U : List (BitVec 64)) (mU : Mem 64), k1U.length = Ln → k2U.length = Ln →
      (array64 k1Ptr k1U ⋆ (array64 k2Ptr k2U ⋆ (array64 wpPtr wpW ⋆ R))) mU → Q (true, ()) mU) :
    wp Γ Q X (derivNormSub dx mBV LBV k1Ptr k2Ptr wpPtr tDead s1 sk2 swp) m0 := by
  unfold derivNormSub; have h0n : (0 : BitVec 64).toNat = 0 := rfl
  let Rwp : Mem 64 → Prop := array64 wpPtr wpW ⋆ R
  refine wp_join_group (ts := [i64])
    (fun _ m5 => ∃ k1X, k1X.length = Ln ∧ (array64 k1Ptr k1X ⋆ (array64 k2Ptr k2W ⋆ Rwp)) m5)
    (fun _ _ m5 h5 => ?_) (fun _ hJ5 => ?_)
  · rcases h5 with ⟨k1X, hk1X, hm5⟩
    dsimp only [Rwp] at hm5
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_loop_inv (ts := [i64, f64])
          (fun (t, _, ()) mL6 => t.toNat ≤ Ln ∧
            ∃ k2X, k2X.length = Ln ∧ (array64 k1Ptr k1X ⋆ (array64 k2Ptr k2X ⋆ Rwp)) mL6)
          (fun (t, _, ()) _ => Ln - t.toNat) (fun J6 hJ6 => ?_)
          (fun J6 (t, _, ()) mL6 hinv6 ih6 => ?_)
        · sym => fsteps; tactic => exact ⟨Nat.zero_le _, k2W, hk2L, hm5⟩
        · rcases hinv6 with ⟨htLe6, k2X, hk2X, hmL6⟩
          dsimp only [Rwp] at hmL6
          sym =>
            fsteps_nogrp
            · tactic => exact dec_sub_65 (hLn ▸ by assumption) hLnLe
            · tactic =>
                refine ⟨inc_le_65 (hLn ▸ by assumption) hLnLe, _, ?_, by assumption⟩
                exact Eq.trans (by assumption) hk2X
            · ftactic =>
                refine wp_join_group (ts := [i64])
                  (fun _ m7 => ∃ k2Y, k2Y.length = Ln ∧
                    (array64 k1Ptr k1X ⋆ (array64 k2Ptr k2Y ⋆ Rwp)) m7)
                  (fun _ _ m7 h7 => ?_) (fun _ hJ7 => ?_)
                · rcases h7 with ⟨k2Y, hk2Y, hm7⟩
                  sym => fsteps; tactic => exact hQ k1X k2Y m7 hk1X hk2Y hm7
                · sym =>
                    fsteps_nogrp
                    · ftactic =>
                        refine wp_loop_inv (ts := [i64])
                          (fun (t, ()) mL7 => t.toNat ≤ Ln ∧ ∃ k2Y, k2Y.length = Ln ∧
                              (array64 k1Ptr k1X ⋆ (array64 k2Ptr k2Y ⋆ Rwp)) mL7)
                          (fun (t, ()) _ => Ln - t.toNat)
                          (fun J7 hJ7 => ?_) (fun J7 (t, ()) mL7 hinv7 ih7 => ?_)
                        · sym => fsteps; tactic => exact ⟨Nat.zero_le _, k2X, hk2X, hmL6⟩
                        · rcases hinv7 with ⟨htLe7, k2Y, hk2Y, hmL7⟩
                          dsimp only [Rwp] at hmL7
                          sym =>
                            fsteps_nogrp
                            · tactic => exact dec_sub_65 (hLn ▸ by assumption) hLnLe
                            · tactic =>
                                refine ⟨inc_le_65 (hLn ▸ by assumption) hLnLe, _, ?_, by assumption⟩
                                exact Eq.trans (by assumption) hk2Y
                            · tactic => exact ⟨k2Y, hk2Y, hmL7⟩
                    · tactic => exact ⟨k2X, hk2X, hmL6⟩
  · sym =>
      fsteps_nogrp
      · ftactic =>
          refine wp_loop_inv (ts := [i64])
            (fun (t, ()) mL5 => t.toNat ≤ Ln ∧
              ∃ k1X, k1X.length = Ln ∧ (array64 k1Ptr k1X ⋆ (array64 k2Ptr k2W ⋆ Rwp)) mL5)
            (fun (t, ()) _ => Ln - t.toNat) (fun J5 hJ5 => ?_) (fun J5 (t, ()) mL5 hinv5 ih5 => ?_)
          · sym => fsteps; tactic => exact ⟨Nat.zero_le _, k1W, hk1L, hm0⟩
          · rcases hinv5 with ⟨htLe5, k1X, hk1X, hmL5⟩
            dsimp only [Rwp] at hmL5
            sym =>
              fsteps_nogrp
              · tactic => exact dec_sub_65 (hLn ▸ by assumption) hLnLe
              · tactic =>
                  refine ⟨inc_le_65 (hLn ▸ by assumption) hLnLe, _, ?_, by assumption⟩
                  exact Eq.trans (by assumption) hk1X
              · tactic => exact ⟨k1X, hk1X, hmL5⟩
      · tactic => exact ⟨k1W, hk1L, hm0⟩
private theorem deriv_loop4_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hExp : Γ.Has "bwen_sc_exp" bwenScExpSpec)
    {alpha dx mBV LBV k1Ptr k2Ptr wpPtr : BitVec 64}
    {Ln wpLen : Nat} {k1W k2W wp0 : List (BitVec 64)} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hLn : LBV.toNat = Ln) (hLnLe : Ln ≤ 65) (hwpGe : 324 ≤ wpLen)
    (hk1L : k1W.length = Ln) (hk2L : k2W.length = Ln) (hwpL : wp0.length = wpLen)
    (hm0 : (array64 k1Ptr k1W ⋆ (array64 k2Ptr k2W ⋆ (array64 wpPtr wp0 ⋆ R))) m0)
    (hQ : ∀ (k1U k2U wpU : List (BitVec 64)) (mU : Mem 64),
      k1U.length = Ln → k2U.length = Ln → wpU.length = wpLen →
      (array64 k1Ptr k1U ⋆ (array64 k2Ptr k2U ⋆ (array64 wpPtr wpU ⋆ R))) mU → Q (true, ()) mU) :
    wp Γ Q X (derivLoop4Sub alpha dx mBV LBV k1Ptr k2Ptr wpPtr) m0 := by
  unfold derivLoop4Sub; have h0n : (0 : BitVec 64).toNat = 0 := rfl
  refine wp_loop_inv (ts := [i64, f64, f64, f64])
    (fun (t, _, _, _, ()) mL4 =>
      t.toNat ≤ Ln ∧
      ∃ wpW, wpW.length = wpLen ∧
        (array64 k1Ptr k1W ⋆ (array64 k2Ptr k2W ⋆ (array64 wpPtr wpW ⋆ R))) mL4)
    (fun (t, _, _, _, ()) _ => Ln - t.toNat)
    (fun J4 hJ4 => ?_) (fun J4 (t, s1, sk2, swp, ()) mL4 hinv4 ih4 => ?_)
  · sym => fsteps; tactic => exact ⟨Nat.zero_le _, wp0, hwpL, hm0⟩
  · rcases hinv4 with ⟨htLe4, wpW, hwpW, hmL4⟩
    sym =>
      fstep; fstep
      · ftactic =>
          have htLt4 : t.toNat < Ln := hLn ▸ by assumption
          have ht1 := bv_inc_le65 htLt4 hLnLe
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_same_uncond (fun _ w => ?_) (fun _ hJ => ?_)
              · sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_same_uncond (fun _ _ => ?_) (fun _ hJt => ?_)
                    · sym =>
                        fsteps_nogrp
                        · tactic => exact dec_sub ht1 htLt4
                        · tactic =>
                            refine ⟨inc_le ht1 htLt4, _, ?_, by assumption⟩
                            exact Eq.trans (by assumption) hwpW
                    · sym => fsteps; all_goals tactic => exact hJt _
              · sym =>
                  fsteps_nogrp; fcall hExp; fsteps_nogrp; fcall hExp; fsteps_nogrp
                  fcall hExp; fsteps_nogrp; fcall hExp; fsteps_nogrp; fcall hExp; fsteps
                  all_goals tactic => exact hJ _
      · ftactic =>
          fsplit_wp (deriv_norm_wp hLn hLnLe hwpGe hk1L hk2L hwpW hmL4
            (fun k1U k2U mU hk1U hk2U hmU => hQ k1U k2U wpW mU hk1U hk2U hwpW hmU))
private theorem deriv_loops13_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hExp : Γ.Has "bwen_sc_exp" bwenScExpSpec)
    {alpha dx mBV LBV k1Ptr k2Ptr ksubPtr wpPtr : BitVec 64}
    {Ln wpLen : Nat} {k1Ws0 k2Ws0 ksubWs wp0 : List (BitVec 64)} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hmGe1 : 1 ≤ mBV.toNat) (hmLe32 : mBV.toNat ≤ 32)
    (hLn : LBV.toNat = Ln) (hLnEq : Ln = 2 * mBV.toNat + 1)
    (hk1L0 : k1Ws0.length = Ln) (hk2L0 : k2Ws0.length = Ln)
    (hksubL : ksubWs.length = 100) (hwpL : wp0.length = wpLen) (hwpGe : 324 ≤ wpLen)
    (hm0 : (array64 k1Ptr k1Ws0 ⋆ (array64 k2Ptr k2Ws0 ⋆
      (array64 ksubPtr ksubWs ⋆ (array64 wpPtr wp0 ⋆ R)))) m0)
    (hQ : ∀ (k1U k2U wpU : List (BitVec 64)) (mU : Mem 64),
      k1U.length = Ln → k2U.length = Ln → wpU.length = wpLen →
      (array64 k1Ptr k1U ⋆ (array64 k2Ptr k2U ⋆
        (array64 ksubPtr ksubWs ⋆ (array64 wpPtr wpU ⋆ R)))) mU → Q (true, ()) mU) :
    wp Γ Q X (derivLoops13Sub alpha dx mBV LBV k1Ptr k2Ptr ksubPtr wpPtr) m0 := by
  unfold derivLoops13Sub; have h0n : (0 : BitVec 64).toNat = 0 := rfl
  have h1n : (1 : BitVec 64).toNat = 1 := rfl
  have hLnLe : Ln ≤ 65 := hLnEq ▸ Nat.add_le_add_right (Nat.mul_le_mul_left 2 hmLe32) 1
  have hLsNat : 2 * (mBV.toNat - 1) + 1 = Ln - 2 := by
    rw [hLnEq, Nat.mul_sub, Nat.mul_one, Nat.sub_add_comm (Nat.mul_le_mul_left 2 hmGe1)]
  have hLsToNat : (2 * (mBV - 1) + 1 : BitVec 64).toNat = Ln - 2 := by
    have hsub := bv_sub1_toNat hmGe1
    rw [mul2_add1_toNat (m := mBV - 1) (hsub ▸ Nat.le_trans (Nat.sub_le _ 1) hmLe32), hsub, hLsNat]
  let Rsw : Mem 64 → Prop := array64 ksubPtr ksubWs ⋆ (array64 wpPtr wp0 ⋆ R)
  refine wp_loop_inv (ts := [i64]) (fun (t, ()) mL1 => t.toNat ≤ Ln ∧ ∃ k1U k2U,
      k1U.length = Ln ∧ k2U.length = Ln ∧ (array64 k1Ptr k1U ⋆ (array64 k2Ptr k2U ⋆ Rsw)) mL1)
    (fun (t, ()) _ => Ln - t.toNat) (fun J1 hJ1 => ?_) (fun J1 (t, ()) mL1 hinv1 ih1 => ?_)
  · sym => fsteps; tactic => exact ⟨Nat.zero_le _, k1Ws0, k2Ws0, hk1L0, hk2L0, hm0⟩
  · rcases hinv1 with ⟨htLe1, k1U, k2U, hk1U, hk2U, hmL1⟩
    sym =>
      fsteps_nogrp
      · tactic => exact dec_sub_65 (hLn ▸ by assumption) hLnLe
      · tactic =>
          refine ⟨inc_le_65 (hLn ▸ by assumption) hLnLe, _, _, ?_, ?_, by assumption⟩
          · exact Eq.trans (by assumption) hk1U
          · exact Eq.trans (by assumption) hk2U
      · ftactic =>
          refine wp_loop_inv (ts := [i64]) (fun (i, ()) mL2 => i.toNat ≤ Ln - 2 ∧
              ∃ k1V k2V, k1V.length = Ln ∧ k2V.length = Ln ∧
                (array64 k1Ptr k1V ⋆ (array64 k2Ptr k2V ⋆ Rsw)) mL2)
            (fun (i, ()) _ => (Ln - 2) - i.toNat) (fun J2 hJ2 => ?_)
            (fun J2 (i, ()) mL2 hinv2 ih2 => ?_)
          · sym => fsteps; tactic => exact ⟨Nat.zero_le _, k1U, k2U, hk1U, hk2U, hmL1⟩
          · rcases hinv2 with ⟨hiLe2, k1V, k2V, hk1V, hk2V, hmL2⟩; dsimp only [Rsw] at hmL2
            sym =>
              fstep; fstep
              · ftactic =>
                  have hiLt2 : i.toNat < Ln - 2 := hLsNat ▸ by assumption
                  have hi1 := bv_inc_le65 hiLt2 (Nat.le_trans (Nat.sub_le _ _) hLnLe)
                  have hi2 : (i + 2).toNat = i.toNat + 2 := bv64_add_const_toNat i 2
                    (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hiLt2 2)
                      (Nat.le_trans (Nat.add_le_add_right (Nat.sub_le _ _) 2)
                        (Nat.le_trans (Nat.add_le_add_right hLnLe 2) (by decide))))
                  sym =>
                    fsteps_nogrp
                    · tactic => exact dec_sub hi1 hiLt2
                    · tactic =>
                        refine ⟨inc_le hi1 hiLt2, _, _, ?_, ?_, by assumption⟩
                        · exact Eq.trans (by assumption) (Eq.trans (by assumption) hk1V)
                        · exact Eq.trans (by assumption)
                            (Eq.trans (by assumption) (Eq.trans (by assumption) hk2V))
              · ftactic =>
                  refine wp_loop_inv (ts := [i64]) (fun (t, ()) mL3 => t.toNat ≤ Ln ∧
                      ∃ k1W k2W, k1W.length = Ln ∧ k2W.length = Ln ∧
                        (array64 k1Ptr k1W ⋆ (array64 k2Ptr k2W ⋆ Rsw)) mL3)
                    (fun (t, ()) _ => Ln - t.toNat) (fun J3 hJ3 => ?_)
                    (fun J3 (t, ()) mL3 hinv3 ih3 => ?_)
                  · sym => fsteps; tactic => exact ⟨Nat.zero_le _, k1V, k2V, hk1V, hk2V, hmL2⟩
                  · rcases hinv3 with ⟨htLe3, k1W, k2W, hk1W, hk2W, hmL3⟩
                    sym =>
                      fstep; fstep
                      · ftactic =>
                          have htLt3 : t.toNat < Ln := hLn ▸ by assumption
                          have ht1 := bv_inc_le65 htLt3 hLnLe
                          have hLsub1 : (LBV - 1).toNat = Ln - 1 :=
                            hLn ▸ bv_sub1_toNat (hLn.symm ▸ hLnEq.symm ▸ Nat.le_add_left 1 _)
                          have hrev : (LBV - 1 - t).toNat = Ln - 1 - t.toNat := by
                            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                              (hLsub1.symm ▸ Nat.le_pred_of_lt htLt3)), hLsub1]
                          sym =>
                            fsteps_nogrp
                            · tactic => exact dec_sub ht1 htLt3
                            · tactic =>
                                refine ⟨inc_le ht1 htLt3, _, _, ?_, ?_, by assumption⟩
                                · exact Eq.trans (by assumption) (Eq.trans (by assumption) hk1W)
                                · exact Eq.trans (by assumption) (Eq.trans (by assumption) hk2W)
                      · ftactic =>
                          have hm3Sep : (array64 k1Ptr k1W ⋆ (array64 k2Ptr k2W ⋆
                              (array64 wpPtr wp0 ⋆ (array64 ksubPtr ksubWs ⋆ R)))) mL3 := by
                            dsimp only [Rsw] at hmL3; fperm hmL3
                          have hQ4 : ∀ (k1U k2U wpU : List (BitVec 64)) (mU : Mem 64),
                              k1U.length = Ln → k2U.length = Ln → wpU.length = wpLen →
                              (array64 k1Ptr k1U ⋆ (array64 k2Ptr k2U ⋆
                                (array64 wpPtr wpU ⋆ (array64 ksubPtr ksubWs ⋆ R)))) mU →
                              Q (true, ()) mU := fun k1U k2U wpU mU hk1U hk2U hwpU hmU =>
                            hQ k1U k2U wpU mU hk1U hk2U hwpU (by fperm hmU)
                          fsplit_wp (deriv_loop4_wp hExp hLn hLnLe hwpGe hk1W hk2W hwpL hm3Sep hQ4)

public theorem bwen_sc_ms_deriv_kernels_wp (Γ : Env) (hExp : Γ.Has "bwen_sc_exp" bwenScExpSpec)
    (hSmooth : Γ.Has "bwen_sc_ms_smooth_kernel" bwenScMsSmoothKernelSpec) :
    ∀ xs m Q X, bwenScMsDerivKernelsSpec xs m Q X →
      Func.wp Γ bwen_sc_ms_deriv_kernels_body xs m Q X := by
  rintro ⟨mdm, alpha, dx, outPtr, scrPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp bwen_sc_ms_deriv_kernels_body
  have hmv : (mdm &&& 255#64).toNat = mdm.toNat % 256 :=
    LeanQbe.T.bv_toNat_and_two_pow_sub_one (k := 8) mdm
  sym =>
    fsteps_nogrp
    · tactic => exact hSpec.1 (Or.inl (by assumption))
    · tactic => exact hSpec.1 (Or.inr (Or.inl (by assumption)))
    · tactic =>
        exact hSpec.1 (Or.inr (Or.inr (Or.inl (by
          have : (mdm &&& 255#64) = 0#64 := by assumption
          exact congrArg BitVec.toNat this))))
    · tactic => exact hSpec.1 (Or.inr (Or.inr (Or.inr (hmv.symm ▸ by assumption))))
    · tactic =>
        have hM1 : 1 ≤ (mdm &&& 255#64).toNat := bv_ne0_pos (by assumption)
        have hM32 : (mdm &&& 255#64).toNat ≤ 32 := hmv.symm ▸ by assumption
        obtain ⟨ows0, sws0, R, hm0, _, _, hQ⟩ := hSpec.2 (by assumption) (by assumption) hM1 hM32
        exact hQ false ows0 sws0 m rfl rfl hm0
    · ftactic =>
        have hOutNe : outPtr ≠ 0#64 := by assumption
        have hScrNe : scrPtr ≠ 0#64 := by assumption
        have hM1 : 1 ≤ (mdm &&& 255#64).toNat := bv_ne0_pos (by assumption)
        have hMle32 : (mdm &&& 255#64).toNat ≤ 32 := hmv.symm ▸ by assumption
        obtain ⟨ows0, sws0, R, hm0, howsLen, hswsLen, hQ⟩ := hSpec.2 hOutNe hScrNe hM1 hMle32
        clear hSpec
        let mBV : BitVec 64 := mdm &&& 255; have hmGe1 : 1 ≤ mBV.toNat := hM1
        have hmLe32' : mBV.toNat ≤ 32 := hMle32; let Ln : Nat := 2 * mBV.toNat + 1
        have hLnLe : Ln ≤ 65 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hmLe32') 1
        have howsLen' : 3 * Ln ≤ ows0.length := howsLen; let LBV : BitVec 64 := 2 * mBV + 1
        have hLtoNat : LBV.toNat = Ln := mul2_add1_toNat hmLe32'
        have hm1Sub : (mBV - 1).toNat = mBV.toNat - 1 := bv_sub1_toNat hmGe1
        have hk1Addr : outPtr + BitVec.ofNat 64 (8 * Ln) = outPtr + LBV * 8 := by
          congr 1; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, BitVec.toNat_mul, hLtoNat,
            show (8 : BitVec 64).toNat = 8 from rfl, Nat.mul_comm]
        have hk2Addr : outPtr + BitVec.ofNat 64 (8 * (2 * Ln)) = outPtr + 2 * LBV * 8 := by
          congr 1; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_mul, hLtoNat,
            show (2 : BitVec 64).toNat = 2 from rfl, show (8 : BitVec 64).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hLnLe) (by decide)),
            Nat.mul_comm]
        have hksubAddr : scrPtr + BitVec.ofNat 64 (8 * 600) = scrPtr + 600 * 8 := rfl
        have hwpAddr : scrPtr + BitVec.ofNat 64 (8 * 700) = scrPtr + 700 * 8 := rfl
        refine call_step (S := bwenScMsSmoothKernelSpec) hSmooth ⟨?_, ?_⟩
        · intro hBad; dsimp only [Arg.val] at hBad; exfalso
          rcases hBad with h | h | h
          · exact hOutNe h
          · exact hScrNe h
          · exact Nat.not_lt.mpr hmLe32' h
        · intro _ _ _
          have h1Ln : Ln ≤ ows0.length :=
            Nat.le_trans (Nat.le_mul_of_pos_left Ln (by decide : 0 < 3)) howsLen'
          refine ⟨ows0, sws0, R, hm0, h1Ln, Nat.le_trans (by decide) hswsLen,
            fun ok1 ows1 sws1 m1 hows1 hsws1 hm1 => ?_⟩
          dsimp only [Arg.val] at hm1
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hsws1Ge : 1024 ≤ sws1.length := hsws1.symm ▸ hswsLen
                have hscrSplit := array64_split3_scr scrPtr sws1 (Nat.le_trans (by decide) hsws1Ge)
                let s0 := sws1.take 600; let ksub0 := (sws1.drop 600).take 100
                let wp0 := sws1.drop 700
                have hs0Len : s0.length = 600 :=
                  List.length_take_of_le (Nat.le_trans (by decide) hsws1Ge)
                have hksubLen : ksub0.length = 100 :=
                  len_drop_take (Nat.le_trans (by decide) hsws1Ge)
                have hwpLen : wp0.length = sws1.length - 700 := List.length_drop
                refine call_step (S := bwenScMsSmoothKernelSpec) hSmooth ⟨?_, ?_⟩
                · intro _
                  sym =>
                    fsteps_nogrp
                    tactic => exact hQ false ows1 sws1 m1 hows1 hsws1 hm1
                · intro _ _ _
                  have hm1Sep :
                      (array64 (scrPtr + 600 * 8) ksub0 ⋆ array64 scrPtr s0 ⋆
                        (array64 (scrPtr + 700 * 8) wp0 ⋆ array64 outPtr ows1 ⋆ R)) m1 := by
                    rw [hscrSplit, hksubAddr, hwpAddr] at hm1; fperm hm1
                  have hksubBd : 2 * (mBV - 1).toNat + 1 ≤ ksub0.length :=
                    hksubLen.symm ▸ Nat.le_trans
                      (Nat.add_le_add_right
                        (Nat.mul_le_mul_left 2 (hm1Sub ▸ Nat.le_trans (Nat.sub_le _ _) hmLe32')) 1)
                      (by decide)
                  refine ⟨ksub0, s0,
                    array64 (scrPtr + 700 * 8) wp0 ⋆ array64 outPtr ows1 ⋆ R, hm1Sep,
                    hksubBd, hs0Len.symm ▸ Nat.le_refl 600,
                    fun ok2 ksub1 s01 m2 hksub1 hs01 hm2 => ?_⟩
                  dsimp only [Arg.val] at hm2
                  have hs01L : s01.length = 600 := hs01.trans hs0Len
                  have hksub1L : ksub1.length = 100 := hksub1.trans hksubLen
                  have hswsJoinLen : (s01 ++ ksub1 ++ wp0).length = sws0.length := by
                    rw [List.length_append, List.length_append, hs01L, hksub1L, hwpLen,
                      Nat.add_sub_of_le (Nat.le_trans (by decide) hsws1Ge), hsws1]
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hows1Ge : 3 * Ln ≤ ows1.length := hows1.symm ▸ howsLen'
                        have houtSplit := array64_split3_out outPtr ows1 Ln hows1Ge
                        let k0Ws := ows1.take Ln; let k1Ws0 := (ows1.drop Ln).take Ln
                        let k2Ws0 := (ows1.drop (2 * Ln)).take Ln; let oTail := ows1.drop (3 * Ln)
                        have h2LnLe : 2 * Ln ≤ ows1.length :=
                          Nat.le_trans (add_two_mul_self Ln ▸ Nat.le_add_right _ _) hows1Ge
                        have hk0Len : k0Ws.length = Ln := List.length_take_of_le
                            (Nat.le_trans (Nat.two_mul Ln ▸ Nat.le_add_right _ _) h2LnLe)
                        have hk1Len0 : k1Ws0.length = Ln := len_drop_take (Nat.two_mul Ln ▸ h2LnLe)
                        have hk2Len0 : k2Ws0.length = Ln :=
                          len_drop_take (add_two_mul_self Ln ▸ hows1Ge)
                        have hm2Sep :
                            (array64 (outPtr + LBV * 8) k1Ws0 ⋆
                              (array64 (outPtr + 2 * LBV * 8) k2Ws0 ⋆
                                (array64 (scrPtr + 600 * 8) ksub1 ⋆
                                  (array64 (scrPtr + 700 * 8) wp0 ⋆
                                    (array64 outPtr k0Ws ⋆
                                      array64 (outPtr + BitVec.ofNat 64 (8 * (3 * Ln))) oTail ⋆
                                      array64 scrPtr s01 ⋆ R))))) m2 := by
                          rw [houtSplit, hk1Addr, hk2Addr] at hm2; fperm hm2
                        have hQ13 : ∀ (k1U k2U wpU : List (BitVec 64)) (mU : Mem 64),
                            k1U.length = Ln → k2U.length = Ln → wpU.length = wp0.length →
                            (array64 (outPtr + LBV * 8) k1U ⋆
                              (array64 (outPtr + 2 * LBV * 8) k2U ⋆
                                (array64 (scrPtr + 600 * 8) ksub1 ⋆
                                  (array64 (scrPtr + 700 * 8) wpU ⋆
                                    (array64 outPtr k0Ws ⋆
                                      array64 (outPtr + BitVec.ofNat 64 (8 * (3 * Ln))) oTail ⋆
                                      array64 scrPtr s01 ⋆ R))))) mU →
                            Q (true, ()) mU := by
                          intro k1U k2U wpU mU hk1U hk2U hwpU hmU
                          have howsU : (k0Ws ++ k1U ++ k2U ++ oTail).length = ows0.length := by
                            simp only [List.length_append, oTail, List.length_drop, hk0Len, hk1U,
                              hk2U, (Nat.two_mul Ln).symm, add_two_mul_self Ln]
                            rw [Nat.add_sub_of_le hows1Ge, hows1]
                          have hswsU : (s01 ++ ksub1 ++ wpU).length = sws0.length := by
                            rw [List.length_append, List.length_append, hs01L, hksub1L, hwpU,
                              hwpLen, Nat.add_sub_of_le (Nat.le_trans (by decide) hsws1Ge), hsws1]
                          refine hQ true (k0Ws ++ k1U ++ k2U ++ oTail) (s01 ++ ksub1 ++ wpU)
                            mU howsU hswsU ?_
                          rw [← array64_join3_out outPtr k0Ws k1U k2U oTail hk0Len hk1U hk2U,
                            ← array64_join3_scr scrPtr s01 ksub1 wpU hs01L hksub1L,
                            hk1Addr, hk2Addr, hksubAddr, hwpAddr]
                          fperm hmU
                        have hwpGe : 324 ≤ wp0.length := hwpLen.symm ▸ Nat.le_sub_of_add_le' hsws1Ge
                        fsplit_wp (deriv_loops13_wp hExp hmGe1 hmLe32' hLtoNat rfl
                          hk1Len0 hk2Len0 hksub1L rfl hwpGe hm2Sep hQ13)
                    · tactic =>
                        refine hQ false ows1 (s01 ++ ksub1 ++ wp0) m2 hows1 hswsJoinLen ?_
                        rw [← array64_join3_scr scrPtr s01 ksub1 wp0 hs01L hksub1L,
                          hksubAddr, hwpAddr]
                        fperm hm2
            · tactic => exact hQ false ows1 sws1 m1 hows1 hsws1 hm1
    · tactic =>
        have hM1 : 1 ≤ (mdm &&& 255#64).toNat := bv_ne0_pos (by assumption)
        have hM32 : (mdm &&& 255#64).toNat ≤ 32 := hmv.symm ▸ by assumption
        obtain ⟨ows0, sws0, R, hm0, _, _, hQ⟩ := hSpec.2 (by assumption) (by assumption) hM1 hM32
        exact hQ false ows0 sws0 m rfl rfl hm0

/-! ## 6. `bwen_sc_ms_smooth_kernel` (`c0_subexpr!`-Sliced Phases) -/
private c0_subexpr! smoothAfterDSub from bwen_sc_ms_smooth_kernel_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0]
private c0_subexpr! smoothSmallMSub from smoothAfterDSub at [to_jnz 1, jnzT]
private c0_subexpr! smoothFillSub from smoothAfterDSub at
  [to_jnz 1, jnzF, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]
private c0_subexpr! smoothBuildABSub from smoothFillSub at
  [to_group 1, body 0, to_jnz 1, jnzF, to_jnz 1, jnzF]
private c0_subexpr! smoothGaussSub from smoothBuildABSub at [to_group 1, body 0, to_jnz 1, jnzF]
private c0_subexpr! smoothBackSub from smoothGaussSub at [to_group 1, body 0, to_jnz 1, jnzF]
private theorem smooth_small_m_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hExp : Γ.Has "bwen_sc_exp" bwenScExpSpec)
    (hSinCos : Γ.Has "bwen_sc_sin_cos" bwenScSinCosSpec)
    {mBV alpha outPtr LBV : BitVec 64} {Ln outLen : Nat}
    {ows0 : List (BitVec 64)} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hLn : LBV.toNat = Ln) (hLnLe : Ln ≤ 65) (hOutGe : Ln ≤ outLen)
    (howsL0 : ows0.length = outLen)
    (hm0 : (array64 outPtr ows0 ⋆ R) m0)
    (hQ : ∀ (ok : Bool) (owsU : List (BitVec 64)) (mU : Mem 64),
      owsU.length = outLen → (array64 outPtr owsU ⋆ R) mU → Q (ok, ()) mU) :
    wp Γ Q X (smoothSmallMSub mBV alpha outPtr LBV) m0 := by
  unfold smoothSmallMSub; have h0n : (0 : BitVec 64).toNat = 0 := rfl
  refine wp_loop_inv (ts := [f64, i64])
    (fun (_, t, ()) m1 =>
      t.toNat ≤ Ln ∧ ∃ ows1, ows1.length = outLen ∧ (array64 outPtr ows1 ⋆ R) m1)
    (fun (_, t, ()) _ => Ln - t.toNat)
    (fun J1 hJ1 => ?_) (fun J1 (s, t, ()) m1 hinv1 ih1 => ?_)
  · sym => fsteps; tactic => exact ⟨Nat.zero_le _, ows0, howsL0, hm0⟩
  · rcases hinv1 with ⟨htLe, ows1, hows1, hm1⟩
    sym =>
      fstep; fstep
      · ftactic =>
          have htLt : t.toNat < Ln := hLn ▸ by assumption
          have ht1 := bv_inc_le65 htLt hLnLe
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_same_uncond (fun _ _ => ?_) (fun _ hJw => ?_)
              · sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_same_uncond (fun _ _ => ?_) (fun _ hJs => ?_)
                    · sym =>
                        fsteps_nogrp
                        · tactic => exact dec_sub ht1 htLt
                        · tactic =>
                            refine ⟨inc_le ht1 htLt, _, ?_, by assumption⟩
                            exact Eq.trans (by assumption) hows1
                    · sym =>
                        fsteps_nogrp
                        fcall hSinCos; fsteps
                        all_goals tactic => exact hJs _
              · sym =>
                  fsteps_nogrp; fcall hExp; fsteps_nogrp; fcall hExp; fsteps_nogrp
                  fcall hExp; fsteps_nogrp; fcall hExp; fsteps_nogrp; fcall hExp; fsteps
                  all_goals tactic => exact hJw _
      · ftactic =>
          sym =>
            fsteps_nogrp
            · tactic => exact hQ false ows1 m1 hows1 hm1
            · ftactic =>
                refine wp_loop_inv (ts := [i64])
                  (fun (t, ()) m2 =>
                    t.toNat ≤ Ln ∧
                    ∃ ows2, ows2.length = outLen ∧ (array64 outPtr ows2 ⋆ R) m2)
                  (fun (t, ()) _ => Ln - t.toNat)
                  (fun J2 hJ2 => ?_) (fun J2 (t, ()) m2 hinv2 ih2 => ?_)
                · sym => fsteps; tactic => exact ⟨Nat.zero_le _, ows1, hows1, hm1⟩
                · rcases hinv2 with ⟨htLe2, ows2, hows2, hm2⟩
                  sym =>
                    fsteps_nogrp
                    · tactic => exact dec_sub_65 (hLn ▸ by assumption) hLnLe
                    · tactic =>
                        refine ⟨inc_le_65 (hLn ▸ by assumption) hLnLe, _, ?_, by assumption⟩
                        exact Eq.trans (by assumption) hows2
                    · tactic => exact hQ true ows2 m2 hows2 hm2
private theorem smooth_back_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {outPtr wbPtr LBV ncBV colsPtr aPtr bPtr kapPtr : BitVec 64}
    {Ln ncn outLen kapLen : Nat}
    {ows0 wbWs colsWs aWs bWs kap0 : List (BitVec 64)} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hLn : LBV.toNat = Ln) (hLnLe : Ln ≤ 65) (hOutGe : Ln ≤ outLen)
    (hnc : ncBV.toNat = ncn) (hncLe : ncn ≤ 5) (hkapGe : 70 ≤ kapLen)
    (howsL : ows0.length = outLen) (hwbL : wbWs.length = 68) (hcolsL : colsWs.length = 344)
    (haL : aWs.length = 40) (hbL : bWs.length = 10) (hkapL : kap0.length = kapLen)
    (hm0 : (array64 outPtr ows0 ⋆ (array64 kapPtr kap0 ⋆ (array64 wbPtr wbWs ⋆
      (array64 colsPtr colsWs ⋆ (array64 aPtr aWs ⋆ (array64 bPtr bWs ⋆ R)))))) m0)
    (hQ : ∀ (ok : Bool) (owsU kapU : List (BitVec 64)) (mU : Mem 64),
      owsU.length = outLen → kapU.length = kapLen →
      (array64 outPtr owsU ⋆ (array64 kapPtr kapU ⋆ (array64 wbPtr wbWs ⋆
        (array64 colsPtr colsWs ⋆ (array64 aPtr aWs ⋆ (array64 bPtr bWs ⋆ R)))))) mU →
      Q (ok, ()) mU) :
    wp Γ Q X (smoothBackSub outPtr wbPtr LBV ncBV colsPtr aPtr bPtr kapPtr) m0 := by
  unfold smoothBackSub
  have h0n : (0 : BitVec 64).toNat = 0 := rfl; have h1n : (1 : BitVec 64).toNat = 1 := rfl
  let Rro : Mem 64 → Prop := array64 wbPtr wbWs ⋆ (array64 colsPtr colsWs ⋆
    (array64 aPtr aWs ⋆ (array64 bPtr bWs ⋆ R)))
  refine wp_loop_inv (ts := [i64])
    (fun (ri, ()) m1 => ri.toNat ≤ ncn ∧
      ∃ kap1, kap1.length = kapLen ∧ (array64 outPtr ows0 ⋆ (array64 kapPtr kap1 ⋆ Rro)) m1)
    (fun (ri, ()) _ => ri.toNat) (fun J1 hJ1 => ?_) (fun J1 (ri, ()) m1 hinv1 ih1 => ?_)
  · sym => fsteps; tactic => exact ⟨hnc ▸ Nat.le_refl _, kap0, hkapL, hm0⟩
  · rcases hinv1 with ⟨hriLe, kap1, hkap1, hm1⟩
    dsimp only [Rro] at hm1
    sym =>
      fstep; fstep
      · ftactic =>
          have hriPos : 0 < ri.toNat := by assumption
          have hri1 : (ri - 1).toNat = ri.toNat - 1 := bv_sub1_toNat hriPos
          sym =>
            fsteps_nogrp
            ftactic =>
              generalize ri - 1 = ri1 at hri1 ⊢
              have hri1Lt : ri1.toNat < ncn :=
                hri1 ▸ Nat.lt_of_lt_of_le (Nat.sub_lt hriPos (by decide)) hriLe
              have hdiagIdx := idx5_eq hnc hri1Lt hncLe hri1Lt
              have hdiagLt := idx5_lt hnc hri1Lt hncLe hri1Lt
              refine wp_loop_inv_same (ts := [f64, i64]) (fun (_, c, ()) => c.toNat ≤ ncn)
                (fun (_, c, ()) => ncn - c.toNat) (fun Jc hJc => ?_)
                (fun Jc (acc, c, ()) hcLe ihc => ?_)
              · sym => fsteps; tactic => exact inc_le (bv_inc_le5 hri1Lt hncLe) hri1Lt
              · sym =>
                  fstep; fstep
                  · ftactic =>
                      have hcLt : c.toNat < ncn := hnc ▸ by assumption
                      have hc1 := bv_inc_le5 hcLt hncLe
                      have hrcIdx := idx5_eq hnc hri1Lt hncLe hcLt
                      have hrcLt := idx5_lt hnc hri1Lt hncLe hcLt
                      sym =>
                        fsteps_nogrp
                        · tactic => exact dec_sub hc1 hcLt
                        · tactic => exact inc_le hc1 hcLt
                  · ftactic =>
                      sym =>
                        fsteps_nogrp
                        · tactic => exact hri1 ▸ Nat.sub_lt hriPos (by decide)
                        · tactic =>
                            refine ⟨Nat.le_of_lt hri1Lt, _, ?_, by assumption⟩
                            exact Eq.trans (by assumption) hkap1
      · ftactic =>
          refine wp_loop_inv (ts := [i64, f64])
            (fun (t, _, ()) m2 => t.toNat ≤ Ln ∧
              ∃ ows2, ows2.length = outLen ∧ (array64 outPtr ows2 ⋆ (array64 kapPtr kap1 ⋆ Rro)) m2)
            (fun (t, _, ()) _ => Ln - t.toNat) (fun J2 hJ2 => ?_)
            (fun J2 (t, s, ()) m2 hinv2 ih2 => ?_)
          · sym => fsteps; tactic => exact ⟨Nat.zero_le _, ows0, howsL, hm1⟩
          · rcases hinv2 with ⟨htLe2, ows2, hows2, hm2⟩
            dsimp only [Rro] at hm2
            sym =>
              fstep; fstep
              · ftactic =>
                  have htLt2 : t.toNat < Ln := hLn ▸ by assumption
                  have ht1 := bv_inc_le65 htLt2 hLnLe
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_loop_inv_same (ts := [f64, i64]) (fun (_, j, ()) => j.toNat ≤ ncn)
                        (fun (_, j, ()) => ncn - j.toNat) (fun Jj hJj => ?_)
                        (fun Jj (v, j, ()) hjLe ihj => ?_)
                      · sym => fsteps; tactic => exact Nat.zero_le _
                      · sym =>
                          fstep; fstep
                          · ftactic =>
                              have hjLt : j.toNat < ncn := hnc ▸ by assumption
                              have hj1 := bv_inc_le5 hjLt hncLe
                              have hcolIdx := idx65_eq hLn hjLt hncLe hLnLe htLt2
                              have hcolLt := idx65_lt hLn hjLt hncLe hLnLe htLt2
                              sym =>
                                fsteps_nogrp
                                · tactic => exact dec_sub hj1 hjLt
                                · tactic => exact inc_le hj1 hjLt
                          · ftactic =>
                              sym =>
                                fsteps_nogrp
                                · tactic => exact dec_sub ht1 htLt2
                                · tactic =>
                                    refine ⟨inc_le ht1 htLt2, _, ?_, by assumption⟩
                                    exact Eq.trans (by assumption) hows2
              · ftactic =>
                  sym =>
                    fsteps_nogrp
                    · tactic => exact hQ false ows2 kap1 m2 hows2 hkap1 hm2
                    · ftactic =>
                        refine wp_loop_inv (ts := [i64])
                          (fun (t, ()) m3 => t.toNat ≤ Ln ∧ ∃ ows3, ows3.length = outLen ∧
                            (array64 outPtr ows3 ⋆ (array64 kapPtr kap1 ⋆ Rro)) m3)
                          (fun (t, ()) _ => Ln - t.toNat) (fun J3 hJ3 => ?_)
                          (fun J3 (t, ()) m3 hinv3 ih3 => ?_)
                        · sym => fsteps; tactic => exact ⟨Nat.zero_le _, ows2, hows2, hm2⟩
                        · rcases hinv3 with ⟨htLe3, ows3, hows3, hm3⟩
                          dsimp only [Rro] at hm3
                          sym =>
                            fsteps_nogrp
                            · tactic => exact dec_sub_65 (hLn ▸ by assumption) hLnLe
                            · tactic =>
                                refine ⟨inc_le_65 (hLn ▸ by assumption) hLnLe, _, ?_, by assumption⟩
                                exact Eq.trans (by assumption) hows3
                            · tactic => exact hQ true ows3 kap1 m3 hows3 hkap1 hm3
private theorem smooth_gauss_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {outPtr wbPtr LBV ncBV colsPtr aPtr bPtr kapPtr : BitVec 64}
    {Ln ncn outLen kapLen : Nat}
    {ows0 wbWs colsWs aWs0 bWs0 kap0 : List (BitVec 64)} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hLn : LBV.toNat = Ln) (hLnLe : Ln ≤ 65) (hOutGe : Ln ≤ outLen)
    (hnc : ncBV.toNat = ncn) (hncLe : ncn ≤ 5) (hkapGe : 70 ≤ kapLen)
    (howsL : ows0.length = outLen) (hwbL : wbWs.length = 68) (hcolsL : colsWs.length = 344)
    (haL0 : aWs0.length = 40) (hbL0 : bWs0.length = 10) (hkapL : kap0.length = kapLen)
    (hm0 : (array64 aPtr aWs0 ⋆ (array64 bPtr bWs0 ⋆ (array64 outPtr ows0 ⋆
      (array64 kapPtr kap0 ⋆ (array64 wbPtr wbWs ⋆ (array64 colsPtr colsWs ⋆ R)))))) m0)
    (hQ : ∀ (ok : Bool) (owsU aU bU kapU : List (BitVec 64)) (mU : Mem 64),
      owsU.length = outLen → aU.length = 40 → bU.length = 10 → kapU.length = kapLen →
      (array64 aPtr aU ⋆ (array64 bPtr bU ⋆ (array64 outPtr owsU ⋆
        (array64 kapPtr kapU ⋆ (array64 wbPtr wbWs ⋆ (array64 colsPtr colsWs ⋆ R)))))) mU →
      Q (ok, ()) mU) :
    wp Γ Q X (smoothGaussSub outPtr wbPtr LBV ncBV colsPtr aPtr bPtr kapPtr) m0 := by
  unfold smoothGaussSub; have h0n : (0 : BitVec 64).toNat = 0 := rfl
  let Rrest : Mem 64 → Prop := array64 outPtr ows0 ⋆ (array64 kapPtr kap0 ⋆ (array64 wbPtr wbWs ⋆
      (array64 colsPtr colsWs ⋆ R)))
  refine wp_loop_inv (ts := [i64])
    (fun (col, ()) m1 =>
      col.toNat ≤ ncn ∧
      ∃ a1 b1, a1.length = 40 ∧ b1.length = 10 ∧ (array64 aPtr a1 ⋆ (array64 bPtr b1 ⋆ Rrest)) m1)
    (fun (col, ()) _ => ncn - col.toNat)
    (fun J1 hJ1 => ?_) (fun J1 (col, ()) m1 hinv1 ih1 => ?_)
  · sym => fsteps; tactic => exact ⟨Nat.zero_le _, aWs0, bWs0, haL0, hbL0, hm0⟩
  · rcases hinv1 with ⟨hcolLe, a1, b1, ha1, hb1, hm1⟩
    sym =>
      fstep; fstep
      · ftactic =>
          have hcolLt : col.toNat < ncn := hnc ▸ by assumption
          have hcol1 := bv_inc_le5 hcolLt hncLe; have hccIdx := idx5_eq hnc hcolLt hncLe hcolLt
          have hccLt := idx5_lt hnc hcolLt hncLe hcolLt
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_loop_inv_same (ts := [i64, f64, i64])
                (fun (piv, _, row, ()) => piv.toNat < ncn ∧ row.toNat ≤ ncn)
                (fun (_, _, row, ()) => ncn - row.toNat)
                (fun Jp hJp => ?_) (fun Jp (piv, best, row, ()) ⟨hpivLt, hrowLe⟩ ihp => ?_)
              · sym => fsteps; tactic => exact ⟨hcolLt, inc_le hcol1 hcolLt⟩
              · sym =>
                  fstep; fstep
                  · ftactic =>
                      have hrowLt : row.toNat < ncn := hnc ▸ by assumption
                      have hrow1 := bv_inc_le5 hrowLt hncLe
                      have hrcIdx := idx5_eq hnc hrowLt hncLe hcolLt
                      have hrcLt := idx5_lt hnc hrowLt hncLe hcolLt
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join_same (ts := [i64, f64])
                            (fun (piv', _, ()) => piv'.toNat < ncn)
                            (fun _ (piv', _, ()) hpiv' => ?_) (fun _ hJif => ?_)
                          · sym =>
                              fsteps_nogrp
                              · tactic => exact dec_sub hrow1 hrowLt
                              · tactic => exact ⟨hpiv', inc_le hrow1 hrowLt⟩
                          · sym =>
                              fsteps_nogrp
                              · tactic => exact hrowLt
                              · tactic => exact hpivLt
                  · ftactic =>
                      refine wp_join0 (fun m2 => ∃ a2 b2, a2.length = 40 ∧ b2.length = 10 ∧
                          (array64 aPtr a2 ⋆ (array64 bPtr b2 ⋆ Rrest)) m2)
                        (fun _ m2 ⟨a2, b2, ha2, hb2, hm2⟩ => ?_) (fun _ hJsw => ?_)
                      · sym =>
                          fsteps_nogrp
                          · tactic => exact hQ false ows0 a2 b2 kap0 m2 howsL ha2 hb2 hkapL hm2
                          · ftactic =>
                              refine wp_loop_inv (ts := [i64]) (fun (row, ()) m3 =>
                                  row.toNat ≤ ncn ∧ ∃ a3 b3, a3.length = 40 ∧ b3.length = 10 ∧
                                    (array64 aPtr a3 ⋆ (array64 bPtr b3 ⋆ Rrest)) m3)
                                (fun (row, ()) _ => ncn - row.toNat) (fun Jr hJr => ?_)
                                (fun Jr (row, ()) m3 hinvr ihr => ?_)
                              · sym =>
                                  fsteps
                                  tactic => exact ⟨inc_le hcol1 hcolLt, a2, b2, ha2, hb2, hm2⟩
                              · rcases hinvr with ⟨hrowLe, a3, b3, ha3, hb3, hm3⟩
                                sym =>
                                  fstep; fstep
                                  · ftactic =>
                                      have hrowLt : row.toNat < ncn := hnc ▸ by assumption
                                      have hrow1 := bv_inc_le5 hrowLt hncLe
                                      have hrcIdx := idx5_eq hnc hrowLt hncLe hcolLt
                                      have hrcLt := idx5_lt hnc hrowLt hncLe hcolLt
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          refine wp_loop_inv (ts := [i64]) (fun (c, ()) m4 =>
                                              c.toNat ≤ ncn ∧ ∃ a4, a4.length = 40 ∧
                                                (array64 aPtr a4 ⋆ (array64 bPtr b3 ⋆ Rrest)) m4)
                                            (fun (c, ()) _ => ncn - c.toNat) (fun Jc hJc => ?_)
                                            (fun Jc (c, ()) m4 hinvc ihc => ?_)
                                          · sym =>
                                              fsteps
                                              tactic => exact ⟨inc_le hcol1 hcolLt, a3, ha3, hm3⟩
                                          · rcases hinvc with ⟨hcLe, a4, ha4, hm4⟩
                                            sym =>
                                              fstep; fstep
                                              · ftactic =>
                                                  have hcLt : c.toNat < ncn := hnc ▸ by assumption
                                                  have hc1 := bv_inc_le5 hcLt hncLe
                                                  have hrc2 := idx5_eq hnc hrowLt hncLe hcLt
                                                  have hcc2 := idx5_eq hnc hcolLt hncLe hcLt
                                                  have hrc2Lt := idx5_lt hnc hrowLt hncLe hcLt
                                                  have hcc2Lt := idx5_lt hnc hcolLt hncLe hcLt
                                                  sym =>
                                                    fsteps_nogrp
                                                    · tactic => exact dec_sub hc1 hcLt
                                                    · tactic =>
                                                        refine ⟨inc_le hc1 hcLt, _, ?_,
                                                          by assumption⟩
                                                        exact Eq.trans (by assumption) ha4
                                              · ftactic =>
                                                  sym =>
                                                    fsteps_nogrp
                                                    · tactic => exact dec_sub hrow1 hrowLt
                                                    · tactic =>
                                                        refine ⟨inc_le hrow1 hrowLt, a4, _, ha4, ?_,
                                                          by assumption⟩
                                                        exact Eq.trans (by assumption) hb3
                                  · ftactic =>
                                      sym =>
                                        fsteps_nogrp
                                        · tactic => exact dec_sub hcol1 hcolLt
                                        · tactic =>
                                            exact ⟨inc_le hcol1 hcolLt, a3, b3, ha3, hb3, hm3⟩
                      · sym =>
                          fsteps_nogrp
                          · ftactic =>
                              refine wp_loop_inv (ts := [i64]) (fun (c, ()) m2 => c.toNat ≤ ncn ∧
                                  ∃ a2, a2.length = 40 ∧
                                    (array64 aPtr a2 ⋆ (array64 bPtr b1 ⋆ Rrest)) m2)
                                (fun (c, ()) _ => ncn - c.toNat) (fun Jc hJc => ?_)
                                (fun Jc (c, ()) m2 hinvc ihc => ?_)
                              · sym => fsteps; tactic => exact ⟨hcolLe, a1, ha1, hm1⟩
                              · rcases hinvc with ⟨hcLe, a2, ha2, hm2⟩
                                sym =>
                                  fstep; fstep
                                  · ftactic =>
                                      have hcLt : c.toNat < ncn := hnc ▸ by assumption
                                      have hc1 := bv_inc_le5 hcLt hncLe
                                      have hcc2 := idx5_eq hnc hcolLt hncLe hcLt
                                      have hpc2 := idx5_eq hnc hpivLt hncLe hcLt
                                      have hcc2Lt := idx5_lt hnc hcolLt hncLe hcLt
                                      have hpc2Lt := idx5_lt hnc hpivLt hncLe hcLt
                                      sym =>
                                        fsteps_nogrp
                                        · tactic => exact dec_sub hc1 hcLt
                                        · tactic =>
                                            refine ⟨inc_le hc1 hcLt, _, ?_, by assumption⟩
                                            exact Eq.trans (by assumption)
                                              (Eq.trans (by assumption) ha2)
                                  · ftactic =>
                                      sym =>
                                        fsteps_nogrp
                                        tactic =>
                                          refine ⟨a2, _, ha2, ?_, by assumption⟩
                                          exact Eq.trans (by assumption)
                                            (Eq.trans (by assumption) hb1)
                          · tactic => exact ⟨a1, b1, ha1, hb1, hm1⟩
      · ftactic =>
          have hmBack : (array64 outPtr ows0 ⋆ (array64 kapPtr kap0 ⋆ (array64 wbPtr wbWs ⋆
              (array64 colsPtr colsWs ⋆ (array64 aPtr a1 ⋆ (array64 bPtr b1 ⋆ R)))))) m1 := by
            dsimp only [Rrest] at hm1; fperm hm1
          have hQBack : ∀ (ok : Bool) (owsU kapU : List (BitVec 64)) (mU : Mem 64),
              owsU.length = outLen → kapU.length = kapLen →
              (array64 outPtr owsU ⋆ (array64 kapPtr kapU ⋆ (array64 wbPtr wbWs ⋆
                (array64 colsPtr colsWs ⋆ (array64 aPtr a1 ⋆ (array64 bPtr b1 ⋆ R)))))) mU →
              Q (ok, ()) mU := fun ok owsU kapU mU howsU hkapU hmU =>
            hQ ok owsU a1 b1 kapU mU howsU ha1 hb1 hkapU (by fperm hmU)
          fsplit_wp (smooth_back_wp hLn hLnLe hOutGe hnc hncLe hkapGe howsL hwbL hcolsL
            ha1 hb1 hkapL hmBack hQBack)
private theorem smooth_build_ab_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {outPtr wbPtr LBV ncBV uPtr colsPtr aPtr bPtr kapPtr tDead : BitVec 64}
    {Ln ncn outLen kapLen : Nat}
    {ows0 wbWs uWs colsWs aWs0 bWs0 kap0 : List (BitVec 64)} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hLn : LBV.toNat = Ln) (hLnLe : Ln ≤ 65) (hOutGe : Ln ≤ outLen)
    (hnc : ncBV.toNat = ncn) (hncLe : ncn ≤ 5) (hkapGe : 70 ≤ kapLen)
    (howsL : ows0.length = outLen) (hwbL : wbWs.length = 68) (huL : uWs.length = 68)
    (hcolsL : colsWs.length = 344) (haL0 : aWs0.length = 40) (hbL0 : bWs0.length = 10)
    (hkapL : kap0.length = kapLen)
    (hm0 : (array64 aPtr aWs0 ⋆ (array64 bPtr bWs0 ⋆ (array64 wbPtr wbWs ⋆
      (array64 uPtr uWs ⋆ (array64 colsPtr colsWs ⋆ (array64 outPtr ows0 ⋆
        (array64 kapPtr kap0 ⋆ R))))))) m0)
    (hQ : ∀ (ok : Bool) (owsU aU bU kapU : List (BitVec 64)) (mU : Mem 64),
      owsU.length = outLen → aU.length = 40 → bU.length = 10 → kapU.length = kapLen →
      (array64 aPtr aU ⋆ (array64 bPtr bU ⋆ (array64 wbPtr wbWs ⋆
        (array64 uPtr uWs ⋆ (array64 colsPtr colsWs ⋆ (array64 outPtr owsU ⋆
          (array64 kapPtr kapU ⋆ R))))))) mU →
      Q (ok, ()) mU) :
    wp Γ Q X (smoothBuildABSub outPtr wbPtr LBV ncBV uPtr colsPtr aPtr bPtr kapPtr tDead) m0 := by
  unfold smoothBuildABSub; have h0n : (0 : BitVec 64).toNat = 0 := rfl
  let Rro : Mem 64 → Prop := array64 wbPtr wbWs ⋆ (array64 uPtr uWs ⋆ (array64 colsPtr colsWs ⋆
      (array64 outPtr ows0 ⋆ (array64 kapPtr kap0 ⋆ R))))
  refine wp_loop_inv (ts := [i64, i64]) (fun (_, rowR, ()) m1 => rowR.toNat ≤ ncn ∧
      ∃ a1 b1, a1.length = 40 ∧ b1.length = 10 ∧ (array64 aPtr a1 ⋆ (array64 bPtr b1 ⋆ Rro)) m1)
    (fun (_, rowR, ()) _ => ncn - rowR.toNat) (fun Jr hJr => ?_)
    (fun Jr (_, rowR, ()) m1 hinv1 ih1 => ?_)
  · sym => fsteps; tactic => exact ⟨Nat.zero_le _, aWs0, bWs0, haL0, hbL0, hm0⟩
  · rcases hinv1 with ⟨hrLe, a1, b1, ha1, hb1, hm1⟩
    sym =>
      fstep; fstep
      · ftactic =>
          have hrLt : rowR.toNat < ncn := hnc ▸ by assumption
          have hr1 := bv_inc_le5 hrLt hncLe
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_loop_inv (ts := [i64]) (fun (j, ()) m2 => j.toNat ≤ ncn ∧
                  ∃ a2, a2.length = 40 ∧ (array64 aPtr a2 ⋆ (array64 bPtr b1 ⋆ Rro)) m2)
                (fun (j, ()) _ => ncn - j.toNat) (fun Jj hJj => ?_)
                (fun Jj (j, ()) m2 hinv2 ih2 => ?_)
              · sym => fsteps; tactic => exact ⟨Nat.zero_le _, a1, ha1, hm1⟩
              · rcases hinv2 with ⟨hjLe, a2, ha2, hm2⟩
                sym =>
                  fstep; fstep
                  · ftactic =>
                      have hjLt : j.toNat < ncn := hnc ▸ by assumption
                      have hj1 := bv_inc_le5 hjLt hncLe; have hrjIdx := idx5_eq hnc hrLt hncLe hjLt
                      have hrjLt := idx5_lt hnc hrLt hncLe hjLt
                      sym =>
                        fsteps_nogrp
                        · tactic => exact dec_sub hj1 hjLt
                        · tactic =>
                            refine ⟨inc_le hj1 hjLt, _, ?_, by assumption⟩
                            exact Eq.trans (by assumption) ha2
                  · ftactic =>
                      refine wp_loop_inv (ts := [i64, f64, i64]) (fun (t, _, _, ()) m3 =>
                          t.toNat ≤ Ln ∧
                          ∃ a3, a3.length = 40 ∧ (array64 aPtr a3 ⋆ (array64 bPtr b1 ⋆ Rro)) m3)
                        (fun (t, _, _, ()) _ => Ln - t.toNat) (fun Jt hJt => ?_)
                        (fun Jt (t, br, _, ()) m3 hinv3 ih3 => ?_)
                      · sym => fsteps; tactic => exact ⟨Nat.zero_le _, a2, ha2, hm2⟩
                      · rcases hinv3 with ⟨htLe, a3, ha3, hm3⟩; dsimp only [Rro] at hm3
                        sym =>
                          fstep; fstep
                          · ftactic =>
                              have htLt : t.toNat < Ln := hLn ▸ by assumption
                              have ht1 := bv_inc_le65 htLt hLnLe
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine wp_loop_inv_same (ts := [f64, i64])
                                    (fun (_, pw, ()) => pw.toNat ≤ rowR.toNat + 1)
                                    (fun (_, pw, ()) => rowR.toNat + 1 - pw.toNat)
                                    (fun Jpw hJpw => ?_) (fun Jpw (u2r, pw, ()) hpwLe ihpw => ?_)
                                  · sym => fsteps; tactic => exact Nat.zero_le _
                                  · sym =>
                                      fstep; fstep
                                      · ftactic =>
                                          have hpwLt := Nat.lt_succ_of_le (by assumption)
                                          have hpw1 := bv_inc_le5 hpwLt (Nat.le_trans hrLt hncLe)
                                          sym =>
                                            fsteps_nogrp
                                            · tactic => exact dec_sub hpw1 hpwLt
                                            · tactic => exact inc_le hpw1 hpwLt
                                      · ftactic =>
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              refine wp_loop_inv (ts := [i64]) (fun (j, ()) m4 =>
                                                  j.toNat ≤ ncn ∧ ∃ a4, a4.length = 40 ∧
                                                    (array64 aPtr a4 ⋆ (array64 bPtr b1 ⋆ Rro)) m4)
                                                (fun (j, ()) _ => ncn - j.toNat)
                                                (fun Jj2 hJj2 => ?_)
                                                (fun Jj2 (j, ()) m4 hinv4 ih4 => ?_)
                                              · sym =>
                                                  fsteps
                                                  tactic => exact ⟨Nat.zero_le _, a3, ha3, hm3⟩
                                              · rcases hinv4 with ⟨hjLe2, a4, ha4, hm4⟩
                                                dsimp only [Rro] at hm4
                                                sym =>
                                                  fstep; fstep
                                                  · ftactic =>
                                                      have hjLt2 : j.toNat < ncn :=
                                                        hnc ▸ by assumption
                                                      have hj1 := bv_inc_le5 hjLt2 hncLe
                                                      have hrjIdx := idx5_eq hnc hrLt hncLe hjLt2
                                                      have hrjLt := idx5_lt hnc hrLt hncLe hjLt2
                                                      have hcolIdx :=
                                                        idx65_eq hLn hjLt2 hncLe hLnLe htLt
                                                      have hcolLt :=
                                                        idx65_lt hLn hjLt2 hncLe hLnLe htLt
                                                      sym =>
                                                        fsteps_nogrp
                                                        · tactic => exact dec_sub hj1 hjLt2
                                                        · tactic =>
                                                            refine ⟨inc_le hj1 hjLt2, _, ?_,
                                                              by assumption⟩
                                                            exact Eq.trans (by assumption) ha4
                                                  · ftactic =>
                                                      sym =>
                                                        fsteps_nogrp
                                                        · tactic => exact dec_sub ht1 htLt
                                                        · tactic =>
                                                            exact ⟨inc_le ht1 htLt, a4, ha4, hm4⟩
                          · ftactic =>
                              sym =>
                                fsteps_nogrp
                                · tactic => exact dec_sub hr1 hrLt
                                · tactic =>
                                    dsimp only [Rro]
                                    refine ⟨inc_le hr1 hrLt, a3, _, ha3, ?_, by assumption⟩
                                    exact Eq.trans (by assumption) hb1
      · ftactic =>
          have hmG : (array64 aPtr a1 ⋆ (array64 bPtr b1 ⋆ (array64 outPtr ows0 ⋆
              (array64 kapPtr kap0 ⋆ (array64 wbPtr wbWs ⋆
                (array64 colsPtr colsWs ⋆ (array64 uPtr uWs ⋆ R))))))) m1 := by
            dsimp only [Rro] at hm1; fperm hm1
          have hQG : ∀ (ok : Bool) (owsU aU bU kapU : List (BitVec 64)) (mU : Mem 64),
              owsU.length = outLen → aU.length = 40 → bU.length = 10 → kapU.length = kapLen →
              (array64 aPtr aU ⋆ (array64 bPtr bU ⋆ (array64 outPtr owsU ⋆
                (array64 kapPtr kapU ⋆ (array64 wbPtr wbWs ⋆
                  (array64 colsPtr colsWs ⋆ (array64 uPtr uWs ⋆ R))))))) mU →
              Q (ok, ()) mU := fun ok owsU aU bU kapU mU howsU haU hbU hkapU hmU =>
            hQ ok owsU aU bU kapU mU howsU haU hbU hkapU (by fperm hmU)
          fsplit_wp (smooth_gauss_wp hLn hLnLe hOutGe hnc hncLe hkapGe howsL hwbL hcolsL
            ha1 hb1 hkapL hmG hQG)
private theorem smooth_fill_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hExp : Γ.Has "bwen_sc_exp" bwenScExpSpec)
    (hSinCos : Γ.Has "bwen_sc_sin_cos" bwenScSinCosSpec)
    {mBV alpha isMs1 outPtr scrPtr LBV cycles ncBV : BitVec 64}
    {Ln ncn outLen swsLen : Nat}
    {ows0 sws0 : List (BitVec 64)} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hLn : LBV.toNat = Ln) (hLnLe : Ln ≤ 65) (hOutGe : Ln ≤ outLen)
    (hnc : ncBV.toNat = ncn) (hncLe : ncn ≤ 5) (hSwsGe : 600 ≤ swsLen)
    (howsL : ows0.length = outLen) (hswsL : sws0.length = swsLen)
    (hm0 : (array64 outPtr ows0 ⋆ array64 scrPtr sws0 ⋆ R) m0)
    (hQ : ∀ (ok : Bool) (owsU swsU : List (BitVec 64)) (mU : Mem 64),
      owsU.length = outLen → swsU.length = swsLen →
      (array64 outPtr owsU ⋆ array64 scrPtr swsU ⋆ R) mU → Q (ok, ()) mU) :
    wp Γ Q X (smoothFillSub mBV alpha isMs1 outPtr scrPtr LBV cycles ncBV) m0 := by
  unfold smoothFillSub; have h0n : (0 : BitVec 64).toNat = 0 := rfl
  have hsws600 : 600 ≤ sws0.length := hswsL.symm ▸ hSwsGe
  have hscrSplit := array64_split6 scrPtr sws0 68 68 344 40 10 (Nat.le_trans (by decide) hsws600)
  let wb0 := sws0.take 68; let u0 := (sws0.drop 68).take 68
  let cols0 := (sws0.drop (68 + 68)).take 344; let a0 := (sws0.drop (68 + 68 + 344)).take 40
  let b0 := (sws0.drop (68 + 68 + 344 + 40)).take 10
  let kap0 := sws0.drop (68 + 68 + 344 + 40 + 10)
  have hwbL0 : wb0.length = 68 := List.length_take_of_le (Nat.le_trans (by decide) hsws600)
  have huL0 : u0.length = 68 := len_drop_take (Nat.le_trans (by decide) hsws600)
  have hcolsL0 : cols0.length = 344 := len_drop_take (Nat.le_trans (by decide) hsws600)
  have haL0 : a0.length = 40 := len_drop_take (Nat.le_trans (by decide) hsws600)
  have hbL0 : b0.length = 10 := len_drop_take (Nat.le_trans (by decide) hsws600)
  have hkapL0 : kap0.length = swsLen - 530 := hswsL ▸ List.length_drop
  have hkapGe : 70 ≤ swsLen - 530 := Nat.le_sub_of_add_le' hSwsGe
  have huAddr : scrPtr + BitVec.ofNat 64 (8 * 68) = scrPtr + 68 * 8 := rfl
  have hcolsAddr : scrPtr + BitVec.ofNat 64 (8 * (68 + 68)) = scrPtr + 136 * 8 := rfl
  have haAddr : scrPtr + BitVec.ofNat 64 (8 * (68 + 68 + 344)) = scrPtr + 480 * 8 := rfl
  have hbAddr : scrPtr + BitVec.ofNat 64 (8 * (68 + 68 + 344 + 40)) = scrPtr + 520 * 8 := rfl
  have hkapAddr : scrPtr + BitVec.ofNat 64 (8 * (68 + 68 + 344 + 40 + 10)) = scrPtr + 530 * 8 := rfl
  let Rtail : Mem 64 → Prop := array64 (scrPtr + 480 * 8) a0 ⋆ (array64 (scrPtr + 520 * 8) b0 ⋆
    (array64 (scrPtr + 530 * 8) kap0 ⋆ (array64 outPtr ows0 ⋆ R)))
  have hm0Sep : (array64 scrPtr wb0 ⋆ (array64 (scrPtr + 68 * 8) u0 ⋆
      (array64 (scrPtr + 136 * 8) cols0 ⋆ Rtail))) m0 := by
    rw [hscrSplit, huAddr, hcolsAddr, haAddr, hbAddr, hkapAddr] at hm0
    dsimp only [Rtail]; fperm hm0
  have hRejoin : ∀ (ok : Bool) (owsU wbU uU colsU aU bU kapU : List (BitVec 64)) (mU : Mem 64),
      owsU.length = outLen → wbU.length = 68 → uU.length = 68 → colsU.length = 344 →
      aU.length = 40 → bU.length = 10 → kapU.length = swsLen - 530 →
      (array64 scrPtr wbU ⋆ (array64 (scrPtr + 68 * 8) uU ⋆ (array64 (scrPtr + 136 * 8) colsU ⋆
        (array64 (scrPtr + 480 * 8) aU ⋆ (array64 (scrPtr + 520 * 8) bU ⋆
          (array64 (scrPtr + 530 * 8) kapU ⋆ (array64 outPtr owsU ⋆ R))))))) mU →
      Q (ok, ()) mU := by
    intro ok owsU wbU uU colsU aU bU kapU mU howsU hwbU huU hcolsU haU hbU hkapU hmU
    refine hQ ok owsU (wbU ++ uU ++ colsU ++ aU ++ bU ++ kapU) mU howsU
      (by simp only [List.length_append, hwbU, huU, hcolsU, haU, hbU, hkapU]
          exact Nat.add_sub_of_le (Nat.le_trans (by decide) hSwsGe)) ?_
    rw [← array64_join6 scrPtr wbU uU colsU aU bU kapU hwbU huU hcolsU haU hbU,
      huAddr, hcolsAddr, haAddr, hbAddr, hkapAddr]; fperm hmU
  clear hm0 hscrSplit
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64]) (fun (t, ()) m1 => t.toNat ≤ Ln ∧
          ∃ wb1 u1 cols1, wb1.length = 68 ∧ u1.length = 68 ∧ cols1.length = 344 ∧
            (array64 scrPtr wb1 ⋆ (array64 (scrPtr + 68 * 8) u1 ⋆
              (array64 (scrPtr + 136 * 8) cols1 ⋆ Rtail))) m1)
        (fun (t, ()) _ => Ln - t.toNat) (fun Jt hJt => ?_) (fun Jt (t, ()) m1 hinv1 ih1 => ?_)
      · sym => fsteps; tactic => exact ⟨Nat.zero_le _, wb0, u0, cols0, hwbL0, huL0, hcolsL0, hm0Sep⟩
      · rcases hinv1 with ⟨htLe, wb1, u1, cols1, hwb1, hu1, hcols1, hm1⟩
        sym =>
          fstep; fstep
          · ftactic =>
              have htLt : t.toNat < Ln := hLn ▸ by assumption
              have ht1 := bv_inc_le65 htLt hLnLe
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_same_uncond (fun _ _ => ?_) (fun _ hJw => ?_)
                  · sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join_same_uncond (fun _ _ => ?_) (fun _ hJs => ?_)
                        · sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_loop_inv (ts := [i64]) (fun (j, ()) m2 => j.toNat ≤ ncn ∧
                                  ∃ wb2 u2 cols2, wb2.length = 68 ∧ u2.length = 68 ∧
                                    cols2.length = 344 ∧ (array64 scrPtr wb2 ⋆
                                      (array64 (scrPtr + 68 * 8) u2 ⋆
                                        (array64 (scrPtr + 136 * 8) cols2 ⋆ Rtail))) m2)
                                (fun (j, ()) _ => ncn - j.toNat) (fun Jj hJj => ?_)
                                (fun Jj (j, ()) m2 hinv2 ih2 => ?_)
                              · sym =>
                                  fsteps
                                  tactic =>
                                    refine ⟨Nat.zero_le _, _, _, cols1, ?_, ?_, hcols1,
                                      by assumption⟩
                                    · exact Eq.trans (by assumption) hwb1
                                    · exact Eq.trans (by assumption) hu1
                              · rcases hinv2 with ⟨hjLe, wb2, u2, cols2, hwb2, hu2, hcols2, hm2⟩
                                sym =>
                                  fstep; fstep
                                  · ftactic =>
                                      have hjLt : j.toNat < ncn := hnc ▸ by assumption
                                      have hj1 := bv_inc_le5 hjLt hncLe
                                      have hcolIdx := idx65_eq hLn hjLt hncLe hLnLe htLt
                                      have hcolLt := idx65_lt hLn hjLt hncLe hLnLe htLt
                                      refine wp_join_same_uncond (fun _ _ => ?_) (fun _ hJq => ?_)
                                      · sym =>
                                          fsteps_nogrp; fcall hSinCos; fsteps_nogrp
                                          · tactic => exact dec_sub hj1 hjLt
                                          · tactic =>
                                              refine ⟨inc_le hj1 hjLt, wb2, u2, _, hwb2, hu2,
                                                ?_, by assumption⟩
                                              exact Eq.trans (by assumption) hcols2
                                      · sym => fsteps; all_goals tactic => exact hJq _
                                  · ftactic =>
                                      sym =>
                                        fsteps_nogrp
                                        · tactic => exact dec_sub ht1 htLt
                                        · tactic =>
                                            exact ⟨inc_le ht1 htLt, wb2, u2, cols2,
                                              hwb2, hu2, hcols2, hm2⟩
                        · sym =>
                            fsteps_nogrp; fcall hSinCos; fsteps
                            all_goals tactic => exact hJs _
                  · sym =>
                      fsteps_nogrp; fcall hExp; fsteps_nogrp; fcall hExp; fsteps_nogrp
                      fcall hExp; fsteps_nogrp; fcall hExp; fsteps_nogrp; fcall hExp; fsteps
                      all_goals tactic => exact hJw _
          · ftactic =>
              dsimp only [Rtail] at hm1
              sym =>
                fstep; fstep
                · ftactic =>
                    refine wp_loop_inv_same (ts := [i64, f64]) (fun (t, _, ()) => t.toNat ≤ Ln)
                      (fun (t, _, ()) => Ln - t.toNat) (fun Jz hJz => ?_)
                      (fun Jz (t, s, ()) htLeZ ihz => ?_)
                    · sym => fsteps; tactic => exact Nat.zero_le _
                    · sym =>
                        fsteps_nogrp
                        · tactic => exact dec_sub_65 (hLn ▸ by assumption) hLnLe
                        · tactic => exact inc_le_65 (hLn ▸ by assumption) hLnLe
                        · tactic =>
                            exact hRejoin false ows0 wb1 u1 cols1 a0 b0 kap0 m1 howsL hwb1
                              hu1 hcols1 haL0 hbL0 hkapL0 hm1
                        · ftactic =>
                            refine wp_loop_inv (ts := [i64]) (fun (t, ()) m2 => t.toNat ≤ Ln ∧
                                ∃ ows2, ows2.length = outLen ∧
                                  (array64 scrPtr wb1 ⋆ (array64 (scrPtr + 68 * 8) u1 ⋆
                                    (array64 (scrPtr + 136 * 8) cols1 ⋆
                                      (array64 (scrPtr + 480 * 8) a0 ⋆
                                        (array64 (scrPtr + 520 * 8) b0 ⋆
                                          (array64 (scrPtr + 530 * 8) kap0 ⋆
                                            (array64 outPtr ows2 ⋆ R))))))) m2)
                              (fun (t, ()) _ => Ln - t.toNat) (fun Jo hJo => ?_)
                              (fun Jo (t, ()) m2 hinvO ihO => ?_)
                            · sym => fsteps; tactic => exact ⟨Nat.zero_le _, ows0, howsL, hm1⟩
                            · rcases hinvO with ⟨htLeO, ows2, hows2, hm2⟩
                              sym =>
                                fsteps_nogrp
                                · tactic => exact dec_sub_65 (hLn ▸ by assumption) hLnLe
                                · tactic =>
                                    refine ⟨inc_le_65 (hLn ▸ by assumption) hLnLe, _, ?_,
                                      by assumption⟩
                                    exact Eq.trans (by assumption) hows2
                                · tactic =>
                                    exact hRejoin true ows2 wb1 u1 cols1 a0 b0 kap0 m2
                                      hows2 hwb1 hu1 hcols1 haL0 hbL0 hkapL0 hm2
                · ftactic =>
                    have hmAB : (array64 (scrPtr + 480 * 8) a0 ⋆ (array64 (scrPtr + 520 * 8) b0 ⋆
                        (array64 scrPtr wb1 ⋆ (array64 (scrPtr + 68 * 8) u1 ⋆
                          (array64 (scrPtr + 136 * 8) cols1 ⋆ (array64 outPtr ows0 ⋆
                            (array64 (scrPtr + 530 * 8) kap0 ⋆ R))))))) m1 := by
                      fperm hm1
                    have hQAB : ∀ (ok : Bool) (owsU aU bU kapU : List (BitVec 64)) (mU : Mem 64),
                        owsU.length = outLen → aU.length = 40 → bU.length = 10 →
                        kapU.length = swsLen - 530 →
                        (array64 (scrPtr + 480 * 8) aU ⋆ (array64 (scrPtr + 520 * 8) bU ⋆
                          (array64 scrPtr wb1 ⋆ (array64 (scrPtr + 68 * 8) u1 ⋆
                            (array64 (scrPtr + 136 * 8) cols1 ⋆ (array64 outPtr owsU ⋆
                              (array64 (scrPtr + 530 * 8) kapU ⋆ R))))))) mU →
                        Q (ok, ()) mU := fun ok owsU aU bU kapU mU howsU haU hbU hkapU hmU =>
                      hRejoin ok owsU wb1 u1 cols1 aU bU kapU mU howsU hwb1 hu1 hcols1 haU hbU hkapU
                        (by fperm hmU)
                    fsplit_wp (smooth_build_ab_wp hLn hLnLe hOutGe hnc hncLe hkapGe howsL
                      hwb1 hu1 hcols1 haL0 hbL0 hkapL0 hmAB hQAB)

public theorem bwen_sc_ms_smooth_kernel_wp (Γ : Env) (hExp : Γ.Has "bwen_sc_exp" bwenScExpSpec)
    (hSinCos : Γ.Has "bwen_sc_sin_cos" bwenScSinCosSpec) :
    ∀ xs m Q X, bwenScMsSmoothKernelSpec xs m Q X →
      Func.wp Γ bwen_sc_ms_smooth_kernel_body xs m Q X := by
  rintro ⟨mW, deg, alpha, isMs1, outPtr, scrPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp bwen_sc_ms_smooth_kernel_body
  sym =>
    fsteps_nogrp
    · tactic => exact hSpec.1 (Or.inl (by assumption))
    · tactic => exact hSpec.1 (Or.inr (Or.inl (by assumption)))
    · tactic => exact hSpec.1 (Or.inr (Or.inr (by assumption)))
    · ftactic =>
        have hOutNe : outPtr ≠ 0#64 := by assumption
        have hScrNe : scrPtr ≠ 0#64 := by assumption
        have hMle32 : mW.toNat ≤ 32 := Nat.le_of_not_lt (by assumption)
        obtain ⟨ows0, sws0, R, hm0, howsLen, hswsLen, hQ⟩ := hSpec.2 hOutNe hScrNe hMle32
        clear hSpec
        sym =>
          fsteps_nogrp
          tactic => exact hQ true _ sws0 _ (by assumption) rfl (by fperm ‹_›)
    · ftactic =>
        have hOutNe : outPtr ≠ 0#64 := by assumption
        have hScrNe : scrPtr ≠ 0#64 := by assumption
        have hMle32 : mW.toNat ≤ 32 := Nat.le_of_not_lt (by assumption)
        obtain ⟨ows0, sws0, R, hm0, howsLen, hswsLen, hQ⟩ := hSpec.2 hOutNe hScrNe hMle32
        clear hSpec
        refine wp_join_same_uncond (fun _ _ => ?_) (fun _ hJ1 => ?_)
        · refine wp_join_same_uncond (fun _ _ => ?_) (fun _ hJ2 => ?_)
          · refine wp_join_same_uncond (fun _ _ => ?_) (fun _ hJ3 => ?_)
            · refine wp_join_same_uncond (fun _ _ => ?_) (fun _ hJ4 => ?_)
              · refine wp_join_same_uncond (fun _ _ => ?_) (fun _ hJ5 => ?_)
                · have hLtoNat := mul2_add1_toNat hMle32
                  have hLnLe : 2 * mW.toNat + 1 ≤ 65 :=
                    Nat.add_le_add_right (Nat.mul_le_mul_left 2 hMle32) 1
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hQsm : ∀ (ok : Bool) (owsU : List (BitVec 64)) (mU : Mem 64),
                            owsU.length = ows0.length →
                            (array64 outPtr owsU ⋆ (array64 scrPtr sws0 ⋆ R)) mU →
                            Q (ok, ()) mU := fun ok owsU mU howsU hmU =>
                          hQ ok owsU sws0 mU howsU rfl (by fperm hmU)
                        have hm0Sm : (array64 outPtr ows0 ⋆ (array64 scrPtr sws0 ⋆ R)) m := by
                          fperm hm0
                        fsplit_wp (smooth_small_m_wp hExp hSinCos hLtoNat hLnLe howsLen
                          rfl hm0Sm hQsm)
                    · ftactic =>
                        refine wp_join_same_uncond (fun _ _ => ?_) (fun _ hJc => ?_)
                        · refine wp_join_same_uncond (fun _ _ => ?_) (fun _ hJn => ?_)
                          · refine wp_join_same (ts := [i64]) (fun (nc, ()) => nc.toNat ≤ 5)
                              (fun _ (nc, ()) hncLe => ?_) (fun _ hJ5c => ?_)
                            · fsplit_wp (smooth_fill_wp hExp hSinCos hLtoNat hLnLe howsLen
                                rfl hncLe hswsLen rfl rfl hm0 hQ)
                            · sym =>
                                fsteps_nogrp
                                · tactic => exact Nat.le_refl 5
                                · tactic => exact Nat.le_of_not_lt (by assumption)
                          · sym => fsteps; all_goals tactic => exact hJn _
                        · sym => fsteps; all_goals tactic => exact hJc _
                · sym => fsteps; all_goals tactic => exact hJ5 _
              · sym => fsteps; all_goals tactic => exact hJ4 _
            · sym => fsteps; all_goals tactic => exact hJ3 _
          · sym => fsteps; all_goals tactic => exact hJ2 _
        · sym => fsteps; all_goals tactic => exact hJ1 _

#assert_std3 bwen_sc_exp_wp
#assert_std3 bwen_sc_sin_cos_wp
#assert_std3 bwen_sc_sort_f64_wp
#assert_std3 bwen_sc_ms_smooth_kernel_wp
#assert_std3 bwen_sc_ms_deriv_kernels_wp

end

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.BuilderScalar
