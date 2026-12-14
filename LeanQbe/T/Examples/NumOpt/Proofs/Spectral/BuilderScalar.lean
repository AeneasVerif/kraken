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

public theorem bwen_sc_sort_f64_wp (Γ : Env) :
    ∀ xs m Q X, bwenScSortF64Spec xs m Q X → Func.wp Γ bwen_sc_sort_f64_body xs m Q X := by
  rintro ⟨arrPtr, n, ⟨⟩⟩ m Q X ⟨hEarly, hMain⟩
  unfold Func.wp bwen_sc_sort_f64_body
  have h0n : (0 : BitVec 64).toNat = 0 := rfl
  have h1n : (1 : BitVec 64).toNat = 1 := rfl
  sym =>
    fsteps_nogrp
    · tactic => exact Or.inl (by assumption)
    · tactic => exact Or.inr (by omega)
    · ftactic =>
        have hArrNe : arrPtr ≠ 0#64 := by assumption
        have hNgt1 : 1 < n.toNat := by omega
        obtain ⟨hnMax, ws0, R, hm0, hlen0, hQ⟩ := hMain hArrNe hNgt1
        refine wp_loop_inv (ts := [i64])
          (fun (gap, ()) m1 =>
            gap.toNat ≤ n.toNat ∧
            ∃ ws : List (BitVec 64), ws.length = n.toNat ∧ (array64 arrPtr ws ⋆ R) m1)
          (fun (gap, ()) _ => gap.toNat)
          (fun Jt hJt => ?_) (fun Jt (gap, ()) m1 hinv1 ih1 => ?_)
        · sym =>
            fsteps
            tactic =>
              have hsh : (n >>> (1 : Nat)).toNat = n.toNat / 2 := bv64_ushr1_toNat n
              exact ⟨by omega, ws0, hlen0, hm0⟩
        · rcases hinv1 with ⟨hgapLe, ws1, hlen1, hm1⟩
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hgapPos : 0 < gap.toNat := by omega
                refine wp_loop_inv (ts := [i64])
                  (fun (i, ()) m2 =>
                    i.toNat ≤ n.toNat ∧
                    ∃ ws : List (BitVec 64), ws.length = n.toNat ∧ (array64 arrPtr ws ⋆ R) m2)
                  (fun (i, ()) _ => n.toNat - i.toNat)
                  (fun J2 hJ2 => ?_) (fun J2 (i, ()) m2 hinv2 ih2 => ?_)
                · sym => fsteps; tactic => exact ⟨hgapLe, ws1, hlen1, hm1⟩
                · rcases hinv2 with ⟨hiLe, ws2, hlen2, hm2⟩
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hiLt : i.toNat < n.toNat := by omega
                        bv_inc1 i as hi1
                        refine wp_loop_inv (ts := [i64])
                          (fun (j, ()) m3 =>
                            j.toNat < n.toNat ∧
                            ∃ ws : List (BitVec 64),
                              ws.length = n.toNat ∧ (array64 arrPtr ws ⋆ R) m3)
                          (fun (j, ()) _ => j.toNat)
                          (fun J3 hJ3 => ?_) (fun J3 (j, ()) m3 hinv3 ih3 => ?_)
                        · sym => fsteps; tactic => exact ⟨hiLt, ws2, hlen2, hm2⟩
                        · rcases hinv3 with ⟨hjLt, ws3, hlen3, hm3⟩
                          refine wp_join0_same_unit (fun Jex => ?_) (fun Jex hJex => ?_)
                          · sym =>
                              fsteps_nogrp
                              · tactic => rw [hi1]; omega
                              · tactic =>
                                  refine ⟨by rw [hi1]; omega, _, ?_, by assumption⟩; omega
                          · sym =>
                              fstep; fstep
                              · ftactic =>
                                  have hge : gap.toNat ≤ j.toNat := by omega
                                  have hsub : (j - gap).toNat = j.toNat - gap.toNat :=
                                    BitVec.toNat_sub_of_le (BitVec.le_def.mpr hge)
                                  sym =>
                                    fsteps_nogrp
                                    · tactic => rw [hsub]; omega
                                    · tactic =>
                                        refine ⟨by rw [hsub]; omega, _, ?_, by assumption⟩; omega
                              · tactic => exact hJex
                    · tactic =>
                        have hsh : (gap >>> (1 : Nat)).toNat = gap.toNat / 2 :=
                          bv64_ushr1_toNat gap
                        omega
                    · tactic =>
                        have hsh : (gap >>> (1 : Nat)).toNat = gap.toNat / 2 :=
                          bv64_ushr1_toNat gap
                        exact ⟨by omega, ws2, hlen2, hm2⟩
            · tactic => exact hQ ws1 m1 hlen1 hm1

/-! ## 4. Shared Array-Slice & BitVec Helpers for Part-B Kernel Builders -/

private theorem bv64_inc_small (t : BitVec 64) (h : t.toNat < 1000) :
    (t + 1).toNat = t.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_mul_add_small (a b c : BitVec 64)
    (h : a.toNat * b.toNat + c.toNat < 1000) :
    (a * b + c).toNat = a.toNat * b.toNat + c.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem mul5_add_lt {r nc c : Nat} (hr : r < nc) (hnc : nc ≤ 5) (hc : c < nc) :
    r * nc + c < 25 := by
  have h1 : r * nc ≤ 4 * 5 := Nat.mul_le_mul (by omega) hnc
  omega

private theorem mul65_add_lt {j L t : Nat} (hj : j < 5) (hL : L ≤ 65) (ht : t < L) :
    j * L + t < 325 := by
  have h1 : j * L ≤ 4 * 65 := Nat.mul_le_mul (by omega) hL
  omega

private theorem bv64_add_const_toNat (x : BitVec 64) (c : Nat)
    (h : x.toNat + c < 2 ^ 64) : (x + BitVec.ofNat 64 c).toNat = x.toNat + c := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem bv64_mul_toNat_small (a b : BitVec 64) (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]

private theorem array64_split3_out (p : BitVec 64) (xs : List (BitVec 64)) (L : Nat)
    (hL : 3 * L ≤ xs.length) :
    array64 p xs =
      (array64 p (xs.take L) ⋆
        array64 (p + BitVec.ofNat 64 (8 * L)) ((xs.drop L).take L) ⋆
        array64 (p + BitVec.ofNat 64 (8 * (2 * L))) ((xs.drop (2 * L)).take L) ⋆
        array64 (p + BitVec.ofNat 64 (8 * (3 * L))) (xs.drop (3 * L))) := by
  rw [array64_split_at p xs L (by omega),
    array64_split_add p (xs.drop L) L L (by simp only [List.length_drop]; omega),
    List.drop_drop, show L + L = 2 * L by omega,
    array64_split_add p (xs.drop (2 * L)) (2 * L) L (by simp only [List.length_drop]; omega),
    List.drop_drop, show 2 * L + L = 3 * L by omega]
  sep_perm

private theorem array64_join3_out (p : BitVec 64) {L : Nat}
    (l0 l1 l2 l3 : List (BitVec 64))
    (h0 : l0.length = L) (h1 : l1.length = L) (h2 : l2.length = L) :
    (array64 p l0 ⋆
      array64 (p + BitVec.ofNat 64 (8 * L)) l1 ⋆
      array64 (p + BitVec.ofNat 64 (8 * (2 * L))) l2 ⋆
      array64 (p + BitVec.ofNat 64 (8 * (3 * L))) l3) =
      array64 p (l0 ++ l1 ++ l2 ++ l3) := by
  rw [array64_append, array64_append, array64_append]
  simp only [List.length_append, h0, h1, h2, show L + L = 2 * L by omega,
    show 2 * L + L = 3 * L by omega, sep_assoc]

private theorem array64_split3_scr (p : BitVec 64) (xs : List (BitVec 64))
    (h : 700 ≤ xs.length) :
    array64 p xs =
      (array64 p (xs.take 600) ⋆
        array64 (p + BitVec.ofNat 64 (8 * 600)) ((xs.drop 600).take 100) ⋆
        array64 (p + BitVec.ofNat 64 (8 * 700)) (xs.drop 700)) := by
  rw [array64_split_at p xs 600 (by omega),
    array64_split_add p (xs.drop 600) 600 100 (by simp only [List.length_drop]; omega),
    List.drop_drop]
  sep_perm

private theorem array64_join3_scr (p : BitVec 64) (s0 s1 s2 : List (BitVec 64))
    (h0 : s0.length = 600) (h1 : s1.length = 100) :
    (array64 p s0 ⋆
      array64 (p + BitVec.ofNat 64 (8 * 600)) s1 ⋆
      array64 (p + BitVec.ofNat 64 (8 * 700)) s2) =
      array64 p (s0 ++ s1 ++ s2) := by
  rw [array64_append, array64_append]
  simp only [List.length_append, h0, h1, sep_assoc]

/-! ## 5. `bwen_sc_ms_deriv_kernels` (`c0_subexpr!`-Sliced Phases) -/

private c0_subexpr! derivLoops13Sub from bwen_sc_ms_deriv_kernels_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzT, to_jnz 1, jnzF,
   to_call "bwen_sc_ms_smooth_kernel", callSkip 1, to_jnz 1, jnzT,
   to_call "bwen_sc_ms_smooth_kernel", callSkip 1, to_jnz 1, jnzT]

private c0_subexpr! derivLoop4Sub from derivLoops13Sub at
  [to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF]

private c0_subexpr! derivNormSub from derivLoop4Sub at
  [to_group 1, body 0, to_jnz 1, jnzF]

private theorem deriv_norm_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {dx mBV LBV k1Ptr k2Ptr wpPtr tDead s1 sk2 swp : BitVec 64}
    {Ln wpLen : Nat} {k1W k2W wpW : List (BitVec 64)} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hLn : LBV.toNat = Ln) (hLnLe : Ln ≤ 65) (hwpGe : 324 ≤ wpLen)
    (hk1L : k1W.length = Ln) (hk2L : k2W.length = Ln) (hwpL : wpW.length = wpLen)
    (hm0 : (array64 k1Ptr k1W ⋆ (array64 k2Ptr k2W ⋆ (array64 wpPtr wpW ⋆ R))) m0)
    (hQ : ∀ (k1U k2U : List (BitVec 64)) (mU : Mem 64),
      k1U.length = Ln → k2U.length = Ln →
      (array64 k1Ptr k1U ⋆ (array64 k2Ptr k2U ⋆ (array64 wpPtr wpW ⋆ R))) mU → Q (true, ()) mU) :
    wp Γ Q X (derivNormSub dx mBV LBV k1Ptr k2Ptr wpPtr tDead s1 sk2 swp) m0 := by
  unfold derivNormSub
  have h0n : (0 : BitVec 64).toNat = 0 := rfl
  -- if (iv_abs(s1) > 1e-30) { Loop 5: normalize k1 }
  refine wp_join_group (ts := [i64])
    (fun _ m5 => ∃ k1X, k1X.length = Ln ∧
      (array64 k1Ptr k1X ⋆ (array64 k2Ptr k2W ⋆ (array64 wpPtr wpW ⋆ R))) m5)
    (fun _ _ m5 h5 => ?_) (fun _ hJ5 => ?_)
  · rcases h5 with ⟨k1X, hk1X, hm5⟩
    sym =>
      fsteps_nogrp
      ftactic =>
        -- Loop 6: corr & s2
        refine wp_loop_inv (ts := [i64, f64])
          (fun (t, _, ()) mL6 =>
            t.toNat ≤ Ln ∧
            ∃ k2X, k2X.length = Ln ∧
              (array64 k1Ptr k1X ⋆ (array64 k2Ptr k2X ⋆ (array64 wpPtr wpW ⋆ R))) mL6)
          (fun (t, _, ()) _ => Ln - t.toNat)
          (fun J6 hJ6 => ?_) (fun J6 (t, _, ()) mL6 hinv6 ih6 => ?_)
        · sym => fsteps; tactic => exact ⟨by omega, k2W, hk2L, hm5⟩
        · rcases hinv6 with ⟨htLe6, k2X, hk2X, hmL6⟩
          sym =>
            fsteps_nogrp
            · tactic =>
                have ht1 := bv64_inc_small t (by omega)
                rw [ht1]; omega
            · tactic =>
                have ht1 := bv64_inc_small t (by omega)
                refine ⟨by rw [ht1]; omega, _, ?_, by assumption⟩; omega
            · ftactic =>
                -- if (iv_abs(s2) > 1e-30) { Loop 7: normalize k2 }
                refine wp_join_group (ts := [i64])
                  (fun _ m7 => ∃ k2Y, k2Y.length = Ln ∧
                    (array64 k1Ptr k1X ⋆ (array64 k2Ptr k2Y ⋆ (array64 wpPtr wpW ⋆ R))) m7)
                  (fun _ _ m7 h7 => ?_) (fun _ hJ7 => ?_)
                · rcases h7 with ⟨k2Y, hk2Y, hm7⟩
                  sym => fsteps; tactic => exact hQ k1X k2Y m7 hk1X hk2Y hm7
                · sym =>
                    fsteps_nogrp
                    · ftactic =>
                        refine wp_loop_inv (ts := [i64])
                          (fun (t, ()) mL7 =>
                            t.toNat ≤ Ln ∧
                            ∃ k2Y, k2Y.length = Ln ∧
                              (array64 k1Ptr k1X ⋆ (array64 k2Ptr k2Y ⋆ (array64 wpPtr wpW ⋆ R)))
                                mL7)
                          (fun (t, ()) _ => Ln - t.toNat)
                          (fun J7 hJ7 => ?_) (fun J7 (t, ()) mL7 hinv7 ih7 => ?_)
                        · sym => fsteps; tactic => exact ⟨by omega, k2X, hk2X, hmL6⟩
                        · rcases hinv7 with ⟨htLe7, k2Y, hk2Y, hmL7⟩
                          sym =>
                            fsteps_nogrp
                            · tactic =>
                                have ht1 := bv64_inc_small t (by omega)
                                rw [ht1]; omega
                            · tactic =>
                                have ht1 := bv64_inc_small t (by omega)
                                refine ⟨by rw [ht1]; omega, _, ?_, by assumption⟩; omega
                            · tactic => exact ⟨k2Y, hk2Y, hmL7⟩
                    · tactic => exact ⟨k2X, hk2X, hmL6⟩
  · sym =>
      fsteps_nogrp
      · ftactic =>
          refine wp_loop_inv (ts := [i64])
            (fun (t, ()) mL5 =>
              t.toNat ≤ Ln ∧
              ∃ k1X, k1X.length = Ln ∧
                (array64 k1Ptr k1X ⋆ (array64 k2Ptr k2W ⋆ (array64 wpPtr wpW ⋆ R))) mL5)
            (fun (t, ()) _ => Ln - t.toNat)
            (fun J5 hJ5 => ?_) (fun J5 (t, ()) mL5 hinv5 ih5 => ?_)
          · sym => fsteps; tactic => exact ⟨by omega, k1W, hk1L, hm0⟩
          · rcases hinv5 with ⟨htLe5, k1X, hk1X, hmL5⟩
            sym =>
              fsteps_nogrp
              · tactic =>
                  have ht1 := bv64_inc_small t (by omega)
                  rw [ht1]; omega
              · tactic =>
                  have ht1 := bv64_inc_small t (by omega)
                  refine ⟨by rw [ht1]; omega, _, ?_, by assumption⟩; omega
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
  unfold derivLoop4Sub
  have h0n : (0 : BitVec 64).toNat = 0 := rfl
  refine wp_loop_inv (ts := [i64, f64, f64, f64])
    (fun (t, _, _, _, ()) mL4 =>
      t.toNat ≤ Ln ∧
      ∃ wpW, wpW.length = wpLen ∧
        (array64 k1Ptr k1W ⋆ (array64 k2Ptr k2W ⋆ (array64 wpPtr wpW ⋆ R))) mL4)
    (fun (t, _, _, _, ()) _ => Ln - t.toNat)
    (fun J4 hJ4 => ?_) (fun J4 (t, s1, sk2, swp, ()) mL4 hinv4 ih4 => ?_)
  · sym => fsteps; tactic => exact ⟨by omega, wp0, hwpL, hm0⟩
  · rcases hinv4 with ⟨htLe4, wpW, hwpW, hmL4⟩
    sym =>
      fstep; fstep
      · ftactic =>
          have htLt4 : t.toNat < Ln := by omega
          have ht1 := bv64_inc_small t (by omega)
          sym =>
            fsteps_nogrp
            ftactic =>
              -- inlined bwen_sc_schmid_win
              refine wp_join_same_uncond (fun _ w => ?_) (fun _ hJ => ?_)
              · sym =>
                  fsteps_nogrp
                  ftactic =>
                    -- ternary (w > 1e-12) ? w : 1e-12
                    refine wp_join_same_uncond (fun _ _ => ?_) (fun _ hJt => ?_)
                    · sym =>
                        fsteps_nogrp
                        · tactic => rw [ht1]; omega
                        · tactic =>
                            refine ⟨by rw [ht1]; omega, _, ?_, by assumption⟩; omega
                    · sym => fsteps; all_goals tactic => exact hJt _
              · sym =>
                  fsteps_nogrp
                  fcall hExp; fsteps_nogrp
                  fcall hExp; fsteps_nogrp
                  fcall hExp; fsteps_nogrp
                  fcall hExp; fsteps_nogrp
                  fcall hExp; fsteps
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
  unfold derivLoops13Sub
  have h0n : (0 : BitVec 64).toNat = 0 := rfl
  have h1n : (1 : BitVec 64).toNat = 1 := rfl
  have h2n : (2 : BitVec 64).toNat = 2 := rfl
  have hLsToNat : (2 * (mBV - 1) + 1 : BitVec 64).toNat = Ln - 2 := by
    have hsub : (mBV - 1 : BitVec 64).toNat = mBV.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), h1n]
    rw [BitVec.toNat_add, BitVec.toNat_mul, h2n, h1n, hsub,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  -- Loop 1: zero k1, k2
  refine wp_loop_inv (ts := [i64])
    (fun (t, ()) mL1 =>
      t.toNat ≤ Ln ∧
      ∃ k1U k2U, k1U.length = Ln ∧ k2U.length = Ln ∧
        (array64 k1Ptr k1U ⋆ (array64 k2Ptr k2U ⋆
          (array64 ksubPtr ksubWs ⋆ (array64 wpPtr wp0 ⋆ R)))) mL1)
    (fun (t, ()) _ => Ln - t.toNat)
    (fun J1 hJ1 => ?_) (fun J1 (t, ()) mL1 hinv1 ih1 => ?_)
  · sym => fsteps; tactic => exact ⟨by omega, k1Ws0, k2Ws0, hk1L0, hk2L0, hm0⟩
  · rcases hinv1 with ⟨htLe1, k1U, k2U, hk1U, hk2U, hmL1⟩
    sym =>
      fsteps_nogrp
      · tactic =>
          have ht1 := bv64_inc_small t (by omega)
          rw [ht1]; omega
      · tactic =>
          have ht1 := bv64_inc_small t (by omega)
          refine ⟨by rw [ht1]; omega, _, _, ?_, ?_, by assumption⟩ <;> omega
      · ftactic =>
          -- Loop 2: finite differences from ksub
          refine wp_loop_inv (ts := [i64])
            (fun (i, ()) mL2 =>
              i.toNat ≤ Ln - 2 ∧
              ∃ k1V k2V, k1V.length = Ln ∧ k2V.length = Ln ∧
                (array64 k1Ptr k1V ⋆ (array64 k2Ptr k2V ⋆
                  (array64 ksubPtr ksubWs ⋆ (array64 wpPtr wp0 ⋆ R)))) mL2)
            (fun (i, ()) _ => (Ln - 2) - i.toNat)
            (fun J2 hJ2 => ?_) (fun J2 (i, ()) mL2 hinv2 ih2 => ?_)
          · sym => fsteps; tactic => exact ⟨by omega, k1U, k2U, hk1U, hk2U, hmL1⟩
          · rcases hinv2 with ⟨hiLe2, k1V, k2V, hk1V, hk2V, hmL2⟩
            sym =>
              fstep; fstep
              · ftactic =>
                  have hiLt2 : i.toNat < Ln - 2 := by omega
                  have hi1 := bv64_inc_small i (by omega)
                  have hi2 : (i + 2).toNat = i.toNat + 2 :=
                    bv64_add_const_toNat i 2 (by omega)
                  sym =>
                    fsteps_nogrp
                    · tactic => rw [hi1]; omega
                    · tactic =>
                        refine ⟨by rw [hi1]; omega, _, _, ?_, ?_, by assumption⟩ <;> omega
              · ftactic =>
                  -- Loop 3: symmetrize k1, k2
                  refine wp_loop_inv (ts := [i64])
                    (fun (t, ()) mL3 =>
                      t.toNat ≤ Ln ∧
                      ∃ k1W k2W, k1W.length = Ln ∧ k2W.length = Ln ∧
                        (array64 k1Ptr k1W ⋆ (array64 k2Ptr k2W ⋆
                          (array64 ksubPtr ksubWs ⋆ (array64 wpPtr wp0 ⋆ R)))) mL3)
                    (fun (t, ()) _ => Ln - t.toNat)
                    (fun J3 hJ3 => ?_) (fun J3 (t, ()) mL3 hinv3 ih3 => ?_)
                  · sym => fsteps; tactic => exact ⟨by omega, k1V, k2V, hk1V, hk2V, hmL2⟩
                  · rcases hinv3 with ⟨htLe3, k1W, k2W, hk1W, hk2W, hmL3⟩
                    sym =>
                      fstep; fstep
                      · ftactic =>
                          have htLt3 : t.toNat < Ln := by omega
                          have ht1 := bv64_inc_small t (by omega)
                          have hLsub1 : (LBV - 1).toNat = Ln - 1 := by
                            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hLn, h1n]
                          have hrev : (LBV - 1 - t).toNat = Ln - 1 - t.toNat := by
                            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hLsub1]
                          sym =>
                            fsteps_nogrp
                            · tactic => rw [ht1]; omega
                            · tactic =>
                                refine ⟨by rw [ht1]; omega, _, _, ?_, ?_, by assumption⟩ <;> omega
                      · ftactic =>
                          have hLnLe : Ln ≤ 65 := by omega
                          have hm3Sep : (array64 k1Ptr k1W ⋆ (array64 k2Ptr k2W ⋆
                              (array64 wpPtr wp0 ⋆ (array64 ksubPtr ksubWs ⋆ R)))) mL3 := by
                            fperm hmL3
                          have hQ4 : ∀ (k1U k2U wpU : List (BitVec 64)) (mU : Mem 64),
                              k1U.length = Ln → k2U.length = Ln → wpU.length = wpLen →
                              (array64 k1Ptr k1U ⋆ (array64 k2Ptr k2U ⋆
                                (array64 wpPtr wpU ⋆ (array64 ksubPtr ksubWs ⋆ R)))) mU →
                              Q (true, ()) mU := fun k1U k2U wpU mU hk1U hk2U hwpU hmU =>
                            hQ k1U k2U wpU mU hk1U hk2U hwpU (by fperm hmU)
                          fsplit_wp (deriv_loop4_wp hExp hLn hLnLe hwpGe hk1W hk2W hwpL
                            hm3Sep hQ4)

public theorem bwen_sc_ms_deriv_kernels_wp (Γ : Env)
    (hExp : Γ.Has "bwen_sc_exp" bwenScExpSpec)
    (hSmooth : Γ.Has "bwen_sc_ms_smooth_kernel" bwenScMsSmoothKernelSpec) :
    ∀ xs m Q X, bwenScMsDerivKernelsSpec xs m Q X →
      Func.wp Γ bwen_sc_ms_deriv_kernels_body xs m Q X := by
  rintro ⟨mdm, alpha, dx, outPtr, scrPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp bwen_sc_ms_deriv_kernels_body
  have h0n : (0 : BitVec 64).toNat = 0 := rfl
  have h1n : (1 : BitVec 64).toNat = 1 := rfl
  have h2n : (2 : BitVec 64).toNat = 2 := rfl
  have h8n : (8 : BitVec 64).toNat = 8 := rfl
  have h32n : (32 : BitVec 64).toNat = 32 := rfl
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
    · tactic => exact hSpec.1 (Or.inr (Or.inr (Or.inr (by omega))))
    · tactic =>
        have hMne0 : (mdm &&& 255#64).toNat ≠ 0 := fun h => by
          have : (mdm &&& 255#64) = 0#64 := BitVec.eq_of_toNat_eq h
          contradiction
        obtain ⟨ows0, sws0, R, hm0, _, _, hQ⟩ :=
          hSpec.2 (by assumption) (by assumption) (by omega) (by omega)
        exact hQ false ows0 sws0 m rfl rfl hm0
    · ftactic =>
        have hOutNe : outPtr ≠ 0#64 := by assumption
        have hScrNe : scrPtr ≠ 0#64 := by assumption
        have hMne0 : (mdm &&& 255#64).toNat ≠ 0 := fun h => by
          have : (mdm &&& 255#64) = 0#64 := BitVec.eq_of_toNat_eq h
          contradiction
        have hMle32 : (mdm &&& 255#64).toNat ≤ 32 := by omega
        obtain ⟨ows0, sws0, R, hm0, howsLen, hswsLen, hQ⟩ :=
          hSpec.2 hOutNe hScrNe (by omega) hMle32
        clear hSpec
        let mBV : BitVec 64 := mdm &&& 255
        have hmBVtoNat : mBV.toNat = mdm.toNat % 256 := hmv
        have hmGe1 : 1 ≤ mBV.toNat := by omega
        have hmLe32' : mBV.toNat ≤ 32 := by omega
        let Ln : Nat := 2 * mBV.toNat + 1
        have hLnEq : Ln = 2 * mBV.toNat + 1 := rfl
        have howsLen' : 3 * Ln ≤ ows0.length := by dsimp only [Ln]; omega
        let LBV : BitVec 64 := 2 * mBV + 1
        have hLtoNat : LBV.toNat = Ln := by
          dsimp only [LBV, Ln]
          rw [BitVec.toNat_add, BitVec.toNat_mul, h2n, h1n,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hm1Sub : (mBV - 1).toNat = mBV.toNat - 1 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), h1n]
        have hk1Addr : outPtr + BitVec.ofNat 64 (8 * Ln) = outPtr + LBV * 8 := by
          congr 1; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, BitVec.toNat_mul, hLtoNat, h8n,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hk2Addr : outPtr + BitVec.ofNat 64 (8 * (2 * Ln)) = outPtr + 2 * LBV * 8 := by
          congr 1; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_mul, h2n, hLtoNat, h8n,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]; omega
        have hksubAddr : scrPtr + BitVec.ofNat 64 (8 * 600) = scrPtr + 600 * 8 := rfl
        have hwpAddr : scrPtr + BitVec.ofNat 64 (8 * 700) = scrPtr + 700 * 8 := rfl
        refine call_step (S := bwenScMsSmoothKernelSpec) hSmooth ⟨?_, ?_⟩
        · intro hBad; dsimp only [Arg.val] at hBad; exfalso
          rcases hBad with h | h | h
          · exact hOutNe h
          · exact hScrNe h
          · change 32 < mBV.toNat at h; omega
        · intro _ _ _
          refine ⟨ows0, sws0, R, hm0,
            by dsimp only [Arg.val]; change 2 * mBV.toNat + 1 ≤ ows0.length; omega,
            by omega, fun ok1 ows1 sws1 m1 hows1 hsws1 hm1 => ?_⟩
          dsimp only [Arg.val] at hm1
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hscrSplit := array64_split3_scr scrPtr sws1 (by omega)
                let s0 := sws1.take 600
                let ksub0 := (sws1.drop 600).take 100
                let wp0 := sws1.drop 700
                have hs0Len : s0.length = 600 := List.length_take_of_le (by omega)
                have hksubLen : ksub0.length = 100 := by
                  simp only [ksub0, List.length_take, List.length_drop]; omega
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
                  refine ⟨ksub0, s0,
                    array64 (scrPtr + 700 * 8) wp0 ⋆ array64 outPtr ows1 ⋆ R, hm1Sep,
                    by dsimp only [Arg.val]; change 2 * (mBV - 1).toNat + 1 ≤ ksub0.length; omega,
                    by omega, fun ok2 ksub1 s01 m2 hksub1 hs01 hm2 => ?_⟩
                  dsimp only [Arg.val] at hm2
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have houtSplit := array64_split3_out outPtr ows1 Ln (by omega)
                        let k0Ws := ows1.take Ln
                        let k1Ws0 := (ows1.drop Ln).take Ln
                        let k2Ws0 := (ows1.drop (2 * Ln)).take Ln
                        let oTail := ows1.drop (3 * Ln)
                        have hk0Len : k0Ws.length = Ln := List.length_take_of_le (by omega)
                        have hk1Len0 : k1Ws0.length = Ln := by
                          simp only [k1Ws0, List.length_take, List.length_drop]; omega
                        have hk2Len0 : k2Ws0.length = Ln := by
                          simp only [k2Ws0, List.length_take, List.length_drop]; omega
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
                            simp only [List.length_append, oTail, List.length_drop]; omega
                          have hswsU : (s01 ++ ksub1 ++ wpU).length = sws0.length := by
                            simp only [List.length_append]; omega
                          refine hQ true (k0Ws ++ k1U ++ k2U ++ oTail) (s01 ++ ksub1 ++ wpU)
                            mU howsU hswsU ?_
                          rw [← array64_join3_out outPtr k0Ws k1U k2U oTail hk0Len hk1U hk2U,
                            ← array64_join3_scr scrPtr s01 ksub1 wpU (by omega) (by omega),
                            hk1Addr, hk2Addr, hksubAddr, hwpAddr]
                          fperm hmU
                        have hksub1L : ksub1.length = 100 := by omega
                        have hwpGe : 324 ≤ wp0.length := by omega
                        fsplit_wp (deriv_loops13_wp hExp hmGe1 hmLe32' hLtoNat hLnEq
                          hk1Len0 hk2Len0 hksub1L rfl hwpGe hm2Sep hQ13)
                    · tactic =>
                        have hsws2 : (s01 ++ ksub1 ++ wp0).length = sws0.length := by
                          simp only [List.length_append]; omega
                        refine hQ false ows1 (s01 ++ ksub1 ++ wp0) m2 hows1 hsws2 ?_
                        rw [← array64_join3_scr scrPtr s01 ksub1 wp0 (by omega) (by omega),
                          hksubAddr, hwpAddr]
                        fperm hm2
            · tactic => exact hQ false ows1 sws1 m1 hows1 hsws1 hm1
    · tactic =>
        have hMne0 : (mdm &&& 255#64).toNat ≠ 0 := fun h => by
          have : (mdm &&& 255#64) = 0#64 := BitVec.eq_of_toNat_eq h
          contradiction
        obtain ⟨ows0, sws0, R, hm0, _, _, hQ⟩ :=
          hSpec.2 (by assumption) (by assumption) (by omega) (by omega)
        exact hQ false ows0 sws0 m rfl rfl hm0

/-! ## 6. `bwen_sc_ms_smooth_kernel` (`c0_subexpr!`-Sliced Phases) -/

private c0_subexpr! smoothAfterDSub from bwen_sc_ms_smooth_kernel_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0]

private c0_subexpr! smoothSmallMSub from smoothAfterDSub at
  [to_jnz 1, jnzT]

private c0_subexpr! smoothFillSub from smoothAfterDSub at
  [to_jnz 1, jnzF, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]

private c0_subexpr! smoothBuildABSub from smoothFillSub at
  [to_group 1, body 0, to_jnz 1, jnzF, to_jnz 1, jnzF]

private c0_subexpr! smoothGaussSub from smoothBuildABSub at
  [to_group 1, body 0, to_jnz 1, jnzF]

private c0_subexpr! smoothBackSub from smoothGaussSub at
  [to_group 1, body 0, to_jnz 1, jnzF]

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
  unfold smoothSmallMSub
  have h0n : (0 : BitVec 64).toNat = 0 := rfl
  refine wp_loop_inv (ts := [f64, i64])
    (fun (_, t, ()) m1 =>
      t.toNat ≤ Ln ∧ ∃ ows1, ows1.length = outLen ∧ (array64 outPtr ows1 ⋆ R) m1)
    (fun (_, t, ()) _ => Ln - t.toNat)
    (fun J1 hJ1 => ?_) (fun J1 (s, t, ()) m1 hinv1 ih1 => ?_)
  · sym => fsteps; tactic => exact ⟨by omega, ows0, howsL0, hm0⟩
  · rcases hinv1 with ⟨htLe, ows1, hows1, hm1⟩
    sym =>
      fstep; fstep
      · ftactic =>
          have htLt : t.toNat < Ln := by omega
          have ht1 := bv64_inc_small t (by omega)
          sym =>
            fsteps_nogrp
            ftactic =>
              -- inlined bwen_sc_schmid_win
              refine wp_join_same_uncond (fun _ _ => ?_) (fun _ hJw => ?_)
              · sym =>
                  fsteps_nogrp
                  ftactic =>
                    -- inlined bwen_sc_sinc
                    refine wp_join_same_uncond (fun _ _ => ?_) (fun _ hJs => ?_)
                    · sym =>
                        fsteps_nogrp
                        · tactic => rw [ht1]; omega
                        · tactic =>
                            refine ⟨by rw [ht1]; omega, _, ?_, by assumption⟩; omega
                    · sym =>
                        fsteps_nogrp
                        fcall hSinCos; fsteps
                        all_goals tactic => exact hJs _
              · sym =>
                  fsteps_nogrp
                  fcall hExp; fsteps_nogrp
                  fcall hExp; fsteps_nogrp
                  fcall hExp; fsteps_nogrp
                  fcall hExp; fsteps_nogrp
                  fcall hExp; fsteps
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
                · sym => fsteps; tactic => exact ⟨by omega, ows1, hows1, hm1⟩
                · rcases hinv2 with ⟨htLe2, ows2, hows2, hm2⟩
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        have ht1 := bv64_inc_small t (by omega)
                        rw [ht1]; omega
                    · tactic =>
                        have ht1 := bv64_inc_small t (by omega)
                        refine ⟨by rw [ht1]; omega, _, ?_, by assumption⟩; omega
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
  have h0n : (0 : BitVec 64).toNat = 0 := rfl
  have h1n : (1 : BitVec 64).toNat = 1 := rfl
  -- Loop 1: back-substitution `ri` from `nc` down to `0`
  refine wp_loop_inv (ts := [i64])
    (fun (ri, ()) m1 =>
      ri.toNat ≤ ncn ∧
      ∃ kap1, kap1.length = kapLen ∧
        (array64 outPtr ows0 ⋆ (array64 kapPtr kap1 ⋆ (array64 wbPtr wbWs ⋆
          (array64 colsPtr colsWs ⋆ (array64 aPtr aWs ⋆ (array64 bPtr bWs ⋆ R)))))) m1)
    (fun (ri, ()) _ => ri.toNat)
    (fun J1 hJ1 => ?_) (fun J1 (ri, ()) m1 hinv1 ih1 => ?_)
  · sym => fsteps; tactic => exact ⟨by omega, kap0, hkapL, hm0⟩
  · rcases hinv1 with ⟨hriLe, kap1, hkap1, hm1⟩
    sym =>
      fstep; fstep
      · ftactic =>
          have hriPos : 0 < ri.toNat := by omega
          have hri1 : (ri - 1).toNat = ri.toNat - 1 := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), h1n]
          sym =>
            fsteps_nogrp
            ftactic =>
              generalize ri - 1 = ri1 at hri1 ⊢
              have hdiagIdx : (ri1 * ncBV + ri1).toNat = ri1.toNat * ncn + ri1.toNat := by
                have := mul5_add_lt (r := ri1.toNat) (nc := ncn) (c := ri1.toNat)
                  (by omega) hncLe (by omega)
                rw [bv64_mul_add_small _ _ _ (by rw [hnc]; omega), hnc]
              have hdiagLt : (ri1 * ncBV + ri1).toNat < 40 := by
                have := mul5_add_lt (r := ri1.toNat) (nc := ncn) (c := ri1.toNat)
                  (by omega) hncLe (by omega)
                omega
              refine wp_loop_inv_same (ts := [f64, i64])
                (fun (_, c, ()) => c.toNat ≤ ncn)
                (fun (_, c, ()) => ncn - c.toNat)
                (fun Jc hJc => ?_) (fun Jc (acc, c, ()) hcLe ihc => ?_)
              · sym =>
                  fsteps
                  tactic =>
                    have hc0 := bv64_inc_small ri1 (by omega)
                    rw [hc0]; omega
              · sym =>
                  fstep; fstep
                  · ftactic =>
                      have hcLt : c.toNat < ncn := by omega
                      have hc1 := bv64_inc_small c (by omega)
                      have hrcIdx : (ri1 * ncBV + c).toNat = ri1.toNat * ncn + c.toNat := by
                        have := mul5_add_lt (r := ri1.toNat) (nc := ncn) (c := c.toNat)
                          (by omega) hncLe hcLt
                        rw [bv64_mul_add_small _ _ _ (by rw [hnc]; omega), hnc]
                      have hrcLt : (ri1 * ncBV + c).toNat < 40 := by
                        have := mul5_add_lt (r := ri1.toNat) (nc := ncn) (c := c.toNat)
                          (by omega) hncLe hcLt
                        omega
                      sym =>
                        fsteps_nogrp
                        · tactic => rw [hc1]; omega
                        · tactic => rw [hc1]; omega
                  · ftactic =>
                      sym =>
                        fsteps_nogrp
                        · tactic => rw [hri1]; omega
                        · tactic =>
                            refine ⟨by rw [hri1]; omega, _, ?_, by assumption⟩; omega
      · ftactic =>
          -- Loop 2: synthesis `out_k[t]` and sum `s`
          refine wp_loop_inv (ts := [i64, f64])
            (fun (t, _, ()) m2 =>
              t.toNat ≤ Ln ∧
              ∃ ows2, ows2.length = outLen ∧
                (array64 outPtr ows2 ⋆ (array64 kapPtr kap1 ⋆ (array64 wbPtr wbWs ⋆
                  (array64 colsPtr colsWs ⋆ (array64 aPtr aWs ⋆ (array64 bPtr bWs ⋆ R)))))) m2)
            (fun (t, _, ()) _ => Ln - t.toNat)
            (fun J2 hJ2 => ?_) (fun J2 (t, s, ()) m2 hinv2 ih2 => ?_)
          · sym => fsteps; tactic => exact ⟨by omega, ows0, howsL, hm1⟩
          · rcases hinv2 with ⟨htLe2, ows2, hows2, hm2⟩
            sym =>
              fstep; fstep
              · ftactic =>
                  have htLt2 : t.toNat < Ln := by omega
                  have ht1 := bv64_inc_small t (by omega)
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_loop_inv_same (ts := [f64, i64])
                        (fun (_, j, ()) => j.toNat ≤ ncn)
                        (fun (_, j, ()) => ncn - j.toNat)
                        (fun Jj hJj => ?_) (fun Jj (v, j, ()) hjLe ihj => ?_)
                      · sym => fsteps; tactic => omega
                      · sym =>
                          fstep; fstep
                          · ftactic =>
                              have hjLt : j.toNat < ncn := by omega
                              have hj1 := bv64_inc_small j (by omega)
                              have hcolIdx : (j * LBV + t).toNat = j.toNat * Ln + t.toNat := by
                                have := mul65_add_lt (j := j.toNat) (by omega) hLnLe htLt2
                                rw [bv64_mul_add_small _ _ _ (by rw [hLn]; omega), hLn]
                              have hcolLt : (j * LBV + t).toNat < 344 := by
                                have := mul65_add_lt (j := j.toNat) (by omega) hLnLe htLt2; omega
                              sym =>
                                fsteps_nogrp
                                · tactic => rw [hj1]; omega
                                · tactic => rw [hj1]; omega
                          · ftactic =>
                              sym =>
                                fsteps_nogrp
                                · tactic => rw [ht1]; omega
                                · tactic =>
                                    refine ⟨by rw [ht1]; omega, _, ?_, by assumption⟩; omega
              · ftactic =>
                  sym =>
                    fsteps_nogrp
                    · tactic => exact hQ false ows2 kap1 m2 hows2 hkap1 hm2
                    · ftactic =>
                        -- Loop 3: normalize `out_k[t]`
                        refine wp_loop_inv (ts := [i64])
                          (fun (t, ()) m3 =>
                            t.toNat ≤ Ln ∧
                            ∃ ows3, ows3.length = outLen ∧
                              (array64 outPtr ows3 ⋆ (array64 kapPtr kap1 ⋆ (array64 wbPtr wbWs ⋆
                                (array64 colsPtr colsWs ⋆ (array64 aPtr aWs ⋆
                                  (array64 bPtr bWs ⋆ R)))))) m3)
                          (fun (t, ()) _ => Ln - t.toNat)
                          (fun J3 hJ3 => ?_) (fun J3 (t, ()) m3 hinv3 ih3 => ?_)
                        · sym => fsteps; tactic => exact ⟨by omega, ows2, hows2, hm2⟩
                        · rcases hinv3 with ⟨htLe3, ows3, hows3, hm3⟩
                          sym =>
                            fsteps_nogrp
                            · tactic =>
                                have ht1 := bv64_inc_small t (by omega)
                                rw [ht1]; omega
                            · tactic =>
                                have ht1 := bv64_inc_small t (by omega)
                                refine ⟨by rw [ht1]; omega, _, ?_, by assumption⟩; omega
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
  unfold smoothGaussSub
  have h0n : (0 : BitVec 64).toNat = 0 := rfl
  let Rrest : Mem 64 → Prop :=
    array64 outPtr ows0 ⋆ (array64 kapPtr kap0 ⋆ (array64 wbPtr wbWs ⋆
      (array64 colsPtr colsWs ⋆ R)))
  refine wp_loop_inv (ts := [i64])
    (fun (col, ()) m1 =>
      col.toNat ≤ ncn ∧
      ∃ a1 b1, a1.length = 40 ∧ b1.length = 10 ∧
        (array64 aPtr a1 ⋆ (array64 bPtr b1 ⋆ Rrest)) m1)
    (fun (col, ()) _ => ncn - col.toNat)
    (fun J1 hJ1 => ?_) (fun J1 (col, ()) m1 hinv1 ih1 => ?_)
  · sym => fsteps; tactic => exact ⟨by omega, aWs0, bWs0, haL0, hbL0, hm0⟩
  · rcases hinv1 with ⟨hcolLe, a1, b1, ha1, hb1, hm1⟩
    sym =>
      fstep; fstep
      · ftactic =>
          have hcolLt : col.toNat < ncn := by omega
          have hcol1 := bv64_inc_small col (by omega)
          have hccIdx : (col * ncBV + col).toNat = col.toNat * ncn + col.toNat := by
            have := mul5_add_lt hcolLt hncLe hcolLt
            rw [bv64_mul_add_small _ _ _ (by rw [hnc]; omega), hnc]
          have hccLt : (col * ncBV + col).toNat < 40 := by
            have := mul5_add_lt hcolLt hncLe hcolLt; omega
          sym =>
            fsteps_nogrp
            ftactic =>
              -- Pivot search loop `(piv, best, row)`
              refine wp_loop_inv_same (ts := [i64, f64, i64])
                (fun (piv, _, row, ()) => piv.toNat < ncn ∧ row.toNat ≤ ncn)
                (fun (_, _, row, ()) => ncn - row.toNat)
                (fun Jp hJp => ?_) (fun Jp (piv, best, row, ()) ⟨hpivLt, hrowLe⟩ ihp => ?_)
              · sym => fsteps; tactic => exact ⟨hcolLt, by rw [hcol1]; omega⟩
              · sym =>
                  fstep; fstep
                  · ftactic =>
                      have hrowLt : row.toNat < ncn := by omega
                      have hrow1 := bv64_inc_small row (by omega)
                      have hrcIdx : (row * ncBV + col).toNat = row.toNat * ncn + col.toNat := by
                        have := mul5_add_lt hrowLt hncLe hcolLt
                        rw [bv64_mul_add_small _ _ _ (by rw [hnc]; omega), hnc]
                      have hrcLt : (row * ncBV + col).toNat < 40 := by
                        have := mul5_add_lt hrowLt hncLe hcolLt; omega
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join_same (ts := [i64, f64])
                            (fun (piv', _, ()) => piv'.toNat < ncn)
                            (fun _ (piv', _, ()) hpiv' => ?_) (fun _ hJif => ?_)
                          · sym =>
                              fsteps_nogrp
                              · tactic => rw [hrow1]; omega
                              · tactic => exact ⟨hpiv', by rw [hrow1]; omega⟩
                          · sym =>
                              fsteps_nogrp
                              · tactic => exact hrowLt
                              · tactic => exact hpivLt
                  · ftactic =>
                      -- `if (piv != col)` swap rows
                      refine wp_join0
                        (fun m2 => ∃ a2 b2, a2.length = 40 ∧ b2.length = 10 ∧
                          (array64 aPtr a2 ⋆ (array64 bPtr b2 ⋆ Rrest)) m2)
                        (fun _ m2 ⟨a2, b2, ha2, hb2, hm2⟩ => ?_) (fun _ hJsw => ?_)
                      · sym =>
                          fsteps_nogrp
                          · tactic => exact hQ false ows0 a2 b2 kap0 m2 howsL ha2 hb2 hkapL hm2
                          · ftactic =>
                              -- Elimination loop `row < nc`
                              refine wp_loop_inv (ts := [i64])
                                (fun (row, ()) m3 =>
                                  row.toNat ≤ ncn ∧
                                  ∃ a3 b3, a3.length = 40 ∧ b3.length = 10 ∧
                                    (array64 aPtr a3 ⋆ (array64 bPtr b3 ⋆ Rrest)) m3)
                                (fun (row, ()) _ => ncn - row.toNat)
                                (fun Jr hJr => ?_) (fun Jr (row, ()) m3 hinvr ihr => ?_)
                              · sym =>
                                  fsteps
                                  tactic => exact ⟨by rw [hcol1]; omega, a2, b2, ha2, hb2, hm2⟩
                              · rcases hinvr with ⟨hrowLe, a3, b3, ha3, hb3, hm3⟩
                                sym =>
                                  fstep; fstep
                                  · ftactic =>
                                      have hrowLt : row.toNat < ncn := by omega
                                      have hrow1 := bv64_inc_small row (by omega)
                                      have hrcIdx : (row * ncBV + col).toNat =
                                          row.toNat * ncn + col.toNat := by
                                        have := mul5_add_lt hrowLt hncLe hcolLt
                                        rw [bv64_mul_add_small _ _ _ (by rw [hnc]; omega), hnc]
                                      have hrcLt : (row * ncBV + col).toNat < 40 := by
                                        have := mul5_add_lt hrowLt hncLe hcolLt; omega
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          refine wp_loop_inv (ts := [i64])
                                            (fun (c, ()) m4 =>
                                              c.toNat ≤ ncn ∧
                                              ∃ a4, a4.length = 40 ∧
                                                (array64 aPtr a4 ⋆ (array64 bPtr b3 ⋆ Rrest)) m4)
                                            (fun (c, ()) _ => ncn - c.toNat)
                                            (fun Jc hJc => ?_) (fun Jc (c, ()) m4 hinvc ihc => ?_)
                                          · sym =>
                                              fsteps
                                              tactic => exact ⟨by rw [hcol1]; omega, a3, ha3, hm3⟩
                                          · rcases hinvc with ⟨hcLe, a4, ha4, hm4⟩
                                            sym =>
                                              fstep; fstep
                                              · ftactic =>
                                                  have hcLt : c.toNat < ncn := by omega
                                                  have hc1 := bv64_inc_small c (by omega)
                                                  have hrc2 : (row * ncBV + c).toNat =
                                                      row.toNat * ncn + c.toNat := by
                                                    have := mul5_add_lt hrowLt hncLe hcLt
                                                    rw [bv64_mul_add_small _ _ _
                                                      (by rw [hnc]; omega), hnc]
                                                  have hcc2 : (col * ncBV + c).toNat =
                                                      col.toNat * ncn + c.toNat := by
                                                    have := mul5_add_lt hcolLt hncLe hcLt
                                                    rw [bv64_mul_add_small _ _ _
                                                      (by rw [hnc]; omega), hnc]
                                                  have hrc2Lt : (row * ncBV + c).toNat < 40 := by
                                                    have := mul5_add_lt hrowLt hncLe hcLt; omega
                                                  have hcc2Lt : (col * ncBV + c).toNat < 40 := by
                                                    have := mul5_add_lt hcolLt hncLe hcLt; omega
                                                  sym =>
                                                    fsteps_nogrp
                                                    · tactic => rw [hc1]; omega
                                                    · tactic =>
                                                        refine ⟨by rw [hc1]; omega, _, ?_,
                                                          by assumption⟩; omega
                                              · ftactic =>
                                                  sym =>
                                                    fsteps_nogrp
                                                    · tactic => rw [hrow1]; omega
                                                    · tactic =>
                                                        refine ⟨by rw [hrow1]; omega, a4, _, ha4,
                                                          ?_, by assumption⟩; omega
                                  · ftactic =>
                                      sym =>
                                        fsteps_nogrp
                                        · tactic => rw [hcol1]; omega
                                        · tactic =>
                                            exact ⟨by rw [hcol1]; omega, a3, b3, ha3, hb3, hm3⟩
                      · sym =>
                          fsteps_nogrp
                          · ftactic =>
                              refine wp_loop_inv (ts := [i64])
                                (fun (c, ()) m2 =>
                                  c.toNat ≤ ncn ∧
                                  ∃ a2, a2.length = 40 ∧
                                    (array64 aPtr a2 ⋆ (array64 bPtr b1 ⋆ Rrest)) m2)
                                (fun (c, ()) _ => ncn - c.toNat)
                                (fun Jc hJc => ?_) (fun Jc (c, ()) m2 hinvc ihc => ?_)
                              · sym => fsteps; tactic => exact ⟨hcolLe, a1, ha1, hm1⟩
                              · rcases hinvc with ⟨hcLe, a2, ha2, hm2⟩
                                sym =>
                                  fstep; fstep
                                  · ftactic =>
                                      have hcLt : c.toNat < ncn := by omega
                                      have hc1 := bv64_inc_small c (by omega)
                                      have hcc2 : (col * ncBV + c).toNat =
                                          col.toNat * ncn + c.toNat := by
                                        have := mul5_add_lt hcolLt hncLe hcLt
                                        rw [bv64_mul_add_small _ _ _ (by rw [hnc]; omega), hnc]
                                      have hpc2 : (piv * ncBV + c).toNat =
                                          piv.toNat * ncn + c.toNat := by
                                        have := mul5_add_lt hpivLt hncLe hcLt
                                        rw [bv64_mul_add_small _ _ _ (by rw [hnc]; omega), hnc]
                                      have hcc2Lt : (col * ncBV + c).toNat < 40 := by
                                        have := mul5_add_lt hcolLt hncLe hcLt; omega
                                      have hpc2Lt : (piv * ncBV + c).toNat < 40 := by
                                        have := mul5_add_lt hpivLt hncLe hcLt; omega
                                      sym =>
                                        fsteps_nogrp
                                        · tactic => rw [hc1]; omega
                                        · tactic =>
                                            refine ⟨by rw [hc1]; omega, _, ?_, by assumption⟩; omega
                                  · ftactic =>
                                      sym =>
                                        fsteps_nogrp
                                        tactic =>
                                          refine ⟨a2, _, ha2, ?_, by assumption⟩; omega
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
  unfold smoothBuildABSub
  have h0n : (0 : BitVec 64).toNat = 0 := rfl
  let Rro : Mem 64 → Prop :=
    array64 wbPtr wbWs ⋆ (array64 uPtr uWs ⋆ (array64 colsPtr colsWs ⋆
      (array64 outPtr ows0 ⋆ (array64 kapPtr kap0 ⋆ R))))
  refine wp_loop_inv (ts := [i64, i64])
    (fun (_, rowR, ()) m1 =>
      rowR.toNat ≤ ncn ∧
      ∃ a1 b1, a1.length = 40 ∧ b1.length = 10 ∧
        (array64 aPtr a1 ⋆ (array64 bPtr b1 ⋆ Rro)) m1)
    (fun (_, rowR, ()) _ => ncn - rowR.toNat)
    (fun Jr hJr => ?_) (fun Jr (_, rowR, ()) m1 hinv1 ih1 => ?_)
  · sym => fsteps; tactic => exact ⟨by omega, aWs0, bWs0, haL0, hbL0, hm0⟩
  · rcases hinv1 with ⟨hrLe, a1, b1, ha1, hb1, hm1⟩
    sym =>
      fstep; fstep
      · ftactic =>
          have hrLt : rowR.toNat < ncn := by omega
          have hr1 := bv64_inc_small rowR (by omega)
          sym =>
            fsteps_nogrp
            ftactic =>
              -- Zero row `A[rowR * nc + j]`
              refine wp_loop_inv (ts := [i64])
                (fun (j, ()) m2 =>
                  j.toNat ≤ ncn ∧
                  ∃ a2, a2.length = 40 ∧ (array64 aPtr a2 ⋆ (array64 bPtr b1 ⋆ Rro)) m2)
                (fun (j, ()) _ => ncn - j.toNat)
                (fun Jj hJj => ?_) (fun Jj (j, ()) m2 hinv2 ih2 => ?_)
              · sym => fsteps; tactic => exact ⟨by omega, a1, ha1, hm1⟩
              · rcases hinv2 with ⟨hjLe, a2, ha2, hm2⟩
                sym =>
                  fstep; fstep
                  · ftactic =>
                      have hjLt : j.toNat < ncn := by omega
                      have hj1 := bv64_inc_small j (by omega)
                      have hrjIdx : (rowR * ncBV + j).toNat = rowR.toNat * ncn + j.toNat := by
                        have := mul5_add_lt hrLt hncLe hjLt
                        rw [bv64_mul_add_small _ _ _ (by rw [hnc]; omega), hnc]
                      have hrjLt : (rowR * ncBV + j).toNat < 40 := by
                        have := mul5_add_lt hrLt hncLe hjLt; omega
                      sym =>
                        fsteps_nogrp
                        · tactic => rw [hj1]; omega
                        · tactic =>
                            refine ⟨by rw [hj1]; omega, _, ?_, by assumption⟩; omega
                  · ftactic =>
                      -- Loop `t < L` accumulating `br` and `A[rowR * nc + j]`
                      refine wp_loop_inv (ts := [i64, f64, i64])
                        (fun (t, _, _, ()) m3 =>
                          t.toNat ≤ Ln ∧
                          ∃ a3, a3.length = 40 ∧
                            (array64 aPtr a3 ⋆ (array64 bPtr b1 ⋆ Rro)) m3)
                        (fun (t, _, _, ()) _ => Ln - t.toNat)
                        (fun Jt hJt => ?_) (fun Jt (t, br, _, ()) m3 hinv3 ih3 => ?_)
                      · sym => fsteps; tactic => exact ⟨by omega, a2, ha2, hm2⟩
                      · rcases hinv3 with ⟨htLe, a3, ha3, hm3⟩
                        dsimp only [Rro] at hm3
                        sym =>
                          fstep; fstep
                          · ftactic =>
                              have htLt : t.toNat < Ln := by omega
                              have ht1 := bv64_inc_small t (by omega)
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  -- Power loop `pw <= rowR`
                                  refine wp_loop_inv_same (ts := [f64, i64])
                                    (fun (_, pw, ()) => pw.toNat ≤ rowR.toNat + 1)
                                    (fun (_, pw, ()) => rowR.toNat + 1 - pw.toNat)
                                    (fun Jpw hJpw => ?_) (fun Jpw (u2r, pw, ()) hpwLe ihpw => ?_)
                                  · sym => fsteps; tactic => omega
                                  · sym =>
                                      fstep; fstep
                                      · ftactic =>
                                          have hpwLt : pw.toNat ≤ rowR.toNat := by omega
                                          have hpw1 := bv64_inc_small pw (by omega)
                                          sym =>
                                            fsteps_nogrp
                                            · tactic => rw [hpw1]; omega
                                            · tactic => rw [hpw1]; omega
                                      · ftactic =>
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              -- Inner loop `j < nc`
                                              refine wp_loop_inv (ts := [i64])
                                                (fun (j, ()) m4 =>
                                                  j.toNat ≤ ncn ∧
                                                  ∃ a4, a4.length = 40 ∧
                                                    (array64 aPtr a4 ⋆ (array64 bPtr b1 ⋆
                                                      (array64 wbPtr wbWs ⋆ (array64 uPtr uWs ⋆
                                                        (array64 colsPtr colsWs ⋆
                                                          (array64 outPtr ows0 ⋆
                                                            (array64 kapPtr kap0 ⋆ R))))))) m4)
                                                (fun (j, ()) _ => ncn - j.toNat)
                                                (fun Jj2 hJj2 => ?_)
                                                (fun Jj2 (j, ()) m4 hinv4 ih4 => ?_)
                                              · sym =>
                                                  fsteps
                                                  tactic => exact ⟨by omega, a3, ha3, hm3⟩
                                              · rcases hinv4 with ⟨hjLe2, a4, ha4, hm4⟩
                                                sym =>
                                                  fstep; fstep
                                                  · ftactic =>
                                                      have hjLt2 : j.toNat < ncn := by omega
                                                      have hj1 := bv64_inc_small j (by omega)
                                                      have hrjIdx : (rowR * ncBV + j).toNat =
                                                          rowR.toNat * ncn + j.toNat := by
                                                        have := mul5_add_lt hrLt hncLe hjLt2
                                                        rw [bv64_mul_add_small _ _ _
                                                          (by rw [hnc]; omega), hnc]
                                                      have hrjLt :
                                                          (rowR * ncBV + j).toNat < 40 := by
                                                        have := mul5_add_lt hrLt hncLe hjLt2; omega
                                                      have hcolIdx : (j * LBV + t).toNat =
                                                          j.toNat * Ln + t.toNat := by
                                                        have := mul65_add_lt (j := j.toNat)
                                                          (by omega) hLnLe htLt
                                                        rw [bv64_mul_add_small _ _ _
                                                          (by rw [hLn]; omega), hLn]
                                                      have hcolLt : (j * LBV + t).toNat < 344 := by
                                                        have := mul65_add_lt (j := j.toNat)
                                                          (by omega) hLnLe htLt
                                                        omega
                                                      sym =>
                                                        fsteps_nogrp
                                                        · tactic => rw [hj1]; omega
                                                        · tactic =>
                                                            refine ⟨by rw [hj1]; omega, _, ?_,
                                                              by assumption⟩; omega
                                                  · ftactic =>
                                                      sym =>
                                                        fsteps_nogrp
                                                        · tactic => rw [ht1]; omega
                                                        · tactic =>
                                                            refine ⟨by rw [ht1]; omega, a4, ha4, ?_⟩
                                                            dsimp only [Rro]; exact hm4
                          · ftactic =>
                              sym =>
                                fsteps_nogrp
                                · tactic => rw [hr1]; omega
                                · tactic =>
                                    dsimp only [Rro]
                                    refine ⟨by rw [hr1]; omega, a3, _, ha3, ?_, by assumption⟩
                                    omega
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
  unfold smoothFillSub
  have h0n : (0 : BitVec 64).toNat = 0 := rfl
  have hscrSplit := array64_split6 scrPtr sws0 68 68 344 40 10 (by omega)
  let wb0 := sws0.take 68
  let u0 := (sws0.drop 68).take 68
  let cols0 := (sws0.drop (68 + 68)).take 344
  let a0 := (sws0.drop (68 + 68 + 344)).take 40
  let b0 := (sws0.drop (68 + 68 + 344 + 40)).take 10
  let kap0 := sws0.drop (68 + 68 + 344 + 40 + 10)
  have hwbL0 : wb0.length = 68 := List.length_take_of_le (by omega)
  have huL0 : u0.length = 68 := by simp only [u0, List.length_take, List.length_drop]; omega
  have hcolsL0 : cols0.length = 344 := by
    simp only [cols0, List.length_take, List.length_drop]; omega
  have haL0 : a0.length = 40 := by simp only [a0, List.length_take, List.length_drop]; omega
  have hbL0 : b0.length = 10 := by simp only [b0, List.length_take, List.length_drop]; omega
  have hkapL0 : kap0.length = swsLen - 530 := by simp only [kap0, List.length_drop]; omega
  have hkapGe : 70 ≤ swsLen - 530 := by omega
  have huAddr : scrPtr + BitVec.ofNat 64 (8 * 68) = scrPtr + 68 * 8 := rfl
  have hcolsAddr : scrPtr + BitVec.ofNat 64 (8 * (68 + 68)) = scrPtr + 136 * 8 := rfl
  have haAddr : scrPtr + BitVec.ofNat 64 (8 * (68 + 68 + 344)) = scrPtr + 480 * 8 := rfl
  have hbAddr : scrPtr + BitVec.ofNat 64 (8 * (68 + 68 + 344 + 40)) = scrPtr + 520 * 8 := rfl
  have hkapAddr : scrPtr + BitVec.ofNat 64 (8 * (68 + 68 + 344 + 40 + 10)) = scrPtr + 530 * 8 := rfl
  have hm0Sep : (array64 scrPtr wb0 ⋆ (array64 (scrPtr + 68 * 8) u0 ⋆
      (array64 (scrPtr + 136 * 8) cols0 ⋆ (array64 (scrPtr + 480 * 8) a0 ⋆
        (array64 (scrPtr + 520 * 8) b0 ⋆ (array64 (scrPtr + 530 * 8) kap0 ⋆
          (array64 outPtr ows0 ⋆ R))))))) m0 := by
    rw [hscrSplit, huAddr, hcolsAddr, haAddr, hbAddr, hkapAddr] at hm0; fperm hm0
  have hRejoin : ∀ (ok : Bool) (owsU wbU uU colsU aU bU kapU : List (BitVec 64)) (mU : Mem 64),
      owsU.length = outLen → wbU.length = 68 → uU.length = 68 → colsU.length = 344 →
      aU.length = 40 → bU.length = 10 → kapU.length = swsLen - 530 →
      (array64 scrPtr wbU ⋆ (array64 (scrPtr + 68 * 8) uU ⋆
        (array64 (scrPtr + 136 * 8) colsU ⋆ (array64 (scrPtr + 480 * 8) aU ⋆
          (array64 (scrPtr + 520 * 8) bU ⋆ (array64 (scrPtr + 530 * 8) kapU ⋆
            (array64 outPtr owsU ⋆ R))))))) mU →
      Q (ok, ()) mU := by
    intro ok owsU wbU uU colsU aU bU kapU mU howsU hwbU huU hcolsU haU hbU hkapU hmU
    refine hQ ok owsU (wbU ++ uU ++ colsU ++ aU ++ bU ++ kapU) mU howsU
      (by simp only [List.length_append]; omega) ?_
    rw [← array64_join6 scrPtr wbU uU colsU aU bU kapU hwbU huU hcolsU haU hbU,
      huAddr, hcolsAddr, haAddr, hbAddr, hkapAddr]
    fperm hmU
  clear hm0 hscrSplit
  sym =>
    fsteps_nogrp
    ftactic =>
      -- Fill loop `t < L`
      refine wp_loop_inv (ts := [i64])
        (fun (t, ()) m1 =>
          t.toNat ≤ Ln ∧
          ∃ wb1 u1 cols1, wb1.length = 68 ∧ u1.length = 68 ∧ cols1.length = 344 ∧
            (array64 scrPtr wb1 ⋆ (array64 (scrPtr + 68 * 8) u1 ⋆
              (array64 (scrPtr + 136 * 8) cols1 ⋆ (array64 (scrPtr + 480 * 8) a0 ⋆
                (array64 (scrPtr + 520 * 8) b0 ⋆ (array64 (scrPtr + 530 * 8) kap0 ⋆
                  (array64 outPtr ows0 ⋆ R))))))) m1)
        (fun (t, ()) _ => Ln - t.toNat)
        (fun Jt hJt => ?_) (fun Jt (t, ()) m1 hinv1 ih1 => ?_)
      · sym => fsteps; tactic => exact ⟨by omega, wb0, u0, cols0, hwbL0, huL0, hcolsL0, hm0Sep⟩
      · rcases hinv1 with ⟨htLe, wb1, u1, cols1, hwb1, hu1, hcols1, hm1⟩
        sym =>
          fstep; fstep
          · ftactic =>
              have htLt : t.toNat < Ln := by omega
              have ht1 := bv64_inc_small t (by omega)
              sym =>
                fsteps_nogrp
                ftactic =>
                  -- inlined bwen_sc_schmid_win
                  refine wp_join_same_uncond (fun _ _ => ?_) (fun _ hJw => ?_)
                  · sym =>
                      fsteps_nogrp
                      ftactic =>
                        -- inlined bwen_sc_sinc
                        refine wp_join_same_uncond (fun _ _ => ?_) (fun _ hJs => ?_)
                        · sym =>
                            fsteps_nogrp
                            ftactic =>
                              -- Inner loop `j < nc`
                              refine wp_loop_inv (ts := [i64])
                                (fun (j, ()) m2 =>
                                  j.toNat ≤ ncn ∧
                                  ∃ wb2 u2 cols2, wb2.length = 68 ∧ u2.length = 68 ∧
                                    cols2.length = 344 ∧
                                    (array64 scrPtr wb2 ⋆
                                      (array64 (scrPtr + 68 * 8) u2 ⋆
                                        (array64 (scrPtr + 136 * 8) cols2 ⋆
                                          (array64 (scrPtr + 480 * 8) a0 ⋆
                                            (array64 (scrPtr + 520 * 8) b0 ⋆
                                              (array64 (scrPtr + 530 * 8) kap0 ⋆
                                                (array64 outPtr ows0 ⋆ R))))))) m2)
                                (fun (j, ()) _ => ncn - j.toNat)
                                (fun Jj hJj => ?_) (fun Jj (j, ()) m2 hinv2 ih2 => ?_)
                              · sym =>
                                  fsteps
                                  tactic =>
                                    refine ⟨by omega, _, _, cols1, ?_, ?_, hcols1,
                                      by assumption⟩ <;> omega
                              · rcases hinv2 with ⟨hjLe, wb2, u2, cols2, hwb2, hu2, hcols2, hm2⟩
                                sym =>
                                  fstep; fstep
                                  · ftactic =>
                                      have hjLt : j.toNat < ncn := by omega
                                      have hj1 := bv64_inc_small j (by omega)
                                      have hcolIdx : (j * LBV + t).toNat =
                                          j.toNat * Ln + t.toNat := by
                                        have := mul65_add_lt (j := j.toNat) (by omega) hLnLe htLt
                                        rw [bv64_mul_add_small _ _ _ (by rw [hLn]; omega), hLn]
                                      have hcolLt : (j * LBV + t).toNat < 344 := by
                                        have := mul65_add_lt (j := j.toNat) (by omega) hLnLe htLt
                                        omega
                                      -- ternary `fq`
                                      refine wp_join_same_uncond (fun _ _ => ?_) (fun _ hJq => ?_)
                                      · sym =>
                                          fsteps_nogrp
                                          fcall hSinCos
                                          fsteps_nogrp
                                          · tactic => rw [hj1]; omega
                                          · tactic =>
                                              refine ⟨by rw [hj1]; omega, wb2, u2, _, hwb2, hu2,
                                                ?_, by assumption⟩
                                              omega
                                      · sym => fsteps; all_goals tactic => exact hJq _
                                  · ftactic =>
                                      sym =>
                                        fsteps_nogrp
                                        · tactic => rw [ht1]; omega
                                        · tactic =>
                                            exact ⟨by rw [ht1]; omega, wb2, u2, cols2, hwb2, hu2,
                                              hcols2, hm2⟩
                        · sym =>
                            fsteps_nogrp
                            fcall hSinCos; fsteps
                            all_goals tactic => exact hJs _
                  · sym =>
                      fsteps_nogrp
                      fcall hExp; fsteps_nogrp
                      fcall hExp; fsteps_nogrp
                      fcall hExp; fsteps_nogrp
                      fcall hExp; fsteps_nogrp
                      fcall hExp; fsteps
                      all_goals tactic => exact hJw _
          · ftactic =>
              sym =>
                fstep; fstep
                · ftactic =>
                    -- `nc == 0`: sum `wb`, divide into `out_k`
                    refine wp_loop_inv_same (ts := [i64, f64])
                      (fun (t, _, ()) => t.toNat ≤ Ln)
                      (fun (t, _, ()) => Ln - t.toNat)
                      (fun Jz hJz => ?_) (fun Jz (t, s, ()) htLeZ ihz => ?_)
                    · sym => fsteps; tactic => omega
                    · sym =>
                        fsteps_nogrp
                        · tactic =>
                            have ht1 := bv64_inc_small t (by omega)
                            rw [ht1]; omega
                        · tactic =>
                            have ht1 := bv64_inc_small t (by omega)
                            rw [ht1]; omega
                        · tactic =>
                            exact hRejoin false ows0 wb1 u1 cols1 a0 b0 kap0 m1
                              howsL hwb1 hu1 hcols1 haL0 hbL0 hkapL0 hm1
                        · ftactic =>
                            refine wp_loop_inv (ts := [i64])
                              (fun (t, ()) m2 =>
                                t.toNat ≤ Ln ∧
                                ∃ ows2, ows2.length = outLen ∧
                                  (array64 scrPtr wb1 ⋆ (array64 (scrPtr + 68 * 8) u1 ⋆
                                    (array64 (scrPtr + 136 * 8) cols1 ⋆
                                      (array64 (scrPtr + 480 * 8) a0 ⋆
                                        (array64 (scrPtr + 520 * 8) b0 ⋆
                                          (array64 (scrPtr + 530 * 8) kap0 ⋆
                                            (array64 outPtr ows2 ⋆ R))))))) m2)
                              (fun (t, ()) _ => Ln - t.toNat)
                              (fun Jo hJo => ?_) (fun Jo (t, ()) m2 hinvO ihO => ?_)
                            · sym => fsteps; tactic => exact ⟨by omega, ows0, howsL, hm1⟩
                            · rcases hinvO with ⟨htLeO, ows2, hows2, hm2⟩
                              sym =>
                                fsteps_nogrp
                                · tactic =>
                                    have ht1 := bv64_inc_small t (by omega)
                                    rw [ht1]; omega
                                · tactic =>
                                    have ht1 := bv64_inc_small t (by omega)
                                    refine ⟨by rw [ht1]; omega, _, ?_, by assumption⟩; omega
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

public theorem bwen_sc_ms_smooth_kernel_wp (Γ : Env)
    (hExp : Γ.Has "bwen_sc_exp" bwenScExpSpec)
    (hSinCos : Γ.Has "bwen_sc_sin_cos" bwenScSinCosSpec) :
    ∀ xs m Q X, bwenScMsSmoothKernelSpec xs m Q X →
      Func.wp Γ bwen_sc_ms_smooth_kernel_body xs m Q X := by
  rintro ⟨mW, deg, alpha, isMs1, outPtr, scrPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp bwen_sc_ms_smooth_kernel_body
  have h0n : (0 : BitVec 64).toNat = 0 := rfl
  have h1n : (1 : BitVec 64).toNat = 1 := rfl
  have h2n : (2 : BitVec 64).toNat = 2 := rfl
  have h5n : (5 : BitVec 64).toNat = 5 := rfl
  have h32n : (32 : BitVec 64).toNat = 32 := rfl
  sym =>
    fsteps_nogrp
    · tactic => exact hSpec.1 (Or.inl (by assumption))
    · tactic => exact hSpec.1 (Or.inr (Or.inl (by assumption)))
    · tactic => exact hSpec.1 (Or.inr (Or.inr (by omega)))
    · ftactic =>
        have hOutNe : outPtr ≠ 0#64 := by assumption
        have hScrNe : scrPtr ≠ 0#64 := by assumption
        have hMle32 : mW.toNat ≤ 32 := by omega
        obtain ⟨ows0, sws0, R, hm0, howsLen, hswsLen, hQ⟩ := hSpec.2 hOutNe hScrNe hMle32
        clear hSpec
        sym =>
          fsteps_nogrp
          tactic => exact hQ true _ sws0 _ (by omega) rfl (by fperm ‹_›)
    · ftactic =>
        have hOutNe : outPtr ≠ 0#64 := by assumption
        have hScrNe : scrPtr ≠ 0#64 := by assumption
        have hMle32 : mW.toNat ≤ 32 := by omega
        obtain ⟨ows0, sws0, R, hm0, howsLen, hswsLen, hQ⟩ := hSpec.2 hOutNe hScrNe hMle32
        clear hSpec
        -- 5 pure scalar joins (`d`, `d < 2`, `d > 10`, `md`, `d > md`)
        refine wp_join_same_uncond (fun _ _ => ?_) (fun _ hJ1 => ?_)
        · refine wp_join_same_uncond (fun _ _ => ?_) (fun _ hJ2 => ?_)
          · refine wp_join_same_uncond (fun _ _ => ?_) (fun _ hJ3 => ?_)
            · refine wp_join_same_uncond (fun _ _ => ?_) (fun _ hJ4 => ?_)
              · refine wp_join_same_uncond (fun _ _ => ?_) (fun _ hJ5 => ?_)
                · have hLtoNat : (2 * mW + 1 : BitVec 64).toNat = 2 * mW.toNat + 1 := by
                    rw [BitVec.toNat_add, BitVec.toNat_mul, h2n, h1n,
                      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                  have hLnLe : 2 * mW.toNat + 1 ≤ 65 := by omega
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
                        -- `cycles`, `nc`, `if (nc > 5) nc = 5`
                        refine wp_join_same_uncond (fun _ _ => ?_) (fun _ hJc => ?_)
                        · refine wp_join_same_uncond (fun _ _ => ?_) (fun _ hJn => ?_)
                          · refine wp_join_same (ts := [i64])
                              (fun (nc, ()) => nc.toNat ≤ 5)
                              (fun _ (nc, ()) hncLe => ?_) (fun _ hJ5c => ?_)
                            · fsplit_wp (smooth_fill_wp hExp hSinCos hLtoNat hLnLe howsLen
                                rfl hncLe hswsLen rfl rfl hm0 hQ)
                            · sym =>
                                fsteps_nogrp
                                · tactic => omega
                                · tactic => omega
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
