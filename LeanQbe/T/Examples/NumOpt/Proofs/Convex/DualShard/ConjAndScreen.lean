/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualShard.ConjAndScreen`: Conjugates, Column Finish & Cached Screening (`<= std3`)

Verifies `6` functions of `bwen_dual_shard.h` with `0` `maxHeartbeats` overrides and `0` `sorry`:
1. `bwen_ds_half_conj_hi_wp`: 1D half-line Fenchel conjugate upper bound.
2. `bwen_ds_coord_conj_hi_wp`: per-coordinate BWEN conjugate upper bound.
3. `bwen_ds_group_is_pure_wp`: zero-ridge unbounded-box detector.
4. `bwen_ds_screen_coord_bwen_wp`: single-coordinate Gap-Safe screening rule.
5. `bwen_ds_bwen_col_finish_wp`: 1-pass Cauchy-Schwarz enclose + conjugate + rare `iv_dot_f64`
   fallback + optional cache / inline screening.
6. `bwen_ds_screen_cached_wp`: zero-extra-`X`-read Tier-1 + Tier-2 cached-dot screening pass.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk false
set_option framecalc.normIdx false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualShard.ConjAndScreen

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.DualShard
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Helpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Half-Line & Bound Helpers -/

private theorem finSum_congr_dim {m1 m2 : Nat} (hm : m1 = m2) (f1 : Fin m1 → Rat)
    (f2 : Fin m2 → Rat) (hall : ∀ k (h1 : k < m1) (h2 : k < m2), f1 ⟨k, h1⟩ = f2 ⟨k, h2⟩) :
    finSum f1 = finSum f2 := by
  subst hm; exact finSum_congr fun i => hall i.val i.isLt i.isLt

private theorem halfConj_rho0_unb_neg {c bar_c a x : Rat}
    (hc : c ≤ bar_c) (hbar : bar_c ≤ 0) (ha : 0 ≤ a) (hax : a ≤ x) :
    c * x - (0 / 2) * ratSq x ≤ bar_c * a := by
  have h1 := Rat.mul_le_mul_of_nonneg_right hc (by grind : 0 ≤ x)
  have h2 := Rat.mul_le_mul_of_nonneg_left hax (by grind : 0 ≤ -bar_c)
  grind

private theorem halfConj_rho0_fin_pos {c bar_c b x : Rat}
    (hc : c ≤ bar_c) (hbar : 0 ≤ bar_c) (hx : 0 ≤ x) (hxb : x ≤ b) :
    c * x - (0 / 2) * ratSq x ≤ bar_c * b := by
  have h1 := Rat.mul_le_mul_of_nonneg_right hc hx
  have h2 := Rat.mul_le_mul_of_nonneg_left hxb hbar
  grind

private theorem decodeLoBound_cases {b : BitVec 64} {opt : Option Rat}
    (h : decodeLoBound b = some opt) :
    (f64IsFinite b = true ∧ opt = some (f64ValRat b)) ∨ (b = ivNInfBits ∧ opt = none) := by
  unfold decodeLoBound at h
  by_cases hf : f64IsFinite b = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact Or.inl ⟨hf, h.symm⟩
  · have hff := Bool.eq_false_iff.mpr hf
    simp only [hff, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hni : (b == 0xFFF0000000000000#64) = true
    · simp only [hni, ↓reduceIte, Option.some.injEq] at h; exact Or.inr ⟨beq_iff_eq.mp hni, h.symm⟩
    · have hnif := Bool.eq_false_iff.mpr hni; simp only [hnif, Bool.false_eq_true, ↓reduceIte] at h
      cases h

private theorem decodeHiBound_cases {b : BitVec 64} {opt : Option Rat}
    (h : decodeHiBound b = some opt) :
    (f64IsFinite b = true ∧ opt = some (f64ValRat b)) ∨ (b = ivPInfBits ∧ opt = none) := by
  unfold decodeHiBound at h
  by_cases hf : f64IsFinite b = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact Or.inl ⟨hf, h.symm⟩
  · have hff := Bool.eq_false_iff.mpr hf
    simp only [hff, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hpi : (b == 0x7FF0000000000000#64) = true
    · simp only [hpi, ↓reduceIte, Option.some.injEq] at h; exact Or.inr ⟨beq_iff_eq.mp hpi, h.symm⟩
    · have hpif := Bool.eq_false_iff.mpr hpi; simp only [hpif, Bool.false_eq_true, ↓reduceIte] at h
      cases h

private theorem decodeHiBound_of_not_nan_le {a b : BitVec 64}
    (ha : f64IsFinite a = true)
    (hNotNan : ¬((9218868437227405312 : BitVec 64).toNat < (b &&& 9223372036854775807).toNat))
    (hle : fcmpLeaf .le .d a b = true) :
    (f64IsFinite b = true ∧ decodeHiBound b = some (some (f64ValRat b)) ∧
      f64ValRat a ≤ f64ValRat b) ∨
    (b = ivPInfBits ∧ decodeHiBound b = some none) := by
  by_cases hbf : f64IsFinite b = true
  · left; exact ⟨hbf, by unfold decodeHiBound; simp [hbf], (fcmpLeaf_eq_rat_le ha hbf).mp hle⟩
  · right
    have hexp : f64Exp b = 2047 :=
      Nat.le_antisymm (Nat.lt_succ_iff.mp (f64Exp_lt b))
        (Nat.not_lt.mp fun hlt => hbf ((f64IsFinite_iff_exp_lt b).mpr hlt))
    have hnotLt : ¬(2047 * 2 ^ 52 < (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat) := hNotNan
    rw [f64AbsBits_eq_exp_mant, hexp] at hnotLt
    have hm0 : f64Mant b = 0 :=
      Nat.eq_zero_of_not_pos fun hp => hnotLt (Nat.lt_add_of_pos_right hp)
    have hdec := f64_toNat_decomp b; rw [hexp, hm0, Nat.add_zero] at hdec
    cases hs : f64Sign b
    · have hb : b = ivPInfBits := by
        apply BitVec.eq_of_toNat_eq; rw [hdec, hs]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; rfl
      exact ⟨hb, by rw [hb]; decide⟩
    · exfalso
      have hb : b = ivNInfBits := by
        apply BitVec.eq_of_toNat_eq; rw [hdec, hs]; simp only [↓reduceIte]; rfl
      rw [hb] at hle
      have hfa : (unpackFloat .d a).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
      unfold fcmpLeaf at hle
      have hni : unpackFloat .d ivNInfBits = .infinity .negative := rfl
      rw [hni] at hle
      cases hu : unpackFloat .d a <;> rw [hu] at hfa hle <;> cases hfa <;> cases hle

private theorem decodeHiBound_neg_of_lo {lj : BitVec 64} {lOpt : Option Rat}
    (h : decodeLoBound lj = some lOpt) :
    decodeHiBound (lj ^^^ 0x8000000000000000#64) = some (lOpt.map (fun l => -l)) := by
  rcases decodeLoBound_cases h with ⟨hf, rfl⟩ | ⟨rfl, rfl⟩
  · have hnf : f64IsFinite (lj ^^^ 0x8000000000000000#64) = true := by rwa [f64IsFinite_fneg]
    unfold decodeHiBound; simp only [hnf, ↓reduceIte, f64ValRat_neg, Option.map_some]
  · decide

private theorem fcmpLeaf_ge_zero_pinf : fcmpLeaf .ge .d ivPInfBits 0#64 = true := by decide
private theorem fcmpLeaf_le_zero_ninf : fcmpLeaf .le .d ivNInfBits 0#64 = true := by decide

/-! ## 2. `bwen_ds_half_conj_hi_wp` & `bwen_ds_coord_conj_hi_wp` -/

public theorem bwen_ds_half_conj_hi_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec) :
    ∀ xs m Q X, bwenHalfConjHiSpec xs m Q X →
      Func.wp Γ bwen_ds_half_conj_hi_body xs m Q X := by
  rintro ⟨barC, rhoJ, a, b, ⟨⟩⟩ mem Q X hQ
  dsimp only [Func.wp, bwen_ds_half_conj_hi_body]
  have hPinf : Q (ivPInfBits, ()) mem :=
    hQ ivPInfBits fun hf => by rw [f64IsFinite_pinf] at hf; cases hf
  sym =>
    fstep
    ftactic =>
      have hJpinf : J () mem := by apply hJ () mem; sym => fsteps; tactic => exact hPinf
      clear hJ
      sym =>
        fsteps_nogrp
        · -- `b == 0.0`
          tactic =>
            have hbarF : f64IsFinite barC = true :=
              (f64IsFinite_iff_expMask barC).mpr (by assumption)
            have hrhoF : f64IsFinite rhoJ = true :=
              (f64IsFinite_iff_expMask rhoJ).mpr (by assumption)
            have hrhoNN : 0 ≤ f64ValRat rhoJ := (fcmpLeaf_ge_zero_iff hrhoF).mp (by assumption)
            have haF : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
            have haNN : 0 ≤ f64ValRat a := (fcmpLeaf_ge_zero_iff haF).mp (by assumption)
            rcases decodeHiBound_of_not_nan_le haF (by assumption) (by assumption) with
              ⟨hbF, hbSome, _⟩ | ⟨hbPinf, _⟩
            · have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hbF).mp (by assumption)
              exact hQ 0#64 fun _ => ⟨hbarF, hrhoF, hrhoNN, haF, haNN, some (f64ValRat b), hbSome,
                fun c x _ hax hxb => by
                  dsimp only [hiSat] at hxb; have hx0 : x = 0 := by grind
                  subst hx0; rw [f64ValRat_zero]; unfold ratSq; grind⟩
            · have hbeq : fcmpLeaf .eq .d b 0 = true := by assumption
              rw [hbPinf] at hbeq; exact absurd hbeq (by decide)
        · -- `rho_j == 0.0`, finite `b`, `bar_c >= 0.0`
          fcall hMulHi; rename_i r hr
          fsteps
          tactic =>
            exact hQ r fun hrf => by
              obtain ⟨hbarF, hbF, hle⟩ := hr hrf
              have hrhoF : f64IsFinite rhoJ = true :=
                (f64IsFinite_iff_expMask rhoJ).mpr (by assumption)
              have haF : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
              have hrho0 : f64ValRat rhoJ = 0 := (fcmpLeaf_eq_zero_iff hrhoF).mp (by assumption)
              have haNN : 0 ≤ f64ValRat a := (fcmpLeaf_ge_zero_iff haF).mp (by assumption)
              have hbarNN : 0 ≤ f64ValRat barC := (fcmpLeaf_ge_zero_iff hbarF).mp (by assumption)
              refine ⟨hbarF, hrhoF, by rw [hrho0]; decide, haF, haNN, some (f64ValRat b),
                by unfold decodeHiBound; simp [hbF], fun c x hc hax hxb => ?_⟩
              rw [hrho0]; exact Rat.le_trans (halfConj_rho0_fin_pos hc hbarNN (by grind) hxb) hle
        · -- `rho_j == 0.0`, finite `b`, `bar_c < 0.0`, `(a == 0) ? 0 : mul_hi(bar_c, a)`
          fsteps
          · tactic =>
              have hbarF : f64IsFinite barC = true :=
                (f64IsFinite_iff_expMask barC).mpr (by assumption)
              have hrhoF : f64IsFinite rhoJ = true :=
                (f64IsFinite_iff_expMask rhoJ).mpr (by assumption)
              have haF : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
              have hbF : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
              have hrho0 : f64ValRat rhoJ = 0 := (fcmpLeaf_eq_zero_iff hrhoF).mp (by assumption)
              have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff haF).mp (by assumption)
              have hbarLe : f64ValRat barC ≤ 0 := by
                by_cases hle : f64ValRat barC ≤ 0
                · exact hle
                · exfalso; have h1 := (fcmpLeaf_ge_zero_iff hbarF).mpr (by grind)
                  have h2 : fcmpLeaf .ge .d barC 0#64 = false := by assumption
                  rw [h2] at h1; cases h1
              exact hQ 0#64 fun _ => ⟨hbarF, hrhoF, by rw [hrho0]; decide, haF, by rw [ha0]; decide,
                some (f64ValRat b), by unfold decodeHiBound; simp [hbF], fun c x hc hax _ => by
                  rw [hrho0, f64ValRat_zero]
                  have h1 :=
                    halfConj_rho0_unb_neg (a :=
                      0) hc hbarLe Rat.le_refl (by rw [ha0] at hax; exact hax)
                  grind⟩
          · fcall hMulHi; rename_i r hr
            fsteps
            tactic =>
              exact hQ r fun hrf => by
                obtain ⟨hbarF, haF, hle⟩ := hr hrf
                have hrhoF : f64IsFinite rhoJ = true :=
                  (f64IsFinite_iff_expMask rhoJ).mpr (by assumption)
                have hbF : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
                have hrho0 : f64ValRat rhoJ = 0 := (fcmpLeaf_eq_zero_iff hrhoF).mp (by assumption)
                have haNN : 0 ≤ f64ValRat a := (fcmpLeaf_ge_zero_iff haF).mp (by assumption)
                have hbarLe : f64ValRat barC ≤ 0 := by
                  by_cases hle' : f64ValRat barC ≤ 0
                  · exact hle'
                  · exfalso; have h1 := (fcmpLeaf_ge_zero_iff hbarF).mpr (by grind)
                    have h2 : fcmpLeaf .ge .d barC 0#64 = false := by assumption
                    rw [h2] at h1; cases h1
                refine ⟨hbarF, hrhoF, by rw [hrho0]; decide, haF, haNN, some (f64ValRat b),
                  by unfold decodeHiBound; simp [hbF], fun c x hc hax _ => ?_⟩
                rw [hrho0]; exact Rat.le_trans (halfConj_rho0_unb_neg hc hbarLe haNN hax) hle
        · -- `rho_j == 0.0`, `!iv_is_finite(b)`, `bar_c > 0.0`
          tactic => exact hPinf
        · -- `rho_j == 0.0`, `!iv_is_finite(b)`, `bar_c <= 0`, `(a == 0) ? 0 : mul_hi(bar_c, a)`
          fsteps
          · tactic =>
              have hbarF : f64IsFinite barC = true :=
                (f64IsFinite_iff_expMask barC).mpr (by assumption)
              have hrhoF : f64IsFinite rhoJ = true :=
                (f64IsFinite_iff_expMask rhoJ).mpr (by assumption)
              have haF : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
              have hrho0 : f64ValRat rhoJ = 0 := (fcmpLeaf_eq_zero_iff hrhoF).mp (by assumption)
              have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff haF).mp (by assumption)
              have hbDec : decodeHiBound b = some none := by
                rcases decodeHiBound_of_not_nan_le haF (by assumption) (by assumption) with ⟨hbF, _,
                  _⟩ | ⟨_, hs⟩
                · exfalso; exact absurd (by assumption) ((f64IsFinite_iff_expMask b).mp hbF)
                · exact hs
              have hbarLe : f64ValRat barC ≤ 0 := by
                by_cases hle : f64ValRat barC ≤ 0
                · exact hle
                · exfalso; have h1 := (fcmpLeaf_gt_zero_iff hbarF).mpr (by grind)
                  have h2 : fcmpLeaf .gt .d barC 0#64 = false := by assumption
                  rw [h2] at h1; cases h1
              exact hQ 0#64 fun _ => ⟨hbarF, hrhoF, by rw [hrho0]; decide, haF, by rw [ha0]; decide,
                none, hbDec, fun c x hc hax _ => by
                  rw [hrho0, f64ValRat_zero]
                  have h1 :=
                    halfConj_rho0_unb_neg (a :=
                      0) hc hbarLe Rat.le_refl (by rw [ha0] at hax; exact hax)
                  grind⟩
          · fcall hMulHi; rename_i r hr
            fsteps
            tactic =>
              exact hQ r fun hrf => by
                obtain ⟨hbarF, haF, hle⟩ := hr hrf
                have hrhoF : f64IsFinite rhoJ = true :=
                  (f64IsFinite_iff_expMask rhoJ).mpr (by assumption)
                have hrho0 : f64ValRat rhoJ = 0 := (fcmpLeaf_eq_zero_iff hrhoF).mp (by assumption)
                have haNN : 0 ≤ f64ValRat a := (fcmpLeaf_ge_zero_iff haF).mp (by assumption)
                have hbDec : decodeHiBound b = some none := by
                  rcases decodeHiBound_of_not_nan_le haF (by assumption) (by assumption) with ⟨hbF,
                    _, _⟩ | ⟨_, hs⟩
                  · exfalso; exact absurd (by assumption) ((f64IsFinite_iff_expMask b).mp hbF)
                  · exact hs
                have hbarLe : f64ValRat barC ≤ 0 := by
                  by_cases hle' : f64ValRat barC ≤ 0
                  · exact hle'
                  · exfalso; have h1 := (fcmpLeaf_gt_zero_iff hbarF).mpr (by grind)
                    have h2 : fcmpLeaf .gt .d barC 0#64 = false := by assumption
                    rw [h2] at h1; cases h1
                refine ⟨hbarF, hrhoF, by rw [hrho0]; decide, haF, haNN, none, hbDec,
                  fun c x hc hax _ => ?_⟩
                rw [hrho0]; exact Rat.le_trans (halfConj_rho0_unb_neg hc hbarLe haNN hax) hle
        · -- `rho_j > 0.0`
          fcall hMulLo; rename_i raLo hraLo
          fstep
          ftactic =>
            have hbarF : f64IsFinite barC = true :=
              (f64IsFinite_iff_expMask barC).mpr (by assumption)
            have hrhoF : f64IsFinite rhoJ = true :=
              (f64IsFinite_iff_expMask rhoJ).mpr (by assumption)
            have hrhoNN : 0 ≤ f64ValRat rhoJ := (fcmpLeaf_ge_zero_iff hrhoF).mp (by assumption)
            have haF : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
            have haNN : 0 ≤ f64ValRat a := (fcmpLeaf_ge_zero_iff haF).mp (by assumption)
            have ⟨bOpt, hbDec⟩ : ∃ bOpt, decodeHiBound b = some bOpt := by
              rcases decodeHiBound_of_not_nan_le haF (by assumption) (by assumption) with ⟨_, h,
                _⟩ | ⟨_, h⟩
              · exact ⟨_, h⟩
              · exact ⟨_, h⟩
            have hAfterLeft : J () mem := by
              apply hJ () mem
              sym =>
                fstep
                ftactic =>
                  have hJquad : J () mem := by
                    apply hJ () mem
                    sym =>
                      fcall hMulLo; rename_i twoRhoLo h2r
                      fstep
                      ftactic =>
                        have hJ2 : J () mem := by apply hJ () mem; sym => fsteps; tactic =>
                          exact hPinf
                        clear hJ
                        sym =>
                          fsteps_nogrp
                          fcall hMulHi; rename_i sqHi hsqHi
                          fcall hDivHi; rename_i r hr
                          fsteps
                          tactic =>
                            have h2rF0 : f64IsFinite twoRhoLo = true :=
                              (f64IsFinite_iff_expMask twoRhoLo).mpr (by assumption)
                            have h2rPos : 0 < f64ValRat twoRhoLo :=
                              (fcmpLeaf_gt_zero_iff h2rF0).mp (by assumption)
                            exact hQ r fun hrf => by
                              obtain ⟨hsqF, h2rF, _, hdivLe⟩ := hr hrf
                              obtain ⟨_, _, hsqLe⟩ := hsqHi hsqF
                              obtain ⟨_, _, h2rLe⟩ := h2r h2rF
                              have htwo : f64ValRat (4611686018427387904 : BitVec 64) = 2 :=
                                f64ValRat_two
                              rw [htwo] at h2rLe
                              have hrhoPos : 0 < f64ValRat rhoJ := by grind
                              refine ⟨hbarF, hrhoF, Rat.le_of_lt hrhoPos, haF, haNN, bOpt, hbDec,
                                fun c x hc hax _ => ?_⟩
                              have h1 := halfConj_fenchel_ineq_quad (x := x) hrhoPos hc (by grind)
                              have hinv := rat_one_div_le_one_div h2rPos h2rLe
                              have h2 :=
                                Rat.mul_le_mul_of_nonneg_left hinv (ratSq_nonneg (f64ValRat barC))
                              have h3 :=
                                Rat.mul_le_mul_of_nonneg_right (show ratSq (f64ValRat barC) ≤
                                  f64ValRat sqHi from hsqLe)
                                (rat_div_nonneg (a := 1) (by decide) h2rPos)
                              grind
                  clear hJ
                  sym =>
                    fsteps_nogrp
                    fcall hMulHi; rename_i rbHi hrbHi
                    fsteps_nogrp
                    fcall hMulLo; rename_i bbLo hbbLo
                    fcall hMulLo; rename_i rbbLo hrbbLo
                    fcall hMulLo; rename_i qLo hqLo
                    fcall hMulHi; rename_i linHi hlinHi
                    fcall hSubHi; rename_i r hr
                    fsteps
                    tactic =>
                      have hrbF : f64IsFinite rbHi = true :=
                        (f64IsFinite_iff_expMask rbHi).mpr (by assumption)
                      have hrbLeBar : f64ValRat rbHi ≤ f64ValRat barC :=
                        (fcmpLeaf_eq_rat_ge hbarF hrbF).mp (by assumption)
                      have hrbGe := (hrbHi hrbF).2.2
                      exact hQ r fun hrf => by
                        obtain ⟨hlinF, hqF, hsubLe⟩ := hr hrf
                        obtain ⟨_, hbF, hlinLe⟩ := hlinHi hlinF
                        obtain ⟨_, hrbbF, hqLe⟩ := hqLo hqF
                        obtain ⟨_, hbbF, hrbbLe⟩ := hrbbLo hrbbF
                        obtain ⟨_, _, hbbLe⟩ := hbbLo hbbF
                        have hhalf : f64ValRat (4602678819172646912 : BitVec 64) = 1 / 2 :=
                          f64ValRat_half
                        rw [hhalf] at hqLe
                        refine ⟨hbarF, hrhoF, hrhoNN, haF, haNN, some (f64ValRat b),
                          by unfold decodeHiBound; simp [hbF], fun c x hc hax hxb => ?_⟩
                        have h1 := halfConj_fenchel_ineq_hi hrhoNN hc (by grind) hxb (by grind)
                        have hqBd : f64ValRat qLo ≤ (f64ValRat rhoJ / 2) * ratSq (f64ValRat b) := by
                          have hm1 := Rat.mul_le_mul_of_nonneg_left hbbLe hrhoNN
                          have hm2 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hrbbLe hm1)
                            (rat_div_nonneg (a := (1 : Rat)) (b :=
                              (2 : Rat)) (by decide) (by decide))
                          unfold ratSq; grind
                        grind
            clear hJ
            sym =>
              fsteps_nogrp
              · tactic =>
                  have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff haF).mp (by assumption)
                  have hraF : f64IsFinite raLo = true :=
                    (f64IsFinite_iff_expMask raLo).mpr (by assumption)
                  have hbarLeRa : f64ValRat barC ≤ f64ValRat raLo :=
                    (fcmpLeaf_eq_rat_le hbarF hraF).mp (by assumption)
                  have hraLe := (hraLo hraF).2.2
                  exact hQ 0#64 fun _ =>
                    ⟨hbarF, hrhoF, hrhoNN, haF, by rw [ha0]; decide, bOpt, hbDec,
                    fun c x hc hax _ => by
                      have h1 := halfConj_fenchel_ineq_lo (a := 0) hrhoNN hc Rat.le_refl
                        (by rw [ha0] at hax; exact hax) (by rw [ha0] at hraLe; grind)
                      rw [f64ValRat_zero]
                      have h0 : f64ValRat barC * 0 - (f64ValRat rhoJ / 2) * ratSq 0 = 0 := by
                        unfold ratSq; grind
                      rw [h0] at h1; exact h1⟩
              · fcall hMulLo; rename_i aaLo haaLo
                fcall hMulLo; rename_i raaLo hraaLo
                fcall hMulLo; rename_i qLo hqLo
                fcall hMulHi; rename_i linHi hlinHi
                fcall hSubHi; rename_i r hr
                fsteps
                tactic =>
                  have hraF : f64IsFinite raLo = true :=
                    (f64IsFinite_iff_expMask raLo).mpr (by assumption)
                  have hbarLeRa : f64ValRat barC ≤ f64ValRat raLo :=
                    (fcmpLeaf_eq_rat_le hbarF hraF).mp (by assumption)
                  have hraLe := (hraLo hraF).2.2
                  exact hQ r fun hrf => by
                    obtain ⟨hlinF, hqF, hsubLe⟩ := hr hrf
                    obtain ⟨_, _, hlinLe⟩ := hlinHi hlinF
                    obtain ⟨_, hraaF, hqLe⟩ := hqLo hqF
                    obtain ⟨_, haaF, hraaLe⟩ := hraaLo hraaF
                    obtain ⟨_, _, haaLe⟩ := haaLo haaF
                    have hhalf : f64ValRat (4602678819172646912 : BitVec 64) = 1 / 2 :=
                      f64ValRat_half
                    rw [hhalf] at hqLe
                    refine ⟨hbarF, hrhoF, hrhoNN, haF, haNN, bOpt, hbDec, fun c x hc hax _ => ?_⟩
                    have h1 := halfConj_fenchel_ineq_lo hrhoNN hc haNN hax (by grind)
                    have hqBd : f64ValRat qLo ≤ (f64ValRat rhoJ / 2) * ratSq (f64ValRat a) := by
                      have hm1 := Rat.mul_le_mul_of_nonneg_left haaLe hrhoNN
                      have hm2 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hraaLe hm1)
                        (rat_div_nonneg (a := (1 : Rat)) (b := (2 : Rat)) (by decide) (by decide))
                      unfold ratSq; grind
                    grind

public theorem bwen_ds_coord_conj_hi_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hHalf : Γ.Has "bwen_ds_half_conj_hi" bwenHalfConjHiSpec) :
    ∀ xs m Q X, bwenDsCoordConjHiSpec xs m Q X →
      Func.wp Γ bwen_ds_coord_conj_hi_body xs m Q X := by
  rintro ⟨probPtr, j, vLo, vHi, ⟨⟩⟩ mem Q X ⟨ps, pb, R, hm, hMeta, hjLt, hCol, hQ⟩
  dsimp only [Func.wp, bwen_ds_coord_conj_hi_body]
  rcases hMeta with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hlpL, hlnL, hrhoL, hloL, hhiL, _, _⟩
  rcases hCol with ⟨hlpF, hlpNN, hlnF, hlnNN, hrhoF, hrhoNN, loO, hiO, hloDec, hhiDec, _⟩
  have hPinf : Q (ivPInfBits, ()) mem :=
    hQ ivPInfBits fun hf => by rw [f64IsFinite_pinf] at hf; cases hf
  have hmU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      (if ps.nGroups = 0#64 then emp
       else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
            array64 ps.pGroupW pb.gWws) ⋆ R) mem := hm
  clear hm
  have hjLp : j.toNat < pb.lpWs.length := hlpL ▸ hjLt
  have hjLn : j.toNat < pb.lnWs.length := hlnL ▸ hjLt
  have hjRh : j.toNat < pb.rhoWs.length := hrhoL ▸ hjLt
  have hjLo : j.toNat < pb.loWs.length := hloL ▸ hjLt
  have hjHi : j.toNat < pb.hiWs.length := hhiL ▸ hjLt
  have glp : pb.lpWs[j.toNat]'hjLp = pb.lpWs.getD j.toNat 0#64 := getElem_eq_getD _ 0#64 hjLp rfl
  have gln : pb.lnWs[j.toNat]'hjLn = pb.lnWs.getD j.toNat 0#64 := getElem_eq_getD _ 0#64 hjLn rfl
  have grh : pb.rhoWs[j.toNat]'hjRh = pb.rhoWs.getD j.toNat 0#64 := getElem_eq_getD _ 0#64 hjRh rfl
  have glo : pb.loWs[j.toNat]'hjLo = pb.loWs.getD j.toNat 0#64 := getElem_eq_getD _ 0#64 hjLo rfl
  have ghi : pb.hiWs[j.toNat]'hjHi = pb.hiWs.getD j.toNat 0#64 := getElem_eq_getD _ 0#64 hjHi rfl
  let lp := pb.lpWs.getD j.toNat 0#64; let ln := pb.lnWs.getD j.toNat 0#64
  let rj := pb.rhoWs.getD j.toNat 0#64; let lj := pb.loWs.getD j.toNat 0#64
  let hjW := pb.hiWs.getD j.toNat 0#64
  have hPosOk : ∀ psiP : BitVec 64,
      (fcmpLeaf .ge .d hjW 0#64 = true →
        f64IsFinite psiP = true ∧
        ∀ v z : Rat, v ≤ f64ValRat vHi → 0 ≤ z → loSat loO z → hiSat hiO z →
          v * z ≤ f64ValRat lp * z + (f64ValRat rj / 2) * ratSq z + f64ValRat psiP) →
      ∀ psiN : BitVec 64,
      (fcmpLeaf .le .d lj 0#64 = true →
        f64IsFinite psiN = true ∧
        ∀ v z : Rat, f64ValRat vLo ≤ v → z ≤ 0 → loSat loO z → hiSat hiO z →
          v * z ≤ f64ValRat ln * (-z) + (f64ValRat rj / 2) * ratSq z + f64ValRat psiN) →
      f64IsFinite vLo = true → f64IsFinite vHi = true →
      ∀ r : BitVec 64,
        (fcmpLeaf .ge .d hjW 0#64 = true → f64ValRat psiP ≤ f64ValRat r) →
        (fcmpLeaf .le .d lj 0#64 = true → f64ValRat psiN ≤ f64ValRat r) →
        f64IsFinite r = true →
        f64IsFinite vLo = true ∧ f64IsFinite vHi = true ∧
        ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ (hj : j.toNat < P.p) (v z : Rat),
          f64ValRat vLo ≤ v → v ≤ f64ValRat vHi →
          loSat (P.lo ⟨j.toNat, hj⟩) z → hiSat (P.hi ⟨j.toNat, hj⟩) z →
          v * z ≤ P.penCoord ⟨j.toNat, hj⟩ z + f64ValRat r := by
    intro psiP hP psiN hN hvLoF hvHiF r hleP hleN _
    refine ⟨hvLoF, hvHiF, fun P hVal hj v z hv1 hv2 hloS hhiS => ?_⟩
    have hCj := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hj⟩
    have hloEq : loO = P.lo ⟨j.toNat, hj⟩ := Option.some.inj (hloDec.symm.trans hCj.2.2.2.2.2.2.1)
    have hhiEq : hiO = P.hi ⟨j.toNat, hj⟩ := Option.some.inj (hhiDec.symm.trans hCj.2.2.2.2.2.2.2)
    have hlpEq : f64ValRat lp = P.lamPos ⟨j.toNat, hj⟩ := hCj.2.1
    have hlnEq : f64ValRat ln = P.lamNeg ⟨j.toNat, hj⟩ := hCj.2.2.2.1
    have hrjEq : f64ValRat rj = P.rho ⟨j.toNat, hj⟩ := hCj.2.2.2.2.2.1
    subst hloEq hhiEq
    by_cases hz : 0 ≤ z
    · have hge0 : fcmpLeaf .ge .d hjW 0#64 = true := by
        rcases decodeHiBound_cases hhiDec with ⟨hhF, hhiS'⟩ | ⟨hpi, _⟩
        · rw [hhiS'] at hhiS
          exact (fcmpLeaf_ge_zero_iff hhF).mpr (by dsimp only [hiSat] at hhiS; grind)
        · dsimp only [hjW]; rw [hpi]; exact fcmpLeaf_ge_zero_pinf
      have h1 := (hP hge0).2 v z hv2 hz hloS hhiS
      have h2 := hleP hge0
      unfold UnifiedProb.penCoord ratPosPart ratNegPart
      rw [← hlpEq, ← hlnEq, ← hrjEq]
      by_cases hz0 : z ≤ 0
      · have hzE : z = 0 := by grind
        subst hzE; simp only [hz, ↓reduceIte, ratSq] at h1 ⊢; grind
      · simp only [hz, hz0, ↓reduceIte]; grind
    · have hzle : z ≤ 0 := by grind
      have hle0 : fcmpLeaf .le .d lj 0#64 = true := by
        rcases decodeLoBound_cases hloDec with ⟨hlF, hloS'⟩ | ⟨hni, _⟩
        · rw [hloS'] at hloS
          exact (fcmpLeaf_le_zero_iff hlF).mpr (by dsimp only [loSat] at hloS; grind)
        · dsimp only [lj]; rw [hni]; exact fcmpLeaf_le_zero_ninf
      have h1 := (hN hle0).2 v z hv1 hzle hloS hhiS
      have h2 := hleN hle0
      unfold UnifiedProb.penCoord ratPosPart ratNegPart
      rw [← hlpEq, ← hlnEq, ← hrjEq]
      simp only [hz, hzle, ↓reduceIte]; grind
  sym =>
    fstep
    ftactic =>
      have hJpinf : J () mem := by apply hJ () mem; sym => fsteps; tactic => exact hPinf
      clear hJ
      sym =>
        fsteps_nogrp
        fstep
        ftactic =>
          have hvLoF : f64IsFinite vLo = true := (f64IsFinite_iff_expMask vLo).mpr (by assumption)
          have hvHiF : f64IsFinite vHi = true := (f64IsFinite_iff_expMask vHi).mpr (by assumption)
          -- Join after `if (has_pos)`
          have hJpos : ∀ (psiP : BitVec 64),
              (fcmpLeaf .ge .d hjW 0#64 = true →
                f64IsFinite psiP = true ∧
                ∀ v z : Rat, v ≤ f64ValRat vHi → 0 ≤ z → loSat loO z → hiSat hiO z →
                  v * z ≤ f64ValRat lp * z + (f64ValRat rj / 2) * ratSq z + f64ValRat psiP) →
              J (psiP, ()) mem := by
            intro psiP hP
            apply hJ (psiP, ()) mem
            sym =>
              fstep
              ftactic =>
                -- Join after `if (has_neg)`
                have hJneg : ∀ (psiN : BitVec 64),
                    (fcmpLeaf .le .d lj 0#64 = true →
                      f64IsFinite psiN = true ∧
                      ∀ v z : Rat, f64ValRat vLo ≤ v → z ≤ 0 → loSat loO z → hiSat hiO z →
                        v * z ≤ f64ValRat ln * (-z) + (f64ValRat rj / 2) * ratSq z +
                          f64ValRat psiN) →
                    J (psiN, ()) mem := by
                  intro psiN hN
                  apply hJ (psiN, ()) mem
                  sym =>
                    fsteps
                    · tactic =>
                        exact hQ ivQNaNBits fun hf => by rw [f64IsFinite_qnan] at hf; cases hf
                    · tactic =>
                        exact hQ ivQNaNBits fun hf => by rw [f64IsFinite_qnan] at hf; cases hf
                    · -- `has_pos && has_neg`: `psiP > psiN` -> `psiP`
                      tactic =>
                        have hpge : fcmpLeaf .ge .d (pb.hiWs[j.toNat]'hjHi) 0#64 = true := by
                          assumption
                        have hnle : fcmpLeaf .le .d (pb.loWs[j.toNat]'hjLo) 0#64 = true := by
                          assumption
                        rw [ghi] at hpge; rw [glo] at hnle
                        have hPF := (hP hpge).1; have hNF := (hN hnle).1
                        have hgt : f64ValRat psiN < f64ValRat psiP :=
                          (fcmpLeaf_eq_rat_gt hPF hNF).mp (by assumption)
                        exact hQ psiP fun hrf => hPosOk psiP hP psiN hN hvLoF hvHiF psiP
                          (fun _ => Rat.le_refl) (fun _ => Rat.le_of_lt hgt) hrf
                    · -- `has_pos && has_neg`: `!(psiP > psiN)` -> `psiN`
                      tactic =>
                        have hpge : fcmpLeaf .ge .d (pb.hiWs[j.toNat]'hjHi) 0#64 = true := by
                          assumption
                        have hnle : fcmpLeaf .le .d (pb.loWs[j.toNat]'hjLo) 0#64 = true := by
                          assumption
                        rw [ghi] at hpge; rw [glo] at hnle
                        have hPF := (hP hpge).1; have hNF := (hN hnle).1
                        have hle : f64ValRat psiP ≤ f64ValRat psiN := by
                          by_cases h : f64ValRat psiP ≤ f64ValRat psiN
                          · exact h
                          · exfalso; have h1 := (fcmpLeaf_eq_rat_gt hPF hNF).mpr (by grind)
                            have h2 : fcmpLeaf .gt .d psiP psiN = false := by assumption
                            rw [h2] at h1; cases h1
                        exact hQ psiN fun hrf => hPosOk psiP hP psiN hN hvLoF hvHiF psiN
                          (fun _ => hle) (fun _ => Rat.le_refl) hrf
                    · -- `has_pos && !has_neg` -> `psiP`
                      tactic =>
                        have hnF : fcmpLeaf .le .d (pb.loWs[j.toNat]'hjLo) 0#64 = false := by
                          assumption
                        rw [glo] at hnF
                        exact hQ psiP fun hrf => hPosOk psiP hP psiN hN hvLoF hvHiF psiP
                          (fun _ => Rat.le_refl) (fun ht => by rw [hnF] at ht; cases ht) hrf
                    · -- `!has_pos` -> `psiN`
                      tactic =>
                        have hpF : fcmpLeaf .ge .d (pb.hiWs[j.toNat]'hjHi) 0#64 = false := by
                          assumption
                        rw [ghi] at hpF
                        exact hQ psiN fun hrf => hPosOk psiP hP psiN hN hvLoF hvHiF psiN
                          (fun ht => by rw [hpF] at ht; cases ht) (fun _ => Rat.le_refl) hrf
                clear hJ
                sym =>
                  fsteps_nogrp
                  · -- `has_neg` branch: `a_neg = (hj < 0) ? -hj : 0`
                    fstep
                    ftactic =>
                      have hJan : ∀ aNeg : BitVec 64,
                          (f64IsFinite aNeg = true ∧ 0 ≤ f64ValRat aNeg ∧
                           ∀ z : Rat, z ≤ 0 → hiSat hiO z → f64ValRat aNeg ≤ -z) →
                          J (aNeg, ()) mem := by
                        intro aNeg ⟨haNF, haNN, haNle⟩
                        apply hJ (aNeg, ()) mem
                        sym =>
                          fsteps_nogrp
                          fcall hSubHi; rename_i barCn hBarCn
                          fsteps_nogrp
                          fcall hHalf; rename_i psiN hPsiN
                          fsteps_nogrp
                          · tactic =>
                              intro _
                              have hpsiNF : f64IsFinite psiN = true :=
                                (f64IsFinite_iff_expMask psiN).mpr (by assumption)
                              refine ⟨hpsiNF, fun v z hv1 hzle hloS hhiS => ?_⟩
                              obtain ⟨hbcF, _, _, _, _, bOpt, hbDec, hFenc⟩ := hPsiN hpsiNF
                              obtain ⟨_, _, hbcLe⟩ := hBarCn hbcF
                              rw [f64ValRat_neg] at hbcLe
                              have hnegLo := decodeHiBound_neg_of_lo hloDec
                              rw [← glo] at hnegLo
                              rw [hnegLo, Option.some.injEq] at hbDec
                              have hhiNeg : hiSat bOpt (-z) := by
                                rw [← hbDec]
                                cases hlo : loO with
                                | none => trivial
                                | some l =>
                                  rw [hlo] at hloS; dsimp only [loSat] at hloS
                                  dsimp only [hiSat, Option.map_some]; grind
                              have hf := hFenc (-v - f64ValRat ln) (-z)
                                (by dsimp only [ln]; rw [← gln]; grind) (haNle z hzle hhiS) hhiNeg
                              have hsq : ratSq (-z) = ratSq z := by unfold ratSq; grind
                              rw [hsq, grh] at hf; grind
                          · tactic => exact hPinf
                      clear hJ
                      sym =>
                        fsteps_nogrp
                        · tactic =>
                            have hltH : fcmpLeaf .lt .d (pb.hiWs[j.toNat]'hjHi) 0#64 =
                              true := by assumption
                            rw [ghi] at hltH
                            rcases decodeHiBound_cases hhiDec with ⟨hhF, hhE⟩ | ⟨hpi, _⟩
                            · have hneg : f64ValRat hjW < 0 := (fcmpLeaf_lt_zero_iff hhF).mp hltH
                              have hnf : f64IsFinite (hjW ^^^ 0x8000000000000000#64) = true := by
                                rwa [f64IsFinite_fneg]
                              refine ⟨by rw [ghi]; exact hnf, by rw [ghi, f64ValRat_neg]; grind,
                                fun z _ hhiS => ?_⟩
                              rw [ghi, f64ValRat_neg]; rw [hhE] at hhiS; dsimp only [hiSat] at hhiS
                              grind
                            · exfalso; rw [hpi] at hltH; exact absurd hltH (by decide)
                        · tactic =>
                            have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
                            exact ⟨f64IsFinite_zero, by rw [hz0]; decide,
                              fun z hz _ => by rw [hz0]; grind⟩
                  · tactic =>
                      intro ht
                      have hnF : fcmpLeaf .le .d (pb.loWs[j.toNat]'hjLo) 0#64 = false := by
                        assumption
                      rw [glo] at hnF; rw [hnF] at ht; cases ht
          clear hJ
          sym =>
            fsteps_nogrp
            · -- `has_pos` branch: `a_pos = (lj > 0) ? lj : 0`
              fstep
              ftactic =>
                have hJap : ∀ aPos : BitVec 64,
                    (f64IsFinite aPos = true ∧ 0 ≤ f64ValRat aPos ∧
                     ∀ z : Rat, 0 ≤ z → loSat loO z → f64ValRat aPos ≤ z) →
                    J (aPos, ()) mem := by
                  intro aPos ⟨haPF, haPNN, haPle⟩
                  apply hJ (aPos, ()) mem
                  sym =>
                    fsteps_nogrp
                    fcall hSubHi; rename_i barCp hBarCp
                    fsteps_nogrp
                    fcall hHalf; rename_i psiP hPsiP
                    fsteps_nogrp
                    · tactic =>
                        intro _
                        have hpsiPF : f64IsFinite psiP = true :=
                          (f64IsFinite_iff_expMask psiP).mpr (by assumption)
                        refine ⟨hpsiPF, fun v z hv2 hzge hloS hhiS => ?_⟩
                        obtain ⟨hbcF, _, _, _, _, bOpt, hbDec, hFenc⟩ := hPsiP hpsiPF
                        obtain ⟨_, _, hbcLe⟩ := hBarCp hbcF
                        rw [ghi, hhiDec, Option.some.injEq] at hbDec
                        have hf := hFenc (v - f64ValRat lp) z
                          (by dsimp only [lp]; rw [← glp]; grind) (haPle z hzge hloS) (hbDec ▸ hhiS)
                        rw [grh] at hf; grind
                    · tactic => exact hPinf
                clear hJ
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have hgtL : fcmpLeaf .gt .d (pb.loWs[j.toNat]'hjLo) 0#64 = true := by
                        assumption
                      rw [glo] at hgtL
                      rcases decodeLoBound_cases hloDec with ⟨hlF, hlE⟩ | ⟨hni, _⟩
                      · have hpos : 0 < f64ValRat lj := (fcmpLeaf_gt_zero_iff hlF).mp hgtL
                        refine ⟨by rw [glo]; exact hlF, by rw [glo]; grind, fun z _ hloS => ?_⟩
                        rw [glo]; rw [hlE] at hloS; exact hloS
                      · exfalso; rw [hni] at hgtL; exact absurd hgtL (by decide)
                  · tactic =>
                      have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
                      exact ⟨f64IsFinite_zero, by rw [hz0]; decide,
                        fun z hz _ => by rw [hz0]; exact hz⟩
            · tactic =>
                intro ht
                have hpF : fcmpLeaf .ge .d (pb.hiWs[j.toNat]'hjHi) 0#64 = false := by
                  assumption
                rw [ghi] at hpF; rw [hpF] at ht; cases ht

/-! ## 3. `bwen_ds_group_is_pure_wp`, `bwen_ds_screen_coord_bwen_wp`, `bwen_ds_bwen_col_finish_wp`
-/

public theorem bwen_ds_group_is_pure_wp (Γ : Env) :
    ∀ xs m Q X, bwenDsGroupIsPureSpec xs m Q X →
      Func.wp Γ bwen_ds_group_is_pure_body xs m Q X := by
  rintro ⟨probPtr, g0, g1, ⟨⟩⟩ mem Q X ⟨ps, pb, R, hm, hMeta, hg01, hg1p, hQ⟩
  dsimp only [Func.wp, bwen_ds_group_is_pure_body]
  rcases hMeta with ⟨_, _, _, hpM, _, _, _, _, _, _, _, _, _, _, _, _, hrhoL, hloL, hhiL, _, _⟩
  have hmU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      (if ps.nGroups = 0#64 then emp
       else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
            array64 ps.pGroupW pb.gWws) ⋆ R) mem := hm
  clear hm
  have hRetF : Q (false, ()) mem := hQ false (fun h => nomatch h)
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_same (ts := [i64])
        (fun (j, ()) => g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
          ∀ (P : UnifiedProb), ValidatedProb ps pb P →
            ∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < j.toNat →
              P.rho k = 0 ∧ P.lo k = none ∧ P.hi k = none)
        (fun (j, ()) => g1.toNat - j.toNat)
        (fun J1 hJ1 => by sym => fsteps_nogrp; tactic =>
          exact ⟨Nat.le_refl _, hg01, fun _ _ _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩)
        (fun J1 (j, ()) hinv1 ih1 => ?_)
      rcases hinv1 with ⟨hjLo, hjHi, hPure⟩
      sym =>
        fsteps_nogrp
        all_goals ftactic => try exact hRetF
        · tactic =>
            have hjLt : j.toNat < g1.toNat := by assumption
            have hj1 := bv64_add1_toNat j
              (Nat.lt_of_le_of_lt (Nat.le_trans hjLt (Nat.le_trans hg1p hpM)) (by decide))
            rw [hj1]; exact Nat.sub_lt_sub_left hjLt (Nat.lt_succ_self _)
        · tactic =>
            have hjLt : j.toNat < g1.toNat := by assumption
            have hjLtP : j.toNat < ps.p.toNat := Nat.lt_of_lt_of_le hjLt hg1p
            have hj1 := bv64_add1_toNat j
              (Nat.lt_of_le_of_lt (Nat.le_trans hjLtP hpM) (by decide))
            refine ⟨hj1 ▸ Nat.le_trans hjLo (Nat.le_succ _), hj1 ▸ hjLt,
              fun P hVal k hk1 hk2 => ?_⟩
            rw [hj1] at hk2
            by_cases hkj : k.val < j.toNat
            · exact hPure P hVal k hk1 hkj
            · have hkeq : k.val = j.toNat := eq_of_lt_succ_not_lt hk2 hkj
              have hCj := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k
              have hjRh : j.toNat < pb.rhoWs.length := hrhoL ▸ hjLtP
              have hjLoW : j.toNat < pb.loWs.length := hloL ▸ hjLtP
              have hjHiW : j.toNat < pb.hiWs.length := hhiL ▸ hjLtP
              have grh : pb.rhoWs[j.toNat]'hjRh = pb.rhoWs.getD k.val 0#64 :=
                getElem_eq_getD _ 0#64 hjRh hkeq.symm
              have glo : pb.loWs[j.toNat]'hjLoW = pb.loWs.getD k.val 0#64 :=
                getElem_eq_getD _ 0#64 hjLoW hkeq.symm
              have ghi : pb.hiWs[j.toNat]'hjHiW = pb.hiWs.getD k.val 0#64 :=
                getElem_eq_getD _ 0#64 hjHiW hkeq.symm
              have hrho0 : P.rho k = 0 := by
                rw [← hCj.2.2.2.2.2.1]
                by_cases h0 : f64ValRat (pb.rhoWs.getD k.val 0#64) = 0
                · exact h0
                · exfalso
                  have hne := (fcmpLeaf_ne_zero_iff hCj.2.2.2.2.1).mpr h0
                  have hf : fcmpLeaf .ne .d (pb.rhoWs[j.toNat]'hjRh) 0#64 = false := by
                    assumption
                  rw [grh] at hf; exact Bool.false_ne_true (hf.symm.trans hne)
              have hloN : P.lo k = none := by
                rcases decodeLoBound_cases hCj.2.2.2.2.2.2.1 with ⟨hf, _⟩ | ⟨_, hne⟩
                · exfalso; exact absurd (glo ▸ by assumption) ((f64IsFinite_iff_expMask _).mp hf)
                · exact hne
              have hhiN : P.hi k = none := by
                rcases decodeHiBound_cases hCj.2.2.2.2.2.2.2 with ⟨hf, _⟩ | ⟨_, hne⟩
                · exfalso; exact absurd (ghi ▸ by assumption) ((f64IsFinite_iff_expMask _).mp hf)
                · exact hne
              exact ⟨hrho0, hloN, hhiN⟩
        · tactic =>
            have hjEq : j.toNat = g1.toNat := by
              first
              | exact Nat.le_antisymm hjHi (by assumption)
              | exact Nat.le_antisymm hjHi (Nat.not_lt.mp (by assumption))
            exact hQ true fun _ P hVal k hk1 hk2 => hPure P hVal k hk1 (hjEq.symm ▸ hk2)

public theorem bwen_ds_screen_coord_bwen_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec) :
    ∀ xs m Q X, bwenDsScreenCoordBwenSpec xs m Q X →
      Func.wp Γ bwen_ds_screen_coord_bwen_body xs m Q X := by
  rintro ⟨probPtr, j, vLo, vHi, cnHi, outPtr, ⟨⟩⟩ mem Q X ⟨ps, pb, out0, R, hm, hMeta, hjLt, hQ⟩
  dsimp only [Func.wp, bwen_ds_screen_coord_bwen_body]
  rcases hMeta with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hlpL, hlnL, hrhoL, hloL, hhiL, _, _⟩
  have hmU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      (if ps.nGroups = 0#64 then emp
       else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
            array64 ps.pGroupW pb.gWws) ⋆
      array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo, out0.tmp_hi,
        out0.inv_1mc_hi, out0.ct_hi, out0.eta_n, out0.partial_conj_hi, out0.partial_reg_hi,
        out0.pS4, out0.pA2_4, out0.pCacheVlo, out0.pCacheVhi, out0.pCacheCn, out0.pScreenOut,
        out0.screenBase, out0.certified, out0.screenedCount, out0.errCode] ⋆ R) mem := by
    unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem BwenDsOutStruct.toWords at hm
    exact sep_cast hm (by ac_rfl)
  clear hm
  have hRetAny : ∀ r : BitVec 8, Q (r, ()) mem := hQ
  sym =>
    fsteps_nogrp
    · -- `lj == hj`: `(lj == 0.0) ? ZERO : LO`
      fsteps
      all_goals tactic => exact hRetAny _
    · -- `lj != hj`
      fstep
      ftactic =>
        have hJact1 : J () mem := by apply hJ () mem; sym => fsteps; tactic => exact hRetAny _
        clear hJ
        sym =>
          fsteps_nogrp
          all_goals ftactic => try exact hRetAny _
          · fcall hMulHi; rename_i delta _
            fsteps_nogrp
            fcall hSubLo; rename_i vloS _
            fsteps_nogrp
            fcall hAddHi; rename_i vhiS _
            fsteps_nogrp
            fstep
            ftactic =>
              have hJact2 : J () mem := by apply hJ () mem; sym => fsteps; tactic => exact hRetAny _
              clear hJ
              sym =>
                fsteps_nogrp
                fstep
                ftactic =>
                  have hJafterZero : J () mem := by
                    apply hJ () mem
                    sym =>
                      fsteps_nogrp
                      fstep
                      ftactic =>
                        have hJafterLo : J () mem := by
                          apply hJ () mem
                          sym =>
                            fsteps
                            all_goals ftactic =>
                              first
                              | (guard_target = Q _ mem; exact hRetAny _)
                              | (sym =>
                                  fcall hMulHi; rename_i _ _
                                  fsteps
                                  fcall hAddHi; rename_i _ _
                                  fsteps
                                  all_goals tactic => exact hRetAny _)
                        clear hJ
                        sym =>
                          fsteps
                          all_goals ftactic =>
                            first
                            | (guard_target = Q _ mem; exact hRetAny _)
                            | (guard_target = J () mem; exact hJafterLo)
                            | (sym =>
                                fcall hMulLo; rename_i _ _
                                fsteps
                                fcall hAddLo; rename_i _ _
                                fsteps
                                all_goals tactic => first | exact hRetAny _ | exact hJafterLo)
                  clear hJ
                  sym =>
                    fsteps
                    all_goals tactic => first | exact hRetAny _ | exact hJafterZero

public theorem bwen_ds_bwen_col_finish_wp (Γ : Env)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hEnc : Γ.Has "bwen_ds_enclose_col" bwenDsEncloseColSpec)
    (hCoord : Γ.Has "bwen_ds_coord_conj_hi" bwenDsCoordConjHiSpec)
    (hScr : Γ.Has "bwen_ds_screen_coord_bwen" bwenDsScreenCoordBwenSpec) :
    ∀ xs m Q X, bwenDsBwenColFinishSpec xs m Q X →
      Func.wp Γ bwen_ds_bwen_col_finish_body xs m Q X := by
  rintro ⟨probPtr, j, s, a2, thetaPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, thetaWs, out0, ab, R, hm, hMeta, hCtx, hjLt, hCol, hColX, hCacheL, hScrL,
     ⟨hsF, ha2F, ha2NN, hSerr, hXerr⟩, hQ⟩
  dsimp only [Func.wp, bwen_ds_bwen_col_finish_body]
  have hPnM : ps.n.toNat ≤ bwenMaxDim := hMeta.2.1
  have hn58 : ps.n.toNat < 2 ^ 58 := Nat.lt_of_le_of_lt hPnM (by decide)
  have hthL : thetaWs.length = ps.n.toNat := hCtx.1
  -- Step 1: call `bwen_ds_enclose_col(s, a2, out)`
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call rfl (hEnc _ mem _ X ⟨out0,
        ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ DsAuxMem out0 ab ⋆ R,
        sep_cast hm (by ac_rfl), fun cn out1 m1 hme1 hrad1 hscr1 _ hm1 hcn => ?_⟩)
      have hAuxEq1 : DsAuxMem out1 ab = DsAuxMem out0 ab := by
        unfold DsAuxMem
        rw [hme1.2.2.2.1, hme1.2.2.2.2.1, hme1.2.2.2.2.2.1, hme1.2.2.2.2.2.2.1,
            hme1.2.2.2.2.2.2.2.1, hme1.2.2.2.2.2.2.2.2.1]
      -- Join after `if (iv_is_finite(cn))`
      have hm1U : (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
          BwenDsOutMem outPtr out1 ⋆ DsAuxMem out0 ab ⋆ R) m1 := sep_cast hm1 (by ac_rfl)
      clear hm hm1
      -- Step through `if (iv_is_finite(cn))` -> `if (!iv_is_finite(cj))` -> cache -> screen
      sym =>
        fsteps_nogrp
        fstep
        ftactic =>
          have hJafterCn : ∀ (cj1 : BitVec 64),
              (f64IsFinite cj1 = true →
                ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ (hj : j.toNat < P.p) (z : Rat),
                  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
                  loSat (P.lo ⟨j.toNat, hj⟩) z → hiSat (P.hi ⟨j.toNat, hj⟩) z →
                  P.xtVec θ ⟨j.toNat, hj⟩ * z ≤ P.penCoord ⟨j.toNat, hj⟩ z + f64ValRat cj1) →
              J (cj1, ()) m1 := by
            intro cj1 hcj1
            apply hJ (cj1, ()) m1
            sym =>
              fsteps_nogrp
              fstep
              ftactic =>
                have hJafterFb : ∀ (cj2 : BitVec 64) (out2 : BwenDsOutStruct) (m2 : Mem 64),
                    DsOutMetaEq out2 out0 →
                    (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                      BwenDsOutMem outPtr out2 ⋆ DsAuxMem out0 ab ⋆ R) m2 →
                    (f64IsFinite cj2 = true →
                      ∀ (P : UnifiedProb), ValidatedProb ps pb P →
                        ∀ (hj : j.toNat < P.p) (z : Rat),
                          let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
                          loSat (P.lo ⟨j.toNat, hj⟩) z → hiSat (P.hi ⟨j.toNat, hj⟩) z →
                          P.xtVec θ ⟨j.toNat, hj⟩ * z ≤
                            P.penCoord ⟨j.toNat, hj⟩ z + f64ValRat cj2) →
                    J (cj2, ()) m2 := by
                  intro cj2 out2 m2 hme2 hm2 hcj2
                  apply hJ (cj2, ()) m2
                  sym =>
                    fsteps_nogrp
                    fstep
                    ftactic =>
                      have hJafterCache : ∀ (abC : DsAuxBufs) (mC : Mem 64),
                          abC.s4Ws = ab.s4Ws → abC.a2Ws = ab.a2Ws →
                          abC.vloWs.length = ab.vloWs.length → abC.vhiWs.length = ab.vhiWs.length →
                          abC.cnWs.length = ab.cnWs.length → abC.scrBs = ab.scrBs →
                          (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                            BwenDsOutMem outPtr out2 ⋆ DsAuxMem out0 abC ⋆ R) mC →
                          J () mC := by
                        intro abC mC hs4E ha2E hv1L hv2L hcnL hscrE hmC
                        apply hJ () mC
                        have hAuxEq2 : ∀ a, DsAuxMem out2 a = DsAuxMem out0 a := fun a => by
                          unfold DsAuxMem
                          rw [hme2.2.2.2.1, hme2.2.2.2.2.1, hme2.2.2.2.2.2.1, hme2.2.2.2.2.2.2.1,
                              hme2.2.2.2.2.2.2.2.1, hme2.2.2.2.2.2.2.2.2.1]
                        by_cases hs0 : out0.pScreenOut = 0#64
                        · have hs0' : out2.pScreenOut = 0#64 := hme2.2.2.2.2.2.2.2.2.1.trans hs0
                          have hmCU : (array64 outPtr out2.toWords ⋆ ProbMem probPtr ps pb ⋆
                              array64 thetaPtr thetaWs ⋆ DsAuxMem out0 abC ⋆ R) mC := by
                            unfold BwenDsOutMem at hmC; exact sep_cast hmC (by ac_rfl)
                          unfold BwenDsOutStruct.toWords at hmCU
                          sym =>
                            fsteps; tactic =>
                              exact hQ cj2 out2 abC mC hme2 hs4E ha2E hv1L hv2L hcnL
                                (by rw [hscrE]) (by rw [hAuxEq2]; exact hmC) hcj2
                        · have hsNe : out2.pScreenOut ≠ 0#64 := fun h =>
                            hs0 (hme2.2.2.2.2.2.2.2.2.1.symm.trans h)
                          obtain ⟨hBaseLe, hIdxLt⟩ := hScrL hs0
                          have hBaseEq : out2.screenBase = out0.screenBase := hme2.2.2.2.2.2.2.2.2.2
                          have hSubToNat : (j - out2.screenBase).toNat = j.toNat -
                            out0.screenBase.toNat := by
                            rw [hBaseEq, BitVec.toNat_sub_of_le (BitVec.le_def.mpr hBaseLe)]
                          have hmCU : (array64 outPtr out2.toWords ⋆ ProbMem probPtr ps pb ⋆
                              array64 thetaPtr thetaWs ⋆ array64 out0.pS4 abC.s4Ws ⋆
                              array64 out0.pA2_4 abC.a2Ws ⋆
                              (if out0.pCacheVlo = 0#64 then emp
                               else array64 out0.pCacheVlo abC.vloWs ⋆
                                    array64 out0.pCacheVhi abC.vhiWs ⋆
                                    array64 out0.pCacheCn abC.cnWs) ⋆
                              array (t := i8) out2.pScreenOut abC.scrBs ⋆ R) mC := by
                            unfold DsAuxMem BwenDsOutMem at hmC
                            simp only [hs0, ↓reduceIte] at hmC
                            rw [← hme2.2.2.2.2.2.2.2.2.1] at hmC
                            exact sep_cast hmC (by ac_rfl)
                          unfold BwenDsOutStruct.toWords at hmCU; clear hmC
                          sym =>
                            fsteps
                            ftactic =>
                              have hmScr : (ProbMem probPtr ps pb ⋆ BwenDsOutMem outPtr out2 ⋆
                                  (array64 thetaPtr thetaWs ⋆ DsAuxMem out0 abC ⋆ R)) mC := by
                                unfold DsAuxMem BwenDsOutMem BwenDsOutStruct.toWords
                                simp only [hs0, ↓reduceIte]
                                rw [← hme2.2.2.2.2.2.2.2.2.1]; exact sep_cast hmCU (by ac_rfl)
                              refine head_wp_call
                                (vs := (probPtr, j, out2.tmp_lo, out2.tmp_hi, cn, outPtr, ())) rfl
                                (hScr (probPtr, j, out2.tmp_lo, out2.tmp_hi, cn, outPtr, ()) mC _ X
                                  ⟨ps, pb, out2,
                                    array64 thetaPtr thetaWs ⋆ DsAuxMem out0 abC ⋆ R,
                                    hmScr, hMeta, hjLt, fun sc => ?_⟩)
                              clear hmScr
                              sym =>
                                fsteps
                                · tactic =>
                                    let abF : DsAuxBufs :=
                                      { abC with scrBs :=
                                        abC.scrBs.set (j.toNat - out0.screenBase.toNat) sc }
                                    let outF : BwenDsOutStruct :=
                                      { out2 with screenedCount := out2.screenedCount + 1#64 }
                                    have hmeF : DsOutMetaEq outF out0 := hme2
                                    refine hQ cj2 outF abF _ hmeF hs4E ha2E hv1L hv2L hcnL
                                      (by simp [abF, hscrE]) ?_ hcj2
                                    rw [show DsAuxMem outF abF = DsAuxMem out0 abF from hAuxEq2 abF]
                                    dsimp only [DsAuxMem, BwenDsOutMem, BwenDsOutStruct.toWords,
                                      hs0, abF, outF]
                                    simp only [hs0, ↓reduceIte]
                                    rw [← hme2.2.2.2.2.2.2.2.2.1, ← hSubToNat]; framecalc
                                · tactic =>
                                    let abF : DsAuxBufs :=
                                      { abC with scrBs :=
                                        abC.scrBs.set (j.toNat - out0.screenBase.toNat) sc }
                                    refine hQ cj2 out2 abF _ hme2 hs4E ha2E hv1L hv2L hcnL
                                      (by simp [abF, hscrE]) ?_ hcj2
                                    rw [hAuxEq2 abF]
                                    dsimp only [DsAuxMem, BwenDsOutMem, BwenDsOutStruct.toWords,
                                      abF]
                                    simp only [hs0, ↓reduceIte]
                                    rw [← hme2.2.2.2.2.2.2.2.2.1, ← hSubToNat]; framecalc
                      clear hJ
                      by_cases hc0 : out0.pCacheVlo = 0#64
                      · have hc0' : out2.pCacheVlo = 0#64 := hme2.2.2.2.2.2.1.trans hc0
                        have hm2U : (array64 outPtr [out2.D_lo, out2.P_hi, out2.gap_hi, out2.rad_hi,
                            out2.tmp_lo, out2.tmp_hi, out2.inv_1mc_hi, out2.ct_hi, out2.eta_n,
                            out2.partial_conj_hi, out2.partial_reg_hi, out2.pS4, out2.pA2_4,
                            out2.pCacheVlo, out2.pCacheVhi, out2.pCacheCn, out2.pScreenOut,
                            out2.screenBase, out2.certified, out2.screenedCount, out2.errCode] ⋆
                            ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ DsAuxMem out0 ab ⋆
                              R) m2 := by
                          unfold BwenDsOutMem BwenDsOutStruct.toWords at hm2
                          exact sep_cast hm2 (by ac_rfl)
                        clear hm2
                        sym =>
                          fsteps
                          tactic =>
                            refine hJafterCache ab m2 rfl rfl rfl rfl rfl rfl ?_
                            unfold BwenDsOutMem BwenDsOutStruct.toWords
                            exact sep_cast hm2U (by ac_rfl)
                      · have hcNe : out2.pCacheVlo ≠ 0#64 := fun h =>
                          hc0 (hme2.2.2.2.2.2.1.symm.trans h)
                        obtain ⟨hv1L, hv2L, hcnL⟩ := hCacheL hc0
                        have hm2U : (array64 outPtr [out2.D_lo, out2.P_hi, out2.gap_hi, out2.rad_hi,
                            out2.tmp_lo, out2.tmp_hi, out2.inv_1mc_hi, out2.ct_hi, out2.eta_n,
                            out2.partial_conj_hi, out2.partial_reg_hi, out2.pS4, out2.pA2_4,
                            out2.pCacheVlo, out2.pCacheVhi, out2.pCacheCn, out2.pScreenOut,
                            out2.screenBase, out2.certified, out2.screenedCount, out2.errCode] ⋆
                            ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                              array64 out0.pS4 ab.s4Ws ⋆
                            array64 out0.pA2_4 ab.a2Ws ⋆
                            array64 out2.pCacheVlo ab.vloWs ⋆ array64 out2.pCacheVhi ab.vhiWs ⋆
                            array64 out2.pCacheCn ab.cnWs ⋆
                            (if out0.pScreenOut =
                              0#64 then emp else array (t := i8) out0.pScreenOut ab.scrBs) ⋆
                                R) m2 := by
                          unfold DsAuxMem BwenDsOutMem BwenDsOutStruct.toWords at hm2
                          simp only [hc0, ↓reduceIte] at hm2
                          rw [← hme2.2.2.2.2.2.1, ← hme2.2.2.2.2.2.2.1,
                            ← hme2.2.2.2.2.2.2.2.1] at hm2
                          exact sep_cast hm2 (by ac_rfl)
                        clear hm2
                        sym =>
                          fsteps_nogrp
                          tactic =>
                            let abC : DsAuxBufs :=
                              { ab with vloWs := ab.vloWs.set j.toNat out2.tmp_lo
                                        vhiWs := ab.vhiWs.set j.toNat out2.tmp_hi
                                        cnWs := ab.cnWs.set j.toNat cn }
                            refine hJafterCache abC _ rfl rfl (by simp [abC]) (by simp [abC])
                              (by simp [abC]) rfl ?_
                            dsimp only [DsAuxMem, BwenDsOutMem, BwenDsOutStruct.toWords, abC]
                            simp only [hc0, ↓reduceIte]
                            rw [← hme2.2.2.2.2.2.1, ← hme2.2.2.2.2.2.2.1, ← hme2.2.2.2.2.2.2.2.1]
                            framecalc
                clear hJ
                sym =>
                  fsteps_nogrp
                  · tactic => exact hJafterFb cj1 out1 m1 hme1 hm1U hcj1
                  · -- `!iv_is_finite(cj1)` -> fallback `iv_dot_f64` + `bwen_ds_coord_conj_hi`
                    ftactic =>
                      have hcolL : ((pb.xWs.drop (j.toNat * ps.n.toNat)).take ps.n.toNat).length =
                          ps.n.toNat := by
                        have hxL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.1
                        have h1 : j.toNat * ps.n.toNat + ps.n.toNat ≤ pb.xWs.length := by
                          rw [hxL, Nat.mul_comm j.toNat, ← Nat.mul_succ]
                          exact Nat.mul_le_mul_left _ hjLt
                        exact List.length_take_of_le
                          (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' h1)
                      have hmP : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                          ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind,
                            ps.pGroupW] ⋆
                          (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
                            array64 ps.pLamPos pb.lpWs ⋆
                           array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
                             array64 ps.pLo pb.loWs ⋆
                           array64 ps.pHi pb.hiWs ⋆
                           (if ps.nGroups = 0#64 then emp
                            else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                                 array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                                 array64 ps.pGroupW pb.gWws) ⋆
                           array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out1 ⋆
                           DsAuxMem out0 ab ⋆ R)) m1 := by
                        unfold ProbMem BwenProbMem BwenProbStruct.toWords at hm1U
                        exact sep_cast hm1U (by ac_rfl)
                      clear hm1U
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          have hmDot : (cell64 (outPtr + 32#64) out1.tmp_lo ⋆
                              cell64 (outPtr + 40#64) out1.tmp_hi ⋆
                              (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                               array64 outPtr [out1.D_lo, out1.P_hi, out1.gap_hi, out1.rad_hi] ⋆
                               array64 (outPtr + 48#64)
                                 [out1.inv_1mc_hi, out1.ct_hi, out1.eta_n, out1.partial_conj_hi,
                                  out1.partial_reg_hi, out1.pS4, out1.pA2_4, out1.pCacheVlo,
                                  out1.pCacheVhi, out1.pCacheCn, out1.pScreenOut, out1.screenBase,
                                  out1.certified, out1.screenedCount, out1.errCode] ⋆
                               DsAuxMem out0 ab ⋆ R)) m1 := by
                            have h1 : (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                                BwenDsOutMem outPtr out1 ⋆ DsAuxMem out0 ab ⋆ R) m1 := by
                              unfold ProbMem BwenProbMem BwenProbStruct.toWords
                              exact sep_cast hmP (by ac_rfl)
                            rw [bwenDsOutMem_split_tmp] at h1; exact sep_cast h1 (by ac_rfl)
                          clear hmP
                          refine head_wp_call
                            (vs := (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, outPtr + 32#64,
                              outPtr + 40#64, ())) rfl
                            (hDot _ m1 _ X
                              ⟨(pb.xWs.drop (j.toNat * ps.n.toNat)).take ps.n.toNat, thetaWs,
                               out1.tmp_lo, out1.tmp_hi, _, hmDot,
                               fun mR hmR =>
                                 ⟨probMem_col1_slice_meta (R := array64 thetaPtr thetaWs ⋆
                                    array64 outPtr [out1.D_lo, out1.P_hi, out1.gap_hi,
                                      out1.rad_hi] ⋆
                                    array64 (outPtr + 48#64)
                                      [out1.inv_1mc_hi, out1.ct_hi, out1.eta_n,
                                        out1.partial_conj_hi,
                                       out1.partial_reg_hi, out1.pS4, out1.pA2_4, out1.pCacheVlo,
                                       out1.pCacheVhi, out1.pCacheCn, out1.pScreenOut,
                                         out1.screenBase,
                                       out1.certified, out1.screenedCount, out1.errCode] ⋆
                                    DsAuxMem out0 ab ⋆ R)
                                    (sep_cast hmR (by ac_rfl)) hMeta hjLt,
                                  ⟨ProbMem probPtr ps pb ⋆
                                    array64 outPtr [out1.D_lo, out1.P_hi, out1.gap_hi,
                                      out1.rad_hi] ⋆
                                    array64 (outPtr + 48#64)
                                      [out1.inv_1mc_hi, out1.ct_hi, out1.eta_n,
                                        out1.partial_conj_hi,
                                       out1.partial_reg_hi, out1.pS4, out1.pA2_4, out1.pCacheVlo,
                                       out1.pCacheVhi, out1.pCacheCn, out1.pScreenOut,
                                         out1.screenBase,
                                       out1.certified, out1.screenedCount, out1.errCode] ⋆
                                    DsAuxMem out0 ab ⋆ R,
                                   sep_cast hmR (by dsimp only; ac_rfl)⟩⟩,
                               hcolL, hthL, hn58, fun okD lo' hi' mD hmD hokD => ?_⟩)
                          let outD : BwenDsOutStruct := { out1 with tmp_lo := lo', tmp_hi := hi' }
                          have hmeD : DsOutMetaEq outD out0 := hme1
                          have hmDU : (array64 outPtr [outD.D_lo, outD.P_hi, outD.gap_hi,
                            outD.rad_hi,
                              outD.tmp_lo, outD.tmp_hi, outD.inv_1mc_hi, outD.ct_hi, outD.eta_n,
                              outD.partial_conj_hi, outD.partial_reg_hi, outD.pS4, outD.pA2_4,
                              outD.pCacheVlo, outD.pCacheVhi, outD.pCacheCn, outD.pScreenOut,
                              outD.screenBase, outD.certified, outD.screenedCount, outD.errCode] ⋆
                              (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                               DsAuxMem out0 ab ⋆ R)) mD := by
                            have h1 : (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                                BwenDsOutMem outPtr outD ⋆ DsAuxMem out0 ab ⋆ R) mD := by
                              rw [bwenDsOutMem_split_tmp]; dsimp only [outD] at hmD ⊢
                              exact sep_cast hmD (by ac_rfl)
                            unfold BwenDsOutMem BwenDsOutStruct.toWords at h1
                            exact sep_cast h1 (by ac_rfl)
                          clear hmD hmDot
                          cases okD
                          · sym =>
                              fsteps_nogrp
                              tactic =>
                                let outE : BwenDsOutStruct :=
                                  { outD with errCode := bwenErrDualNonfin }
                                refine hQ ivPInfBits outE ab _ hmeD rfl rfl rfl rfl rfl rfl ?_
                                  (fun h => by rw [f64IsFinite_pinf] at h; cases h)
                                rw [show DsAuxMem outE ab = DsAuxMem out0 ab from hAuxEq1]
                                dsimp only [BwenDsOutMem, BwenDsOutStruct.toWords, outE,
                                  bwenErrDualNonfin]
                                framecalc
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              have hmDFull : (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                                  BwenDsOutMem outPtr outD ⋆ DsAuxMem out0 ab ⋆ R) mD := by
                                unfold BwenDsOutMem BwenDsOutStruct.toWords
                                exact sep_cast hmDU (by ac_rfl)
                              refine head_wp_call (vs :=
                                (probPtr, j, outD.tmp_lo, outD.tmp_hi, ())) rfl
                                (hCoord (probPtr, j, outD.tmp_lo, outD.tmp_hi, ()) mD _ X
                                  ⟨ps, pb, array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr outD ⋆
                                    DsAuxMem out0 ab ⋆ R, sep_cast hmDFull (by ac_rfl),
                                   hMeta, hjLt, hCol, fun cj2 hcj2 => ?_⟩)
                              clear hmDFull
                              sym =>
                                fsteps_nogrp
                                · tactic =>
                                    have hmDFull : (ProbMem probPtr ps pb ⋆
                                      array64 thetaPtr thetaWs ⋆
                                        BwenDsOutMem outPtr outD ⋆ DsAuxMem out0 ab ⋆ R) mD := by
                                      unfold BwenDsOutMem BwenDsOutStruct.toWords
                                      exact sep_cast hmDU (by ac_rfl)
                                    refine hJafterFb cj2 outD mD hmeD hmDFull fun hcj2F P hVal hj z
                                      hloS hhiS => ?_
                                    obtain ⟨_, _, _, hloLe, hhiGe⟩ := hokD rfl
                                    have hPn : ps.n.toNat = P.n := hVal.1
                                    have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                    have hdotEq : dot (fun i : Fin ps.n.toNat =>
                                        f64ValRat
                                          (((pb.xWs.drop (j.toNat * ps.n.toNat)).take
                                            ps.n.toNat).getD i.val 0#64))
                                        (fun i : Fin ps.n.toNat =>
                                          f64ValRat (thetaWs.getD i.val 0#64)) =
                                        P.xtVec (fun i =>
                                          f64ValRat (thetaWs.getD i.val 0#64)) ⟨j.toNat, hj⟩ := by
                                      unfold dot UnifiedProb.xtVec UnifiedProb.col
                                      refine finSum_congr_dim hPn _ _ fun k _ hk2 => ?_
                                      have h1 :
                                        ((pb.xWs.drop (j.toNat * ps.n.toNat)).take ps.n.toNat).getD
                                          k 0#64 =
                                          pb.xWs.getD (j.toNat * P.n + k) 0#64 := by
                                        simp only [List.getD_eq_getElem?_getD, List.getElem?_take,
                                          hPn, hk2,
                                          ↓reduceIte, List.getElem?_drop]
                                      dsimp only
                                      rw [h1, (hX ⟨k, hk2⟩ ⟨j.toNat, hj⟩).2]
                                    rw [hdotEq] at hloLe hhiGe
                                    exact (hcj2 hcj2F).2.2 P hVal hj _ z hloLe hhiGe hloS hhiS
                                · tactic =>
                                    let outE : BwenDsOutStruct :=
                                      { outD with errCode := bwenErrDualInfeas }
                                    refine hQ ivPInfBits outE ab _ hmeD rfl rfl rfl rfl rfl rfl ?_
                                      (fun h => by rw [f64IsFinite_pinf] at h; cases h)
                                    rw [show DsAuxMem outE ab = DsAuxMem out0 ab from hAuxEq1]
                                    dsimp only [BwenDsOutMem, BwenDsOutStruct.toWords, outE,
                                      bwenErrDualInfeas]; framecalc
          clear hJ
          have hm1Out : (array64 outPtr [out1.D_lo, out1.P_hi, out1.gap_hi, out1.rad_hi,
              out1.tmp_lo, out1.tmp_hi, out1.inv_1mc_hi, out1.ct_hi, out1.eta_n,
              out1.partial_conj_hi, out1.partial_reg_hi, out1.pS4, out1.pA2_4,
              out1.pCacheVlo, out1.pCacheVhi, out1.pCacheCn, out1.pScreenOut,
              out1.screenBase, out1.certified, out1.screenedCount, out1.errCode] ⋆
              (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ DsAuxMem out0 ab ⋆ R)) m1 := by
            unfold BwenDsOutMem BwenDsOutStruct.toWords at hm1U; exact sep_cast hm1U (by ac_rfl)
          clear hm1U
          sym =>
            fsteps_nogrp
            · -- `iv_is_finite(cn)`: call `bwen_ds_coord_conj_hi`
              ftactic =>
                have hm1U : (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                    BwenDsOutMem outPtr out1 ⋆ DsAuxMem out0 ab ⋆ R) m1 := by
                  unfold BwenDsOutMem BwenDsOutStruct.toWords; exact sep_cast hm1Out (by ac_rfl)
                clear hm1Out
                have hcnF : f64IsFinite cn = true :=
                  (f64IsFinite_iff_expMask cn).mpr (by assumption)
                obtain ⟨_, _, hcnNN, hBd⟩ := hcn hcnF
                obtain ⟨errHi, _, hcaSq, herrLe, hloLe, hhiGe⟩ := hBd hCtx.2.2.2.1 hCtx.2.2.2.2.2.1
                have hEnc := ds_cs_dot_enclose hCtx hcnF hcnNN hSerr hXerr hcaSq herrLe hloLe hhiGe
                refine head_wp_call (vs := (probPtr, j, out1.tmp_lo, out1.tmp_hi, ())) rfl
                  (hCoord (probPtr, j, out1.tmp_lo, out1.tmp_hi, ()) m1 _ X
                    ⟨ps, pb, array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out1 ⋆
                      DsAuxMem out0 ab ⋆ R, sep_cast hm1U (by ac_rfl),
                     hMeta, hjLt, hCol, fun cj1 hcj1 => ?_⟩)
                sym =>
                  fsteps_nogrp
                  tactic =>
                    intro hcj1F P hVal hj z hloS hhiS
                    have hPn : ps.n.toNat = P.n := hVal.1
                    have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    have hdotEq : dot (fun i : Fin ps.n.toNat =>
                        f64ValRat (pb.xWs.getD (j.toNat * ps.n.toNat + i.val) 0#64))
                        (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)) =
                        P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) ⟨j.toNat, hj⟩ := by
                      unfold dot UnifiedProb.xtVec UnifiedProb.col
                      exact finSum_congr_dim hPn _ _ fun k _ hk2 => by
                        dsimp only; rw [hPn, (hX ⟨k, hk2⟩ ⟨j.toNat, hj⟩).2]
                    dsimp only at hEnc
                    rw [hdotEq] at hEnc
                    exact (hcj1 hcj1F).2.2 P hVal hj _ z hEnc.1 hEnc.2 hloS hhiS
            · tactic =>
                intro h; change f64IsFinite ivPInfBits = true at h
                rw [f64IsFinite_pinf] at h; cases h

#assert_std3 bwen_ds_half_conj_hi_wp
#assert_std3 bwen_ds_coord_conj_hi_wp
#assert_std3 bwen_ds_group_is_pure_wp
#assert_std3 bwen_ds_screen_coord_bwen_wp
#assert_std3 bwen_ds_bwen_col_finish_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualShard.ConjAndScreen
