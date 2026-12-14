/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.CompleteSpecs
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0RscAndCoercive
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafCcdCardMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import Init.Grind
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.LeafPrimalKMath`: Support-`K` Outward Primal Interval Math (`<= std3`)

Pure rational & binary64 outward-rounding error bounds (zero C0 stepping, zero `sorry`, `<= std3`)
for the sparse column-major interval `bwen_l0_card_primal_upper` proof in `LeafPrimalKComp.lean`.
Works for all `0 ≤ K ≤ p` and all `Rg.ρMin ≥ 0` (including `ρ = 0` Pure BSS).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafPrimalKMath

open LeanQbe.T Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafCcdCardMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath

@[expose] public section

def puDeltaRStep (K : Nat) (M_X M_y M_β : Rat) : Rat :=
  10 * u64 * l0LeafMrK K M_y M_X M_β + 10 * eta64

def puPen0 (M_β M_lam M_ρ : Rat) : Rat :=
  M_lam * M_β + (1 / 2) * M_ρ * ratSq M_β

def puPenStep (K : Nat) (M_β M_lam M_ρ : Rat) : Rat :=
  let m0 := puPen0 M_β M_lam M_ρ
  24 * u64 * m0 + 5 * u64 * ((K : Rat) * m0) + (24 + 3 * M_ρ) * eta64

def puL0Step (K : Nat) (M_lam0 : Rat) : Rat :=
  5 * u64 * ((K : Rat) * M_lam0) + 5 * eta64

def puR2Max (K : Nat) (M_X M_y M_β : Rat) : Rat :=
  let mr := l0LeafMrK K M_y M_X M_β
  let dr := (K : Rat) * (20 * u64 * mr + 20 * eta64)
  ratSq (mr + dr)

def puFitRowAct (K : Nat) (M_X M_y M_β : Rat) : Rat :=
  let mr := l0LeafMrK K M_y M_X M_β
  let dra := (K : Rat) * puDeltaRStep K M_X M_y M_β
  2 * mr * dra + ratSq dra + 4 * u64 * puR2Max K M_X M_y M_β + 4 * eta64

def puFitAddStep (n K : Nat) (M_X M_y M_β : Rat) : Rat :=
  5 * u64 * ((n : Rat) * puR2Max K M_X M_y M_β) + 5 * eta64

end

public section

private theorem card_u64_small : 400000000 * u64 ≤ (1 : Rat) / 16 := by
  have h1 : (400000000 : Rat) ≤ pow2Z ((29 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 29]; decide
  have hm := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt u64_pos)
  unfold u64 at hm ⊢; rw [← pow2Z_add] at hm
  have h2 : pow2Z (-24) ≤ pow2Z (-4) := pow2Z_le_of_le (by omega)
  have h4 : pow2Z ((4 : Nat) : Int) * pow2Z (-4) = 1 := by
    rw [← pow2Z_add]; exact pow2Z_zero
  rw [pow2Z_ofNat_eq 4] at h4
  have h3 : pow2Z (-4) = (1 : Rat) / 16 := by
    have : ((2 ^ 4 : Nat) : Rat) = 16 := by decide
    rw [this] at h4; grind
  have hadd : ((29 : Nat) : Int) + (-53 : Int) = (-24 : Int) := by omega
  rw [hadd] at hm; grind

private theorem card_eta64_le_neg1000 : eta64 ≤ pow2Z (-1000) := by
  unfold eta64; exact pow2Z_le_of_le (by omega)

private theorem card_eta64_small (c : Nat) (hc : c ≤ 10000000) : (c : Rat) * eta64 ≤ 1 / 512 := by
  have h1 : (c : Rat) ≤ pow2Z ((24 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 24]; exact Rat.natCast_le_natCast.mpr (by omega)
  have hm := rat_mul_le_mul (Rat.natCast_nonneg (a := c)) (Rat.le_of_lt eta64_pos)
    h1 card_eta64_le_neg1000
  rw [← pow2Z_add] at hm
  have h2 : pow2Z (((24 : Nat) : Int) + (-1000)) ≤ pow2Z (-9) := pow2Z_le_of_le (by omega)
  have h9 : pow2Z ((9 : Nat) : Int) * pow2Z (-9) = 1 := by rw [← pow2Z_add]; exact pow2Z_zero
  rw [pow2Z_ofNat_eq 9] at h9
  have : ((2 ^ 9 : Nat) : Rat) = 512 := by decide
  rw [this] at h9; grind

private theorem pow2Z_mul4_le {x : Rat} {k c : Int} (hx : x ≤ pow2Z k) (hkc : k + 2 ≤ c) :
    4 * x ≤ pow2Z c := by
  have h1 : 4 * pow2Z k = pow2Z (k + 2) := by
    rw [show k + 2 = (k + 1) + 1 by omega, pow2Z_add_one, pow2Z_add_one]; grind
  have h2 := pow2Z_le_of_le hkc; grind

private theorem pow2Z_one_le {k : Int} (hk : 0 ≤ k) : (1 : Rat) ≤ pow2Z k := by
  rw [← pow2Z_zero]; exact pow2Z_le_of_le hk

theorem pu_mrK_nonneg (K : Nat) {M_X M_y M_β : Rat}
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMβ : 0 ≤ M_β) : 0 ≤ l0LeafMrK K M_y M_X M_β := by
  unfold l0LeafMrK
  have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) hMX) hMβ; grind

theorem pu_mrK_le_Mr {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hKp : K ≤ p) : l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β ≤ Rg.M_r := by
  unfold l0LeafMrK BwenBoxRegime.M_r
  have h1 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hKp)
    (Rat.mul_nonneg Rg.hMX Rg.hMβ)
  grind

theorem pu_mrK_le_pow415 {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hpMax : p ≤ l0CardMaxP) (hKp : K ≤ p) : l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β ≤ pow2Z 415 :=
  Rat.le_trans (pu_mrK_le_Mr Rg hKp) (l0_card_base_pow2_bounds Rg hpMax).1

theorem pu_pen0_bounds {n p : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B) :
    0 ≤ puPen0 Rg.M_β Rg.M_lam Rg.M_ρ ∧ puPen0 Rg.M_β Rg.M_lam Rg.M_ρ ≤ pow2Z 602 ∧
    ratSq Rg.M_β ≤ pow2Z 400 := by
  have hβ200 : Rg.M_β ≤ pow2Z 200 := Rg.hNoOverflow.2.2.1
  have hlam200 : Rg.M_lam ≤ pow2Z 200 := Rg.hNoOverflow.2.2.2.1
  have hρ200 : Rg.M_ρ ≤ pow2Z 200 := Rg.hNoOverflow.2.2.2.2.1
  have hβSq400 : ratSq Rg.M_β ≤ pow2Z 400 := by
    have h1 := rat_sq_le_sq_of_abs_le (a := Rg.M_β) (b := pow2Z 200) (by
      rw [rat_abs_eq, ite_eq_left Rg.hMβ, rat_abs_eq,
        ite_eq_left (Rat.le_of_lt (pow2Z_pos 200))]; exact hβ200)
    have h400 : ratSq (pow2Z 200) = pow2Z 400 := by unfold ratSq; rw [← pow2Z_add]; rfl
    rwa [h400] at h1
  refine ⟨by unfold puPen0; have := Rat.mul_nonneg Rg.hMlam Rg.hMβ
             have := Rat.mul_nonneg Rg.hMρ (ratSq_nonneg Rg.M_β); grind, ?_, hβSq400⟩
  unfold puPen0
  have h1 := rat_mul_le_mul Rg.hMlam Rg.hMβ hlam200 hβ200
  have h400 : pow2Z 200 * pow2Z 200 = pow2Z 400 := by rw [← pow2Z_add]; rfl
  have h2 := rat_mul_le_mul Rg.hMρ (ratSq_nonneg Rg.M_β) hρ200 hβSq400
  have h600 : pow2Z 200 * pow2Z 400 = pow2Z 600 := by rw [← pow2Z_add]; rfl
  have hle1 : pow2Z 400 ≤ pow2Z 600 := pow2Z_le_of_le (by omega)
  have h602 := pow2Z_mul4_le (x := pow2Z 600) (k := 600) (c := 602) Rat.le_refl (by omega)
  have hp600 := pow2Z_pos 600; grind

theorem pu_r2Max_le_pow832 {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hpMax : p ≤ l0CardMaxP) (hKp : K ≤ p) : puR2Max K Rg.M_X Rg.M_y Rg.M_β ≤ pow2Z 832 := by
  have hMrNN := pu_mrK_nonneg K Rg.hMX Rg.hMy Rg.hMβ
  have hMr415 := pu_mrK_le_pow415 Rg hpMax hKp
  have hK16 : K ≤ 16384 := by unfold l0CardMaxP at hpMax; omega
  have h20Ku : (K : Rat) * (20 * u64) ≤ 1 / 2 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hK16)
      (by have := u64_pos; grind : 0 ≤ 20 * u64)
    have h2 := card_u64_small; grind
  have h20Ke : (K : Rat) * (20 * eta64) ≤ 1 / 2 := by
    have h1 := card_eta64_small (20 * K) (by omega)
    rw [Rat.natCast_mul] at h1; grind
  have hdrLe : (K : Rat) * (20 * u64 * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β + 20 * eta64) ≤
      (1 / 2) * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β + 1 / 2 := by
    have hm := Rat.mul_le_mul_of_nonneg_right h20Ku hMrNN; grind
  have hsum : l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β +
      (K : Rat) * (20 * u64 * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β + 20 * eta64) ≤ pow2Z 416 := by
    have h416 : pow2Z 416 = 2 * pow2Z 415 := by
      rw [show (416 : Int) = 415 + 1 by omega, pow2Z_add_one]
    have h1le := pow2Z_one_le (k := 415) (by omega); grind
  have hsumNN : 0 ≤ l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β +
      (K : Rat) * (20 * u64 * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β + 20 * eta64) := by
    have h1 := Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (by
      have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 20 * u64) hMrNN
      have := eta64_pos; grind : 0 ≤ 20 * u64 * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β + 20 * eta64)
    grind
  unfold puR2Max
  have hsq := rat_sq_le_sq_of_abs_le (a := l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β +
      (K : Rat) * (20 * u64 * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β + 20 * eta64)) (b := pow2Z 416)
    (by rw [rat_abs_eq, ite_eq_left hsumNN, rat_abs_eq,
      ite_eq_left (Rat.le_of_lt (pow2Z_pos 416))]; exact hsum)
  have h832 : ratSq (pow2Z 416) = pow2Z 832 := by unfold ratSq; rw [← pow2Z_add]; rfl
  rwa [h832] at hsq

theorem pu_partial_res_abs_le {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    {β : RVec p} (hβ : B.BoxFeas β) (hcard : supportCount β ≤ K) (i : Fin n) (j : Nat) :
    (B.y i - rangeSum 0 j (fun k => B.X i k * β k)).abs ≤ l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β := by
  have hβAbs : ∀ k : Fin p, (β k).abs ≤ Rg.M_β := fun k => by
    have ⟨hlo, hhi⟩ := hβ k; have ⟨hloB, hhiB⟩ := Rg.hbox k
    rw [rat_abs_le_iff] at hloB hhiB ⊢; grind
  have htri := rat_abs_add_le (B.y i) (-(rangeSum 0 j (fun k => B.X i k * β k)))
  rw [show B.y i + -(rangeSum 0 j (fun k => B.X i k * β k)) =
      B.y i - rangeSum 0 j (fun k => B.X i k * β k) by grind, rat_abs_neg] at htri
  have hl1 : (rangeSum 0 j (fun k => B.X i k * β k)).abs ≤
      finSum (fun k : Fin p => if decide (β k ≠ 0) then Rg.M_X * Rg.M_β else 0) := by
    unfold rangeSum
    refine Rat.le_trans (finSum_abs_le_l1 _) ?_
    unfold l1Norm
    refine finSum_le fun k => ?_
    dsimp only
    by_cases hlt : 0 ≤ k.val ∧ k.val < j
    · simp only [hlt, and_self, ↓reduceIte]
      by_cases hz : β k = 0
      · have hdec : decide (β k ≠ 0) = false := decide_eq_false (fun hne => hne hz)
        rw [hdec, hz, show B.X i k * 0 = 0 by grind, show (0 : Rat).abs = 0 by decide]
        simp only [Bool.false_eq_true, ↓reduceIte]; exact Rat.le_refl
      · have hdec : decide (β k ≠ 0) = true := decide_eq_true hz
        rw [hdec]; simp only [↓reduceIte, rat_abs_mul]
        exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (Rg.hX i k) (hβAbs k)
    · simp only [hlt, ↓reduceIte, show (0 : Rat).abs = 0 by decide]
      by_cases hz : β k = 0
      · have hdec : decide (β k ≠ 0) = false := decide_eq_false (fun hne => hne hz)
        rw [hdec]; simp only [Bool.false_eq_true, ↓reduceIte]; exact Rat.le_refl
      · have hdec : decide (β k ≠ 0) = true := decide_eq_true hz
        rw [hdec]; simp only [↓reduceIte]
        exact Rat.mul_nonneg Rg.hMX Rg.hMβ
  rw [finSum_ite_bool_const] at hl1
  have hsc : finCount (fun k : Fin p => decide (β k ≠ 0)) = supportCount β :=
    finCount_congr fun k => by by_cases hz : β k = 0 <;> simp [hz]
  rw [hsc] at hl1
  have hK := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hcard)
    (Rat.mul_nonneg Rg.hMX Rg.hMβ)
  have hyi := Rg.hy i; unfold l0LeafMrK; grind

theorem pu_col_step_math {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hpMax : p ≤ l0CardMaxP) (hKp : K ≤ p) {c : Nat} (hcLt : c < K)
    {rEx xj bj rLo rHi pLo pHi rLoN rHiN : Rat}
    (hrExNextBd : (rEx - xj * bj).abs ≤ l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β)
    (hxj : xj.abs ≤ Rg.M_X) (hbj : bj.abs ≤ Rg.M_β)
    (hLo1 : rEx - (c : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β ≤ rLo) (hLo2 : rLo ≤ rEx)
    (hHi1 : rEx ≤ rHi) (hHi2 : rHi ≤ rEx + (c : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β) :
    (xj * bj).abs ≤ pow2Z 950 ∧
    (xj * bj - 4 * u64 * (xj * bj).abs - 4 * eta64 ≤ pLo → pLo ≤ xj * bj →
      xj * bj ≤ pHi → pHi ≤ xj * bj + 4 * u64 * (xj * bj).abs + 4 * eta64 →
      (rLo - pHi).abs ≤ pow2Z 950 ∧ (rHi - pLo).abs ≤ pow2Z 950 ∧
      (rLo - pHi - 4 * u64 * (rLo - pHi).abs - 4 * eta64 ≤ rLoN → rLoN ≤ rLo - pHi →
        rHi - pLo ≤ rHiN → rHiN ≤ rHi - pLo + 4 * u64 * (rHi - pLo).abs + 4 * eta64 →
        rEx - xj * bj - ((c + 1 : Nat) : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β ≤ rLoN ∧
        rLoN ≤ rEx - xj * bj ∧ rEx - xj * bj ≤ rHiN ∧
        rHiN ≤ rEx - xj * bj + ((c + 1 : Nat) : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β)) := by
  let mr := l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β
  have hMrNN := pu_mrK_nonneg K Rg.hMX Rg.hMy Rg.hMβ
  have hMr415 := pu_mrK_le_pow415 Rg hpMax hKp
  have hK1 : (1 : Rat) ≤ (K : Rat) := Rat.natCast_le_natCast.mpr (show 1 ≤ K by omega)
  have hxbLe : (xj * bj).abs ≤ mr := by
    rw [rat_abs_mul]
    have h1 := rat_mul_le_mul (rat_abs_nonneg xj) (rat_abs_nonneg bj) hxj hbj
    have h2 := Rat.mul_le_mul_of_nonneg_right hK1 (Rat.mul_nonneg Rg.hMX Rg.hMβ)
    dsimp only [mr]; unfold l0LeafMrK; have := Rg.hMy; grind
  refine ⟨Rat.le_trans (Rat.le_trans hxbLe hMr415) (pow2Z_le_of_le (by omega)),
    fun hpLo1 hpLo2 hpHi1 hpHi2 => ?_⟩
  have hc16 : c ≤ 16384 := by unfold l0CardMaxP at hpMax; omega
  have hc10u : (c : Rat) * (10 * u64) ≤ 1 / 8 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hc16)
      (by have := u64_pos; grind : 0 ≤ 10 * u64)
    have h2 := card_u64_small; grind
  have h4cu : 4 * u64 * ((c : Rat) * (10 * u64) + 4 * u64) ≤ u64 := by
    have h1 := Rat.mul_le_mul_of_nonneg_left (show (c : Rat) * (10 * u64) + 4 * u64 ≤ 1 / 4 by
      have := card_u64_small; grind) (by have := u64_pos; grind : 0 ≤ 4 * u64)
    grind
  have h4ce : 4 * u64 * ((c : Rat) * (10 * eta64) + 4 * eta64) ≤ eta64 := by
    have hcR : (c : Rat) ≤ 16384 := Rat.natCast_le_natCast.mpr hc16
    have h2 := Rat.mul_le_mul_of_nonneg_right (show (c : Rat) * 10 + 4 ≤ 164000 by grind)
      (Rat.le_of_lt eta64_pos)
    have h3 := Rat.mul_le_mul_of_nonneg_left h2 (by have := u64_pos; grind : 0 ≤ 4 * u64)
    have h5 := Rat.mul_le_mul_of_nonneg_right (show 656000 * u64 ≤ 1 by
      have := card_u64_small; have := u64_pos; grind) (Rat.le_of_lt eta64_pos)
    grind
  have hpHiBd : pHi - xj * bj ≤ 4 * u64 * mr + 4 * eta64 := by
    have := Rat.mul_le_mul_of_nonneg_left hxbLe (by have := u64_pos; grind : 0 ≤ 4 * u64); grind
  have hpLoBd : xj * bj - pLo ≤ 4 * u64 * mr + 4 * eta64 := by
    have := Rat.mul_le_mul_of_nonneg_left hxbLe (by have := u64_pos; grind : 0 ≤ 4 * u64); grind
  have h0c : 0 ≤ (c : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β :=
    Rat.mul_nonneg (Rat.natCast_nonneg (a := c)) (by
      unfold puDeltaRStep; have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 10 * u64) hMrNN
      have := eta64_pos; grind)
  have hAbsL : (rLo - pHi).abs ≤ mr + (c : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β +
      4 * u64 * mr + 4 * eta64 := by
    have h1 := rat_abs_le_iff.mp hrExNextBd
    have h4 := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64) hMrNN
    have he := eta64_pos; rw [rat_abs_le_iff]; grind
  have hAbsH : (rHi - pLo).abs ≤ mr + (c : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β +
      4 * u64 * mr + 4 * eta64 := by
    have h1 := rat_abs_le_iff.mp hrExNextBd
    have h4 := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64) hMrNN
    have he := eta64_pos; rw [rat_abs_le_iff]; grind
  have h4uAbs : ∀ a : Rat, a.abs ≤ mr + (c : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β +
      4 * u64 * mr + 4 * eta64 →
      a.abs ≤ pow2Z 950 ∧ 4 * u64 * a.abs ≤ 5 * u64 * mr + eta64 := fun a ha => by
    have hm1 := Rat.mul_le_mul_of_nonneg_left ha (by have := u64_pos; grind : 0 ≤ 4 * u64)
    have hm2 := Rat.mul_le_mul_of_nonneg_right h4cu hMrNN
    have hsp : mr + (c : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β + 4 * u64 * mr + 4 * eta64 =
        mr + ((c : Rat) * (10 * u64) + 4 * u64) * mr +
          ((c : Rat) * (10 * eta64) + 4 * eta64) := by unfold puDeltaRStep; dsimp only [mr]; grind
    have h950 : a.abs ≤ pow2Z 950 := by
      have h1 := Rat.mul_le_mul_of_nonneg_right (show (c : Rat) * (10 * u64) + 4 * u64 ≤ 1 by
        have := card_u64_small; grind) hMrNN
      have h2 : (c : Rat) * (10 * eta64) + 4 * eta64 ≤ 1 := by
        have h' := card_eta64_small (10 * c + 4) (by omega)
        rw [Rat.natCast_add, Rat.natCast_mul] at h'; grind
      have h1l := pow2Z_one_le (k := 415) (by omega)
      have h417 := pow2Z_mul4_le (x := pow2Z 415) (k := 415) (c := 950) Rat.le_refl (by omega)
      have hp := pow2Z_pos 415; grind
    have h4l : 4 * u64 * (mr + (c : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β +
        4 * u64 * mr + 4 * eta64) ≤ 5 * u64 * mr + eta64 := by rw [hsp]; grind
    exact ⟨h950, by grind⟩
  have ⟨hL950, hL4u⟩ := h4uAbs (rLo - pHi) hAbsL
  have ⟨hH950, hH4u⟩ := h4uAbs (rHi - pLo) hAbsH
  refine ⟨hL950, hH950, fun hRL1 hRL2 hRH1 hRH2 => ?_⟩
  have hc1 := Rat.natCast_add c 1
  unfold puDeltaRStep at hLo1 hHi2 ⊢; dsimp only [mr] at hpHiBd hpLoBd hL4u hH4u
  have hu := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMrNN; have he := eta64_pos; grind

private theorem pu_penCoord_bounds {n p : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (j : Fin p) {bj : Rat} (hbj : bj.abs ≤ Rg.M_β) :
    0 ≤ B.penCoord j bj ∧ B.penCoord j bj ≤ puPen0 Rg.M_β Rg.M_lam Rg.M_ρ := by
  have hab := rat_abs_le_iff.mp hbj
  have h1NN : 0 ≤ B.lamPos j * ratPosPart bj :=
    Rat.mul_nonneg (Rg.hlamNN j).1 (by unfold ratPosPart; split; assumption; exact Rat.le_refl)
  have h2NN : 0 ≤ B.lamNeg j * ratNegPart bj :=
    Rat.mul_nonneg (Rg.hlamNN j).2 (by unfold ratNegPart; split; grind; exact Rat.le_refl)
  have h3NN : 0 ≤ (B.rho j / 2) * ratSq bj :=
    Rat.mul_nonneg (rat_div_nonneg (B.hrho j) (by decide : (0 : Rat) < 2)) (ratSq_nonneg bj)
  refine ⟨by unfold BwenProblem.penCoord; grind, ?_⟩
  have hl1 : B.lamPos j * ratPosPart bj + B.lamNeg j * ratNegPart bj ≤ Rg.M_lam * Rg.M_β := by
    unfold ratPosPart ratNegPart
    by_cases hp : 0 ≤ bj
    · by_cases hn : bj ≤ 0
      · have hz : bj = 0 := by grind
        rw [hz]; have := Rat.mul_nonneg Rg.hMlam Rg.hMβ; simp only [Rat.le_refl, ↓reduceIte]; grind
      · simp only [hp, hn, ↓reduceIte]
        have := rat_mul_le_mul (Rg.hlamNN j).1 hp (Rg.hlam j).1 hab.2; grind
    · have hn : bj ≤ 0 := by grind
      have hnbNN : 0 ≤ -bj := by grind
      have hnbLe : -bj ≤ Rg.M_β := by grind
      simp only [hp, hn, ↓reduceIte]
      have := rat_mul_le_mul (Rg.hlamNN j).2 hnbNN (Rg.hlam j).2 hnbLe; grind
  have hsq : ratSq bj ≤ ratSq Rg.M_β :=
    rat_sq_le_sq_of_abs_le (by rw [rat_abs_eq Rg.M_β, ite_eq_left Rg.hMβ]; exact hbj)
  have hr := rat_mul_le_mul (B.hrho j) (ratSq_nonneg bj) (Rg.hrhoHi j) hsq
  unfold BwenProblem.penCoord puPen0; grind

theorem pu_pen_coord_math {n p : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    {j : Fin p} {bj : Rat} (hbj : bj.abs ≤ Rg.M_β) :
    let m0 := puPen0 Rg.M_β Rg.M_lam Rg.M_ρ
    (0 < bj → (B.lamPos j * bj).abs ≤ pow2Z 950 ∧ (B.lamPos j * bj).abs ≤ m0) ∧
    (¬(0 < bj) → (B.lamNeg j * (-bj)).abs ≤ pow2Z 950 ∧ (B.lamNeg j * (-bj)).abs ≤ m0) ∧
    (∀ l1 : Rat,
      (0 < bj → B.lamPos j * bj ≤ l1 ∧ l1 ≤ B.lamPos j * bj + 4 * u64 * m0 + 4 * eta64) →
      (¬(0 < bj) → B.lamNeg j * (-bj) ≤ l1 ∧ l1 ≤ B.lamNeg j * (-bj) + 4 * u64 * m0 + 4 * eta64) →
      0 ≤ l1 ∧
      (0 < B.rho j → (bj * bj).abs ≤ pow2Z 950 ∧
        ∀ b2 : Rat, bj * bj ≤ b2 → b2 ≤ bj * bj + 4 * u64 * (bj * bj).abs + 4 * eta64 →
          (B.rho j * b2).abs ≤ pow2Z 950 ∧
          ∀ rb2 : Rat, B.rho j * b2 ≤ rb2 →
            rb2 ≤ B.rho j * b2 + 4 * u64 * (B.rho j * b2).abs + 4 * eta64 →
            ((1 / 2) * rb2).abs ≤ pow2Z 950 ∧
            ∀ q : Rat, (1 / 2) * rb2 ≤ q →
              q ≤ (1 / 2) * rb2 + 4 * u64 * ((1 / 2) * rb2).abs + 4 * eta64 →
              (l1 + q).abs ≤ pow2Z 950 ∧
              ∀ pq : Rat, l1 + q ≤ pq →
                pq ≤ l1 + q + 4 * u64 * (l1 + q).abs + 4 * eta64 →
                B.penCoord j bj ≤ pq ∧
                pq ≤ B.penCoord j bj + 21 * u64 * m0 + (18 + (5 / 2) * Rg.M_ρ) * eta64) ∧
      (B.rho j = 0 → B.penCoord j bj ≤ l1 ∧
        l1 ≤ B.penCoord j bj + 21 * u64 * m0 + (18 + (5 / 2) * Rg.M_ρ) * eta64)) := by
  intro m0
  have ⟨hm0NN, hm0_602, hβSq400⟩ := pu_pen0_bounds Rg
  have hρ200 : Rg.M_ρ ≤ pow2Z 200 := Rg.hNoOverflow.2.2.2.2.1
  have hl1Pos : 0 < bj → (B.lamPos j * bj).abs ≤ pow2Z 950 ∧ (B.lamPos j * bj).abs ≤ m0 :=
    fun _ => by
    rw [rat_abs_mul]
    have h1 := rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _)
      (by rw [rat_abs_eq, ite_eq_left (Rg.hlamNN j).1]; exact (Rg.hlam j).1) hbj
    have h2 : Rg.M_lam * Rg.M_β ≤ m0 := by
      dsimp only [m0]; unfold puPen0; have := Rat.mul_nonneg Rg.hMρ (ratSq_nonneg Rg.M_β); grind
    exact ⟨Rat.le_trans h1 (Rat.le_trans (Rat.le_trans h2 hm0_602) (pow2Z_le_of_le (by omega))),
      Rat.le_trans h1 h2⟩
  have hl1Neg : ¬(0 < bj) → (B.lamNeg j * (-bj)).abs ≤ pow2Z 950 ∧
      (B.lamNeg j * (-bj)).abs ≤ m0 := fun _ => by
    rw [rat_abs_mul, rat_abs_neg]
    have h1 := rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _)
      (by rw [rat_abs_eq, ite_eq_left (Rg.hlamNN j).2]; exact (Rg.hlam j).2) hbj
    have h2 : Rg.M_lam * Rg.M_β ≤ m0 := by
      dsimp only [m0]; unfold puPen0; have := Rat.mul_nonneg Rg.hMρ (ratSq_nonneg Rg.M_β); grind
    exact ⟨Rat.le_trans h1 (Rat.le_trans (Rat.le_trans h2 hm0_602) (pow2Z_le_of_le (by omega))),
      Rat.le_trans h1 h2⟩
  have hrhoB2 : B.rho j * ratSq bj ≤ 2 * m0 := by
    have hsq : ratSq bj ≤ ratSq Rg.M_β :=
      rat_sq_le_sq_of_abs_le (by rw [rat_abs_eq Rg.M_β, ite_eq_left Rg.hMβ]; exact hbj)
    have h1 := rat_mul_le_mul (B.hrho j) (ratSq_nonneg bj) (Rg.hrhoHi j) hsq
    have h2 : Rg.M_ρ * ratSq Rg.M_β ≤ 2 * m0 := by
      dsimp only [m0]; unfold puPen0; have := Rat.mul_nonneg Rg.hMlam Rg.hMβ; grind
    grind
  have hpenCoordLe : B.penCoord j bj ≤ m0 := (pu_penCoord_bounds Rg j hbj).2
  have hsmallU : 100 * u64 ≤ 1 / 16 := by have := card_u64_small; have := u64_pos; grind
  have hsmallE : 100 * eta64 ≤ 1 := by have := card_eta64_small 100 (by omega); grind
  have hMrE_le : Rg.M_ρ * eta64 ≤ 1 := by
    have h1 := rat_mul_le_mul Rg.hMρ (Rat.le_of_lt eta64_pos) hρ200 card_eta64_le_neg1000
    rw [← pow2Z_add] at h1
    exact Rat.le_trans h1 (by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega))
  have h604_950 : 3 * pow2Z 602 + 8 ≤ pow2Z 950 := by
    have h1l : (8 : Rat) ≤ pow2Z 602 := by
      have : (8 : Rat) = pow2Z ((3 : Nat) : Int) := by rw [pow2Z_ofNat_eq 3]; decide
      rw [this]; exact pow2Z_le_of_le (by omega)
    have h604 := pow2Z_mul4_le (x := pow2Z 602) (k := 602) (c := 950) Rat.le_refl (by omega)
    have hp := pow2Z_pos 602; grind
  refine ⟨hl1Pos, hl1Neg, fun l1 hl1P hl1N => ?_⟩
  have hl1NN : 0 ≤ l1 := by
    by_cases hpos : 0 < bj
    · have h1 := (hl1P hpos).1; have hbj0 : 0 ≤ bj := by grind
      have h2 := Rat.mul_nonneg (Rg.hlamNN j).1 hbj0; grind
    · have h1 := (hl1N hpos).1; have hnb0 : 0 ≤ -bj := by grind
      have h2 := Rat.mul_nonneg (Rg.hlamNN j).2 hnb0; grind
  have hl1ExEq : B.lamPos j * ratPosPart bj + B.lamNeg j * ratNegPart bj ≤ l1 ∧
      l1 ≤ B.lamPos j * ratPosPart bj + B.lamNeg j * ratNegPart bj + 4 * u64 * m0 + 4 * eta64 := by
    unfold ratPosPart ratNegPart
    by_cases hpos : 0 < bj
    · have hge : 0 ≤ bj := by grind
      have hnot : ¬(bj ≤ 0) := by grind
      simp only [hge, hnot, ↓reduceIte]; have := hl1P hpos; grind
    · have hle : bj ≤ 0 := by grind
      by_cases hz : bj = 0
      · subst hz; simp only [Rat.le_refl, ↓reduceIte]; have := hl1N hpos; grind
      · have hnot : ¬(0 ≤ bj) := by grind
        simp only [hnot, hle, ↓reduceIte]; have := hl1N hpos; grind
  refine ⟨hl1NN, fun hrhoPos => ?_, fun hrho0 => ?_⟩
  · have hbbSq : ratSq bj ≤ pow2Z 400 :=
      Rat.le_trans (rat_sq_le_sq_of_abs_le (by
          rw [rat_abs_eq Rg.M_β, ite_eq_left Rg.hMβ]; exact hbj))
        hβSq400
    have hbbAbs : (bj * bj).abs = ratSq bj := by
      have hnn : 0 ≤ bj * bj := ratSq_nonneg bj
      rw [rat_abs_eq, ite_eq_left hnn]; rfl
    refine ⟨by rw [hbbAbs]; exact Rat.le_trans hbbSq (pow2Z_le_of_le (by omega)),
      fun b2 hb2Lo hb2Hi => ?_⟩
    rw [hbbAbs] at hb2Hi
    have hb2NN : 0 ≤ b2 := by have := ratSq_nonneg bj; unfold ratSq at this; grind
    have hrb2NN : 0 ≤ B.rho j * b2 := Rat.mul_nonneg (Rat.le_of_lt hrhoPos) hb2NN
    have hrb2Abs : (B.rho j * b2).abs = B.rho j * b2 := by rw [rat_abs_eq, ite_eq_left hrb2NN]
    have hrb2Ub : B.rho j * b2 ≤ B.rho j * ratSq bj + 8 * u64 * m0 + 4 * Rg.M_ρ * eta64 := by
      have h1 := Rat.mul_le_mul_of_nonneg_left hb2Hi (Rat.le_of_lt hrhoPos)
      have h2 := Rat.mul_le_mul_of_nonneg_left hrhoB2 (by have := u64_pos; grind : 0 ≤ 4 * u64)
      have h3 := Rat.mul_le_mul_of_nonneg_right (Rg.hrhoHi j)
        (by have := eta64_pos; grind : 0 ≤ 4 * eta64)
      have heq : B.rho j * (bj * bj + 4 * u64 * ratSq bj + 4 * eta64) =
          B.rho j * ratSq bj + 4 * u64 * (B.rho j * ratSq bj) + B.rho j * (4 * eta64) := by
        unfold ratSq; grind
      rw [heq] at h1; grind
    have hrb2_950 : (B.rho j * b2).abs ≤ pow2Z 950 := by
      rw [hrb2Abs]
      have := Rat.mul_le_mul_of_nonneg_right (show 8 * u64 ≤ 1 by grind) hm0NN; grind
    refine ⟨hrb2_950, fun rb2 hrb2Lo hrb2Hi => ?_⟩
    rw [hrb2Abs] at hrb2Hi
    have h4uRb2 : 4 * u64 * (B.rho j * b2) ≤ (9 * u64) * m0 + (1 / 4) * Rg.M_ρ * eta64 := by
      have hm := Rat.mul_le_mul_of_nonneg_left hrb2Ub (by have := u64_pos; grind : 0 ≤ 4 * u64)
      have h1 := Rat.mul_le_mul_of_nonneg_right (show 32 * u64 ≤ 1 by grind)
        (Rat.mul_nonneg (Rat.le_of_lt u64_pos) hm0NN)
      have h2 := Rat.mul_le_mul_of_nonneg_right (show 16 * u64 ≤ 1 / 4 by grind)
        (Rat.mul_nonneg Rg.hMρ (Rat.le_of_lt eta64_pos))
      have h3 := Rat.mul_le_mul_of_nonneg_left hrhoB2 (by have := u64_pos; grind : 0 ≤ 4 * u64)
      grind
    have hrb2Err : rb2 ≤ B.rho j * ratSq bj + 17 * u64 * m0 + (4 + (17 / 4) * Rg.M_ρ) * eta64 := by
      grind
    have hHalfAbs : ((1 / 2) * rb2).abs = (1 / 2) * rb2 := by
      rw [rat_abs_eq, ite_eq_left (by grind)]
    have hHalf950 : ((1 / 2) * rb2).abs ≤ pow2Z 950 := by
      rw [hHalfAbs]
      have := Rat.mul_le_mul_of_nonneg_right (show 17 * u64 ≤ 1 by grind) hm0NN; grind
    refine ⟨hHalf950, fun q hqLo hqHi => ?_⟩
    rw [hHalfAbs] at hqHi
    have hq5 : q ≤ (B.rho j / 2) * ratSq bj + (12 + 3 / 4) * u64 * m0 +
        (7 + (19 / 8) * Rg.M_ρ) * eta64 := by
      have hm2 := Rat.mul_le_mul_of_nonneg_left hrb2Err (by have := u64_pos; grind : 0 ≤ 2 * u64)
      have ha1 := Rat.mul_le_mul_of_nonneg_left hrhoB2 (by have := u64_pos; grind : 0 ≤ 2 * u64)
      have ha2 := Rat.mul_le_mul_of_nonneg_right (show 34 * u64 ≤ 1 / 4 by grind)
        (Rat.mul_nonneg (Rat.le_of_lt u64_pos) hm0NN)
      have ha3 := Rat.mul_le_mul_of_nonneg_right (show 8 * u64 ≤ 1 / 4 by grind)
        (Rat.le_of_lt eta64_pos)
      have ha4 := Rat.mul_le_mul_of_nonneg_right (show (17 / 2) * u64 ≤ 1 / 8 by grind)
        (Rat.mul_nonneg Rg.hMρ (Rat.le_of_lt eta64_pos))
      have hre : (1 / 2) * (B.rho j * ratSq bj) = (B.rho j / 2) * ratSq bj := by grind
      have hrb2_half := Rat.mul_le_mul_of_nonneg_left hrb2Err (by grind : (0 : Rat) ≤ 1 / 2)
      have hsum2 : (1 / 2) * (B.rho j * ratSq bj + 17 * u64 * m0 + (4 + (17 / 4) * Rg.M_ρ) *
        eta64) +
          2 * u64 * (B.rho j * ratSq bj + 17 * u64 * m0 + (4 + (17 / 4) * Rg.M_ρ) * eta64) + 4 *
            eta64 ≤
          (B.rho j / 2) * ratSq bj + (12 + 3 / 4) * u64 * m0 + (7 + (19 / 8) * Rg.M_ρ) * eta64 := by
        have hlin : (1 / 2) * (B.rho j * ratSq bj + 17 * u64 * m0 + (4 + (17 / 4) * Rg.M_ρ) *
          eta64) +
            2 * u64 * (B.rho j * ratSq bj + 17 * u64 * m0 + (4 + (17 / 4) * Rg.M_ρ) * eta64) + 4 *
              eta64 =
            (B.rho j / 2) * ratSq bj + (17 / 2) * u64 * m0 + 2 * u64 * (B.rho j * ratSq bj) +
            (34 * u64) * (u64 * m0) + 6 * eta64 + (8 * u64) * eta64 +
            (17 / 8) * Rg.M_ρ * eta64 + ((17 / 2) * u64) * (Rg.M_ρ * eta64) := by grind
        have he := eta64_pos; have hrm := Rat.mul_nonneg Rg.hMρ (Rat.le_of_lt eta64_pos)
        rw [hlin]; grind
      grind
    have hlqAbs : (l1 + q).abs = l1 + q := by rw [rat_abs_eq, ite_eq_left (by grind)]
    have hlq5 : l1 + q ≤ B.penCoord j bj + (16 + 3 / 4) * u64 * m0 +
        (11 + (19 / 8) * Rg.M_ρ) * eta64 := by unfold BwenProblem.penCoord; grind
    have hlq950 : (l1 + q).abs ≤ pow2Z 950 := by
      rw [hlqAbs]
      have := Rat.mul_le_mul_of_nonneg_right (show (16 + 3 / 4) * u64 ≤ 1 by grind) hm0NN; grind
    refine ⟨hlq950, fun pq hpqLo hpqHi => ?_⟩
    rw [hlqAbs] at hpqHi
    have hpqGe : B.penCoord j bj ≤ pq := by
      have h1 := Rat.mul_le_mul_of_nonneg_left hb2Lo (Rat.le_of_lt hrhoPos)
      unfold BwenProblem.penCoord; unfold ratSq; grind
    have h5 := Rat.mul_le_mul_of_nonneg_left hlq5 (by have := u64_pos; grind : 0 ≤ 4 * u64)
    have h1 := Rat.mul_le_mul_of_nonneg_left hpenCoordLe (by have := u64_pos; grind : 0 ≤ 4 * u64)
    have h6 := Rat.mul_le_mul_of_nonneg_right (show 67 * u64 ≤ 1 / 4 by grind)
      (Rat.mul_nonneg (Rat.le_of_lt u64_pos) hm0NN)
    have h3 := Rat.mul_le_mul_of_nonneg_right (show 44 * u64 ≤ 1 by grind) (Rat.le_of_lt eta64_pos)
    have h4 := Rat.mul_le_mul_of_nonneg_right (show (19 / 2) * u64 ≤ 1 / 8 by grind)
      (Rat.mul_nonneg Rg.hMρ (Rat.le_of_lt eta64_pos))
    have hlin : B.penCoord j bj + (16 + 3 / 4) * u64 * m0 + (11 + (19 / 8) * Rg.M_ρ) * eta64 +
        4 * u64 * (B.penCoord j bj + (16 + 3 / 4) * u64 * m0 + (11 + (19 / 8) * Rg.M_ρ) * eta64) +
        4 * eta64 =
        B.penCoord j bj + (16 + 3 / 4) * u64 * m0 + 4 * u64 * B.penCoord j bj +
        (67 * u64) * (u64 * m0) + 15 * eta64 + (44 * u64) * eta64 +
        (19 / 8) * Rg.M_ρ * eta64 + ((19 / 2) * u64) * (Rg.M_ρ * eta64) := by grind
    have he := eta64_pos; have hm := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hm0NN
    have hrm := Rat.mul_nonneg Rg.hMρ (Rat.le_of_lt eta64_pos)
    exact ⟨hpqGe, by grind⟩
  · unfold BwenProblem.penCoord; rw [hrho0]
    have h1 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hm0NN
    have h2 := Rat.mul_nonneg Rg.hMρ (Rat.le_of_lt eta64_pos); have he := eta64_pos; grind

theorem pu_pen_acc_math {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hpMax : p ≤ l0CardMaxP) (hKp : K ≤ p) {M_lam0 : Rat} (hMl0NN : 0 ≤ M_lam0)
    (hMl0200 : M_lam0 ≤ pow2Z 200) {c : Nat} (hcLt : c < K)
    {j : Fin p} {bj penHi l0Hi lam0j pq penEx l0Ex : Rat}
    (hbj : bj.abs ≤ Rg.M_β) (hlam0NN : 0 ≤ lam0j) (hlam0Le : lam0j ≤ M_lam0)
    (hpenExNN : 0 ≤ penEx) (hpenExUb : penEx ≤ (c : Rat) * puPen0 Rg.M_β Rg.M_lam Rg.M_ρ)
    (hl0ExNN : 0 ≤ l0Ex) (hl0ExUb : l0Ex ≤ (c : Rat) * M_lam0)
    (hpenLo : penEx ≤ penHi) (hpenHi : penHi ≤ penEx + (c : Rat) *
      puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ)
    (hl0Lo : l0Ex ≤ l0Hi) (hl0Hi : l0Hi ≤ l0Ex + (c : Rat) * puL0Step K M_lam0)
    (hpqGe : B.penCoord j bj ≤ pq)
    (hpqUb : pq ≤ B.penCoord j bj + 21 * u64 * puPen0 Rg.M_β Rg.M_lam Rg.M_ρ +
      (18 + (5 / 2) * Rg.M_ρ) * eta64) :
    (penHi + pq).abs ≤ pow2Z 950 ∧ (l0Hi + lam0j).abs ≤ pow2Z 950 ∧
    ∀ penN l0N : Rat,
      penHi + pq ≤ penN → penN ≤ penHi + pq + 4 * u64 * (penHi + pq).abs + 4 * eta64 →
      l0Hi + lam0j ≤ l0N → l0N ≤ l0Hi + lam0j + 4 * u64 * (l0Hi + lam0j).abs + 4 * eta64 →
      penEx + B.penCoord j bj ≤ penN ∧
      penN ≤ penEx + B.penCoord j bj + ((c + 1 : Nat) : Rat) * puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ ∧
      l0Ex + lam0j ≤ l0N ∧
      l0N ≤ l0Ex + lam0j + ((c + 1 : Nat) : Rat) * puL0Step K M_lam0 := by
  let m0 := puPen0 Rg.M_β Rg.M_lam Rg.M_ρ
  have ⟨hm0NN, hm0_602, _⟩ := pu_pen0_bounds Rg
  have hρ200 : Rg.M_ρ ≤ pow2Z 200 := Rg.hNoOverflow.2.2.2.2.1
  have hK16N : K ≤ 16384 := by unfold l0CardMaxP at hpMax; omega
  have hK16 : (K : Rat) ≤ 16384 := Rat.natCast_le_natCast.mpr hK16N
  have hK1 : (1 : Rat) ≤ (K : Rat) := Rat.natCast_le_natCast.mpr (show 1 ≤ K by omega)
  have hcLeK : (c : Rat) ≤ (K : Rat) := Rat.natCast_le_natCast.mpr (by omega)
  have hc1Le : ((c + 1 : Nat) : Rat) ≤ (K : Rat) := Rat.natCast_le_natCast.mpr (by omega)
  have ⟨hpenCoordNN, hpenCoordLe⟩ := pu_penCoord_bounds Rg j hbj
  have hsmallU : 100 * u64 ≤ 1 / 16 := by have := card_u64_small; have := u64_pos; grind
  have hMrE_le : Rg.M_ρ * eta64 ≤ 1 := by
    have h1 := rat_mul_le_mul Rg.hMρ (Rat.le_of_lt eta64_pos) hρ200 card_eta64_le_neg1000
    rw [← pow2Z_add] at h1
    exact Rat.le_trans h1 (by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega))
  have hPenSumUb : penHi + pq ≤ (K : Rat) * m0 +
      (K : Rat) * (24 * u64 * m0 + 5 * u64 * ((K : Rat) * m0) + (24 + 3 * Rg.M_ρ) * eta64) +
      21 * u64 * m0 + (18 + (5 / 2) * Rg.M_ρ) * eta64 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hcLeK (by
      have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 24 * u64) hm0NN
      have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 5 * u64)
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) hm0NN)
      have :=
        Rat.mul_nonneg (by have := Rg.hMρ; grind : 0 ≤ 24 + 3 * Rg.M_ρ) (Rat.le_of_lt eta64_pos)
      grind : 0 ≤ 24 * u64 * m0 + 5 * u64 * ((K : Rat) * m0) + (24 + 3 * Rg.M_ρ) * eta64)
    have h2 := Rat.mul_le_mul_of_nonneg_right hc1Le hm0NN
    have h3 := Rat.natCast_add c 1
    unfold puPenStep at hpenHi; dsimp only [m0] at hpenExUb hpenHi hpqUb ⊢; grind
  have hK_err : (K : Rat) * (24 * u64 * m0 + 5 * u64 * ((K : Rat) * m0)) + 21 * u64 * m0 ≤
      (1 / 4) * ((K : Rat) * m0) := by
    have h1 := Rat.mul_le_mul_of_nonneg_right (show 24 * u64 ≤ 1 / 16 by grind) hm0NN
    have hku : 5 * (K : Rat) * u64 ≤ 1 / 16 := by
      have := Rat.mul_le_mul_of_nonneg_right hK16 (by have := u64_pos; grind : 0 ≤ 5 * u64)
      have := card_u64_small; grind
    have h2 := Rat.mul_le_mul_of_nonneg_right hku hm0NN
    have h3 := Rat.mul_le_mul_of_nonneg_right (show 21 * u64 ≤ 1 / 16 by grind) hm0NN
    have h4 := Rat.mul_le_mul_of_nonneg_right hK1 hm0NN
    have hm := Rat.mul_le_mul_of_nonneg_left (show 24 * u64 * m0 + 5 * u64 * ((K : Rat) * m0) ≤
        (1 / 8) * m0 by grind) (Rat.natCast_nonneg (a := K))
    grind
  have h4uPen : 4 * u64 * (penHi + pq) ≤ 5 * u64 * ((K : Rat) * m0) + (1 / 2) * Rg.M_ρ * eta64 +
      eta64 := by
    have hE_err : 4 * u64 * ((K : Rat) * ((24 + 3 * Rg.M_ρ) * eta64) +
        (18 + (5 / 2) * Rg.M_ρ) * eta64) ≤ (1 / 2) * Rg.M_ρ * eta64 + eta64 := by
      have hm1 := Rat.mul_le_mul_of_nonneg_right (show (K : Rat) * 24 + 18 ≤ 400000 by grind)
        (Rat.le_of_lt eta64_pos)
      have hm2 := Rat.mul_le_mul_of_nonneg_right (show (K : Rat) * 3 + 5 / 2 ≤ 50000 by grind)
        (Rat.mul_nonneg Rg.hMρ (Rat.le_of_lt eta64_pos))
      have h3 := Rat.mul_le_mul_of_nonneg_left
        (show (K : Rat) * ((24 + 3 * Rg.M_ρ) * eta64) + (18 + (5 / 2) * Rg.M_ρ) * eta64 ≤
          400000 * eta64 + 50000 * (Rg.M_ρ * eta64) by grind)
        (by have := u64_pos; grind : 0 ≤ 4 * u64)
      have h4 := Rat.mul_le_mul_of_nonneg_right (show 1600000 * u64 ≤ 1 by
        have := card_u64_small; have := u64_pos; grind) (Rat.le_of_lt eta64_pos)
      have h5 := Rat.mul_le_mul_of_nonneg_right (show 200000 * u64 ≤ 1 / 2 by
        have := card_u64_small; have := u64_pos; grind)
        (Rat.mul_nonneg Rg.hMρ (Rat.le_of_lt eta64_pos))
      grind
    have htot := Rat.mul_le_mul_of_nonneg_left hPenSumUb (by have := u64_pos; grind : 0 ≤ 4 * u64)
    have hkm := Rat.mul_le_mul_of_nonneg_left hK_err (by have := u64_pos; grind : 0 ≤ 4 * u64)
    grind
  have hPenAbs : (penHi + pq).abs = penHi + pq := by rw [rat_abs_eq, ite_eq_left (by grind)]
  have hPen950 : (penHi + pq).abs ≤ pow2Z 950 := by
    rw [hPenAbs]
    have h1 : (K : Rat) * m0 ≤ pow2Z 616 := by
      have h14 : (K : Rat) ≤ pow2Z ((14 : Nat) : Int) := by rw [pow2Z_ofNat_eq 14]; exact hK16
      have hm := rat_mul_le_mul (Rat.natCast_nonneg (a := K)) hm0NN h14 hm0_602
      rw [← pow2Z_add] at hm; exact hm
    have h3 : (K : Rat) * ((24 + 3 * Rg.M_ρ) * eta64) + (18 + (5 / 2) * Rg.M_ρ) * eta64 ≤
      100000 := by
      have hm1 := Rat.mul_le_mul_of_nonneg_right (show (K : Rat) * 24 + 18 ≤ 400000 by grind)
        (Rat.le_of_lt eta64_pos)
      have hm2 := Rat.mul_le_mul_of_nonneg_right (show (K : Rat) * 3 + 5 / 2 ≤ 50000 by grind)
        (Rat.mul_nonneg Rg.hMρ (Rat.le_of_lt eta64_pos))
      have h400 := card_eta64_small 400000 (by omega); grind
    have h1l : (100000 : Rat) ≤ pow2Z 616 := by
      have : (100000 : Rat) ≤ pow2Z ((17 : Nat) : Int) := by rw [pow2Z_ofNat_eq 17]; decide
      exact Rat.le_trans this (pow2Z_le_of_le (by omega))
    have h618 := pow2Z_mul4_le (x := pow2Z 616) (k := 616) (c := 950) Rat.le_refl (by omega)
    have hp := pow2Z_pos 616; grind
  have hL0SumUb : l0Hi + lam0j ≤ (K : Rat) * M_lam0 +
      (K : Rat) * (5 * u64 * ((K : Rat) * M_lam0) + 5 * eta64) := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hcLeK (by
      have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 5 * u64)
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) hMl0NN)
      have := eta64_pos; grind : 0 ≤ 5 * u64 * ((K : Rat) * M_lam0) + 5 * eta64)
    have h2 := Rat.mul_le_mul_of_nonneg_right hc1Le hMl0NN
    have h3 := Rat.natCast_add c 1; unfold puL0Step at hl0Hi; grind
  have h4uL0 : 4 * u64 * (l0Hi + lam0j) ≤ 5 * u64 * ((K : Rat) * M_lam0) + eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_left hL0SumUb (by have := u64_pos; grind : 0 ≤ 4 * u64)
    have h1 : 5 * (K : Rat) * u64 ≤ 1 / 4 := by
      have := Rat.mul_le_mul_of_nonneg_right hK16 (by have := u64_pos; grind : 0 ≤ 5 * u64)
      have := card_u64_small; grind
    have h2 :=
      Rat.mul_le_mul_of_nonneg_right h1 (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) hMl0NN)
    have h3 := Rat.mul_le_mul_of_nonneg_left h2 (by have := u64_pos; grind : 0 ≤ 4 * u64)
    have h4 : 20 * (K : Rat) * u64 ≤ 1 := by
      have := Rat.mul_le_mul_of_nonneg_right hK16 (by have := u64_pos; grind : 0 ≤ 20 * u64)
      have := card_u64_small; grind
    have h5 := Rat.mul_le_mul_of_nonneg_right h4 (Rat.le_of_lt eta64_pos); grind
  have hL0Abs : (l0Hi + lam0j).abs = l0Hi + lam0j := by rw [rat_abs_eq, ite_eq_left (by grind)]
  have hL0950 : (l0Hi + lam0j).abs ≤ pow2Z 950 := by
    rw [hL0Abs]
    have h1 : (K : Rat) * M_lam0 ≤ pow2Z 214 := by
      have h14 : (K : Rat) ≤ pow2Z ((14 : Nat) : Int) := by rw [pow2Z_ofNat_eq 14]; exact hK16
      have hm := rat_mul_le_mul (Rat.natCast_nonneg (a := K)) hMl0NN h14 hMl0200
      rw [← pow2Z_add] at hm; exact hm
    have h2 := Rat.mul_le_mul_of_nonneg_right (show 5 * (K : Rat) * u64 ≤ 1 by
      have := Rat.mul_le_mul_of_nonneg_right hK16 (by have := u64_pos; grind : 0 ≤ 5 * u64)
      have := card_u64_small; grind) (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) hMl0NN)
    have h4 : 5 * (K : Rat) * eta64 ≤ 1 := by
      have h' := card_eta64_small (5 * K) (by omega); rw [Rat.natCast_mul] at h'; grind
    have h1l := pow2Z_one_le (k := 214) (by omega)
    have h216 := pow2Z_mul4_le (x := pow2Z 214) (k := 214) (c := 950) Rat.le_refl (by omega)
    have hp := pow2Z_pos 214; grind
  refine ⟨hPen950, hL0950, fun penN l0N hP1 hP2 hL1 hL2 => ?_⟩
  rw [hPenAbs] at hP2; rw [hL0Abs] at hL2
  have hc1 := Rat.natCast_add c 1
  unfold puPenStep at hpenHi ⊢; unfold puL0Step at hl0Hi ⊢
  dsimp only [m0] at h4uPen hpqUb ⊢
  have hu := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hm0NN; have he := eta64_pos; grind

theorem pu_fit_step_math {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hnMax : n ≤ bwenMaxDim) (hpMax : p ≤ l0CardMaxP) (hKp : K ≤ p)
    {i : Nat} (hiLt : i < n) {resEx rLo rHi ra fitEx fitHi : Rat}
    (hresExBd : resEx.abs ≤ l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β)
    (hrLo1 : resEx - (K : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β ≤ rLo) (hrLo2 : rLo ≤ resEx)
    (hrHi1 : resEx ≤ rHi) (hrHi2 : rHi ≤ resEx + (K : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β)
    (hraDef : ra = if rLo.abs > rHi.abs then rLo.abs else rHi.abs)
    (hfitExNN : 0 ≤ fitEx)
    (hfitExUb : fitEx ≤ (i : Rat) * ratSq (l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β))
    (hfitLo : fitEx ≤ fitHi)
    (hfitHi : fitHi ≤ fitEx + (i : Rat) * (puFitRowAct K Rg.M_X Rg.M_y Rg.M_β +
      puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β)) :
    ratSq resEx ≤ ratSq ra ∧ (ra * ra).abs ≤ pow2Z 950 ∧
    ∀ sq : Rat, ra * ra ≤ sq → sq ≤ ra * ra + 4 * u64 * (ra * ra).abs + 4 * eta64 →
      (fitHi + sq).abs ≤ pow2Z 950 ∧
      ∀ fitN : Rat, fitHi + sq ≤ fitN →
        fitN ≤ fitHi + sq + 4 * u64 * (fitHi + sq).abs + 4 * eta64 →
        fitEx + ratSq resEx ≤ fitN ∧
        fitN ≤ fitEx + ratSq resEx + ((i + 1 : Nat) : Rat) *
          (puFitRowAct K Rg.M_X Rg.M_y Rg.M_β + puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β) := by
  let mr := l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β
  let r2m := puR2Max K Rg.M_X Rg.M_y Rg.M_β
  let dra := (K : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β
  have hMrNN := pu_mrK_nonneg K Rg.hMX Rg.hMy Rg.hMβ
  have hdraNN : 0 ≤ dra := Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (by
    unfold puDeltaRStep; have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 10 * u64) hMrNN
    have := eta64_pos; grind)
  have hradNN : 0 ≤ ra := by rw [hraDef]; split; exact rat_abs_nonneg _; exact rat_abs_nonneg _
  have hraUb : ra ≤ resEx.abs + dra := by
    have hL : rLo.abs ≤ resEx.abs + dra := by
      have := rat_le_abs resEx; have := rat_neg_le_abs resEx; rw [rat_abs_le_iff]; grind
    have hH : rHi.abs ≤ resEx.abs + dra := by
      have := rat_le_abs resEx; have := rat_neg_le_abs resEx; rw [rat_abs_le_iff]; grind
    rw [hraDef]; split; exact hL; exact hH
  have hraMax : ra ≤ mr + (K : Rat) * (20 * u64 * mr + 20 * eta64) := by
    dsimp only [dra, mr] at hraUb ⊢; unfold puDeltaRStep at hraUb
    have h1 := Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (by
      have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 10 * u64) hMrNN
      have := eta64_pos; grind : 0 ≤ 10 * u64 * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β + 10 * eta64)
    grind
  have hraSqGe : ratSq resEx ≤ ratSq ra := by
    have hab : resEx.abs ≤ ra := by
      have := rat_le_abs rLo; have := rat_neg_le_abs rLo
      have := rat_le_abs rHi; have := rat_neg_le_abs rHi
      rw [hraDef, rat_abs_eq resEx]; split <;> split <;> grind
    exact rat_sq_le_sq_of_abs_le (by rw [rat_abs_eq ra, ite_eq_left hradNN]; exact hab)
  have hraSqLeR2 : ratSq ra ≤ r2m := by
    dsimp only [r2m]; unfold puR2Max
    exact rat_sq_le_sq_of_abs_le (by
      rw [rat_abs_eq ra, ite_eq_left hradNN, rat_abs_eq, ite_eq_left (by grind)]; exact hraMax)
  have hraSqDiff : ratSq ra ≤ ratSq resEx + 2 * mr * dra + ratSq dra := by
    have h1 := rat_sq_le_sq_of_abs_le (a := ra) (b := resEx.abs + dra)
      (by rw [rat_abs_eq ra, ite_eq_left hradNN, rat_abs_eq,
            ite_eq_left (by have := rat_abs_nonneg resEx; grind)]; exact hraUb)
    have h2 : ratSq (resEx.abs + dra) = ratSq resEx + 2 * resEx.abs * dra + ratSq dra := by
      rw [← rat_abs_sq resEx]; unfold ratSq; grind
    have h3 := Rat.mul_le_mul_of_nonneg_right hresExBd hdraNN; grind
  have hr2m832 : r2m ≤ pow2Z 832 := pu_r2Max_le_pow832 Rg hpMax hKp
  have hr2mNN : 0 ≤ r2m := ratSq_nonneg _
  have hraAbs : (ra * ra).abs = ratSq ra := by
    have hnn : 0 ≤ ra * ra := ratSq_nonneg ra; rw [rat_abs_eq, ite_eq_left hnn]; rfl
  have hra950 : (ra * ra).abs ≤ pow2Z 950 := by
    rw [hraAbs]; exact Rat.le_trans hraSqLeR2 (Rat.le_trans hr2m832 (pow2Z_le_of_le (by omega)))
  refine ⟨hraSqGe, hra950, fun sq hsqLo hsqHi => ?_⟩
  rw [hraAbs] at hsqHi
  have hsqUb : sq ≤ ratSq resEx + puFitRowAct K Rg.M_X Rg.M_y Rg.M_β := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hraSqLeR2 (by have := u64_pos; grind : 0 ≤ 4 * u64)
    have hsqE : ra * ra = ratSq ra := rfl
    rw [hsqE] at hsqHi; unfold puFitRowAct; dsimp only [mr, r2m, dra] at hraSqDiff h1 ⊢; grind
  have hsqLeR2 : sq ≤ r2m + 4 * u64 * r2m + 4 * eta64 := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hraSqLeR2 (by have := u64_pos; grind : 0 ≤ 4 * u64)
    unfold ratSq at hraSqLeR2; grind
  have hMrDraSq : ratSq mr + 2 * mr * dra + ratSq dra ≤ r2m := by
    have h1 : ratSq mr + 2 * mr * dra + ratSq dra = ratSq (mr + dra) := by unfold ratSq; grind
    rw [h1]; dsimp only [r2m]; unfold puR2Max
    refine rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_eq (mr + dra), ite_eq_left (by grind), rat_abs_eq, ite_eq_left (by
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (by
        have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 20 * u64) hMrNN
        have := eta64_pos; grind : 0 ≤ 20 * u64 * mr + 20 * eta64); grind)]
    dsimp only [dra, mr]; unfold puDeltaRStep
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (by
      have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 10 * u64) hMrNN
      have := eta64_pos; grind : 0 ≤ 10 * u64 * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β + 10 * eta64)
    grind
  have hn20N : n ≤ 1048576 := by unfold bwenMaxDim at hnMax; omega
  have hn20 : (n : Rat) ≤ 1048576 := Rat.natCast_le_natCast.mpr hn20N
  have hi1LeN : ((i + 1 : Nat) : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr (by omega)
  have hFitSumUb : fitHi + sq ≤ (n : Rat) * r2m +
      (n : Rat) * (4 * u64 * r2m + 5 * u64 * ((n : Rat) * r2m) + 9 * eta64) := by
    have h1 : fitHi ≤ (i : Rat) * r2m +
        (i : Rat) * (4 * u64 * r2m + 4 * eta64 + puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β) := by
      have hm := Rat.mul_le_mul_of_nonneg_left hMrDraSq (Rat.natCast_nonneg (a := i))
      unfold puFitRowAct at hfitHi; dsimp only [mr, r2m, dra] at hm hfitExUb ⊢; grind
    have h2 : (i : Rat) * r2m + r2m ≤ (n : Rat) * r2m := by
      have h := Rat.mul_le_mul_of_nonneg_right hi1LeN hr2mNN; have ha := Rat.natCast_add i 1; grind
    have h3 : (i : Rat) * (4 * u64 * r2m + 5 * u64 * ((n : Rat) * r2m) + 9 * eta64) +
        (4 * u64 * r2m + 4 * eta64) ≤
        (n : Rat) * (4 * u64 * r2m + 5 * u64 * ((n : Rat) * r2m) + 9 * eta64) := by
      have htermNN : 0 ≤ 4 * u64 * r2m + 5 * u64 * ((n : Rat) * r2m) + 9 * eta64 := by
        have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64) hr2mNN
        have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 5 * u64)
          (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hr2mNN)
        have := eta64_pos; grind
      have h := Rat.mul_le_mul_of_nonneg_right hi1LeN htermNN; have ha := Rat.natCast_add i 1
      have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 5 * u64)
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hr2mNN)
      have := eta64_pos; grind
    unfold puFitAddStep at h1; dsimp only [r2m] at h1 ⊢; grind
  have h5nu : 4 * u64 + 5 * (n : Rat) * u64 ≤ 1 / 4 := by
    have := Rat.mul_le_mul_of_nonneg_right hn20 (by have := u64_pos; grind : 0 ≤ 5 * u64)
    have := card_u64_small; have := u64_pos; grind
  have h4uFit : 4 * u64 * (fitHi + sq) ≤ 5 * u64 * ((n : Rat) * r2m) + eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_left hFitSumUb (by have := u64_pos; grind : 0 ≤ 4 * u64)
    have h1 :=
      Rat.mul_le_mul_of_nonneg_right h5nu (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hr2mNN)
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 (by have := u64_pos; grind : 0 ≤ 4 * u64)
    have h3 : 36 * (n : Rat) * u64 ≤ 1 := by
      have := Rat.mul_le_mul_of_nonneg_right hn20 (by have := u64_pos; grind : 0 ≤ 36 * u64)
      have := card_u64_small; have := u64_pos; grind
    have h4 := Rat.mul_le_mul_of_nonneg_right h3 (Rat.le_of_lt eta64_pos); grind
  have hFitAbs : (fitHi + sq).abs = fitHi + sq := by
    have hsqNN : 0 ≤ sq := by have := ratSq_nonneg ra; unfold ratSq at this; grind
    rw [rat_abs_eq, ite_eq_left (by grind)]
  have hFit950 : (fitHi + sq).abs ≤ pow2Z 950 := by
    rw [hFitAbs]
    have hnr : (n : Rat) * r2m ≤ pow2Z 852 := by
      have h20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by rw [pow2Z_ofNat_eq 20]; exact hn20
      have hm := rat_mul_le_mul (Rat.natCast_nonneg (a := n)) hr2mNN h20 hr2m832
      rw [← pow2Z_add] at hm; exact hm
    have h1 :=
      Rat.mul_le_mul_of_nonneg_right h5nu (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hr2mNN)
    have h9ne : 9 * (n : Rat) * eta64 ≤ 1 := by
      have h' := card_eta64_small (9 * n) (by omega); rw [Rat.natCast_mul] at h'; grind
    have h1l := pow2Z_one_le (k := 852) (by omega)
    have h854 := pow2Z_mul4_le (x := pow2Z 852) (k := 852) (c := 950) Rat.le_refl (by omega)
    have hp := pow2Z_pos 852; grind
  refine ⟨hFit950, fun fitN hFN1 hFN2 => ?_⟩
  rw [hFitAbs] at hFN2; have hi1 := Rat.natCast_add i 1
  have hsqGe : ratSq resEx ≤ sq := Rat.le_trans hraSqGe hsqLo
  unfold puFitAddStep at hfitHi ⊢; dsimp only [r2m] at h4uFit ⊢; grind

private theorem pu_final_card_bound {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hnMax : n ≤ bwenMaxDim) (hpMax : p ≤ l0CardMaxP) (hKp : K ≤ p)
    {M_lam0 : Rat} (hMl0NN : 0 ≤ M_lam0)
    {fitEx penEx l0Ex fitHi halfFit penHi l0Hi bwenHi pHi : Rat}
    (hfitExNN : 0 ≤ fitEx) (hfitExUb : fitEx ≤ (n : Rat) * ratSq (l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β))
    (hpenExNN : 0 ≤ penEx) (hpenExUb : penEx ≤ (K : Rat) * puPen0 Rg.M_β Rg.M_lam Rg.M_ρ)
    (hl0ExNN : 0 ≤ l0Ex) (hl0ExUb : l0Ex ≤ (K : Rat) * M_lam0)
    (hfitLo : fitEx ≤ fitHi)
    (hfitHi : fitHi ≤ fitEx + (n : Rat) * (puFitRowAct K Rg.M_X Rg.M_y Rg.M_β +
      puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β))
    (hHF1 : (1 / 2) * fitHi ≤ halfFit)
    (hHF2 : halfFit ≤ (1 / 2) * fitHi + 4 * u64 * ((1 / 2) * fitHi) + 4 * eta64)
    (hpenLo : penEx ≤ penHi) (hpenHi : penHi ≤ penEx + (K : Rat) *
      puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ)
    (hl0Lo : l0Ex ≤ l0Hi) (hl0Hi : l0Hi ≤ l0Ex + (K : Rat) * puL0Step K M_lam0)
    (hBwNZ : penHi ≠ 0 → halfFit + penHi ≤ bwenHi ∧
      bwenHi ≤ halfFit + penHi + 4 * u64 * (halfFit + penHi).abs + 4 * eta64)
    (hBwZ : penHi = 0 → bwenHi = halfFit)
    (hPNZ : l0Hi ≠ 0 → bwenHi + l0Hi ≤ pHi ∧
      pHi ≤ bwenHi + l0Hi + 4 * u64 * (bwenHi + l0Hi).abs + 4 * eta64)
    (hPZ : l0Hi = 0 → pHi = bwenHi) :
    pHi ≤ (1 / 2) * fitEx + penEx + l0Ex + l0CardPrimalFpErr Rg M_lam0 := by
  let mr := l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β
  let dra := (K : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β
  let r2m := puR2Max K Rg.M_X Rg.M_y Rg.M_β
  let m0 := puPen0 Rg.M_β Rg.M_lam Rg.M_ρ
  have hMrNN := pu_mrK_nonneg K Rg.hMX Rg.hMy Rg.hMβ
  have hm0NN := (pu_pen0_bounds Rg).1
  have hMrLe := pu_mrK_le_Mr Rg hKp
  have hn20N : n ≤ 1048576 := by unfold bwenMaxDim at hnMax; omega
  have hn20 : (n : Rat) ≤ 1048576 := Rat.natCast_le_natCast.mpr hn20N
  have hK16N : K ≤ 16384 := by unfold l0CardMaxP at hpMax; omega
  have hK16 : (K : Rat) ≤ 16384 := Rat.natCast_le_natCast.mpr hK16N
  have hP16 : (p : Rat) ≤ 16384 := Rat.natCast_le_natCast.mpr (by unfold l0CardMaxP at hpMax; omega)
  have hKLeP : (K : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr hKp
  have hsmallU : 100 * u64 ≤ 1 / 16 := by have := card_u64_small; have := u64_pos; grind
  have hR2Exact : r2m ≤ (5 / 4) * ratSq Rg.M_r + (p : Rat) * eta64 := by
    have h20Ku : (K : Rat) * (20 * u64) ≤ 1 / 16 := by
      have := Rat.mul_le_mul_of_nonneg_right hK16 (by have := u64_pos; grind : 0 ≤ 20 * u64)
      have := card_u64_small; grind
    have h20Ke : 20 * (K : Rat) * eta64 ≤ 1 / 512 := by
      have h' := card_eta64_small (20 * K) (by omega); rw [Rat.natCast_mul] at h'; grind
    have hmr1 : mr + 20 * (K : Rat) * u64 * mr ≤ (17 / 16) * Rg.M_r := by
      have hm := Rat.mul_le_mul_of_nonneg_right h20Ku hMrNN; grind
    have hr2e : r2m = ratSq (mr + 20 * (K : Rat) * u64 * mr + 20 * (K : Rat) * eta64) := by
      dsimp only [r2m]; unfold puR2Max; congr 1; dsimp only [mr]; grind
    rw [hr2e]
    have h1 : ratSq (mr + 20 * (K : Rat) * u64 * mr + 20 * (K : Rat) * eta64) ≤
        (17 / 16) * ratSq (mr + 20 * (K : Rat) * u64 * mr) +
          17 * ratSq (20 * (K : Rat) * eta64) := by
      have hnn := ratSq_nonneg ((1 / 4) * (mr + 20 * (K : Rat) * u64 * mr) -
          4 * (20 * (K : Rat) * eta64))
      unfold ratSq at hnn ⊢; grind
    have h2 : ratSq (mr + 20 * (K : Rat) * u64 * mr) ≤ ratSq ((17 / 16) * Rg.M_r) := by
      refine rat_sq_le_sq_of_abs_le ?_
      have hnn1 : 0 ≤ mr + 20 * (K : Rat) * u64 * mr := by
        have :=
          Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMrNN)
        grind
      rw [rat_abs_eq, ite_eq_left hnn1, rat_abs_eq, ite_eq_left (by have := Rg.M_r_nonneg; grind)]
      exact hmr1
    have h3 : (17 / 16) * ratSq ((17 / 16) * Rg.M_r) ≤ (5 / 4) * ratSq Rg.M_r := by
      have hsq := ratSq_nonneg Rg.M_r; unfold ratSq at hsq ⊢; grind
    have h4 : 17 * ratSq (20 * (K : Rat) * eta64) ≤ (p : Rat) * eta64 := by
      have hsqE : ratSq (20 * (K : Rat) * eta64) =
          (20 * (K : Rat) * eta64) * (20 * (K : Rat) * eta64) := by unfold ratSq; grind
      rw [hsqE]
      have hm1 := Rat.mul_le_mul_of_nonneg_right h20Ke
        (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 20) (Rat.natCast_nonneg (a := K)))
          (Rat.le_of_lt eta64_pos))
      have hm2 := Rat.mul_le_mul_of_nonneg_right hKLeP (Rat.le_of_lt eta64_pos)
      have hke : 0 ≤ (K : Rat) * eta64 :=
        Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (Rat.le_of_lt eta64_pos)
      grind
    grind
  have hKm0_reg : (K : Rat) * m0 ≤ Rg.M_reg := by
    have hm1 : m0 ≤ Rg.M_lam * Rg.M_β + Rg.M_ρ * ratSq Rg.M_β := by
      dsimp only [m0]; unfold puPen0; have := Rat.mul_nonneg Rg.hMρ (ratSq_nonneg Rg.M_β); grind
    have hm2 := rat_mul_le_mul (Rat.natCast_nonneg (a := K)) hm0NN hKLeP hm1
    unfold BwenBoxRegime.M_reg; grind
  have hrow : puFitRowAct K Rg.M_X Rg.M_y Rg.M_β + puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β ≤
      60 * ((n : Rat) + (p : Rat) + 1) * u64 * ratSq Rg.M_r +
      60 * ((p : Rat) + 1) * (Rg.M_r + 1) * eta64 := by
    have hsqM := rat_sq_le_sq_of_abs_le (a := mr) (b := Rg.M_r)
      (by rw [rat_abs_eq, ite_eq_left hMrNN, rat_abs_eq, ite_eq_left Rg.M_r_nonneg]; exact hMrLe)
    have h2mrDra : 2 * mr * dra ≤ 20 * (p : Rat) * u64 * ratSq Rg.M_r +
        20 * (p : Rat) * Rg.M_r * eta64 := by
      have hm1 := Rat.mul_le_mul_of_nonneg_right hKLeP (by
        have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 10 * u64) hMrNN
        have := eta64_pos; grind : 0 ≤ 10 * u64 * mr + 10 * eta64)
      have hm2 := Rat.mul_le_mul_of_nonneg_left hm1 (by grind : 0 ≤ 2 * mr)
      have h1' := Rat.mul_le_mul_of_nonneg_left hsqM
        (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 20) (Rat.natCast_nonneg (a := p)))
          (Rat.le_of_lt u64_pos))
      have h2' := Rat.mul_le_mul_of_nonneg_right hMrLe
        (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 20) (Rat.natCast_nonneg (a := p)))
          (Rat.le_of_lt eta64_pos))
      dsimp only [dra]; unfold puDeltaRStep; unfold ratSq at hsqM h1' ⊢; grind
    have hdraSq : ratSq dra ≤ 10 * (p : Rat) * u64 * ratSq Rg.M_r + 10 * (p : Rat) * eta64 := by
      have h10Ku : 10 * (K : Rat) * u64 ≤ 1 / 16 := by
        have := Rat.mul_le_mul_of_nonneg_right hK16 (by have := u64_pos; grind : 0 ≤ 10 * u64)
        have := card_u64_small; grind
      have h10Ke : 10 * (K : Rat) * eta64 ≤ 1 / 512 := by
        have h' := card_eta64_small (10 * K) (by omega); rw [Rat.natCast_mul] at h'; grind
      have hsqA := rat_sq_add_le_two_mul (10 * (K : Rat) * u64 * mr) (10 * (K : Rat) * eta64)
      have hdaEq : dra = 10 * (K : Rat) * u64 * mr + 10 * (K : Rat) * eta64 := by
        dsimp only [dra]; unfold puDeltaRStep; grind
      rw [hdaEq]
      have hA : ratSq (10 * (K : Rat) * u64 * mr) ≤ 5 * (p : Rat) * u64 * ratSq Rg.M_r := by
        have h1' : ratSq (10 * (K : Rat) * u64 * mr) =
            (10 * (K : Rat) * u64) * (10 * (K : Rat) * u64) * ratSq mr := by unfold ratSq; grind
        have hnn : 0 ≤ 10 * (K : Rat) * u64 :=
          Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 10) (Rat.natCast_nonneg (a := K)))
            (Rat.le_of_lt u64_pos)
        have h2' := Rat.mul_le_mul_of_nonneg_right h10Ku hnn
        have h3' := Rat.mul_le_mul_of_nonneg_right hKLeP (Rat.le_of_lt u64_pos)
        have h4' := rat_mul_le_mul (Rat.mul_nonneg hnn hnn) (ratSq_nonneg mr)
          (by grind : (10 * (K : Rat) * u64) * (10 * (K : Rat) * u64) ≤ 5 * (p : Rat) * u64) hsqM
        grind
      have hB : ratSq (10 * (K : Rat) * eta64) ≤ 5 * (p : Rat) * eta64 := by
        have h1' : ratSq (10 * (K : Rat) * eta64) =
            (10 * (K : Rat) * eta64) * (10 * (K : Rat) * eta64) := by unfold ratSq; grind
        have h2' := Rat.mul_le_mul_of_nonneg_right h10Ke
          (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤
            10) (Rat.natCast_nonneg (a := K)))
            (Rat.le_of_lt eta64_pos))
        have h3' := Rat.mul_le_mul_of_nonneg_right hKLeP (Rat.le_of_lt eta64_pos)
        have hke : 0 ≤ (K : Rat) * eta64 :=
          Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (Rat.le_of_lt eta64_pos)
        grind
      grind
    have h4r2' : 4 * u64 * r2m ≤ 5 * u64 * ratSq Rg.M_r + (p : Rat) * eta64 := by
      have hm := Rat.mul_le_mul_of_nonneg_left hR2Exact (by have := u64_pos; grind : 0 ≤ 4 * u64)
      have h1 := Rat.mul_le_mul_of_nonneg_right (show 4 * u64 ≤ 1 by grind)
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt eta64_pos)); grind
    have h5nr2' : 5 * u64 * ((n : Rat) * r2m) ≤ 7 * (n : Rat) * u64 * ratSq Rg.M_r +
        (p : Rat) * eta64 := by
      have hm := Rat.mul_le_mul_of_nonneg_left hR2Exact (Rat.natCast_nonneg (a := n))
      have hm2 := Rat.mul_le_mul_of_nonneg_left hm (by have := u64_pos; grind : 0 ≤ 5 * u64)
      have h1 : 5 * (n : Rat) * u64 ≤ 1 := by
        have := Rat.mul_le_mul_of_nonneg_right hn20 (by have := u64_pos; grind : 0 ≤ 5 * u64)
        have := card_u64_small; have := u64_pos; grind
      have h2 := Rat.mul_le_mul_of_nonneg_right h1
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt eta64_pos))
      have hlin : 5 * u64 * ((n : Rat) * ((5 / 4) * ratSq Rg.M_r + (p : Rat) * eta64)) =
          (25 / 4) * (n : Rat) * u64 * ratSq Rg.M_r + (5 * (n : Rat) * u64) * ((p : Rat) *
            eta64) := by
        grind
      have hnn := Rat.mul_nonneg (Rat.natCast_nonneg (a := n))
        (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (ratSq_nonneg Rg.M_r))
      grind
    unfold puFitRowAct puFitAddStep; dsimp only [mr, r2m, dra] at h2mrDra hdraSq h4r2' h5nr2' ⊢
    have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (ratSq_nonneg Rg.M_r)
    have :=
      Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
        (ratSq_nonneg Rg.M_r))
    have :=
      Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
        (ratSq_nonneg Rg.M_r))
    have :=
      Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.mul_nonneg Rg.M_r_nonneg (Rat.le_of_lt
        eta64_pos))
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt eta64_pos)
    have := Rat.mul_nonneg Rg.M_r_nonneg (Rat.le_of_lt eta64_pos); have := eta64_pos; grind
  have hBwErr_le_Ep : bwenHi - ((1 / 2) * fitEx + penEx) ≤ Rg.E_primal_hi := by
    have h1 : (n : Rat) * (puFitRowAct K Rg.M_X Rg.M_y Rg.M_β +
        puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β) ≤
        60 * ((n : Rat) + (p : Rat) + 1) * u64 * Rg.M_fit +
        60 * ((n : Rat) * (p : Rat) + (n : Rat) + 1) * (Rg.M_r + 1) * eta64 := by
      have hmulN := Rat.mul_le_mul_of_nonneg_left hrow (Rat.natCast_nonneg (a := n))
      have :=
        Rat.mul_nonneg (by have := Rg.M_r_nonneg; grind : 0 ≤ Rg.M_r + 1) (Rat.le_of_lt eta64_pos)
      unfold BwenBoxRegime.M_fit; grind
    have hHalfE : halfFit - (1 / 2) * fitEx ≤ 64 * ((n : Rat) + (p : Rat) + 1) * u64 * Rg.M_fit +
        64 * ((n : Rat) * (p : Rat) + (n : Rat) + 1) * (Rg.M_r + 1) * eta64 := by
      have hnp0 : 0 ≤ (n : Rat) * (p : Rat) + (n : Rat) + 1 := by
        have := Rat.natCast_nonneg (a := n); have := Rat.natCast_nonneg (a := p)
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := p)); grind
      have hfitLe1 : fitHi ≤ 2 * Rg.M_fit +
          100 * ((n : Rat) * (p : Rat) + (n : Rat) + 1) * (Rg.M_r + 1) * eta64 := by
        have hsq := rat_sq_le_sq_of_abs_le (a := mr) (b := Rg.M_r)
          (by rw [rat_abs_eq, ite_eq_left hMrNN, rat_abs_eq,
            ite_eq_left Rg.M_r_nonneg]; exact hMrLe)
        have h1' : (n : Rat) * ratSq mr ≤ Rg.M_fit := by
          unfold BwenBoxRegime.M_fit
          exact Rat.mul_le_mul_of_nonneg_left hsq (Rat.natCast_nonneg (a := n))
        have h60u : 60 * ((n : Rat) + (p : Rat) + 1) * u64 ≤ 1 := by
          have := Rat.mul_le_mul_of_nonneg_right (show (n : Rat) + (p : Rat) + 1 ≤ 2000000 by grind)
            (by have := u64_pos; grind : 0 ≤ 60 * u64)
          have := card_u64_small; have := u64_pos; grind
        have h2' := Rat.mul_le_mul_of_nonneg_right h60u Rg.M_fit_nonneg
        have h3' := Rat.mul_nonneg hnp0
          (Rat.mul_nonneg (by have := Rg.M_r_nonneg; grind : 0 ≤ Rg.M_r +
            1) (Rat.le_of_lt eta64_pos))
        grind
      have h4u := Rat.mul_le_mul_of_nonneg_left hfitLe1 (by have := u64_pos; grind : 0 ≤ 2 * u64)
      have h2u : 200 * u64 ≤ 1 := by have := card_u64_small; have := u64_pos; grind
      have h2e := Rat.mul_le_mul_of_nonneg_right h2u (Rat.mul_nonneg hnp0
        (Rat.mul_nonneg (by have := Rg.M_r_nonneg; grind : 0 ≤ Rg.M_r +
          1) (Rat.le_of_lt eta64_pos)))
      have hnp1 : (1 : Rat) ≤ (n : Rat) * (p : Rat) + (n : Rat) + 1 := by
        have := Rat.natCast_nonneg (a := n)
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := p)); grind
      have h4e := Rat.mul_le_mul_of_nonneg_right hnp1
        (Rat.mul_nonneg (by have := Rg.M_r_nonneg; grind : 0 ≤ Rg.M_r + 1) (Rat.le_of_lt eta64_pos))
      have hn1' : (1 : Rat) ≤ (n : Rat) + (p : Rat) + 1 := by
        have := Rat.natCast_nonneg (a := n); have := Rat.natCast_nonneg (a := p); grind
      have h4m :=
        Rat.mul_le_mul_of_nonneg_right hn1' (Rat.mul_nonneg (Rat.le_of_lt u64_pos) Rg.M_fit_nonneg)
      have hnpE := Rat.mul_nonneg hnp0
        (Rat.mul_nonneg (by have := Rg.M_r_nonneg; grind : 0 ≤ Rg.M_r + 1) (Rat.le_of_lt eta64_pos))
      have hnpAdd0 : 0 ≤ (n : Rat) + (p : Rat) + 1 := by
        have := Rat.natCast_nonneg (a := n); have := Rat.natCast_nonneg (a := p); grind
      have hnpU := Rat.mul_nonneg hnpAdd0
        (Rat.mul_nonneg (Rat.le_of_lt u64_pos) Rg.M_fit_nonneg)
      have := Rat.mul_nonneg Rg.M_r_nonneg (Rat.le_of_lt eta64_pos); have := eta64_pos; grind
    have hPenE : penHi - penEx ≤ 30 * ((p : Rat) + 1) * u64 * Rg.M_reg +
        30 * (p : Rat) * (Rg.M_ρ + 1) * eta64 := by
      have h1' : (K : Rat) * puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ =
          (24 + 5 * (K : Rat)) * u64 * ((K : Rat) * m0) + (K : Rat) * (24 + 3 * Rg.M_ρ) * eta64 :=
            by
        unfold puPenStep; dsimp only [m0]; grind
      have h2a : 0 ≤ (24 + 5 * (K : Rat)) * u64 :=
        Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := K); grind) (Rat.le_of_lt u64_pos)
      have h2b : (24 + 5 * (K : Rat)) * u64 ≤ 30 * ((p : Rat) + 1) * u64 := by
        have := Rat.mul_le_mul_of_nonneg_right hKLeP (Rat.le_of_lt u64_pos)
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt u64_pos)
        have := u64_pos; grind
      have h2 :=
        rat_mul_le_mul h2a (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) hm0NN) h2b hKm0_reg
      have h3 := Rat.mul_le_mul_of_nonneg_right hKLeP
        (Rat.mul_nonneg (by have := Rg.hMρ; grind : 0 ≤ 24 + 3 * Rg.M_ρ) (Rat.le_of_lt eta64_pos))
      have :=
        Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.mul_nonneg Rg.hMρ (Rat.le_of_lt
          eta64_pos))
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt eta64_pos); grind
    have hSumE : (halfFit - (1 / 2) * fitEx) + (penHi - penEx) ≤
        100 * ((n : Rat) + (p : Rat) + 1) * u64 * (Rg.M_fit + Rg.M_reg) +
        100 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (Rg.M_r + Rg.M_ρ + 1) *
          eta64 := by
      have :=
        Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
          Rg.M_reg_nonneg)
      have :=
        Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
          Rg.M_reg_nonneg)
      have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) Rg.M_reg_nonneg
      have :=
        Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
          Rg.M_fit_nonneg)
      have :=
        Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
          Rg.M_fit_nonneg)
      have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) Rg.M_fit_nonneg
      have :=
        Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.mul_nonneg Rg.M_r_nonneg (Rat.le_of_lt
          eta64_pos))
      have :=
        Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.mul_nonneg Rg.M_r_nonneg (Rat.le_of_lt
          eta64_pos))
      have :=
        Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.mul_nonneg (Rat.natCast_nonneg (a := p))
        (Rat.mul_nonneg Rg.M_r_nonneg (Rat.le_of_lt eta64_pos)))
      have :=
        Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.mul_nonneg Rg.hMρ (Rat.le_of_lt
          eta64_pos))
      have :=
        Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.mul_nonneg Rg.hMρ (Rat.le_of_lt
          eta64_pos))
      have :=
        Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.mul_nonneg (Rat.natCast_nonneg (a := p))
        (Rat.mul_nonneg Rg.hMρ (Rat.le_of_lt eta64_pos)))
      have :=
        Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.mul_nonneg (Rat.natCast_nonneg (a := p))
          (Rat.le_of_lt eta64_pos))
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos)
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt eta64_pos)
      have := Rat.mul_nonneg Rg.M_r_nonneg (Rat.le_of_lt eta64_pos)
      have := Rat.mul_nonneg Rg.hMρ (Rat.le_of_lt eta64_pos); have := eta64_pos; grind
    have hnp0p : 0 ≤ (n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1 := by
      have := Rat.natCast_nonneg (a := n); have := Rat.natCast_nonneg (a := p)
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := p)); grind
    have hE1 := Rat.mul_nonneg hnp0p
      (Rat.mul_nonneg (by have := Rg.M_r_nonneg; have := Rg.hMρ; grind : 0 ≤ Rg.M_r + Rg.M_ρ + 1)
        (Rat.le_of_lt eta64_pos))
    have hnpAdd0' : 0 ≤ (n : Rat) + (p : Rat) + 1 := by
      have := Rat.natCast_nonneg (a := n); have := Rat.natCast_nonneg (a := p); grind
    have hU1 := Rat.mul_nonneg hnpAdd0'
      (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
        (by have := Rg.M_fit_nonneg; have := Rg.M_reg_nonneg; grind : 0 ≤ Rg.M_fit + Rg.M_reg))
    by_cases hp0 : penHi = 0
    · rw [hBwZ hp0]; unfold BwenBoxRegime.E_primal_hi; grind
    · have h2 := (hBwNZ hp0).2; rw [rat_abs_eq, ite_eq_left (by grind)] at h2
      have hExFit : (1 / 2) * fitEx + penEx ≤ Rg.M_fit + Rg.M_reg := by
        have hsq := rat_sq_le_sq_of_abs_le (a := mr) (b := Rg.M_r)
          (by rw [rat_abs_eq, ite_eq_left hMrNN, rat_abs_eq,
            ite_eq_left Rg.M_r_nonneg]; exact hMrLe)
        have h1' := Rat.mul_le_mul_of_nonneg_left hsq (Rat.natCast_nonneg (a := n))
        unfold BwenBoxRegime.M_fit; grind
      have h100u : 100 * ((n : Rat) + (p : Rat) + 1) * u64 ≤ 1 := by
        have := Rat.mul_le_mul_of_nonneg_right (show (n : Rat) + (p : Rat) + 1 ≤ 2000000 by grind)
          (by have := u64_pos; grind : 0 ≤ 100 * u64)
        have := card_u64_small; have := u64_pos; grind
      have h4u := Rat.mul_le_mul_of_nonneg_left (show halfFit + penHi ≤ 2 * (Rg.M_fit + Rg.M_reg) +
          100 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (Rg.M_r + Rg.M_ρ + 1) *
            eta64 by
        have := Rat.mul_le_mul_of_nonneg_right h100u
          (by have := Rg.M_fit_nonneg; have := Rg.M_reg_nonneg; grind : 0 ≤ Rg.M_fit + Rg.M_reg)
        grind) (by have := u64_pos; grind : 0 ≤ 4 * u64)
      have h400u : 400 * u64 ≤ 1 := by have := card_u64_small; have := u64_pos; grind
      have hE2 := Rat.mul_le_mul_of_nonneg_right h400u hE1
      have hnp1 : (1 : Rat) ≤ (n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1 := by
        have := Rat.natCast_nonneg (a := n); have := Rat.natCast_nonneg (a := p)
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := p)); grind
      have hnp2 : (1 : Rat) ≤ (n : Rat) + (p : Rat) + 1 := by
        have := Rat.natCast_nonneg (a := n); have := Rat.natCast_nonneg (a := p); grind
      have h1' := Rat.mul_le_mul_of_nonneg_right hnp2 (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
          (by have := Rg.M_fit_nonneg; have := Rg.M_reg_nonneg; grind : 0 ≤ Rg.M_fit + Rg.M_reg))
      have hE3 := Rat.mul_le_mul_of_nonneg_right hnp1
        (Rat.mul_nonneg (by have := Rg.M_r_nonneg; have := Rg.hMρ; grind : 0 ≤ Rg.M_r + Rg.M_ρ + 1)
          (Rat.le_of_lt eta64_pos))
      have hE4 :=
        Rat.mul_nonneg (by have := Rg.M_r_nonneg; have := Rg.hMρ; grind : 0 ≤ Rg.M_r + Rg.M_ρ)
        (Rat.le_of_lt eta64_pos)
      unfold BwenBoxRegime.E_primal_hi; grind
  have hL0Err_le : l0Hi - l0Ex ≤ (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) := by
    have hm1 := Rat.mul_le_mul_of_nonneg_right hKLeP hMl0NN
    have hm2 := Rat.mul_le_mul_of_nonneg_left hm1 (by have := u64_pos; grind : 0 ≤ 5 * u64)
    have hpNN :=
      Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) hMl0NN)
    have he := eta64_pos
    have hStepNN : 0 ≤ puL0Step K M_lam0 := by
      unfold puL0Step
      have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 5 * u64)
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) hMl0NN); grind
    have hStepLe : puL0Step K M_lam0 ≤ 8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64 := by
      unfold puL0Step; grind
    have hm3 := rat_mul_le_mul (Rat.natCast_nonneg (a := K)) hStepNN hKLeP hStepLe
    grind
  have hExCard : (1 / 2) * fitEx + penEx + l0Ex ≤ Rg.M_fit + Rg.M_reg + (p : Rat) * M_lam0 := by
    have hsq := rat_sq_le_sq_of_abs_le (a := mr) (b := Rg.M_r)
      (by rw [rat_abs_eq, ite_eq_left hMrNN, rat_abs_eq, ite_eq_left Rg.M_r_nonneg]; exact hMrLe)
    have h1 := Rat.mul_le_mul_of_nonneg_left hsq (Rat.natCast_nonneg (a := n))
    have h2 := Rat.mul_le_mul_of_nonneg_right hKLeP hMl0NN
    unfold BwenBoxRegime.M_fit; grind
  unfold l0CardPrimalFpErr
  have hMtotC_nn : 0 ≤ Rg.M_fit + Rg.M_reg + Rg.E_primal_hi + (p : Rat) * M_lam0 +
      (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) := by
    have := Rg.M_fit_nonneg; have := Rg.M_reg_nonneg; have := Rg.E_primal_hi_nonneg
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) hMl0NN
    have h8e : 0 ≤ 8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64 := by
      have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 8 * u64)
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) hMl0NN)
      have := eta64_pos; grind
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) h8e
    grind
  by_cases hl0 : l0Hi = 0
  · rw [hPZ hl0]
    have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64) hMtotC_nn
    have := eta64_pos; grind
  · have h2 := (hPNZ hl0).2; rw [rat_abs_eq, ite_eq_left (by
      by_cases hp0 : penHi = 0
      · rw [hBwZ hp0]; grind
      · have := (hBwNZ hp0).1; grind)] at h2
    have hblC : bwenHi + l0Hi ≤ Rg.M_fit + Rg.M_reg + Rg.E_primal_hi + (p : Rat) * M_lam0 +
        (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) := by grind
    have := Rat.mul_le_mul_of_nonneg_left hblC (by have := u64_pos; grind : 0 ≤ 4 * u64); grind

theorem pu_final_combine_math {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hnPos : 1 ≤ n) (hnMax : n ≤ bwenMaxDim) (hpMax : p ≤ l0CardMaxP) (hKp : K ≤ p)
    {M_lam0 : Rat} (hMl0NN : 0 ≤ M_lam0) (hMl0200 : M_lam0 ≤ pow2Z 200)
    {fitEx penEx l0Ex fitHi halfFit penHi l0Hi bwenHi pHi : Rat}
    (hfitExNN : 0 ≤ fitEx)
    (hfitExUb : fitEx ≤ (n : Rat) * ratSq (l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β))
    (hpenExNN : 0 ≤ penEx) (hpenExUb : penEx ≤ (K : Rat) * puPen0 Rg.M_β Rg.M_lam Rg.M_ρ)
    (hl0ExNN : 0 ≤ l0Ex) (hl0ExUb : l0Ex ≤ (K : Rat) * M_lam0)
    (hfitLo : fitEx ≤ fitHi)
    (hfitHi : fitHi ≤ fitEx + (n : Rat) * (puFitRowAct K Rg.M_X Rg.M_y Rg.M_β +
      puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β))
    (hpenLo : penEx ≤ penHi) (hpenHi : penHi ≤ penEx + (K : Rat) *
      puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ)
    (hl0Lo : l0Ex ≤ l0Hi) (hl0Hi : l0Hi ≤ l0Ex + (K : Rat) * puL0Step K M_lam0)
    (hpenNZ : penHi ≠ 0 → 1 ≤ K) :
    ((1 / 2) * fitHi).abs ≤ pow2Z 950 ∧
    ((1 / 2) * fitHi ≤ halfFit →
      halfFit ≤ (1 / 2) * fitHi + 4 * u64 * ((1 / 2) * fitHi).abs + 4 * eta64 →
      (penHi ≠ 0 → (halfFit + penHi).abs ≤ pow2Z 950) ∧
      ((penHi ≠ 0 → halfFit + penHi ≤ bwenHi ∧
          bwenHi ≤ halfFit + penHi + 4 * u64 * (halfFit + penHi).abs + 4 * eta64) →
        (penHi = 0 → bwenHi = halfFit) →
        (l0Hi ≠ 0 → (bwenHi + l0Hi).abs ≤ pow2Z 950) ∧
        ((l0Hi ≠ 0 → bwenHi + l0Hi ≤ pHi ∧
            pHi ≤ bwenHi + l0Hi + 4 * u64 * (bwenHi + l0Hi).abs + 4 * eta64) →
          (l0Hi = 0 → pHi = bwenHi) →
          (1 / 2) * fitEx + penEx + l0Ex ≤ pHi ∧ pHi ≤ pow2Z 890 ∧
          pHi ≤ (1 / 2) * fitEx + penEx + l0Ex +
            l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 ∧
          pHi ≤ (1 / 2) * fitEx + penEx + l0Ex + l0CardPrimalFpErr Rg M_lam0))) := by
  let mr := l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β
  let dr := (K : Rat) * (20 * u64 * mr + 20 * eta64)
  let dra := (K : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β
  let r2m := puR2Max K Rg.M_X Rg.M_y Rg.M_β
  let m0 := puPen0 Rg.M_β Rg.M_lam Rg.M_ρ
  let m1 := Rg.M_lam * Rg.M_β + (1 / 2) * Rg.M_ρ * ratSq Rg.M_β + M_lam0
  let fitRowErr := 2 * mr * dr + ratSq dr + 4 * u64 * r2m + 4 * eta64
  let fitSumErr := (n : Rat) * fitRowErr + (n : Rat) * (8 * u64 * ((n : Rat) * r2m) + 8 * eta64)
  let M_fit := (n : Rat) * r2m + fitSumErr
  let halfFitErr := (1 / 2) * fitSumErr + 4 * u64 * ((1 / 2) * M_fit) + 4 * eta64
  let penSumErr := (K : Rat) * (32 * u64 * m1 + (32 + 4 * Rg.M_ρ) * eta64 +
    16 * u64 * ((K : Rat) * m1) + 16 * eta64)
  let M_tot := (1 / 2) * M_fit + (K : Rat) * m1 + halfFitErr + penSumErr
  have hMrNN := pu_mrK_nonneg K Rg.hMX Rg.hMy Rg.hMβ
  have hr2mNN : 0 ≤ r2m := ratSq_nonneg _
  have hr2m832 : r2m ≤ pow2Z 832 := pu_r2Max_le_pow832 Rg hpMax hKp
  have ⟨hm0NN, hm0_602, _⟩ := pu_pen0_bounds Rg
  have hρ200 : Rg.M_ρ ≤ pow2Z 200 := Rg.hNoOverflow.2.2.2.2.1
  have hm1Eq : m1 = m0 + M_lam0 := by dsimp only [m1, m0]; unfold puPen0; rfl
  have hn1 : (1 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hnPos
  have hn20N : n ≤ 1048576 := by unfold bwenMaxDim at hnMax; omega
  have hn20 : (n : Rat) ≤ 1048576 := Rat.natCast_le_natCast.mpr hn20N
  have hK16N : K ≤ 16384 := by unfold l0CardMaxP at hpMax; omega
  have hK16 : (K : Rat) ≤ 16384 := Rat.natCast_le_natCast.mpr hK16N
  have hsmallU : 100 * u64 ≤ 1 / 16 := by have := card_u64_small; have := u64_pos; grind
  have h5nu : 4 * u64 + 5 * (n : Rat) * u64 ≤ 1 / 4 := by
    have := Rat.mul_le_mul_of_nonneg_right hn20 (by have := u64_pos; grind : 0 ≤ 5 * u64)
    have := card_u64_small; have := u64_pos; grind
  have hdr2 : dr = 2 * dra := by dsimp only [dr, dra]; unfold puDeltaRStep; grind
  have hdNN : 0 ≤ dra := Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (by
    unfold puDeltaRStep; have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 10 * u64) hMrNN
    have := eta64_pos; grind)
  have hMrSqR2 : ratSq mr + 2 * mr * dra + ratSq dra ≤ r2m := by
    have h1 : ratSq mr + 2 * mr * dra + ratSq dra = ratSq (mr + dra) := by unfold ratSq; grind
    rw [h1]; dsimp only [r2m]; unfold puR2Max
    refine rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_eq (mr + dra), ite_eq_left (by grind), rat_abs_eq, ite_eq_left (by grind)]
    dsimp only [dra, mr]; unfold puDeltaRStep; grind
  have hRowLe : puFitRowAct K Rg.M_X Rg.M_y Rg.M_β ≤ fitRowErr := by
    unfold puFitRowAct; dsimp only [fitRowErr]; rw [hdr2]
    have := Rat.mul_nonneg hMrNN hdNN; have := ratSq_nonneg dra
    have hsq2 : ratSq (2 * dra) = 4 * ratSq dra := by unfold ratSq; grind
    rw [hsq2]; grind
  have hAddLe : puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β ≤ 8 * u64 * ((n : Rat) * r2m) + 8 * eta64 :=
    by
    unfold puFitAddStep
    have :=
      Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hr2mNN)
    have := eta64_pos; grind
  have hFitLeMFit : fitHi ≤ M_fit := by
    have h3 : ratSq mr ≤ r2m := by
      have := Rat.mul_nonneg hMrNN hdNN; have := ratSq_nonneg dra; grind
    have hm1 := Rat.mul_le_mul_of_nonneg_left h3 (Rat.natCast_nonneg (a := n))
    have hm2 := Rat.mul_le_mul_of_nonneg_left (show puFitRowAct K Rg.M_X Rg.M_y Rg.M_β +
        puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β ≤
        fitRowErr + (8 * u64 * ((n : Rat) * r2m) + 8 * eta64) by
          grind) (Rat.natCast_nonneg (a := n))
    dsimp only [M_fit, fitSumErr]; grind
  have hnr852 : (n : Rat) * r2m ≤ pow2Z 852 := by
    have h20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by rw [pow2Z_ofNat_eq 20]; exact hn20
    have hm := rat_mul_le_mul (Rat.natCast_nonneg (a := n)) hr2mNN h20 hr2m832
    rw [← pow2Z_add] at hm; exact hm
  have h9ne : 9 * (n : Rat) * eta64 ≤ 1 := by
    have h' := card_eta64_small (9 * n) (by omega); rw [Rat.natCast_mul] at h'; grind
  have hFit854 : fitHi ≤ (5 / 4) * ((n : Rat) * r2m) + 9 * (n : Rat) * eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_left hMrSqR2 (Rat.natCast_nonneg (a := n))
    have h1 :=
      Rat.mul_le_mul_of_nonneg_right h5nu (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hr2mNN)
    unfold puFitRowAct puFitAddStep at hfitHi; dsimp only [mr, r2m, dra] at hm hfitExUb ⊢; grind
  have hHalfFitAbs : ((1 / 2) * fitHi).abs = (1 / 2) * fitHi := by
    rw [rat_abs_eq, ite_eq_left (by grind)]
  have hHalfFit950 : ((1 / 2) * fitHi).abs ≤ pow2Z 950 := by
    rw [hHalfFitAbs]
    have h1l := pow2Z_one_le (k := 852) (by omega)
    have h854 := pow2Z_mul4_le (x := pow2Z 852) (k := 852) (c := 950) Rat.le_refl (by omega)
    have hp := pow2Z_pos 852; grind
  have hPenUb852 : penHi ≤ (5 / 4) * ((K : Rat) * m0) + (K : Rat) * ((24 + 3 * Rg.M_ρ) * eta64) :=
    by
    have h1 := Rat.mul_le_mul_of_nonneg_right (show 24 * u64 ≤ 1 / 8 by grind) hm0NN
    have hku : 5 * (K : Rat) * u64 ≤ 1 / 8 := by
      have := Rat.mul_le_mul_of_nonneg_right hK16 (by have := u64_pos; grind : 0 ≤ 5 * u64)
      have := card_u64_small; grind
    have h2 := Rat.mul_le_mul_of_nonneg_right hku hm0NN
    have hm := Rat.mul_le_mul_of_nonneg_left (show 24 * u64 * m0 + 5 * u64 * ((K : Rat) * m0) ≤
        (1 / 4) * m0 by grind) (Rat.natCast_nonneg (a := K))
    unfold puPenStep at hpenHi; dsimp only [m0] at hpenExUb hpenHi ⊢; grind
  have hL0Ub852 : l0Hi ≤ (5 / 4) * ((K : Rat) * M_lam0) + 5 * (K : Rat) * eta64 := by
    have hku : 5 * (K : Rat) * u64 ≤ 1 / 4 := by
      have := Rat.mul_le_mul_of_nonneg_right hK16 (by have := u64_pos; grind : 0 ≤ 5 * u64)
      have := card_u64_small; grind
    have hm :=
      Rat.mul_le_mul_of_nonneg_right hku (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) hMl0NN)
    unfold puL0Step at hl0Hi; grind
  have hKm0_616 : (K : Rat) * m0 ≤ pow2Z 616 := by
    have h14 : (K : Rat) ≤ pow2Z ((14 : Nat) : Int) := by rw [pow2Z_ofNat_eq 14]; exact hK16
    have hm := rat_mul_le_mul (Rat.natCast_nonneg (a := K)) hm0NN h14 hm0_602
    rw [← pow2Z_add] at hm; exact hm
  have hKl0_214 : (K : Rat) * M_lam0 ≤ pow2Z 214 := by
    have h14 : (K : Rat) ≤ pow2Z ((14 : Nat) : Int) := by rw [pow2Z_ofNat_eq 14]; exact hK16
    have hm := rat_mul_le_mul (Rat.natCast_nonneg (a := K)) hMl0NN h14 hMl0200
    rw [← pow2Z_add] at hm; exact hm
  have hMrE_le : Rg.M_ρ * eta64 ≤ 1 := by
    have h1 := rat_mul_le_mul Rg.hMρ (Rat.le_of_lt eta64_pos) hρ200 card_eta64_le_neg1000
    rw [← pow2Z_add] at h1
    exact Rat.le_trans h1 (by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega))
  have hPenSmallE : (K : Rat) * ((24 + 3 * Rg.M_ρ) * eta64) ≤ 100000 := by
    have hm1 :=
      Rat.mul_le_mul_of_nonneg_right (show (K : Rat) * 24 ≤
        400000 by grind) (Rat.le_of_lt eta64_pos)
    have hm2 := Rat.mul_le_mul_of_nonneg_right (show (K : Rat) * 3 ≤ 50000 by grind)
      (Rat.mul_nonneg Rg.hMρ (Rat.le_of_lt eta64_pos))
    have h400 := card_eta64_small 400000 (by omega); grind
  have hL0SmallE : 5 * (K : Rat) * eta64 ≤ 1 := by
    have h' := card_eta64_small (5 * K) (by omega); rw [Rat.natCast_mul] at h'; grind
  refine ⟨hHalfFit950, fun hHF1 hHF2 => ?_⟩
  rw [hHalfFitAbs] at hHF2
  have hHF_ub : halfFit ≤ (3 / 4) * ((n : Rat) * r2m) + 10 * (n : Rat) * eta64 := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hFit854 (by have := u64_pos; grind : 0 ≤ 2 * u64)
    have h2 := Rat.mul_le_mul_of_nonneg_right (show (5 / 2) * u64 ≤ 1 / 8 by grind)
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hr2mNN)
    have h3 : 18 * (n : Rat) * u64 ≤ 1 := by
      have := Rat.mul_le_mul_of_nonneg_right hn20 (by have := u64_pos; grind : 0 ≤ 18 * u64)
      have := card_u64_small; have := u64_pos; grind
    have h4 := Rat.mul_le_mul_of_nonneg_right h3 (Rat.le_of_lt eta64_pos)
    have h5 := Rat.mul_le_mul_of_nonneg_right hn1 (by have := eta64_pos; grind : 0 ≤ 5 * eta64)
    have hne := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos)
    grind
  have hHF_err : halfFit - (1 / 2) * fitEx ≤ (1 / 2) * (n : Rat) *
      (puFitRowAct K Rg.M_X Rg.M_y Rg.M_β + puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β) +
      4 * u64 * ((1 / 2) * M_fit) + 4 * eta64 := by
    have := Rat.mul_le_mul_of_nonneg_left hFitLeMFit (by have := u64_pos; grind : 0 ≤ 2 * u64)
    grind
  have hHF_le_err : halfFit - (1 / 2) * fitEx ≤ halfFitErr := by
    have hm := Rat.mul_le_mul_of_nonneg_left (show puFitRowAct K Rg.M_X Rg.M_y Rg.M_β +
        puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β ≤
        fitRowErr + (8 * u64 * ((n : Rat) * r2m) + 8 * eta64) by grind)
      (by have := Rat.natCast_nonneg (a := n); grind : 0 ≤ (1 / 2) * (n : Rat))
    dsimp only [halfFitErr, fitSumErr]; grind
  have h100k_852 : (100000 : Rat) ≤ pow2Z 852 := by
    have : (100000 : Rat) ≤ pow2Z ((17 : Nat) : Int) := by rw [pow2Z_ofNat_eq 17]; decide
    exact Rat.le_trans this (pow2Z_le_of_le (by omega))
  have hPenPlusHF_950 : (halfFit + penHi).abs ≤ pow2Z 950 := by
    rw [rat_abs_eq, ite_eq_left (by grind)]
    have h616 : pow2Z 616 ≤ pow2Z 852 := pow2Z_le_of_le (by omega)
    have h856 := pow2Z_mul4_le (x := pow2Z 852) (k := 852) (c := 950) Rat.le_refl (by omega)
    have h10ne : 10 * (n : Rat) * eta64 ≤ 2 := by have := eta64_pos; grind
    have hp := pow2Z_pos 852; grind
  refine ⟨fun _ => hPenPlusHF_950, fun hBwNZ hBwZ => ?_⟩
  have hBwGe : (1 / 2) * fitEx + penEx ≤ bwenHi := by
    by_cases hp0 : penHi = 0
    · rw [hBwZ hp0]; grind
    · have := (hBwNZ hp0).1; grind
  have h4e852 : 4 * eta64 ≤ (1 / 4) * pow2Z 852 := by
    have := card_eta64_small 4 (by omega); have := pow2Z_one_le (k := 852) (by omega); grind
  have hBwUb860 : bwenHi ≤ 4 * pow2Z 852 := by
    have h616 : pow2Z 616 ≤ pow2Z 852 := pow2Z_le_of_le (by omega)
    have h10ne : 10 * (n : Rat) * eta64 ≤ 2 := by have := eta64_pos; grind
    have h100k2 : (100002 : Rat) ≤ pow2Z 852 := by
      have : (100002 : Rat) ≤ pow2Z ((17 : Nat) : Int) := by rw [pow2Z_ofNat_eq 17]; decide
      exact Rat.le_trans this (pow2Z_le_of_le (by omega))
    have hhpUb : halfFit + penHi ≤ 3 * pow2Z 852 := by have hp := pow2Z_pos 852; grind
    by_cases hp0 : penHi = 0
    · rw [hBwZ hp0]; have hp := pow2Z_pos 852; grind
    · have h2 := (hBwNZ hp0).2; rw [rat_abs_eq, ite_eq_left (by grind)] at h2
      have h4u := Rat.mul_le_mul_of_nonneg_right (show 4 * u64 ≤ 1 / 4 by grind)
        (show 0 ≤ halfFit + penHi by grind)
      have hp := pow2Z_pos 852; grind
  have hBwPlusL0_950 : (bwenHi + l0Hi).abs ≤ pow2Z 950 := by
    rw [rat_abs_eq, ite_eq_left (by grind)]
    have h214 : pow2Z 214 ≤ pow2Z 852 := pow2Z_le_of_le (by omega)
    have h1le := pow2Z_one_le (k := 852) (by omega)
    have h856 : 16 * pow2Z 852 ≤ pow2Z 950 := by
      have h1 := pow2Z_mul4_le (x := pow2Z 852) (k := 852) (c := 854) Rat.le_refl (by omega)
      have h2 := pow2Z_mul4_le (x := 4 * pow2Z 852) (k := 854) (c := 950) h1 (by omega); grind
    have hp := pow2Z_pos 852; grind
  refine ⟨fun _ => hBwPlusL0_950, fun hPNZ hPZ => ?_⟩
  have hPGe : (1 / 2) * fitEx + penEx + l0Ex ≤ pHi := by
    by_cases hl0 : l0Hi = 0
    · rw [hPZ hl0]; grind
    · have := (hPNZ hl0).1; grind
  have hP890 : pHi ≤ pow2Z 890 := by
    have h214 : pow2Z 214 ≤ pow2Z 852 := pow2Z_le_of_le (by omega)
    have h1le := pow2Z_one_le (k := 852) (by omega)
    have hblUb : bwenHi + l0Hi ≤ 7 * pow2Z 852 := by have hp := pow2Z_pos 852; grind
    have h856 : 16 * pow2Z 852 ≤ pow2Z 890 := by
      have h1 := pow2Z_mul4_le (x := pow2Z 852) (k := 852) (c := 854) Rat.le_refl (by omega)
      have h2 := pow2Z_mul4_le (x := 4 * pow2Z 852) (k := 854) (c := 890) h1 (by omega); grind
    by_cases hl0 : l0Hi = 0
    · rw [hPZ hl0]; have hp := pow2Z_pos 852; grind
    · have h2 := (hPNZ hl0).2; rw [rat_abs_eq, ite_eq_left (by grind)] at h2
      have h4u := Rat.mul_le_mul_of_nonneg_right (show 4 * u64 ≤ 1 by grind)
        (show 0 ≤ bwenHi + l0Hi by grind)
      have hp := pow2Z_pos 852; grind
  have hSlackBoth : penHi ≠ 0 →
      (bwenHi - (1 / 2) * fitEx - penEx) + (l0Hi - l0Ex) ≤ halfFitErr + penSumErr := by
    intro hpnz
    have hKge1 : 1 ≤ K := hpenNZ hpnz
    have hK1R : (1 : Rat) ≤ (K : Rat) := Rat.natCast_le_natCast.mpr hKge1
    have h2 := (hBwNZ hpnz).2; rw [rat_abs_eq, ite_eq_left (by grind)] at h2
    have hDrGe : 20 * u64 * mr + 20 * eta64 ≤ dr := by
      have hm := Rat.mul_le_mul_of_nonneg_right hK1R (by
        have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 20 * u64) hMrNN
        have := eta64_pos; grind : 0 ≤ 20 * u64 * mr + 20 * eta64)
      dsimp only [dr]; grind
    have hRowSlack : 5 * u64 * r2m ≤ fitRowErr - puFitRowAct K Rg.M_X Rg.M_y Rg.M_β := by
      have hdif : fitRowErr - puFitRowAct K Rg.M_X Rg.M_y Rg.M_β = mr * dr + (3 / 4) * ratSq dr :=
        by
        dsimp only [fitRowErr]; unfold puFitRowAct; rw [hdr2]
        have hsq2 : ratSq (2 * dra) = 4 * ratSq dra := by unfold ratSq; grind
        grind
      rw [hdif]
      have h1 : 5 * u64 * ratSq mr ≤ (1 / 4) * (mr * dr) := by
        have hm := Rat.mul_le_mul_of_nonneg_left hDrGe hMrNN
        have := Rat.mul_nonneg hMrNN (Rat.le_of_lt eta64_pos); unfold ratSq; grind
      have h2' : 10 * u64 * (mr * dr) ≤ (1 / 4) * (mr * dr) := by
        have := Rat.mul_le_mul_of_nonneg_right (show 10 * u64 ≤ 1 / 4 by grind)
          (Rat.mul_nonneg hMrNN (by grind : 0 ≤ dr)); grind
      have h3' : 5 * u64 * ratSq dr ≤ (3 / 4) * ratSq dr := by
        have := Rat.mul_le_mul_of_nonneg_right (show 5 * u64 ≤ 3 / 4 by grind) (ratSq_nonneg dr)
        grind
      have hr2E : r2m = ratSq mr + 2 * mr * dr + ratSq dr := by
        dsimp only [r2m]; unfold puR2Max; unfold ratSq; dsimp only [mr, dr]; grind
      have hlin : 5 * u64 * (ratSq mr + 2 * mr * dr + ratSq dr) =
          5 * u64 * ratSq mr + 10 * u64 * (mr * dr) + 5 * u64 * ratSq dr := by grind
      have hmrDrNN : 0 ≤ mr * dr := Rat.mul_nonneg hMrNN (by grind : 0 ≤ dr)
      rw [hr2E, hlin]; grind
    have hHFSlack : 4 * u64 * halfFit ≤ halfFitErr - (halfFit - (1 / 2) * fitEx) := by
      have h1 := Rat.mul_le_mul_of_nonneg_left hHF_ub (by have := u64_pos; grind : 0 ≤ 4 * u64)
      have h3 : 40 * (n : Rat) * u64 ≤ 1 := by
        have := Rat.mul_le_mul_of_nonneg_right hn20 (by have := u64_pos; grind : 0 ≤ 40 * u64)
        have := card_u64_small; have := u64_pos; grind
      have h4 := Rat.mul_le_mul_of_nonneg_right h3 (Rat.le_of_lt eta64_pos)
      have h5 : 5 * u64 * ((n : Rat) * r2m) ≤ (n : Rat) * (fitRowErr -
        puFitRowAct K Rg.M_X Rg.M_y Rg.M_β) := by
        have hm := Rat.mul_le_mul_of_nonneg_left hRowSlack (Rat.natCast_nonneg (a := n)); grind
      have h6 : (n : Rat) * ((8 * u64 * ((n : Rat) * r2m) + 8 * eta64) -
          puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β) =
          (n : Rat) * (3 * u64 * ((n : Rat) * r2m) + 3 * eta64) := by
        unfold puFitAddStep; dsimp only [r2m]; grind
      have h7 : 3 * u64 * ((n : Rat) * r2m) + 3 * eta64 ≤
          (n : Rat) * (3 * u64 * ((n : Rat) * r2m) + 3 * eta64) := by
        have := Rat.mul_le_mul_of_nonneg_right hn1 (by
          have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 3 * u64)
            (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hr2mNN); have := eta64_pos; grind :
          0 ≤ 3 * u64 * ((n : Rat) * r2m) + 3 * eta64)
        grind
      have hdif : fitSumErr - (n : Rat) * (puFitRowAct K Rg.M_X Rg.M_y Rg.M_β +
          puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β) =
          (n : Rat) * (fitRowErr - puFitRowAct K Rg.M_X Rg.M_y Rg.M_β) +
          (n : Rat) * ((8 * u64 * ((n : Rat) * r2m) + 8 * eta64) -
            puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β) := by dsimp only [fitSumErr]; grind
      have hnnU := Rat.mul_nonneg (Rat.le_of_lt u64_pos)
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hr2mNN)
      have he := eta64_pos
      dsimp only [halfFitErr] at hHF_err ⊢; grind
    have hPenSlack : 4 * u64 * penHi + 4 * eta64 ≤
        penSumErr - ((K : Rat) * puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ + (K : Rat) *
          puL0Step K M_lam0) := by
      have h4p : 4 * u64 * penHi ≤ 5 * u64 * ((K : Rat) * m0) + (1 / 2) * Rg.M_ρ * eta64 +
        eta64 := by
        have hm := Rat.mul_le_mul_of_nonneg_left hPenUb852 (by have := u64_pos; grind : 0 ≤ 4 * u64)
        have h1 : 96 * (K : Rat) * u64 ≤ 1 := by
          have := Rat.mul_le_mul_of_nonneg_right hK16 (by have := u64_pos; grind : 0 ≤ 96 * u64)
          have := card_u64_small; have := u64_pos; grind
        have h1' := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt eta64_pos)
        have h2' : 12 * (K : Rat) * u64 ≤ 1 / 2 := by
          have := Rat.mul_le_mul_of_nonneg_right hK16 (by have := u64_pos; grind : 0 ≤ 12 * u64)
          have := card_u64_small; have := u64_pos; grind
        have h2'' :=
          Rat.mul_le_mul_of_nonneg_right h2' (Rat.mul_nonneg Rg.hMρ (Rat.le_of_lt eta64_pos))
        grind
      have hstep : puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ + puL0Step K M_lam0 +
          (5 * u64 * ((K : Rat) * m0) + (5 + Rg.M_ρ) * eta64) ≤
          32 * u64 * m1 + (32 + 4 * Rg.M_ρ) * eta64 + 16 * u64 * ((K : Rat) * m1) + 16 * eta64 := by
        unfold puPenStep puL0Step; rw [hm1Eq]
        have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hm0NN
        have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMl0NN
        have :=
          Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) hm0NN)
        have :=
          Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg (Rat.natCast_nonneg (a := K))
            hMl0NN)
        have := Rat.mul_nonneg Rg.hMρ (Rat.le_of_lt eta64_pos); have := eta64_pos; grind
      have hmK := Rat.mul_le_mul_of_nonneg_left hstep (Rat.natCast_nonneg (a := K))
      have hge1 := Rat.mul_le_mul_of_nonneg_right hK1R (by
        have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 5 * u64)
          (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) hm0NN)
        have := Rat.mul_nonneg (by have := Rg.hMρ; grind : 0 ≤ 5 + Rg.M_ρ) (Rat.le_of_lt eta64_pos)
        grind : 0 ≤ 5 * u64 * ((K : Rat) * m0) + (5 + Rg.M_ρ) * eta64)
      have := Rat.mul_nonneg Rg.hMρ (Rat.le_of_lt eta64_pos); dsimp only [penSumErr]; grind
    grind
  have hErrK : pHi ≤ (1 / 2) * fitEx + penEx + l0Ex +
      l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 := by
    have hGoalEq : l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 =
        halfFitErr + penSumErr + 4 * u64 * M_tot + 4 * eta64 := by unfold l0LeafPrimalFpErrK; rfl
    rw [hGoalEq]
    have hMtotNN : 0 ≤ M_tot := by
      dsimp only [M_tot, halfFitErr, M_fit, fitSumErr, fitRowErr, penSumErr]
      have h1 : 0 ≤ fitRowErr := by
        dsimp only [fitRowErr]; have := Rat.mul_nonneg hMrNN (by grind : 0 ≤ dr)
        have := ratSq_nonneg dr
        have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64) hr2mNN
        have := eta64_pos; grind
      have h2 : 0 ≤ fitSumErr := by
        dsimp only [fitSumErr]
        have ha := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) h1
        have hb : 0 ≤ 8 * u64 * ((n : Rat) * r2m) + 8 * eta64 := by
          have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 8 * u64)
            (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hr2mNN)
          have := eta64_pos; grind
        have hc := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hb
        grind
      have h3 : 0 ≤ M_fit := by
        dsimp only [M_fit]; have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hr2mNN; grind
      have h4 : 0 ≤ halfFitErr := by
        dsimp only [halfFitErr]; have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64)
          (by grind : 0 ≤ (1 / 2) * M_fit); have := eta64_pos; grind
      have h5 : 0 ≤ penSumErr := by
        dsimp only [penSumErr]; refine Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) ?_
        have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 32 * u64) (by grind : 0 ≤ m1)
        have :=
          Rat.mul_nonneg (by have := Rg.hMρ; grind : 0 ≤ 32 + 4 * Rg.M_ρ) (Rat.le_of_lt eta64_pos)
        have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 16 * u64)
          (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (by grind : 0 ≤ m1))
        have := eta64_pos; grind
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (by grind : 0 ≤ m1); grind
    have hBwPlusL0_err : (bwenHi - (1 / 2) * fitEx - penEx) + (l0Hi - l0Ex) ≤
        halfFitErr + penSumErr := by
      by_cases hp0 : penHi = 0
      · rw [hBwZ hp0]
        have h1 : puL0Step K M_lam0 ≤ 32 * u64 * m1 + (32 + 4 * Rg.M_ρ) * eta64 +
            16 * u64 * ((K : Rat) * m1) + 16 * eta64 := by
          unfold puL0Step; rw [hm1Eq]
          have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hm0NN
          have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMl0NN
          have :=
            Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg (Rat.natCast_nonneg (a := K))
              hm0NN)
          have :=
            Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg (Rat.natCast_nonneg (a := K))
              hMl0NN)
          have := Rat.mul_nonneg Rg.hMρ (Rat.le_of_lt eta64_pos); have := eta64_pos; grind
        have hm := Rat.mul_le_mul_of_nonneg_left h1 (Rat.natCast_nonneg (a := K))
        dsimp only [penSumErr]; grind
      · exact hSlackBoth hp0
    have hBL_le_Mtot : bwenHi + l0Hi ≤ M_tot := by
      have h2 : penEx + l0Ex ≤ (K : Rat) * m1 := by rw [hm1Eq]; grind
      dsimp only [M_tot]; grind
    by_cases hl0 : l0Hi = 0
    · rw [hPZ hl0]
      have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64) hMtotNN
      have := eta64_pos; grind
    · have h2 := (hPNZ hl0).2; rw [rat_abs_eq, ite_eq_left (by grind)] at h2
      have := Rat.mul_le_mul_of_nonneg_left hBL_le_Mtot (by have := u64_pos; grind : 0 ≤ 4 * u64)
      grind
  exact ⟨hPGe, hP890, hErrK, pu_final_card_bound Rg hnMax hpMax hKp hMl0NN hfitExNN hfitExUb
    hpenExNN hpenExUb hl0ExNN hl0ExUb hfitLo hfitHi hHF1 hHF2 hpenLo hpenHi hl0Lo hl0Hi
    hBwNZ hBwZ hPNZ hPZ⟩

#assert_std3 pu_col_step_math
#assert_std3 pu_pen_coord_math
#assert_std3 pu_pen_acc_math
#assert_std3 pu_fit_step_math
#assert_std3 pu_final_combine_math

end
end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafPrimalKMath
