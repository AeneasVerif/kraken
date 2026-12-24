/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.RNEPortaFloat
public import Kraken.Float.ArchFloatCore
public import Kraken.Float.SpecEval
public import Kraken.Float.RNEPortaFloatLattice

@[expose] public section

/-!
# DriftBias: Cumulative Rounding Bias & Secular Drift Separation (`RNE` vs `RUP`/`RDN`/`RTZ`/`RNA`)

Formally separates `RNE` (`RNEPortaFloat` / `.rne`) from `.rup`, `.rdn`, `.rtz`, and `.rna`:
1. Sub-half-ULP (`δ = 2^(-(p+1))`): `.rup` over-drifts linearly (`rup_linear_drift`,
   `rup_linear_drift_error`), while `.rdn`/`.rtz` stagnate (`rdn_total_stagnation`,
   `rtz_total_stagnation`).
2. Zero-mean `(+h, -h)` (`h = 2^(-p)`): `RNE` has exact zero drift from `1.5`
   (`rne_alternating_halfUlp_zero_drift`, `rne_mode_alternating_halfUlp_zero_drift`) and stays
   bounded from `1.0` (`rne_from_one_bounded_halfUlp`), while `.rup`/`.rna` drift `+n · ulp(1)`
   (`rna_rup_halfUlp_linear_drift`, `rna_rup_halfUlp_linear_drift_from_one`) and `.rdn`/`.rtz`
   drift `-n · ulp(1)` (`rdn_rtz_halfUlp_linear_drift`).
-/

namespace DriftBias

open Float.Model
open NondetFloatCore (Bits WP Representable emax maxFinite)
open ArchFloatCore (Mode SignExact OverflowsToInf RoundsMode RoundsWithFlush realizeMode)
open SpecEval (magBits magVal maxFinMag infMag magBits_fields magBits_val magBits_neg
  magBits_of_fin magVal_nonneg magVal_mono magVal_strictMono magVal_maxFin rat_zpow_pos
  rat_zpow_mono rat_pow2_mul bias_pos two_pow_expBits two_pow_mantBits halfMaxUlp_pos
  representable_neg_iff roundsMode_iff_eq roundsWithFlush_iff_eq)
open RNEPortaFloatLattice (rounds_iff_eval)

local macro "B32" : term => `(Format.binary32)
local macro "mb" f:term:max : term => `(($f : Format).mantissaBitsWithoutImplicit)
local macro "M" f:term:max : term => `((2 : Nat) ^ ($f : Format).mantissaBitsWithoutImplicit)
local macro "hM" f:term:max : term => `((2 : Nat) ^ (($f : Format).mantissaBitsWithoutImplicit - 1))
local macro "magP" f:term:max k:term:max : term => `(magBits $f false $k)

/-! ## Section 1: Constants, Bit Patterns, & Iterated Accumulators -/

/-- One ULP in `[1, 2)`: `2^(-(p-1))`. -/
def ulpOne (f : Format) : Rat :=
  (2 : Rat) ^ (-(mb f : Int))

/-- Half-ULP in `[1, 2)`: `2^(-p)`. -/
def halfUlpOne (f : Format) : Rat :=
  (2 : Rat) ^ (-(f.mantissaBits : Int))

/-- Quarter-ULP in `[1, 2)`: `2^(-(p+1))`. -/
def quarterUlpOne (f : Format) : Rat :=
  (2 : Rat) ^ (-(f.mantissaBits : Int) - 1)

/-- Magnitude index of `1.0` in `SpecEval.magBits`. -/
def oneMag (f : Format) : Nat :=
  f.exponentBias * M f

/-- Exact `+1.0` bit pattern. -/
def oneBits (f : Format) : Bits f :=
  magP f (oneMag f)

/-- Exact `+1.5` bit pattern (even significand for `2 ≤ m`). -/
def threeHalvesBits (f : Format) : Bits f :=
  magP f (oneMag f + hM f)

/-- Exact normal `2^(-k)` bit pattern for `k < f.exponentBias`. -/
def pow2NegBits (f : Format) (k : Nat) : Bits f :=
  magP f ((f.exponentBias - k) * M f)

/-- Exact `h = 2^(-p)` bit pattern. -/
def halfUlpOneBits (f : Format) : Bits f :=
  pow2NegBits f f.mantissaBits

/-- Exact `δ = 2^(-(p+1))` bit pattern. -/
def quarterUlpOneBits (f : Format) : Bits f :=
  pow2NegBits f (f.mantissaBits + 1)

/-- Single IEEE 754 addition in rounding mode `rm` (gradual underflow, no FTZ). -/
def addMode (f : Format) (rm : Mode) (a b : Bits f) : WP (Bits f) :=
  realizeMode f rm false false (ArchFloatCore.Bits.defaultNaN f false) (a.val.add b.val)

/-- Sequential accumulator iterating `n` additions of `step` in mode `rm`. -/
def iterAdd (f : Format) (rm : Mode) (step : Bits f) : Nat → Bits f → WP (Bits f)
  | 0, s, Q => Q s
  | n + 1, s, Q => addMode f rm s step (iterAdd f rm step n · Q)

/-- Sequential accumulator iterating `n` zero-mean `(+h, -h)` cycles in mode `rm`. -/
def iterAltAdd (f : Format) (rm : Mode) (h : Bits f) : Nat → Bits f → WP (Bits f)
  | 0, s, Q => Q s
  | n + 1, s, Q => addMode f rm s h (addMode f rm · h.neg (iterAltAdd f rm h n · Q))

/-- Sequential accumulator iterating `n` zero-mean `(+h, -h)` cycles under `RNEPortaFloat`. -/
def iterAltAddRNE {f : Format} (h : Bits f) : Nat → Bits f → WP (Bits f)
  | 0, s, Q => Q s
  | n + 1, s, Q => RNEPortaFloat.add s h (RNEPortaFloat.add · h.neg (iterAltAddRNE h n · Q))

/-! ## Section 2: Binade `[1, 2)` Arithmetic & Grid Helpers -/

theorem ulpOne_pos (f : Format) : (0 : Rat) < ulpOne f :=
  rat_zpow_pos _

theorem two_mul_halfUlpOne (f : Format) : 2 * halfUlpOne f = ulpOne f := by
  unfold halfUlpOne ulpOne Format.mantissaBits
  rw [show (2 : Rat) * (2 : Rat) ^ (-((1 + mb f : Nat) : Int)) = (2 : Rat) ^ (1 : Int) * _ by
        rw [Rat.zpow_one],
      ← Rat.zpow_add (by decide)]
  congr 1
  omega

theorem four_mul_quarterUlpOne (f : Format) : 4 * quarterUlpOne f = ulpOne f := by
  unfold quarterUlpOne ulpOne Format.mantissaBits
  rw [show (4 : Rat) = (2 : Rat) ^ (2 : Int) by
        rw [show (2 : Int) = (2 : Nat) from rfl, Rat.zpow_natCast]
        decide,
      ← Rat.zpow_add (by decide)]
  congr 1
  omega

theorem two_lt_maxFinite (f : Format) : (2 : Rat) < maxFinite f := by
  unfold maxFinite emax
  have := bias_pos f
  have := two_pow_mantBits f
  have : 2 ≤ M f := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) f.hm
  have hmul := Rat.mul_lt_mul_of_pos_right
    (Rat.natCast_lt_natCast.mpr (by omega : M f < 2 ^ f.mantissaBits - 1))
    (rat_zpow_pos ((f.exponentBias : Int) - mb f))
  rw [rat_pow2_mul] at hmul
  have : (2 : Rat) ≤ (2 : Rat) ^ ((mb f : Int) + ((f.exponentBias : Int) - mb f)) :=
    (Rat.zpow_one 2).symm ▸ rat_zpow_mono (by omega)
  grind

theorem oneMag_add_le_maxFinMag (f : Format) {j : Nat} (hj : j ≤ M f) :
    oneMag f + j ≤ maxFinMag f := by
  unfold oneMag maxFinMag infMag
  have := bias_pos f
  have := two_pow_expBits f
  have := Nat.two_pow_pos (mb f)
  have hmul := Nat.mul_le_mul_right (M f) (by omega : f.exponentBias + 1 ≤ 2 ^ f.exponentBits - 2)
  have : (2 ^ f.exponentBits - 1) * M f = (2 ^ f.exponentBits - 2) * M f + M f := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

theorem magVal_oneMag_add (f : Format) {j : Nat} (hj : j ≤ M f) :
    magVal f (oneMag f + j) = 1 + (j : Rat) * ulpOne f := by
  unfold magVal oneMag ulpOne
  have := bias_pos f
  have hMp := Nat.two_pow_pos (mb f)
  by_cases hlt : j < M f
  · rw [Nat.mul_comm f.exponentBias, Nat.mul_add_div hMp, Nat.div_eq_of_lt hlt, Nat.add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    simp only [beq_eq_false_iff_ne.mpr (by omega : f.exponentBias ≠ 0),
      Bool.false_eq_true, ↓reduceIte]
    rw [show ((f.exponentBias : Int) - f.exponentBias - mb f) = -(mb f : Int) by omega,
        Rat.natCast_add, Rat.add_mul, rat_pow2_mul,
        show ((mb f : Int) + -(mb f : Int)) = 0 by omega, Rat.zpow_zero]
  · obtain rfl : j = M f := by omega
    rw [show f.exponentBias * M f + M f = (f.exponentBias + 1) * M f by
          rw [Nat.add_mul, Nat.one_mul],
        Nat.mul_div_cancel _ hMp, Nat.mul_mod_left]
    simp only [beq_eq_false_iff_ne.mpr (by omega : f.exponentBias + 1 ≠ 0),
      Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [rat_pow2_mul, rat_pow2_mul,
        show ((mb f : Int) + (((f.exponentBias + 1 : Nat) : Int) - f.exponentBias - mb f)) = 1 by
          omega,
        show ((mb f : Int) + -(mb f : Int)) = 0 by omega, Rat.zpow_one, Rat.zpow_zero]
    grind

theorem magVal_oneMag_sub_one (f : Format) (hb : 2 ≤ f.exponentBias) :
    magVal f (oneMag f - 1) = 1 - halfUlpOne f := by
  unfold magVal oneMag halfUlpOne Format.mantissaBits
  have hMp := Nat.two_pow_pos (mb f)
  have hd : f.exponentBias * M f - 1 = M f * (f.exponentBias - 1) + (M f - 1) := by
    have : f.exponentBias * M f = (f.exponentBias - 1) * M f + M f := by
      rw [← Nat.succ_mul]
      congr 1
      omega
    rw [Nat.mul_comm (M f)]
    omega
  rw [hd, Nat.mul_add_div hMp, Nat.div_eq_of_lt (by omega), Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  simp only [beq_eq_false_iff_ne.mpr (by omega : f.exponentBias - 1 ≠ 0),
    Bool.false_eq_true, ↓reduceIte]
  have hrat : ((M f + (M f - 1) + 1 : Nat) : Rat) = ((2 ^ (mb f + 1) : Nat) : Rat) :=
    congrArg Nat.cast (by rw [Nat.pow_succ]; omega)
  rw [Rat.natCast_add] at hrat
  let p := (2 : Rat) ^ (-((mb f + 1 : Nat) : Int))
  rw [show (((f.exponentBias - 1 : Nat) : Int) - f.exponentBias - mb f) =
        -((mb f + 1 : Nat) : Int) by omega,
      show ((M f + (M f - 1) : Nat) : Rat) * p =
        ((2 ^ (mb f + 1) : Nat) : Rat) * p - p by grind]
  dsimp only [p]
  rw [rat_pow2_mul,
      show (((mb f + 1 : Nat) : Int) + -((mb f + 1 : Nat) : Int)) = 0 by omega, Rat.zpow_zero]
  congr 2
  omega

private theorem halfM_spec (f : Format) :
    hM f * 2 = M f ∧ 1 ≤ hM f ∧ hM f < M f ∧
      (1 : Rat) + ((hM f : Nat) : Rat) * ulpOne f = 3 / 2 := by
  have := f.hm
  have hp : hM f * 2 = M f := by
    rw [← Nat.pow_succ]
    congr 1
    omega
  have h1 : 1 ≤ hM f := Nat.one_le_two_pow
  refine ⟨hp, h1, by omega, ?_⟩
  unfold ulpOne
  rw [rat_pow2_mul, show ((mb f - 1 : Nat) : Int) + -(mb f : Int) = -1 by omega,
      Rat.zpow_neg, Rat.zpow_one]
  grind

private theorem magVal_oneMag (f : Format) : magVal f (oneMag f) = 1 := by
  have h := magVal_oneMag_add f (j := 0) (Nat.zero_le _)
  simp at h
  grind

private theorem magVal_oneMag_succ (f : Format) {j : Nat} (hj : j < M f) :
    magVal f (oneMag f + j + 1) = magVal f (oneMag f + j) + ulpOne f := by
  rw [show oneMag f + j + 1 = oneMag f + (j + 1) by omega,
      magVal_oneMag_add f (by omega), magVal_oneMag_add f (by omega), Rat.natCast_add]
  grind

private theorem magBits_val_pos {f : Format} {k : Nat} (hk : k ≤ maxFinMag f) :
    (magP f k).val = .fin false (magVal f k) := by
  rw [magBits_val false hk]
  rfl

private theorem magBits_oneMag_val (f : Format) {j : Nat} (hj : j ≤ M f) :
    (magP f (oneMag f + j)).val = .fin false (magVal f (oneMag f + j)) :=
  magBits_val_pos (oneMag_add_le_maxFinMag f hj)

private theorem magBits_oneMag_fin (f : Format) {j : Nat} (hj : j ≤ M f) :
    (magP f (oneMag f + j)).val = .fin false (1 + (j : Rat) * ulpOne f) := by
  rw [magBits_oneMag_val f hj, magVal_oneMag_add f hj]

theorem oneBits_val (f : Format) : (oneBits f).val = .fin false 1 := by
  have h := magBits_oneMag_fin f (j := 0) (Nat.zero_le _)
  unfold oneBits
  simp at h
  rw [h, Rat.add_zero]

theorem threeHalvesBits_val (f : Format) : (threeHalvesBits f).val = .fin false (3 / 2) := by
  obtain ⟨_, _, hlt, h32⟩ := halfM_spec f
  unfold threeHalvesBits
  rw [magBits_oneMag_fin f (by omega), h32]

theorem pow2NegBits_val (f : Format) {k : Nat} (hk : k < f.exponentBias) :
    (pow2NegBits f k).val = .fin false ((2 : Rat) ^ (-(k : Int))) := by
  unfold pow2NegBits
  have hle : (f.exponentBias - k) * M f ≤ maxFinMag f :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      (by simpa [oneMag] using oneMag_add_le_maxFinMag f (j := 0) (Nat.zero_le _))
  rw [magBits_val_pos hle]
  congr 1
  unfold magVal
  rw [Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.mul_mod_left]
  simp only [beq_eq_false_iff_ne.mpr (by omega : f.exponentBias - k ≠ 0),
    Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  rw [rat_pow2_mul]
  congr 1
  omega

theorem halfUlpOneBits_val (f : Format) (hb : f.mantissaBits < f.exponentBias) :
    (halfUlpOneBits f).val = .fin false (halfUlpOne f) :=
  pow2NegBits_val f hb

theorem quarterUlpOneBits_val (f : Format) (hb : f.mantissaBits + 1 < f.exponentBias) :
    (quarterUlpOneBits f).val = .fin false (quarterUlpOne f) := by
  unfold quarterUlpOneBits quarterUlpOne
  rw [pow2NegBits_val f hb]
  congr 2
  omega

theorem neg_val_of_fin {f : Format} {a : Bits f} {q : Rat} (h : a.val = .fin false q) :
    a.neg.val = .fin true (-q) := by
  obtain ⟨k, hk, ha, hq⟩ := magBits_of_fin h
  simp only [Bool.false_eq_true, ↓reduceIte] at hq
  rw [ha, magBits_neg false hk]
  simp only [Bool.not_false]
  rw [magBits_val true hk]
  simp [hq]

theorem no_rep_between_magVal {f : Format} {k : Nat} {y : Rat} (hy : Representable f y) :
    y ≤ magVal f k ∨ magVal f (k + 1) ≤ y := by
  obtain ⟨a, ha⟩ := hy
  unfold Bits.toRat? at ha
  cases hv : a.val with
  | nan | inf _ => rw [hv] at ha; cases ha
  | fin s _ =>
    rw [hv] at ha
    cases ha
    obtain ⟨j, _, _, hjv⟩ := magBits_of_fin hv
    cases s with
    | true =>
      have := magVal_nonneg f j
      have := magVal_nonneg f k
      simp only [↓reduceIte] at hjv
      exact Or.inl (by grind)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hjv
      exact if hle : j ≤ k then Or.inl (hjv ▸ magVal_mono hle)
        else Or.inr (hjv ▸ magVal_mono (by omega))

/-! ## Section 3: Generic Rounding Lemmas Between Adjacent Grid Points -/

section Rounding
variable {f : Format}

private theorem signExact_pos {rm : Mode} {q : Rat} {zs : Option Bool} (hpos : 0 < q) :
    SignExact rm q zs false := by
  unfold SignExact
  simp [show ¬ (q < 0) by grind, hpos]

private theorem not_overflows_of_le {rm : Mode} {q : Rat}
    (hpos : 0 < q) (hle : q ≤ maxFinite f) : ¬ OverflowsToInf f rm q := by
  have := halfMaxUlp_pos f
  cases rm <;> unfold OverflowsToInf <;> grind [Rat.abs]

private theorem mid_bounds {k : Nat} (hk : k + 1 ≤ maxFinMag f) {q : Rat}
    (hmid : 2 * q = magVal f k + magVal f (k + 1)) :
    0 < q ∧ q ≤ maxFinite f ∧ magVal f k < magVal f (k + 1) := by
  have := magVal_strictMono (f := f) (Nat.lt_succ_self k)
  have := magVal_nonneg f k
  have := magVal_maxFin f ▸ magVal_mono hk
  grind

theorem roundsMode_rup_between {k : Nat} (hk : k + 1 ≤ maxFinMag f)
    {q : Rat} {zs : Option Bool} (hlo : magVal f k < q) (hhi : q ≤ magVal f (k + 1)) :
    RoundsMode f .rup q zs (magP f (k + 1)) := by
  have hpos : (0 : Rat) < q := by have := magVal_nonneg f k; grind
  have := magVal_maxFin f ▸ magVal_mono hk
  unfold RoundsMode
  rw [magBits_val_pos hk]
  exact ⟨signExact_pos hpos, not_overflows_of_le hpos (by grind), hhi,
    fun _ hy _ => (no_rep_between_magVal (k := k) hy).elim (by grind) id⟩

theorem roundsMode_rdn_between {k : Nat} (hk : k + 1 ≤ maxFinMag f)
    {q : Rat} {zs : Option Bool} (hpos : 0 < q) (hlo : magVal f k ≤ q)
    (hhi : q < magVal f (k + 1)) :
    RoundsMode f .rdn q zs (magP f k) := by
  have := magVal_maxFin f ▸ magVal_mono hk
  unfold RoundsMode
  rw [magBits_val_pos (Nat.le_trans (Nat.le_succ k) hk)]
  exact ⟨signExact_pos hpos, not_overflows_of_le hpos (by grind), hlo,
    fun _ hy _ => (no_rep_between_magVal (k := k) hy).elim id (by grind)⟩

theorem roundsMode_rtz_between {k : Nat} (hk : k + 1 ≤ maxFinMag f)
    {q : Rat} {zs : Option Bool} (hpos : 0 < q) (hlo : magVal f k ≤ q)
    (hhi : q < magVal f (k + 1)) :
    RoundsMode f .rtz q zs (magP f k) := by
  have := magVal_nonneg f k
  unfold RoundsMode
  rw [magBits_val_pos (Nat.le_trans (Nat.le_succ k) hk)]
  refine ⟨signExact_pos hpos, id, by grind [Rat.abs], fun y hy _ => ?_⟩
  have := (no_rep_between_magVal (k := k) hy).elim id (by grind [Rat.abs])
  have := (no_rep_between_magVal (k := k) (representable_neg_iff.mp hy)).elim id
    (by grind [Rat.abs])
  grind [Rat.abs]

theorem roundsMode_rna_midpoint {k : Nat} (hk : k + 1 ≤ maxFinMag f)
    {q : Rat} {zs : Option Bool} (hmid : 2 * q = magVal f k + magVal f (k + 1)) :
    RoundsMode f .rna q zs (magP f (k + 1)) := by
  obtain ⟨hpos, hle, _⟩ := mid_bounds hk hmid
  have := magVal_nonneg f k
  unfold RoundsMode
  rw [magBits_val_pos hk]
  refine ⟨signExact_pos hpos, not_overflows_of_le hpos hle, fun y _ hyv => ?_⟩
  rcases no_rep_between_magVal (k := k) ⟨y, hyv⟩ with _ | _ <;>
    exact ⟨by grind [Rat.abs], fun _ _ => by grind [Rat.abs]⟩

theorem roundsMode_rne_midpoint_lo {k : Nat} (hk : k + 1 ≤ maxFinMag f)
    {q : Rat} {zs : Option Bool} (hmid : 2 * q = magVal f k + magVal f (k + 1))
    (heven : (magP f k).mant.toNat % 2 = 0) :
    RoundsMode f .rne q zs (magP f k) := by
  obtain ⟨hpos, hle, _⟩ := mid_bounds hk hmid
  unfold RoundsMode
  rw [magBits_val_pos (Nat.le_trans (Nat.le_succ k) hk)]
  refine ⟨signExact_pos hpos, not_overflows_of_le hpos hle, fun y _ hyv => ?_⟩
  rcases no_rep_between_magVal (k := k) ⟨y, hyv⟩ with _ | _ <;>
    exact ⟨by grind [Rat.abs], fun _ _ => heven⟩

theorem roundsMode_rne_midpoint_hi {k : Nat} (hk : k + 1 ≤ maxFinMag f)
    {q : Rat} {zs : Option Bool} (hmid : 2 * q = magVal f k + magVal f (k + 1))
    (heven : (magP f (k + 1)).mant.toNat % 2 = 0) :
    RoundsMode f .rne q zs (magP f (k + 1)) := by
  obtain ⟨hpos, hle, _⟩ := mid_bounds hk hmid
  unfold RoundsMode
  rw [magBits_val_pos hk]
  refine ⟨signExact_pos hpos, not_overflows_of_le hpos hle, fun y _ hyv => ?_⟩
  rcases no_rep_between_magVal (k := k) ⟨y, hyv⟩ with _ | _ <;>
    exact ⟨by grind [Rat.abs], fun _ _ => heven⟩

theorem roundsMode_rne_exact {k : Nat} (hk : k ≤ maxFinMag f)
    {q : Rat} {zs : Option Bool} (hq : q = magVal f k) (hpos : 0 < q) :
    RoundsMode f .rne q zs (magP f k) := by
  have := magVal_maxFin f ▸ magVal_mono hk
  unfold RoundsMode
  rw [magBits_val_pos hk]
  exact ⟨signExact_pos hpos, not_overflows_of_le hpos (by grind),
    fun _ _ _ => ⟨by grind [Rat.abs], fun _ _ => by grind [Rat.abs]⟩⟩

private theorem wp_of_unique {α : Type} {P Q : α → Prop} {r : α} (h : ∀ x, P x ↔ x = r) :
    (∀ x, P x → Q x) ↔ Q r :=
  ⟨fun hQ => hQ r ((h r).mpr rfl), fun hQ x hx => (h x).mp hx ▸ hQ⟩

theorem addMode_eq_of_roundsMode {rm : Mode} {a b r : Bits f}
    {sa sb : Bool} {qa qb : Rat} (ha : a.val = .fin sa qa) (hb : b.val = .fin sb qb)
    (hr : RoundsMode f rm (qa + qb) (if sa = sb then some sa else none) r) (Q : Bits f → Prop) :
    addMode f rm a b Q ↔ Q r := by
  unfold addMode realizeMode
  rw [ha, hb]
  exact wp_of_unique fun x => by
    rw [roundsWithFlush_iff_eq, ← (roundsWithFlush_iff_eq f rm false false (qa + qb) _ r).mp
      (by unfold RoundsWithFlush; simpa using hr)]

theorem rnePorta_add_eq_of_roundsMode {a b r : Bits f}
    {sa sb : Bool} {qa qb : Rat} (ha : a.val = .fin sa qa) (hb : b.val = .fin sb qb)
    (hr : RoundsMode f .rne (qa + qb) (if sa = sb then some sa else none) r) (Q : Bits f → Prop) :
    RNEPortaFloat.add a b Q ↔ Q r := by
  unfold RNEPortaFloat.add RNEPortaFloat.realize
  rw [ha, hb]
  exact wp_of_unique fun x => by
    rw [rounds_iff_eval, ← (roundsMode_iff_eq f .rne (qa + qb) _ r).mp hr]

private theorem rdn_rtz_between {rm : Mode} (hrm : rm = .rdn ∨ rm = .rtz)
    {k : Nat} (hk : k + 1 ≤ maxFinMag f) {q : Rat} {zs : Option Bool}
    (hpos : 0 < q) (hlo : magVal f k ≤ q) (hhi : q < magVal f (k + 1)) :
    RoundsMode f rm q zs (magP f k) :=
  hrm.elim (· ▸ roundsMode_rdn_between hk hpos hlo hhi)
    (· ▸ roundsMode_rtz_between hk hpos hlo hhi)

private theorem rup_rna_midpoint {rm : Mode} (hrm : rm = .rup ∨ rm = .rna)
    {k : Nat} (hk : k + 1 ≤ maxFinMag f) {q : Rat} {zs : Option Bool}
    (hmid : 2 * q = magVal f k + magVal f (k + 1)) :
    RoundsMode f rm q zs (magP f (k + 1)) := by
  have := magVal_strictMono (f := f) (Nat.lt_succ_self k)
  exact hrm.elim (· ▸ roundsMode_rup_between hk (by grind) (by grind))
    (· ▸ roundsMode_rna_midpoint hk hmid)

/-! ## Section 4: Theorem 1 — Directed Rounding Drift on Sub-Half-ULP Perturbations -/

/-- One `.rup` addition of `δ = 1/4 · ulp(1)` at `1 + j · ulp(1)` jumps by `1 · ulp(1)`. -/
theorem rup_quarterUlp_step {δ : Bits f} (hδ : δ.val = .fin false (quarterUlpOne f))
    {j : Nat} (hj : j < M f) (Q : Bits f → Prop) :
    addMode f .rup (magP f (oneMag f + j)) δ Q ↔ Q (magP f (oneMag f + j + 1)) := by
  have hk1 : oneMag f + j + 1 ≤ maxFinMag f :=
    Nat.add_assoc .. ▸ oneMag_add_le_maxFinMag f (by omega)
  have := magVal_oneMag_succ f hj
  have := four_mul_quarterUlpOne f
  have := ulpOne_pos f
  exact addMode_eq_of_roundsMode (magBits_oneMag_val f (by omega)) hδ
    (roundsMode_rup_between hk1 (by grind) (by grind)) Q

/-- **Theorem 1A (`.rup` Linear Over-Drift):** Adding `δ = 2^(-(p+1))` `n ≤ 2^(p-1)` times to
`1.0` under `.rup` lands deterministically on `1 + n · ulp(1)`. -/
theorem rup_linear_drift {δ : Bits f} (hδ : δ.val = .fin false (quarterUlpOne f))
    {n : Nat} (hn : n ≤ M f) :
    iterAdd f .rup δ n (oneBits f)
      (fun r => r = magP f (oneMag f + n) ∧ r.val = .fin false (1 + (n : Rat) * ulpOne f)) := by
  suffices ∀ (k j : Nat), j + k ≤ M f →
      iterAdd f .rup δ k (magP f (oneMag f + j))
        (fun r => r = magP f (oneMag f + (j + k)) ∧
          r.val = .fin false (1 + ((j + k : Nat) : Rat) * ulpOne f)) by
    simpa [oneBits] using this n 0 (by omega)
  intro k
  induction k with
  | zero => intro j hj; exact ⟨by simp, by simpa using magBits_oneMag_fin f (by omega)⟩
  | succ k ih =>
    intro j hj
    dsimp only [iterAdd]
    rw [rup_quarterUlp_step hδ (by omega)]
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (j + 1) (by omega)

/-- Exact linear over-drift of `.rup` vs `1 + n · δ`: `+n · (3/4) · ulp(1)`. -/
theorem rup_linear_drift_error (f : Format) (n : Nat) :
    (1 + (n : Rat) * ulpOne f) - (1 + (n : Rat) * quarterUlpOne f) =
      (n : Rat) * (3 / 4) * ulpOne f := by
  have := four_mul_quarterUlpOne f
  grind

private theorem quarterUlp_stagnation {rm : Mode} (hrm : rm = .rdn ∨ rm = .rtz)
    {δ : Bits f} (hδ : δ.val = .fin false (quarterUlpOne f)) (n : Nat) :
    iterAdd f rm δ n (oneBits f) (fun r => r = oneBits f ∧ r.val = .fin false 1) := by
  have hk1 : oneMag f + 1 ≤ maxFinMag f := oneMag_add_le_maxFinMag f Nat.one_le_two_pow
  have := magVal_oneMag f
  have hv1 := magVal_oneMag_succ f (j := 0) (Nat.two_pow_pos _)
  have := four_mul_quarterUlpOne f
  have := ulpOne_pos f
  have hstep : ∀ Q, addMode f rm (oneBits f) δ Q ↔ Q (oneBits f) :=
    addMode_eq_of_roundsMode (oneBits_val f) hδ
      (rdn_rtz_between hrm hk1 (by grind) (by grind) (by simp at hv1; grind))
  induction n with
  | zero => exact ⟨rfl, oneBits_val f⟩
  | succ n ih =>
    dsimp only [iterAdd]
    rw [hstep]
    exact ih

/-- **Theorem 1B (`.rdn` Total Stagnation):** Adding `δ = 2^(-(p+1))` to `1.0` stays at `1.0`. -/
theorem rdn_total_stagnation {δ : Bits f} (hδ : δ.val = .fin false (quarterUlpOne f)) (n : Nat) :
    iterAdd f .rdn δ n (oneBits f) (fun r => r = oneBits f ∧ r.val = .fin false 1) :=
  quarterUlp_stagnation (Or.inl rfl) hδ n

/-- **Theorem 1C (`.rtz` Total Stagnation):** Adding `δ = 2^(-(p+1))` to `1.0` stays at `1.0`. -/
theorem rtz_total_stagnation {δ : Bits f} (hδ : δ.val = .fin false (quarterUlpOne f)) (n : Nat) :
    iterAdd f .rtz δ n (oneBits f) (fun r => r = oneBits f ∧ r.val = .fin false 1) :=
  quarterUlp_stagnation (Or.inr rfl) hδ n

/-! ## Section 5: Theorem 2 — Tie-to-Even Zero-Bias vs Away/Directed Secular Drift -/

/-- Mantissa parity of `magBits f false (oneMag f + j)` equals `j % 2` for `j < 2^m`. -/
theorem mant_parity_oneMag_add (f : Format) {j : Nat} (hj : j < M f) :
    (magP f (oneMag f + j)).mant.toNat % 2 = j % 2 := by
  have hm := (magBits_fields (f := f) false (oneMag_add_le_maxFinMag f (j := j) (by omega))).2.2
  rw [hm, show (oneMag f + j) % M f = j by
    unfold oneMag
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]]

private theorem rne_fixed_rounds {j : Nat} (hjPos : 1 ≤ j) (hjLt : j < M f) (hjEven : j % 2 = 0) :
    RoundsMode f .rne (magVal f (oneMag f + j) + halfUlpOne f) (some false)
      (magP f (oneMag f + j)) ∧
    RoundsMode f .rne (magVal f (oneMag f + j) + (-halfUlpOne f)) none
      (magP f (oneMag f + j)) := by
  have hk1 : oneMag f + j + 1 ≤ maxFinMag f :=
    Nat.add_assoc .. ▸ oneMag_add_le_maxFinMag f (by omega)
  have hk0 : oneMag f + j ≤ maxFinMag f := Nat.le_trans (Nat.le_succ _) hk1
  have hkP : (oneMag f + (j - 1)) + 1 = oneMag f + j := by omega
  have := magVal_oneMag_succ f hjLt
  have := magVal_oneMag_succ f (j := j - 1) (by omega)
  have := two_mul_halfUlpOne f
  have heven : (magP f (oneMag f + j)).mant.toNat % 2 = 0 := by
    rw [mant_parity_oneMag_add f hjLt, hjEven]
  have hmidDn : 2 * (magVal f ((oneMag f + (j - 1)) + 1) + (-halfUlpOne f)) =
      magVal f (oneMag f + (j - 1)) + magVal f ((oneMag f + (j - 1)) + 1) := by grind
  exact ⟨roundsMode_rne_midpoint_lo hk1 (by grind) heven, by
    simpa only [hkP] using roundsMode_rne_midpoint_hi (hkP.symm ▸ hk0)
      hmidDn (by simpa only [hkP] using heven)⟩

/-- Under `RNEPortaFloat`, any even `1 + j · ulp(1)` (`1 ≤ j < 2^m`) has exact zero drift. -/
theorem rne_alternating_halfUlp_zero_drift_gen {h : Bits f} (hh : h.val = .fin false (halfUlpOne f))
    {j : Nat} (hjPos : 1 ≤ j) (hjLt : j < M f) (hjEven : j % 2 = 0) (n : Nat) :
    iterAltAddRNE h n (magP f (oneMag f + j))
      (fun r => r = magP f (oneMag f + j) ∧ r.val = .fin false (1 + (j : Rat) * ulpOne f)) := by
  have ha := magBits_oneMag_val f (j := j) (by omega)
  obtain ⟨hUp, hDn⟩ := rne_fixed_rounds (f := f) hjPos hjLt hjEven
  induction n with
  | zero => exact ⟨rfl, magBits_oneMag_fin f (by omega)⟩
  | succ n ih =>
    dsimp only [iterAltAddRNE]
    rw [rnePorta_add_eq_of_roundsMode ha hh hUp,
        rnePorta_add_eq_of_roundsMode ha (neg_val_of_fin hh) hDn]
    exact ih

private theorem halfM_even (hm2 : 2 ≤ mb f) : hM f % 2 = 0 := by
  rw [show hM f = 2 ^ (mb f - 2) * 2 by rw [← Nat.pow_succ]; congr 1; omega]
  omega

/-- **Theorem 2A (`RNEPortaFloat` Exact Zero Drift):** From `1.5` on `(+h, -h)` cycles,
`RNEPortaFloat` returns `1.5` for all `n : Nat`. -/
theorem rne_alternating_halfUlp_zero_drift {h : Bits f}
    (hm2 : 2 ≤ mb f) (hh : h.val = .fin false (halfUlpOne f)) (n : Nat) :
    iterAltAddRNE h n (threeHalvesBits f)
      (fun r => r = threeHalvesBits f ∧ r.val = .fin false (3 / 2)) := by
  obtain ⟨_, hjPos, hjLt, h32⟩ := halfM_spec f
  unfold threeHalvesBits
  rw [← h32]
  exact rne_alternating_halfUlp_zero_drift_gen hh hjPos hjLt (halfM_even hm2) n

/-- Same exact zero-drift theorem under `ArchFloatCore.Mode.rne` (`iterAltAdd f .rne`). -/
theorem rne_mode_alternating_halfUlp_zero_drift {h : Bits f}
    (hm2 : 2 ≤ mb f) (hh : h.val = .fin false (halfUlpOne f)) (n : Nat) :
    iterAltAdd f .rne h n (threeHalvesBits f)
      (fun r => r = threeHalvesBits f ∧ r.val = .fin false (3 / 2)) := by
  obtain ⟨_, hjPos, hjLt, _⟩ := halfM_spec f
  have ha := magBits_oneMag_val f (j := hM f) (by omega)
  obtain ⟨hUp, hDn⟩ := rne_fixed_rounds (f := f) hjPos hjLt (halfM_even hm2)
  induction n with
  | zero => exact ⟨rfl, threeHalvesBits_val f⟩
  | succ n ih =>
    dsimp only [iterAltAdd]
    change addMode f .rne (magP f _) h _
    rw [addMode_eq_of_roundsMode ha hh hUp, addMode_eq_of_roundsMode ha (neg_val_of_fin hh) hDn]
    exact ih

/-- Single `(+h, -h)` cycle under `.rup` or `.rna`: advances `j → j + 1`. -/
theorem rna_rup_halfUlp_cycle {rm : Mode} (hrm : rm = .rup ∨ rm = .rna)
    {h : Bits f} (hh : h.val = .fin false (halfUlpOne f))
    {j : Nat} (hj : j < M f) (Q : Bits f → Prop) :
    addMode f rm (magP f (oneMag f + j)) h (fun s' => addMode f rm s' h.neg Q) ↔
      Q (magP f (oneMag f + j + 1)) := by
  have hk1 : oneMag f + j + 1 ≤ maxFinMag f :=
    Nat.add_assoc .. ▸ oneMag_add_le_maxFinMag f (by omega)
  have := magVal_oneMag_succ f hj
  have := two_mul_halfUlpOne f
  exact (addMode_eq_of_roundsMode (magBits_oneMag_val f (by omega)) hh
    (rup_rna_midpoint hrm hk1 (by grind)) _).trans
    (addMode_eq_of_roundsMode (magBits_val_pos hk1) (neg_val_of_fin hh)
      (rup_rna_midpoint hrm hk1 (by grind)) Q)

/-- General linear drift of `.rup`/`.rna` on `(+h, -h)` cycles from `1 + j₀ · ulp(1)`. -/
theorem rna_rup_halfUlp_linear_drift_gen {rm : Mode} (hrm : rm = .rup ∨ rm = .rna)
    {h : Bits f} (hh : h.val = .fin false (halfUlpOne f)) {j₀ n : Nat} (hjn : j₀ + n ≤ M f) :
    iterAltAdd f rm h n (magP f (oneMag f + j₀))
      (fun r => r = magP f (oneMag f + (j₀ + n)) ∧
        r.val = .fin false (1 + ((j₀ + n : Nat) : Rat) * ulpOne f)) := by
  induction n generalizing j₀ with
  | zero => exact ⟨by simp, by simpa using magBits_oneMag_fin f (by omega)⟩
  | succ n ih =>
    dsimp only [iterAltAdd]
    rw [rna_rup_halfUlp_cycle hrm hh (by omega)]
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (j₀ := j₀ + 1) (by omega)

/-- **Theorem 2B (`.rup`/`.rna` Linear Positive Drift from `1.5`):** `+n · ulp(1)` for
`n ≤ 2^(p-2)`. -/
theorem rna_rup_halfUlp_linear_drift {rm : Mode} (hrm : rm = .rup ∨ rm = .rna)
    {h : Bits f} (hh : h.val = .fin false (halfUlpOne f)) {n : Nat} (hn : n ≤ hM f) :
    iterAltAdd f rm h n (threeHalvesBits f)
      (fun r => r = magP f (oneMag f + (hM f + n)) ∧
        r.val = .fin false (3 / 2 + (n : Rat) * ulpOne f)) := by
  obtain ⟨hp, _, _, h32⟩ := halfM_spec f
  have heq : (1 : Rat) + ((hM f + n : Nat) : Rat) * ulpOne f = 3 / 2 + (n : Rat) * ulpOne f := by
    rw [Rat.natCast_add, Rat.add_mul]
    grind
  unfold threeHalvesBits
  rw [← heq]
  exact rna_rup_halfUlp_linear_drift_gen hrm hh (by omega)

/-- **Theorem 2B' (`.rup`/`.rna` Linear Positive Drift from `1.0`):** `+n · ulp(1)` for
`n ≤ 2^(p-1)`. -/
theorem rna_rup_halfUlp_linear_drift_from_one {rm : Mode} (hrm : rm = .rup ∨ rm = .rna)
    {h : Bits f} (hh : h.val = .fin false (halfUlpOne f)) {n : Nat} (hn : n ≤ M f) :
    iterAltAdd f rm h n (oneBits f)
      (fun r => r = magP f (oneMag f + n) ∧ r.val = .fin false (1 + (n : Rat) * ulpOne f)) := by
  simpa [oneBits] using rna_rup_halfUlp_linear_drift_gen hrm hh (j₀ := 0) (n := n) (by omega)

/-- Single `(+h, -h)` cycle under `.rdn` or `.rtz`: decreases `j → j - 1`. -/
theorem rdn_rtz_halfUlp_cycle {rm : Mode} (hrm : rm = .rdn ∨ rm = .rtz)
    {h : Bits f} (hh : h.val = .fin false (halfUlpOne f))
    {j : Nat} (hjPos : 1 ≤ j) (hjLt : j < M f) (Q : Bits f → Prop) :
    addMode f rm (magP f (oneMag f + j)) h (fun s' => addMode f rm s' h.neg Q) ↔
      Q (magP f (oneMag f + (j - 1))) := by
  have hk1 : oneMag f + j + 1 ≤ maxFinMag f :=
    Nat.add_assoc .. ▸ oneMag_add_le_maxFinMag f (by omega)
  have hk0 : oneMag f + j ≤ maxFinMag f := Nat.le_trans (Nat.le_succ _) hk1
  have hkP : (oneMag f + (j - 1)) + 1 = oneMag f + j := by omega
  have ha := magBits_oneMag_val f (j := j) (by omega)
  have := magVal_oneMag_succ f hjLt
  have := magVal_oneMag_succ f (j := j - 1) (by omega)
  have := two_mul_halfUlpOne f
  have hulp := ulpOne_pos f
  have : (0 : Rat) < magVal f (oneMag f + (j - 1)) := by
    rw [magVal_oneMag_add f (by omega)]
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := j - 1)) (Rat.le_of_lt hulp)
    grind
  exact (addMode_eq_of_roundsMode ha hh
    (rdn_rtz_between hrm hk1 (by grind) (by grind) (by grind)) _).trans
    (addMode_eq_of_roundsMode ha (neg_val_of_fin hh)
      (rdn_rtz_between hrm (hkP.symm ▸ hk0) (by grind) (by grind) (by grind)) Q)

/-- **Theorem 2C (`.rdn`/`.rtz` Linear Negative Drift from `1.5`):** `-n · ulp(1)` for
`n ≤ 2^(p-2)`. -/
theorem rdn_rtz_halfUlp_linear_drift {rm : Mode} (hrm : rm = .rdn ∨ rm = .rtz)
    {h : Bits f} (hh : h.val = .fin false (halfUlpOne f)) {n : Nat} (hn : n ≤ hM f) :
    iterAltAdd f rm h n (threeHalvesBits f)
      (fun r => r = magP f (oneMag f + (hM f - n)) ∧
        r.val = .fin false (3 / 2 - (n : Rat) * ulpOne f)) := by
  obtain ⟨_, _, hjLt, h32⟩ := halfM_spec f
  have hgen : ∀ (k j : Nat), k ≤ j → j < M f →
      iterAltAdd f rm h k (magP f (oneMag f + j))
        (fun r => r = magP f (oneMag f + (j - k)) ∧
          r.val = .fin false (1 + ((j - k : Nat) : Rat) * ulpOne f)) := by
    intro k
    induction k with
    | zero => intro j _ hj; exact ⟨by simp, by simpa using magBits_oneMag_fin f (by omega)⟩
    | succ k ih =>
      intro j _ hj
      dsimp only [iterAltAdd]
      rw [rdn_rtz_halfUlp_cycle hrm hh (by omega) hj]
      simpa [show j - 1 - k = j - (k + 1) by omega] using ih (j - 1) (by omega) (by omega)
  have hcast : ((hM f - n : Nat) : Rat) + (n : Rat) = ((hM f : Nat) : Rat) := by
    have hrat := congrArg (Nat.cast (R := Rat)) (by omega : hM f - n + n = hM f)
    rwa [Rat.natCast_add] at hrat
  have heq : (1 : Rat) + ((hM f - n : Nat) : Rat) * ulpOne f = 3 / 2 - (n : Rat) * ulpOne f := by
    grind
  unfold threeHalvesBits
  rw [← heq]
  exact hgen n (hM f) hn hjLt

/-- **Theorem 2D (`RNEPortaFloat` Boundedness at `1.0`):** Permanently bounded at `1 - h` for
all `n ≥ 1`. -/
theorem rne_from_one_bounded_halfUlp (hb : 2 ≤ f.exponentBias)
    {h : Bits f} (hh : h.val = .fin false (halfUlpOne f)) (n : Nat) :
    iterAltAddRNE h n (oneBits f)
      (fun r => match n with
        | 0 => r = oneBits f ∧ r.val = .fin false 1
        | _ + 1 => r = magP f (oneMag f - 1) ∧ r.val = .fin false (1 - halfUlpOne f)) := by
  have hk1 := oneMag_add_le_maxFinMag f Nat.one_le_two_pow
  have hk0 := Nat.le_trans (Nat.le_succ _) hk1
  have hkSub := Nat.le_trans (Nat.sub_le _ 1) hk0
  have := magVal_oneMag f
  have hv1 := magVal_oneMag_succ f (j := 0) (Nat.two_pow_pos _)
  have hvSub := magVal_oneMag_sub_one f hb
  have := two_mul_halfUlpOne f
  have := ulpOne_pos f
  have : ulpOne f ≤ 1 := by
    unfold ulpOne
    simpa using rat_zpow_mono (e1 := -(mb f : Int)) (e2 := 0) (by omega)
  have hSubVal : (magP f (oneMag f - 1)).val = .fin false (1 - halfUlpOne f) := by
    rw [magBits_val_pos hkSub, hvSub]
  have h1p : ∀ Q, RNEPortaFloat.add (oneBits f) h Q ↔ Q (oneBits f) :=
    rnePorta_add_eq_of_roundsMode (oneBits_val f) hh
      (roundsMode_rne_midpoint_lo hk1 (by simp at hv1; grind)
        (by simpa using mant_parity_oneMag_add f (j := 0) (Nat.two_pow_pos _)))
  have h1m : ∀ Q, RNEPortaFloat.add (oneBits f) h.neg Q ↔ Q (magP f (oneMag f - 1)) :=
    rnePorta_add_eq_of_roundsMode (oneBits_val f) (neg_val_of_fin hh)
      (roundsMode_rne_exact hkSub (by grind) (by grind))
  have hsp : ∀ Q, RNEPortaFloat.add (magP f (oneMag f - 1)) h Q ↔ Q (oneBits f) :=
    rnePorta_add_eq_of_roundsMode hSubVal hh (roundsMode_rne_exact hk0 (by grind) (by grind))
  cases n with
  | zero => exact ⟨rfl, oneBits_val f⟩
  | succ m =>
    dsimp only [iterAltAddRNE]
    rw [h1p, h1m]
    induction m with
    | zero => exact ⟨rfl, hSubVal⟩
    | succ m ih =>
      dsimp only [iterAltAddRNE]
      rw [hsp, h1m]
      exact ih

end Rounding

/-! ## Section 6: Concrete `F32` Instantiations -/

/-- `F32` Corollary 1A: `.rup` linear over-drift on `2^-25`. -/
theorem f32_rup_linear_drift {n : Nat} (hn : n ≤ 2 ^ 23) :
    iterAdd B32 .rup (quarterUlpOneBits B32) n (oneBits B32)
      (fun r => r = magP B32 (oneMag B32 + n) ∧
        r.val = .fin false (1 + (n : Rat) * ulpOne B32)) :=
  rup_linear_drift (quarterUlpOneBits_val B32 (by decide)) hn

/-- `F32` Corollary 1B: `.rdn` total stagnation on `2^-25`. -/
theorem f32_rdn_total_stagnation (n : Nat) :
    iterAdd B32 .rdn (quarterUlpOneBits B32) n (oneBits B32)
      (fun r => r = oneBits B32 ∧ r.val = .fin false 1) :=
  rdn_total_stagnation (quarterUlpOneBits_val B32 (by decide)) n

/-- `F32` Corollary 1C: `.rtz` total stagnation on `2^-25`. -/
theorem f32_rtz_total_stagnation (n : Nat) :
    iterAdd B32 .rtz (quarterUlpOneBits B32) n (oneBits B32)
      (fun r => r = oneBits B32 ∧ r.val = .fin false 1) :=
  rtz_total_stagnation (quarterUlpOneBits_val B32 (by decide)) n

/-- `F32` Corollary 2A: `RNEPortaFloat` exact zero drift from `1.5` on `(+2^-24, -2^-24)`. -/
theorem f32_rne_alternating_zero_drift (n : Nat) :
    iterAltAddRNE (halfUlpOneBits B32) n (threeHalvesBits B32)
      (fun r => r = threeHalvesBits B32 ∧ r.val = .fin false (3 / 2)) :=
  rne_alternating_halfUlp_zero_drift (by decide) (halfUlpOneBits_val B32 (by decide)) n

/-- `F32` Corollary 2B: `.rup`/`.rna` linear positive drift from `1.5` on `(+2^-24, -2^-24)`. -/
theorem f32_rna_rup_halfUlp_linear_drift {rm : Mode} (hrm : rm = .rup ∨ rm = .rna)
    {n : Nat} (hn : n ≤ 2 ^ 22) :
    iterAltAdd B32 rm (halfUlpOneBits B32) n (threeHalvesBits B32)
      (fun r => r = magP B32 (oneMag B32 + (2 ^ 22 + n)) ∧
        r.val = .fin false (3 / 2 + (n : Rat) * ulpOne B32)) :=
  rna_rup_halfUlp_linear_drift hrm (halfUlpOneBits_val B32 (by decide)) hn

/-- `F32` Corollary 2C: `.rdn`/`.rtz` linear negative drift from `1.5` on `(+2^-24, -2^-24)`. -/
theorem f32_rdn_rtz_halfUlp_linear_drift {rm : Mode} (hrm : rm = .rdn ∨ rm = .rtz)
    {n : Nat} (hn : n ≤ 2 ^ 22) :
    iterAltAdd B32 rm (halfUlpOneBits B32) n (threeHalvesBits B32)
      (fun r => r = magP B32 (oneMag B32 + (2 ^ 22 - n)) ∧
        r.val = .fin false (3 / 2 - (n : Rat) * ulpOne B32)) :=
  rdn_rtz_halfUlp_linear_drift hrm (halfUlpOneBits_val B32 (by decide)) hn

end DriftBias

end
