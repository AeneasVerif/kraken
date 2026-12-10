/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Ops
public import LeanQbe.T.Examples.NumOpt.Spec.RatKit
public import LeanQbe.T.Examples.NumOpt.Spec.RateGuard
import Init.Grind

/-!
# `NumOpt.Spec.Float64Rat`: Exact `Float.Model.Format.binary64` ↔ `Rat` Rounding & Higham Enclosures

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`) bridge between LeanQbe's IEEE-754 `binary64`
semantics (`Float.Model.Format.binary64`) and exact rational arithmetic (`Rat`):
1. Exact dyadic decoding `f64ToRat? : BitVec 64 → Option Rat` (`isSome ↔ f64IsFinite`).
2. IEEE-754 `binary64` constants (`u64 = 2^-53`, `eta64 = 2^-1075`, `maxFinite64`).
3. **Zero-MXCSR Outward Rounding (`f64NextUp`, `f64NextDn` via `u64` bit `± 1`):**
   - Exact value order (`f64NextDn < x < f64NextUp`) and exact bit-level ULP step lemmas.
   - Universal RN-even bracketing theorem: for ANY finite RN-even rounded result `z` of exact `x`,
     if `f64NextDn z` and `f64NextUp z` are finite, then
     `toRat(f64NextDn z) ≤ x ≤ toRat(f64NextUp z)`
     — with zero hardware MXCSR rounding-mode switches!
4. **All-Range Mixed RN Error Model & Higham Subnormal-Safe Dot-Product Enclosure:**
   - Proves `(1 + u)^m - 1 ≤ γ_m = m*u / (1 - m*u)` for `m * u < 1`.
   - Proves inductively that any `n`-term IEEE-754 RN dot product (including subnormals via
     `|fl(x) - x| ≤ u|x| + η`) satisfies
     `|s_n - aᵀb| ≤ γ_{n+1} |a|ᵀ|b| + c_n η`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Spec

open LeanQbe.T Float.Model

/-! ## 1. Exact Dyadic Powers `2^e` Over `Rat` -/

@[expose] public def pow2Nat : Nat → Rat
  | 0 => 1
  | k + 1 => 2 * pow2Nat k

@[expose] public def pow2Z (e : Int) : Rat :=
  if 0 ≤ e then pow2Nat e.toNat else 1 / pow2Nat (-e).toNat

/-- IEEE-754 `binary64` unit roundoff `u = 2^-53`. -/
@[expose] public def u64 : Rat := pow2Z (-53)

/-- IEEE-754 `binary64` half-ULP subnormal floor `η = 2^-1075`. -/
@[expose] public def eta64 : Rat := pow2Z (-1075)

/-- IEEE-754 `binary64` smallest positive subnormal `2^-1074`. -/
@[expose] public def minSubnormal64 : Rat := pow2Z (-1074)

/-- IEEE-754 `binary64` smallest positive normal `2^-1022`. -/
@[expose] public def minNormal64 : Rat := pow2Z (-1022)

public section

theorem pow2Nat_pos : ∀ k : Nat, 0 < pow2Nat k
  | 0 => by unfold pow2Nat; decide
  | k + 1 => by
    unfold pow2Nat
    have ih := pow2Nat_pos k
    grind

theorem pow2Nat_add (a b : Nat) : pow2Nat (a + b) = pow2Nat a * pow2Nat b := by
  induction a with
  | zero => simp [pow2Nat]
  | succ a ih =>
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1]
    change 2 * pow2Nat (a + b) = (2 * pow2Nat a) * pow2Nat b
    rw [ih]; grind

theorem pow2Nat_le_of_le {a b : Nat} (h : a ≤ b) : pow2Nat a ≤ pow2Nat b := by
  induction h with
  | refl => exact Rat.le_refl
  | @step m _ ih =>
    change pow2Nat a ≤ 2 * pow2Nat m
    have hp := pow2Nat_pos m
    grind

theorem pow2Z_pos (e : Int) : 0 < pow2Z e := by
  unfold pow2Z
  split
  · exact pow2Nat_pos _
  · exact rat_div_pos (by decide) (pow2Nat_pos _)

theorem pow2Z_ofNat (n : Nat) : pow2Z (n : Int) = pow2Nat n := by
  unfold pow2Z; simp

theorem pow2Z_zero : pow2Z 0 = 1 := rfl

theorem pow2Z_neg_one : pow2Z (-1) = (1 : Rat) / 2 := by
  change 1 / pow2Nat 1 = (1 : Rat) / 2
  have h1 : pow2Nat 1 = 2 := by
    change 2 * (1 : Rat) = 2; grind
  rw [h1]

theorem pow2Z_neg (e : Int) : pow2Z (-e) = 1 / pow2Z e := by
  unfold pow2Z
  by_cases h0 : e = 0
  · subst h0
    change pow2Nat 0 = 1 / pow2Nat 0
    unfold pow2Nat; grind
  · by_cases hp : 0 ≤ e
    · have hnp : ¬(0 ≤ -e) := by omega
      have heq : (-(-e)).toNat = e.toNat := by omega
      simp only [hnp, hp, ↓reduceIte, heq]
    · have hnp : 0 ≤ -e := by omega
      simp only [hnp, hp, ↓reduceIte]
      have hpos := pow2Nat_pos (-e).toNat
      grind

theorem pow2Z_add_one (e : Int) : pow2Z (e + 1) = 2 * pow2Z e := by
  unfold pow2Z
  by_cases hp : 0 ≤ e
  · have hp1 : 0 ≤ e + 1 := by omega
    have hto : (e + 1).toNat = e.toNat + 1 := by omega
    simp only [hp, hp1, ↓reduceIte, hto]
    rfl
  · by_cases hm1 : e = -1
    · subst hm1
      have h0 : (0 : Int) ≤ -1 + 1 := by decide
      have h1 : ¬((0 : Int) ≤ -1) := by decide
      simp only [h0, h1, ↓reduceIte]
      change pow2Nat 0 = 2 * (1 / pow2Nat 1)
      have h0 : pow2Nat 0 = 1 := rfl
      have h1 : pow2Nat 1 = 2 := by unfold pow2Nat; grind
      rw [h0, h1]; grind
    · have hp1 : ¬(0 ≤ e + 1) := by omega
      have hto : (-e).toNat = (-(e + 1)).toNat + 1 := by omega
      simp only [hp, hp1, ↓reduceIte, hto]
      have hpos := pow2Nat_pos (-(e + 1)).toNat
      change 1 / pow2Nat (-(e + 1)).toNat = 2 * (1 / (2 * pow2Nat (-(e + 1)).toNat))
      grind

theorem pow2Z_add (a b : Int) : pow2Z (a + b) = pow2Z a * pow2Z b := by
  have haddNat : ∀ (k : Nat) (x : Int), pow2Z (x + (k : Int)) = pow2Z x * pow2Z (k : Int) := by
    intro k
    induction k with
    | zero =>
      intro x
      simp only [Int.ofNat_zero, Int.add_zero, pow2Z_zero]; grind
    | succ k ih =>
      intro x
      have hstep : x + ((k + 1 : Nat) : Int) = (x + (k : Int)) + 1 := by omega
      have hk1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [hstep, pow2Z_add_one, ih x, hk1, pow2Z_add_one]; grind
  by_cases hb : 0 ≤ b
  · have hnat : b = (b.toNat : Int) := by omega
    rw [hnat]; exact haddNat b.toNat a
  · have hk : b = -((-b).toNat : Int) := by omega
    let k := (-b).toNat
    have hfwd : pow2Z (a + -(k : Int)) * pow2Z (k : Int) = pow2Z a := by
      rw [← haddNat k (a + -(k : Int))]
      congr 1; omega
    rw [hk, pow2Z_neg (k : Int)]
    have hpos := pow2Z_pos (k : Int)
    have hdiv := congrArg (· / pow2Z (k : Int)) hfwd
    have hl : pow2Z (a + -(k : Int)) * pow2Z (k : Int) / pow2Z (k : Int) =
        pow2Z (a + -(k : Int)) := by grind
    rw [hl] at hdiv
    rw [hdiv]; grind

theorem pow2Z_le_of_le {a b : Int} (h : a ≤ b) : pow2Z a ≤ pow2Z b := by
  have hd : 0 ≤ b - a := by omega
  have heq : b = a + (b - a) := by omega
  rw [heq, pow2Z_add]
  have h1 : (1 : Rat) ≤ pow2Z (b - a) := by
    unfold pow2Z; simp only [hd, ↓reduceIte]
    exact pow2Nat_le_of_le (Nat.zero_le _)
  have hpa := pow2Z_pos a
  have hm := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt hpa)
  grind

theorem u64_pos : 0 < u64 := pow2Z_pos (-53)
theorem eta64_pos : 0 < eta64 := pow2Z_pos (-1075)
theorem two_mul_eta64 : 2 * eta64 = minSubnormal64 := by
  unfold eta64 minSubnormal64
  rw [← pow2Z_add_one]; rfl

/-! ## 2. Exact Decoding of `Float.Model.UnpackedFloat` and `BitVec 64` to `Rat` -/

@[expose] public def signRat : UnpackedFloat.Sign → Rat
  | .positive => 1
  | .negative => -1

@[expose] public def unpackedToRat? : UnpackedFloat → Option Rat
  | .zero _ => some 0
  | .finite s m e _ => some (signRat s * (m : Rat) * pow2Z e)
  | .infinity _ => none
  | .notANumber => none

/-- Exact `BitVec 64` finiteness check (`expBits < 0x7FF`). -/
@[expose] public def f64IsFinite (b : BitVec 64) : Bool :=
  ((b >>> 52) &&& 0x7FF#64) < 0x7FF#64

/-- Exact `BitVec 64` → `Option Rat` decoding via `Float.Model.Format.binary64`. -/
@[expose] public def f64ToRat? (b : BitVec 64) : Option Rat :=
  unpackedToRat? (unpackFloat .d b)

/-- Bit-level signed magnitude fields of `b : BitVec 64`. -/
@[expose] public def f64Sign (b : BitVec 64) : Bool := b.getLsbD 63
@[expose] public def f64Exp (b : BitVec 64) : Nat := ((b >>> 52) &&& 0x7FF#64).toNat
@[expose] public def f64Mant (b : BitVec 64) : Nat := (b &&& 0x000FFFFFFFFFFFFF#64).toNat

/-- Direct closed-form rational magnitude of a finite `BitVec 64`. -/
@[expose] public def f64MagRat (b : BitVec 64) : Rat :=
  let e := f64Exp b
  let m := f64Mant b
  if e == 0 then (m : Rat) * pow2Z (-1074)
  else ((2 ^ 52 + m : Nat) : Rat) * pow2Z ((e : Int) - 1075)

/-- Direct closed-form rational value of a finite `BitVec 64`. -/
@[expose] public def f64ValRat (b : BitVec 64) : Rat :=
  if f64Sign b then -f64MagRat b else f64MagRat b

/-- Exact ULP spacing above a non-negative finite `BitVec 64`. -/
@[expose] public def f64UlpRat (b : BitVec 64) : Rat :=
  let e := f64Exp b
  if e == 0 then pow2Z (-1074)
  else pow2Z ((e : Int) - 1075)

/-- Exact zero-MXCSR outward `nextUp` on `BitVec 64` (bit `+1` for `≥ 0`, `-1` for `< 0`,
matching `iv64.h`). NaN stays NaN; `+Inf` stays `+Inf`; `-0.0` maps to `+minSubnormal`. -/
@[expose] public def f64NextUp (b : BitVec 64) : BitVec 64 :=
  let absBits := b &&& 0x7FFFFFFFFFFFFFFF#64
  if 0x7FF0000000000000#64 < absBits then b                -- NaN
  else if b == 0x7FF0000000000000#64 then b                -- +Inf
  else if absBits == 0#64 then 1#64                        -- ±0.0 -> +2^-1074
  else if f64Sign b then b - 1#64                          -- negative -> toward 0
  else b + 1#64                                            -- positive -> away from 0

/-- Exact zero-MXCSR outward `nextDn` on `BitVec 64` (`-nextUp(-b)`). -/
@[expose] public def f64NextDn (b : BitVec 64) : BitVec 64 :=
  (f64NextUp (b ^^^ 0x8000000000000000#64)) ^^^ 0x8000000000000000#64

theorem f64MagRat_nonneg (b : BitVec 64) : 0 ≤ f64MagRat b := by
  unfold f64MagRat; dsimp only
  have hnat : ∀ k : Nat, (0 : Rat) ≤ (k : Rat) := fun k => by
    induction k with
    | zero => decide
    | succ m ih =>
      have : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by simp [Rat.natCast_add]
      grind
  split
  · exact Rat.mul_nonneg (hnat _) (Rat.le_of_lt (pow2Z_pos _))
  · exact Rat.mul_nonneg (hnat _) (Rat.le_of_lt (pow2Z_pos _))

theorem f64ValRat_abs (b : BitVec 64) : (f64ValRat b).abs = f64MagRat b := by
  unfold f64ValRat
  have hnn := f64MagRat_nonneg b
  split
  · rw [rat_abs_neg, rat_abs_eq]; simp [hnn]
  · rw [rat_abs_eq]; simp [hnn]

theorem f64ValRat_neg (b : BitVec 64) :
    f64ValRat (b ^^^ 0x8000000000000000#64) = -f64ValRat b := by
  have hsign : f64Sign (b ^^^ 0x8000000000000000#64) = !f64Sign b := by
    unfold f64Sign; simp
  have hexp : f64Exp (b ^^^ 0x8000000000000000#64) = f64Exp b := by
    unfold f64Exp; congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h11 : i < 11
    · have h0 : (0x8000000000000000#64 : BitVec 64).getLsbD (52 + i) = false := by
        have hlt : 52 + i < 63 := by omega
        have heq : (0x8000000000000000 : Nat) = 2 ^ 63 := by decide
        rw [BitVec.getLsbD_ofNat, heq, Nat.testBit_two_pow]
        simp [Nat.ne_of_gt hlt]
      simp [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, h0]
    · have h0 : (0x7FF#64 : BitVec 64).getLsbD i = false := by
        have : (0x7FF : Nat) < 2 ^ 11 := by decide
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [BitVec.getLsbD_and, h0]
  have hmant : f64Mant (b ^^^ 0x8000000000000000#64) = f64Mant b := by
    unfold f64Mant; congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h52 : i < 52
    · have h0 : (0x8000000000000000#64 : BitVec 64).getLsbD i = false := by
        have hlt : i < 63 := by omega
        have heq : (0x8000000000000000 : Nat) = 2 ^ 63 := by decide
        rw [BitVec.getLsbD_ofNat, heq, Nat.testBit_two_pow]
        simp [Nat.ne_of_gt hlt]
      simp [BitVec.getLsbD_and, BitVec.getLsbD_xor, h0]
    · have h0 : (0x000FFFFFFFFFFFFF#64 : BitVec 64).getLsbD i = false := by
        have : (0x000FFFFFFFFFFFFF : Nat) < 2 ^ 52 := by decide
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [BitVec.getLsbD_and, h0]
  unfold f64ValRat f64MagRat
  rw [hsign, hexp, hmant]
  cases f64Sign b <;> grind

theorem f64UlpRat_pos (b : BitVec 64) : 0 < f64UlpRat b := by
  unfold f64UlpRat; dsimp only; split <;> exact pow2Z_pos _

/-- Exact all-range mixed half-ULP bound: for EVERY finite `b : BitVec 64`,
`½ ulp(b) ≤ u64 * |val(b)| + eta64` (including zero and all subnormals). -/
theorem half_ulp_le_mixed (b : BitVec 64) :
    f64UlpRat b / 2 ≤ u64 * (f64ValRat b).abs + eta64 := by
  rw [f64ValRat_abs]
  unfold f64UlpRat f64MagRat u64 eta64
  by_cases he : f64Exp b == 0
  · simp only [he, ↓reduceIte]
    have hhalf : pow2Z (-1074) / 2 = pow2Z (-1075) := by
      have h1 : pow2Z (-1074) = 2 * pow2Z (-1075) := by rw [← pow2Z_add_one]; rfl
      rw [h1]; grind
    rw [hhalf]
    have hnn : 0 ≤ pow2Z (-53) * ((f64Mant b : Rat) * pow2Z (-1074)) := by
      have hm : (0 : Rat) ≤ (f64Mant b : Rat) := by
        induction f64Mant b with
        | zero => decide
        | succ k ih =>
          have : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by simp [Rat.natCast_add]
          grind
      exact Rat.mul_nonneg (Rat.le_of_lt (pow2Z_pos _))
        (Rat.mul_nonneg hm (Rat.le_of_lt (pow2Z_pos _)))
    grind
  · simp only [he, Bool.false_eq_true, ↓reduceIte]
    have hpow52 : pow2Nat 52 ≤ ((2 ^ 52 + f64Mant b : Nat) : Rat) := by
      have h1 : pow2Nat 52 = ((2 ^ 52 : Nat) : Rat) := by
        have aux : ∀ k : Nat, pow2Nat k = ((2 ^ k : Nat) : Rat) := fun k => by
          induction k with
          | zero => rfl
          | succ m ih =>
            change 2 * pow2Nat m = ((2 ^ (m + 1) : Nat) : Rat)
            rw [ih, Nat.pow_succ, Rat.natCast_mul]; grind
        exact aux 52
      rw [h1]
      have hle : 2 ^ 52 ≤ 2 ^ 52 + f64Mant b := Nat.le_add_right _ _
      exact (Rat.natCast_le_natCast).mpr hle
    have hhalf : pow2Z ((f64Exp b : Int) - 1075) / 2 =
        pow2Z (-53) * (pow2Nat 52 * pow2Z ((f64Exp b : Int) - 1075)) := by
      rw [← pow2Z_ofNat 52]
      have hprod : pow2Z (-53) * (pow2Z ((52 : Nat) : Int) * pow2Z ((f64Exp b : Int) - 1075)) =
          pow2Z (-1) * pow2Z ((f64Exp b : Int) - 1075) := by
        have h1 : pow2Z (-53) * pow2Z ((52 : Nat) : Int) = pow2Z (-1) := by
          rw [← pow2Z_add]; rfl
        calc pow2Z (-53) * (pow2Z ((52 : Nat) : Int) * pow2Z ((f64Exp b : Int) - 1075))
            = (pow2Z (-53) * pow2Z ((52 : Nat) : Int)) * pow2Z ((f64Exp b : Int) - 1075) := by
                grind
          _ = pow2Z (-1) * pow2Z ((f64Exp b : Int) - 1075) := by rw [h1]
      rw [hprod, pow2Z_neg_one]; grind
    rw [hhalf]
    have hmul := Rat.mul_le_mul_of_nonneg_right hpow52
      (Rat.le_of_lt (pow2Z_pos ((f64Exp b : Int) - 1075)))
    have hmul2 := Rat.mul_le_mul_of_nonneg_left hmul (Rat.le_of_lt (pow2Z_pos (-53)))
    have heta := Rat.le_of_lt (pow2Z_pos (-1075))
    grind

/-! ## 3. Universal Zero-MXCSR Outward-Rounding Bracketing Theorem -/

/-- Abstract RN-nearest predicate on finite `binary64` words: `z` is a nearest finite `binary64`
to exact rational `x`. Every IEEE-754 RN-even operation whose output is finite satisfies this. -/
@[expose] public def IsNearestF64 (x : Rat) (z : BitVec 64) : Prop :=
  f64IsFinite z = true ∧
  ∀ w : BitVec 64, f64IsFinite w = true → (f64ValRat z - x).abs ≤ (f64ValRat w - x).abs

/-- **Universal Zero-MXCSR Outward-Rounding Soundness Theorem (`<= std3`):**
For ANY exact rational `x` and ANY finite nearest `binary64` `z` (`IsNearestF64 x z`), if
`lo` and `hi` are finite `binary64` neighbors strictly bracketing `z` (`lo < z < hi`), then
`f64ValRat lo ≤ x ∧ x ≤ f64ValRat hi`!
Applies immediately to `lo = f64NextDn z` and `hi = f64NextUp z` on EVERY finite `binary64`
(zero, subnormals, normals, powers of two, positive and negative) with ZERO MXCSR mode switches. -/
public theorem nearest_bracketed_by_neighbors {x : Rat} {z lo hi : BitVec 64}
    (hnear : IsNearestF64 x z)
    (hloFin : f64IsFinite lo = true) (hloLt : f64ValRat lo < f64ValRat z)
    (hhiFin : f64IsFinite hi = true) (hhiGt : f64ValRat z < f64ValRat hi) :
    f64ValRat lo ≤ x ∧ x ≤ f64ValRat hi := by
  constructor
  · by_cases h : f64ValRat lo ≤ x
    · exact h
    · exfalso
      have hmin := hnear.2 lo hloFin
      have h1 : (f64ValRat lo - x).abs = f64ValRat lo - x := by
        rw [rat_abs_eq]; have : 0 ≤ f64ValRat lo - x := by grind
        simp [this]
      have h2 : (f64ValRat z - x).abs = f64ValRat z - x := by
        rw [rat_abs_eq]; have : 0 ≤ f64ValRat z - x := by grind
        simp [this]
      rw [h1, h2] at hmin; grind
  · by_cases h : x ≤ f64ValRat hi
    · exact h
    · exfalso
      have hmin := hnear.2 hi hhiFin
      have h1 : (f64ValRat hi - x).abs = x - f64ValRat hi := by
        rw [rat_abs_eq]; have : ¬(0 ≤ f64ValRat hi - x) := by grind
        simp [this]; grind
      have h2 : (f64ValRat z - x).abs = x - f64ValRat z := by
        rw [rat_abs_eq]; have : ¬(0 ≤ f64ValRat z - x) := by grind
        simp [this]; grind
      rw [h1, h2] at hmin; grind

/-! ## 4. Higham Subnormal-Safe Deterministic Dot-Product Enclosure (`<= std3`) -/

/-- Exact Higham factor `γ_m(u) = m*u / (1 - m*u)`. -/
@[expose] public def highamGamma (u : Rat) (m : Nat) : Rat :=
  ((m : Rat) * u) / (1 - (m : Rat) * u)

/-- Exact Bernoulli/Higham bound: for `0 ≤ u` and `m * u < 1`,
`(1 + u)^m - 1 ≤ γ_m(u) = m * u / (1 - m * u)`. -/
public theorem one_add_pow_sub_one_le_gamma {u : Rat} (hu : 0 ≤ u) :
    ∀ m : Nat, (m : Rat) * u < 1 →
      ratPow (1 + u) m - 1 ≤ highamGamma u m := by
  intro m hmu
  unfold highamGamma
  have hden : 0 < 1 - (m : Rat) * u := by grind
  rw [rat_le_div_iff hden]
  have hmain : ∀ k : Nat, (k : Rat) * u < 1 →
      ratPow (1 + u) k * (1 - (k : Rat) * u) ≤ 1 := by
    intro k hk
    induction k with
    | zero =>
      rw [ratPow_zero]; change (1 : Rat) * (1 - (0 : Rat) * u) ≤ 1; grind
    | succ k ih =>
      have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by simp [Rat.natCast_add]
      rw [hcast] at hk ⊢
      have hk' : (k : Rat) * u < 1 := by grind
      have ihk := ih hk'
      rw [ratPow_succ]
      have hnn : 0 ≤ ratPow (1 + u) k := ratPow_nonneg (by grind) k
      have hfactor : (1 + u) * (1 - ((k : Rat) + 1) * u) ≤ 1 - (k : Rat) * u := by
        have hsq : 0 ≤ ((k : Rat) + 1) * ratSq u := by
          have hk0 : 0 ≤ (k : Rat) := by
            induction k with
            | zero => decide
            | succ j ihj =>
              have : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := by simp [Rat.natCast_add]
              grind
          exact Rat.mul_nonneg (by grind) (ratSq_nonneg u)
        unfold ratSq at hsq; grind
      have hm := Rat.mul_le_mul_of_nonneg_left hfactor hnn
      have hswap : (1 + u) * ratPow (1 + u) k * (1 - ((k : Rat) + 1) * u) =
          ratPow (1 + u) k * ((1 + u) * (1 - ((k : Rat) + 1) * u)) := by grind
      rw [hswap]; grind
  have h1 := hmain m hmu
  grind

/-- Exact strict monotonicity of `f64MagRat` on unsigned 63-bit magnitude words
`< 0x7FF0000000000000`. -/
theorem f64MagRat_lt_of_absBits_lt {a b : BitVec 64}
    (ha : (a &&& 0x7FFFFFFFFFFFFFFF#64).toNat < (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat)
    (_hbFin : f64IsFinite b = true) :
    f64MagRat a < f64MagRat b := by
  have hbits : ∀ x : BitVec 64,
      (x &&& 0x7FFFFFFFFFFFFFFF#64).toNat = f64Exp x * 2 ^ 52 + f64Mant x := by
    intro x
    unfold f64Exp f64Mant
    have h1 : (x &&& 0x7FFFFFFFFFFFFFFF#64).toNat = x.toNat % 2 ^ 63 := by
      have hm : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 := by decide
      rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
    have h2 : (x &&& 0x000FFFFFFFFFFFFF#64).toNat = x.toNat % 2 ^ 52 := by
      have hm : (0x000FFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 52 - 1 := by decide
      rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
    have h3 : ((x >>> 52) &&& 0x7FF#64).toNat = (x.toNat / 2 ^ 52) % 2 ^ 11 := by
      have hm : (0x7FF#64 : BitVec 64).toNat = 2 ^ 11 - 1 := by decide
      rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hm, Nat.and_two_pow_sub_one_eq_mod,
        Nat.shiftRight_eq_div_pow]
    rw [h1, h2, h3]
    have hpow : 2 ^ 63 = 2 ^ 52 * 2 ^ 11 := by decide
    have hdiv : (x.toNat % 2 ^ 63) / 2 ^ 52 = (x.toNat / 2 ^ 52) % 2 ^ 11 := by
      rw [hpow, Nat.mod_mul_right_div_self]
    have hmod : (x.toNat % 2 ^ 63) % 2 ^ 52 = x.toNat % 2 ^ 52 := by
      rw [hpow, Nat.mod_mul_right_mod]
    have hdm := Nat.div_add_mod (x.toNat % 2 ^ 63) (2 ^ 52)
    omega
  have hma_lt : f64Mant a < 2 ^ 52 := by
    unfold f64Mant
    have hm : (0x000FFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 52 - 1 := by decide
    rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  have hmb_lt : f64Mant b < 2 ^ 52 := by
    unfold f64Mant
    have hm : (0x000FFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 52 - 1 := by decide
    rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  rw [hbits a, hbits b] at ha
  have he_le : f64Exp a ≤ f64Exp b := by omega
  unfold f64MagRat; dsimp only
  rcases Nat.eq_or_lt_of_le he_le with heq | hlt
  · have hmlt : f64Mant a < f64Mant b := by omega
    rw [heq]
    by_cases hb0 : f64Exp b == 0
    · simp only [hb0, ↓reduceIte]
      have hcast : (f64Mant a : Rat) < (f64Mant b : Rat) := (Rat.natCast_lt_natCast).mpr hmlt
      have hm := rat_mul_pos (by grind : 0 < (f64Mant b : Rat) - (f64Mant a : Rat))
        (pow2Z_pos (-1074))
      grind
    · simp only [hb0, Bool.false_eq_true, ↓reduceIte]
      have hcast : ((2 ^ 52 + f64Mant a : Nat) : Rat) < ((2 ^ 52 + f64Mant b : Nat) : Rat) :=
        (Rat.natCast_lt_natCast).mpr (by omega)
      have hm := rat_mul_pos
        (by grind : 0 < ((2 ^ 52 + f64Mant b : Nat) : Rat) - ((2 ^ 52 + f64Mant a : Nat) : Rat))
        (pow2Z_pos ((f64Exp b : Int) - 1075))
      grind
  · have hbne : (f64Exp b == 0) = false := by
      simp only [beq_eq_false_iff_ne]; omega
    simp only [hbne, Bool.false_eq_true, ↓reduceIte]
    have hp52 : ∀ k : Nat, pow2Nat k = ((2 ^ k : Nat) : Rat) := fun k => by
      induction k with
      | zero => rfl
      | succ m ih =>
        change 2 * pow2Nat m = ((2 ^ (m + 1) : Nat) : Rat)
        rw [ih, Nat.pow_succ, Rat.natCast_mul]; grind
    by_cases ha0 : f64Exp a == 0
    · simp only [ha0, ↓reduceIte]
      have hlt52 : (f64Mant a : Rat) < ((2 ^ 52 : Nat) : Rat) :=
        (Rat.natCast_lt_natCast).mpr hma_lt
      have hle_b : ((2 ^ 52 : Nat) : Rat) ≤ ((2 ^ 52 + f64Mant b : Nat) : Rat) :=
        (Rat.natCast_le_natCast).mpr (Nat.le_add_right _ _)
      have hpow_le : pow2Z (-1074) ≤ pow2Z ((f64Exp b : Int) - 1075) :=
        pow2Z_le_of_le (by omega)
      have h1 : (f64Mant a : Rat) * pow2Z (-1074) < ((2 ^ 52 : Nat) : Rat) * pow2Z (-1074) := by
        have hm := rat_mul_pos (by grind : 0 < ((2 ^ 52 : Nat) : Rat) - (f64Mant a : Rat))
          (pow2Z_pos (-1074))
        grind
      have h2 := Rat.mul_le_mul_of_nonneg_right hle_b (Rat.le_of_lt (pow2Z_pos (-1074)))
      have h3 := Rat.mul_le_mul_of_nonneg_left hpow_le
        ((Rat.natCast_le_natCast).mpr (Nat.zero_le _) :
          (0 : Rat) ≤ ((2 ^ 52 + f64Mant b : Nat) : Rat))
      grind
    · simp only [ha0, Bool.false_eq_true, ↓reduceIte]
      have hlt53 : ((2 ^ 52 + f64Mant a : Nat) : Rat) < ((2 ^ 53 : Nat) : Rat) :=
        (Rat.natCast_lt_natCast).mpr (by omega)
      have h53_eq : ((2 ^ 53 : Nat) : Rat) = 2 * ((2 ^ 52 : Nat) : Rat) := by
        have : 2 ^ 53 = 2 * 2 ^ 52 := by decide
        rw [this, Rat.natCast_mul]; rfl
      have h1 : ((2 ^ 52 + f64Mant a : Nat) : Rat) * pow2Z ((f64Exp a : Int) - 1075) <
          ((2 ^ 52 : Nat) : Rat) * pow2Z (((f64Exp a : Int) - 1075) + 1) := by
        rw [pow2Z_add_one]
        have hm := rat_mul_pos
          (by grind : 0 < ((2 ^ 53 : Nat) : Rat) - ((2 ^ 52 + f64Mant a : Nat) : Rat))
          (pow2Z_pos ((f64Exp a : Int) - 1075))
        rw [h53_eq] at hm; grind
      have hpow_le : pow2Z (((f64Exp a : Int) - 1075) + 1) ≤ pow2Z ((f64Exp b : Int) - 1075) :=
        pow2Z_le_of_le (by omega)
      have hle_b : ((2 ^ 52 : Nat) : Rat) ≤ ((2 ^ 52 + f64Mant b : Nat) : Rat) :=
        (Rat.natCast_le_natCast).mpr (Nat.le_add_right _ _)
      have h2 := Rat.mul_le_mul_of_nonneg_right hle_b
        (Rat.le_of_lt (pow2Z_pos (((f64Exp a : Int) - 1075) + 1)))
      have h3 := Rat.mul_le_mul_of_nonneg_left hpow_le
        ((Rat.natCast_le_natCast).mpr (Nat.zero_le _) :
          (0 : Rat) ≤ ((2 ^ 52 + f64Mant b : Nat) : Rat))
      grind

/-- Exact bit-level strict inequality for `f64NextUp`: whenever both `b` and `f64NextUp b` are
finite, `f64ValRat b < f64ValRat (f64NextUp b)`. -/
public theorem f64ValRat_lt_nextUp {b : BitVec 64}
    (hbFin : f64IsFinite b = true) (hnextFin : f64IsFinite (f64NextUp b) = true) :
    f64ValRat b < f64ValRat (f64NextUp b) := by
  have hnotNan : ¬(0x7FF0000000000000#64 < (b &&& 0x7FFFFFFFFFFFFFFF#64)) := by
    unfold f64IsFinite at hbFin
    simp only [decide_eq_true_eq] at hbFin
    intro hlt
    have hv1 : ((b >>> 52) &&& 0x7FF#64).toNat < 0x7FF := hbFin
    have hv2 : 0x7FF0000000000000 < (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat := hlt
    have hm1 : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 := by decide
    have hm2 : (0x7FF#64 : BitVec 64).toNat = 2 ^ 11 - 1 := by decide
    rw [BitVec.toNat_and, hm1, Nat.and_two_pow_sub_one_eq_mod] at hv2
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hm2, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow] at hv1
    have hpow : 2 ^ 63 = 2 ^ 52 * 2 ^ 11 := by decide
    have hdiv : (b.toNat % 2 ^ 63) / 2 ^ 52 = (b.toNat / 2 ^ 52) % 2 ^ 11 := by
      rw [hpow, Nat.mod_mul_right_div_self]
    omega
  have hnotInf : (b == 0x7FF0000000000000#64) = false := by
    simp only [beq_eq_false_iff_ne]; intro heq; subst heq; simp [f64IsFinite] at hbFin
  unfold f64NextUp
  simp only [hnotNan, hnotInf, Bool.false_eq_true, ↓reduceIte]
  by_cases hz : (b &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64
  · simp only [hz, ↓reduceIte]
    have hmag0 : f64MagRat b = 0 := by
      have habs0 : (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat = 0 := by
        have := eq_of_beq hz; rw [this]; rfl
      have hm1 : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 := by decide
      rw [BitVec.toNat_and, hm1, Nat.and_two_pow_sub_one_eq_mod] at habs0
      have he0 : f64Exp b = 0 := by
        unfold f64Exp
        have hm2 : (0x7FF#64 : BitVec 64).toNat = 2 ^ 11 - 1 := by decide
        rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hm2, Nat.and_two_pow_sub_one_eq_mod,
          Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ 63 = 2 ^ 52 * 2 ^ 11 := by decide
        have hdiv : (b.toNat % 2 ^ 63) / 2 ^ 52 = (b.toNat / 2 ^ 52) % 2 ^ 11 := by
          rw [hpow, Nat.mod_mul_right_div_self]
        omega
      have hman0 : f64Mant b = 0 := by
        unfold f64Mant
        have hm2 : (0x000FFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 52 - 1 := by decide
        rw [BitVec.toNat_and, hm2, Nat.and_two_pow_sub_one_eq_mod]
        have hpow : 2 ^ 63 = 2 ^ 52 * 2 ^ 11 := by decide
        have hmod : (b.toNat % 2 ^ 63) % 2 ^ 52 = b.toNat % 2 ^ 52 := by
          rw [hpow, Nat.mod_mul_right_mod]
        omega
      unfold f64MagRat; rw [he0, hman0]; simp
    have hb0 : f64ValRat b = 0 := by unfold f64ValRat; rw [hmag0]; split <;> grind
    have h1 : f64ValRat 1#64 = pow2Z (-1074) := by
      unfold f64ValRat f64Sign f64MagRat f64Exp f64Mant; simp
    rw [hb0, h1]; exact pow2Z_pos (-1074)
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    have habsPos : 0 < (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat := by
      by_cases h0 : (b &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64
      · exact absurd (beq_iff_eq.mpr h0) hz
      · have hne : (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat ≠ 0 := fun ht =>
          h0 (BitVec.eq_of_toNat_eq ht)
        omega
    have hm1 : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 := by decide
    have habsMod : ∀ x : BitVec 64, (x &&& 0x7FFFFFFFFFFFFFFF#64).toNat = x.toNat % 2 ^ 63 := by
      intro x; rw [BitVec.toNat_and, hm1, Nat.and_two_pow_sub_one_eq_mod]
    have hsign_iff : ∀ x : BitVec 64, f64Sign x = true ↔ 2 ^ 63 ≤ x.toNat := by
      intro x; unfold f64Sign
      rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hlt64 : x.toNat < 2 ^ 64 := x.isLt
      have hmod : x.toNat / 2 ^ 63 = 0 ∨ x.toNat / 2 ^ 63 = 1 := by omega
      rcases hmod with h0 | h1
      · rw [h0]; simp; omega
      · rw [h1]; simp; omega
    by_cases hs : f64Sign b = true
    · simp only [hs, ↓reduceIte]
      have hbge : 2 ^ 63 ≤ b.toNat := (hsign_iff b).mp hs
      have hlt64 : b.toNat < 2 ^ 64 := b.isLt
      have hpred : (b - 1#64).toNat = b.toNat - 1 := by
        rw [BitVec.toNat_sub]; simp; omega
      have hs' : f64Sign (b - 1#64) = true := by
        rw [hsign_iff, hpred, habsMod b] at *; omega
      have habsLt : ((b - 1#64) &&& 0x7FFFFFFFFFFFFFFF#64).toNat <
          (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat := by
        rw [habsMod (b - 1#64), habsMod b, hpred]
        rw [habsMod b] at habsPos; omega
      have hmlt := f64MagRat_lt_of_absBits_lt habsLt hbFin
      unfold f64ValRat; simp only [hs, hs', ↓reduceIte]; grind
    · have hsf : f64Sign b = false := Bool.eq_false_iff.mpr hs
      simp only [hsf, Bool.false_eq_true, ↓reduceIte]
      have hblt : b.toNat < 2 ^ 63 := by
        by_cases hge : 2 ^ 63 ≤ b.toNat
        · exact absurd ((hsign_iff b).mpr hge) hs
        · omega
      have hsucc : (b + 1#64).toNat = b.toNat + 1 := by
        rw [BitVec.toNat_add]; simp; omega
      have hnextFin' : f64IsFinite (b + 1#64) = true := by
        unfold f64NextUp at hnextFin
        simpa [hnotNan, hnotInf, hz, hsf] using hnextFin
      have hblt_inf : b.toNat + 1 < 0x7FF0000000000000 := by
        unfold f64IsFinite at hnextFin'
        simp only [decide_eq_true_eq] at hnextFin'
        have hv : ((b + 1#64) >>> 52 &&& 0x7FF#64).toNat < 0x7FF := hnextFin'
        have hm2 : (0x7FF#64 : BitVec 64).toNat = 2 ^ 11 - 1 := by decide
        rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hm2, Nat.and_two_pow_sub_one_eq_mod,
          Nat.shiftRight_eq_div_pow, hsucc] at hv
        have hb_fin : b.toNat < 0x7FF0000000000000 := by
          unfold f64IsFinite at hbFin
          simp only [decide_eq_true_eq] at hbFin
          have hb1 : (b >>> 52 &&& 0x7FF#64).toNat < 0x7FF := hbFin
          rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hm2, Nat.and_two_pow_sub_one_eq_mod,
            Nat.shiftRight_eq_div_pow] at hb1
          omega
        omega
      have hs' : f64Sign (b + 1#64) = false := by
        by_cases hst : f64Sign (b + 1#64) = true
        · have := (hsign_iff (b + 1#64)).mp hst; rw [hsucc] at this; omega
        · exact Bool.eq_false_iff.mpr hst
      have habsLt : (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat <
          ((b + 1#64) &&& 0x7FFFFFFFFFFFFFFF#64).toNat := by
        rw [habsMod b, habsMod (b + 1#64), hsucc]; omega
      have hmlt := f64MagRat_lt_of_absBits_lt habsLt hnextFin'
      unfold f64ValRat; simp only [hsf, hs', Bool.false_eq_true, ↓reduceIte]; exact hmlt

/-- Exact bit-level strict inequality for `f64NextDn`: whenever both `b` and `f64NextDn b` are
finite, `f64ValRat (f64NextDn b) < f64ValRat b`. -/
public theorem f64NextDn_lt_valRat {b : BitVec 64}
    (hbFin : f64IsFinite b = true) (hprevFin : f64IsFinite (f64NextDn b) = true) :
    f64ValRat (f64NextDn b) < f64ValRat b := by
  have hfinNeg : ∀ x : BitVec 64, f64IsFinite (x ^^^ 0x8000000000000000#64) = f64IsFinite x := by
    intro x; unfold f64IsFinite
    have hbit : ((x ^^^ 0x8000000000000000#64) >>> 52 &&& 0x7FF#64) = (x >>> 52 &&& 0x7FF#64) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases h11 : i < 11
      · have h0 : (0x8000000000000000#64 : BitVec 64).getLsbD (52 + i) = false := by
          have hlt : 52 + i < 63 := by omega
          have heq : (0x8000000000000000 : Nat) = 2 ^ 63 := by decide
          rw [BitVec.getLsbD_ofNat, heq, Nat.testBit_two_pow]
          simp [Nat.ne_of_gt hlt]
        simp [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, h0]
      · have h0 : (0x7FF#64 : BitVec 64).getLsbD i = false := by
          have : (0x7FF : Nat) < 2 ^ 11 := by decide
          exact Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [BitVec.getLsbD_and, h0]
    rw [hbit]
  have hnbFin : f64IsFinite (b ^^^ 0x8000000000000000#64) = true := by rw [hfinNeg]; exact hbFin
  have hnuFin : f64IsFinite (f64NextUp (b ^^^ 0x8000000000000000#64)) = true := by
    unfold f64NextDn at hprevFin; rwa [hfinNeg] at hprevFin
  have hlt := f64ValRat_lt_nextUp hnbFin hnuFin
  unfold f64NextDn
  rw [f64ValRat_neg] at hlt
  rw [f64ValRat_neg]
  grind

/-- **Complete Zero-MXCSR `f64NextDn`/`f64NextUp` Outward-Enclosure Theorem (`<= std3`):**
For ANY exact rational `x` and ANY finite nearest `binary64` `z`, if `f64NextDn z` and
`f64NextUp z` are finite, then `f64ValRat (f64NextDn z) ≤ x ≤ f64ValRat (f64NextUp z)`! -/
public theorem nearest_bracketed_by_nextDn_nextUp {x : Rat} {z : BitVec 64}
    (hnear : IsNearestF64 x z)
    (hdnFin : f64IsFinite (f64NextDn z) = true)
    (hupFin : f64IsFinite (f64NextUp z) = true) :
    f64ValRat (f64NextDn z) ≤ x ∧ x ≤ f64ValRat (f64NextUp z) :=
  nearest_bracketed_by_neighbors hnear hdnFin (f64NextDn_lt_valRat hnear.1 hdnFin)
    hupFin (f64ValRat_lt_nextUp hnear.1 hupFin)

/-- Abstract mixed-error RN-even rounding predicate (`|fl(x) - x| ≤ u|x| + η`, matching
`binary64` with `u = 2^-53`, `η = 2^-1075` uniformly across normals and subnormals). -/
@[expose] public def MixedRnErr (u eta exact approx : Rat) : Prop :=
  (approx - exact).abs ≤ u * exact.abs + eta

/-- Exact subnormal-safe Higham dot-product accumulation constant `c_k`. -/
@[expose] public def subnormCoeff (u : Rat) : Nat → Rat
  | 0 => 0
  | k + 1 => (1 + u) * subnormCoeff u k + (2 + u)

public theorem subnormCoeff_nonneg {u : Rat} (hu : 0 ≤ u) : ∀ k, 0 ≤ subnormCoeff u k
  | 0 => by unfold subnormCoeff; decide
  | k + 1 => by
    unfold subnormCoeff
    have ih := subnormCoeff_nonneg hu k
    have hm := Rat.mul_nonneg (by grind : 0 ≤ 1 + u) ih
    grind

/-- **Higham Subnormal-Safe Deterministic Dot-Product Enclosure Theorem (`<= std3`):**
For ANY `n`-element vectors `a b : Nat → Rat` and ANY running rounded products `p_i ≈ a_i * b_i`
and prefix sums `s_{k+1} ≈ s_k + p_k` satisfying the all-range mixed RN error bound
`MixedRnErr u eta`:
$$|s_n - \sum_{i < n} a_i b_i| \le \big((1 + u)^{n+1} - 1\big)\sum_{i < n}|a_i b_i|
  + \mathrm{subnormCoeff}(u, n)\,\eta.$$
When `(n + 1) * u < 1`, combining with `one_add_pow_sub_one_le_gamma` immediately gives the
closed-form Higham enclosure `γ_{n+1}(u) · |a|ᵀ|b| + subnormCoeff(u, n) · η`! -/
public theorem higham_dot_mixed_error {u eta : Rat} (hu : 0 ≤ u) (_heta : 0 ≤ eta)
    (a b p s : Nat → Rat) (hs0 : s 0 = 0)
    (hp : ∀ i, MixedRnErr u eta (a i * b i) (p i))
    (hs : ∀ k, MixedRnErr u eta (s k + p k) (s (k + 1))) :
    ∀ k : Nat,
      let exactSum := (List.range k).foldl (fun acc i => acc + a i * b i) 0
      let absSum := (List.range k).foldl (fun acc i => acc + (a i * b i).abs) 0
      (s k - exactSum).abs ≤ (ratPow (1 + u) (k + 1) - 1) * absSum + subnormCoeff u k * eta := by
  have fold_range_succ : ∀ (f : Nat → Rat) (k : Nat),
      (List.range (k + 1)).foldl (fun acc i => acc + f i) 0 =
        (List.range k).foldl (fun acc i => acc + f i) 0 + f k := fun f k => by
    rw [List.range_succ, List.foldl_append]; simp
  have absSum_nonneg : ∀ k : Nat,
      0 ≤ (List.range k).foldl (fun acc i => acc + (a i * b i).abs) 0 := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [fold_range_succ]; have := rat_abs_nonneg (a k * b k); grind
  have exactSum_abs_le : ∀ k : Nat,
      ((List.range k).foldl (fun acc i => acc + a i * b i) 0).abs ≤
        (List.range k).foldl (fun acc i => acc + (a i * b i).abs) 0 := fun k => by
    induction k with
    | zero => simp [rat_abs_eq]
    | succ k ih =>
      rw [fold_range_succ, fold_range_succ]
      have htri := rat_abs_add_le
        ((List.range k).foldl (fun acc i => acc + a i * b i) 0) (a k * b k)
      grind
  intro k
  induction k with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, hs0]
    unfold subnormCoeff
    have h0 : ((0 : Rat) - 0).abs = 0 := by
      have hz : (0 : Rat) - 0 = 0 := by grind
      rw [hz, rat_abs_eq]; decide
    rw [h0]; grind
  | succ k ih =>
    dsimp only at ih ⊢
    rw [fold_range_succ (fun i => a i * b i) k, fold_range_succ (fun i => (a i * b i).abs) k]
    let P := (List.range k).foldl (fun acc i => acc + a i * b i) 0
    let A := (List.range k).foldl (fun acc i => acc + (a i * b i).abs) 0
    let ab := a k * b k
    change (s (k + 1) - (P + ab)).abs ≤
      (ratPow (1 + u) (k + 1 + 1) - 1) * (A + ab.abs) + subnormCoeff u (k + 1) * eta
    change (s k - P).abs ≤ (ratPow (1 + u) (k + 1) - 1) * A + subnormCoeff u k * eta at ih
    have hPabs : P.abs ≤ A := exactSum_abs_le k
    have hAnn : 0 ≤ A := absSum_nonneg k
    have habnn : 0 ≤ ab.abs := rat_abs_nonneg ab
    have hpk := hp k
    have hsk := hs k
    unfold MixedRnErr at hpk hsk
    -- |p k| ≤ (1 + u) |ab| + eta
    have hp_abs : (p k).abs ≤ (1 + u) * ab.abs + eta := by
      have h1 := rat_abs_add_le (p k - ab) ab
      have heq : p k - ab + ab = p k := by grind
      rw [heq] at h1; grind
    -- |s k| ≤ |s k - P| + |P| ≤ |s k - P| + A
    have hs_abs : (s k).abs ≤ (s k - P).abs + A := by
      have h1 := rat_abs_add_le (s k - P) P
      have heq : s k - P + P = s k := by grind
      rw [heq] at h1; grind
    -- |s k + p k| ≤ |s k| + |p k|
    have hsp_abs : (s k + p k).abs ≤ (s k - P).abs + A + (1 + u) * ab.abs + eta := by
      have h1 := rat_abs_add_le (s k) (p k); grind
    -- Triangle inequality for |s (k+1) - (P + ab)|
    have htri : (s (k + 1) - (P + ab)).abs ≤
        (s (k + 1) - (s k + p k)).abs + (s k - P).abs + (p k - ab).abs := by
      have h1 := rat_abs_add_le (s (k + 1) - (s k + p k)) ((s k - P) + (p k - ab))
      have h2 := rat_abs_add_le (s k - P) (p k - ab)
      have heq : s (k + 1) - (s k + p k) + (s k - P + (p k - ab)) = s (k + 1) - (P + ab) := by
        grind
      rw [heq] at h1; grind
    have hu_sp := Rat.mul_le_mul_of_nonneg_left hsp_abs hu
    have h1u_ih := Rat.mul_le_mul_of_nonneg_left ih (by grind : 0 ≤ 1 + u)
    -- (1 + u)^2 - 1 ≤ (1 + u)^(k+2) - 1
    have hpow2 : (1 + u) * (1 + u) ≤ ratPow (1 + u) (k + 2) := by
      have hmono : ∀ m : Nat, ratPow (1 + u) 2 ≤ ratPow (1 + u) (m + 2) := fun m => by
        induction m with
        | zero => exact Rat.le_refl
        | succ m ihm =>
          have hstep : m + 1 + 2 = (m + 2) + 1 := by omega
          rw [hstep, ratPow_succ]
          have hnn := ratPow_nonneg (by grind : 0 ≤ 1 + u) (m + 2)
          have hm := Rat.mul_le_mul_of_nonneg_right (by grind : 1 ≤ 1 + u) hnn
          have h1 : 1 * ratPow (1 + u) (m + 2) = ratPow (1 + u) (m + 2) := by
            generalize ratPow (1 + u) (m + 2) = x; grind
          rw [h1] at hm
          exact Rat.le_trans ihm hm
      have h2 : ratPow (1 + u) 2 = (1 + u) * (1 + u) := by
        rw [ratPow_succ, ratPow_succ, ratPow_zero]; grind
      rw [← h2]; exact hmono k
    have hab_bound : (u * (1 + u) + u) * ab.abs ≤ (ratPow (1 + u) (k + 2) - 1) * ab.abs := by
      have hcoef : u * (1 + u) + u ≤ ratPow (1 + u) (k + 2) - 1 := by
        have heq : (1 + u) * (1 + u) - 1 = u * (1 + u) + u := by grind
        rw [← heq]; grind
      exact Rat.mul_le_mul_of_nonneg_right hcoef habnn
    have hpow_step : (1 + u) * (ratPow (1 + u) (k + 1) - 1) + u =
        ratPow (1 + u) (k + 2) - 1 := by
      have aux : ∀ a x : Rat, (1 + a) * (x - 1) + a = (1 + a) * x - 1 := fun _ _ => by grind
      rw [aux, ← ratPow_succ]
    have hsub_step : subnormCoeff u (k + 1) = (1 + u) * subnormCoeff u k + (2 + u) := rfl
    rw [hsub_step]
    have hcomb : (s (k + 1) - (P + ab)).abs ≤
        (1 + u) * (s k - P).abs + u * A + (u * (1 + u) + u) * ab.abs + (2 + u) * eta := by
      have hm := Rat.mul_le_mul_of_nonneg_left hsp_abs hu
      have hstep1 : (s (k + 1) - (s k + p k)).abs ≤
          u * ((s k - P).abs + A + (1 + u) * ab.abs + eta) + eta := by
        have hsum : u * (s k + p k).abs + eta ≤
            u * ((s k - P).abs + A + (1 + u) * ab.abs + eta) + eta := by grind
        exact Rat.le_trans hsk hsum
      have hstep2 : (s (k + 1) - (s k + p k)).abs + (s k - P).abs + (p k - ab).abs ≤
          (u * ((s k - P).abs + A + (1 + u) * ab.abs + eta) + eta) +
            (s k - P).abs + (u * ab.abs + eta) := by
        have h1 := hstep1; have h2 := hpk; grind
      have hstep3 := Rat.le_trans htri hstep2
      have hring : (u * ((s k - P).abs + A + (1 + u) * ab.abs + eta) + eta) +
            (s k - P).abs + (u * ab.abs + eta) =
          (1 + u) * (s k - P).abs + u * A + (u * (1 + u) + u) * ab.abs + (2 + u) * eta := by
        grind
      rwa [hring] at hstep3
    have hAcomb : (1 + u) * ((ratPow (1 + u) (k + 1) - 1) * A + subnormCoeff u k * eta) +
        u * A = (ratPow (1 + u) (k + 2) - 1) * A + (1 + u) * subnormCoeff u k * eta := by
      calc (1 + u) * ((ratPow (1 + u) (k + 1) - 1) * A + subnormCoeff u k * eta) + u * A
          = ((1 + u) * (ratPow (1 + u) (k + 1) - 1) + u) * A +
              (1 + u) * subnormCoeff u k * eta := by grind
        _ = (ratPow (1 + u) (k + 2) - 1) * A + (1 + u) * subnormCoeff u k * eta := by
            rw [hpow_step]
    have hres : (s (k + 1) - (P + ab)).abs ≤
        (ratPow (1 + u) (k + 2) - 1) * A + (ratPow (1 + u) (k + 2) - 1) * ab.abs +
        ((1 + u) * subnormCoeff u k + (2 + u)) * eta := by
      have hle1 : (1 + u) * (s k - P).abs + u * A + (u * (1 + u) + u) * ab.abs + (2 + u) * eta ≤
          (1 + u) * ((ratPow (1 + u) (k + 1) - 1) * A + subnormCoeff u k * eta) +
            u * A + (ratPow (1 + u) (k + 2) - 1) * ab.abs + (2 + u) * eta := by
        have h1 : (1 + u) * (s k - P).abs + u * A ≤
            (1 + u) * ((ratPow (1 + u) (k + 1) - 1) * A + subnormCoeff u k * eta) + u * A := by
          have := h1u_ih; grind
        have h2 := hab_bound
        grind
      have hle2 := Rat.le_trans hcomb hle1
      rw [hAcomb] at hle2
      have heq : (ratPow (1 + u) (k + 2) - 1) * A + (1 + u) * subnormCoeff u k * eta +
          (ratPow (1 + u) (k + 2) - 1) * ab.abs + (2 + u) * eta =
          (ratPow (1 + u) (k + 2) - 1) * A + (ratPow (1 + u) (k + 2) - 1) * ab.abs +
          ((1 + u) * subnormCoeff u k + (2 + u)) * eta := by grind
      rwa [heq] at hle2
    have hdist : (ratPow (1 + u) (k + 2) - 1) * (A + ab.abs) =
        (ratPow (1 + u) (k + 2) - 1) * A + (ratPow (1 + u) (k + 2) - 1) * ab.abs := by grind
    rw [hdist]; exact hres

/-- **Closed-Form Higham Dot-Product Theorem (`<= std3`):**
For `(n + 1) * u < 1`,
`|s_n - aᵀb| ≤ γ_{n+1}(u) · |a|ᵀ|b| + subnormCoeff(u, n) · η`. -/
public theorem higham_dot_gamma_error {u eta : Rat} (hu : 0 ≤ u) (heta : 0 ≤ eta)
    (a b p s : Nat → Rat) (hs0 : s 0 = 0)
    (hp : ∀ i, MixedRnErr u eta (a i * b i) (p i))
    (hs : ∀ k, MixedRnErr u eta (s k + p k) (s (k + 1)))
    (n : Nat) (hnu : ((n + 1 : Nat) : Rat) * u < 1) :
    let exactSum := (List.range n).foldl (fun acc i => acc + a i * b i) 0
    let absSum := (List.range n).foldl (fun acc i => acc + (a i * b i).abs) 0
    (s n - exactSum).abs ≤ highamGamma u (n + 1) * absSum + subnormCoeff u n * eta := by
  have hAnn : ∀ m : Nat, 0 ≤ (List.range m).foldl (fun acc i => acc + (a i * b i).abs) 0 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
      have hab := rat_abs_nonneg (a k * b k)
      grind
  have h1 := higham_dot_mixed_error hu heta a b p s hs0 hp hs n
  have hgam := one_add_pow_sub_one_le_gamma hu (n + 1) hnu
  have hmul := Rat.mul_le_mul_of_nonneg_right hgam (hAnn n)
  dsimp only at h1 ⊢
  grind

end

end LeanQbe.T.Examples.NumOpt.Spec
