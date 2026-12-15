/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Query.Ref.ValidMap2D
public import LeanQbe.T.Examples.BRep.Query.Ref.Cad2DCert
public import LeanQbe.T.Examples.BRep.Query.Proofs.ValidMap2DProofs
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Pure Mathematical Soundness Proofs for Phase 3d 2D Algebraic CAD Certifier
  (`BRep/Query/Proofs/Cad2DCertMath.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `0` `maxHeartbeats`, `100%` `#assert_std3`) mathematical
soundness theorems backing the pure-GPR Extended C0 2D CAD certifier (`Cad2DCert.lean`):
1. **Exact Outward-Rounded Dyadic Arithmetic**: `cad2dDivFloor2s_sound`, `cad2dDivCeil2s_sound`,
   `cad2dPowLo_sound`, `cad2dPowHi_sound`, `cad2dIvMulLo_sound`, `cad2dIvMulHi_sound`.
2. **Bivariate Polynomial Interval Evaluator (`evalBivIv_sound`)**: zero false positives —
   `STRICT_POS (+1)` proves `∀ (x, y) ∈ box, P(x, y) > 0`; `STRICT_NEG (-1)` proves `< 0`.
3. **2D Box Sign-Invariance (`boxSignInv_no_barrier_zeros`)**: proves zero barrier crossings
   and exact sign invariance across every closed 2D box cell.
4. **McCallum/Collins 1D Vertical Fiber Lift (`fiberLift_sector_sign_invariant`)**: proves
   exact vertical coverage, strict non-vanishing & sign constancy on every `SECTOR` span,
   constructive real root existence via IVT (`evalSlicePoly_ivt`) inside every `ROOT` bracket,
   non-vanishing of all other barriers across each bracket, and strict root ordering.
5. **Exact 2D Quadtree / Grid Partition (`quadtreeCover_exact_partition`)**: proves by exact
   coordinate-grid refinement & area-sum equality that boundary containment + pairwise interior
   non-overlap + exact area sum implies EVERY real point `(x, y) ∈ [X0/2^s, X1/2^s] × [Y0/2^s,
   Y1/2^s]` is covered by a leaf, every `VALID` leaf is barrier-free & satisfies all signed
   constraints everywhere, and every `INVALID` leaf has a certified violating witness point.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Query.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Query.Ref

/-! ## 1. Basic `CReal` & Dyadic Arithmetic Helpers -/

private theorem ite_true_eq {c : Prop} [Decidable c] {α : Type} {a b : α} (h : c) :
    (if c then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem ite_false_eq {c : Prop} [Decidable c] {α : Type} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  split
  · contradiction
  · rfl

private theorem two_pow_pos_nat (s : Nat) : 0 < 2 ^ s :=
  Nat.pow_pos (by decide : 0 < 2)

private theorem two_pow_pos_rat (s : Nat) : (0 : Rat) < ((2 ^ s : Nat) : Rat) :=
  Rat.natCast_lt_natCast.mpr (two_pow_pos_nat s)

private theorem two_pow_ne_zero_rat (s : Nat) : ((2 ^ s : Nat) : Rat) ≠ 0 := by
  have h := two_pow_pos_rat s; grind

private theorem rat_div_le_div_iff {a b d : Rat} (hd : (0 : Rat) < d) :
    a / d ≤ b / d ↔ a ≤ b := by
  have hdne : d ≠ 0 := by grind
  have hinv : (0 : Rat) < d⁻¹ := Rat.inv_pos.mpr hd
  constructor
  · intro h
    have h1 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hd)
    have ha : (a / d) * d = a := by rw [Rat.div_def]; grind
    have hb : (b / d) * d = b := by rw [Rat.div_def]; grind
    rwa [ha, hb] at h1
  · intro h
    rw [Rat.div_def, Rat.div_def]
    exact Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hinv)

private theorem rat_div_lt_div_iff {a b d : Rat} (hd : (0 : Rat) < d) :
    a / d < b / d ↔ a < b := by
  have hdne : d ≠ 0 := by grind
  have hinv : (0 : Rat) < d⁻¹ := Rat.inv_pos.mpr hd
  constructor
  · intro h
    have h1 := Rat.mul_lt_mul_of_pos_right h hd
    have ha : (a / d) * d = a := by rw [Rat.div_def]; grind
    have hb : (b / d) * d = b := by rw [Rat.div_def]; grind
    rwa [ha, hb] at h1
  · intro h
    rw [Rat.div_def, Rat.div_def]
    exact Rat.mul_lt_mul_of_pos_right h hinv

private theorem dyadic_le_iff (a b : Int) (s : Nat) :
    cad2dDyadicReal a s ≤ cad2dDyadicReal b s ↔ a ≤ b := by
  unfold cad2dDyadicReal
  rw [CReal.ofRat_le_iff, rat_div_le_div_iff (two_pow_pos_rat s), Rat.intCast_le_intCast]

private theorem dyadic_lt_iff (a b : Int) (s : Nat) :
    cad2dDyadicReal a s < cad2dDyadicReal b s ↔ a < b := by
  unfold cad2dDyadicReal
  rw [CReal.ofRat_lt_iff, rat_div_lt_div_iff (two_pow_pos_rat s), Rat.intCast_lt_intCast]

private theorem dyadic_zero (s : Nat) : cad2dDyadicReal 0 s = (0 : CReal) := by
  unfold cad2dDyadicReal
  have hdne := two_pow_ne_zero_rat s
  have h : ((0 : Int) : Rat) / ((2 ^ s : Nat) : Rat) = (0 : Rat) := by grind
  rw [h, CReal.ofRat_zero]

private theorem dyadic_one (s : Nat) :
    cad2dDyadicReal ((2 ^ s : Nat) : Int) s = (1 : CReal) := by
  unfold cad2dDyadicReal
  have hdne := two_pow_ne_zero_rat s
  have h : (((2 ^ s : Nat) : Int) : Rat) / ((2 ^ s : Nat) : Rat) = (1 : Rat) := by grind
  rw [h]; rfl

private theorem dyadic_neg (a : Int) (s : Nat) :
    cad2dDyadicReal (-a) s = -cad2dDyadicReal a s := by
  unfold cad2dDyadicReal
  rw [← CReal.ofRat_neg]; congr 1
  have hdne := two_pow_ne_zero_rat s; grind

private theorem dyadic_add (a b : Int) (s : Nat) :
    cad2dDyadicReal (a + b) s = cad2dDyadicReal a s + cad2dDyadicReal b s := by
  unfold cad2dDyadicReal
  rw [← CReal.ofRat_add]; congr 1
  have hdne := two_pow_ne_zero_rat s; grind

private theorem dyadic_mul_int (c a : Int) (s : Nat) :
    CReal.ofRat (c : Rat) * cad2dDyadicReal a s = cad2dDyadicReal (c * a) s := by
  unfold cad2dDyadicReal
  rw [← CReal.ofRat_mul]; congr 1
  have hdne := two_pow_ne_zero_rat s; grind

private theorem dyadic_mul_eq_rat (a b : Int) (s : Nat) :
    cad2dDyadicReal a s * cad2dDyadicReal b s =
      CReal.ofRat (((a * b : Int) : Rat) / (((2 ^ s : Nat) : Rat) * ((2 ^ s : Nat) : Rat))) := by
  unfold cad2dDyadicReal
  rw [← CReal.ofRat_mul]; congr 1
  have hdne := two_pow_ne_zero_rat s; grind

private theorem dyadic_le_of_mul_two_pow_le {r p : Int} {s : Nat}
    (h : r * ((2 ^ s : Nat) : Int) ≤ p) :
    cad2dDyadicReal r s ≤
      CReal.ofRat ((p : Rat) / (((2 ^ s : Nat) : Rat) * ((2 ^ s : Nat) : Rat))) := by
  unfold cad2dDyadicReal
  rw [CReal.ofRat_le_iff]
  have hd : (0 : Rat) < ((2 ^ s : Nat) : Rat) := two_pow_pos_rat s
  have hdne := two_pow_ne_zero_rat s
  have h1 : (r : Rat) * ((2 ^ s : Nat) : Rat) ≤ (p : Rat) := by
    have := Rat.intCast_le_intCast.mpr h
    simpa [Rat.intCast_mul] using this
  have heq : (r : Rat) / ((2 ^ s : Nat) : Rat) =
      ((r : Rat) * ((2 ^ s : Nat) : Rat)) / (((2 ^ s : Nat) : Rat) * ((2 ^ s : Nat) : Rat)) := by
    grind
  rw [heq]
  exact (rat_div_le_div_iff (Rat.mul_pos hd hd)).mpr h1

private theorem le_dyadic_of_le_mul_two_pow {p r : Int} {s : Nat}
    (h : p ≤ r * ((2 ^ s : Nat) : Int)) :
    CReal.ofRat ((p : Rat) / (((2 ^ s : Nat) : Rat) * ((2 ^ s : Nat) : Rat))) ≤
      cad2dDyadicReal r s := by
  unfold cad2dDyadicReal
  rw [CReal.ofRat_le_iff]
  have hd : (0 : Rat) < ((2 ^ s : Nat) : Rat) := two_pow_pos_rat s
  have hdne := two_pow_ne_zero_rat s
  have h1 : (p : Rat) ≤ (r : Rat) * ((2 ^ s : Nat) : Rat) := by
    have := Rat.intCast_le_intCast.mpr h
    simpa [Rat.intCast_mul] using this
  have heq : (r : Rat) / ((2 ^ s : Nat) : Rat) =
      ((r : Rat) * ((2 ^ s : Nat) : Rat)) / (((2 ^ s : Nat) : Rat) * ((2 ^ s : Nat) : Rat)) := by
    grind
  rw [heq]
  exact (rat_div_le_div_iff (Rat.mul_pos hd hd)).mpr h1

/-! ## 2. Outward-Rounded Dyadic Division, Power, & Multiplication Soundness -/

private theorem nat_div_mul_le_int (n d : Nat) :
    ((n / d : Nat) : Int) * (d : Int) ≤ (n : Int) := by
  have h : (n / d) * d ≤ n := Nat.div_mul_le_self n d
  exact Int.ofNat_le.mpr h

private theorem nat_le_ceil_div_mul_int (n d : Nat) (hd : 0 < d) :
    (n : Int) ≤ (((n + (d - 1)) / d : Nat) : Int) * (d : Int) := by
  have hdm : d * ((n + (d - 1)) / d) + (n + (d - 1)) % d = n + (d - 1) :=
    Nat.div_add_mod (n + (d - 1)) d
  have hlt : (n + (d - 1)) % d < d := Nat.mod_lt _ hd
  have h : n ≤ ((n + (d - 1)) / d) * d := by
    rw [Nat.mul_comm] at hdm; omega
  exact Int.ofNat_le.mpr h

/-- Exact floor-rounding soundness for `cad2dDivFloor2s`. -/
public theorem cad2dDivFloor2s_sound {p : Int} {s : Nat}
    (hs : s ≤ cad2dMaxShift) (hlo : -cad2dMaxProd ≤ p) (hhi : p ≤ cad2dMaxProd) :
    cad2dDivFloor2s p s * ((2 ^ s : Nat) : Int) ≤ p := by
  unfold cad2dDivFloor2s
  have hguard : (s > cad2dMaxShift || p < -cad2dMaxProd || p > cad2dMaxProd) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [hguard, Bool.false_eq_true, ↓reduceIte]
  by_cases hs0 : s = 0
  · subst hs0; simp
  · have hbe : (s == 0) = false := beq_false_of_ne hs0
    simp only [hbe, Bool.false_eq_true, ↓reduceIte]
    have hd : 0 < 2 ^ s := two_pow_pos_nat s
    split
    · rename_i hp
      have h1 := nat_div_mul_le_int p.toNat (2 ^ s)
      have h2 : (p.toNat : Int) = p := Int.toNat_of_nonneg hp
      omega
    · rename_i hp
      have h1 := nat_le_ceil_div_mul_int (-p).toNat (2 ^ s) hd
      have h2 : ((-p).toNat : Int) = -p := Int.toNat_of_nonneg (by omega)
      rw [Int.neg_mul]; omega

/-- Exact ceil-rounding soundness for `cad2dDivCeil2s`. -/
public theorem cad2dDivCeil2s_sound {p : Int} {s : Nat}
    (hs : s ≤ cad2dMaxShift) (hlo : -cad2dMaxProd ≤ p) (hhi : p ≤ cad2dMaxProd) :
    p ≤ cad2dDivCeil2s p s * ((2 ^ s : Nat) : Int) := by
  unfold cad2dDivCeil2s
  have hguard : (s > cad2dMaxShift || p < -cad2dMaxProd || p > cad2dMaxProd) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [hguard, Bool.false_eq_true, ↓reduceIte]
  by_cases hs0 : s = 0
  · subst hs0; simp
  · have hbe : (s == 0) = false := beq_false_of_ne hs0
    simp only [hbe, Bool.false_eq_true, ↓reduceIte]
    have hd : 0 < 2 ^ s := two_pow_pos_nat s
    split
    · rename_i hp
      have h1 := nat_le_ceil_div_mul_int p.toNat (2 ^ s) hd
      have h2 : (p.toNat : Int) = p := Int.toNat_of_nonneg hp
      omega
    · rename_i hp
      have h1 := nat_div_mul_le_int (-p).toNat (2 ^ s)
      have h2 : ((-p).toNat : Int) = -p := Int.toNat_of_nonneg (by omega)
      rw [Int.neg_mul]; omega

private theorem cad2dInIvRange_iff (v : Int) :
    cad2dInIvRange v = true ↔ (-cad2dMaxIv ≤ v ∧ v ≤ cad2dMaxIv) := by
  unfold cad2dInIvRange; simp

private theorem cad2dIvErr_not_in_range : cad2dInIvRange cad2dIvErr = false := by
  decide

private theorem cad2dCRealPow_nonneg {x : CReal} (hx : (0 : CReal) ≤ x) (k : Nat) :
    (0 : CReal) ≤ cad2dCRealPow x k := by
  induction k with
  | zero => exact CReal.zero_lt_one.1
  | succ m ih =>
    simp only [cad2dCRealPow]
    have h := CReal.mul_le_mul_of_nonneg_right ih hx
    rwa [CReal.zero_mul] at h

private theorem cad2dCRealPow_mono_nonneg {x y : CReal}
    (hx : (0 : CReal) ≤ x) (hxy : x ≤ y) (k : Nat) :
    cad2dCRealPow x k ≤ cad2dCRealPow y k := by
  induction k with
  | zero => exact CReal.le_refl _
  | succ m ih =>
    simp only [cad2dCRealPow]
    have hy : (0 : CReal) ≤ y := CReal.le_trans hx hxy
    exact CReal.le_trans
      (CReal.mul_le_mul_of_nonneg_right ih hx)
      (CReal.mul_le_mul_of_nonneg_left hxy (cad2dCRealPow_nonneg hy m))

private theorem cad2dCRealPow_neg (x : CReal) (k : Nat) :
    cad2dCRealPow (-x) k = if k % 2 = 0 then cad2dCRealPow x k else -cad2dCRealPow x k := by
  induction k with
  | zero => simp [cad2dCRealPow]
  | succ m ih =>
    simp only [cad2dCRealPow, ih]
    by_cases hm : m % 2 = 0
    · have h1 : (m + 1) % 2 ≠ 0 := by omega
      simp only [hm, h1, ↓reduceIte]; grind
    · have h1 : (m + 1) % 2 = 0 := by omega
      simp only [hm, h1, ↓reduceIte]; grind

private theorem cad2dPowNonnegLoLoop_sound {a : Int} {s : Nat}
    (ha0 : 0 ≤ a) (haMax : a ≤ cad2dMaxIv) (hs : s ≤ cad2dMaxShift) :
    ∀ (k : Nat) (acc : Int) (y x : CReal),
      0 ≤ acc → acc ≤ cad2dMaxIv →
      cad2dDyadicReal acc s ≤ y → cad2dDyadicReal a s ≤ x →
      cad2dInIvRange (cad2dPowNonnegLoLoop a s k acc) = true →
      0 ≤ cad2dPowNonnegLoLoop a s k acc ∧
        cad2dDyadicReal (cad2dPowNonnegLoLoop a s k acc) s ≤ y * cad2dCRealPow x k
  | 0, acc, y, x, hacc0, _, hle, _, _ => by
    simp only [cad2dPowNonnegLoLoop, cad2dCRealPow, CReal.mul_one]
    exact ⟨hacc0, hle⟩
  | k + 1, acc, y, x, hacc0, haccMax, hle, hax, hok => by
    simp only [cad2dPowNonnegLoLoop] at hok ⊢
    let nxt := cad2dDivFloor2s (acc * a) s
    by_cases hbad : (nxt < 0 || nxt > cad2dMaxIv) = true
    · rw [ite_true_eq hbad] at hok; rw [cad2dIvErr_not_in_range] at hok; cases hok
    · have hok' : cad2dInIvRange (cad2dPowNonnegLoLoop a s k nxt) = true := by
        rwa [ite_false_eq hbad] at hok
      rw [ite_false_eq hbad]
      have hnxt0 : 0 ≤ nxt := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad; omega
      have hnxtMax : nxt ≤ cad2dMaxIv := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad; omega
      have hprodLo : -cad2dMaxProd ≤ acc * a := by
        have : 0 ≤ acc * a := Int.mul_nonneg hacc0 ha0
        unfold cad2dMaxProd; omega
      have hprodHi : acc * a ≤ cad2dMaxProd := by
        have h1 : acc * a ≤ cad2dMaxIv * cad2dMaxIv :=
          Int.le_trans (Int.mul_le_mul_of_nonneg_right haccMax ha0)
            (Int.mul_le_mul_of_nonneg_left haMax (by decide : (0 : Int) ≤ cad2dMaxIv))
        exact Int.le_trans h1 (by decide)
      have hfl := cad2dDivFloor2s_sound hs hprodLo hprodHi
      have hdy1 : cad2dDyadicReal nxt s ≤ cad2dDyadicReal acc s * cad2dDyadicReal a s := by
        rw [dyadic_mul_eq_rat]; exact dyadic_le_of_mul_two_pow_le hfl
      have hacc_nn : (0 : CReal) ≤ cad2dDyadicReal acc s := by
        rw [← dyadic_zero s]; exact (dyadic_le_iff 0 acc s).mpr hacc0
      have ha_nn : (0 : CReal) ≤ cad2dDyadicReal a s := by
        rw [← dyadic_zero s]; exact (dyadic_le_iff 0 a s).mpr ha0
      have hy_nn : (0 : CReal) ≤ y := CReal.le_trans hacc_nn hle
      have hdy2 : cad2dDyadicReal acc s * cad2dDyadicReal a s ≤ y * x :=
        CReal.le_trans
          (CReal.mul_le_mul_of_nonneg_right hle ha_nn)
          (CReal.mul_le_mul_of_nonneg_left hax hy_nn)
      have ih := cad2dPowNonnegLoLoop_sound ha0 haMax hs k nxt (y * x) x hnxt0 hnxtMax
        (CReal.le_trans hdy1 hdy2) hax hok'
      refine ⟨ih.1, ?_⟩
      have heq : (y * x) * cad2dCRealPow x k = y * cad2dCRealPow x (k + 1) := by
        have hpow : ∀ n, x * cad2dCRealPow x n = cad2dCRealPow x (n + 1) := by
          intro n; induction n with
          | zero => simp [cad2dCRealPow, CReal.one_mul, CReal.mul_one]
          | succ m ihm =>
            change x * (cad2dCRealPow x m * x) = cad2dCRealPow x (m + 1) * x
            rw [← ihm]; grind
        rw [← hpow k]; grind
      rw [← heq]; exact ih.2

private theorem cad2dPowNonnegHiLoop_sound {a : Int} {s : Nat}
    (ha0 : 0 ≤ a) (haMax : a ≤ cad2dMaxIv) (hs : s ≤ cad2dMaxShift) :
    ∀ (k : Nat) (acc : Int) (y x : CReal),
      0 ≤ acc → acc ≤ cad2dMaxIv →
      (0 : CReal) ≤ y → y ≤ cad2dDyadicReal acc s →
      (0 : CReal) ≤ x → x ≤ cad2dDyadicReal a s →
      cad2dInIvRange (cad2dPowNonnegHiLoop a s k acc) = true →
      0 ≤ cad2dPowNonnegHiLoop a s k acc ∧
        y * cad2dCRealPow x k ≤ cad2dDyadicReal (cad2dPowNonnegHiLoop a s k acc) s
  | 0, acc, y, x, hacc0, _, _, hle, _, _, _ => by
    simp only [cad2dPowNonnegHiLoop, cad2dCRealPow, CReal.mul_one]
    exact ⟨hacc0, hle⟩
  | k + 1, acc, y, x, hacc0, haccMax, hy0, hle, hx0, hxa, hok => by
    simp only [cad2dPowNonnegHiLoop] at hok ⊢
    let nxt := cad2dDivCeil2s (acc * a) s
    by_cases hbad : (nxt < 0 || nxt > cad2dMaxIv) = true
    · rw [ite_true_eq hbad] at hok; rw [cad2dIvErr_not_in_range] at hok; cases hok
    · have hok' : cad2dInIvRange (cad2dPowNonnegHiLoop a s k nxt) = true := by
        rwa [ite_false_eq hbad] at hok
      rw [ite_false_eq hbad]
      have hnxt0 : 0 ≤ nxt := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad; omega
      have hnxtMax : nxt ≤ cad2dMaxIv := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad; omega
      have hprodLo : -cad2dMaxProd ≤ acc * a := by
        have : 0 ≤ acc * a := Int.mul_nonneg hacc0 ha0
        unfold cad2dMaxProd; omega
      have hprodHi : acc * a ≤ cad2dMaxProd := by
        have h1 : acc * a ≤ cad2dMaxIv * cad2dMaxIv :=
          Int.le_trans (Int.mul_le_mul_of_nonneg_right haccMax ha0)
            (Int.mul_le_mul_of_nonneg_left haMax (by decide : (0 : Int) ≤ cad2dMaxIv))
        exact Int.le_trans h1 (by decide)
      have hcl := cad2dDivCeil2s_sound hs hprodLo hprodHi
      have hdy1 : cad2dDyadicReal acc s * cad2dDyadicReal a s ≤ cad2dDyadicReal nxt s := by
        rw [dyadic_mul_eq_rat]; exact le_dyadic_of_le_mul_two_pow hcl
      have hacc_nn : (0 : CReal) ≤ cad2dDyadicReal acc s := by
        rw [← dyadic_zero s]; exact (dyadic_le_iff 0 acc s).mpr hacc0
      have hdy2 : y * x ≤ cad2dDyadicReal acc s * cad2dDyadicReal a s :=
        CReal.le_trans
          (CReal.mul_le_mul_of_nonneg_right hle hx0)
          (CReal.mul_le_mul_of_nonneg_left hxa hacc_nn)
      have hyx0 : (0 : CReal) ≤ y * x := by
        have h := CReal.mul_le_mul_of_nonneg_right hy0 hx0
        rwa [CReal.zero_mul] at h
      have ih := cad2dPowNonnegHiLoop_sound ha0 haMax hs k nxt (y * x) x hnxt0 hnxtMax
        hyx0 (CReal.le_trans hdy2 hdy1) hx0 hxa hok'
      refine ⟨ih.1, ?_⟩
      have heq : (y * x) * cad2dCRealPow x k = y * cad2dCRealPow x (k + 1) := by
        have hpow : ∀ n, x * cad2dCRealPow x n = cad2dCRealPow x (n + 1) := by
          intro n; induction n with
          | zero => simp [cad2dCRealPow, CReal.one_mul, CReal.mul_one]
          | succ m ihm =>
            change x * (cad2dCRealPow x m * x) = cad2dCRealPow x (m + 1) * x
            rw [← ihm]; grind
        rw [← hpow k]; grind
      rw [← heq]; exact ih.2

/-- Soundness of `cad2dPowNonnegLo`: lower bound on `x^exp` for `0 ≤ a/2^s ≤ x`. -/
public theorem cad2dPowNonnegLo_sound {a : Int} {exp s : Nat} {x : CReal}
    (hax : cad2dDyadicReal a s ≤ x)
    (hok : cad2dInIvRange (cad2dPowNonnegLo a exp s) = true) :
    0 ≤ cad2dPowNonnegLo a exp s ∧
      cad2dDyadicReal (cad2dPowNonnegLo a exp s) s ≤ cad2dCRealPow x exp := by
  unfold cad2dPowNonnegLo at hok ⊢
  by_cases hbad : (a < 0 || a > cad2dMaxIv || exp > cad2dMaxDeg || s > cad2dMaxShift) = true
  · rw [ite_true_eq hbad] at hok; rw [cad2dIvErr_not_in_range] at hok; cases hok
  · rw [ite_false_eq hbad] at hok ⊢
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad
    have ha0 : 0 ≤ a := by omega
    have haMax : a ≤ cad2dMaxIv := by omega
    have hs : s ≤ cad2dMaxShift := by omega
    have hpowLe : ((2 ^ s : Nat) : Int) ≤ cad2dMaxIv := by
      have h1 : 2 ^ s ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hs
      have h2 : (2 ^ 16 : Nat) = 65536 := by decide
      unfold cad2dMaxIv; omega
    have hres := cad2dPowNonnegLoLoop_sound ha0 haMax hs exp ((2 ^ s : Nat) : Int) (1 : CReal) x
      (Int.natCast_nonneg _) hpowLe (by rw [dyadic_one s]; exact CReal.le_refl _) hax hok
    simpa [CReal.one_mul] using hres

/-- Soundness of `cad2dPowNonnegHi`: upper bound on `x^exp` for `0 ≤ x ≤ a/2^s`. -/
public theorem cad2dPowNonnegHi_sound {a : Int} {exp s : Nat} {x : CReal}
    (hx0 : (0 : CReal) ≤ x) (hxa : x ≤ cad2dDyadicReal a s)
    (hok : cad2dInIvRange (cad2dPowNonnegHi a exp s) = true) :
    0 ≤ cad2dPowNonnegHi a exp s ∧
      cad2dCRealPow x exp ≤ cad2dDyadicReal (cad2dPowNonnegHi a exp s) s := by
  unfold cad2dPowNonnegHi at hok ⊢
  by_cases hbad : (a < 0 || a > cad2dMaxIv || exp > cad2dMaxDeg || s > cad2dMaxShift) = true
  · rw [ite_true_eq hbad] at hok; rw [cad2dIvErr_not_in_range] at hok; cases hok
  · rw [ite_false_eq hbad] at hok ⊢
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad
    have ha0 : 0 ≤ a := by omega
    have haMax : a ≤ cad2dMaxIv := by omega
    have hs : s ≤ cad2dMaxShift := by omega
    have hpowLe : ((2 ^ s : Nat) : Int) ≤ cad2dMaxIv := by
      have h1 : 2 ^ s ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hs
      have h2 : (2 ^ 16 : Nat) = 65536 := by decide
      unfold cad2dMaxIv; omega
    have hres := cad2dPowNonnegHiLoop_sound ha0 haMax hs exp ((2 ^ s : Nat) : Int) (1 : CReal) x
      (Int.natCast_nonneg _) hpowLe CReal.zero_lt_one.1
      (by rw [dyadic_one s]; exact CReal.le_refl _)
      hx0 hxa hok
    simpa [CReal.one_mul] using hres

/-- Soundness of tight outward lower bound `cad2dPowLo` over `[lo/2^s, hi/2^s]`. -/
public theorem cad2dPowLo_sound {lo hi : Int} {exp s : Nat} {x : CReal}
    (hxLo : cad2dDyadicReal lo s ≤ x) (hxHi : x ≤ cad2dDyadicReal hi s)
    (hok : cad2dInIvRange (cad2dPowLo lo hi exp s) = true) :
    cad2dDyadicReal (cad2dPowLo lo hi exp s) s ≤ cad2dCRealPow x exp := by
  unfold cad2dPowLo at hok ⊢
  by_cases hbad :
      (lo > hi || lo < -cad2dMaxIv || hi > cad2dMaxIv ||
        exp > cad2dMaxDeg || s > cad2dMaxShift) = true
  · rw [ite_true_eq hbad] at hok; rw [cad2dIvErr_not_in_range] at hok; cases hok
  · rw [ite_false_eq hbad] at hok ⊢
    by_cases he0 : exp = 0
    · subst he0
      have hz : ((0 : Nat) == 0) = true := rfl
      dsimp only; rw [ite_true_eq hz, dyadic_one s, cad2dCRealPow]; exact CReal.le_refl _
    · have hbe0 : (exp == 0) = false := beq_false_of_ne he0
      simp only [hbe0, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      by_cases hev : exp % 2 = 0
      · have hbev : (exp % 2 == 0) = true := beq_iff_eq.mpr hev
        simp only [hbev, ↓reduceIte] at hok ⊢
        by_cases hlo0 : 0 ≤ lo
        · simp only [hlo0, ↓reduceIte] at hok ⊢
          exact (cad2dPowNonnegLo_sound hxLo hok).2
        · simp only [hlo0, ↓reduceIte] at hok ⊢
          by_cases hhi0 : hi ≤ 0
          · simp only [hhi0, ↓reduceIte] at hok ⊢
            have hnx : cad2dDyadicReal (-hi) s ≤ -x := by
              rw [dyadic_neg]; grind
            have hres := (cad2dPowNonnegLo_sound hnx hok).2
            simp only [cad2dCRealPow_neg, hev, ↓reduceIte] at hres; exact hres
          · simp only [hhi0, ↓reduceIte, dyadic_zero]
            rcases CReal.le_total (0 : CReal) x with hx0 | hx0
            · exact cad2dCRealPow_nonneg hx0 exp
            · have hnn : (0 : CReal) ≤ -x := by grind
              have h := cad2dCRealPow_nonneg hnn exp
              simpa only [cad2dCRealPow_neg, hev, ↓reduceIte] using h
      · have hbev : (exp % 2 == 0) = false := beq_false_of_ne hev
        simp only [hbev, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        by_cases hlo0 : 0 ≤ lo
        · simp only [hlo0, ↓reduceIte] at hok ⊢
          exact (cad2dPowNonnegLo_sound hxLo hok).2
        · simp only [hlo0, ↓reduceIte] at hok ⊢
          let hm := cad2dPowNonnegHi (-lo) exp s
          by_cases hmbad : (hm < 0 || hm > cad2dMaxIv) = true
          · rw [ite_true_eq hmbad] at hok; rw [cad2dIvErr_not_in_range] at hok; cases hok
          · rw [ite_false_eq hmbad] at hok ⊢
            have hmOk : cad2dInIvRange hm = true := by
              rw [cad2dInIvRange_iff]
              simp only [Bool.or_eq_true, decide_eq_true_eq] at hmbad
              unfold cad2dMaxIv at *; omega
            rw [dyadic_neg]
            rcases CReal.le_total (0 : CReal) x with hx0 | hx0
            · have hm0 : (0 : CReal) ≤ cad2dDyadicReal hm s := by
                rw [← dyadic_zero s]
                have hle0 : 0 ≤ hm := by
                  simp only [Bool.or_eq_true, decide_eq_true_eq] at hmbad; omega
                exact (dyadic_le_iff 0 hm s).mpr hle0
              have hp0 := cad2dCRealPow_nonneg hx0 exp
              grind
            · have hnx0 : (0 : CReal) ≤ -x := by grind
              have hnxHi : -x ≤ cad2dDyadicReal (-lo) s := by rw [dyadic_neg]; grind
              have hres := (cad2dPowNonnegHi_sound hnx0 hnxHi hmOk).2
              simp only [cad2dCRealPow_neg, hev, ↓reduceIte] at hres; grind

/-- Soundness of tight outward upper bound `cad2dPowHi` over `[lo/2^s, hi/2^s]`. -/
public theorem cad2dPowHi_sound {lo hi : Int} {exp s : Nat} {x : CReal}
    (hxLo : cad2dDyadicReal lo s ≤ x) (hxHi : x ≤ cad2dDyadicReal hi s)
    (hok : cad2dInIvRange (cad2dPowHi lo hi exp s) = true) :
    cad2dCRealPow x exp ≤ cad2dDyadicReal (cad2dPowHi lo hi exp s) s := by
  unfold cad2dPowHi at hok ⊢
  by_cases hbad :
      (lo > hi || lo < -cad2dMaxIv || hi > cad2dMaxIv ||
        exp > cad2dMaxDeg || s > cad2dMaxShift) = true
  · rw [ite_true_eq hbad] at hok; rw [cad2dIvErr_not_in_range] at hok; cases hok
  · rw [ite_false_eq hbad] at hok ⊢
    by_cases he0 : exp = 0
    · subst he0
      have hz : ((0 : Nat) == 0) = true := rfl
      dsimp only; rw [ite_true_eq hz, dyadic_one s, cad2dCRealPow]; exact CReal.le_refl _
    · have hbe0 : (exp == 0) = false := beq_false_of_ne he0
      simp only [hbe0, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      by_cases hev : exp % 2 = 0
      · have hbev : (exp % 2 == 0) = true := beq_iff_eq.mpr hev
        simp only [hbev, ↓reduceIte] at hok ⊢
        by_cases hlo0 : 0 ≤ lo
        · simp only [hlo0, ↓reduceIte] at hok ⊢
          have hx0 : (0 : CReal) ≤ x :=
            CReal.le_trans (by rw [← dyadic_zero s]; exact (dyadic_le_iff 0 lo s).mpr hlo0) hxLo
          exact (cad2dPowNonnegHi_sound hx0 hxHi hok).2
        · simp only [hlo0, ↓reduceIte] at hok ⊢
          by_cases hhi0 : hi ≤ 0
          · simp only [hhi0, ↓reduceIte] at hok ⊢
            have hnx0 : (0 : CReal) ≤ -x := by
              have hle : x ≤ (0 : CReal) :=
                CReal.le_trans hxHi (by rw [← dyadic_zero s]; exact (dyadic_le_iff hi 0 s).mpr hhi0)
              grind
            have hnxHi : -x ≤ cad2dDyadicReal (-lo) s := by rw [dyadic_neg]; grind
            have hres := (cad2dPowNonnegHi_sound hnx0 hnxHi hok).2
            simp only [cad2dCRealPow_neg, hev, ↓reduceIte] at hres; exact hres
          · simp only [hhi0, ↓reduceIte] at hok ⊢
            let mag := if hi > -lo then hi else -lo
            have hhiMag : hi ≤ mag := by dsimp [mag]; split <;> omega
            have hloMag : -lo ≤ mag := by dsimp [mag]; split <;> omega
            rcases CReal.le_total (0 : CReal) x with hx0 | hx0
            · have hxM : x ≤ cad2dDyadicReal mag s :=
                CReal.le_trans hxHi ((dyadic_le_iff hi mag s).mpr hhiMag)
              exact (cad2dPowNonnegHi_sound hx0 hxM hok).2
            · have hnx0 : (0 : CReal) ≤ -x := by grind
              have hnxM : -x ≤ cad2dDyadicReal mag s :=
                CReal.le_trans (by rw [dyadic_neg]; grind)
                  ((dyadic_le_iff (-lo) mag s).mpr hloMag)
              have hres := (cad2dPowNonnegHi_sound hnx0 hnxM hok).2
              simp only [cad2dCRealPow_neg, hev, ↓reduceIte] at hres; exact hres
      · have hbev : (exp % 2 == 0) = false := beq_false_of_ne hev
        simp only [hbev, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        by_cases hhi0 : 0 ≤ hi
        · simp only [hhi0, ↓reduceIte] at hok ⊢
          rcases CReal.le_total (0 : CReal) x with hx0 | hx0
          · exact (cad2dPowNonnegHi_sound hx0 hxHi hok).2
          · have hnx0 : (0 : CReal) ≤ -x := by grind
            have hpowNeg : cad2dCRealPow x exp ≤ (0 : CReal) := by
              have h := cad2dCRealPow_nonneg hnx0 exp
              simp only [cad2dCRealPow_neg, hev, ↓reduceIte] at h; grind
            have hhiRes := (cad2dPowNonnegHi_sound (CReal.le_refl (0 : CReal))
              (by rw [← dyadic_zero s]; exact (dyadic_le_iff 0 hi s).mpr hhi0) hok).1
            have hdy0 : (0 : CReal) ≤ cad2dDyadicReal (cad2dPowNonnegHi hi exp s) s := by
              rw [← dyadic_zero s]; exact (dyadic_le_iff 0 _ s).mpr hhiRes
            exact CReal.le_trans hpowNeg hdy0
        · simp only [hhi0, ↓reduceIte] at hok ⊢
          let lm := cad2dPowNonnegLo (-hi) exp s
          by_cases hlmbad : (lm < 0 || lm > cad2dMaxIv) = true
          · rw [ite_true_eq hlmbad] at hok; rw [cad2dIvErr_not_in_range] at hok; cases hok
          · rw [ite_false_eq hlmbad] at hok ⊢
            have lmOk : cad2dInIvRange lm = true := by
              rw [cad2dInIvRange_iff]
              simp only [Bool.or_eq_true, decide_eq_true_eq] at hlmbad
              unfold cad2dMaxIv at *; omega
            have hnxLo : cad2dDyadicReal (-hi) s ≤ -x := by rw [dyadic_neg]; grind
            have hres := (cad2dPowNonnegLo_sound hnxLo lmOk).2
            simp only [cad2dCRealPow_neg, hev, ↓reduceIte] at hres
            rw [dyadic_neg]; grind

private theorem creal_mul_between_corners {a0 a1 b0 b1 x y m : CReal}
    (hax0 : a0 ≤ x) (hax1 : x ≤ a1) (hby0 : b0 ≤ y) (hby1 : y ≤ b1)
    (h0 : m ≤ a0 * b0) (h1 : m ≤ a0 * b1) (h2 : m ≤ a1 * b0) (h3 : m ≤ a1 * b1) :
    m ≤ x * y := by
  have stepY : ∀ a : CReal, m ≤ a * b0 → m ≤ a * b1 → m ≤ a * y := by
    intro a ha0 ha1
    rcases CReal.le_total (0 : CReal) a with ha | ha
    · exact CReal.le_trans ha0 (CReal.mul_le_mul_of_nonneg_left hby0 ha)
    · have hna : (0 : CReal) ≤ -a := by grind
      have hmul := CReal.mul_le_mul_of_nonneg_left hby1 hna
      have hmul' : a * b1 ≤ a * y := by grind
      exact CReal.le_trans ha1 hmul'
  have ha0y : m ≤ a0 * y := stepY a0 h0 h1
  have ha1y : m ≤ a1 * y := stepY a1 h2 h3
  rcases CReal.le_total (0 : CReal) y with hy | hy
  · exact CReal.le_trans ha0y (CReal.mul_le_mul_of_nonneg_right hax0 hy)
  · have hny : (0 : CReal) ≤ -y := by grind
    have hmul := CReal.mul_le_mul_of_nonneg_right hax1 hny
    have hmul' : a1 * y ≤ x * y := by grind
    exact CReal.le_trans ha1y hmul'

private theorem creal_mul_le_corners {a0 a1 b0 b1 x y M : CReal}
    (hax0 : a0 ≤ x) (hax1 : x ≤ a1) (hby0 : b0 ≤ y) (hby1 : y ≤ b1)
    (h0 : a0 * b0 ≤ M) (h1 : a0 * b1 ≤ M) (h2 : a1 * b0 ≤ M) (h3 : a1 * b1 ≤ M) :
    x * y ≤ M := by
  have h := creal_mul_between_corners (a0 := a0) (a1 := a1) (b0 := -b1) (b1 := -b0)
    (x := x) (y := -y) (m := -M) hax0 hax1 (by grind) (by grind)
    (by grind) (by grind) (by grind) (by grind)
  grind

private theorem mul_bound_prod {a b : Int}
    (ha0 : -cad2dMaxIv ≤ a) (ha1 : a ≤ cad2dMaxIv)
    (hb0 : -cad2dMaxIv ≤ b) (hb1 : b ≤ cad2dMaxIv) :
    -cad2dMaxProd ≤ a * b ∧ a * b ≤ cad2dMaxProd := by
  have habsA : a.natAbs ≤ cad2dMaxIv.toNat := by unfold cad2dMaxIv at *; omega
  have habsB : b.natAbs ≤ cad2dMaxIv.toNat := by unfold cad2dMaxIv at *; omega
  have hmul : (a * b).natAbs ≤ cad2dMaxIv.toNat * cad2dMaxIv.toNat := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul habsA habsB
  have hcap : cad2dMaxIv.toNat * cad2dMaxIv.toNat = cad2dMaxProd.toNat := by decide
  unfold cad2dMaxProd at hcap ⊢; omega

/-- Soundness of outward-rounded interval multiplication lower bound `cad2dIvMulLo`. -/
public theorem cad2dIvMulLo_sound {alo ahi blo bhi : Int} {s : Nat} {x y : CReal}
    (hxLo : cad2dDyadicReal alo s ≤ x) (hxHi : x ≤ cad2dDyadicReal ahi s)
    (hyLo : cad2dDyadicReal blo s ≤ y) (hyHi : y ≤ cad2dDyadicReal bhi s)
    (hok : cad2dInIvRange (cad2dIvMulLo alo ahi blo bhi s) = true) :
    cad2dDyadicReal (cad2dIvMulLo alo ahi blo bhi s) s ≤ x * y := by
  unfold cad2dIvMulLo at hok ⊢
  by_cases hbad :
      (alo > ahi || blo > bhi || s > cad2dMaxShift ||
        alo < -cad2dMaxIv || ahi > cad2dMaxIv ||
        blo < -cad2dMaxIv || bhi > cad2dMaxIv) = true
  · rw [ite_true_eq hbad] at hok; rw [cad2dIvErr_not_in_range] at hok; cases hok
  · rw [ite_false_eq hbad] at hok ⊢
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad
    let p0 := alo * blo
    let p1 := alo * bhi
    let p2 := ahi * blo
    let p3 := ahi * bhi
    let mn1 := if p1 < p0 then p1 else p0
    let mn2 := if p2 < mn1 then p2 else mn1
    let mn3 := if p3 < mn2 then p3 else mn2
    let r := cad2dDivFloor2s mn3 s
    by_cases hrbad : (r < -cad2dMaxIv || r > cad2dMaxIv) = true
    · rw [ite_true_eq hrbad] at hok; rw [cad2dIvErr_not_in_range] at hok; cases hok
    · rw [ite_false_eq hrbad]
      have hmn0 : mn3 ≤ p0 := by dsimp [mn3, mn2, mn1]; split <;> split <;> split <;> omega
      have hmn1 : mn3 ≤ p1 := by dsimp [mn3, mn2, mn1]; split <;> split <;> split <;> omega
      have hmn2 : mn3 ≤ p2 := by dsimp [mn3, mn2, mn1]; split <;> split <;> split <;> omega
      have hmn3 : mn3 ≤ p3 := by dsimp [mn3, mn2, mn1]; split <;> split <;> split <;> omega
      have hbp0 := mul_bound_prod (by omega) (by omega) (by omega) (by omega)
        (a := alo) (b := blo)
      have hbp1 := mul_bound_prod (by omega) (by omega) (by omega) (by omega)
        (a := alo) (b := bhi)
      have hbp2 := mul_bound_prod (by omega) (by omega) (by omega) (by omega)
        (a := ahi) (b := blo)
      have hbp3 := mul_bound_prod (by omega) (by omega) (by omega) (by omega)
        (a := ahi) (b := bhi)
      have hmnB : -cad2dMaxProd ≤ mn3 ∧ mn3 ≤ cad2dMaxProd := by
        dsimp [mn3, mn2, mn1]; split <;> split <;> split <;> omega
      have hfl := cad2dDivFloor2s_sound (s := s) (by omega) hmnB.1 hmnB.2
      have hcorner : ∀ {a b : Int}, mn3 ≤ a * b →
          cad2dDyadicReal r s ≤ cad2dDyadicReal a s * cad2dDyadicReal b s := by
        intro a b hle
        rw [dyadic_mul_eq_rat]
        exact dyadic_le_of_mul_two_pow_le (Int.le_trans hfl hle)
      exact creal_mul_between_corners hxLo hxHi hyLo hyHi
        (hcorner hmn0) (hcorner hmn1) (hcorner hmn2) (hcorner hmn3)

/-- Soundness of outward-rounded interval multiplication upper bound `cad2dIvMulHi`. -/
public theorem cad2dIvMulHi_sound {alo ahi blo bhi : Int} {s : Nat} {x y : CReal}
    (hxLo : cad2dDyadicReal alo s ≤ x) (hxHi : x ≤ cad2dDyadicReal ahi s)
    (hyLo : cad2dDyadicReal blo s ≤ y) (hyHi : y ≤ cad2dDyadicReal bhi s)
    (hok : cad2dInIvRange (cad2dIvMulHi alo ahi blo bhi s) = true) :
    x * y ≤ cad2dDyadicReal (cad2dIvMulHi alo ahi blo bhi s) s := by
  unfold cad2dIvMulHi at hok ⊢
  by_cases hbad :
      (alo > ahi || blo > bhi || s > cad2dMaxShift ||
        alo < -cad2dMaxIv || ahi > cad2dMaxIv ||
        blo < -cad2dMaxIv || bhi > cad2dMaxIv) = true
  · rw [ite_true_eq hbad] at hok; rw [cad2dIvErr_not_in_range] at hok; cases hok
  · rw [ite_false_eq hbad] at hok ⊢
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad
    let p0 := alo * blo
    let p1 := alo * bhi
    let p2 := ahi * blo
    let p3 := ahi * bhi
    let mx1 := if p1 > p0 then p1 else p0
    let mx2 := if p2 > mx1 then p2 else mx1
    let mx3 := if p3 > mx2 then p3 else mx2
    let r := cad2dDivCeil2s mx3 s
    by_cases hrbad : (r < -cad2dMaxIv || r > cad2dMaxIv) = true
    · rw [ite_true_eq hrbad] at hok; rw [cad2dIvErr_not_in_range] at hok; cases hok
    · rw [ite_false_eq hrbad]
      have hmx0 : p0 ≤ mx3 := by dsimp [mx3, mx2, mx1]; split <;> split <;> split <;> omega
      have hmx1 : p1 ≤ mx3 := by dsimp [mx3, mx2, mx1]; split <;> split <;> split <;> omega
      have hmx2 : p2 ≤ mx3 := by dsimp [mx3, mx2, mx1]; split <;> split <;> split <;> omega
      have hmx3 : p3 ≤ mx3 := by dsimp [mx3, mx2, mx1]; split <;> split <;> split <;> omega
      have hbp0 := mul_bound_prod (by omega) (by omega) (by omega) (by omega)
        (a := alo) (b := blo)
      have hbp1 := mul_bound_prod (by omega) (by omega) (by omega) (by omega)
        (a := alo) (b := bhi)
      have hbp2 := mul_bound_prod (by omega) (by omega) (by omega) (by omega)
        (a := ahi) (b := blo)
      have hbp3 := mul_bound_prod (by omega) (by omega) (by omega) (by omega)
        (a := ahi) (b := bhi)
      have hmxB : -cad2dMaxProd ≤ mx3 ∧ mx3 ≤ cad2dMaxProd := by
        dsimp [mx3, mx2, mx1]; split <;> split <;> split <;> omega
      have hcl := cad2dDivCeil2s_sound (s := s) (by omega) hmxB.1 hmxB.2
      have hcorner : ∀ {a b : Int}, a * b ≤ mx3 →
          cad2dDyadicReal a s * cad2dDyadicReal b s ≤ cad2dDyadicReal r s := by
        intro a b hle
        rw [dyadic_mul_eq_rat]
        exact le_dyadic_of_le_mul_two_pow (Int.le_trans hle hcl)
      exact creal_mul_le_corners hxLo hxHi hyLo hyHi
        (hcorner hmx0) (hcorner hmx1) (hcorner hmx2) (hcorner hmx3)

/-! ## 3. Bivariate Polynomial Outward Interval Evaluator Soundness (`evalBivIv_sound`) -/

private theorem cad2dEvalTermStep_sound {xLo xHi yLo yHi accLo accHi nlo nhi : Int}
    {s : Nat} {t : Cad2DTermModel} {x y : CReal}
    (hxLo : cad2dDyadicReal xLo s ≤ x) (hxHi : x ≤ cad2dDyadicReal xHi s)
    (hyLo : cad2dDyadicReal yLo s ≤ y) (hyHi : y ≤ cad2dDyadicReal yHi s)
    (hStep : cad2dEvalTermStep xLo xHi yLo yHi s t accLo accHi = some (nlo, nhi)) :
    cad2dDyadicReal nlo s ≤ cad2dDyadicReal accLo s + evalCad2DTermReal t x y ∧
    cad2dDyadicReal accHi s + evalCad2DTermReal t x y ≤ cad2dDyadicReal nhi s := by
  unfold cad2dEvalTermStep at hStep
  split at hStep
  · cases hStep
  · dsimp only at hStep
    split at hStep
    · cases hStep
    · rename_i hxOk
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hxOk
      have hxlOk : cad2dInIvRange (cad2dPowLo xLo xHi t.ex s) = true := by
        cases h1 : cad2dInIvRange (cad2dPowLo xLo xHi t.ex s)
        · exact absurd h1 hxOk.1
        · rfl
      have hxhOk : cad2dInIvRange (cad2dPowHi xLo xHi t.ex s) = true := by
        cases h2 : cad2dInIvRange (cad2dPowHi xLo xHi t.ex s)
        · exact absurd h2 hxOk.2
        · rfl
      split at hStep
      · cases hStep
      · rename_i hyOk
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hyOk
        have hylOk : cad2dInIvRange (cad2dPowLo yLo yHi t.ey s) = true := by
          cases h1 : cad2dInIvRange (cad2dPowLo yLo yHi t.ey s)
          · exact absurd h1 hyOk.1
          · rfl
        have hyhOk : cad2dInIvRange (cad2dPowHi yLo yHi t.ey s) = true := by
          cases h2 : cad2dInIvRange (cad2dPowHi yLo yHi t.ey s)
          · exact absurd h2 hyOk.2
          · rfl
        split at hStep
        · cases hStep
        · rename_i hmOk
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hmOk
          let xlp := cad2dPowLo xLo xHi t.ex s
          let xhp := cad2dPowHi xLo xHi t.ex s
          let ylp := cad2dPowLo yLo yHi t.ey s
          let yhp := cad2dPowHi yLo yHi t.ey s
          have hmlOk : cad2dInIvRange (cad2dIvMulLo xlp xhp ylp yhp s) = true := by
            cases h1 : cad2dInIvRange (cad2dIvMulLo xlp xhp ylp yhp s)
            · exact absurd h1 hmOk.1
            · rfl
          have hmhOk : cad2dInIvRange (cad2dIvMulHi xlp xhp ylp yhp s) = true := by
            cases h2 : cad2dInIvRange (cad2dIvMulHi xlp xhp ylp yhp s)
            · exact absurd h2 hmOk.2
            · rfl
          have hxpLo := cad2dPowLo_sound hxLo hxHi hxlOk
          have hxpHi := cad2dPowHi_sound hxLo hxHi hxhOk
          have hypLo := cad2dPowLo_sound hyLo hyHi hylOk
          have hypHi := cad2dPowHi_sound hyLo hyHi hyhOk
          have hmLo := cad2dIvMulLo_sound hxpLo hxpHi hypLo hypHi hmlOk
          have hmHi := cad2dIvMulHi_sound hxpLo hxpHi hypLo hypHi hmhOk
          by_cases hc : 0 ≤ t.coeff
          · simp only [hc, ↓reduceIte] at hStep
            split at hStep
            · cases hStep
            · injection hStep with hEq
              injection hEq with hEqLo hEqHi
              subst hEqLo hEqHi
              rw [dyadic_add, dyadic_add, ← dyadic_mul_int, ← dyadic_mul_int]
              unfold evalCad2DTermReal
              have hcR : (0 : CReal) ≤ CReal.ofRat (t.coeff : Rat) := by
                rw [← CReal.ofRat_zero, CReal.ofRat_le_iff]
                exact Rat.intCast_le_intCast.mpr hc
              have h1 := CReal.mul_le_mul_of_nonneg_left hmLo hcR
              have h2 := CReal.mul_le_mul_of_nonneg_left hmHi hcR
              exact ⟨by grind, by grind⟩
          · simp only [hc, ↓reduceIte] at hStep
            split at hStep
            · cases hStep
            · injection hStep with hEq
              injection hEq with hEqLo hEqHi
              subst hEqLo hEqHi
              rw [dyadic_add, dyadic_add, ← dyadic_mul_int, ← dyadic_mul_int]
              unfold evalCad2DTermReal
              have hnc : 0 ≤ -t.coeff := by omega
              have hncR : (0 : CReal) ≤ CReal.ofRat ((-t.coeff : Int) : Rat) := by
                rw [← CReal.ofRat_zero, CReal.ofRat_le_iff]
                exact Rat.intCast_le_intCast.mpr hnc
              have hnegEq : CReal.ofRat ((-t.coeff : Int) : Rat) =
                  -CReal.ofRat (t.coeff : Rat) := by
                rw [Rat.intCast_neg, CReal.ofRat_neg]
              rw [hnegEq] at hncR
              have h1 := CReal.mul_le_mul_of_nonneg_left hmHi hncR
              have h2 := CReal.mul_le_mul_of_nonneg_left hmLo hncR
              exact ⟨by grind, by grind⟩

private theorem cad2dEvalTermsAcc_sound {xLo xHi yLo yHi : Int} {s : Nat} {x y : CReal}
    (hxLo : cad2dDyadicReal xLo s ≤ x) (hxHi : x ≤ cad2dDyadicReal xHi s)
    (hyLo : cad2dDyadicReal yLo s ≤ y) (hyHi : y ≤ cad2dDyadicReal yHi s) :
    ∀ (ts : List Cad2DTermModel) (accLo accHi resLo resHi : Int),
      cad2dEvalTermsAcc xLo xHi yLo yHi s ts accLo accHi = some (resLo, resHi) →
      cad2dDyadicReal resLo s ≤ cad2dDyadicReal accLo s + evalCad2DPolyReal ts x y ∧
      cad2dDyadicReal accHi s + evalCad2DPolyReal ts x y ≤ cad2dDyadicReal resHi s
  | [], accLo, accHi, resLo, resHi, h => by
    simp only [cad2dEvalTermsAcc] at h
    injection h with hEq; injection hEq with h1 h2; subst h1 h2
    simp only [evalCad2DPolyReal, CReal.add_zero]
    exact ⟨CReal.le_refl _, CReal.le_refl _⟩
  | t :: ts, accLo, accHi, resLo, resHi, h => by
    simp only [cad2dEvalTermsAcc] at h
    cases hSt : cad2dEvalTermStep xLo xHi yLo yHi s t accLo accHi with
    | none => rw [hSt] at h; cases h
    | some pr =>
      rw [hSt] at h
      have hs1 := cad2dEvalTermStep_sound hxLo hxHi hyLo hyHi hSt
      have hs2 := cad2dEvalTermsAcc_sound hxLo hxHi hyLo hyHi ts pr.1 pr.2 resLo resHi h
      simp only [evalCad2DPolyReal]
      exact ⟨by grind, by grind⟩

/-- **Exact Outward-Rounded Bivariate Evaluator Soundness (`cad2dEvalBivIvRaw`)**:
zero false positives — `+1` proves strictly positive everywhere on the box; `-1` proves strictly
negative everywhere on the box! -/
public theorem evalBivIvRaw_sound {terms : List Cad2DTermModel} {s : Nat}
    {xLo xHi yLo yHi : Int} {x y : CReal}
    (hxLo : cad2dDyadicReal xLo s ≤ x) (hxHi : x ≤ cad2dDyadicReal xHi s)
    (hyLo : cad2dDyadicReal yLo s ≤ y) (hyHi : y ≤ cad2dDyadicReal yHi s) :
    (cad2dEvalBivIvRaw terms s xLo xHi yLo yHi = 1 →
      (0 : CReal) < evalCad2DPolyReal terms x y) ∧
    (cad2dEvalBivIvRaw terms s xLo xHi yLo yHi = -1 →
      evalCad2DPolyReal terms x y < (0 : CReal)) := by
  unfold cad2dEvalBivIvRaw
  simp only [cad2dSignPos, cad2dSignNeg, cad2dSignIndet]
  by_cases hG :
      (terms.length == 0 || terms.length > cad2dMaxTerms || s > cad2dMaxShift ||
        xLo > xHi || yLo > yHi ||
        xLo < -cad2dMaxIv || xHi > cad2dMaxIv ||
        yLo < -cad2dMaxIv || yHi > cad2dMaxIv) = true
  · rw [ite_true_eq hG]
    exact ⟨fun h => by omega, fun h => by omega⟩
  · rw [ite_false_eq hG]
    cases hAcc : cad2dEvalTermsAcc xLo xHi yLo yHi s terms 0 0 with
    | none => dsimp only; exact ⟨fun h => by omega, fun h => by omega⟩
    | some pr =>
      dsimp only
      have hB := cad2dEvalTermsAcc_sound hxLo hxHi hyLo hyHi terms 0 0 pr.1 pr.2 hAcc
      rw [dyadic_zero s, CReal.zero_add] at hB
      constructor
      · intro hPos
        split at hPos
        · rename_i hlt
          have h0 : (0 : CReal) < cad2dDyadicReal pr.1 s := by
            rw [← dyadic_zero s]; exact (dyadic_lt_iff 0 pr.1 s).mpr hlt
          grind
        · split at hPos
          · omega
          · omega
      · intro hNeg
        split at hNeg
        · omega
        · split at hNeg
          · rename_i hlt
            have h0 : cad2dDyadicReal pr.2 s < (0 : CReal) := by
              rw [← dyadic_zero s]; exact (dyadic_lt_iff pr.2 0 s).mpr hlt
            grind
          · omega

/-- **Exact Outward-Rounded Bivariate Box Evaluator Soundness (`evalBivIv_sound`)**. -/
public theorem evalBivIv_sound {terms : List Cad2DTermModel} {box : Cad2DBoxModel} {s : Nat}
    {x y : CReal} (hIn : box.ContainsReal s x y) :
    (cad2dEvalBivIv terms box s = 1 → (0 : CReal) < evalCad2DPolyReal terms x y) ∧
    (cad2dEvalBivIv terms box s = -1 → evalCad2DPolyReal terms x y < (0 : CReal)) :=
  evalBivIvRaw_sound hIn.1 hIn.2.1 hIn.2.2.1 hIn.2.2.2

/-- Every output of `cad2dEvalBivIvRaw` lies in `{-1, 0, 1}`. -/
public theorem evalBivIvRaw_cases (terms : List Cad2DTermModel) (s : Nat)
    (xLo xHi yLo yHi : Int) :
    cad2dEvalBivIvRaw terms s xLo xHi yLo yHi = 1 ∨
    cad2dEvalBivIvRaw terms s xLo xHi yLo yHi = -1 ∨
    cad2dEvalBivIvRaw terms s xLo xHi yLo yHi = 0 := by
  unfold cad2dEvalBivIvRaw
  simp only [cad2dSignPos, cad2dSignNeg, cad2dSignIndet]
  by_cases hG :
      (terms.length == 0 || terms.length > cad2dMaxTerms || s > cad2dMaxShift ||
        xLo > xHi || yLo > yHi ||
        xLo < -cad2dMaxIv || xHi > cad2dMaxIv ||
        yLo < -cad2dMaxIv || yHi > cad2dMaxIv) = true
  · rw [ite_true_eq hG]; exact Or.inr (Or.inr rfl)
  · rw [ite_false_eq hG]
    cases cad2dEvalTermsAcc xLo xHi yLo yHi s terms 0 0 with
    | none => exact Or.inr (Or.inr rfl)
    | some pr =>
      dsimp only
      by_cases h1 : 0 < pr.1
      · rw [ite_true_eq h1]; exact Or.inl rfl
      · rw [ite_false_eq h1]
        by_cases h2 : pr.2 < 0
        · rw [ite_true_eq h2]; exact Or.inr (Or.inl rfl)
        · rw [ite_false_eq h2]; exact Or.inr (Or.inr rfl)

/-! ## 4. 2D Box Sign-Invariance & Zero-Crossing Exclusion (`boxSignInv_no_barrier_zeros`) -/

/-- **2D Box Sign-Invariance & Barrier-Exclusion Theorem**: if `Cad2DBoxSignInvOk` holds on `box`,
then EVERY barrier polynomial is strictly nonzero throughout the entire closed box, respects
`reqSign`, and has constant strict sign across all point pairs `(x, y), (x', y') ∈ box`! -/
public theorem boxSignInv_no_barrier_zeros
    {pool : List Cad2DTermModel} {barriers : List Cad2DBarrierModel}
    {box : Cad2DBoxModel} {s : Nat}
    (hOk : Cad2DBoxSignInvOk pool barriers box s)
    (k : Nat) (hk : k < barriers.length) :
    let b := barriers[k]'hk
    let P := cad2dSliceTerms pool b.termOff b.termLen
    (∀ x y : CReal, box.ContainsReal s x y → evalCad2DPolyReal P x y ≠ (0 : CReal)) ∧
    (b.reqSign = 1 → ∀ x y : CReal, box.ContainsReal s x y →
      (0 : CReal) < evalCad2DPolyReal P x y) ∧
    (b.reqSign = -1 → ∀ x y : CReal, box.ContainsReal s x y →
      evalCad2DPolyReal P x y < (0 : CReal)) ∧
    (∀ x y x' y' : CReal, box.ContainsReal s x y → box.ContainsReal s x' y' →
      ((0 : CReal) < evalCad2DPolyReal P x y ↔ (0 : CReal) < evalCad2DPolyReal P x' y')) := by
  have hBk := hOk.2.2.2.2.2.2.2.2.2.2.2 k hk
  rcases hBk with ⟨_, _, _, _, hSgnOr, hReq⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hIn
    have hEv := evalBivIv_sound (terms := cad2dSliceTerms pool (barriers[k]'hk).termOff
      (barriers[k]'hk).termLen) hIn
    rcases hSgnOr with hPos | hNeg
    · exact (hEv.1 hPos).2.symm
    · exact (hEv.2 hNeg).2
  · intro hReq1 x y hIn
    have hPos : cad2dEvalBivIv (cad2dSliceTerms pool (barriers[k]'hk).termOff
        (barriers[k]'hk).termLen) box s = 1 := by
      rcases hReq with ⟨_, h1⟩ | ⟨h2, _⟩ | h3 <;> omega
    exact (evalBivIv_sound hIn).1 hPos
  · intro hReqM1 x y hIn
    have hNeg : cad2dEvalBivIv (cad2dSliceTerms pool (barriers[k]'hk).termOff
        (barriers[k]'hk).termLen) box s = -1 := by
      rcases hReq with ⟨h1, _⟩ | ⟨_, h2⟩ | h3 <;> omega
    exact (evalBivIv_sound hIn).2 hNeg
  · intro x y x' y' hIn hIn'
    have hEv := evalBivIv_sound (terms := cad2dSliceTerms pool (barriers[k]'hk).termOff
      (barriers[k]'hk).termLen) hIn
    have hEv' := evalBivIv_sound (terms := cad2dSliceTerms pool (barriers[k]'hk).termOff
      (barriers[k]'hk).termLen) hIn'
    rcases hSgnOr with hPos | hNeg
    · exact ⟨fun _ => hEv'.1 hPos, fun _ => hEv.1 hPos⟩
    · have hn1 := hEv.2 hNeg; have hn2 := hEv'.2 hNeg
      exact ⟨fun h => by grind, fun h => by grind⟩

/-! ## 5. 1D Vertical McCallum/Collins Fiber-Lift Soundness (`fiberLift_sector_sign_invariant`) -/

/-- Monomial `c * y^e` represented as a dense `List CReal` slice polynomial in `y`. -/
private noncomputable def sliceMonomialY (c : CReal) : Nat → List CReal
  | 0 => [c]
  | k + 1 => (0 : CReal) :: sliceMonomialY c k

/-- Coefficient-wise addition of two `List CReal` slice polynomials. -/
private noncomputable def slicePolyAdd : List CReal → List CReal → List CReal
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => (a + b) :: slicePolyAdd ps qs

/-- Convert a sparse `List Cad2DTermModel` evaluated at fixed `x` into a univariate `List CReal`
in `y` so `ValidMap2DProofs.evalSlicePoly_ivt` applies directly! -/
private noncomputable def cad2dTermsToSliceY (x : CReal) : List Cad2DTermModel → List CReal
  | [] => []
  | t :: ts =>
    slicePolyAdd
      (sliceMonomialY (CReal.ofRat (t.coeff : Rat) * cad2dCRealPow x t.ex) t.ey)
      (cad2dTermsToSliceY x ts)

private theorem evalSlicePoly_monomialY (c y : CReal) (k : Nat) :
    evalSlicePoly (sliceMonomialY c k) y = c * cad2dCRealPow y k := by
  induction k with
  | zero => simp [sliceMonomialY, evalSlicePoly, cad2dCRealPow]; grind
  | succ m ih =>
    simp only [sliceMonomialY, evalSlicePoly, ih, cad2dCRealPow]; grind

private theorem evalSlicePoly_add (p q : List CReal) (y : CReal) :
    evalSlicePoly (slicePolyAdd p q) y = evalSlicePoly p y + evalSlicePoly q y := by
  induction p generalizing q with
  | nil => simp [slicePolyAdd, evalSlicePoly, CReal.zero_add]
  | cons a ps ih =>
    cases q with
    | nil => simp [slicePolyAdd, evalSlicePoly, CReal.add_zero]
    | cons b qs => simp only [slicePolyAdd, evalSlicePoly, ih]; grind

private theorem evalSlicePoly_cad2dTerms (terms : List Cad2DTermModel) (x y : CReal) :
    evalSlicePoly (cad2dTermsToSliceY x terms) y = evalCad2DPolyReal terms x y := by
  induction terms with
  | nil => rfl
  | cons t ts ih =>
    simp only [cad2dTermsToSliceY, evalSlicePoly_add, evalSlicePoly_monomialY, ih,
      evalCad2DPolyReal, evalCad2DTermReal]; grind

private theorem evalSlicePoly_neg_map (p : List CReal) (y : CReal) :
    evalSlicePoly (p.map (- ·)) y = -evalSlicePoly p y := by
  induction p with
  | nil => simp [evalSlicePoly, CReal.neg_zero]
  | cons a ps ih => simp only [List.map_cons, evalSlicePoly, ih]; grind

/-- Constructive IVT for sparse bivariate polynomials along a vertical fiber `x = x0`. -/
public theorem evalCad2DPolyReal_ivt_y (terms : List Cad2DTermModel) (x0 : CReal)
    {y0 y1 : CReal} (hy : y0 < y1)
    (hFlip : (evalCad2DPolyReal terms x0 y0 < (0 : CReal) ∧
              (0 : CReal) < evalCad2DPolyReal terms x0 y1) ∨
             ((0 : CReal) < evalCad2DPolyReal terms x0 y0 ∧
              evalCad2DPolyReal terms x0 y1 < (0 : CReal))) :
    ∃ r : CReal, y0 < r ∧ r < y1 ∧ evalCad2DPolyReal terms x0 r = (0 : CReal) := by
  rcases hFlip with ⟨hNeg, hPos⟩ | ⟨hPos, hNeg⟩
  · have hNeg' : evalSlicePoly (cad2dTermsToSliceY x0 terms) y0 < (0 : CReal) := by
      rwa [evalSlicePoly_cad2dTerms]
    have hPos' : (0 : CReal) < evalSlicePoly (cad2dTermsToSliceY x0 terms) y1 := by
      rwa [evalSlicePoly_cad2dTerms]
    obtain ⟨r, hr0, hr1, hz⟩ := evalSlicePoly_ivt _ hy hNeg' hPos'
    rw [evalSlicePoly_cad2dTerms] at hz
    have hlt0 : y0 < r := ⟨hr0, fun heq => by rw [heq, hz] at hNeg; exact hNeg.2 rfl⟩
    have hlt1 : r < y1 := ⟨hr1, fun heq => by rw [← heq, hz] at hPos; exact hPos.2 rfl⟩
    exact ⟨r, hlt0, hlt1, hz⟩
  · let pNeg := (cad2dTermsToSliceY x0 terms).map (- ·)
    have hNeg' : evalSlicePoly pNeg y0 < (0 : CReal) := by
      dsimp [pNeg]; rw [evalSlicePoly_neg_map, evalSlicePoly_cad2dTerms]; grind
    have hPos' : (0 : CReal) < evalSlicePoly pNeg y1 := by
      dsimp [pNeg]; rw [evalSlicePoly_neg_map, evalSlicePoly_cad2dTerms]; grind
    obtain ⟨r, hr0, hr1, hz⟩ := evalSlicePoly_ivt pNeg hy hNeg' hPos'
    dsimp [pNeg] at hz; rw [evalSlicePoly_neg_map, evalSlicePoly_cad2dTerms] at hz
    have hz' : evalCad2DPolyReal terms x0 r = (0 : CReal) := by grind
    have hlt0 : y0 < r := ⟨hr0, fun heq => by rw [heq, hz'] at hPos; exact hPos.2 rfl⟩
    have hlt1 : r < y1 := ⟨hr1, fun heq => by rw [← heq, hz'] at hNeg; exact hNeg.2 rfl⟩
    exact ⟨r, hlt0, hlt1, hz'⟩

private theorem fiberSpans_mono_yLo {spans : List Cad2DFiberSpanModel}
    (hSpanLt : ∀ (i : Nat) (hi : i < spans.length), (spans[i]'hi).yLo < (spans[i]'hi).yHi)
    (hAdj : ∀ (i : Nat) (hi0 : i < spans.length) (hi1 : i + 1 < spans.length),
      (spans[i]'hi0).yHi = (spans[i + 1]'hi1).yLo) :
    ∀ {i j : Nat} (hi : i < spans.length) (hj : j < spans.length),
      i < j → (spans[i]'hi).yHi ≤ (spans[j]'hj).yLo := by
  intro i j hi hj hij
  induction j with
  | zero => omega
  | succ m ih =>
    by_cases him : i = m
    · subst him; rw [hAdj i hi hj]; exact Int.le_refl _
    · have hm : m < spans.length := by omega
      have h1 := ih hm (by omega)
      have h2 := hSpanLt m hm
      have h3 := hAdj m hm hj
      omega

private theorem fiberSpans_cover_creal {spans : List Cad2DFiberSpanModel}
    {yDomLo yDomHi : Int} {s : Nat}
    (hPos : 0 < spans.length)
    (hFirst : (spans[0]'hPos).yLo = yDomLo)
    (hLast : (spans[spans.length - 1]'(Nat.sub_lt hPos Nat.zero_lt_one)).yHi = yDomHi)
    (hAdj : ∀ (i : Nat) (hi0 : i < spans.length) (hi1 : i + 1 < spans.length),
      (spans[i]'hi0).yHi = (spans[i + 1]'hi1).yLo)
    {y : CReal} (hyLo : cad2dDyadicReal yDomLo s ≤ y) (hyHi : y ≤ cad2dDyadicReal yDomHi s) :
    ∃ (i : Nat) (hi : i < spans.length),
      cad2dDyadicReal (spans[i]'hi).yLo s ≤ y ∧ y ≤ cad2dDyadicReal (spans[i]'hi).yHi s := by
  suffices h : ∀ (k : Nat) (hk : k < spans.length),
      y ≤ cad2dDyadicReal (spans[k]'hk).yHi s →
      ∃ (i : Nat) (hi : i < spans.length),
        cad2dDyadicReal (spans[i]'hi).yLo s ≤ y ∧ y ≤ cad2dDyadicReal (spans[i]'hi).yHi s by
    have hLastLt : spans.length - 1 < spans.length := Nat.sub_lt hPos Nat.zero_lt_one
    exact h (spans.length - 1) hLastLt (by rw [hLast]; exact hyHi)
  intro k
  induction k with
  | zero =>
    intro hk hyk
    exact ⟨0, hk, by rw [hFirst]; exact hyLo, hyk⟩
  | succ m ih =>
    intro hk hyk
    rcases CReal.le_total (cad2dDyadicReal (spans[m + 1]'hk).yLo s) y with hle | hge
    · exact ⟨m + 1, hk, hle, hyk⟩
    · have hm : m < spans.length := by omega
      exact ih hm (by rw [hAdj m hm hk]; exact hge)

/-- **McCallum/Collins 1D Vertical Fiber-Lift Soundness Theorem**:
from `Cad2DFiberLiftOk pool barriers hdr spans`:
1. Exact contiguous vertical coverage of `[yDomLo/2^s, yDomHi/2^s]`,
2. Every `SECTOR` span is barrier-free & sign-invariant for ALL barriers across the entire span,
3. Every `ROOT` bracket certifies odd-crossing root *existence* `∃ ξ ∈ (yLo/2^s, yHi/2^s)` of
   its designated barrier via IVT (strict opposite endpoint signs; not unique root isolation, so
   `expectedRoots` is a certified lower bound on real roots along the fiber) AND every OTHER
   barrier is strictly nonzero across the bracket,
4. Distinct `ROOT` brackets certify strictly ascending witness roots `ξ_1 < ξ_2`! -/
public theorem fiberLift_sector_sign_invariant
    {pool : List Cad2DTermModel} {barriers : List Cad2DBarrierModel}
    {hdr : Cad2DFiberHdrModel} {spans : List Cad2DFiberSpanModel}
    (hOk : Cad2DFiberLiftOk pool barriers hdr spans) :
    let xS := cad2dDyadicReal hdr.xSample hdr.scaleShift
    (∀ y : CReal,
      cad2dDyadicReal hdr.yDomLo hdr.scaleShift ≤ y →
      y ≤ cad2dDyadicReal hdr.yDomHi hdr.scaleShift →
      ∃ (i : Nat) (hi : i < spans.length),
        cad2dDyadicReal (spans[i]'hi).yLo hdr.scaleShift ≤ y ∧
        y ≤ cad2dDyadicReal (spans[i]'hi).yHi hdr.scaleShift) ∧
    (∀ (i : Nat) (hi : i < spans.length),
      (spans[i]'hi).kind = cad2dSpanSector →
      ∀ (j : Nat) (hj : j < barriers.length),
        let b := barriers[j]'hj
        let P := cad2dSliceTerms pool b.termOff b.termLen
        (∀ y : CReal,
          cad2dDyadicReal (spans[i]'hi).yLo hdr.scaleShift ≤ y →
          y ≤ cad2dDyadicReal (spans[i]'hi).yHi hdr.scaleShift →
          evalCad2DPolyReal P xS y ≠ (0 : CReal)) ∧
        (∀ y y' : CReal,
          cad2dDyadicReal (spans[i]'hi).yLo hdr.scaleShift ≤ y →
          y ≤ cad2dDyadicReal (spans[i]'hi).yHi hdr.scaleShift →
          cad2dDyadicReal (spans[i]'hi).yLo hdr.scaleShift ≤ y' →
          y' ≤ cad2dDyadicReal (spans[i]'hi).yHi hdr.scaleShift →
          ((0 : CReal) < evalCad2DPolyReal P xS y ↔ (0 : CReal) < evalCad2DPolyReal P xS y'))) ∧
    (∀ (i : Nat) (hi : i < spans.length),
      (spans[i]'hi).kind = cad2dSpanRoot →
      ∃ (hb : (spans[i]'hi).barrierIdx < barriers.length) (r : CReal),
        cad2dDyadicReal (spans[i]'hi).yLo hdr.scaleShift < r ∧
        r < cad2dDyadicReal (spans[i]'hi).yHi hdr.scaleShift ∧
        evalCad2DPolyReal
          (cad2dSliceTerms pool (barriers[(spans[i]'hi).barrierIdx]'hb).termOff
            (barriers[(spans[i]'hi).barrierIdx]'hb).termLen) xS r = (0 : CReal) ∧
        ∀ (j : Nat) (hj : j < barriers.length), j ≠ (spans[i]'hi).barrierIdx →
          ∀ y : CReal,
            cad2dDyadicReal (spans[i]'hi).yLo hdr.scaleShift ≤ y →
            y ≤ cad2dDyadicReal (spans[i]'hi).yHi hdr.scaleShift →
            evalCad2DPolyReal
              (cad2dSliceTerms pool (barriers[j]'hj).termOff (barriers[j]'hj).termLen)
              xS y ≠ (0 : CReal)) ∧
    (∀ (i1 i2 : Nat) (hi1 : i1 < spans.length) (hi2 : i2 < spans.length),
      i1 < i2 →
      ∀ r1 r2 : CReal,
        r1 < cad2dDyadicReal (spans[i1]'hi1).yHi hdr.scaleShift →
        cad2dDyadicReal (spans[i2]'hi2).yLo hdr.scaleShift < r2 →
        r1 < r2) := by
  obtain ⟨_, _, _, _, _, hSpPos, _, _, _, _, _, _, _, hFirst, hLast, hEach, hAdj, _⟩ := hOk
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hyLo hyHi
    exact fiberSpans_cover_creal hSpPos (hFirst hSpPos).1 (hLast hSpPos).1
      (fun i hi0 hi1 => (hAdj i hi0 hi1).1) hyLo hyHi
  · intro i hi hSec j hj
    have hSp := hEach i hi
    rcases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨_, hAll⟩ | ⟨hRoot, _⟩
    · have hNz := (hAll j hj).2.2.2.2
      rcases evalBivIvRaw_cases (cad2dSliceTerms pool (barriers[j]'hj).termOff
          (barriers[j]'hj).termLen) hdr.scaleShift hdr.xSample hdr.xSample
          (spans[i]'hi).yLo (spans[i]'hi).yHi with hPos | hNeg | hZ
      · refine ⟨fun y hy0 hy1 => ?_, fun y y' hy0 hy1 hy0' hy1' => ?_⟩
        · exact ((evalBivIvRaw_sound (CReal.le_refl _) (CReal.le_refl _) hy0 hy1).1 hPos).2.symm
        · exact ⟨fun _ => (evalBivIvRaw_sound (CReal.le_refl _) (CReal.le_refl _) hy0' hy1').1 hPos,
                 fun _ => (evalBivIvRaw_sound (CReal.le_refl _) (CReal.le_refl _) hy0 hy1).1 hPos⟩
      · refine ⟨fun y hy0 hy1 => ?_, fun y y' hy0 hy1 hy0' hy1' => ?_⟩
        · exact ((evalBivIvRaw_sound (CReal.le_refl _) (CReal.le_refl _) hy0 hy1).2 hNeg).2
        · have h1 := (evalBivIvRaw_sound (CReal.le_refl _) (CReal.le_refl _) hy0 hy1).2 hNeg
          have h2 := (evalBivIvRaw_sound (CReal.le_refl _) (CReal.le_refl _) hy0' hy1').2 hNeg
          exact ⟨fun h => by grind, fun h => by grind⟩
      · exact absurd hZ hNz
    · rw [hSec] at hRoot; cases hRoot
  · intro i hi hRoot
    have hSp := hEach i hi
    have hYlt : (spans[i]'hi).yLo < (spans[i]'hi).yHi := hSp.2.2.2.2.2.2.2.2.2.2.2.1
    rcases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨hSec, _⟩ |
        ⟨_, hb, _, _, _, _, hLoOr, hHiEq, hEvLo, hEvHi, hOthers⟩
    · rw [hRoot] at hSec; cases hSec
    · let rb := barriers[(spans[i]'hi).barrierIdx]'hb
      let P := cad2dSliceTerms pool rb.termOff rb.termLen
      have hyltR : cad2dDyadicReal (spans[i]'hi).yLo hdr.scaleShift <
          cad2dDyadicReal (spans[i]'hi).yHi hdr.scaleShift :=
        (dyadic_lt_iff _ _ _).mpr hYlt
      have hFlip : (evalCad2DPolyReal P (cad2dDyadicReal hdr.xSample hdr.scaleShift)
            (cad2dDyadicReal (spans[i]'hi).yLo hdr.scaleShift) < (0 : CReal) ∧
          (0 : CReal) < evalCad2DPolyReal P (cad2dDyadicReal hdr.xSample hdr.scaleShift)
            (cad2dDyadicReal (spans[i]'hi).yHi hdr.scaleShift)) ∨
          ((0 : CReal) < evalCad2DPolyReal P (cad2dDyadicReal hdr.xSample hdr.scaleShift)
            (cad2dDyadicReal (spans[i]'hi).yLo hdr.scaleShift) ∧
          evalCad2DPolyReal P (cad2dDyadicReal hdr.xSample hdr.scaleShift)
            (cad2dDyadicReal (spans[i]'hi).yHi hdr.scaleShift) < (0 : CReal)) := by
        rcases hLoOr with h1 | hm1
        · right
          rw [h1] at hEvLo hHiEq; rw [hHiEq] at hEvHi
          exact ⟨(evalBivIvRaw_sound (CReal.le_refl _) (CReal.le_refl _)
                    (CReal.le_refl _) (CReal.le_refl _)).1 hEvLo,
                 (evalBivIvRaw_sound (CReal.le_refl _) (CReal.le_refl _)
                    (CReal.le_refl _) (CReal.le_refl _)).2 hEvHi⟩
        · left
          rw [hm1] at hEvLo hHiEq
          have hhi1 : (spans[i]'hi).hiSign = 1 := by omega
          rw [hhi1] at hEvHi
          exact ⟨(evalBivIvRaw_sound (CReal.le_refl _) (CReal.le_refl _)
                    (CReal.le_refl _) (CReal.le_refl _)).2 hEvLo,
                 (evalBivIvRaw_sound (CReal.le_refl _) (CReal.le_refl _)
                    (CReal.le_refl _) (CReal.le_refl _)).1 hEvHi⟩
      obtain ⟨r, hr0, hr1, hrz⟩ := evalCad2DPolyReal_ivt_y P _ hyltR hFlip
      refine ⟨hb, r, hr0, hr1, hrz, fun j hj hne y hy0 hy1 => ?_⟩
      have hNz := (hOthers j hj hne).2.2.2.2
      rcases evalBivIvRaw_cases (cad2dSliceTerms pool (barriers[j]'hj).termOff
          (barriers[j]'hj).termLen) hdr.scaleShift hdr.xSample hdr.xSample
          (spans[i]'hi).yLo (spans[i]'hi).yHi with hPos | hNeg | hZ
      · exact ((evalBivIvRaw_sound (CReal.le_refl _) (CReal.le_refl _) hy0 hy1).1 hPos).2.symm
      · exact ((evalBivIvRaw_sound (CReal.le_refl _) (CReal.le_refl _) hy0 hy1).2 hNeg).2
      · exact absurd hZ hNz
  · intro i1 i2 hi1 hi2 h12 r1 r2 hr1 hr2
    have hMono := fiberSpans_mono_yLo
      (fun i hi => (hEach i hi).2.2.2.2.2.2.2.2.2.2.2.1)
      (fun i hi0 hi1 => (hAdj i hi0 hi1).1)
      hi1 hi2 h12
    have hLe : cad2dDyadicReal (spans[i1]'hi1).yHi hdr.scaleShift ≤
        cad2dDyadicReal (spans[i2]'hi2).yLo hdr.scaleShift :=
      (dyadic_le_iff _ _ _).mpr hMono
    grind

/-! ## 6. Exact 2D Quadtree / Grid Partition Soundness (`quadtreeCover_exact_partition`) -/

/-- Insert an integer into a strictly ascending list (deduplicating). -/
private def intInsertSorted (x : Int) : List Int → List Int
  | [] => [x]
  | a :: as =>
    if x < a then x :: a :: as
    else if x = a then a :: as
    else a :: intInsertSorted x as

/-- Sort & deduplicate a list of integer coordinates into strictly ascending order. -/
private def intSortDedup (xs : List Int) : List Int :=
  xs.foldl (fun acc x => intInsertSorted x acc) []

/-- Strictly ascending predicate on a `List Int`. -/
private def IntStrictlySorted : List Int → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ IntStrictlySorted (b :: rest)

private theorem intInsertSorted_mem (x y : Int) (xs : List Int) :
    y ∈ intInsertSorted x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [intInsertSorted]
  | cons a as ih =>
    unfold intInsertSorted
    split
    · simp only [List.mem_cons]
    · split
      · rename_i heq; subst heq; simp only [List.mem_cons]; grind
      · simp only [List.mem_cons, ih]; grind

private theorem intInsertSorted_sorted (x : Int) (xs : List Int) (h : IntStrictlySorted xs) :
    IntStrictlySorted (intInsertSorted x xs) := by
  induction xs with
  | nil => trivial
  | cons a as ih =>
    unfold intInsertSorted
    split
    · exact ⟨by assumption, h⟩
    · split
      · exact h
      · rename_i hlt hne
        have hgt : a < x := by omega
        cases as with
        | nil => exact ⟨hgt, trivial⟩
        | cons b bs =>
          have ih' := ih h.2
          unfold intInsertSorted at ih' ⊢
          by_cases hxb : x < b
          · simp only [hxb, ↓reduceIte] at ih' ⊢; exact ⟨hgt, ih'⟩
          · simp only [hxb, ↓reduceIte] at ih' ⊢
            by_cases hxbe : x = b
            · simp only [hxbe, ↓reduceIte] at ih' ⊢; exact ⟨h.1, ih'⟩
            · simp only [hxbe, ↓reduceIte] at ih' ⊢; exact ⟨h.1, ih'⟩

private theorem intSortDedup_mem_and_sorted (xs : List Int) :
    IntStrictlySorted (intSortDedup xs) ∧ ∀ y, y ∈ intSortDedup xs ↔ y ∈ xs := by
  suffices h : ∀ (init rest : List Int), IntStrictlySorted init →
      IntStrictlySorted (rest.foldl (fun acc x => intInsertSorted x acc) init) ∧
      ∀ y, y ∈ rest.foldl (fun acc x => intInsertSorted x acc) init ↔ y ∈ init ∨ y ∈ rest by
    have h0 := h [] xs trivial
    unfold intSortDedup; exact ⟨h0.1, fun y => by simpa using h0.2 y⟩
  intro init rest hinit
  induction rest generalizing init with
  | nil => exact ⟨hinit, fun y => by simp⟩
  | cons r rs ih =>
    have h1 := ih (intInsertSorted r init) (intInsertSorted_sorted r init hinit)
    refine ⟨h1.1, fun y => ?_⟩
    simp only [List.foldl_cons]
    rw [h1.2 y, intInsertSorted_mem]
    simp only [List.mem_cons]
    grind

private theorem strictlySorted_getElem_lt :
    ∀ {xs : List Int}, IntStrictlySorted xs →
      ∀ {i j : Nat} (hi : i < xs.length) (hj : j < xs.length), i < j → xs[i]'hi < xs[j]'hj
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | [_], _, i, j, hi, hj, hij => by simp at hi hj; omega
  | a :: b :: rest, ⟨hab, hrest⟩, i, j, hi, hj, hij => by
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        cases j' with
        | zero => exact hab
        | succ j'' =>
          have h2 := strictlySorted_getElem_lt hrest (i := 0) (j := j'' + 1)
            (by simp) (by simp at hj ⊢; omega) (by omega)
          exact Int.lt_trans hab h2
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        exact strictlySorted_getElem_lt hrest (i := i') (j := j')
          (by simp at hi ⊢; omega) (by simp at hj ⊢; omega) (by omega)

/-- Consecutive intervals `[xs[i], xs[i+1]]` extracted from a sorted breakpoint list. -/
private def intSegs : List Int → List (Int × Int)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: intSegs (b :: rest)

private theorem intSegs_strict_lt {xs : List Int} (h : IntStrictlySorted xs) :
    ∀ seg ∈ intSegs xs, seg.1 < seg.2 := by
  induction xs with
  | nil => intro seg hs; cases hs
  | cons a as ih =>
    cases as with
    | nil => intro seg hs; cases hs
    | cons b bs =>
      intro seg hs
      simp only [intSegs, List.mem_cons] at hs
      rcases hs with rfl | hrest
      · exact h.1
      · exact ih h.2 seg hrest

/-- Sum of segment lengths covering `[lo, hi]` across `segs` equals `hi - lo` when `lo, hi` are
breakpoints in a strictly sorted list `xs`. -/
private def segLenIn (lo hi : Int) (seg : Int × Int) : Nat :=
  if lo ≤ seg.1 ∧ seg.2 ≤ hi then (seg.2 - seg.1).toNat else 0

private def sumNat {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumNat f xs

private theorem sumNat_add {α : Type} (f g : α → Nat) (xs : List α) :
    sumNat (fun x => f x + g x) xs = sumNat f xs + sumNat g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sumNat, ih]; omega

private theorem sumNat_mul_left {α : Type} (c : Nat) (f : α → Nat) (xs : List α) :
    sumNat (fun x => c * f x) xs = c * sumNat f xs := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs ih => simp only [sumNat, ih, Nat.mul_add]

private theorem sumNat_mul_right {α : Type} (f : α → Nat) (c : Nat) (xs : List α) :
    sumNat (fun x => f x * c) xs = sumNat f xs * c := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs ih => simp only [sumNat, ih, Nat.add_mul]

private theorem sumNat_swap {α β : Type} (f : α → β → Nat) (xs : List α) (ys : List β) :
    sumNat (fun x => sumNat (fun y => f x y) ys) xs =
      sumNat (fun y => sumNat (fun x => f x y) xs) ys := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ihy => simp only [sumNat] at ihy ⊢; omega
  | cons x xs ihx =>
    simp only [sumNat, ihx, sumNat_add]

private theorem sumNat_eq_of_le {α : Type} {f g : α → Nat} {xs : List α}
    (hle : ∀ x ∈ xs, f x ≤ g x) (heq : sumNat f xs = sumNat g xs) :
    ∀ x ∈ xs, f x = g x := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons a as ih =>
    simp only [sumNat] at heq
    have ha : f a ≤ g a := hle a (by simp)
    have hrestLe : sumNat f as ≤ sumNat g as := by
      have hleAs : ∀ y ∈ as, f y ≤ g y := fun y hy => hle y (by simp [hy])
      clear heq ha ih hle
      induction as with
      | nil => exact Nat.le_refl 0
      | cons b bs ihb =>
        simp only [sumNat]
        exact Nat.add_le_add (hleAs b (by simp)) (ihb fun y hy => hleAs y (by simp [hy]))
    have hEqA : f a = g a := by omega
    have hEqRest : sumNat f as = sumNat g as := by omega
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact hEqA
    · exact ih (fun y hy => hle y (by simp [hy])) hEqRest x hx'

private theorem intSegs_sum_exact :
    ∀ (xs : List Int), IntStrictlySorted xs →
      ∀ (lo hi : Int), lo < hi → lo ∈ xs → hi ∈ xs →
        sumNat (segLenIn lo hi) (intSegs xs) = (hi - lo).toNat
  | [], _, _, _, _, hlo, _ => by cases hlo
  | [a], _, lo, hi, hlt, hlo, hhi => by
    simp only [List.mem_singleton] at hlo hhi; omega
  | a :: b :: rest, ⟨hab, hrest⟩, lo, hi, hlt, hlo, hhi => by
    have hMinRest : ∀ z ∈ b :: rest, b ≤ z := by
      intro z hz
      have hidx : ∃ j, ∃ hj : j < (b :: rest).length, (b :: rest)[j]'hj = z :=
        List.mem_iff_getElem.mp hz
      obtain ⟨j, hj, rfl⟩ := hidx
      cases j with
      | zero => exact Int.le_refl b
      | succ j' =>
        have hlt' := strictlySorted_getElem_lt hrest (i := 0) (j := j' + 1)
          (by simp) hj (by omega)
        exact Int.le_of_lt hlt'
    simp only [intSegs, sumNat]
    rw [List.mem_cons] at hlo hhi
    rcases hlo with rfl | hlo'
    · rcases hhi with hEq | hhi'
      · omega
      · have hleB : b ≤ hi := hMinRest hi hhi'
        have hSeg : segLenIn lo hi (lo, b) = (b - lo).toNat := by
          unfold segLenIn; simp only [Int.le_refl, hleB, and_self, ↓reduceIte]
        rw [hSeg]
        by_cases hbi : b = hi
        · subst hbi
          have hZero : sumNat (segLenIn lo b) (intSegs (b :: rest)) = 0 := by
            clear hSeg hhi'
            suffices hZ : ∀ ys : List Int, IntStrictlySorted ys → (∀ z ∈ ys, b ≤ z) →
                sumNat (segLenIn lo b) (intSegs ys) = 0 from
              hZ (b :: rest) hrest hMinRest
            intro ys hys hge
            induction ys with
            | nil => rfl
            | cons u us ihu =>
              cases us with
              | nil => rfl
              | cons v vs =>
                simp only [intSegs, sumNat]
                have huv : u < v := hys.1
                have hbu : b ≤ u := hge u (by simp)
                have h0 : segLenIn lo b (u, v) = 0 := by
                  unfold segLenIn; have hne : ¬ (lo ≤ u ∧ v ≤ b) := by omega
                  simp only [hne, ↓reduceIte]
                rw [h0, Nat.zero_add]
                exact ihu hys.2 fun z hz => hge z (by simp [hz])
          rw [hZero, Nat.add_zero]
        · have hblt : b < hi := by omega
          have hStep : sumNat (segLenIn lo hi) (intSegs (b :: rest)) =
              sumNat (segLenIn b hi) (intSegs (b :: rest)) := by
            suffices hEqS : ∀ ys : List Int, IntStrictlySorted ys → (∀ z ∈ ys, b ≤ z) →
                sumNat (segLenIn lo hi) (intSegs ys) = sumNat (segLenIn b hi) (intSegs ys) from
              hEqS (b :: rest) hrest hMinRest
            intro ys hys hge
            induction ys with
            | nil => rfl
            | cons u us ihu =>
              cases us with
              | nil => rfl
              | cons v vs =>
                simp only [intSegs, sumNat]
                have hbu : b ≤ u := hge u (by simp)
                have hseg : segLenIn lo hi (u, v) = segLenIn b hi (u, v) := by
                  unfold segLenIn
                  by_cases hv : v ≤ hi
                  · have h1 : lo ≤ u ∧ v ≤ hi := ⟨by omega, hv⟩
                    have h2 : b ≤ u ∧ v ≤ hi := ⟨hbu, hv⟩
                    rw [ite_true_eq h1, ite_true_eq h2]
                  · have h1 : ¬ (lo ≤ u ∧ v ≤ hi) := by omega
                    have h2 : ¬ (b ≤ u ∧ v ≤ hi) := by omega
                    rw [ite_false_eq h1, ite_false_eq h2]
                rw [hseg, ihu hys.2 fun z hz => hge z (by simp [hz])]
          rw [hStep, intSegs_sum_exact (b :: rest) hrest b hi hblt (by simp) hhi']
          omega
    · have hleLo : b ≤ lo := hMinRest lo hlo'
      have h0 : segLenIn lo hi (a, b) = 0 := by
        unfold segLenIn; have hne : ¬ (lo ≤ a ∧ b ≤ hi) := by omega
        simp only [hne, ↓reduceIte]
      rw [h0, Nat.zero_add]
      rcases hhi with rfl | hhi'
      · omega
      · exact intSegs_sum_exact (b :: rest) hrest lo hi hlt hlo' hhi'

private theorem intSegs_cover_creal_lt :
    ∀ (xs : List Int) (s : Nat), IntStrictlySorted xs →
      ∀ (a b : Int), a < b → a ∈ xs → b ∈ xs →
        ∀ (x : CReal), cad2dDyadicReal a s ≤ x → x ≤ cad2dDyadicReal b s →
          ∃ seg ∈ intSegs xs,
            a ≤ seg.1 ∧ seg.2 ≤ b ∧
            cad2dDyadicReal seg.1 s ≤ x ∧ x ≤ cad2dDyadicReal seg.2 s
  | [], _, _, _, _, _, ha, _, _, _, _ => by cases ha
  | [_], _, _, a, b, hab, ha, hb, _, _, _ => by
    simp only [List.mem_singleton] at ha hb; omega
  | u :: v :: rest, s, ⟨huv, hrest⟩, a, b, hab, ha, hb, x, hax, hxb => by
    have hMinRest : ∀ z ∈ v :: rest, v ≤ z := by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
      cases j with
      | zero => exact Int.le_refl v
      | succ j' =>
        exact Int.le_of_lt (strictlySorted_getElem_lt hrest (i := 0) (j := j' + 1)
          (by simp) hj (by omega))
    rw [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · omega
      · have hvb : v ≤ b := hMinRest b hb'
        rcases CReal.le_total x (cad2dDyadicReal v s) with hxv | hvx
        · exact ⟨(a, v), by simp [intSegs], Int.le_refl a, hvb, hax, hxv⟩
        · by_cases hveq : v = b
          · subst hveq
            have hxEq : x = cad2dDyadicReal v s := CReal.le_antisymm hxb hvx
            exact ⟨(a, v), by simp [intSegs], Int.le_refl a, Int.le_refl v,
              hax, hxEq ▸ CReal.le_refl _⟩
          · obtain ⟨seg, hmem, h1, h2, h3, h4⟩ :=
              intSegs_cover_creal_lt (v :: rest) s hrest v b (by omega) (by simp) hb' x hvx hxb
            exact ⟨seg, by simp [intSegs, hmem], Int.le_trans (Int.le_of_lt huv) h1, h2, h3, h4⟩
    · rcases hb with rfl | hb'
      · have := hMinRest a ha'; omega
      · obtain ⟨seg, hmem, h1, h2, h3, h4⟩ :=
          intSegs_cover_creal_lt (v :: rest) s hrest a b hab ha' hb' x hax hxb
        exact ⟨seg, by simp [intSegs, hmem], h1, h2, h3, h4⟩

private theorem leavesAreaSum_eq_sumNat (leaves : List Cad2DQuadLeafModel) :
    cad2dLeavesAreaSum leaves = sumNat (fun lf => cad2dBoxAreaNat lf.box) leaves := by
  suffices h : ∀ (init : Nat) (ls : List Cad2DQuadLeafModel),
      ls.foldl (fun acc lf => acc + cad2dBoxAreaNat lf.box) init =
        init + sumNat (fun lf => cad2dBoxAreaNat lf.box) ls by
    simpa [cad2dLeavesAreaSum] using h 0 leaves
  intro init ls
  induction ls generalizing init with
  | nil => simp [sumNat]
  | cons lf rest ih =>
    simp only [List.foldl_cons, sumNat]
    rw [ih (init + cad2dBoxAreaNat lf.box)]; omega

/-- **Exact 2D Quadtree / Grid Partition & Barrier-Exclusion Theorem**:
from `Cad2DQuadCoverOk pool barriers hdr leaves`:
1. **Complete continuous coverage**: EVERY continuous real point `(x, y) ∈ [X0/2^s, X1/2^s] ×
   [Y0/2^s, Y1/2^s]` lies in at least one leaf `lf ∈ leaves` (zero uncovered gaps!).
2. **Pairwise open-interior disjointness**: distinct leaves `i < j` have disjoint open interiors.
3. **Every `VALID` leaf is completely barrier-free & satisfies all signed constraints** at EVERY
   continuous point `(x, y)` in the leaf.
4. **Every `INVALID` leaf has a certified violating witness point** `(wx, wy)` inside the leaf
   (and `ALL_INVALID` leaves violate `barriers[witBarrier]` at EVERY point in the leaf)! -/
public theorem quadtreeCover_exact_partition
    {pool : List Cad2DTermModel} {barriers : List Cad2DBarrierModel}
    {hdr : Cad2DQuadHdrModel} {leaves : List Cad2DQuadLeafModel}
    (hOk : Cad2DQuadCoverOk pool barriers hdr leaves) :
    (∀ x y : CReal, hdr.target.ContainsReal hdr.scaleShift x y →
      ∃ lf ∈ leaves, lf.box.ContainsReal hdr.scaleShift x y) ∧
    (∀ (i j : Nat) (hi : i < leaves.length) (hj : j < leaves.length), i < j →
      Cad2DBoxDisjoint (leaves[i]'hi).box (leaves[j]'hj).box) ∧
    (∀ lf ∈ leaves, lf.status = cad2dLeafValid →
      ∀ (k : Nat) (hk : k < barriers.length),
        let b := barriers[k]'hk
        let P := cad2dSliceTerms pool b.termOff b.termLen
        (∀ x y : CReal, lf.box.ContainsReal hdr.scaleShift x y →
          evalCad2DPolyReal P x y ≠ (0 : CReal)) ∧
        (b.reqSign = 1 → ∀ x y : CReal, lf.box.ContainsReal hdr.scaleShift x y →
          (0 : CReal) < evalCad2DPolyReal P x y) ∧
        (b.reqSign = -1 → ∀ x y : CReal, lf.box.ContainsReal hdr.scaleShift x y →
          evalCad2DPolyReal P x y < (0 : CReal))) ∧
    (∀ lf ∈ leaves, (lf.status = cad2dLeafInvalid ∨ lf.status = cad2dLeafAllInvalid) →
      ∃ (hb : lf.witBarrier < barriers.length),
        let b := barriers[lf.witBarrier]'hb
        let P := cad2dSliceTerms pool b.termOff b.termLen
        lf.box.ContainsReal hdr.scaleShift
          (cad2dDyadicReal lf.witX hdr.scaleShift)
          (cad2dDyadicReal lf.witY hdr.scaleShift) ∧
        ((b.reqSign = 1 ∧
          evalCad2DPolyReal P
            (cad2dDyadicReal lf.witX hdr.scaleShift)
            (cad2dDyadicReal lf.witY hdr.scaleShift) < (0 : CReal)) ∨
         (b.reqSign = -1 ∧
          (0 : CReal) < evalCad2DPolyReal P
            (cad2dDyadicReal lf.witX hdr.scaleShift)
            (cad2dDyadicReal lf.witY hdr.scaleShift))) ∧
        (lf.status = cad2dLeafAllInvalid →
          ∀ x y : CReal, lf.box.ContainsReal hdr.scaleShift x y →
            (b.reqSign = 1 → evalCad2DPolyReal P x y < (0 : CReal)) ∧
            (b.reqSign = -1 → (0 : CReal) < evalCad2DPolyReal P x y))) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hTxLt, _, _, hTyLt, _, hDisj, hAreaEq, hEach⟩ := hOk
  refine ⟨?_, hDisj.2.2, ?_, ?_⟩
  · -- 1. Complete continuous coverage via exact coordinate-grid refinement
    intro x y hInT
    let rawXs : List Int := hdr.target.xLo :: hdr.target.xHi ::
      leaves.flatMap fun lf => [lf.box.xLo, lf.box.xHi]
    let rawYs : List Int := hdr.target.yLo :: hdr.target.yHi ::
      leaves.flatMap fun lf => [lf.box.yLo, lf.box.yHi]
    let xs := intSortDedup rawXs
    let ys := intSortDedup rawYs
    have hXsS := (intSortDedup_mem_and_sorted rawXs).1
    have hXsM := (intSortDedup_mem_and_sorted rawXs).2
    have hYsS := (intSortDedup_mem_and_sorted rawYs).1
    have hYsM := (intSortDedup_mem_and_sorted rawYs).2
    have hTx0Mem : hdr.target.xLo ∈ xs := (hXsM _).mpr (by simp [rawXs])
    have hTx1Mem : hdr.target.xHi ∈ xs := (hXsM _).mpr (by simp [rawXs])
    have hTy0Mem : hdr.target.yLo ∈ ys := (hYsM _).mpr (by simp [rawYs])
    have hTy1Mem : hdr.target.yHi ∈ ys := (hYsM _).mpr (by simp [rawYs])
    obtain ⟨sx, hsxMem, hsxLo, hsxHi, hxSegLo, hxSegHi⟩ :=
      intSegs_cover_creal_lt xs hdr.scaleShift hXsS hdr.target.xLo hdr.target.xHi
        hTxLt hTx0Mem hTx1Mem x hInT.1 hInT.2.1
    obtain ⟨sy, hsyMem, hsyLo, hsyHi, hySegLo, hySegHi⟩ :=
      intSegs_cover_creal_lt ys hdr.scaleShift hYsS hdr.target.yLo hdr.target.yHi
        hTyLt hTy0Mem hTy1Mem y hInT.2.2.1 hInT.2.2.2
    let cellArea : (Int × Int) → (Int × Int) → Nat :=
      fun u v => segLenIn hdr.target.xLo hdr.target.xHi u *
                 segLenIn hdr.target.yLo hdr.target.yHi v
    let leafCoversCell : Cad2DQuadLeafModel → (Int × Int) → (Int × Int) → Nat :=
      fun lf u v => if lf.box.xLo ≤ u.1 ∧ u.2 ≤ lf.box.xHi ∧
                       lf.box.yLo ≤ v.1 ∧ v.2 ≤ lf.box.yHi then 1 else 0
    have hLeafArea : ∀ (i : Nat) (hi : i < leaves.length),
        cad2dBoxAreaNat (leaves[i]'hi).box =
          sumNat (fun u => sumNat (fun v => leafCoversCell (leaves[i]'hi) u v * cellArea u v)
            (intSegs ys)) (intSegs xs) := by
      intro i hi
      have hLi := hEach i hi
      obtain ⟨hLx0T, hLxLt, hLx1T, hLy0T, hLyLt, hLy1T, _⟩ := hLi
      have hLfMem : leaves[i]'hi ∈ leaves := List.getElem_mem hi
      have hLx0M : (leaves[i]'hi).box.xLo ∈ xs :=
        (hXsM _).mpr (by simp [rawXs]; right; right; exact ⟨leaves[i]'hi, hLfMem, Or.inl rfl⟩)
      have hLx1M : (leaves[i]'hi).box.xHi ∈ xs :=
        (hXsM _).mpr (by simp [rawXs]; right; right; exact ⟨leaves[i]'hi, hLfMem, Or.inr rfl⟩)
      have hLy0M : (leaves[i]'hi).box.yLo ∈ ys :=
        (hYsM _).mpr (by simp [rawYs]; right; right; exact ⟨leaves[i]'hi, hLfMem, Or.inl rfl⟩)
      have hLy1M : (leaves[i]'hi).box.yHi ∈ ys :=
        (hYsM _).mpr (by simp [rawYs]; right; right; exact ⟨leaves[i]'hi, hLfMem, Or.inr rfl⟩)
      have hSumX := intSegs_sum_exact xs hXsS _ _ hLxLt hLx0M hLx1M
      have hSumY := intSegs_sum_exact ys hYsS _ _ hLyLt hLy0M hLy1M
      unfold cad2dBoxAreaNat
      rw [← hSumX, ← hSumY]
      have hTermEq : ∀ u ∈ intSegs xs, ∀ v ∈ intSegs ys,
          leafCoversCell (leaves[i]'hi) u v * cellArea u v =
            segLenIn (leaves[i]'hi).box.xLo (leaves[i]'hi).box.xHi u *
            segLenIn (leaves[i]'hi).box.yLo (leaves[i]'hi).box.yHi v := by
        intro u _ v _
        dsimp [leafCoversCell, cellArea, segLenIn]
        by_cases h1 : (leaves[i]'hi).box.xLo ≤ u.1 ∧ u.2 ≤ (leaves[i]'hi).box.xHi
        · by_cases h2 : (leaves[i]'hi).box.yLo ≤ v.1 ∧ v.2 ≤ (leaves[i]'hi).box.yHi
          · have hAll : (leaves[i]'hi).box.xLo ≤ u.1 ∧ u.2 ≤ (leaves[i]'hi).box.xHi ∧
                (leaves[i]'hi).box.yLo ≤ v.1 ∧ v.2 ≤ (leaves[i]'hi).box.yHi :=
              ⟨h1.1, h1.2, h2.1, h2.2⟩
            have hA : hdr.target.xLo ≤ u.1 ∧ u.2 ≤ hdr.target.xHi :=
              ⟨Int.le_trans hLx0T h1.1, Int.le_trans h1.2 hLx1T⟩
            have hB : hdr.target.yLo ≤ v.1 ∧ v.2 ≤ hdr.target.yHi :=
              ⟨Int.le_trans hLy0T h2.1, Int.le_trans h2.2 hLy1T⟩
            rw [ite_true_eq hAll, Nat.one_mul, ite_true_eq hA, ite_true_eq hB,
                ite_true_eq h1, ite_true_eq h2]
          · have hN : ¬ ((leaves[i]'hi).box.xLo ≤ u.1 ∧ u.2 ≤ (leaves[i]'hi).box.xHi ∧
                (leaves[i]'hi).box.yLo ≤ v.1 ∧ v.2 ≤ (leaves[i]'hi).box.yHi) := by grind
            rw [ite_false_eq hN, Nat.zero_mul, ite_true_eq h1, ite_false_eq h2, Nat.mul_zero]
        · have hN : ¬ ((leaves[i]'hi).box.xLo ≤ u.1 ∧ u.2 ≤ (leaves[i]'hi).box.xHi ∧
              (leaves[i]'hi).box.yLo ≤ v.1 ∧ v.2 ≤ (leaves[i]'hi).box.yHi) := by grind
          rw [ite_false_eq hN, Nat.zero_mul, ite_false_eq h1, Nat.zero_mul]
      have hFold : ∀ (us : List (Int × Int)), (∀ u ∈ us, u ∈ intSegs xs) →
          sumNat (fun u => sumNat (fun v => leafCoversCell (leaves[i]'hi) u v * cellArea u v)
            (intSegs ys)) us =
          sumNat (fun u => segLenIn (leaves[i]'hi).box.xLo (leaves[i]'hi).box.xHi u *
            sumNat (segLenIn (leaves[i]'hi).box.yLo (leaves[i]'hi).box.yHi) (intSegs ys)) us := by
        intro us hus
        induction us with
        | nil => rfl
        | cons u us' ihu =>
          simp only [sumNat]
          have hIn : sumNat (fun v => leafCoversCell (leaves[i]'hi) u v * cellArea u v)
              (intSegs ys) =
              segLenIn (leaves[i]'hi).box.xLo (leaves[i]'hi).box.xHi u *
              sumNat (segLenIn (leaves[i]'hi).box.yLo (leaves[i]'hi).box.yHi) (intSegs ys) := by
            rw [← sumNat_mul_left]
            suffices hEqV : ∀ (vs : List (Int × Int)), (∀ v ∈ vs, v ∈ intSegs ys) →
                sumNat (fun v => leafCoversCell (leaves[i]'hi) u v * cellArea u v) vs =
                sumNat (fun v => segLenIn (leaves[i]'hi).box.xLo (leaves[i]'hi).box.xHi u *
                  segLenIn (leaves[i]'hi).box.yLo (leaves[i]'hi).box.yHi v) vs from
              hEqV (intSegs ys) fun _ hv => hv
            intro vs hvs
            induction vs with
            | nil => rfl
            | cons v vs' ihv =>
              simp only [sumNat, hTermEq u (hus u (by simp)) v (hvs v (by simp)),
                ihv (fun w hw => hvs w (by simp [hw]))]
          rw [hIn, ihu (fun w hw => hus w (by simp [hw]))]
      rw [hFold (intSegs xs) (fun _ hu => hu), sumNat_mul_right]
    -- Total target area equals sum of cellArea over all (u, v)
    have hTargetSum : cad2dBoxAreaNat hdr.target =
        sumNat (fun u => sumNat (fun v => cellArea u v) (intSegs ys)) (intSegs xs) := by
      unfold cad2dBoxAreaNat
      rw [← intSegs_sum_exact xs hXsS _ _ hTxLt hTx0Mem hTx1Mem,
          ← intSegs_sum_exact ys hYsS _ _ hTyLt hTy0Mem hTy1Mem]
      rw [← sumNat_mul_right]
      suffices hEqU : ∀ us : List (Int × Int),
          sumNat (fun u => segLenIn hdr.target.xLo hdr.target.xHi u *
            sumNat (segLenIn hdr.target.yLo hdr.target.yHi) (intSegs ys)) us =
          sumNat (fun u => sumNat (fun v => cellArea u v) (intSegs ys)) us from
        hEqU (intSegs xs)
      intro us
      induction us with
      | nil => rfl
      | cons u us' ihu =>
        simp only [sumNat, ← sumNat_mul_left, cellArea]
    -- Count of leaves covering cell (u, v) is ≤ 1 by pairwise disjointness
    have hCountLe1 : ∀ u ∈ intSegs xs, ∀ v ∈ intSegs ys,
        sumNat (fun lf => leafCoversCell lf u v) leaves ≤ 1 := by
      intro u hu v hv
      have huLt : u.1 < u.2 := intSegs_strict_lt hXsS u hu
      have hvLt : v.1 < v.2 := intSegs_strict_lt hYsS v hv
      suffices hAtMost : ∀ (ls : List Cad2DQuadLeafModel),
          (∀ (i j : Nat) (hi : i < ls.length) (hj : j < ls.length), i < j →
            Cad2DBoxDisjoint (ls[i]'hi).box (ls[j]'hj).box) →
          sumNat (fun lf => leafCoversCell lf u v) ls ≤ 1 from
        hAtMost leaves hDisj.2.2
      intro ls hD
      induction ls with
      | nil => exact Nat.zero_le 1
      | cons lf rest ih =>
        simp only [sumNat]
        by_cases hCov : lf.box.xLo ≤ u.1 ∧ u.2 ≤ lf.box.xHi ∧
            lf.box.yLo ≤ v.1 ∧ v.2 ≤ lf.box.yHi
        · have h1 : leafCoversCell lf u v = 1 := by
            dsimp [leafCoversCell]; rw [ite_true_eq hCov]
          have hRest0 : sumNat (fun l => leafCoversCell l u v) rest = 0 := by
            suffices hZ : ∀ (k : Nat) (hk : k < rest.length),
                leafCoversCell (rest[k]'hk) u v = 0 by
              clear ih hD h1
              induction rest with
              | nil => rfl
              | cons r rs ihr =>
                simp only [sumNat]
                have hr0 : leafCoversCell r u v = 0 := hZ 0 (by simp)
                rw [hr0, Nat.zero_add]
                exact ihr (fun k hk => hZ (k + 1) (by simp; omega))
            intro k hk
            have hDisj0 := hD 0 (k + 1) (by simp) (by simp; omega) (by omega)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hDisj0
            dsimp [leafCoversCell]
            have hNc : ¬ ((rest[k]'hk).box.xLo ≤ u.1 ∧ u.2 ≤ (rest[k]'hk).box.xHi ∧
                (rest[k]'hk).box.yLo ≤ v.1 ∧ v.2 ≤ (rest[k]'hk).box.yHi) := by
              intro hCov2; rcases hDisj0 with hA | hB | hC | hD' <;> omega
            simp only [hNc, ↓reduceIte]
          rw [h1, hRest0]; omega
        · have h0 : leafCoversCell lf u v = 0 := by
            dsimp [leafCoversCell]; rw [ite_false_eq hCov]
          rw [h0, Nat.zero_add]
          exact ih fun i j hi hj hij => by
            have h := hD (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)
            simpa only [List.getElem_cons_succ] using h
    -- Sum equality forces count(sx, sy) = 1!
    have hSumSwap : cad2dLeavesAreaSum leaves =
        sumNat (fun u => sumNat (fun v =>
          sumNat (fun lf => leafCoversCell lf u v) leaves * cellArea u v)
          (intSegs ys)) (intSegs xs) := by
      rw [leavesAreaSum_eq_sumNat]
      have hStep1 : sumNat (fun lf => cad2dBoxAreaNat lf.box) leaves =
          sumNat (fun lf => sumNat (fun u =>
            sumNat (fun v => leafCoversCell lf u v * cellArea u v) (intSegs ys))
            (intSegs xs)) leaves := by
        suffices hE : ∀ (ls : List Cad2DQuadLeafModel),
            (∀ l ∈ ls, cad2dBoxAreaNat l.box =
              sumNat (fun u => sumNat (fun v => leafCoversCell l u v * cellArea u v)
                (intSegs ys)) (intSegs xs)) →
            sumNat (fun l => cad2dBoxAreaNat l.box) ls =
            sumNat (fun l => sumNat (fun u =>
              sumNat (fun v => leafCoversCell l u v * cellArea u v) (intSegs ys))
              (intSegs xs)) ls from
          hE leaves fun l hl => by
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl; exact hLeafArea i hi
        intro ls hls
        induction ls with
        | nil => rfl
        | cons l rs ihr =>
          simp only [sumNat, hls l (by simp), ihr (fun x hx => hls x (by simp [hx]))]
      rw [hStep1, sumNat_swap]
      suffices hEqU : ∀ us : List (Int × Int),
          sumNat (fun u => sumNat (fun lf =>
            sumNat (fun v => leafCoversCell lf u v * cellArea u v) (intSegs ys)) leaves) us =
          sumNat (fun u => sumNat (fun v =>
            sumNat (fun lf => leafCoversCell lf u v) leaves * cellArea u v) (intSegs ys)) us from
        hEqU (intSegs xs)
      intro us
      induction us with
      | nil => rfl
      | cons u us' ihu =>
        simp only [sumNat, ihu]
        congr 1
        rw [sumNat_swap]
        suffices hEqV : ∀ vs : List (Int × Int),
            sumNat (fun v => sumNat (fun lf => leafCoversCell lf u v * cellArea u v) leaves) vs =
            sumNat (fun v => sumNat (fun lf => leafCoversCell lf u v) leaves * cellArea u v) vs from
          hEqV (intSegs ys)
        intro vs
        induction vs with
        | nil => rfl
        | cons v vs' ihv => simp only [sumNat, sumNat_mul_right]
    rw [hSumSwap, hTargetSum] at hAreaEq
    have hRowLe : ∀ u ∈ intSegs xs,
        sumNat (fun v => sumNat (fun lf => leafCoversCell lf u v) leaves * cellArea u v)
          (intSegs ys) ≤
        sumNat (fun v => cellArea u v) (intSegs ys) := by
      intro u hu
      suffices hL : ∀ vs : List (Int × Int), (∀ v ∈ vs, v ∈ intSegs ys) →
          sumNat (fun v => sumNat (fun lf => leafCoversCell lf u v) leaves * cellArea u v) vs ≤
          sumNat (fun v => cellArea u v) vs from
        hL (intSegs ys) fun _ hv => hv
      intro vs hvs
      induction vs with
      | nil => exact Nat.le_refl 0
      | cons v vs' ihv =>
        simp only [sumNat]
        have hc := hCountLe1 u hu v (hvs v (by simp))
        have hm : sumNat (fun lf => leafCoversCell lf u v) leaves * cellArea u v ≤
            cellArea u v := by
          have := Nat.mul_le_mul_right (cellArea u v) hc; simpa using this
        exact Nat.add_le_add hm (ihv fun w hw => hvs w (by simp [hw]))
    have hRowEq := sumNat_eq_of_le hRowLe hAreaEq sx hsxMem
    have hCellLe : ∀ v ∈ intSegs ys,
        sumNat (fun lf => leafCoversCell lf sx v) leaves * cellArea sx v ≤ cellArea sx v := by
      intro v hv
      have := Nat.mul_le_mul_right (cellArea sx v) (hCountLe1 sx hsxMem v hv)
      simpa using this
    have hCellEq := sumNat_eq_of_le hCellLe hRowEq sy hsyMem
    have hAreaPos : 0 < cellArea sx sy := by
      have hsxLt := intSegs_strict_lt hXsS sx hsxMem
      have hsyLt := intSegs_strict_lt hYsS sy hsyMem
      dsimp [cellArea, segLenIn]
      have hxB : hdr.target.xLo ≤ sx.1 ∧ sx.2 ≤ hdr.target.xHi := ⟨hsxLo, hsxHi⟩
      have hyB : hdr.target.yLo ≤ sy.1 ∧ sy.2 ≤ hdr.target.yHi := ⟨hsyLo, hsyHi⟩
      rw [ite_true_eq hxB, ite_true_eq hyB]
      exact Nat.mul_pos (by omega) (by omega)
    have hCntPos : 0 < sumNat (fun lf => leafCoversCell lf sx sy) leaves := by
      by_cases h0 : sumNat (fun lf => leafCoversCell lf sx sy) leaves = 0
      · rw [h0, Nat.zero_mul] at hCellEq; omega
      · omega
    have hExLeaf : ∀ ls : List Cad2DQuadLeafModel,
        0 < sumNat (fun lf => leafCoversCell lf sx sy) ls →
        ∃ lf ∈ ls, leafCoversCell lf sx sy = 1 := by
      intro ls hpos
      induction ls with
      | nil => simp [sumNat] at hpos
      | cons l rs ihr =>
        simp only [sumNat] at hpos
        by_cases h1 : leafCoversCell l sx sy = 1
        · exact ⟨l, by simp, h1⟩
        · have h0 : leafCoversCell l sx sy = 0 := by
            dsimp [leafCoversCell] at h1 ⊢
            by_cases hc : l.box.xLo ≤ sx.1 ∧ sx.2 ≤ l.box.xHi ∧
                l.box.yLo ≤ sy.1 ∧ sy.2 ≤ l.box.yHi
            · rw [ite_true_eq hc] at h1; exact absurd rfl h1
            · rw [ite_false_eq hc]
          rw [h0, Nat.zero_add] at hpos
          obtain ⟨lf, hmem, hlf1⟩ := ihr hpos
          exact ⟨lf, by simp [hmem], hlf1⟩
    obtain ⟨lf, hlfMem, hlfCov⟩ := hExLeaf leaves hCntPos
    have hBounds : lf.box.xLo ≤ sx.1 ∧ sx.2 ≤ lf.box.xHi ∧
        lf.box.yLo ≤ sy.1 ∧ sy.2 ≤ lf.box.yHi := by
      dsimp [leafCoversCell] at hlfCov; split at hlfCov
      · assumption
      · cases hlfCov
    exact ⟨lf, hlfMem,
      CReal.le_trans ((dyadic_le_iff _ _ _).mpr hBounds.1) hxSegLo,
      CReal.le_trans hxSegHi ((dyadic_le_iff _ _ _).mpr hBounds.2.1),
      CReal.le_trans ((dyadic_le_iff _ _ _).mpr hBounds.2.2.1) hySegLo,
      CReal.le_trans hySegHi ((dyadic_le_iff _ _ _).mpr hBounds.2.2.2)⟩
  · -- 3. VALID leaf sign invariance
    intro lf hlfMem hVal k hk
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hlfMem
    rcases (hEach i hi).2.2.2.2.2.2 with ⟨_, hSignInv⟩ | ⟨hInvOr, _⟩
    · have hB := boxSignInv_no_barrier_zeros hSignInv k hk
      exact ⟨hB.1, hB.2.1, hB.2.2.1⟩
    · rw [hVal] at hInvOr; rcases hInvOr with h | h <;> cases h
  · -- 4. INVALID / ALL_INVALID witness soundness
    intro lf hlfMem hInv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hlfMem
    rcases (hEach i hi).2.2.2.2.2.2 with ⟨hVal, _⟩ |
        ⟨_, hwx0, hwx1, hwy0, hwy1, hb, _, _, _, _, hReqOr, hEvWit, hAllInv⟩
    · rw [hVal] at hInv; rcases hInv with h | h <;> cases h
    · refine ⟨hb, ⟨(dyadic_le_iff _ _ _).mpr hwx0, (dyadic_le_iff _ _ _).mpr hwx1,
        (dyadic_le_iff _ _ _).mpr hwy0, (dyadic_le_iff _ _ _).mpr hwy1⟩, ?_, ?_⟩
      · rcases hReqOr with h1 | hm1
        · left; refine ⟨h1, ?_⟩
          rw [h1] at hEvWit
          exact (evalBivIvRaw_sound (CReal.le_refl _) (CReal.le_refl _)
            (CReal.le_refl _) (CReal.le_refl _)).2 hEvWit
        · right; refine ⟨hm1, ?_⟩
          have h1 : -(barriers[(leaves[i]'hi).witBarrier]'hb).reqSign = 1 := by omega
          rw [h1] at hEvWit
          exact (evalBivIvRaw_sound (CReal.le_refl _) (CReal.le_refl _)
            (CReal.le_refl _) (CReal.le_refl _)).1 hEvWit
      · intro hAll x y hIn
        have hBoxEv := hAllInv hAll
        constructor
        · intro h1; rw [h1] at hBoxEv; exact (evalBivIv_sound hIn).2 hBoxEv
        · intro hm1
          have h1 : -(barriers[(leaves[i]'hi).witBarrier]'hb).reqSign = 1 := by omega
          rw [h1] at hBoxEv; exact (evalBivIv_sound hIn).1 hBoxEv

/-- **Top-Level Composite 2D CAD Soundness (`cad2d_all_sound`)**:
combines barrier integrity, vertical fiber coverage, exact 2D quadtree coverage, and
(when `modeFlags = cad2dModeAll = 3`) cross-linked fiber-to-quadtree domain alignment
(`target.xLo ≤ fiberHdr.xSample ≤ target.xHi`, `fiberHdr.yDom = target.y`). -/
public theorem cad2d_all_sound
    {cert : Cad2DCertHdrModel} {pool : List Cad2DTermModel}
    {barriers : List Cad2DBarrierModel}
    {spans : List Cad2DFiberSpanModel} {leaves : List Cad2DQuadLeafModel}
    (hAll : Cad2DAllOk cert pool barriers spans leaves) :
    Cad2DBarriersOk pool barriers ∧
    (cert.modeFlags % 2 = 1 →
      ∀ y : CReal,
        cad2dDyadicReal cert.fiberHdr.yDomLo cert.scaleShift ≤ y →
        y ≤ cad2dDyadicReal cert.fiberHdr.yDomHi cert.scaleShift →
        ∃ (i : Nat) (hi : i < spans.length),
          cad2dDyadicReal (spans[i]'hi).yLo cert.scaleShift ≤ y ∧
          y ≤ cad2dDyadicReal (spans[i]'hi).yHi cert.scaleShift) ∧
    (cert.modeFlags / 2 = 1 →
      ∀ x y : CReal, cert.quadHdr.target.ContainsReal cert.scaleShift x y →
        ∃ lf ∈ leaves, lf.box.ContainsReal cert.scaleShift x y) ∧
    (cert.modeFlags = cad2dModeAll →
      cert.quadHdr.target.xLo ≤ cert.fiberHdr.xSample ∧
      cert.fiberHdr.xSample ≤ cert.quadHdr.target.xHi ∧
      cert.fiberHdr.yDomLo = cert.quadHdr.target.yLo ∧
      cert.fiberHdr.yDomHi = cert.quadHdr.target.yHi) := by
  obtain ⟨_, _, _, _, _, hBar, hFib, hQuad, hLink⟩ := hAll
  refine ⟨hBar, fun hm1 y hy0 hy1 => ?_, fun hm2 x y hIn => ?_, hLink⟩
  · obtain ⟨hEqS, hF⟩ := hFib hm1
    rw [← hEqS] at hy0 hy1 ⊢
    exact (fiberLift_sector_sign_invariant hF).1 y hy0 hy1
  · obtain ⟨hEqS, hQ⟩ := hQuad hm2
    rw [← hEqS] at hIn ⊢
    exact (quadtreeCover_exact_partition hQ).1 x y hIn

/-! ## 7. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 cad2dDivFloor2s_sound
#assert_std3 cad2dDivCeil2s_sound
#assert_std3 cad2dPowNonnegLo_sound
#assert_std3 cad2dPowNonnegHi_sound
#assert_std3 cad2dPowLo_sound
#assert_std3 cad2dPowHi_sound
#assert_std3 cad2dIvMulLo_sound
#assert_std3 cad2dIvMulHi_sound
#assert_std3 evalBivIvRaw_sound
#assert_std3 evalBivIv_sound
#assert_std3 evalBivIvRaw_cases
#assert_std3 boxSignInv_no_barrier_zeros
#assert_std3 evalCad2DPolyReal_ivt_y
#assert_std3 fiberLift_sector_sign_invariant
#assert_std3 quadtreeCover_exact_partition
#assert_std3 cad2d_all_sound

end LeanQbe.T.Examples.BRep.Query.Proofs
