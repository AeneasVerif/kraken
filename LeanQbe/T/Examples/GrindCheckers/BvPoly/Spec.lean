/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.NatBytes

/-!
# `GrindCheckers.BvPoly.Spec`: Sparse Multivariate `BitVec w` / `ZMod (2^w)` Polynomial Semantics

Pure, arch-free, `<= std3` specification and soundness theorems for modular-ring polynomial
certificates over `BitVec w` (`ZMod (2^w)`) for `w ∈ {8, 16, 32, 64}`:

* **Ring homomorphism `BitVec.truncate w`**: because `2^w ∣ 2^64` for every `w ∈ {8, 16, 32, 64}`,
  wrapping 64-bit arithmetic `(+, -, *)` masked by `widthMask w` is an exact ring homomorphism onto
  `BitVec w`.
* **SWAR 128-bit packed monomials**: two 64-bit words `(m0, m1)` pack 16 variable exponents
  (`x_0 .. x_15`, 7 bits each, `0..127`). When `(m0 &&& 0x8080808080808080) = 0` and
  `(m1 &&& 0x8080808080808080) = 0`, 64-bit addition `m0a + m0b` has zero inter-byte carry, so
  `evalMonom (m0a + m0b) (m1a + m1b) env = evalMonom m0a m1a env * evalMonom m0b m1b env`.
* **`BVP1` wire format**: 64-bit little-endian word stream encoding:
  - **Mode 0 (`EQ_IDEAL`)**: `lhs - rhs = ∑ q_i * p_i (mod 2^w)`, where `lhs` and `rhs` are
    sums of products `∑ (A_j * B_j)` and `p_i` are ideal hypotheses `p_i(x) = 0 (mod 2^w)`.
  - **Mode 1 (`UNSAT_NULLSTELLENSATZ`)**: `1 = ∑ q_i * p_i (mod 2^w)` refuting `⋀ p_i(x) = 0`.
* **Soundness (`<= std3`)**: `bvPoly_eq_sound` and `bvPoly_unsat_sound`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.BvPoly

open LeanQbe.T.Native

/-! ## 1. Width Masks & Modular Ring Homomorphism (`BitVec 64 → BitVec w`) -/

/-- Little-endian ASCII `'BVP1'` (`0x31505642`). -/
@[expose] public def bvPolyMagic : BitVec 64 := 0x31505642#64

/-- High-bit mask for 8 packed exponent bytes in one `u64` (`0x80` per byte). -/
@[expose] public def monomHiMask : BitVec 64 := 0x8080808080808080#64

/-- Supported modular bit-widths `w ∈ {8, 16, 32, 64}`. -/
@[expose] public def ValidWidth (w : Nat) : Prop :=
  w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64

/-- Low-bit mask `2^w - 1` in `BitVec 64` for `w ∈ {8, 16, 32, 64}`. -/
@[expose] public def widthMask (w : Nat) : BitVec 64 :=
  match w with
  | 8 => 0xFF#64
  | 16 => 0xFFFF#64
  | 32 => 0xFFFFFFFF#64
  | 64 => 0xFFFFFFFFFFFFFFFF#64
  | _ => 0#64

public theorem validWidth_le64 {w : Nat} (hw : ValidWidth w) : w ≤ 64 := by
  rcases hw with rfl | rfl | rfl | rfl <;> omega

public theorem validWidth_pos {w : Nat} (hw : ValidWidth w) : 0 < w := by
  rcases hw with rfl | rfl | rfl | rfl <;> omega

public theorem validWidth_dvd_pow64 {w : Nat} (hw : ValidWidth w) : 2 ^ w ∣ 2 ^ 64 := by
  rcases hw with rfl | rfl | rfl | rfl <;> decide

/-- `BitVec.truncate w` preserves addition for `w ≤ 64`. -/
public theorem truncate_add {w : Nat} (hw : w ≤ 64) (a b : BitVec 64) :
    (a + b).truncate w = a.truncate w + b.truncate w := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_add]
  have hdvd : 2 ^ w ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hw
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod]

/-- `BitVec.truncate w` preserves multiplication for `w ≤ 64`. -/
public theorem truncate_mul {w : Nat} (hw : w ≤ 64) (a b : BitVec 64) :
    (a * b).truncate w = a.truncate w * b.truncate w := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_mul]
  have hdvd : 2 ^ w ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hw
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mul_mod]

/-- `BitVec.truncate w` maps `0#64` to `0#w`. -/
public theorem truncate_zero (w : Nat) : (0#64).truncate w = 0#w := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate]

/-- `BitVec.truncate w` maps `1#64` to `1#w` for `0 < w`. -/
public theorem truncate_one {w : Nat} (hw : 0 < w) : (1#64).truncate w = 1#w := by
  apply BitVec.eq_of_toNat_eq
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  simp [BitVec.truncate, Nat.mod_eq_of_lt h1]

/-- `BitVec.truncate w` maps `-1#64` (`0xFFFFFFFFFFFFFFFF#64`) to `-1#w` for `w ≤ 64`. -/
public theorem truncate_neg_one {w : Nat} (hw : w ≤ 64) :
    (0xFFFFFFFFFFFFFFFF#64).truncate w = -(1#w) := by
  have h0 : (0xFFFFFFFFFFFFFFFF#64 + 1#64).truncate w = 0#w := by
    have : (0xFFFFFFFFFFFFFFFF#64 + 1#64 : BitVec 64) = 0#64 := by decide
    rw [this, truncate_zero]
  rw [truncate_add hw] at h0
  by_cases hz : w = 0
  · subst hz; exact Subsingleton.elim _ _
  · rw [truncate_one (by omega)] at h0
    have hadd : (0xFFFFFFFFFFFFFFFF#64).truncate w + 1#w + -(1#w) = 0#w + -(1#w) :=
      congrArg (· + -(1#w)) h0
    rw [BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self,
      BitVec.add_zero, BitVec.zero_add] at hadd
    exact hadd

/-- Masking by `widthMask w` yields `c.toNat % 2^w` for every supported width. -/
public theorem toNat_and_widthMask {w : Nat} (hw : ValidWidth w) (c : BitVec 64) :
    (c &&& widthMask w).toNat = c.toNat % 2 ^ w := by
  rcases hw with rfl | rfl | rfl | rfl
  · change c.toNat &&& (2 ^ 8 - 1) = c.toNat % 2 ^ 8
    exact Nat.and_two_pow_sub_one_eq_mod c.toNat 8
  · change c.toNat &&& (2 ^ 16 - 1) = c.toNat % 2 ^ 16
    exact Nat.and_two_pow_sub_one_eq_mod c.toNat 16
  · change c.toNat &&& (2 ^ 32 - 1) = c.toNat % 2 ^ 32
    exact Nat.and_two_pow_sub_one_eq_mod c.toNat 32
  · change c.toNat &&& (2 ^ 64 - 1) = c.toNat % 2 ^ 64
    exact Nat.and_two_pow_sub_one_eq_mod c.toNat 64

/-- A `BitVec 64` truncates to `0#w` iff its masked value under `widthMask w` is `0#64`. -/
public theorem truncate_eq_zero_iff_and_mask {w : Nat} (hw : ValidWidth w) (c : BitVec 64) :
    c.truncate w = 0#w ↔ (c &&& widthMask w) = 0#64 := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [toNat_and_widthMask hw]
    have ht := congrArg BitVec.toNat h
    simpa [BitVec.truncate, BitVec.toNat_setWidth] using ht
  · intro h
    apply BitVec.eq_of_toNat_eq
    have ht := congrArg BitVec.toNat h
    rw [toNat_and_widthMask hw] at ht
    simpa [BitVec.truncate, BitVec.toNat_setWidth] using ht

/-- `1#w ≠ 0#w` for every supported width `w ∈ {8, 16, 32, 64}`. -/
public theorem one_ne_zero_of_validWidth {w : Nat} (hw : ValidWidth w) :
    (1#w : BitVec w) ≠ 0#w := by
  rcases hw with rfl | rfl | rfl | rfl <;> decide

/-! ## 2. Packed 128-Bit Monomials & SWAR Addition Theorem -/

/-- Exact natural-number exponentiation on `BitVec w`. -/
@[expose] public def bvPow {w : Nat} (x : BitVec w) : Nat → BitVec w
  | 0 => 1#w
  | n + 1 => x * bvPow x n

public theorem bvPow_zero {w : Nat} (x : BitVec w) : bvPow x 0 = 1#w := rfl

public theorem bvPow_one {w : Nat} (x : BitVec w) : bvPow x 1 = x := by
  simp [bvPow]

public theorem bvPow_add {w : Nat} (x : BitVec w) (a b : Nat) :
    bvPow x (a + b) = bvPow x a * bvPow x b := by
  induction a with
  | zero => simp [bvPow]
  | succ a ih =>
    rw [Nat.succ_add, bvPow, ih, bvPow, BitVec.mul_assoc]

/-- Extract byte lane `k ∈ {0..7}` from a 64-bit packed exponent word. -/
@[expose] public def byteLane (m : BitVec 64) (k : Nat) : Nat :=
  (m.toNat >>> (8 * k)) % 256

/-- Evaluate the 8 variable lanes packed in one `BitVec 64` word from variable `base`. -/
@[expose] public def evalHalf {w : Nat} (m : BitVec 64) (env : Nat → BitVec w) (base : Nat) :
    BitVec w :=
  bvPow (env (base + 0)) (byteLane m 0) *
  bvPow (env (base + 1)) (byteLane m 1) *
  bvPow (env (base + 2)) (byteLane m 2) *
  bvPow (env (base + 3)) (byteLane m 3) *
  bvPow (env (base + 4)) (byteLane m 4) *
  bvPow (env (base + 5)) (byteLane m 5) *
  bvPow (env (base + 6)) (byteLane m 6) *
  bvPow (env (base + 7)) (byteLane m 7)

/-- Evaluate a 128-bit packed monomial `(m0, m1)` over 16 variables `x_0 .. x_15`. -/
@[expose] public def evalMonom {w : Nat} (m0 m1 : BitVec 64) (env : Nat → BitVec w) : BitVec w :=
  evalHalf m0 env 0 * evalHalf m1 env 8

/-- Valid packed monomial: MSB of every exponent byte is `0` (`e_k < 128`), ensuring carry-free
SWAR addition across all 16 lanes. -/
@[expose] public def monomValid (m0 m1 : BitVec 64) : Prop :=
  (m0 &&& monomHiMask) = 0#64 ∧ (m1 &&& monomHiMask) = 0#64

/-- Combined bitwise validity check matching C0 `((m0 | m1) & 0x8080808080808080ULL) == 0ULL`. -/
public theorem monomValid_of_or_and_eq_zero {m0 m1 : BitVec 64}
    (h : ((m0 ||| m1) &&& monomHiMask) = 0#64) : monomValid m0 m1 := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · have h' := congrArg (fun x => x.getLsbD i) h
    rw [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at h'
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases hm0 : m0.getLsbD i <;> cases hm1 : m1.getLsbD i <;>
      cases hmk : monomHiMask.getLsbD i <;> simp_all
  · have h' := congrArg (fun x => x.getLsbD i) h
    rw [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at h'
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases hm0 : m0.getLsbD i <;> cases hm1 : m1.getLsbD i <;>
      cases hmk : monomHiMask.getLsbD i <;> simp_all

public theorem evalHalf_zero {w : Nat} (env : Nat → BitVec w) (base : Nat) :
    evalHalf 0#64 env base = 1#w := by
  simp [evalHalf, byteLane, bvPow]

public theorem evalMonom_zero {w : Nat} (env : Nat → BitVec w) :
    evalMonom 0#64 0#64 env = 1#w := by
  simp [evalMonom, evalHalf_zero]

private theorem byteLane_lt_128_of_hiMask_zero (a : BitVec 64)
    (ha : (a &&& monomHiMask) = 0#64) (k : Nat) (hk : k < 8) :
    byteLane a k < 128 := by
  have hbit : a.getLsbD (8 * k + 7) = false := by
    have h' := congrArg (fun x => x.getLsbD (8 * k + 7)) ha
    have hm : monomHiMask.getLsbD (8 * k + 7) = true := by
      have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, hm, Bool.and_true] at h'
    exact h'
  have htb : Nat.testBit a.toNat (8 * k + 7) = false := by
    simpa [BitVec.getLsbD] using hbit
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not,
    Nat.pow_add, ← Nat.div_div_eq_div_mul] at htb
  unfold byteLane
  rw [Nat.shiftRight_eq_div_pow]
  omega

private theorem nat_div_pow8_add_no_carry (x y : Nat) :
    ∀ k : Nat,
      (∀ j < k, (x / 2 ^ (8 * j)) % 256 < 128 ∧ (y / 2 ^ (8 * j)) % 256 < 128) →
      (x + y) / 2 ^ (8 * k) = x / 2 ^ (8 * k) + y / 2 ^ (8 * k)
  | 0, _ => by simp
  | k + 1, h => by
    have ih := nat_div_pow8_add_no_carry x y k (fun j hj => h j (by omega))
    have hk := h k (by omega)
    have hpow : 2 ^ (8 * (k + 1)) = 2 ^ (8 * k) * 256 := by
      rw [Nat.mul_add, Nat.pow_add]
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ih]
    omega

private theorem byteLane_add_of_hiMask_zero (a b : BitVec 64)
    (ha : (a &&& monomHiMask) = 0#64) (hb : (b &&& monomHiMask) = 0#64)
    (k : Nat) (hk : k < 8) :
    byteLane (a + b) k = byteLane a k + byteLane b k := by
  have hall : ∀ j < 8,
      (a.toNat / 2 ^ (8 * j)) % 256 < 128 ∧ (b.toNat / 2 ^ (8 * j)) % 256 < 128 := by
    intro j hj
    have h1 := byteLane_lt_128_of_hiMask_zero a ha j hj
    have h2 := byteLane_lt_128_of_hiMask_zero b hb j hj
    unfold byteLane at h1 h2
    rw [Nat.shiftRight_eq_div_pow] at h1 h2
    exact ⟨h1, h2⟩
  have h8 := nat_div_pow8_add_no_carry a.toNat b.toNat 8 hall
  have haLt : a.toNat < 2 ^ 64 := a.isLt
  have hbLt : b.toNat < 2 ^ 64 := b.isLt
  have hsumLt : a.toNat + b.toNat < 2 ^ 64 := by
    have hdiv0 : (a.toNat + b.toNat) / 2 ^ 64 = 0 := by
      have ha0 : a.toNat / 2 ^ 64 = 0 := Nat.div_eq_of_lt haLt
      have hb0 : b.toNat / 2 ^ 64 = 0 := Nat.div_eq_of_lt hbLt
      have h8' : (a.toNat + b.toNat) / 2 ^ 64 = a.toNat / 2 ^ 64 + b.toNat / 2 ^ 64 := h8
      rw [h8', ha0, hb0]
    have hpow : 0 < 2 ^ 64 := by decide
    have := Nat.div_add_mod (a.toNat + b.toNat) (2 ^ 64)
    have := Nat.mod_lt (a.toNat + b.toNat) hpow
    omega
  have hkDiv := nat_div_pow8_add_no_carry a.toNat b.toNat k (fun j hj => hall j (by omega))
  have hkLt := hall k hk
  unfold byteLane
  simp only [Nat.shiftRight_eq_div_pow, BitVec.toNat_add, Nat.mod_eq_of_lt hsumLt, hkDiv]
  omega

private theorem mul8_interleave {w : Nat}
    (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : BitVec w) :
    (a0 * b0) * (a1 * b1) * (a2 * b2) * (a3 * b3) *
      (a4 * b4) * (a5 * b5) * (a6 * b6) * (a7 * b7) =
    (a0 * a1 * a2 * a3 * a4 * a5 * a6 * a7) *
      (b0 * b1 * b2 * b3 * b4 * b5 * b6 * b7) := by
  ac_rfl

/-- Carry-free SWAR half-monomial multiplication theorem. -/
public theorem evalHalf_add {w : Nat} (a b : BitVec 64)
    (ha : (a &&& monomHiMask) = 0#64) (hb : (b &&& monomHiMask) = 0#64)
    (env : Nat → BitVec w) (base : Nat) :
    evalHalf (a + b) env base = evalHalf a env base * evalHalf b env base := by
  unfold evalHalf
  rw [byteLane_add_of_hiMask_zero a b ha hb 0 (by omega),
      byteLane_add_of_hiMask_zero a b ha hb 1 (by omega),
      byteLane_add_of_hiMask_zero a b ha hb 2 (by omega),
      byteLane_add_of_hiMask_zero a b ha hb 3 (by omega),
      byteLane_add_of_hiMask_zero a b ha hb 4 (by omega),
      byteLane_add_of_hiMask_zero a b ha hb 5 (by omega),
      byteLane_add_of_hiMask_zero a b ha hb 6 (by omega),
      byteLane_add_of_hiMask_zero a b ha hb 7 (by omega)]
  simp only [bvPow_add]
  exact mul8_interleave ..

/-- Carry-free SWAR full 128-bit monomial multiplication theorem. -/
public theorem evalMonom_add {w : Nat} (a0 a1 b0 b1 : BitVec 64)
    (ha : monomValid a0 a1) (hb : monomValid b0 b1) (env : Nat → BitVec w) :
    evalMonom (a0 + b0) (a1 + b1) env = evalMonom a0 a1 env * evalMonom b0 b1 env := by
  unfold evalMonom
  rw [evalHalf_add a0 b0 ha.1 hb.1 env 0, evalHalf_add a1 b1 ha.2 hb.2 env 8]
  ac_rfl

/-! ## 3. Sparse Multivariate Polynomials & Algebraic Lemmas -/

/-- One sparse monomial term `coeff * x^m` stored as 3 `u64` words. -/
public structure BvTerm where
  coeff : BitVec 64
  m0 : BitVec 64
  m1 : BitVec 64
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Evaluate a single term in `BitVec w`. -/
@[expose] public def evalTerm {w : Nat} (env : Nat → BitVec w) (t : BvTerm) : BitVec w :=
  t.coeff.truncate w * evalMonom t.m0 t.m1 env

/-- Evaluate a sparse polynomial as the sum of its terms in `BitVec w`. -/
@[expose] public def evalPoly {w : Nat} (env : Nat → BitVec w) : List BvTerm → BitVec w
  | [] => 0#w
  | t :: rest => evalTerm env t + evalPoly env rest

/-- Evaluate a sum-of-products `∑ (A_j * B_j)` in `BitVec w`. -/
@[expose] public def evalSop {w : Nat} (env : Nat → BitVec w) :
    List (List BvTerm × List BvTerm) → BitVec w
  | [] => 0#w
  | (a, b) :: rest => evalPoly env a * evalPoly env b + evalSop env rest

/-- Build a packed 128-bit monomial from `(varIdx, exp)` pairs (`varIdx < 16`, `exp < 128`). -/
@[expose] public def mkMonom (exps : List (Nat × Nat)) : BitVec 64 × BitVec 64 :=
  exps.foldl (fun (m0, m1) (v, e) =>
    if v < 8 then
      (m0 + BitVec.ofNat 64 ((e % 128) <<< (8 * v)), m1)
    else if v < 16 then
      (m0, m1 + BitVec.ofNat 64 ((e % 128) <<< (8 * (v - 8))))
    else (m0, m1)) (0#64, 0#64)

/-- Convenience constructor for a single sparse term `coeff * ∏ x_v^{e_v}`. -/
@[expose] public def mkTerm (coeff : Int) (exps : List (Nat × Nat) := []) : BvTerm :=
  let (m0, m1) := mkMonom exps
  ⟨BitVec.ofInt 64 coeff, m0, m1⟩

/-- Constant polynomial `[⟨c, 0, 0⟩]` (or `[]` for `0`). -/
@[expose] public def constPoly (c : Int) : List BvTerm :=
  if c == 0 then [] else [mkTerm c []]

/-- Single-variable polynomial `1 * x_v`. -/
@[expose] public def varPoly (v : Nat) : List BvTerm :=
  [mkTerm 1 [(v, 1)]]

public theorem evalPoly_nil {w : Nat} (env : Nat → BitVec w) :
    evalPoly env [] = 0#w := rfl

public theorem evalPoly_cons {w : Nat} (env : Nat → BitVec w) (t : BvTerm) (ts : List BvTerm) :
    evalPoly env (t :: ts) = evalTerm env t + evalPoly env ts := rfl

public theorem evalPoly_append {w : Nat} (env : Nat → BitVec w) (xs ys : List BvTerm) :
    evalPoly env (xs ++ ys) = evalPoly env xs + evalPoly env ys := by
  induction xs with
  | nil => simp [evalPoly]
  | cons x rest ih => simp [evalPoly, ih, BitVec.add_assoc]

public theorem evalPoly_snoc {w : Nat} (env : Nat → BitVec w) (xs : List BvTerm) (t : BvTerm) :
    evalPoly env (xs ++ [t]) = evalPoly env xs + evalTerm env t := by
  rw [evalPoly_append]
  simp [evalPoly]

/-- Permutation invariance of sparse polynomial evaluation in `BitVec w`. -/
public theorem evalPoly_perm {w : Nat} (env : Nat → BitVec w) {xs ys : List BvTerm}
    (hp : List.Perm xs ys) : evalPoly env xs = evalPoly env ys := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [evalPoly, ih]
  | swap x y l =>
    simp only [evalPoly]
    ac_rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Direct `ZMod (2^w)` correspondence: `(evalTerm env t).toNat` is exact modulo `2^w`. -/
public theorem toNat_evalTerm_mod {w : Nat} (env : Nat → BitVec w) (t : BvTerm) :
    (evalTerm env t).toNat =
      ((t.coeff.toNat % 2 ^ w) * (evalMonom t.m0 t.m1 env).toNat) % 2 ^ w := by
  simp [evalTerm, BitVec.toNat_mul, BitVec.truncate, BitVec.toNat_setWidth]

/-- Multiplication of one term `t1` with a polynomial `p2` scaled by `sign` produces a term list
whose evaluation equals `sign.truncate w * evalTerm env t1 * evalPoly env p2`. -/
@[expose] public def mulTermPoly (sign : BitVec 64) (t1 : BvTerm) (p2 : List BvTerm) :
    List BvTerm :=
  p2.map fun t2 => ⟨(t1.coeff * sign) * t2.coeff, t1.m0 + t2.m0, t1.m1 + t2.m1⟩

/-- Multiply two sparse polynomials `p1 * p2` scaled by `sign`. -/
@[expose] public def mulPolyTerms (sign : BitVec 64) (p1 p2 : List BvTerm) : List BvTerm :=
  (p1.map (mulTermPoly sign · p2)).flatten

public theorem evalPoly_mulTermPoly {w : Nat} (hw : w ≤ 64) (env : Nat → BitVec w)
    (sign : BitVec 64) (t1 : BvTerm) (p2 : List BvTerm)
    (ht1 : monomValid t1.m0 t1.m1)
    (hp2 : ∀ t ∈ p2, monomValid t.m0 t.m1) :
    evalPoly env (mulTermPoly sign t1 p2) =
      sign.truncate w * (evalTerm env t1 * evalPoly env p2) := by
  induction p2 with
  | nil =>
    simp [mulTermPoly, evalPoly]
  | cons t2 rest ih =>
    have ht2 : monomValid t2.m0 t2.m1 := hp2 t2 List.mem_cons_self
    have hrest : ∀ t ∈ rest, monomValid t.m0 t.m1 :=
      fun t ht => hp2 t (List.mem_cons_of_mem _ ht)
    simp only [mulTermPoly, List.map_cons, evalPoly]
    change evalTerm env ⟨t1.coeff * sign * t2.coeff, t1.m0 + t2.m0, t1.m1 + t2.m1⟩ +
      evalPoly env (mulTermPoly sign t1 rest) = _
    rw [ih hrest]
    unfold evalTerm
    rw [truncate_mul hw, truncate_mul hw, evalMonom_add t1.m0 t1.m1 t2.m0 t2.m1 ht1 ht2 env]
    rw [BitVec.mul_add, BitVec.mul_add]
    congr 1
    ac_rfl

public theorem evalPoly_mulPolyTerms {w : Nat} (hw : w ≤ 64) (env : Nat → BitVec w)
    (sign : BitVec 64) (p1 p2 : List BvTerm)
    (hp1 : ∀ t ∈ p1, monomValid t.m0 t.m1)
    (hp2 : ∀ t ∈ p2, monomValid t.m0 t.m1) :
    evalPoly env (mulPolyTerms sign p1 p2) =
      sign.truncate w * (evalPoly env p1 * evalPoly env p2) := by
  induction p1 with
  | nil =>
    simp [mulPolyTerms, evalPoly]
  | cons t1 rest ih =>
    have ht1 : monomValid t1.m0 t1.m1 := hp1 t1 List.mem_cons_self
    have hrest : ∀ t ∈ rest, monomValid t.m0 t.m1 :=
      fun t ht => hp1 t (List.mem_cons_of_mem _ ht)
    simp only [mulPolyTerms, List.map_cons, List.flatten_cons, evalPoly_append, evalPoly]
    change evalPoly env (mulTermPoly sign t1 p2) + evalPoly env (mulPolyTerms sign rest p2) = _
    rw [evalPoly_mulTermPoly hw env sign t1 p2 ht1 hp2, ih hrest]
    rw [BitVec.add_mul, BitVec.mul_add]

/-- Helper for evaluating a single-pass zero-sum check on a term list. -/
public theorem evalTerm_add_same_monom {w : Nat} (hw : w ≤ 64) (env : Nat → BitVec w)
    (c1 c2 m0 m1 : BitVec 64) :
    c1.truncate w * evalMonom m0 m1 env + c2.truncate w * evalMonom m0 m1 env =
      (c1 + c2).truncate w * evalMonom m0 m1 env := by
  rw [truncate_add hw, BitVec.add_mul]

/-! ## 4. `BVP1` Wire Format Parser & Encoders -/

/-- Parsed `BVP1` problem instance. -/
public structure BvPolyProb where
  width : Nat
  mode : Nat
  lhsProds : List (List BvTerm × List BvTerm)
  rhsProds : List (List BvTerm × List BvTerm)
  hyps : List (List BvTerm)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Decode `n` consecutive 3-word terms starting at `pos` in `ws`. -/
@[expose] public def decodeTermsAt (ws : List (BitVec 64)) (pos : Nat) : Nat → List BvTerm
  | 0 => []
  | k + 1 =>
    ⟨ws.getD pos 0#64, ws.getD (pos + 1) 0#64, ws.getD (pos + 2) 0#64⟩ ::
      decodeTermsAt ws (pos + 3) k

/-- Parse one length-prefixed polynomial at word offset `pos`, returning `(poly, nextPos)`. -/
@[expose] public def parsePolyAt (ws : List (BitVec 64)) (pos : Nat) :
    Option (List BvTerm × Nat) :=
  if pos < ws.length then
    let nt := (ws.getD pos 0#64).toNat
    if nt ≤ 0x10000000 ∧ 3 * nt ≤ ws.length - pos - 1 then
      some (decodeTermsAt ws (pos + 1) nt, pos + 1 + 3 * nt)
    else none
  else none

/-- Parse `k` product pairs `(A_j, B_j)` starting at `pos`. -/
@[expose] public def parsePairsAt (ws : List (BitVec 64)) :
    Nat → Nat → Option (List (List BvTerm × List BvTerm) × Nat)
  | 0, pos => some ([], pos)
  | k + 1, pos => do
    let (a, pos1) ← parsePolyAt ws pos
    let (b, pos2) ← parsePolyAt ws pos1
    let (rest, posEnd) ← parsePairsAt ws k pos2
    some ((a, b) :: rest, posEnd)

/-- Parse `k` single polynomials starting at `pos`. -/
@[expose] public def parsePolysAt (ws : List (BitVec 64)) :
    Nat → Nat → Option (List (List BvTerm) × Nat)
  | 0, pos => some ([], pos)
  | k + 1, pos => do
    let (p, pos1) ← parsePolyAt ws pos
    let (rest, posEnd) ← parsePolysAt ws k pos1
    some (p :: rest, posEnd)

/-- Total parser for a `BVP1` problem word stream `ws`. -/
@[expose] public def parseProbWords (ws : List (BitVec 64)) : Option BvPolyProb :=
  if ws.length < 6 then none
  else if ws.getD 0 0#64 != bvPolyMagic then none
  else
    let w := (ws.getD 1 0#64).toNat
    if !(w == 8 || w == 16 || w == 32 || w == 64) then none
    else
      let mode := (ws.getD 2 0#64).toNat
      if mode > 1 then none
      else
        let nLhs := (ws.getD 3 0#64).toNat
        let nRhs := (ws.getD 4 0#64).toNat
        let nHyps := (ws.getD 5 0#64).toNat
        if mode == 1 && (nLhs != 0 || nRhs != 0) then none
        else do
          let (lhs, pos1) ← parsePairsAt ws nLhs 6
          let (rhs, pos2) ← parsePairsAt ws nRhs pos1
          let (hyps, pos3) ← parsePolysAt ws nHyps pos2
          if pos3 == ws.length then
            some ⟨w, mode, lhs, rhs, hyps⟩
          else none

/-- Total parser for a `BVP1` certificate word stream of `nHyps` cofactor polynomials. -/
@[expose] public def parseCertWords (nHyps : Nat) (cs : List (BitVec 64)) :
    Option (List (List BvTerm)) := do
  let (qs, _) ← parsePolysAt cs nHyps 0
  some qs

/-! ## 5. Certificate Validity & Top-Level Algebraic Soundness (`<= std3`) -/

/-- Check that every hypothesis polynomial in `hyps` evaluates to `0#w` under `env`. -/
@[expose] public def HypsZero {w : Nat} (env : Nat → BitVec w) (hyps : List (List BvTerm)) : Prop :=
  ∀ h ∈ hyps, evalPoly env h = 0#w

/-- Accumulated terms of a `BVP1` problem paired with cofactor polynomials `qs`. -/
@[expose] public def bvPolyAccTerms (p : BvPolyProb) (qs : List (List BvTerm)) : List BvTerm :=
  let init := if p.mode == 1 then [⟨1#64, 0#64, 0#64⟩] else []
  let lhsT := (p.lhsProds.map fun (a, b) => mulPolyTerms 1#64 a b).flatten
  let rhsT := (p.rhsProds.map fun (a, b) => mulPolyTerms 0xFFFFFFFFFFFFFFFF#64 a b).flatten
  let hypT := ((qs.zip p.hyps).map fun (q, h) => mulPolyTerms 0xFFFFFFFFFFFFFFFF#64 q h).flatten
  init ++ lhsT ++ rhsT ++ hypT

/-- A `BVP1` problem `p` has a valid modular polynomial certificate when there exist cofactors `qs`
and a permutation of the accumulated product terms whose `BitVec p.width` evaluation is identically
`0` for every variable assignment `env`. -/
@[expose] public def BvPolyValid (p : BvPolyProb) : Prop :=
  ValidWidth p.width ∧
  (p.mode = 0 ∨ p.mode = 1) ∧
  (p.mode = 1 → p.lhsProds = [] ∧ p.rhsProds = []) ∧
  ∃ (acc : List BvTerm),
    (∀ env : Nat → BitVec p.width,
      HypsZero env p.hyps →
        evalPoly env acc =
          (if p.mode = 1 then 1#(p.width) else 0#(p.width)) +
          evalSop env p.lhsProds - evalSop env p.rhsProds) ∧
    (∃ sorted : List BvTerm,
      List.Perm sorted acc ∧
      ∀ env : Nat → BitVec p.width, evalPoly env sorted = 0#(p.width))

/-- **Ideal-Membership / Polynomial Equality Soundness (`<= std3`)**:
if `BvPolyValid p` holds in Mode 0 (`width = w ∈ {8, 16, 32, 64}`), then for every variable
assignment `env : Nat → BitVec w` satisfying `∀ h ∈ p.hyps, evalPoly env h = 0#w`, we have
`evalSop env p.lhsProds = evalSop env p.rhsProds`. -/
public theorem bvPoly_eq_sound {p : BvPolyProb}
    (hv : BvPolyValid p) (hmode : p.mode = 0)
    (env : Nat → BitVec p.width) (hhyps : HypsZero env p.hyps) :
    evalSop env p.lhsProds = evalSop env p.rhsProds := by
  rcases hv with ⟨_, _, _, acc, hacc, sorted, hperm, hzero⟩
  have h1 := hacc env hhyps
  have h2 : evalPoly env acc = 0#(p.width) := (evalPoly_perm env hperm).symm.trans (hzero env)
  rw [h2] at h1
  simp only [hmode, Nat.zero_ne_one, ↓reduceIte, BitVec.zero_add] at h1
  have hsub : evalSop env p.lhsProds - evalSop env p.rhsProds = 0#(p.width) := h1.symm
  have hadd := congrArg (· + evalSop env p.rhsProds) hsub
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-evalSop env p.rhsProds),
    ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero, BitVec.zero_add] at hadd
  exact hadd

/-- **Nullstellensatz Unsatisfiability Soundness (`<= std3`)**:
if `BvPolyValid p` holds in Mode 1 (`width = w ∈ {8, 16, 32, 64}`), then no variable assignment
`env : Nat → BitVec w` can satisfy `∀ h ∈ p.hyps, evalPoly env h = 0#w`. -/
public theorem bvPoly_unsat_sound {p : BvPolyProb}
    (hv : BvPolyValid p) (hmode : p.mode = 1)
    (env : Nat → BitVec p.width) (hhyps : HypsZero env p.hyps) :
    False := by
  rcases hv with ⟨hw, _, hlr, acc, hacc, sorted, hperm, hzero⟩
  obtain ⟨hl, hr⟩ := hlr hmode
  have h1 := hacc env hhyps
  have h2 : evalPoly env acc = 0#(p.width) := (evalPoly_perm env hperm).symm.trans (hzero env)
  rw [h2, hl, hr] at h1
  simp only [hmode, ↓reduceIte, evalSop, BitVec.add_zero, BitVec.sub_zero] at h1
  exact one_ne_zero_of_validWidth hw h1.symm

/-! ## 6. Wire Encoders (`List (BitVec 64)` & `ByteArray`) -/

/-- Encode one sparse polynomial as `[n_terms, c_0, m0_0, m1_0, ...]`. -/
@[expose] public def encodePolyWords (p : List BvTerm) : List (BitVec 64) :=
  BitVec.ofNat 64 p.length ::
    (p.map fun t => [t.coeff, t.m0, t.m1]).flatten

/-- Encode a `BvPolyProb` into its canonical `BVP1` 64-bit word list. -/
@[expose] public def encodeProbWords (p : BvPolyProb) : List (BitVec 64) :=
  [ bvPolyMagic,
    BitVec.ofNat 64 p.width,
    BitVec.ofNat 64 p.mode,
    BitVec.ofNat 64 p.lhsProds.length,
    BitVec.ofNat 64 p.rhsProds.length,
    BitVec.ofNat 64 p.hyps.length ] ++
  (p.lhsProds.map fun (a, b) => encodePolyWords a ++ encodePolyWords b).flatten ++
  (p.rhsProds.map fun (a, b) => encodePolyWords a ++ encodePolyWords b).flatten ++
  (p.hyps.map encodePolyWords).flatten

/-- Encode a list of cofactor polynomials into a `BVP1` certificate 64-bit word list. -/
@[expose] public def encodeCertWords (qs : List (List BvTerm)) : List (BitVec 64) :=
  (qs.map encodePolyWords).flatten

/-- Little-endian 8-byte encoding of a `BitVec 64`. -/
@[expose] public def bv64ToBytes (w : BitVec 64) : List UInt8 :=
  [ UInt8.ofNat (w.toNat % 256),
    UInt8.ofNat ((w.toNat >>> 8) % 256),
    UInt8.ofNat ((w.toNat >>> 16) % 256),
    UInt8.ofNat ((w.toNat >>> 24) % 256),
    UInt8.ofNat ((w.toNat >>> 32) % 256),
    UInt8.ofNat ((w.toNat >>> 40) % 256),
    UInt8.ofNat ((w.toNat >>> 48) % 256),
    UInt8.ofNat ((w.toNat >>> 56) % 256) ]

/-- Encode a list of 64-bit words into a little-endian `ByteArray`. -/
@[expose] public def encodeWordsBA (ws : List (BitVec 64)) : ByteArray :=
  ⟨(ws.map bv64ToBytes).flatten.toArray⟩

/-- Encode a `BvPolyProb` into a `BVP1` `ByteArray`. -/
@[expose] public def encodeProbBA (p : BvPolyProb) : ByteArray :=
  encodeWordsBA (encodeProbWords p)

/-- Encode cofactor polynomials into a `BVP1` certificate `ByteArray`. -/
@[expose] public def encodeCertBA (qs : List (List BvTerm)) : ByteArray :=
  encodeWordsBA (encodeCertWords qs)

/-- Minimum scratch workspace bytes required to hold `maxTerms` accumulated terms
(`cap = wlen >>> 6`, so `64 * maxTerms` bytes guarantees `cap ≥ maxTerms`). -/
@[expose] public def bvPolyMinWorkBytes (maxTerms : Nat) : Nat :=
  max 512 (64 * maxTerms)

end LeanQbe.T.Examples.GrindCheckers.BvPoly
