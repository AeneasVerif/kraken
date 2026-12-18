import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Kraken.X64.SIMD

open Polynomial

namespace Gcm

noncomputable section

/-! ### Standard LSB-first polynomial embedding of `BitVec w` into `𝔽₂[X]` -/

def toPoly {w : Nat} (a : BitVec w) : Polynomial (ZMod 2) :=
  ∑ i ∈ Finset.range w, if a.getLsbD i then X ^ i else 0

private theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial (ZMod 2)) (k : Nat) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem coeff_toPoly {w : Nat} (a : BitVec w) (k : Nat) :
    (toPoly a).coeff k = if a.getLsbD k then 1 else 0 := by
  unfold toPoly
  rw [coeff_finset_sum]
  by_cases hk : k < w
  · rw [Finset.sum_eq_single k]
    · split <;> simp [coeff_X_pow]
    · intro b _ hbk
      split <;> simp [coeff_X_pow, Ne.symm hbk]
    · intro h
      exact absurd (Finset.mem_range.mpr hk) h
  · have hge : a.getLsbD k = false := BitVec.getLsbD_of_ge a k (by omega)
    rw [hge]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbk : k ≠ b := by
      have := Finset.mem_range.mp hb
      omega
    split <;> simp [coeff_X_pow, hbk]

theorem toPoly_inj {w : Nat} {a b : BitVec w} (h : toPoly a = toPoly b) : a = b := by
  ext k hk
  have hc := congrArg (fun p => p.coeff k) h
  simp only [coeff_toPoly, BitVec.getLsbD_eq_getElem hk] at hc
  cases ha : a[k] <;> cases hb : b[k] <;> simp_all

theorem toPoly_zero (w : Nat) : toPoly (0#w) = 0 := by
  ext k
  simp [coeff_toPoly]

theorem toPoly_xor {w : Nat} (a b : BitVec w) :
    toPoly (a ^^^ b) = toPoly a + toPoly b := by
  ext k
  simp only [coeff_add, coeff_toPoly, BitVec.getLsbD_xor]
  cases a.getLsbD k <;> cases b.getLsbD k <;> decide

theorem natDegree_toPoly_lt {w : Nat} (hw : 0 < w) (a : BitVec w) :
    (toPoly a).natDegree < w := by
  by_cases h0 : toPoly a = 0
  · simp [h0, hw]
  · refine (natDegree_lt_iff_degree_lt h0).mpr ?_
    rw [degree_lt_iff_coeff_zero]
    intro k hk
    rw [coeff_toPoly, BitVec.getLsbD_of_ge a k hk]
    rfl

theorem coeff_toPoly_of_ge {w : Nat} (a : BitVec w) {k : Nat} (hk : w ≤ k) :
    (toPoly a).coeff k = 0 := by
  rw [coeff_toPoly, BitVec.getLsbD_of_ge a k hk]
  rfl

theorem toPoly_append {w₁ w₂ : Nat} (hi : BitVec w₁) (lo : BitVec w₂) :
    toPoly (hi ++ lo) = toPoly lo + toPoly hi * X ^ w₂ := by
  ext k
  simp only [coeff_add, coeff_mul_X_pow', coeff_toPoly, BitVec.getLsbD_append]
  by_cases h : k < w₂
  · have hge : ¬ (w₂ ≤ k) := by omega
    simp [h, hge]
  · have hge : w₂ ≤ k := by omega
    simp [h, hge, BitVec.getLsbD_of_ge lo k hge]

theorem toPoly_split128 (a : BitVec 128) :
    toPoly a = toPoly (a.extractLsb' 0 64) + toPoly (a.extractLsb' 64 64) * X ^ 64 := by
  have hsplit : a.extractLsb' 64 64 ++ a.extractLsb' 0 64 = a := by
    ext k hk
    rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    split <;> rename_i h
    · simp [h]
    · simp [show k - 64 < 64 by omega, show 64 + (k - 64) = k by omega]
  conv_lhs => rw [← hsplit]
  exact toPoly_append _ _

/-! ### Bridge from PR #393's `BitVec.clmul` and `BitVec.ofLanes` to `Polynomial (ZMod 2)` -/

theorem getLsbD_ofLanes {simdW : AvxWidth} {laneW : LaneWidth}
    (h : laneW.bits ≤ simdW.bits)
    (f : Fin (simdW.bits / laneW.bits) → BitVec laneW.bits) (k : Nat) :
    (BitVec.ofLanes simdW laneW f h).getLsbD k =
      if hk : k < simdW.bits then
        (f ⟨k / laneW.bits, by
          have hc : 0 < laneW.bits := by cases laneW <;> decide
          have hm := LaneWidth.bits_mul_div laneW simdW h
          exact (Nat.div_lt_iff_lt_mul hc).mpr (by rw [Nat.mul_comm, hm]; exact hk)⟩).getLsbD
          (k % laneW.bits)
      else false := by
  have hm := LaneWidth.bits_mul_div laneW simdW h
  have hc : 0 < laneW.bits := by cases laneW <;> decide
  simp only [BitVec.ofLanes, BitVec.getLsbD_cast, BitVec.getLsbD_flattenList,
    List.length_reverse, List.length_map, List.length_finRange, hm]
  split
  · rename_i hk
    have hdiv : k / laneW.bits < simdW.bits / laneW.bits :=
      (Nat.div_lt_iff_lt_mul hc).mpr (by rw [Nat.mul_comm, hm]; exact hk)
    have hidx : simdW.bits / laneW.bits - 1 - k / laneW.bits < simdW.bits / laneW.bits := by
      generalize simdW.bits / laneW.bits = q at hdiv ⊢
      generalize k / laneW.bits = d at hdiv ⊢
      omega
    have hback : simdW.bits / laneW.bits - 1 - (simdW.bits / laneW.bits - 1 - k / laneW.bits) =
        k / laneW.bits := by
      generalize simdW.bits / laneW.bits = q at hdiv ⊢
      generalize k / laneW.bits = d at hdiv ⊢
      omega
    simp [hk, hidx, hback]
  · rename_i hk
    simp [hk]

private theorem toPoly_setWidth_shiftLeft {w : Nat} (a : BitVec w) {i : Nat} (hi : i < w) :
    toPoly (a.setWidth (2 * w) <<< i) = toPoly a * X ^ i := by
  ext k
  rw [coeff_toPoly, coeff_mul_X_pow', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases hik : i ≤ k
  · simp only [hik, ↓reduceIte, coeff_toPoly]
    by_cases hkw : k < 2 * w
    · by_cases hsub : k - i < w
      · simp [hkw, show ¬ (k < i) by omega, show k - i < 2 * w by omega]
      · simp [hkw, show ¬ (k < i) by omega, BitVec.getLsbD_of_ge a (k - i) (by omega)]
    · simp [hkw, BitVec.getLsbD_of_ge a (k - i) (by omega)]
  · simp [hik, show k < i by omega]

theorem toPoly_clmul {w : Nat} (a b : BitVec w) :
    toPoly (BitVec.clmul a b) = toPoly a * toPoly b := by
  have hfold : ∀ n ≤ w,
      toPoly ((List.range n).foldl
        (fun acc i => if b.getLsbD i then acc ^^^ (a.setWidth (2 * w) <<< i) else acc)
        0#(2 * w)) =
      ∑ i ∈ Finset.range n, if b.getLsbD i then toPoly a * X ^ i else 0 := by
    intro n hn
    induction n with
    | zero => simp [toPoly_zero]
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ, ← ih (by omega)]
      split
      · rw [toPoly_xor, toPoly_setWidth_shiftLeft a (by omega)]
      · rw [add_zero]
  unfold BitVec.clmul
  rw [hfold w (le_refl w)]
  conv_rhs => arg 2; unfold toPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> simp

/-! ### NIST SP 800-38D GHASH Specification -/

/-- Bit `i` (0 ≤ i < 128) of a 128-bit block in NIST SP 800-38D MSB-first-per-byte order,
where the block is stored little-endian in memory (byte 0 in bits `0..7`, byte 15 in bits `120..127`). -/
def ghashBit (b : BitVec 128) (i : Nat) : Bool :=
  b.getLsbD (8 * (i / 8) + (7 - i % 8))

/-- The NIST SP 800-38D polynomial `∑_{i=0}^{127} x_i α^i ∈ 𝔽₂[α]` for a 16-byte block. -/
def ghashPoly (b : BitVec 128) : Polynomial (ZMod 2) :=
  ∑ i ∈ Finset.range 128, if ghashBit b i then X ^ i else 0

/-- The NIST SP 800-38D irreducible polynomial `R(α) = α¹²⁸ + α⁷ + α² + α + 1`. -/
def ghashModPoly : Polynomial (ZMod 2) :=
  X ^ 128 + X ^ 7 + X ^ 2 + X + 1

/-- The bit-reflected polynomial `R̃(y) = y¹²⁸ R(y⁻¹) = y¹²⁸ + y¹²⁷ + y¹²⁶ + y¹²¹ + 1`. -/
def ghashRefModPoly : Polynomial (ZMod 2) :=
  X ^ 128 + X ^ 127 + X ^ 126 + X ^ 121 + 1

/-- Degree-`d` reciprocal polynomial `∑_{i=0}^d p_i X^{d - i}` (`X^d p(X⁻¹)`). -/
def polyRev (d : Nat) (p : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
  ∑ i ∈ Finset.range (d + 1), C (p.coeff i) * X ^ (d - i)

/-- BoringSSL's `.Lbswap_mask` constant (`15,14,...,0` as bytes in memory). -/
def bswapMask : BitVec 128 :=
  0x000102030405060708090a0b0c0d0e0f#128

def bswap128 (b : BitVec 128) : BitVec 128 :=
  BitVec.shuffleBytes (w := .W128) b bswapMask

theorem coeff_ghashPoly (b : BitVec 128) (k : Nat) :
    (ghashPoly b).coeff k = if k < 128 ∧ ghashBit b k then 1 else 0 := by
  unfold ghashPoly
  rw [coeff_finset_sum]
  by_cases hk : k < 128
  · rw [Finset.sum_eq_single k]
    · simp only [hk, true_and]
      split <;> simp [coeff_X_pow]
    · intro i _ hik
      split <;> simp [coeff_X_pow, Ne.symm hik]
    · intro h
      exact absurd (Finset.mem_range.mpr hk) h
  · simp only [hk, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hik : k ≠ i := by have := Finset.mem_range.mp hi; omega
    split <;> simp [coeff_X_pow, hik]

theorem coeff_polyRev (d : Nat) (p : Polynomial (ZMod 2)) (k : Nat) :
    (polyRev d p).coeff k = if k ≤ d then p.coeff (d - k) else 0 := by
  unfold polyRev
  rw [coeff_finset_sum]
  by_cases hk : k ≤ d
  · rw [Finset.sum_eq_single (d - k)]
    · simp [hk, show d - (d - k) = k by omega, coeff_C_mul_X_pow]
    · intro i hi hne
      have hi' := Finset.mem_range.mp hi
      have hne' : k ≠ d - i := by omega
      simp [coeff_C_mul_X_pow, hne']
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hne' : k ≠ d - i := by omega
    simp [coeff_C_mul_X_pow, hne']

theorem getLsbD_bswap128 (b : BitVec 128) (k : Nat) (hk : k < 128) :
    (bswap128 b).getLsbD k = ghashBit b (127 - k) := by
  unfold bswap128 BitVec.shuffleBytes
  rw [getLsbD_ofLanes]
  simp only [AvxWidth.bits, LaneWidth.bits, hk, ↓reduceDIte]
  have hj : k / 8 < 16 := by omega
  have hlane_all : ∀ j ∈ List.range 16, bswapMask.lane 8 j = BitVec.ofNat 8 (15 - j) := by decide
  have hlane : bswapMask.lane 8 (k / 8) = BitVec.ofNat 8 (15 - k / 8) :=
    hlane_all (k / 8) (List.mem_range.mpr hj)
  have hmsb_all : ∀ j ∈ List.range 16, (BitVec.ofNat 8 (15 - j)).msb = false := by decide
  have hmsb : (BitVec.ofNat 8 (15 - k / 8)).msb = false :=
    hmsb_all (k / 8) (List.mem_range.mpr hj)
  rw [hlane, hmsb]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.lane, BitVec.getLsbD_extractLsb',
    Nat.mod_lt k (by omega : 0 < 8), decide_true, Bool.true_and, BitVec.toNat_ofNat]
  unfold ghashBit
  congr 1
  have h1 : (15 - k / 8) % 2 ^ 8 = 15 - k / 8 := Nat.mod_eq_of_lt (by omega)
  rw [h1]
  have h2 : (15 - k / 8) % 16 = 15 - k / 8 := Nat.mod_eq_of_lt (by omega)
  have h3 : (k / 8) / 16 = 0 := Nat.div_eq_of_lt hj
  rw [h2, h3]
  omega

theorem toPoly_bswap128 (b : BitVec 128) :
    toPoly (bswap128 b) = polyRev 127 (ghashPoly b) := by
  ext k
  rw [coeff_toPoly, coeff_polyRev]
  by_cases hk : k < 128
  · rw [getLsbD_bswap128 b k hk, if_pos (by omega : k ≤ 127), coeff_ghashPoly]
    simp [show 127 - k < 128 by omega]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), if_neg (by omega : ¬ k ≤ 127)]
    rfl

theorem polyRev_ghashModPoly : polyRev 128 ghashModPoly = ghashRefModPoly := by
  ext k
  rw [coeff_polyRev]
  unfold ghashModPoly ghashRefModPoly
  by_cases hk : k ≤ 128
  · rw [if_pos hk]
    simp only [coeff_add, coeff_X_pow, coeff_X, coeff_one]
    have : k = 0 ∨ k = 121 ∨ k = 126 ∨ k = 127 ∨ k = 128 ∨
      (k ≠ 0 ∧ k ≠ 121 ∧ k ≠ 126 ∧ k ≠ 127 ∧ k ≠ 128) := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | ⟨h1, h2, h3, h4, h5⟩
    · simp
    · simp
    · simp
    · simp
    · simp
    · have : 128 - k ≠ 128 ∧ 128 - k ≠ 7 ∧ 128 - k ≠ 2 ∧ 128 - k ≠ 1 ∧ 128 - k ≠ 0 := by omega
      simp [h1, h2, h3, h4, h5, this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2]
  · rw [if_neg hk]
    simp only [coeff_add, coeff_X_pow, coeff_one]
    have h1 : k ≠ 128 := by omega
    have h2 : k ≠ 127 := by omega
    have h3 : k ≠ 126 := by omega
    have h4 : k ≠ 121 := by omega
    have h5 : k ≠ 0 := by omega
    simp [h1, h2, h3, h4, h5]

theorem polyRev_add (d : Nat) (p q : Polynomial (ZMod 2)) :
    polyRev d (p + q) = polyRev d p + polyRev d q := by
  ext k
  simp only [coeff_add, coeff_polyRev]
  split <;> simp

theorem polyRev_mul {d₁ d₂ : Nat} {p q : Polynomial (ZMod 2)}
    (hp : ∀ i, d₁ < i → p.coeff i = 0) (hq : ∀ j, d₂ < j → q.coeff j = 0) :
    polyRev (d₁ + d₂) (p * q) = polyRev d₁ p * polyRev d₂ q := by
  ext k
  rw [coeff_polyRev]
  by_cases hk : k ≤ d₁ + d₂
  · rw [if_pos hk, coeff_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hlhs :
        ∑ i ∈ Finset.range (d₁ + d₂ - k + 1), p.coeff i * q.coeff (d₁ + d₂ - k - i) =
        ∑ i ∈ Finset.range (d₁ + 1),
          if i ≤ d₁ + d₂ - k then p.coeff i * q.coeff (d₁ + d₂ - k - i) else 0 := by
      by_cases hle : d₁ + d₂ - k ≤ d₁
      · rw [← Finset.sum_subset (Finset.range_mono (by omega : d₁ + d₂ - k + 1 ≤ d₁ + 1))]
        · refine Finset.sum_congr rfl fun i hi => ?_
          have := Finset.mem_range.mp hi
          rw [if_pos (by omega)]
        · intro i hi hni
          have := Finset.mem_range.mp hi
          have : ¬ (i < d₁ + d₂ - k + 1) := fun h => hni (Finset.mem_range.mpr h)
          rw [if_neg (by omega)]
      · rw [Finset.sum_subset (Finset.range_mono (by omega : d₁ + 1 ≤ d₁ + d₂ - k + 1))]
        · refine Finset.sum_congr rfl fun i hi => ?_
          have := Finset.mem_range.mp hi
          rw [if_pos (by omega)]
        · intro i hi hni
          have := Finset.mem_range.mp hi
          have : ¬ (i < d₁ + 1) := fun h => hni (Finset.mem_range.mpr h)
          rw [hp i (by omega), zero_mul]
          split <;> rfl
    have hrhs :
        ∑ j ∈ Finset.range (k + 1), (polyRev d₁ p).coeff j * (polyRev d₂ q).coeff (k - j) =
        ∑ j ∈ Finset.range (d₁ + 1),
          if j ≤ k ∧ k - j ≤ d₂ then p.coeff (d₁ - j) * q.coeff (d₂ - (k - j)) else 0 := by
      by_cases hle : k ≤ d₁
      · rw [← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ d₁ + 1))]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have := Finset.mem_range.mp hj
          rw [coeff_polyRev, coeff_polyRev, if_pos (by omega)]
          by_cases h2 : k - j ≤ d₂
          · rw [if_pos h2, if_pos ⟨by omega, h2⟩]
          · rw [if_neg h2, mul_zero, if_neg (by omega)]
        · intro j hj hnj
          have := Finset.mem_range.mp hj
          have : ¬ (j < k + 1) := fun h => hnj (Finset.mem_range.mpr h)
          rw [if_neg (by omega)]
      · rw [← Finset.sum_subset (Finset.range_mono (by omega : d₁ + 1 ≤ k + 1))]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have := Finset.mem_range.mp hj
          rw [coeff_polyRev, coeff_polyRev, if_pos (by omega)]
          by_cases h2 : k - j ≤ d₂
          · rw [if_pos h2, if_pos ⟨by omega, h2⟩]
          · rw [if_neg h2, mul_zero, if_neg (by omega)]
        · intro j hj hnj
          have := Finset.mem_range.mp hj
          have : ¬ (j < d₁ + 1) := fun h => hnj (Finset.mem_range.mpr h)
          rw [coeff_polyRev, if_neg (by omega), zero_mul]
    rw [hlhs, hrhs]
    refine Finset.sum_bij (fun i _ => d₁ - i) ?_ ?_ ?_ ?_
    · intro i hi; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)
    · intro i₁ hi₁ i₂ hi₂ h
      have := Finset.mem_range.mp hi₁
      have := Finset.mem_range.mp hi₂
      omega
    · intro j hj
      have := Finset.mem_range.mp hj
      exact ⟨d₁ - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi
      have := Finset.mem_range.mp hi
      have hd1 : d₁ - (d₁ - i) = i := by omega
      by_cases h1 : i ≤ d₁ + d₂ - k
      · rw [if_pos h1]
        by_cases h2 : d₁ - i ≤ k
        · have h3 : k - (d₁ - i) ≤ d₂ := by omega
          rw [if_pos ⟨h2, h3⟩, hd1, show d₂ - (k - (d₁ - i)) = d₁ + d₂ - k - i by omega]
        · rw [if_neg (by omega), hq (d₁ + d₂ - k - i) (by omega), mul_zero]
      · rw [if_neg h1, if_neg (by omega)]
  · rw [if_neg hk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    symm
    refine Finset.sum_eq_zero fun j hj => ?_
    have := Finset.mem_range.mp hj
    simp only [coeff_polyRev]
    by_cases h1 : j ≤ d₁
    · simp [h1, show ¬ (k - j ≤ d₂) by omega]
    · simp [h1]

theorem polyRev_polyRev {d : Nat} {p : Polynomial (ZMod 2)} (hp : ∀ i, d < i → p.coeff i = 0) :
    polyRev d (polyRev d p) = p := by
  ext k
  rw [coeff_polyRev]
  by_cases hk : k ≤ d
  · rw [if_pos hk, coeff_polyRev, if_pos (by omega), show d - (d - k) = k by omega]
  · rw [if_neg hk, hp k (by omega)]

theorem polyRev_X_pow_mul {d n : Nat} {p : Polynomial (ZMod 2)}
    (hp : ∀ i, d < i → p.coeff i = 0) :
    X ^ n * polyRev d p = polyRev (d + n) p := by
  ext k
  rw [mul_comm, coeff_mul_X_pow', coeff_polyRev]
  by_cases hnk : n ≤ k
  · rw [if_pos hnk, coeff_polyRev]
    by_cases hk : k ≤ d + n
    · rw [if_pos (by omega), if_pos hk, show d - (k - n) = d + n - k by omega]
    · rw [if_neg (by omega), if_neg hk]
  · rw [if_neg hnk, coeff_polyRev, if_pos (by omega), hp (d + n - k) (by omega)]

theorem coeff_ghashPoly_of_ge (b : BitVec 128) {k : Nat} (hk : 128 ≤ k) :
    (ghashPoly b).coeff k = 0 := by
  rw [coeff_ghashPoly, if_neg (by omega)]

theorem coeff_ghashModPoly_of_gt {k : Nat} (hk : 128 < k) :
    ghashModPoly.coeff k = 0 := by
  unfold ghashModPoly
  simp only [coeff_add, coeff_X_pow, coeff_X, coeff_one]
  have h1 : k ≠ 128 := by omega
  have h2 : k ≠ 7 := by omega
  have h3 : k ≠ 2 := by omega
  have h4 : k ≠ 1 := by omega
  have h5 : k ≠ 0 := by omega
  simp [h1, h2, h3, h4, h5]

theorem monic_ghashModPoly : ghashModPoly.Monic := by
  rw [Monic]
  have hdeg : ghashModPoly.natDegree = 128 := by
    apply le_antisymm
    · exact natDegree_le_iff_coeff_eq_zero.mpr fun k hk => coeff_ghashModPoly_of_gt hk
    · refine le_natDegree_of_ne_zero ?_
      unfold ghashModPoly
      simp [coeff_X_pow, coeff_X, coeff_one]
  rw [leadingCoeff, hdeg]
  unfold ghashModPoly
  simp [coeff_X_pow, coeff_X, coeff_one]

theorem natDegree_ghashModPoly : ghashModPoly.natDegree = 128 := by
  apply le_antisymm
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun k hk => coeff_ghashModPoly_of_gt hk
  · refine le_natDegree_of_ne_zero ?_
    unfold ghashModPoly
    simp [coeff_X_pow, coeff_X, coeff_one]

theorem monic_ghashRefModPoly : ghashRefModPoly.Monic := by
  rw [Monic]
  have hdeg : ghashRefModPoly.natDegree = 128 := by
    apply le_antisymm
    · refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      unfold ghashRefModPoly
      simp only [coeff_add, coeff_X_pow, coeff_one]
      have h1 : k ≠ 128 := by omega
      have h2 : k ≠ 127 := by omega
      have h3 : k ≠ 126 := by omega
      have h4 : k ≠ 121 := by omega
      have h5 : k ≠ 0 := by omega
      simp [h1, h2, h3, h4, h5]
    · refine le_natDegree_of_ne_zero ?_
      unfold ghashRefModPoly
      simp [coeff_X_pow, coeff_one]
  rw [leadingCoeff, hdeg]
  unfold ghashRefModPoly
  simp [coeff_X_pow, coeff_one]

theorem natDegree_ghashRefModPoly : ghashRefModPoly.natDegree = 128 := by
  apply le_antisymm
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    unfold ghashRefModPoly
    simp only [coeff_add, coeff_X_pow, coeff_one]
    have h1 : k ≠ 128 := by omega
    have h2 : k ≠ 127 := by omega
    have h3 : k ≠ 126 := by omega
    have h4 : k ≠ 121 := by omega
    have h5 : k ≠ 0 := by omega
    simp [h1, h2, h3, h4, h5]
  · refine le_natDegree_of_ne_zero ?_
    unfold ghashRefModPoly
    simp [coeff_X_pow, coeff_one]

theorem add_self_zmod2 (p : Polynomial (ZMod 2)) : p + p = 0 := by
  ext k
  simp only [coeff_add, coeff_zero]
  have h : ∀ x : ZMod 2, x + x = 0 := by decide
  exact h _

/-- Main reflection theorem connecting BoringSSL's bit-reflected Montgomery reduction
to the NIST SP 800-38D GHASH multiplication `(ghashPoly x * ghashPoly h) %ₘ ghashModPoly`. -/
theorem ghash_of_reflected_mul {x h h_tbl out : BitVec 128}
    (hh : ∃ q₁, toPoly h_tbl = X * toPoly (bswap128 h) + q₁ * ghashRefModPoly)
    (hred : ∃ q₂, X ^ 128 * toPoly (bswap128 out) =
      toPoly (bswap128 x) * toPoly h_tbl + q₂ * ghashRefModPoly) :
    ghashPoly out = (ghashPoly x * ghashPoly h) %ₘ ghashModPoly := by
  obtain ⟨q₁, hq₁⟩ := hh
  obtain ⟨q₂, hq₂⟩ := hred
  set Q := toPoly (bswap128 x) * q₁ + q₂
  have heq : X ^ 128 * toPoly (bswap128 out) +
      toPoly (bswap128 x) * (X * toPoly (bswap128 h)) = Q * ghashRefModPoly := by
    have h1 : X ^ 128 * toPoly (bswap128 out) =
        toPoly (bswap128 x) * (X * toPoly (bswap128 h)) + Q * ghashRefModPoly := by
      rw [hq₂, hq₁]
      simp only [Q]
      ring
    rw [h1]
    have hcancel : ∀ a b : Polynomial (ZMod 2), a + b + a = b := fun a b => by
      have : a + b + a = (a + a) + b := by ring
      rw [this, add_self_zmod2, zero_add]
    exact hcancel _ _
  have hdegQ : ∀ i, 127 < i → Q.coeff i = 0 := by
    intro i hi
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · have hnd : (Q * ghashRefModPoly).natDegree ≤ 255 := by
        rw [← heq]
        refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
        rw [coeff_add, mul_comm (X ^ 128), coeff_mul_X_pow']
        have hterm1 : (if 128 ≤ k then (toPoly (bswap128 out)).coeff (k - 128) else 0) = 0 := by
          rw [if_pos (by omega)]
          exact coeff_toPoly_of_ge _ (by omega)
        have hterm2 : (toPoly (bswap128 x) * (X * toPoly (bswap128 h))).coeff k = 0 := by
          have h1 : toPoly (bswap128 x) * (X * toPoly (bswap128 h)) =
              polyRev 255 (ghashPoly x * ghashPoly h) := by
            rw [toPoly_bswap128, toPoly_bswap128]
            have hX : X * polyRev 127 (ghashPoly h) = polyRev 128 (ghashPoly h) := by
              simpa [pow_one] using polyRev_X_pow_mul (d := 127) (n := 1)
                (fun j hj => coeff_ghashPoly_of_ge h (by omega))
            rw [hX, ← polyRev_mul (d₁ := 127) (d₂ := 128)
              (fun j hj => coeff_ghashPoly_of_ge x (by omega))
              (fun j hj => coeff_ghashPoly_of_ge h (by omega))]
          rw [h1, coeff_polyRev, if_neg (by omega)]
        rw [hterm1, hterm2, add_zero]
      have hmuldeg : (Q * ghashRefModPoly).natDegree = Q.natDegree + 128 := by
        rw [mul_comm Q, monic_ghashRefModPoly.natDegree_mul' hQ0, natDegree_ghashRefModPoly]
        omega
      have hQle : Q.natDegree ≤ 127 := by omega
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hrev_lhs :
      X ^ 128 * toPoly (bswap128 out) + toPoly (bswap128 x) * (X * toPoly (bswap128 h)) =
        polyRev 255 (ghashPoly out + ghashPoly x * ghashPoly h) := by
    rw [polyRev_add, toPoly_bswap128, toPoly_bswap128, toPoly_bswap128]
    have h1 : X ^ 128 * polyRev 127 (ghashPoly out) = polyRev 255 (ghashPoly out) :=
      polyRev_X_pow_mul (d := 127) (n := 128) (fun j hj => coeff_ghashPoly_of_ge out (by omega))
    have h2 : X * polyRev 127 (ghashPoly h) = polyRev 128 (ghashPoly h) := by
      simpa [pow_one] using polyRev_X_pow_mul (d := 127) (n := 1)
        (fun j hj => coeff_ghashPoly_of_ge h (by omega))
    rw [h1, h2, ← polyRev_mul (d₁ := 127) (d₂ := 128)
      (fun j hj => coeff_ghashPoly_of_ge x (by omega))
      (fun j hj => coeff_ghashPoly_of_ge h (by omega))]
  have hrev_rhs : Q * ghashRefModPoly = polyRev 255 (polyRev 127 Q * ghashModPoly) := by
    rw [← polyRev_ghashModPoly,
      polyRev_mul (d₁ := 127) (d₂ := 128)
        (fun j hj => by rw [coeff_polyRev, if_neg (by omega)])
        (fun j hj => coeff_ghashModPoly_of_gt hj),
      polyRev_polyRev hdegQ]
  rw [hrev_lhs, hrev_rhs] at heq
  have hdeg_lhs : ∀ i, 255 < i → (ghashPoly out + ghashPoly x * ghashPoly h).coeff i = 0 := by
    intro i hi
    rw [coeff_add, coeff_ghashPoly_of_ge out (by omega), zero_add, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_eq_zero fun j hj => ?_
    have := Finset.mem_range.mp hj
    by_cases h1 : j < 128
    · rw [coeff_ghashPoly_of_ge h (by omega), mul_zero]
    · rw [coeff_ghashPoly_of_ge x (by omega), zero_mul]
  have hdeg_rhs : ∀ i, 255 < i → (polyRev 127 Q * ghashModPoly).coeff i = 0 := by
    intro i hi
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_eq_zero fun j hj => ?_
    have := Finset.mem_range.mp hj
    by_cases h1 : j ≤ 127
    · rw [coeff_ghashModPoly_of_gt (by omega), mul_zero]
    · rw [coeff_polyRev, if_neg h1, zero_mul]
  have hmain : ghashPoly out + ghashPoly x * ghashPoly h = polyRev 127 Q * ghashModPoly := by
    have := congrArg (polyRev 255) heq
    rwa [polyRev_polyRev hdeg_lhs, polyRev_polyRev hdeg_rhs] at this
  have hdiv : ghashPoly x * ghashPoly h = ghashPoly out + ghashModPoly * polyRev 127 Q := by
    have := congrArg (· + ghashPoly out) hmain
    have h1 : ghashPoly out + ghashPoly x * ghashPoly h + ghashPoly out =
        ghashPoly x * ghashPoly h := by
      have : ghashPoly out + ghashPoly x * ghashPoly h + ghashPoly out =
          (ghashPoly out + ghashPoly out) + ghashPoly x * ghashPoly h := by ring
      rw [this, add_self_zmod2, zero_add]
    rw [h1] at this
    rw [this]
    ring
  have hmul0 : (ghashModPoly * polyRev 127 Q) %ₘ ghashModPoly = 0 :=
    (modByMonic_eq_zero_iff_dvd monic_ghashModPoly).mpr (dvd_mul_right _ _)
  rw [hdiv, add_modByMonic, hmul0, add_zero]
  symm
  rw [modByMonic_eq_self_iff monic_ghashModPoly]
  rw [degree_eq_natDegree monic_ghashModPoly.ne_zero, natDegree_ghashModPoly]
  rw [degree_lt_iff_coeff_zero]
  intro k hk
  exact coeff_ghashPoly_of_ge out hk

end

end Gcm
