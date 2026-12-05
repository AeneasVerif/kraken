module

public import LeanQbe.T.FastInterp.Word
public import LeanQbe.T.FastInterp.WordLemmas
public import LeanQbe.T.FastInterp.Descr

/-!
# Bit-Level Equivalence for `popcnt64` and `bswap64` (`WordBitLemmas`)

Bridges `Descr.popcnt64` and `Descr.bswap64` (PR-FI3) to `Word.popcntAux` and `Word.bswapWord`
(PR-FI1).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-! ### SWAR `popcnt64` Equivalence -/

private theorem popcntAux_toNat_le :
    ∀ (k : Nat), k ≤ 64 → ∀ (x : UInt64), (popcntAux k x).toNat ≤ k
  | 0, _, _ => by simp [popcntAux]
  | k + 1, hk, x => by
    dsimp only [popcntAux]
    have h1 : (x &&& (1 : UInt64)).toNat ≤ 1 := by
      rw [UInt64.toNat_and, show (1 : UInt64).toNat = 2 ^ 1 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
      omega
    have ih := popcntAux_toNat_le k (by omega) (x >>> 1)
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem popcntAux_add_step_pub (k : Nat) (hk : k ≤ 63) (x : UInt64) :
    (popcntAux (k + 1) x).toNat = (popcntAux k x).toNat + (x.toNat / 2 ^ k) % 2 := by
  induction k generalizing x with
  | zero =>
    dsimp only [popcntAux]
    have h1 : (x &&& (1 : UInt64)).toNat = (x.toNat / 2 ^ 0) % 2 := by
      rw [UInt64.toNat_and, show (1 : UInt64).toNat = 2 ^ 1 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.pow_zero, Nat.div_one]
    rw [UInt64.toNat_add, UInt64.toNat_zero, Nat.add_zero,
      Nat.mod_eq_of_lt (by omega), h1, Nat.zero_add]
  | succ k' ih =>
    rw [show popcntAux (k' + 1 + 1) x = (x &&& (1 : UInt64)) + popcntAux (k' + 1) (x >>> 1) from
      rfl]
    rw [show popcntAux (k' + 1) x = (x &&& (1 : UInt64)) + popcntAux k' (x >>> 1) from rfl]
    have hshr1 : (x >>> 1).toNat = x.toNat / 2 := by
      rw [UInt64.toNat_shiftRight, show (1 : UInt64).toNat % 64 = 1 by decide,
        Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have h1 : (x &&& (1 : UInt64)).toNat ≤ 1 := by
      rw [UInt64.toNat_and, show (1 : UInt64).toNat = 2 ^ 1 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
      omega
    have hl1 := popcntAux_toNat_le (k' + 1) (by omega) (x >>> 1)
    have hl2 := popcntAux_toNat_le k' (by omega) (x >>> 1)
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), UInt64.toNat_add,
      Nat.mod_eq_of_lt (by omega), ih (by omega) (x >>> 1), hshr1, Nat.div_div_eq_div_mul,
      Nat.mul_comm 2 _, ← Nat.pow_succ, Nat.add_assoc]

private theorem nat_and_pow2_split (m a b c d : Nat) (hb : b < 2 ^ m) (hd : d < 2 ^ m) :
    (2 ^ m * a + b) &&& (2 ^ m * c + d) = 2 ^ m * (a &&& c) + (b &&& d) := by
  have hbd : b &&& d < 2 ^ m := Nat.lt_of_le_of_lt (Nat.and_le_left) hb
  rw [Nat.mul_comm (2 ^ m) a, ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt (a := a) hb,
    Nat.mul_comm (2 ^ m) c, ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt (a := c) hd,
    Nat.mul_comm (2 ^ m) (a &&& c), ← Nat.shiftLeft_eq,
    Nat.shiftLeft_add_eq_or_of_lt (a := a &&& c) hbd]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : m ≤ i
  · have hbi : b.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hi))
    have hdi : d.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hd (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, hbi, hdi]
  · simp [hi]

private theorem nat_mod_mul_split (m q x : Nat) (_hm : 0 < m) (_hq : 0 < q) :
    x % (m * q) = m * ((x / m) % q) + x % m := by
  have h1 : (x % (m * q)) / m = (x / m) % q := by
    rw [Nat.mul_comm m q, Nat.mod_mul_left_div_self]
  have h2 : (x % (m * q)) % m = x % m := Nat.mod_mod_of_dvd _ ⟨q, rfl⟩
  have h3 := Nat.div_add_mod (x % (m * q)) m
  rw [h1, h2] at h3
  exact h3.symm

private def m55 : Nat → Nat
  | 0 => 0
  | k + 1 => 4 * m55 k + 1

private def m33 : Nat → Nat
  | 0 => 0
  | k + 1 => 16 * m33 k + 3

private def m0f : Nat → Nat
  | 0 => 0
  | k + 1 => 256 * m0f k + 15

private theorem swar_step1 : ∀ (k x : Nat),
    let y := (x / 2) &&& m55 k
    y ≤ x % 4 ^ k ∧
    ∀ j < k, ((x % 4 ^ k - y) / 4 ^ j) % 4 = (x / 4 ^ j) % 2 + ((x / 4 ^ j) / 2) % 2
  | 0, x => by simp [m55]
  | k + 1, x => by
    dsimp only
    have ih := swar_step1 k (x / 4)
    dsimp only at ih
    have hdiv : (x / 2) &&& m55 (k + 1) =
        4 * ((x / 4 / 2) &&& m55 k) + ((x / 2) % 2) := by
      dsimp only [m55]
      conv => lhs; rw [← Nat.div_add_mod (x / 2) 4]
      rw [show (x / 2 / 4) = x / 4 / 2 by omega, show (4 : Nat) = 2 ^ 2 by decide]
      rw [nat_and_pow2_split 2 _ _ _ _ (Nat.mod_lt _ (by decide)) (by decide)]
      congr 1
      rw [show (1 : Nat) = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
        show (2 ^ 2 : Nat) = 2 * 2 by decide, Nat.mod_mod_of_dvd _ ⟨2, rfl⟩]
    have hmod_x : x % 4 ^ (k + 1) = 4 * ((x / 4) % 4 ^ k) + x % 4 := by
      rw [Nat.pow_succ, Nat.mul_comm _ 4]
      exact nat_mod_mul_split 4 (4 ^ k) x (by decide) (Nat.pow_pos (by decide))
    rw [hdiv, hmod_x]
    have hlt_lo : (x / 2) % 2 ≤ x % 4 := by omega
    refine ⟨by omega, fun j hj => ?_⟩
    have hsub : 4 * ((x / 4) % 4 ^ k) + x % 4 - (4 * ((x / 4 / 2) &&& m55 k) + (x / 2) % 2) =
        4 * ((x / 4) % 4 ^ k - ((x / 4 / 2) &&& m55 k)) + (x % 4 - (x / 2) % 2) := by
      omega
    rw [hsub]
    cases j with
    | zero =>
      simp only [Nat.pow_zero, Nat.div_one]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
    | succ j' =>
      rw [Nat.pow_succ, Nat.mul_comm _ 4, ← Nat.div_div_eq_div_mul,
        Nat.mul_add_div (by decide),
        Nat.div_eq_of_lt (by omega : x % 4 - (x / 2) % 2 < 4), Nat.add_zero, ih.2 j' (by omega),
        Nat.div_div_eq_div_mul, Nat.mul_comm 4 _, ← Nat.pow_succ]

private theorem swar_step2 (k y : Nat) (hy : ∀ j < 2 * k, (y / 4 ^ j) % 4 ≤ 2) :
    ∀ j < k, (((y &&& m33 k) + ((y / 4) &&& m33 k)) / 16 ^ j) % 16 =
      (y / 4 ^ (2 * j)) % 4 + (y / 4 ^ (2 * j + 1)) % 4 := by
  induction k generalizing y with
  | zero => intro j hj; omega
  | succ k' ih =>
    have hsplit_y : y &&& m33 (k' + 1) = 16 * ((y / 16) &&& m33 k') + (y % 4) := by
      dsimp only [m33]
      conv => lhs; rw [← Nat.div_add_mod y 16]
      rw [show (16 : Nat) = 2 ^ 4 by decide]
      rw [nat_and_pow2_split 4 _ _ _ _ (Nat.mod_lt _ (by decide)) (by decide)]
      congr 1
      rw [show (3 : Nat) = 2 ^ 2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
        show (2 ^ 4 : Nat) = 16 by decide, show (2 ^ 2 : Nat) = 4 by decide,
        show (16 : Nat) = 4 * 4 by decide, Nat.mod_mod_of_dvd _ ⟨4, rfl⟩]
    have hsplit_y4 : (y / 4) &&& m33 (k' + 1) =
        16 * (((y / 16) / 4) &&& m33 k') + ((y / 4) % 4) := by
      dsimp only [m33]
      conv => lhs; rw [← Nat.div_add_mod (y / 4) 16]
      rw [show y / 4 / 16 = y / 16 / 4 by omega, show (16 : Nat) = 2 ^ 4 by decide]
      rw [nat_and_pow2_split 4 _ _ _ _ (Nat.mod_lt _ (by decide)) (by decide)]
      congr 1
      rw [show (3 : Nat) = 2 ^ 2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
        show (2 ^ 4 : Nat) = 16 by decide, show (2 ^ 2 : Nat) = 4 by decide,
        show (16 : Nat) = 4 * 4 by decide, Nat.mod_mod_of_dvd _ ⟨4, rfl⟩]
    rw [hsplit_y, hsplit_y4]
    have h0 : y % 4 ≤ 2 := by simpa using hy 0 (by omega)
    have h1 : (y / 4) % 4 ≤ 2 := by simpa using hy 1 (by omega)
    have hadd : (16 * ((y / 16) &&& m33 k') + y % 4) +
        (16 * ((y / 16 / 4) &&& m33 k') + y / 4 % 4) =
        16 * (((y / 16) &&& m33 k') + ((y / 16 / 4) &&& m33 k')) + (y % 4 + y / 4 % 4) := by
      omega
    rw [hadd]
    intro j hj
    cases j with
    | zero =>
      simp only [Nat.div_one, Nat.mul_zero, Nat.zero_add,
        show 4 ^ 0 = 1 by decide, show 4 ^ 1 = 4 by decide]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    | succ j' =>
      have hy16 : ∀ m < 2 * k', ((y / 16) / 4 ^ m) % 4 ≤ 2 := fun m hm => by
        rw [Nat.div_div_eq_div_mul, show 16 * 4 ^ m = 4 ^ (m + 2) by
          rw [show m + 2 = 2 + m by omega, Nat.pow_add, show 4 ^ 2 = 16 by decide]]
        exact hy (m + 2) (by omega)
      have hih := ih (y / 16) hy16 j' (by omega)
      rw [Nat.pow_succ, Nat.mul_comm _ 16, ← Nat.div_div_eq_div_mul,
        Nat.mul_add_div (by decide),
        Nat.div_eq_of_lt (by omega : y % 4 + y / 4 % 4 < 16), Nat.add_zero, hih]
      congr 1 <;> rw [Nat.div_div_eq_div_mul] <;> congr 1
      · conv => rhs; rw [show 2 * (j' + 1) = 2 + 2 * j' by omega, Nat.pow_add,
          show 4 ^ 2 = 16 by decide]
      · conv => rhs; rw [show 2 * (j' + 1) + 1 = 2 + (2 * j' + 1) by omega, Nat.pow_add,
          show 4 ^ 2 = 16 by decide]

private theorem swar_step3 (k z : Nat) (hz : ∀ j < 2 * k, (z / 16 ^ j) % 16 ≤ 4) :
    ((z + z / 16) &&& m0f k) < 256 ^ k ∧
    ∀ j < k, (((z + z / 16) &&& m0f k) / 256 ^ j) % 256 =
      (z / 16 ^ (2 * j)) % 16 + (z / 16 ^ (2 * j + 1)) % 16 := by
  induction k generalizing z with
  | zero => simp [m0f]
  | succ k' ih =>
    have hz0 : z % 16 ≤ 4 := by simpa using hz 0 (by omega)
    have hz1 : (z / 16) % 16 ≤ 4 := by simpa using hz 1 (by omega)
    cases k' with
    | zero =>
      dsimp only [m0f]
      rw [Nat.mul_zero, Nat.zero_add, show (15 : Nat) = 2 ^ 4 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, show (2 : Nat) ^ 4 = 16 by decide, Nat.pow_one]
      have hz_div : z = 16 * (z / 16) + z % 16 := (Nat.div_add_mod z 16).symm
      have hz16_div : z / 16 = 16 * (z / 16 / 16) + (z / 16) % 16 :=
        (Nat.div_add_mod (z / 16) 16).symm
      have hmod16 : (z + z / 16) % 16 = z % 16 + (z / 16) % 16 := by omega
      rw [hmod16]
      refine ⟨by omega, fun j hj => ?_⟩
      cases j with
      | zero => simp [Nat.mod_eq_of_lt (by omega : z % 16 + (z / 16) % 16 < 256)]
      | succ _ => omega
    | succ k'' =>
      have hz2 : (z / 256) % 16 ≤ 4 := by
        have := hz 2 (by omega); rwa [show 16 ^ 2 = 256 by decide] at this
      have hz16_eq : z / 16 / 16 = z / 256 := by rw [Nat.div_div_eq_div_mul]
      rw [← hz16_eq] at hz2
      have hz_div : z = 16 * (z / 16) + z % 16 := (Nat.div_add_mod z 16).symm
      have hz16_div : z / 16 = 16 * (z / 16 / 16) + (z / 16) % 16 :=
        (Nat.div_add_mod (z / 16) 16).symm
      have hz256_div : z / 16 / 16 = 16 * (z / 16 / 16 / 16) + (z / 16 / 16) % 16 :=
        (Nat.div_add_mod (z / 16 / 16) 16).symm
      have hz_add_div : z + z / 16 = 256 * ((z + z / 16) / 256) + (z + z / 16) % 256 :=
        (Nat.div_add_mod (z + z / 16) 256).symm
      have hq_div : z / 16 + z / 16 / 16 =
          16 * ((z / 16 + z / 16 / 16) / 16) + (z / 16 + z / 16 / 16) % 16 :=
        (Nat.div_add_mod (z / 16 + z / 16 / 16) 16).symm
      have hsum_rem : (z + z / 16) % 256 < 256 := Nat.mod_lt _ (by decide)
      have hsum_q : (z / 16 + z / 16 / 16) % 16 < 16 := Nat.mod_lt _ (by decide)
      have hz256 : (z + z / 16) % 256 =
          16 * ((z / 16 + z / 256) % 16) + (z % 16 + (z / 16) % 16) := by
        rw [← hz16_eq]; omega
      have hdiv256 : (z + z / 16) / 256 = z / 256 + z / 256 / 16 := by
        rw [← hz16_eq]; omega
      have hsplit : (z + z / 16) &&& m0f (k'' + 2) =
          256 * ((z / 256 + z / 256 / 16) &&& m0f (k'' + 1)) + (z % 16 + (z / 16) % 16) := by
        dsimp only [m0f]
        conv => lhs; rw [← Nat.div_add_mod (z + z / 16) 256]
        rw [hdiv256, show (256 : Nat) = 2 ^ 8 by decide]
        rw [nat_and_pow2_split 8 _ _ _ _ (Nat.mod_lt _ (by decide)) (by decide)]
        congr 1
        rw [hz256, show (15 : Nat) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
        have hmod16 : (16 * ((z / 16 + z / 256) % 16) + (z % 16 + (z / 16) % 16)) % 16 =
            z % 16 + (z / 16) % 16 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [show (2 ^ 4 : Nat) = 16 by decide, hmod16]
      have hz' : ∀ m < 2 * (k'' + 1), ((z / 256) / 16 ^ m) % 16 ≤ 4 := fun m hm => by
        rw [Nat.div_div_eq_div_mul, show 256 * 16 ^ m = 16 ^ (m + 2) by
          rw [Nat.pow_add, show (256 : Nat) = 16 ^ 2 by decide, Nat.mul_comm]]
        exact hz (m + 2) (by omega)
      have hih := ih (z / 256) hz'
      rw [hsplit]
      refine ⟨?_, ?_⟩
      · rw [Nat.pow_succ, Nat.mul_comm _ 256]; omega
      · intro j hj
        cases j with
        | zero =>
          simp only [Nat.div_one, Nat.mul_zero, Nat.zero_add,
            show 16 ^ 0 = 1 by decide, show 16 ^ 1 = 16 by decide]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        | succ j' =>
          rw [Nat.pow_succ, Nat.mul_comm _ 256, ← Nat.div_div_eq_div_mul,
            Nat.mul_add_div (by decide),
            Nat.div_eq_of_lt (by omega : z % 16 + z / 16 % 16 < 256), Nat.add_zero,
            hih.2 j' (by omega)]
          congr 1 <;> rw [Nat.div_div_eq_div_mul] <;> congr 1
          · conv => rhs; rw [show 2 * (j' + 1) = 2 + 2 * j' by omega, Nat.pow_add,
              show 16 ^ 2 = 256 by decide]
          · conv => rhs; rw [show 2 * (j' + 1) + 1 = 2 + (2 * j' + 1) by omega, Nat.pow_add,
              show 16 ^ 2 = 256 by decide]

private theorem swar_step4_alg (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) :
    (a0 + 256 * a1 + 65536 * a2 + 16777216 * a3 + 4294967296 * a4 +
        1099511627776 * a5 + 281474976710656 * a6 + 72057594037927936 * a7) *
      72340172838076673 =
      (a0 + 256 * (a0 + a1) + 65536 * (a0 + a1 + a2) + 16777216 * (a0 + a1 + a2 + a3) +
        4294967296 * (a0 + a1 + a2 + a3 + a4) +
        1099511627776 * (a0 + a1 + a2 + a3 + a4 + a5) +
        281474976710656 * (a0 + a1 + a2 + a3 + a4 + a5 + a6) +
        72057594037927936 * (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7)) +
      18446744073709551616 * (a1 + a2 + a3 + a4 + a5 + a6 + a7 +
        256 * (a2 + a3 + a4 + a5 + a6 + a7) + 65536 * (a3 + a4 + a5 + a6 + a7) +
        16777216 * (a4 + a5 + a6 + a7) + 4294967296 * (a5 + a6 + a7) +
        1099511627776 * (a6 + a7) + 281474976710656 * a7) := by
  have k0 : (72340172838076673 : Nat) = 1 + 256 + 65536 + 16777216 + 4294967296 +
      1099511627776 + 281474976710656 + 72057594037927936 := by decide
  have k1 : (256 : Nat) * 72340172838076673 = 256 + 65536 + 16777216 + 4294967296 +
      1099511627776 + 281474976710656 + 72057594037927936 + 18446744073709551616 := by decide
  have k2 : (65536 : Nat) * 72340172838076673 = 65536 + 16777216 + 4294967296 + 1099511627776 +
      281474976710656 + 72057594037927936 + 18446744073709551616 +
      18446744073709551616 * 256 := by decide
  have k3 : (16777216 : Nat) * 72340172838076673 = 16777216 + 4294967296 + 1099511627776 +
      281474976710656 + 72057594037927936 + 18446744073709551616 +
      18446744073709551616 * 256 + 18446744073709551616 * 65536 := by decide
  have k4 : (4294967296 : Nat) * 72340172838076673 = 4294967296 + 1099511627776 +
      281474976710656 + 72057594037927936 + 18446744073709551616 +
      18446744073709551616 * 256 + 18446744073709551616 * 65536 +
      18446744073709551616 * 16777216 := by decide
  have k5 : (1099511627776 : Nat) * 72340172838076673 = 1099511627776 + 281474976710656 +
      72057594037927936 + 18446744073709551616 + 18446744073709551616 * 256 +
      18446744073709551616 * 65536 + 18446744073709551616 * 16777216 +
      18446744073709551616 * 4294967296 := by decide
  have k6 : (281474976710656 : Nat) * 72340172838076673 = 281474976710656 + 72057594037927936 +
      18446744073709551616 + 18446744073709551616 * 256 + 18446744073709551616 * 65536 +
      18446744073709551616 * 16777216 + 18446744073709551616 * 4294967296 +
      18446744073709551616 * 1099511627776 := by decide
  have k7 : (72057594037927936 : Nat) * 72340172838076673 = 72057594037927936 +
      18446744073709551616 + 18446744073709551616 * 256 + 18446744073709551616 * 65536 +
      18446744073709551616 * 16777216 + 18446744073709551616 * 4294967296 +
      18446744073709551616 * 1099511627776 + 18446744073709551616 * 281474976710656 := by decide
  have lhs1 : (256 * a1) * 72340172838076673 = ((256 : Nat) * 72340172838076673) * a1 := by
    rw [Nat.mul_right_comm]
  have lhs2 : (65536 * a2) * 72340172838076673 = ((65536 : Nat) * 72340172838076673) * a2 := by
    rw [Nat.mul_right_comm]
  have lhs3 : (16777216 * a3) * 72340172838076673 =
      ((16777216 : Nat) * 72340172838076673) * a3 := by
    rw [Nat.mul_right_comm]
  have lhs4 : (4294967296 * a4) * 72340172838076673 =
      ((4294967296 : Nat) * 72340172838076673) * a4 := by
    rw [Nat.mul_right_comm]
  have lhs5 : (1099511627776 * a5) * 72340172838076673 =
      ((1099511627776 : Nat) * 72340172838076673) * a5 := by
    rw [Nat.mul_right_comm]
  have lhs6 : (281474976710656 * a6) * 72340172838076673 =
      ((281474976710656 : Nat) * 72340172838076673) * a6 := by
    rw [Nat.mul_right_comm]
  have lhs7 : (72057594037927936 * a7) * 72340172838076673 =
      ((72057594037927936 : Nat) * 72340172838076673) * a7 := by
    rw [Nat.mul_right_comm]
  simp only [Nat.add_mul]
  rw [lhs1, lhs2, lhs3, lhs4, lhs5, lhs6, lhs7, k1, k2, k3, k4, k5, k6, k7]
  conv => lhs; rw [k0, Nat.mul_comm a0 _]
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add, ← Nat.mul_assoc]
  ac_rfl

private theorem swar_step4 (w : Nat) (hw_lt : w < 2 ^ 64)
    (hc : ∀ j < 8, (w / 256 ^ j) % 256 ≤ 8) :
    ((w * (0x0101010101010101 : UInt64).toNat) % 2 ^ 64) / 2 ^ 56 =
      (w % 256) + (w / 256 % 256) + (w / 256 ^ 2 % 256) + (w / 256 ^ 3 % 256) +
      (w / 256 ^ 4 % 256) + (w / 256 ^ 5 % 256) + (w / 256 ^ 6 % 256) +
      (w / 256 ^ 7 % 256) := by
  have hpow2 : (256 : Nat) ^ 2 = 65536 := by decide
  have hpow3 : (256 : Nat) ^ 3 = 16777216 := by decide
  have hpow4 : (256 : Nat) ^ 4 = 4294967296 := by decide
  have hpow5 : (256 : Nat) ^ 5 = 1099511627776 := by decide
  have hpow6 : (256 : Nat) ^ 6 = 281474976710656 := by decide
  have hpow7 : (256 : Nat) ^ 7 = 72057594037927936 := by decide
  have h264 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  have hw_decomps : ∀ a : Nat, a = 256 * (a / 256) + a % 256 := fun a =>
    (Nat.div_add_mod a 256).symm
  have hd0 := hw_decomps w
  have hd1 := hw_decomps (w / 256)
  have hd2 := hw_decomps (w / 65536)
  have hd3 := hw_decomps (w / 16777216)
  have hd4 := hw_decomps (w / 4294967296)
  have hd5 := hw_decomps (w / 1099511627776)
  have hd6 := hw_decomps (w / 281474976710656)
  have he1 : w / 256 / 256 = w / 65536 := by rw [Nat.div_div_eq_div_mul]
  have he2 : w / 65536 / 256 = w / 16777216 := by rw [Nat.div_div_eq_div_mul]
  have he3 : w / 16777216 / 256 = w / 4294967296 := by rw [Nat.div_div_eq_div_mul]
  have he4 : w / 4294967296 / 256 = w / 1099511627776 := by rw [Nat.div_div_eq_div_mul]
  have he5 : w / 1099511627776 / 256 = w / 281474976710656 := by rw [Nat.div_div_eq_div_mul]
  have he6 : w / 281474976710656 / 256 = w / 72057594037927936 := by rw [Nat.div_div_eq_div_mul]
  have htop : w / 72057594037927936 < 256 := by
    rw [h264] at hw_lt
    exact Nat.div_lt_of_lt_mul hw_lt
  rw [he1] at hd1; rw [he2] at hd2; rw [he3] at hd3
  rw [he4] at hd4; rw [he5] at hd5; rw [he6] at hd6
  have hmod7 : (w / 72057594037927936) % 256 = w / 72057594037927936 := Nat.mod_eq_of_lt htop
  have hc0 : w % 256 ≤ 8 := by simpa using hc 0 (by decide)
  have hc1 : w / 256 % 256 ≤ 8 := by simpa using hc 1 (by decide)
  have hc2 : w / 65536 % 256 ≤ 8 := by have := hc 2 (by decide); rwa [hpow2] at this
  have hc3 : w / 16777216 % 256 ≤ 8 := by have := hc 3 (by decide); rwa [hpow3] at this
  have hc4 : w / 4294967296 % 256 ≤ 8 := by have := hc 4 (by decide); rwa [hpow4] at this
  have hc5 : w / 1099511627776 % 256 ≤ 8 := by have := hc 5 (by decide); rwa [hpow5] at this
  have hc6 : w / 281474976710656 % 256 ≤ 8 := by have := hc 6 (by decide); rwa [hpow6] at this
  have hc7 : w / 72057594037927936 % 256 ≤ 8 := by have := hc 7 (by decide); rwa [hpow7] at this
  have hw_eq : w = w % 256 + 256 * (w / 256 % 256) + 65536 * (w / 65536 % 256) +
      16777216 * (w / 16777216 % 256) + 4294967296 * (w / 4294967296 % 256) +
      1099511627776 * (w / 1099511627776 % 256) + 281474976710656 * (w / 281474976710656 % 256) +
      72057594037927936 * (w / 72057594037927936 % 256) := by
    rw [hmod7]
    have e0 : w = 256 * (w / 256) + w % 256 := hd0
    have e1 : 256 * (w / 256) = 65536 * (w / 65536) + 256 * (w / 256 % 256) := by
      conv => lhs; rw [hd1]
      rw [Nat.mul_add, ← Nat.mul_assoc]
    have e2 : 65536 * (w / 65536) =
        16777216 * (w / 16777216) + 65536 * (w / 65536 % 256) := by
      conv => lhs; rw [hd2]
      rw [Nat.mul_add, ← Nat.mul_assoc]
    have e3 : 16777216 * (w / 16777216) =
        4294967296 * (w / 4294967296) + 16777216 * (w / 16777216 % 256) := by
      conv => lhs; rw [hd3]
      rw [Nat.mul_add, ← Nat.mul_assoc]
    have e4 : 4294967296 * (w / 4294967296) =
        1099511627776 * (w / 1099511627776) + 4294967296 * (w / 4294967296 % 256) := by
      conv => lhs; rw [hd4]
      rw [Nat.mul_add, ← Nat.mul_assoc]
    have e5 : 1099511627776 * (w / 1099511627776) =
        281474976710656 * (w / 281474976710656) + 1099511627776 * (w / 1099511627776 % 256) := by
      conv => lhs; rw [hd5]
      rw [Nat.mul_add, ← Nat.mul_assoc]
    have e6 : 281474976710656 * (w / 281474976710656) =
        72057594037927936 * (w / 72057594037927936) +
          281474976710656 * (w / 281474976710656 % 256) := by
      conv => lhs; rw [hd6]
      rw [Nat.mul_add, ← Nat.mul_assoc]
    conv => lhs; rw [e0, e1, e2, e3, e4, e5, e6]
    ac_rfl
  rw [hpow2, hpow3, hpow4, hpow5, hpow6, hpow7, h264]
  generalize h0 : w % 256 = c0 at hc0 hw_eq ⊢
  generalize h1 : w / 256 % 256 = c1 at hc1 hw_eq ⊢
  generalize h2 : w / 65536 % 256 = c2 at hc2 hw_eq ⊢
  generalize h3 : w / 16777216 % 256 = c3 at hc3 hw_eq ⊢
  generalize h4 : w / 4294967296 % 256 = c4 at hc4 hw_eq ⊢
  generalize h5 : w / 1099511627776 % 256 = c5 at hc5 hw_eq ⊢
  generalize h6 : w / 281474976710656 % 256 = c6 at hc6 hw_eq ⊢
  generalize h7 : w / 72057594037927936 % 256 = c7 at hc7 hw_eq ⊢
  conv => lhs; rw [hw_eq, show (0x0101010101010101 : UInt64).toNat = 72340172838076673 by decide]
  rw [swar_step4_alg c0 c1 c2 c3 c4 c5 c6 c7, Nat.add_mul_mod_self_left]
  have hS_le : c0 + 256 * (c0 + c1) + 65536 * (c0 + c1 + c2) + 16777216 * (c0 + c1 + c2 + c3) +
      4294967296 * (c0 + c1 + c2 + c3 + c4) +
      1099511627776 * (c0 + c1 + c2 + c3 + c4 + c5) +
      281474976710656 * (c0 + c1 + c2 + c3 + c4 + c5 + c6) < 72057594037927936 := by
    have hs1 : c0 + c1 ≤ 16 := Nat.add_le_add hc0 hc1
    have hs2 : c0 + c1 + c2 ≤ 24 := Nat.add_le_add hs1 hc2
    have hs3 : c0 + c1 + c2 + c3 ≤ 32 := Nat.add_le_add hs2 hc3
    have hs4 : c0 + c1 + c2 + c3 + c4 ≤ 40 := Nat.add_le_add hs3 hc4
    have hs5 : c0 + c1 + c2 + c3 + c4 + c5 ≤ 48 := Nat.add_le_add hs4 hc5
    have hs6 : c0 + c1 + c2 + c3 + c4 + c5 + c6 ≤ 56 := Nat.add_le_add hs5 hc6
    have hpow_bnd : 8 + 256 * 16 + 65536 * 24 + 16777216 * 32 + 4294967296 * 40 +
        1099511627776 * 48 + 281474976710656 * 56 < 72057594037927936 := by decide
    refine Nat.lt_of_le_of_lt ?_ hpow_bnd
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add hc0 (Nat.mul_le_mul_left _ hs1))
        (Nat.mul_le_mul_left _ hs2)) (Nat.mul_le_mul_left _ hs3))
      (Nat.mul_le_mul_left _ hs4)) (Nat.mul_le_mul_left _ hs5))
      (Nat.mul_le_mul_left _ hs6)
  have hall_le : c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 ≤ 64 :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc0 hc1) hc2) hc3) hc4) hc5) hc6) hc7
  have hlt64 : c0 + 256 * (c0 + c1) + 65536 * (c0 + c1 + c2) + 16777216 * (c0 + c1 + c2 + c3) +
      4294967296 * (c0 + c1 + c2 + c3 + c4) +
      1099511627776 * (c0 + c1 + c2 + c3 + c4 + c5) +
      281474976710656 * (c0 + c1 + c2 + c3 + c4 + c5 + c6) +
      72057594037927936 * (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) < 18446744073709551616 := by
    have h2 : 72057594037927936 + 72057594037927936 * 64 ≤ 18446744073709551616 := by decide
    have h1 := Nat.mul_le_mul_left 72057594037927936 hall_le
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hS_le h1) h2
  rw [Nat.mod_eq_of_lt hlt64, Nat.add_comm, Nat.mul_add_div (by decide),
    Nat.div_eq_of_lt hS_le, Nat.add_zero]

private theorem popcntAux_split (a b : Nat) (hab : a + b ≤ 64) (x : UInt64) :
    (popcntAux (a + b) x).toNat =
      (popcntAux a x).toNat + (popcntAux b (x >>> UInt64.ofNat a)).toNat := by
  induction b with
  | zero => simp [popcntAux]
  | succ b' ih =>
    rw [show a + (b' + 1) = (a + b') + 1 by omega,
      popcntAux_add_step_pub (a + b') (by omega), popcntAux_add_step_pub b' (by omega),
      ih (by omega), UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a < 64),
      Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    omega

private theorem popcntAux_8_toNat (y : UInt64) : (popcntAux 8 y).toNat =
    (y.toNat % 2) + ((y.toNat / 2) % 2) + ((y.toNat / 4) % 2) + ((y.toNat / 8) % 2) +
    ((y.toNat / 16) % 2) + ((y.toNat / 32) % 2) + ((y.toNat / 64) % 2) +
    ((y.toNat / 128) % 2) := by
  have h7 := popcntAux_add_step_pub 7 (by decide) y
  have h6 := popcntAux_add_step_pub 6 (by decide) y
  have h5 := popcntAux_add_step_pub 5 (by decide) y
  have h4 := popcntAux_add_step_pub 4 (by decide) y
  have h3 := popcntAux_add_step_pub 3 (by decide) y
  have h2 := popcntAux_add_step_pub 2 (by decide) y
  have h1 := popcntAux_add_step_pub 1 (by decide) y
  have h0 := popcntAux_add_step_pub 0 (by decide) y
  have hz : (popcntAux 0 y).toNat = 0 := rfl
  rw [h7, h6, h5, h4, h3, h2, h1, h0, hz, Nat.zero_add]
  simp only [Nat.pow_zero, Nat.div_one, Nat.pow_one,
    show (2 : Nat) ^ 2 = 4 by decide, show (2 : Nat) ^ 3 = 8 by decide,
    show (2 : Nat) ^ 4 = 16 by decide, show (2 : Nat) ^ 5 = 32 by decide,
    show (2 : Nat) ^ 6 = 64 by decide, show (2 : Nat) ^ 7 = 128 by decide]

private theorem popcntAux_64_toNat_bytes (x : UInt64) : (popcntAux 64 x).toNat =
    (popcntAux 8 x).toNat + (popcntAux 8 (x >>> 8)).toNat +
    (popcntAux 8 (x >>> 16)).toNat + (popcntAux 8 (x >>> 24)).toNat +
    (popcntAux 8 (x >>> 32)).toNat + (popcntAux 8 (x >>> 40)).toNat +
    (popcntAux 8 (x >>> 48)).toNat + (popcntAux 8 (x >>> 56)).toNat := by
  have hsh : ∀ (a b : Nat) (y : UInt64), a + b < 64 →
      (y >>> UInt64.ofNat a) >>> UInt64.ofNat b = y >>> UInt64.ofNat (a + b) := by
    intro a b y hab
    apply UInt64.toNat.inj
    have ha64 : a < 2 ^ 64 := Nat.lt_of_lt_of_le (by omega : a < 64) (by decide)
    have hb64 : b < 2 ^ 64 := Nat.lt_of_lt_of_le (by omega : b < 64) (by decide)
    have hab64 : a + b < 2 ^ 64 := Nat.lt_of_lt_of_le hab (by decide)
    rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftRight, UInt64.toNat_shiftRight,
      UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt ha64, Nat.mod_eq_of_lt hb64, Nat.mod_eq_of_lt hab64,
      Nat.mod_eq_of_lt (by omega : a < 64), Nat.mod_eq_of_lt (by omega : b < 64),
      Nat.mod_eq_of_lt hab, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have p1 := popcntAux_split 8 56 (by decide) x
  have p2 := popcntAux_split 8 48 (by decide) (x >>> UInt64.ofNat 8)
  have p3 := popcntAux_split 8 40 (by decide) (x >>> UInt64.ofNat 16)
  have p4 := popcntAux_split 8 32 (by decide) (x >>> UInt64.ofNat 24)
  have p5 := popcntAux_split 8 24 (by decide) (x >>> UInt64.ofNat 32)
  have p6 := popcntAux_split 8 16 (by decide) (x >>> UInt64.ofNat 40)
  have p7 := popcntAux_split 8 8 (by decide) (x >>> UInt64.ofNat 48)
  rw [hsh 8 8 x (by decide)] at p2
  rw [hsh 16 8 x (by decide)] at p3
  rw [hsh 24 8 x (by decide)] at p4
  rw [hsh 32 8 x (by decide)] at p5
  rw [hsh 40 8 x (by decide)] at p6
  rw [hsh 48 8 x (by decide)] at p7
  rw [show UInt64.ofNat 8 = (8 : UInt64) from rfl] at p1 p2
  rw [show UInt64.ofNat (8 + 8) = (16 : UInt64) from rfl] at p2
  rw [show UInt64.ofNat 16 = (16 : UInt64) from rfl,
    show UInt64.ofNat (16 + 8) = (24 : UInt64) from rfl] at p3
  rw [show UInt64.ofNat 24 = (24 : UInt64) from rfl,
    show UInt64.ofNat (24 + 8) = (32 : UInt64) from rfl] at p4
  rw [show UInt64.ofNat 32 = (32 : UInt64) from rfl,
    show UInt64.ofNat (32 + 8) = (40 : UInt64) from rfl] at p5
  rw [show UInt64.ofNat 40 = (40 : UInt64) from rfl,
    show UInt64.ofNat (40 + 8) = (48 : UInt64) from rfl] at p6
  rw [show UInt64.ofNat 48 = (48 : UInt64) from rfl,
    show UInt64.ofNat (48 + 8) = (56 : UInt64) from rfl] at p7
  rw [p1, p2, p3, p4, p5, p6, p7]
  ac_rfl

private theorem popcntAux_64_eq_sum_bytes (x : UInt64) :
    (popcntAux 64 x).toNat =
      let x1 := x - ((x >>> (1 : UInt64)) &&& (0x5555555555555555 : UInt64))
      let x2 := (x1 &&& (0x3333333333333333 : UInt64)) +
        ((x1 >>> (2 : UInt64)) &&& (0x3333333333333333 : UInt64))
      let x3 := (x2 + (x2 >>> (4 : UInt64))) &&& (0x0f0f0f0f0f0f0f0f : UInt64)
      ((x3.toNat * (0x0101010101010101 : UInt64).toNat) % 2 ^ 64) / 2 ^ 56 := by
  have hm55 : m55 32 = (0x5555555555555555 : UInt64).toNat := by decide
  have hm33 : m33 16 = (0x3333333333333333 : UInt64).toNat := by decide
  have hm0f : m0f 8 = (0x0f0f0f0f0f0f0f0f : UInt64).toNat := by decide
  let x1 : UInt64 := x - ((x >>> (1 : UInt64)) &&& (0x5555555555555555 : UInt64))
  let x2 : UInt64 := (x1 &&& (0x3333333333333333 : UInt64)) +
    ((x1 >>> (2 : UInt64)) &&& (0x3333333333333333 : UInt64))
  let x3 : UInt64 := (x2 + (x2 >>> (4 : UInt64))) &&& (0x0f0f0f0f0f0f0f0f : UInt64)
  change (popcntAux 64 x).toNat =
    ((x3.toNat * (0x0101010101010101 : UInt64).toNat) % 2 ^ 64) / 2 ^ 56
  have hs1 := swar_step1 32 x.toNat
  dsimp only at hs1
  have hx_lt : x.toNat < 4 ^ 32 := x.toNat_lt_size
  rw [Nat.mod_eq_of_lt hx_lt] at hs1
  have hy_eq : x1.toNat = x.toNat - ((x.toNat / 2) &&& m55 32) := by
    have h1 : ((x >>> 1) &&& 0x5555555555555555).toNat = (x.toNat / 2) &&& m55 32 := by
      rw [UInt64.toNat_and, UInt64.toNat_shiftRight, show (1 : UInt64).toNat % 64 = 1 by decide,
        Nat.shiftRight_eq_div_pow, Nat.pow_one, hm55]
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h1]; exact hs1.1), h1]
  have hy_bound : ∀ j < 32, (x1.toNat / 4 ^ j) % 4 ≤ 2 := by
    intro j hj; rw [hy_eq, hs1.2 j hj]; omega
  have hs2 := swar_step2 16 _ hy_bound
  have h264 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  have h33val : (0x3333333333333333 : UInt64).toNat = 3689348814741910323 := by decide
  have hx2_eq : x2.toNat = (x1.toNat &&& m33 16) + ((x1.toNat / 4) &&& m33 16) := by
    have hlt16 : (x1.toNat &&& m33 16) + ((x1.toNat / 4) &&& m33 16) < 2 ^ 64 := by
      have ha := Nat.and_le_right (n := x1.toNat) (m := m33 16)
      have hb := Nat.and_le_right (n := x1.toNat / 4) (m := m33 16)
      rw [hm33, h33val] at ha hb
      have hlt_c : 3689348814741910323 + 3689348814741910323 < 18446744073709551616 := by decide
      rw [h264]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add ha hb) hlt_c
    rw [UInt64.toNat_add, UInt64.toNat_and, UInt64.toNat_and, UInt64.toNat_shiftRight,
      show (2 : UInt64).toNat % 64 = 2 by decide, Nat.shiftRight_eq_div_pow,
      show 2 ^ 2 = 4 by decide, ← hm33, Nat.mod_eq_of_lt hlt16]
  have hz_bound : ∀ j < 16, (x2.toNat / 16 ^ j) % 16 ≤ 4 := by
    intro j hj; rw [hx2_eq, hs2 j hj]
    have a := hy_bound (2 * j) (by omega)
    have b := hy_bound (2 * j + 1) (by omega)
    omega
  have hs3 := swar_step3 8 _ hz_bound
  have hx3_eq : x3.toNat = (x2.toNat + x2.toNat / 16) &&& m0f 8 := by
    have hlt64 : x2.toNat + x2.toNat / 16 < 2 ^ 64 := by
      have hle_x2 : x2.toNat ≤ 7378697629483820646 := by
        rw [hx2_eq]
        have ha := Nat.and_le_right (n := x1.toNat) (m := m33 16)
        have hb := Nat.and_le_right (n := x1.toNat / 4) (m := m33 16)
        rw [hm33, h33val] at ha hb
        have hsum_c : 3689348814741910323 + 3689348814741910323 = 7378697629483820646 := by
          decide
        exact hsum_c ▸ Nat.add_le_add ha hb
      have h16 : 7378697629483820646 + 7378697629483820646 / 16 < 18446744073709551616 := by
        decide
      rw [h264]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add hle_x2 (Nat.div_le_div_right hle_x2)) h16
    rw [UInt64.toNat_and, UInt64.toNat_add, UInt64.toNat_shiftRight,
      show (4 : UInt64).toNat % 64 = 4 by decide, Nat.shiftRight_eq_div_pow,
      show 2 ^ 4 = 16 by decide, Nat.mod_eq_of_lt hlt64, ← hm0f]
  have hw_bound : ∀ j < 8, (x3.toNat / 256 ^ j) % 256 ≤ 8 := by
    intro j hj
    rw [hx3_eq, hs3.2 j hj]
    have a := hz_bound (2 * j) (by omega)
    have b := hz_bound (2 * j + 1) (by omega)
    omega
  change _ = ((x3.toNat * (0x0101010101010101 : UInt64).toNat) % 2 ^ 64) / 2 ^ 56
  rw [swar_step4 _ x3.toNat_lt_size hw_bound]
  clear hm55 hm33 hm0f h264 h33val hx_lt hw_bound hz_bound hy_bound
  have hbyte : ∀ j < 8, (x3.toNat / 256 ^ j) % 256 =
      (popcntAux 8 (x >>> UInt64.ofNat (8 * j))).toNat := by
    intro j hj
    rw [hx3_eq, hs3.2 j hj, hx2_eq, hs2 (2 * j) (by omega), hs2 (2 * j + 1) (by omega),
      show 2 * (2 * j) = 4 * j by omega, show 2 * (2 * j + 1) = 4 * j + 2 by omega,
      hy_eq, hs1.2 (4 * j) (by omega), hs1.2 (4 * j + 1) (by omega),
      hs1.2 (4 * j + 2) (by omega), hs1.2 (4 * j + 3) (by omega)]
    rw [popcntAux_8_toNat, UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega : 8 * j < 64) (by decide)),
      Nat.mod_eq_of_lt (by omega : 8 * j < 64),
      Nat.shiftRight_eq_div_pow]
    simp only [Nat.div_div_eq_div_mul]
    have h40 : (4 : Nat) ^ (4 * j) = 2 ^ (8 * j) := by
      rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul, show 2 * (4 * j) = 8 * j by omega]
    have h41 : (4 : Nat) ^ (4 * j + 1) = 2 ^ (8 * j) * 4 := by
      rw [Nat.pow_add, h40, show (4 : Nat) ^ 1 = 4 by decide]
    have h42 : (4 : Nat) ^ (4 * j + 2) = 2 ^ (8 * j) * 16 := by
      rw [Nat.pow_add, h40, show (4 : Nat) ^ 2 = 16 by decide]
    have h43 : (4 : Nat) ^ (4 * j + 3) = 2 ^ (8 * j) * 64 := by
      rw [Nat.pow_add, h40, show (4 : Nat) ^ 3 = 64 by decide]
    rw [h40, h41, h42, h43]
    simp only [Nat.mul_assoc,
      show (4 : Nat) * 2 = 8 by decide, show (16 : Nat) * 2 = 32 by decide,
      show (64 : Nat) * 2 = 128 by decide]
    ac_rfl
  have hb0 := hbyte 0 (by decide)
  have hb1 := hbyte 1 (by decide)
  have hb2 := hbyte 2 (by decide)
  have hb3 := hbyte 3 (by decide)
  have hb4 := hbyte 4 (by decide)
  have hb5 := hbyte 5 (by decide)
  have hb6 := hbyte 6 (by decide)
  have hb7 := hbyte 7 (by decide)
  simp only [Nat.pow_zero, Nat.div_one, Nat.pow_one] at hb0 hb1
  have hs64 := popcntAux_64_toNat_bytes x
  rw [show x >>> UInt64.ofNat (8 * 0) = x from by simp] at hb0
  rw [show UInt64.ofNat (8 * 1) = (8 : UInt64) from rfl] at hb1
  rw [show UInt64.ofNat (8 * 2) = (16 : UInt64) from rfl] at hb2
  rw [show UInt64.ofNat (8 * 3) = (24 : UInt64) from rfl] at hb3
  rw [show UInt64.ofNat (8 * 4) = (32 : UInt64) from rfl] at hb4
  rw [show UInt64.ofNat (8 * 5) = (40 : UInt64) from rfl] at hb5
  rw [show UInt64.ofNat (8 * 6) = (48 : UInt64) from rfl] at hb6
  rw [show UInt64.ofNat (8 * 7) = (56 : UInt64) from rfl] at hb7
  rw [hs64, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]

private theorem popcntAux_pad_zero {n : Nat} (hn : n ≤ 64) {x : UInt64} (hx : x.toNat < 2 ^ n) :
    ∀ k, n ≤ k → k ≤ 64 → (popcntAux k x).toNat = (popcntAux n x).toNat
  | k, hnk, hk64 => by
    induction k with
    | zero =>
      have : n = 0 := by omega
      subst this; rfl
    | succ k' ih =>
      by_cases heq : n = k' + 1
      · subst heq; rfl
      · rw [popcntAux_add_step_pub k' (by omega), ih (by omega) (by omega)]
        have hk2 : 2 ^ n ≤ 2 ^ k' := Nat.pow_le_pow_right (by decide) (by omega)
        have hdiv : x.toNat / 2 ^ k' = 0 := Nat.div_eq_of_lt (by omega)
        simp [hdiv]

theorem popcnt64_eq_popcntAux {n : Nat} (_hn0 : 0 < n) (hn : n ≤ 64) (a : BitVec n) :
    popcnt64 (enc (.bits n) a) = popcntAux n (enc (.bits n) a) &&& mask64 n := by
  have hx_lt : (enc (.bits n) a).toNat < 2 ^ n := by
    rw [enc_bits_toNat hn]; exact a.isLt
  have hpop_lt : (popcntAux n (enc (.bits n) a)).toNat < 2 ^ n :=
    Nat.lt_of_le_of_lt (popcntAux_toNat_le n hn _) Nat.lt_two_pow_self
  rw [and_mask64_eq_of_lt hn hpop_lt]
  apply UInt64.toNat.inj
  dsimp only [popcnt64]
  rw [UInt64.toNat_shiftRight, show (56 : UInt64).toNat % 64 = 56 by decide,
    Nat.shiftRight_eq_div_pow, UInt64.toNat_mul,
    show (0x0101010101010101 : UInt64).toNat = (0x0101010101010101 : Nat) by decide]
  change ((((let x1 := enc (.bits n) a -
      ((enc (.bits n) a >>> (1 : UInt64)) &&& (0x5555555555555555 : UInt64))
    let x2 := (x1 &&& (0x3333333333333333 : UInt64)) +
      ((x1 >>> (2 : UInt64)) &&& (0x3333333333333333 : UInt64))
    let x3 := (x2 + (x2 >>> (4 : UInt64))) &&& (0x0f0f0f0f0f0f0f0f : UInt64)
    x3.toNat) * (0x0101010101010101 : UInt64).toNat) % 2 ^ 64) / 2 ^ 56) = _
  rw [← popcntAux_64_eq_sum_bytes (enc (.bits n) a)]
  exact popcntAux_pad_zero hn hx_lt 64 hn (Nat.le_refl 64)

/-! ### `bswap64` Equivalence -/

private theorem u64_testBit_lt {x : UInt64} {i : Nat} (hi : 64 ≤ i) :
    x.toNat.testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le x.toNat_lt_size (Nat.pow_le_pow_right (n := 2) (by decide) hi)

private theorem u64_testBit_shl {x : UInt64} {s i : Nat} (hs : s < 64) :
    (x <<< UInt64.ofNat s).toNat.testBit i =
      (decide (i < 64) && decide (s ≤ i) && x.toNat.testBit (i - s)) := by
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega : s < 2 ^ 64), Nat.mod_eq_of_lt hs,
    ← Nat.and_two_pow_sub_one_eq_mod _ 64, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 64
  · simp only [hi, decide_true, Bool.true_and]
    rw [Nat.testBit_shiftLeft]
    by_cases hsi : s ≤ i <;> simp [hsi]
  · simp [hi]

private theorem u64_testBit_shr {x : UInt64} {s i : Nat} (hs : s < 64) :
    (x >>> UInt64.ofNat s).toNat.testBit i = x.toNat.testBit (i + s) := by
  rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega : s < 2 ^ 64), Nat.mod_eq_of_lt hs,
    Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm]

private theorem byte_mask_testBit (b j : Nat) :
    Nat.testBit (255 <<< (8 * b)) j = (decide (8 * b ≤ j) && decide (j < 8 * b + 8)) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h1 : 8 * b ≤ j
  · simp only [h1, decide_true, Bool.true_and]
    by_cases h2 : j < 8 * b + 8
    · have : j - 8 * b = 0 ∨ j - 8 * b = 1 ∨ j - 8 * b = 2 ∨ j - 8 * b = 3 ∨
          j - 8 * b = 4 ∨ j - 8 * b = 5 ∨ j - 8 * b = 6 ∨ j - 8 * b = 7 := by omega
      simp only [h2, decide_true]
      rcases this with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
    · simp only [h2, decide_false]
      apply Nat.testBit_lt_two_pow
      exact Nat.lt_of_lt_of_le (by decide : 255 < 2 ^ 8)
        (Nat.pow_le_pow_right (n := 2) (by decide) (by omega))
  · simp [h1]

private theorem bswap64_testBit (x : UInt64) {i : Nat} (hi : i < 64) :
    (bswap64 x).toNat.testBit i = x.toNat.testBit (8 * (7 - i / 8) + i % 8) := by
  have hm0 : (0x00000000000000ff : UInt64).toNat = 255 <<< (8 * 0) := by decide
  have hm1 : (0x000000000000ff00 : UInt64).toNat = 255 <<< (8 * 1) := by decide
  have hm2 : (0x0000000000ff0000 : UInt64).toNat = 255 <<< (8 * 2) := by decide
  have hm3 : (0x00000000ff000000 : UInt64).toNat = 255 <<< (8 * 3) := by decide
  have hm4 : (0x000000ff00000000 : UInt64).toNat = 255 <<< (8 * 4) := by decide
  have hm5 : (0x0000ff0000000000 : UInt64).toNat = 255 <<< (8 * 5) := by decide
  have hm6 : (0x00ff000000000000 : UInt64).toNat = 255 <<< (8 * 6) := by decide
  have hm7 : (0xff00000000000000 : UInt64).toNat = 255 <<< (8 * 7) := by decide
  dsimp only [bswap64]
  simp only [UInt64.toNat_or, Nat.testBit_or]
  rw [show (56 : UInt64) = UInt64.ofNat 56 from rfl,
    show (40 : UInt64) = UInt64.ofNat 40 from rfl,
    show (24 : UInt64) = UInt64.ofNat 24 from rfl,
    show (8 : UInt64) = UInt64.ofNat 8 from rfl]
  have hshl := fun (y : UInt64) (s : Nat) (hs : s < 64) => @u64_testBit_shl y s i hs
  have hshr := fun (y : UInt64) (s : Nat) (hs : s < 64) => @u64_testBit_shr y s i hs
  rw [hshl _ 56 (by decide), hshl _ 40 (by decide), hshl _ 24 (by decide),
    hshl _ 8 (by decide), hshr _ 8 (by decide), hshr _ 24 (by decide),
    hshr _ 40 (by decide), hshr _ 56 (by decide)]
  simp only [UInt64.toNat_and, Nat.testBit_and, hi, decide_true, Bool.true_and,
    hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, byte_mask_testBit]
  clear hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm7
  have hband : ∀ (b j : Nat),
      (decide (8 * b ≤ j) && decide (j < 8 * b + 8)) = decide (j / 8 = b) := by
    intro b j
    by_cases h : j / 8 = b
    · simp [h, show 8 * b ≤ j by omega, show j < 8 * b + 8 by omega]
    · simp only [h, decide_false]
      by_cases h1 : 8 * b ≤ j
      · simp [h1, show ¬ (j < 8 * b + 8) by omega]
      · simp [h1]
  simp only [hband]
  have hband0 : (decide (56 ≤ i) &&
      (x.toNat.testBit (i - 56) && decide ((i - 56) / 8 = 0))) =
      (decide (i / 8 = 7) && x.toNat.testBit (i - 56)) := by
    by_cases h : i / 8 = 7
    · simp [h, show 56 ≤ i by omega, show (i - 56) / 8 = 0 by omega]
    · simp [h, show ¬ (56 ≤ i) by omega]
  have hband1 : (decide (40 ≤ i) &&
      (x.toNat.testBit (i - 40) && decide ((i - 40) / 8 = 1))) =
      (decide (i / 8 = 6) && x.toNat.testBit (i - 40)) := by
    by_cases h : i / 8 = 6
    · simp [h, show 40 ≤ i by omega, show (i - 40) / 8 = 1 by omega]
    · by_cases h1 : 40 ≤ i
      · simp [h, h1, show (i - 40) / 8 ≠ 1 by omega]
      · simp [h, h1]
  have hband2 : (decide (24 ≤ i) &&
      (x.toNat.testBit (i - 24) && decide ((i - 24) / 8 = 2))) =
      (decide (i / 8 = 5) && x.toNat.testBit (i - 24)) := by
    by_cases h : i / 8 = 5
    · simp [h, show 24 ≤ i by omega, show (i - 24) / 8 = 2 by omega]
    · by_cases h1 : 24 ≤ i
      · simp [h, h1, show (i - 24) / 8 ≠ 2 by omega]
      · simp [h, h1]
  have hband3 : (decide (8 ≤ i) &&
      (x.toNat.testBit (i - 8) && decide ((i - 8) / 8 = 3))) =
      (decide (i / 8 = 4) && x.toNat.testBit (i - 8)) := by
    by_cases h : i / 8 = 4
    · simp [h, show 8 ≤ i by omega, show (i - 8) / 8 = 3 by omega]
    · by_cases h1 : 8 ≤ i
      · simp [h, h1, show (i - 8) / 8 ≠ 3 by omega]
      · simp [h, h1]
  have hband4 : decide ((i + 8) / 8 = 4) = decide (i / 8 = 3) :=
    decide_eq_decide.mpr (by omega)
  have hband5 : decide ((i + 24) / 8 = 5) = decide (i / 8 = 2) :=
    decide_eq_decide.mpr (by omega)
  have hband6 : decide ((i + 40) / 8 = 6) = decide (i / 8 = 1) :=
    decide_eq_decide.mpr (by omega)
  have hband7 : decide ((i + 56) / 8 = 7) = decide (i / 8 = 0) :=
    decide_eq_decide.mpr (by omega)
  rw [hband0, hband1, hband2, hband3, hband4, hband5, hband6, hband7]
  have hq : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨
      i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 := by omega
  rcases hq with h | h | h | h | h | h | h | h <;>
    simp [h] <;> congr 1 <;> omega

private theorem bswapBytes_testBit :
    ∀ (k : Nat), k ≤ 8 → ∀ (x acc : UInt64) {i : Nat}, i < 64 →
      (bswapBytes k x acc).toNat.testBit i =
        if i < 8 * k then x.toNat.testBit (8 * (k - 1 - i / 8) + i % 8)
        else acc.toNat.testBit (i - 8 * k)
  | 0, _, _, acc, i, _ => by simp [bswapBytes]
  | k + 1, hk, x, acc, i, hi => by
    dsimp only [bswapBytes]
    rw [bswapBytes_testBit k (by omega) (x >>> 8) ((acc <<< 8) ||| (x &&& 0xFF)) hi]
    by_cases hlt : i < 8 * k
    · have hlt1 : i < 8 * (k + 1) := by omega
      simp only [hlt, ↓reduceIte, hlt1]
      have h8 := @u64_testBit_shr x 8 (8 * (k - 1 - i / 8) + i % 8) (by decide)
      rw [show (8 : UInt64) = UInt64.ofNat 8 from rfl, h8]
      have hidx : 8 * (k - 1 - i / 8) + i % 8 + 8 = 8 * (k + 1 - 1 - i / 8) + i % 8 := by omega
      rw [hidx]
    · simp only [hlt, ↓reduceIte]
      rw [UInt64.toNat_or, Nat.testBit_or,
        show (acc <<< 8) = acc <<< UInt64.ofNat 8 from rfl,
        u64_testBit_shl (by decide : 8 < 64), UInt64.toNat_and, Nat.testBit_and]
      by_cases hlt1 : i < 8 * (k + 1)
      · have hnot8 : ¬ (8 ≤ i - 8 * k) := by omega
        have hff : Nat.testBit 255 (i - 8 * k) = true := by
          have : i - 8 * k = 0 ∨ i - 8 * k = 1 ∨ i - 8 * k = 2 ∨ i - 8 * k = 3 ∨
              i - 8 * k = 4 ∨ i - 8 * k = 5 ∨ i - 8 * k = 6 ∨ i - 8 * k = 7 := by omega
          rcases this with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
        have hidx : i - 8 * k = 8 * (k - i / 8) + i % 8 := by omega
        simp [hlt1, show i - 8 * k < 64 by omega, hnot8, hff]
        rw [← hidx]
      · have hle8 : 8 ≤ i - 8 * k := by omega
        have hff : Nat.testBit 255 (i - 8 * k) = false := by
          apply Nat.testBit_lt_two_pow
          exact Nat.lt_of_lt_of_le (by decide : 255 < 2 ^ 8)
            (Nat.pow_le_pow_right (n := 2) (by decide) hle8)
        simp [hlt1, show i - 8 * k < 64 by omega, hle8,
          show i - 8 * k - 8 = i - 8 * (k + 1) by omega, hff]

theorem bswap64_shr_eq_bswapWord {n : Nat} (hn0 : 0 < n) (hn : n ≤ 64) (h8 : n % 8 = 0)
    (a : BitVec n) :
    bswap64 (enc (.bits n) a) >>> (UInt8.ofNat (64 - n)).toUInt64 =
      bswapWord n (enc (.bits n) a) := by
  apply UInt64.toNat.inj
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 64
  · have hsh : (UInt8.ofNat (64 - n)).toUInt64 = UInt64.ofNat (64 - n) := by
      apply UInt64.toNat.inj
      rw [UInt8.toNat_toUInt64, UInt8.toNat_ofNat', UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega : 64 - n < 2 ^ 8),
        Nat.mod_eq_of_lt (by omega : 64 - n < 2 ^ 64)]
    rw [hsh, u64_testBit_shr (by omega : 64 - n < 64)]
    dsimp only [bswapWord]
    rw [bswapBytes_testBit (n / 8) (by omega) (enc (.bits n) a) (0 : UInt64) hi]
    by_cases hin : i < n
    · rw [bswap64_testBit (enc (.bits n) a) (by omega : i + (64 - n) < 64)]
      simp only [show i < 8 * (n / 8) by omega, ↓reduceIte]
      have hidx : 8 * (7 - (i + (64 - n)) / 8) + (i + (64 - n)) % 8 =
          8 * (n / 8 - 1 - i / 8) + i % 8 := by omega
      rw [hidx]
    · simp only [show ¬ (i < 8 * (n / 8)) by omega, ↓reduceIte, UInt64.toNat_zero,
        Nat.zero_testBit]
      have hge64 : 64 ≤ i + (64 - n) := by omega
      exact u64_testBit_lt hge64
  · rw [u64_testBit_lt (by omega), u64_testBit_lt (by omega)]

end LeanQbe.T.FastInterp
