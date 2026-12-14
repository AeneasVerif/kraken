module

public import LeanQbe.T.FastInterp.Word
public import LeanQbe.T.FastInterp.WordLemmas
public import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.Logic.FrameCalc.WnfLemmas
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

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
    have ih := popcntAux_toNat_le k (by omega) (x >>> 1)
    wnf_omega

private theorem popcntAux_add_step_pub (k : Nat) (hk : k ≤ 63) (x : UInt64) :
    (popcntAux (k + 1) x).toNat = (popcntAux k x).toNat + (x.toNat / 2 ^ k) % 2 := by
  induction k generalizing x with
  | zero => dsimp only [popcntAux]; wnf_omega
  | succ k' ih =>
    change ((x &&& (1 : UInt64)) + popcntAux (k' + 1) (x >>> 1)).toNat =
      ((x &&& (1 : UInt64)) + popcntAux k' (x >>> 1)).toNat + (x.toNat / 2 ^ (k' + 1)) % 2
    have hl1 := popcntAux_toNat_le (k' + 1) (by omega) (x >>> 1)
    have hl2 := popcntAux_toNat_le k' (by omega) (x >>> 1)
    have hih := ih (by omega) (x >>> 1)
    have hshr1 : (x >>> (1 : UInt64)).toNat = x.toNat / 2 := by wnf_omega
    rw [hshr1, Nat.div_div_eq_div_mul, Nat.mul_comm 2 _, ← Nat.pow_succ] at hih
    change (popcntAux (k' + 1) (x >>> 1)).toNat =
      (popcntAux k' (x >>> 1)).toNat + x.toNat / 2 ^ (k' + 1) % 2 at hih
    wnf_omega

private theorem nat_and_pow2_split (m a b c d : Nat) (hb : b < 2 ^ m) (hd : d < 2 ^ m) :
    (2 ^ m * a + b) &&& (2 ^ m * c + d) = 2 ^ m * (a &&& c) + (b &&& d) := by
  have hbd : b &&& d < 2 ^ m := Nat.lt_of_le_of_lt Nat.and_le_left hb
  rw [Nat.mul_comm (2 ^ m) a, ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt (a := a) hb,
    Nat.mul_comm (2 ^ m) c, ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt (a := c) hd,
    Nat.mul_comm (2 ^ m) (a &&& c), ← Nat.shiftLeft_eq,
    Nat.shiftLeft_add_eq_or_of_lt (a := a &&& c) hbd]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : m ≤ i
  · have hbi : b.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hi))
    have hdi : d.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hd (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, hbi, hdi]
  · simp [hi]

private theorem nat_and_block_step {b k : Nat} (hkb : k ≤ b) (y m : Nat) :
    y &&& (2 ^ b * m + (2 ^ k - 1)) = 2 ^ b * ((y / 2 ^ b) &&& m) + y % 2 ^ k := by
  have hlt : 2 ^ k - 1 < 2 ^ b :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide))
      (Nat.pow_le_pow_right (by decide) hkb)
  conv => lhs; rw [← Nat.div_add_mod y (2 ^ b)]
  rw [nat_and_pow2_split b _ _ _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide))) hlt,
    Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ ⟨2 ^ (b - k), by rw [← Nat.pow_add, Nat.add_sub_cancel' hkb]⟩]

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
    have hdiv : (x / 2) &&& m55 (k + 1) = 4 * ((x / 4 / 2) &&& m55 k) + (x / 2) % 2 := by
      have h := nat_and_block_step (b := 2) (k := 1) (by decide) (x / 2) (m55 k)
      rw [show x / 2 / 4 = x / 4 / 2 by omega] at h; exact h
    have hmod_x : x % 4 ^ (k + 1) = 4 * ((x / 4) % 4 ^ k) + x % 4 := by
      have h1 : (x % (4 * 4 ^ k)) / 4 = (x / 4) % 4 ^ k := by
        rw [Nat.mul_comm 4 _, Nat.mod_mul_left_div_self]
      have h2 : (x % (4 * 4 ^ k)) % 4 = x % 4 := Nat.mod_mod_of_dvd _ ⟨4 ^ k, rfl⟩
      rw [Nat.pow_succ, Nat.mul_comm _ 4, ← h1, ← h2, Nat.div_add_mod]
    rw [hdiv, hmod_x]
    refine ⟨by omega, fun j hj => ?_⟩
    have hsub : 4 * ((x / 4) % 4 ^ k) + x % 4 - (4 * ((x / 4 / 2) &&& m55 k) + (x / 2) % 2) =
        4 * ((x / 4) % 4 ^ k - ((x / 4 / 2) &&& m55 k)) + (x % 4 - (x / 2) % 2) := by omega
    rw [hsub]
    cases j with
    | zero => simp only [Nat.pow_zero, Nat.div_one]; omega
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
    have hs1 : y &&& m33 (k' + 1) = 16 * ((y / 16) &&& m33 k') + y % 4 :=
      nat_and_block_step (b := 4) (k := 2) (by decide) y (m33 k')
    have hs2 : (y / 4) &&& m33 (k' + 1) = 16 * (((y / 16) / 4) &&& m33 k') + (y / 4) % 4 := by
      have h := nat_and_block_step (b := 4) (k := 2) (by decide) (y / 4) (m33 k')
      rw [show y / 4 / 16 = y / 16 / 4 by omega] at h; exact h
    have h0 : y % 4 ≤ 2 := by simpa using hy 0 (by omega)
    have h1 : (y / 4) % 4 ≤ 2 := by simpa using hy 1 (by omega)
    rw [hs1, hs2, show (16 * ((y / 16) &&& m33 k') + y % 4) +
        (16 * ((y / 16 / 4) &&& m33 k') + y / 4 % 4) =
        16 * (((y / 16) &&& m33 k') + ((y / 16 / 4) &&& m33 k')) + (y % 4 + y / 4 % 4) by omega]
    intro j hj
    cases j with
    | zero => simp only [Nat.div_one, Nat.mul_zero, Nat.zero_add, Nat.pow_zero, Nat.pow_one]; omega
    | succ j' =>
      have hy16 : ∀ m < 2 * k', ((y / 16) / 4 ^ m) % 4 ≤ 2 := fun m hm => by
        rw [Nat.div_div_eq_div_mul,
          show 16 * 4 ^ m = 4 ^ (m + 2) by rw [show m + 2 = 2 + m by omega, Nat.pow_add]]
        exact hy (m + 2) (by omega)
      rw [Nat.pow_succ, Nat.mul_comm _ 16, ← Nat.div_div_eq_div_mul,
        Nat.mul_add_div (by decide),
        Nat.div_eq_of_lt (by omega : y % 4 + y / 4 % 4 < 16), Nat.add_zero,
        ih (y / 16) hy16 j' (by omega)]
      congr 1 <;> rw [Nat.div_div_eq_div_mul] <;> congr 1
      · conv => rhs; rw [show 2 * (j' + 1) = 2 + 2 * j' by omega, Nat.pow_add]
      · conv => rhs; rw [show 2 * (j' + 1) + 1 = 2 + (2 * j' + 1) by omega, Nat.pow_add]

private theorem swar_step3 (k z : Nat) (hz : ∀ j < 2 * k, (z / 16 ^ j) % 16 ≤ 4) :
    ((z + z / 16) &&& m0f k) < 256 ^ k ∧
    ∀ j < k, (((z + z / 16) &&& m0f k) / 256 ^ j) % 256 =
      (z / 16 ^ (2 * j)) % 16 + (z / 16 ^ (2 * j + 1)) % 16 := by
  induction k generalizing z with
  | zero => simp [m0f]
  | succ k' ih =>
    have hz0 : z % 16 ≤ 4 := by simpa using hz 0 (by omega)
    have hz1 : (z / 16) % 16 ≤ 4 := by simpa using hz 1 (by omega)
    have hmod16 : (z + z / 16) % 16 = z % 16 + (z / 16) % 16 := by omega
    cases k' with
    | zero =>
      dsimp only [m0f]
      rw [Nat.mul_zero, Nat.zero_add, show (15 : Nat) = 2 ^ 4 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, show (2 : Nat) ^ 4 = 16 by decide, Nat.pow_one, hmod16]
      refine ⟨by omega, fun j hj => ?_⟩
      cases j with
      | zero => simp [Nat.mod_eq_of_lt (by omega : z % 16 + (z / 16) % 16 < 256)]
      | succ _ => omega
    | succ k'' =>
      have hz2 : (z / 256) % 16 ≤ 4 := by
        have := hz 2 (by omega); rwa [show (16 : Nat) ^ 2 = 256 by decide] at this
      have hdiv256 : (z + z / 16) / 256 = z / 256 + z / 256 / 16 := by
        have h16 : z / 16 / 16 = z / 256 := Nat.div_div_eq_div_mul z 16 16
        omega
      have hsplit : (z + z / 16) &&& m0f (k'' + 2) =
          256 * ((z / 256 + z / 256 / 16) &&& m0f (k'' + 1)) + (z % 16 + (z / 16) % 16) := by
        have h := nat_and_block_step (b := 8) (k := 4) (by decide) (z + z / 16) (m0f (k'' + 1))
        rw [show (2 : Nat) ^ 8 = 256 by decide, show (2 : Nat) ^ 4 = 16 by decide,
          hdiv256, hmod16] at h
        exact h
      have hz' : ∀ m < 2 * (k'' + 1), ((z / 256) / 16 ^ m) % 16 ≤ 4 := fun m hm => by
        rw [Nat.div_div_eq_div_mul,
          show 256 * 16 ^ m = 16 ^ (m + 2) by rw [show m + 2 = 2 + m by omega, Nat.pow_add]]
        exact hz (m + 2) (by omega)
      have hih := ih (z / 256) hz'
      rw [hsplit]
      refine ⟨by rw [Nat.pow_succ, Nat.mul_comm _ 256]; omega, fun j hj => ?_⟩
      cases j with
      | zero =>
        simp only [Nat.div_one, Nat.mul_zero, Nat.zero_add, Nat.pow_zero, Nat.pow_one]; omega
      | succ j' =>
        rw [Nat.pow_succ, Nat.mul_comm _ 256, ← Nat.div_div_eq_div_mul,
          Nat.mul_add_div (by decide),
          Nat.div_eq_of_lt (by omega : z % 16 + z / 16 % 16 < 256), Nat.add_zero,
          hih.2 j' (by omega)]
        congr 1 <;> rw [Nat.div_div_eq_div_mul] <;> congr 1
        · conv => rhs; rw [show 2 * (j' + 1) = 2 + 2 * j' by omega, Nat.pow_add]
        · conv => rhs; rw [show 2 * (j' + 1) + 1 = 2 + (2 * j' + 1) by omega, Nat.pow_add]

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
  omega

private theorem byte_decomp_step (m a : Nat) :
    m * a = m * (a % 256) + (m * 256) * (a / 256) := by
  rw [Nat.mul_assoc, ← Nat.mul_add, Nat.mod_add_div]

private theorem swar_step4 (w : Nat) (hw_lt : w < 2 ^ 64)
    (hc : ∀ j < 8, (w / 256 ^ j) % 256 ≤ 8) :
    ((w * (0x0101010101010101 : UInt64).toNat) % 2 ^ 64) / 2 ^ 56 =
      (w % 256) + (w / 256 % 256) + (w / 256 ^ 2 % 256) + (w / 256 ^ 3 % 256) +
      (w / 256 ^ 4 % 256) + (w / 256 ^ 5 % 256) + (w / 256 ^ 6 % 256) +
      (w / 256 ^ 7 % 256) := by
  have hc0 : w % 256 ≤ 8 := by simpa using hc 0 (by decide)
  have hc1 : w / 256 % 256 ≤ 8 := by simpa using hc 1 (by decide)
  have hc2 : w / 65536 % 256 ≤ 8 := hc 2 (by decide)
  have hc3 : w / 16777216 % 256 ≤ 8 := hc 3 (by decide)
  have hc4 : w / 4294967296 % 256 ≤ 8 := hc 4 (by decide)
  have hc5 : w / 1099511627776 % 256 ≤ 8 := hc 5 (by decide)
  have hc6 : w / 281474976710656 % 256 ≤ 8 := hc 6 (by decide)
  have hc7 : w / 72057594037927936 % 256 ≤ 8 := hc 7 (by decide)
  have htop : w / 72057594037927936 % 256 = w / 72057594037927936 :=
    Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hw_lt)
  have hw_eq : w = w % 256 + 256 * (w / 256 % 256) + 65536 * (w / 65536 % 256) +
      16777216 * (w / 16777216 % 256) + 4294967296 * (w / 4294967296 % 256) +
      1099511627776 * (w / 1099511627776 % 256) + 281474976710656 * (w / 281474976710656 % 256) +
      72057594037927936 * (w / 72057594037927936 % 256) := by
    rw [htop]
    have h0 : w = w % 256 + 256 * (w / 256) := (Nat.mod_add_div w 256).symm
    have h1 : 256 * (w / 256) = 256 * (w / 256 % 256) + 65536 * (w / 65536) := by
      simpa only [Nat.div_div_eq_div_mul] using byte_decomp_step 256 (w / 256)
    have h2 : 65536 * (w / 65536) = 65536 * (w / 65536 % 256) + 16777216 * (w / 16777216) := by
      simpa only [Nat.div_div_eq_div_mul] using byte_decomp_step 65536 (w / 65536)
    have h3 : 16777216 * (w / 16777216) =
        16777216 * (w / 16777216 % 256) + 4294967296 * (w / 4294967296) := by
      simpa only [Nat.div_div_eq_div_mul] using byte_decomp_step 16777216 (w / 16777216)
    have h4 : 4294967296 * (w / 4294967296) =
        4294967296 * (w / 4294967296 % 256) + 1099511627776 * (w / 1099511627776) := by
      simpa only [Nat.div_div_eq_div_mul] using byte_decomp_step 4294967296 (w / 4294967296)
    have h5 : 1099511627776 * (w / 1099511627776) =
        1099511627776 * (w / 1099511627776 % 256) + 281474976710656 * (w / 281474976710656) := by
      simpa only [Nat.div_div_eq_div_mul] using byte_decomp_step 1099511627776 (w / 1099511627776)
    have h6 : 281474976710656 * (w / 281474976710656) =
        281474976710656 * (w / 281474976710656 % 256) +
        72057594037927936 * (w / 72057594037927936) := by
      simpa only [Nat.div_div_eq_div_mul] using
        byte_decomp_step 281474976710656 (w / 281474976710656)
    conv => lhs; rw [h0, h1, h2, h3, h4, h5, h6]
    simp only [Nat.add_assoc]
  change ((w * 72340172838076673) % 18446744073709551616) / 72057594037927936 =
    w % 256 + w / 256 % 256 + w / 65536 % 256 + w / 16777216 % 256 +
    w / 4294967296 % 256 + w / 1099511627776 % 256 + w / 281474976710656 % 256 +
    w / 72057594037927936 % 256
  generalize w % 256 = c0 at hc0 hw_eq ⊢
  generalize w / 256 % 256 = c1 at hc1 hw_eq ⊢
  generalize w / 65536 % 256 = c2 at hc2 hw_eq ⊢
  generalize w / 16777216 % 256 = c3 at hc3 hw_eq ⊢
  generalize w / 4294967296 % 256 = c4 at hc4 hw_eq ⊢
  generalize w / 1099511627776 % 256 = c5 at hc5 hw_eq ⊢
  generalize w / 281474976710656 % 256 = c6 at hc6 hw_eq ⊢
  generalize w / 72057594037927936 % 256 = c7 at hc7 hw_eq ⊢
  rw [hw_eq, swar_step4_alg c0 c1 c2 c3 c4 c5 c6 c7, Nat.add_mul_mod_self_left]
  clear hc hw_eq htop hw_lt
  have hS_lt : c0 + 256 * (c0 + c1) + 65536 * (c0 + c1 + c2) + 16777216 * (c0 + c1 + c2 + c3) +
      4294967296 * (c0 + c1 + c2 + c3 + c4) +
      1099511627776 * (c0 + c1 + c2 + c3 + c4 + c5) +
      281474976710656 * (c0 + c1 + c2 + c3 + c4 + c5 + c6) < 72057594037927936 := by
    refine Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add hc0 (Nat.mul_le_mul_left _ (by omega : c0 + c1 ≤ 16)))
        (Nat.mul_le_mul_left _ (by omega : c0 + c1 + c2 ≤ 24)))
      (Nat.mul_le_mul_left _ (by omega : c0 + c1 + c2 + c3 ≤ 32)))
      (Nat.mul_le_mul_left _ (by omega : c0 + c1 + c2 + c3 + c4 ≤ 40)))
      (Nat.mul_le_mul_left _ (by omega : c0 + c1 + c2 + c3 + c4 + c5 ≤ 48)))
      (Nat.mul_le_mul_left _ (by omega : c0 + c1 + c2 + c3 + c4 + c5 + c6 ≤ 56))) (by decide)
  have hlt64 : c0 + 256 * (c0 + c1) + 65536 * (c0 + c1 + c2) + 16777216 * (c0 + c1 + c2 + c3) +
      4294967296 * (c0 + c1 + c2 + c3 + c4) +
      1099511627776 * (c0 + c1 + c2 + c3 + c4 + c5) +
      281474976710656 * (c0 + c1 + c2 + c3 + c4 + c5 + c6) +
      72057594037927936 * (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) < 18446744073709551616 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hS_lt
      (Nat.mul_le_mul_left _ (by omega : c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 ≤ 64))) (by decide)
  rw [Nat.mod_eq_of_lt hlt64, Nat.add_comm, Nat.mul_add_div (by decide),
    Nat.div_eq_of_lt hS_lt, Nat.add_zero]

private theorem popcntAux_split (a b : Nat) (hab : a + b ≤ 64) (x : UInt64) :
    (popcntAux (a + b) x).toNat =
      (popcntAux a x).toNat + (popcntAux b (x >>> UInt64.ofNat a)).toNat := by
  induction b with
  | zero => simp [popcntAux]
  | succ b' ih =>
    have hshr : (x >>> UInt64.ofNat a).toNat = x.toNat / 2 ^ a := by
      rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a < 64),
        Nat.shiftRight_eq_div_pow]
    rw [show a + (b' + 1) = (a + b') + 1 by omega,
      popcntAux_add_step_pub (a + b') (by omega), popcntAux_add_step_pub b' (by omega),
      ih (by omega), hshr, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    omega

private theorem popcntAux_8_toNat (y : UInt64) : (popcntAux 8 y).toNat =
    (y.toNat % 2) + ((y.toNat / 2) % 2) + ((y.toNat / 4) % 2) + ((y.toNat / 8) % 2) +
    ((y.toNat / 16) % 2) + ((y.toNat / 32) % 2) + ((y.toNat / 64) % 2) +
    ((y.toNat / 128) % 2) := by
  have h0 := popcntAux_add_step_pub 0 (by decide) y
  have h1 := popcntAux_add_step_pub 1 (by decide) y
  have h2 := popcntAux_add_step_pub 2 (by decide) y
  have h3 := popcntAux_add_step_pub 3 (by decide) y
  have h4 := popcntAux_add_step_pub 4 (by decide) y
  have h5 := popcntAux_add_step_pub 5 (by decide) y
  have h6 := popcntAux_add_step_pub 6 (by decide) y
  have h7 := popcntAux_add_step_pub 7 (by decide) y
  have hz : (popcntAux 0 y).toNat = 0 := rfl
  rw [h7, h6, h5, h4, h3, h2, h1, h0, hz, Nat.zero_add]
  simp only [Nat.pow_zero, Nat.div_one, Nat.pow_one]

private theorem popcntAux_64_toNat_bytes (x : UInt64) : (popcntAux 64 x).toNat =
    (popcntAux 8 x).toNat + (popcntAux 8 (x >>> 8)).toNat +
    (popcntAux 8 (x >>> 16)).toNat + (popcntAux 8 (x >>> 24)).toNat +
    (popcntAux 8 (x >>> 32)).toNat + (popcntAux 8 (x >>> 40)).toNat +
    (popcntAux 8 (x >>> 48)).toNat + (popcntAux 8 (x >>> 56)).toNat := by
  have hsh : ∀ (a b : Nat), a + b < 64 →
      (x >>> UInt64.ofNat a) >>> UInt64.ofNat b = x >>> UInt64.ofNat (a + b) := fun a b hab => by
    apply UInt64.toNat.inj
    rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftRight, UInt64.toNat_shiftRight,
      UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a + b < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a < 64), Nat.mod_eq_of_lt (by omega : b < 64),
      Nat.mod_eq_of_lt hab, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have hstep : ∀ (a b : Nat), a + 8 < 64 → 8 + b ≤ 64 →
      (popcntAux (8 + b) (x >>> UInt64.ofNat a)).toNat =
      (popcntAux 8 (x >>> UInt64.ofNat a)).toNat +
      (popcntAux b (x >>> UInt64.ofNat (a + 8))).toNat := fun a b ha hb => by
    rw [popcntAux_split 8 b hb, hsh a 8 ha]
  have p1 := popcntAux_split 8 56 (by decide) x
  have p2 := hstep 8 48 (by decide) (by decide)
  have p3 := hstep 16 40 (by decide) (by decide)
  have p4 := hstep 24 32 (by decide) (by decide)
  have p5 := hstep 32 24 (by decide) (by decide)
  have p6 := hstep 40 16 (by decide) (by decide)
  have p7 := hstep 48 8 (by decide) (by decide)
  change (popcntAux 64 x).toNat = _ + (popcntAux 56 (x >>> 8)).toNat at p1
  change (popcntAux 56 (x >>> 8)).toNat = _ + (popcntAux 48 (x >>> 16)).toNat at p2
  change (popcntAux 48 (x >>> 16)).toNat = _ + (popcntAux 40 (x >>> 24)).toNat at p3
  change (popcntAux 40 (x >>> 24)).toNat = _ + (popcntAux 32 (x >>> 32)).toNat at p4
  change (popcntAux 32 (x >>> 32)).toNat = _ + (popcntAux 24 (x >>> 40)).toNat at p5
  change (popcntAux 24 (x >>> 40)).toNat = _ + (popcntAux 16 (x >>> 48)).toNat at p6
  change (popcntAux 16 (x >>> 48)).toNat = _ + (popcntAux 8 (x >>> 56)).toNat at p7
  rw [p1, p2, p3, p4, p5, p6, p7]; ac_rfl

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
  rw [Nat.mod_eq_of_lt (x.toNat_lt_size : x.toNat < 4 ^ 32)] at hs1
  have hy_eq : x1.toNat = x.toNat - ((x.toNat / 2) &&& m55 32) := by
    have h1 : ((x >>> 1) &&& (0x5555555555555555 : UInt64)).toNat = (x.toNat / 2) &&& m55 32 := by
      rw [UInt64.toNat_and, hm55, UInt64.toNat_shiftRight,
        show (1 : UInt64).toNat % 64 = 1 by decide, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    dsimp only [x1]
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h1]; exact hs1.1), h1]
  have hy_bound : ∀ j < 32, (x1.toNat / 4 ^ j) % 4 ≤ 2 := fun j hj => by
    rw [hy_eq, hs1.2 j hj]; omega
  have hs2 := swar_step2 16 _ hy_bound
  have hx2_le : (x1.toNat &&& m33 16) + ((x1.toNat / 4) &&& m33 16) ≤ 7378697629483820646 := by
    have h33 : m33 16 = 3689348814741910323 := hm33
    have ha := Nat.and_le_right (n := x1.toNat) (m := m33 16)
    have hb := Nat.and_le_right (n := x1.toNat / 4) (m := m33 16)
    omega
  have hx2_eq : x2.toNat = (x1.toNat &&& m33 16) + ((x1.toNat / 4) &&& m33 16) := by
    have hshr2 : (x1 >>> (2 : UInt64)).toNat = x1.toNat / 4 := by
      rw [UInt64.toNat_shiftRight, show (2 : UInt64).toNat % 64 = 2 by decide,
        Nat.shiftRight_eq_div_pow]
    dsimp only [x2]
    rw [UInt64.toNat_add, UInt64.toNat_and, UInt64.toNat_and, ← hm33, hshr2,
      Nat.mod_eq_of_lt (by omega)]
  have hz_bound : ∀ j < 16, (x2.toNat / 16 ^ j) % 16 ≤ 4 := fun j hj => by
    rw [hx2_eq, hs2 j hj]
    have a := hy_bound (2 * j) (by omega); have b := hy_bound (2 * j + 1) (by omega); omega
  have hs3 := swar_step3 8 _ hz_bound
  have hx3_eq : x3.toNat = (x2.toNat + x2.toNat / 16) &&& m0f 8 := by
    have hshr4 : (x2 >>> (4 : UInt64)).toNat = x2.toNat / 16 := by
      rw [UInt64.toNat_shiftRight, show (4 : UInt64).toNat % 64 = 4 by decide,
        Nat.shiftRight_eq_div_pow]
    dsimp only [x3]
    rw [UInt64.toNat_and, UInt64.toNat_add, hshr4, Nat.mod_eq_of_lt (by omega), ← hm0f]
  have hw_bound : ∀ j < 8, (x3.toNat / 256 ^ j) % 256 ≤ 8 := fun j hj => by
    rw [hx3_eq, hs3.2 j hj]
    have a := hz_bound (2 * j) (by omega); have b := hz_bound (2 * j + 1) (by omega); omega
  rw [swar_step4 _ x3.toNat_lt_size hw_bound]
  have hbyte : ∀ j < 8, (x3.toNat / 256 ^ j) % 256 =
      (popcntAux 8 (x >>> UInt64.ofNat (8 * j))).toNat := fun j hj => by
    rw [hx3_eq, hs3.2 j hj, hx2_eq, hs2 (2 * j) (by omega), hs2 (2 * j + 1) (by omega),
      show 2 * (2 * j) = 4 * j by omega, show 2 * (2 * j + 1) = 4 * j + 2 by omega,
      hy_eq, hs1.2 (4 * j) (by omega), hs1.2 (4 * j + 1) (by omega),
      hs1.2 (4 * j + 2) (by omega), hs1.2 (4 * j + 3) (by omega), popcntAux_8_toNat,
      UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega : 8 * j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * j < 64),
      Nat.shiftRight_eq_div_pow]
    simp only [Nat.div_div_eq_div_mul]
    have h40 : (4 : Nat) ^ (4 * j) = 2 ^ (8 * j) := by
      rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul, show 2 * (4 * j) = 8 * j by omega]
    have h41 : (4 : Nat) ^ (4 * j + 1) = 2 ^ (8 * j) * 4 := by rw [Nat.pow_add, h40]
    have h42 : (4 : Nat) ^ (4 * j + 2) = 2 ^ (8 * j) * 16 := by rw [Nat.pow_add, h40]
    have h43 : (4 : Nat) ^ (4 * j + 3) = 2 ^ (8 * j) * 64 := by rw [Nat.pow_add, h40]
    rw [h40, h41, h42, h43]
    simp only [Nat.mul_assoc,
      show (4 : Nat) * 2 = 8 by decide, show (16 : Nat) * 2 = 32 by decide,
      show (64 : Nat) * 2 = 128 by decide]
    ac_rfl
  have hb0 := hbyte 0 (by decide); have hb1 := hbyte 1 (by decide)
  have hb2 := hbyte 2 (by decide); have hb3 := hbyte 3 (by decide)
  have hb4 := hbyte 4 (by decide); have hb5 := hbyte 5 (by decide)
  have hb6 := hbyte 6 (by decide); have hb7 := hbyte 7 (by decide)
  simp only [Nat.pow_zero, Nat.div_one, Nat.pow_one] at hb0 hb1
  rw [show x >>> UInt64.ofNat (8 * 0) = x from by simp] at hb0
  rw [popcntAux_64_toNat_bytes x, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  rfl

private theorem popcntAux_pad_zero {n : Nat} (hn : n ≤ 64) {x : UInt64} (hx : x.toNat < 2 ^ n) :
    ∀ k, n ≤ k → k ≤ 64 → (popcntAux k x).toNat = (popcntAux n x).toNat
  | k, hnk, hk64 => by
    induction k with
    | zero => rw [show n = 0 by omega]
    | succ k' ih =>
      by_cases heq : n = k' + 1
      · subst heq; rfl
      · rw [popcntAux_add_step_pub k' (by omega), ih (by omega) (by omega),
          Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.zero_mod, Nat.add_zero]

theorem popcnt64_eq_popcntAux {n : Nat} (_hn0 : 0 < n) (hn : n ≤ 64) (a : BitVec n) :
    popcnt64 (enc (.bits n) a) = popcntAux n (enc (.bits n) a) &&& mask64 n := by
  have hx_lt : (enc (.bits n) a).toNat < 2 ^ n := by rw [enc_bits_toNat hn]; exact a.isLt
  have hpop_lt : (popcntAux n (enc (.bits n) a)).toNat < 2 ^ n :=
    Nat.lt_of_le_of_lt (popcntAux_toNat_le n hn _) Nat.lt_two_pow_self
  rw [and_mask64_eq_of_lt hn hpop_lt]
  apply UInt64.toNat.inj
  have h64 := popcntAux_64_eq_sum_bytes (enc (.bits n) a)
  dsimp only at h64
  have hpop : (popcnt64 (enc (.bits n) a)).toNat = (popcntAux 64 (enc (.bits n) a)).toNat := by
    rw [h64]; dsimp only [popcnt64]
    rw [UInt64.toNat_shiftRight, UInt64.toNat_mul, show (56 : UInt64).toNat % 64 = 56 by decide,
      Nat.shiftRight_eq_div_pow]
  rw [hpop, popcntAux_pad_zero hn hx_lt 64 hn (Nat.le_refl 64)]

/-! ### `bswap64` Equivalence -/

private theorem byte_term_shl (x m s : UInt64) (lo b i : Nat) (hi : i < 64)
    (hs : s.toNat < 64) (hlo : lo + 8 ≤ 64) (hb : lo + s.toNat = 8 * b)
    (hm : m.toBitVec = BitVec.ofNat 64 ((2 ^ 8 - 1) <<< lo)) :
    ((x &&& m) <<< s).toBitVec.getLsbD i =
      (decide (i / 8 = b) && x.toBitVec.getLsbD (i - s.toNat)) := by
  have hs64 : (s.toBitVec % (64 : BitVec 64)).toNat = s.toNat := by wnf_omega
  rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft, hs64,
    UInt64.toBitVec_and, BitVec.getLsbD_and,
    LeanQbe.T.C0Grind.bv_getLsbD_lit_range hm (decide_eq_true hlo)]
  by_cases h1 : i < s.toNat
  · simp [hi, h1, show i / 8 ≠ b by omega]
  · simp only [hi, h1, decide_false, Bool.not_false, Bool.true_and, decide_true]
    rw [show decide (lo ≤ i - s.toNat ∧ i - s.toNat < lo + 8) = decide (i / 8 = b) from
      decide_eq_decide.mpr (by omega), Bool.and_comm]

private theorem byte_term_shr (x m s : UInt64) (lo b i : Nat)
    (hs : s.toNat < 64) (hlo : lo + 8 ≤ 64) (hb : 8 * b + s.toNat = lo)
    (hm : m.toBitVec = BitVec.ofNat 64 ((2 ^ 8 - 1) <<< lo)) :
    ((x &&& m) >>> s).toBitVec.getLsbD i =
      (decide (i / 8 = b) && x.toBitVec.getLsbD (i + s.toNat)) := by
  have hs64 : (s.toBitVec % (64 : BitVec 64)).toNat = s.toNat := by wnf_omega
  rw [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, hs64,
    UInt64.toBitVec_and, BitVec.getLsbD_and,
    LeanQbe.T.C0Grind.bv_getLsbD_lit_range hm (decide_eq_true hlo), Nat.add_comm s.toNat i,
    show decide (lo ≤ i + s.toNat ∧ i + s.toNat < lo + 8) = decide (i / 8 = b) from
      decide_eq_decide.mpr (by omega), Bool.and_comm]

private theorem bswap64_getLsbD (x : UInt64) {i : Nat} (hi : i < 64) :
    (bswap64 x).toBitVec.getLsbD i = x.toBitVec.getLsbD (8 * (7 - i / 8) + i % 8) := by
  unfold bswap64
  simp only [UInt64.toBitVec_or, BitVec.getLsbD_or]
  rw [byte_term_shl x 0x00000000000000ff 56 0 7 i hi (by decide) (by decide) (by decide) rfl,
    byte_term_shl x 0x000000000000ff00 40 8 6 i hi (by decide) (by decide) (by decide) rfl,
    byte_term_shl x 0x0000000000ff0000 24 16 5 i hi (by decide) (by decide) (by decide) rfl,
    byte_term_shl x 0x00000000ff000000 8 24 4 i hi (by decide) (by decide) (by decide) rfl,
    byte_term_shr x 0x000000ff00000000 8 32 3 i (by decide) (by decide) (by decide) rfl,
    byte_term_shr x 0x0000ff0000000000 24 40 2 i (by decide) (by decide) (by decide) rfl,
    byte_term_shr x 0x00ff000000000000 40 48 1 i (by decide) (by decide) (by decide) rfl,
    byte_term_shr x 0xff00000000000000 56 56 0 i (by decide) (by decide) (by decide) rfl]
  have hq : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨
      i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 := by omega
  rcases hq with h | h | h | h | h | h | h | h <;>
    (simp only [h, decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.or_false,
       Bool.false_or, Nat.reduceEqDiff, Nat.succ_ne_self];
     congr 1; change _ = _; simp only [show (56 : UInt64).toNat = 56 from rfl,
       show (40 : UInt64).toNat = 40 from rfl, show (24 : UInt64).toNat = 24 from rfl,
       show (8 : UInt64).toNat = 8 from rfl]; omega)

private theorem bswapBytes_getLsbD :
    ∀ (k : Nat), k ≤ 8 → ∀ (x acc : UInt64) {i : Nat}, i < 64 →
      (bswapBytes k x acc).toBitVec.getLsbD i =
        if i < 8 * k then x.toBitVec.getLsbD (8 * (k - 1 - i / 8) + i % 8)
        else acc.toBitVec.getLsbD (i - 8 * k)
  | 0, _, _, acc, i, _ => by simp [bswapBytes]
  | k + 1, hk, x, acc, i, hi => by
    dsimp only [bswapBytes]
    rw [bswapBytes_getLsbD k (by omega) (x >>> 8) ((acc <<< 8) ||| (x &&& 0xFF)) hi]
    by_cases hlt : i < 8 * k
    · have hlt1 : i < 8 * (k + 1) := by omega
      simp only [hlt, hlt1, ↓reduceIte]
      rw [show 8 * (k + 1 - 1 - i / 8) + i % 8 = 8 + (8 * (k - 1 - i / 8) + i % 8) by omega]
      wnf_bv
    · by_cases hlt1 : i < 8 * (k + 1)
      · simp only [hlt, hlt1, ↓reduceIte]
        rw [show 8 * (k + 1 - 1 - i / 8) + i % 8 = i - 8 * k by omega]; wnf_bv
      · simp only [hlt, hlt1, ↓reduceIte]
        have hsh : (acc <<< (8 : UInt64)).toBitVec = acc.toBitVec <<< (8 : Nat) := by wnf_bv
        rw [UInt64.toBitVec_or, BitVec.getLsbD_or, hsh, BitVec.getLsbD_shiftLeft,
          UInt64.toBitVec_and, BitVec.getLsbD_and,
          LeanQbe.T.C0Grind.bv_getLsbD_lit_low (w := 64) (len := 8) (x := (0xFF : UInt64).toBitVec)
            rfl (by decide),
          show i - 8 * (k + 1) = i - 8 * k - 8 by omega]
        simp [show i - 8 * k < 64 by omega, show ¬ (i - 8 * k < 8) by omega]

theorem bswap64_shr_eq_bswapWord {n : Nat} (hnb : 0 < 8 * (n / 8)) (hn : n ≤ 64)
    (a : BitVec n) :
    bswap64 (enc (.bits n) a) >>> (UInt8.ofNat (64 - 8 * (n / 8))).toUInt64 =
      bswapWord n (enc (.bits n) a) := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hsh : ((UInt8.ofNat (64 - 8 * (n / 8))).toUInt64.toBitVec % (64 : BitVec 64)).toNat =
      64 - 8 * (n / 8) := by wnf_omega
  rw [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, hsh]
  dsimp only [bswapWord]
  rw [bswapBytes_getLsbD (n / 8) (by omega) (enc (.bits n) a) 0 hi]
  by_cases hin : i < 8 * (n / 8)
  · rw [bswap64_getLsbD (enc (.bits n) a) (by omega), ite_eq_left hin]
    congr 1; omega
  · rw [ite_eq_right hin, BitVec.getLsbD_of_ge _ _ (by omega), UInt64.toBitVec_zero,
      BitVec.getLsbD_zero]

end LeanQbe.T.FastInterp
