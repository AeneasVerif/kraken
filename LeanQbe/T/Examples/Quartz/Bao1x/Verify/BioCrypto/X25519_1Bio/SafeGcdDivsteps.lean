/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.Common
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.StepEngine

/-!
# SafeGCD Core Subroutines `divsteps_n` & `sg_mac_u` (`X25519_1Bio.SafeGcdDivsteps`)

Kernel-verified machine-code specifications over `BioIsa.stepCore` (ZERO `Kraken` types in any
public signature) for:
- `divsteps_n` (`0x0dbc`): 0-mis32 algebraic `m = -delta - 1/2` `divstep2` transition matrix
  for any `1 ≤ n ≤ 30`, matching `Curve25519Math.divstep2Iter` with `|u|+|v|, |q|+|r| ≤ 2^n`.
- `sg_mac_u` (`0x0e20`) & `sg_mac_tail` (`0x0e34`): shared signed-by-unsigned/signed MAC step.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

/-! ## Private BitVec & Algebraic `divstep2` Lemmas -/

private theorem addr_add_toNat {a : BitVec 32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem bv32_sub_one_eq_ofNat {n : Nat} (h1 : 0 < n) (h2 : n < 2 ^ 32) :
    BitVec.ofNat 32 n + 0xffffffff#32 = BitVec.ofNat 32 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, show (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 32)]
  have hsum : n + (2 ^ 32 - 1) = (n - 1) + 2 ^ 32 := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem bv32_ofNat_bne_zero {n : Nat} (h1 : 0 < n) (h2 : n < 2 ^ 32) :
    (BitVec.ofNat 32 n != 0#32) = true := by
  simp only [bne_iff_ne, ne_eq]
  intro heq
  have := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at this; omega

private theorem ite_bv1_toNat (c : Bool) :
    (if c then (1#32 : BitVec 32) else 0#32).toNat = if c then 1 else 0 := by
  cases c <;> rfl

private theorem i64_0_w32 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
private theorem i64_1_w32 : (1 : Int64).toBitVec.setWidth 32 = 1#32 := rfl
private theorem i64_4_w32 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
private theorem i64_m1_w32 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := rfl
private theorem i64_1_nat : (1 : Int64).toBitVec.toNat = 1 := rfl
private theorem i64_31_nat : (31 : Int64).toBitVec.toNat = 31 := rfl
private theorem v4_get0 {α : Type} (a b c d : α) : (Vec4.mk a b c d).get 0 = a := rfl

private theorem bv32_srai31 (x : BitVec 32) :
    x.sshiftRight 31 = if x.toInt < 0 then 0xffffffff#32 else 0#32 := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  have hlo := x.le_toInt; have hhi := x.toInt_lt
  split
  · rw [show (0xffffffff#32 : BitVec 32).toInt = -1 from rfl]; omega
  · rw [show (0#32 : BitVec 32).toInt = 0 from rfl]; omega

private theorem bv32_godd_mask (g : BitVec 32) :
    (g <<< 31).sshiftRight 31 = if g.toNat % 2 = 1 then 0xffffffff#32 else 0#32 := by
  rw [bv32_srai31]
  have hg := g.isLt
  have hsh : (g <<< 31).toNat = (g.toNat % 2) * 2 ^ 31 := by
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hlt : ((g <<< 31).toInt < 0) ↔ g.toNat % 2 = 1 := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  by_cases h1 : g.toNat % 2 = 1
  · simp only [hlt.mpr h1, h1, ↓reduceIte]
  · simp only [show ¬((g <<< 31).toInt < 0) from fun h => h1 (hlt.mp h), h1, ↓reduceIte]

private theorem bv32_xor_all1 (x : BitVec 32) : (x ^^^ 0xffffffff#32).toInt = -x.toInt - 1 := by
  have h1 : x ^^^ 0xffffffff#32 = ~~~x := by
    change x ^^^ BitVec.allOnes 32 = ~~~x; exact BitVec.xor_allOnes
  rw [h1, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, BitVec.toNat_not]
  have hx := x.isLt; split <;> split <;> omega

private theorem bv32_and_all1 (x : BitVec 32) : x &&& 0xffffffff#32 = x := by grind
private theorem bv32_xor_cancel (a b : BitVec 32) : a ^^^ (a ^^^ b) = b := by grind
private theorem bv32_add_neg (a b : BitVec 32) : a + -b = a - b := by grind

private theorem bv32_sub_all1 (x : BitVec 32) : x - 0xffffffff#32 = x + 1#32 := by grind

private theorem bv32_toInt_add_of_bounds {a b : BitVec 32}
    (hlo : -2 ^ 31 ≤ a.toInt + b.toInt) (hhi : a.toInt + b.toInt < 2 ^ 31) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [BitVec.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]

private theorem bv32_toInt_sub_of_bounds {a b : BitVec 32}
    (hlo : -2 ^ 31 ≤ a.toInt - b.toInt) (hhi : a.toInt - b.toInt < 2 ^ 31) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [BitVec.toInt_sub, Int.bmod_eq_of_le (by omega) (by omega)]

private theorem bv32_toInt_shl1_of_bounds {a : BitVec 32}
    (hlo : -2 ^ 30 ≤ a.toInt) (hhi : a.toInt < 2 ^ 30) :
    (a <<< 1).toInt = 2 * a.toInt := by
  have h : a <<< 1 = a + a := by grind
  rw [h, bv32_toInt_add_of_bounds (by omega) (by omega)]; omega

private theorem bv32_toInt_srai1_of_even (x : BitVec 32) :
    (x.sshiftRight 1).toInt = x.toInt / 2 := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; omega

private theorem bv32_toNat_mod_two_pow_eq (x : BitVec 32) (f : Int) (k : Nat) (hk : k ≤ 32)
    (h : (x.toNat : Int) % (2 ^ k : Int) = f % (2 ^ k : Int)) :
    x.toInt % (2 ^ k : Int) = f % (2 ^ k : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  split
  · exact h
  · have hdiv : (2 ^ k : Int) ∣ (2 ^ 32 : Int) := by
      have hk' : (2 ^ 32 : Int) = 2 ^ k * 2 ^ (32 - k) := by
        rw [← Int.pow_add]; congr 1; omega
      exact ⟨2 ^ (32 - k), hk'⟩
    rcases hdiv with ⟨c, hc⟩
    have : ((x.toNat : Int) - ((2 ^ 32 : Nat) : Int)) % (2 ^ k : Int) =
      (x.toNat : Int) % (2 ^ k : Int) := by
      have hneg : (x.toNat : Int) - ((2 ^ 32 : Nat) : Int) =
        (x.toNat : Int) + (2 ^ k : Int) * (-c) := by
        rw [show ((2 ^ 32 : Nat) : Int) = (2 ^ 32 : Int) from rfl, hc, Int.mul_neg]; omega
      rw [hneg]; exact Int.add_mul_emod_self_left _ _ _
    rw [this]; exact h

private theorem mod_two_pow_mono {a b : Int} {k1 k2 : Nat} (hle : k1 ≤ k2)
    (h : a % (2 ^ k2 : Int) = b % (2 ^ k2 : Int)) :
    a % (2 ^ k1 : Int) = b % (2 ^ k1 : Int) := by
  have hpow : (2 ^ k2 : Int) = 2 ^ k1 * 2 ^ (k2 - k1) := by
    rw [← Int.pow_add]; congr 1; omega
  have h1 := Int.emod_emod_of_dvd a (⟨2 ^ (k2 - k1), hpow⟩ : (2 ^ k1 : Int) ∣ 2 ^ k2)
  have h2 := Int.emod_emod_of_dvd b (⟨2 ^ (k2 - k1), hpow⟩ : (2 ^ k1 : Int) ∣ 2 ^ k2)
  rw [← h1, h, h2]

private theorem bv32_half_mod (k : Nat) (hk : 1 ≤ k) (hk32 : k ≤ 32)
    (s : BitVec 32) (S : Int)
    (hmod : (s.toNat : Int) % (2 ^ k : Int) = S % (2 ^ k : Int)) (hSev : S % 2 = 0) :
    ((s.sshiftRight 1).toNat : Int) % (2 ^ (k - 1) : Int) = (S / 2) % (2 ^ (k - 1) : Int) := by
  have hpow2 : (2 ^ k : Int) = 2 * 2 ^ (k - 1) := by
    rw [show k = 1 + (k - 1) by omega, Int.pow_add]; simp
  have hsInt := bv32_toNat_mod_two_pow_eq s S k hk32 hmod
  have hsr : (s.sshiftRight 1).toInt = s.toInt / 2 := bv32_toInt_srai1_of_even s
  have hsrMod : (s.sshiftRight 1).toInt % (2 ^ (k - 1) : Int) = (S / 2) % (2 ^ (k - 1) : Int) := by
    rw [hsr]
    have hsubMod0 : (s.toInt - S) % (2 ^ k : Int) = 0 := by
      rw [Int.sub_emod, hsInt, Int.sub_self, Int.zero_emod]
    have hdvd : (2 ^ k : Int) ∣ (s.toInt - S) := Int.dvd_of_emod_eq_zero hsubMod0
    rcases hdvd with ⟨c, hc⟩
    have hdiv2 : s.toInt = S + 2 * ((2 ^ (k - 1) : Int) * c) := by
      rw [hpow2, Int.mul_assoc] at hc; omega
    have : s.toInt / 2 = S / 2 + (2 ^ (k - 1) : Int) * c := by omega
    rw [this, Int.add_mul_emod_self_left]
  have hdiv32 : (2 ^ (k - 1) : Int) ∣ (2 ^ 32 : Int) := by
    refine ⟨2 ^ (32 - (k - 1)), ?_⟩; rw [← Int.pow_add]; congr 1; omega
  rcases hdiv32 with ⟨c, hc⟩
  rw [BitVec.toInt_eq_toNat_cond] at hsrMod
  split at hsrMod
  · exact hsrMod
  · have : (((s.sshiftRight 1).toNat : Int) - ((2 ^ 32 : Nat) : Int)) % (2 ^ (k - 1) : Int) =
        ((s.sshiftRight 1).toNat : Int) % (2 ^ (k - 1) : Int) := by
      have hneg : ((s.sshiftRight 1).toNat : Int) - ((2 ^ 32 : Nat) : Int) =
          ((s.sshiftRight 1).toNat : Int) + (2 ^ (k - 1) : Int) * (-c) := by
        rw [show ((2 ^ 32 : Nat) : Int) = (2 ^ 32 : Int) from rfl, hc, Int.mul_neg]; omega
      rw [hneg]; exact Int.add_mul_emod_self_left _ _ _
    rw [← this]; exact hsrMod

private theorem bv32_add_mod (k : Nat) (hk32 : k ≤ 32)
    (a b : BitVec 32) (A B : Int)
    (ha : (a.toNat : Int) % (2 ^ k : Int) = A % (2 ^ k : Int))
    (hb : (b.toNat : Int) % (2 ^ k : Int) = B % (2 ^ k : Int)) :
    ((a + b).toNat : Int) % (2 ^ k : Int) = (A + B) % (2 ^ k : Int) := by
  have hdiv32 : (2 ^ k : Int) ∣ (2 ^ 32 : Int) := by
    refine ⟨2 ^ (32 - k), ?_⟩; rw [← Int.pow_add]; congr 1; omega
  rcases hdiv32 with ⟨c, hc⟩
  have h1 : ((a + b).toNat : Int) % (2 ^ k : Int) =
    ((a.toNat : Int) + (b.toNat : Int)) % (2 ^ k : Int) := by
    rw [BitVec.toNat_add, Int.natCast_emod]
    have := Int.emod_emod_of_dvd ((a.toNat + b.toNat : Nat) : Int)
      (⟨c, by simpa using hc⟩ : (2 ^ k : Int) ∣ (2 ^ 32 : Int))
    simpa [Int.natCast_add] using this
  rw [h1, Int.add_emod, ha, hb, ← Int.add_emod]

private theorem bv32_sub_mod (k : Nat) (hk32 : k ≤ 32)
    (a b : BitVec 32) (A B : Int)
    (ha : (a.toNat : Int) % (2 ^ k : Int) = A % (2 ^ k : Int))
    (hb : (b.toNat : Int) % (2 ^ k : Int) = B % (2 ^ k : Int)) :
    ((a + ((b ^^^ 0xffffffff#32) - 0xffffffff#32)).toNat : Int) % (2 ^ k : Int) =
      (A - B) % (2 ^ k : Int) := by
  have hnegB : (b ^^^ 0xffffffff#32) - 0xffffffff#32 = -b := by
    apply BitVec.eq_of_toInt_eq
    rw [bv32_sub_all1, BitVec.toInt_add, bv32_xor_all1, show (1#32 : BitVec 32).toInt = 1 from rfl]
    rw [BitVec.toInt_neg]; congr 1; omega
  rw [hnegB]
  have hdiv32 : (2 ^ k : Int) ∣ (2 ^ 32 : Int) := by
    refine ⟨2 ^ (32 - k), ?_⟩; rw [← Int.pow_add]; congr 1; omega
  rcases hdiv32 with ⟨c, hc⟩
  have h1 : ((a + -b).toNat : Int) % (2 ^ k : Int) =
    ((a.toNat : Int) - (b.toNat : Int)) % (2 ^ k : Int) := by
    rw [bv32_add_neg, BitVec.toNat_sub]
    have hbLt := b.isLt; have haLt := a.isLt
    have hcast : (((2 ^ 32 - b.toNat + a.toNat) % 2 ^ 32 : Nat) : Int) % (2 ^ k : Int) =
        (((2 ^ 32 - b.toNat + a.toNat : Nat) : Int)) % (2 ^ k : Int) := by
      rw [Int.natCast_emod]
      exact Int.emod_emod_of_dvd ((2 ^ 32 - b.toNat + a.toNat : Nat) : Int)
        (⟨c, by simpa using hc⟩ : (2 ^ k : Int) ∣ (2 ^ 32 : Int))
    rw [hcast]
    have heq : ((2 ^ 32 - b.toNat + a.toNat : Nat) : Int) =
      ((a.toNat : Int) - (b.toNat : Int)) + (2 ^ k : Int) * c := by
      omega
    rw [heq]; exact Int.add_mul_emod_self_left _ _ _
  rw [h1, Int.sub_emod, ha, hb, ← Int.sub_emod]

private theorem natAbs_two_mul (a : Int) : (2 * a).natAbs = 2 * a.natAbs := by omega
private theorem natAbs_add_le (a b : Int) : (a + b).natAbs ≤ a.natAbs + b.natAbs := by omega
private theorem natAbs_sub_le (a b : Int) : (a - b).natAbs ≤ a.natAbs + b.natAbs := by omega

private theorem natAbs_sum_bounds {a b : Int} {j : Nat}
    (h : a.natAbs + b.natAbs ≤ 2 ^ j) (hj : j ≤ 29) :
    -2 ^ 29 ≤ a ∧ a ≤ 2 ^ 29 ∧ -2 ^ 29 ≤ b ∧ b ≤ 2 ^ 29 := by
  have : 2 ^ j ≤ 2 ^ 29 := Nat.pow_le_pow_right (by decide) hj; omega

private theorem natAbs_scale2_bound {a b : Int} {j : Nat} (h : a.natAbs + b.natAbs ≤ 2 ^ j) :
    (2 * a).natAbs + (2 * b).natAbs ≤ 2 ^ (j + 1) := by
  rw [natAbs_two_mul, natAbs_two_mul, Nat.pow_succ]; omega

private theorem natAbs_sub_pair_bound {a b c d : Int} {j : Nat}
    (h1 : a.natAbs + b.natAbs ≤ 2 ^ j) (h2 : c.natAbs + d.natAbs ≤ 2 ^ j) :
    (c - a).natAbs + (d - b).natAbs ≤ 2 ^ (j + 1) := by
  have := natAbs_sub_le c a; have := natAbs_sub_le d b; rw [Nat.pow_succ]; omega

private theorem natAbs_add_pair_bound {a b c d : Int} {j : Nat}
    (h1 : a.natAbs + b.natAbs ≤ 2 ^ j) (h2 : c.natAbs + d.natAbs ≤ 2 ^ j) :
    (c + a).natAbs + (d + b).natAbs ≤ 2 ^ (j + 1) := by
  have := natAbs_add_le c a; have := natAbs_add_le d b; rw [Nat.pow_succ]; omega

private theorem natAbs_keep_bound {a b : Int} {j : Nat} (h : a.natAbs + b.natAbs ≤ 2 ^ j) :
    a.natAbs + b.natAbs ≤ 2 ^ (j + 1) := by
  rw [Nat.pow_succ]; omega

private theorem bv32_m_flip_sub1 (m : BitVec 32) (hlo : -2 ^ 28 ≤ m.toInt) (hhi : m.toInt ≤
  2 ^ 28) :
    ((m ^^^ 0xffffffff#32) + 0xffffffff#32).toInt = -m.toInt - 2 := by
  rw [bv32_toInt_add_of_bounds (by rw [bv32_xor_all1,
    show (0xffffffff#32 : BitVec 32).toInt = -1 from rfl]; omega)
    (by rw [bv32_xor_all1, show (0xffffffff#32 : BitVec 32).toInt = -1 from rfl]; omega),
    bv32_xor_all1, show (0xffffffff#32 : BitVec 32).toInt = -1 from rfl]; omega

private theorem bv32_m_sub1 (m : BitVec 32) (hlo : -2 ^ 28 ≤ m.toInt) (hhi : m.toInt ≤ 2 ^ 28) :
    (m + 0xffffffff#32).toInt = m.toInt - 1 := by
  rw [bv32_toInt_add_of_bounds (by rw [show (0xffffffff#32 : BitVec 32).toInt = -1 from rfl]; omega)
    (by rw [show (0xffffffff#32 : BitVec 32).toInt = -1 from rfl]; omega),
    show (0xffffffff#32 : BitVec 32).toInt = -1 from rfl]; omega

private theorem bv32_neg_twiddle (x : BitVec 32) (h1 : -2 ^ 30 ≤ x.toInt) (h2 : x.toInt ≤ 2 ^ 30) :
    ((x ^^^ 0xffffffff#32) - 0xffffffff#32).toInt = -x.toInt := by
  rw [bv32_sub_all1, bv32_toInt_add_of_bounds
    (by rw [bv32_xor_all1, show (1#32 : BitVec 32).toInt = 1 from rfl]; omega)
    (by rw [bv32_xor_all1, show (1#32 : BitVec 32).toInt = 1 from rfl]; omega),
    bv32_xor_all1, show (1#32 : BitVec 32).toInt = 1 from rfl]; omega

private theorem bv32_add_neg_twiddle (q u : BitVec 32)
    (hq1 : -2 ^ 29 ≤ q.toInt) (hq2 : q.toInt ≤ 2 ^ 29)
    (hu1 : -2 ^ 29 ≤ u.toInt) (hu2 : u.toInt ≤ 2 ^ 29) :
    (q + ((u ^^^ 0xffffffff#32) - 0xffffffff#32)).toInt = q.toInt - u.toInt := by
  have hnu := bv32_neg_twiddle u (by omega) (by omega)
  rw [bv32_toInt_add_of_bounds (by rw [hnu]; omega) (by rw [hnu]; omega), hnu]; omega

private theorem bv32_add_29 (q u : BitVec 32)
    (hq1 : -2 ^ 29 ≤ q.toInt) (hq2 : q.toInt ≤ 2 ^ 29)
    (hu1 : -2 ^ 29 ≤ u.toInt) (hu2 : u.toInt ≤ 2 ^ 29) :
    (q + u).toInt = q.toInt + u.toInt :=
  bv32_toInt_add_of_bounds (by omega) (by omega)

private theorem bv32_shl1_29 (q : BitVec 32) (hq1 : -2 ^ 29 ≤ q.toInt) (hq2 : q.toInt ≤ 2 ^ 29) :
    (q <<< 1).toInt = 2 * q.toInt :=
  bv32_toInt_shl1_of_bounds (by omega) (by omega)

private theorem step_m_flip {mv d : Int} (h1 : -2 ^ 28 ≤ mv) (h2 : mv ≤ 2 ^ 28)
    (hd : d = -(2 * mv + 1)) :
    -2 ^ 28 - 2 ≤ -mv - 2 ∧ -mv - 2 ≤ 2 ^ 28 + 1 ∧ 2 - d = -(2 * (-mv - 2) + 1) := by omega

private theorem step_m_sub {mv d : Int} (h1 : -2 ^ 28 ≤ mv) (h2 : mv ≤ 2 ^ 28)
    (hd : d = -(2 * mv + 1)) :
    -2 ^ 28 - 2 ≤ mv - 1 ∧ mv - 1 ≤ 2 ^ 28 + 1 ∧ d + 2 = -(2 * (mv - 1) + 1) := by omega

private theorem int_sub_eq_m1 (q u : Int) : q - u = -1 * u + 1 * q := by omega
private theorem int_odd_sub_even {f g : Int} (hf : f % 2 = 1) (hg : g % 2 = 1) : (g - f) % 2 = 0 :=
  by omega
private theorem int_odd_add_even {f g : Int} (hf : f % 2 = 1) (hg : g % 2 = 1) : (g + f) % 2 = 0 :=
  by omega

/-- Single algebraic `divstep2` bit-twiddle step matches `divstep2Spec` and `divstep2MatStep`. -/
private theorem divstep_bv32_step
    (m f0 g0 u v q r : BitVec 32)
    (d f g : Int) (k j : Nat) (hk : 1 ≤ k) (hk32 : k ≤ 32) (hj : j ≤ 29)
    (hmB : -2 ^ 28 ≤ m.toInt ∧ m.toInt ≤ 2 ^ 28)
    (hdEq : d = -(2 * m.toInt + 1))
    (hfOdd : f % 2 = 1)
    (hfMod : (f0.toNat : Int) % (2 ^ k : Int) = f % (2 ^ k : Int))
    (hgMod : (g0.toNat : Int) % (2 ^ k : Int) = g % (2 ^ k : Int))
    (huvB : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ j)
    (hqrB : q.toInt.natAbs + r.toInt.natAbs ≤ 2 ^ j) :
    let a3 := (g0 <<< 31).sshiftRight 31
    let a4 := m.sshiftRight 31 &&& a3
    let m' := (m ^^^ a4) + 0xffffffff#32
    let af := ((f0 &&& a3) ^^^ a4) - a4
    let f0' := f0 ^^^ ((f0 ^^^ g0) &&& a4)
    let g0' := (g0 + af).sshiftRight 1
    let au := ((u &&& a3) ^^^ a4) - a4
    let u' := (u ^^^ ((u ^^^ q) &&& a4)) <<< 1
    let q' := q + au
    let av := ((v &&& a3) ^^^ a4) - a4
    let v' := (v ^^^ ((v ^^^ r) &&& a4)) <<< 1
    let r' := r + av
    let res := divstep2Spec d f g
    let d' := res.1
    let f' := res.2.1
    let g' := res.2.2
    let M : DivstepMat := ⟨u.toInt, v.toInt, q.toInt, r.toInt⟩
    let M' := (divstep2MatStep d f g).mul M;
    -2 ^ 28 - 2 ≤ m'.toInt ∧ m'.toInt ≤ 2 ^ 28 + 1 ∧
    d' = -(2 * m'.toInt + 1) ∧ f' % 2 = 1 ∧
    (f0'.toNat : Int) % (2 ^ (k - 1) : Int) = f' % (2 ^ (k - 1) : Int) ∧
    (g0'.toNat : Int) % (2 ^ (k - 1) : Int) = g' % (2 ^ (k - 1) : Int) ∧
    u'.toInt = M'.u ∧ v'.toInt = M'.v ∧ q'.toInt = M'.q ∧ r'.toInt = M'.r ∧
    u'.toInt.natAbs + v'.toInt.natAbs ≤ 2 ^ (j + 1) ∧
    q'.toInt.natAbs + r'.toInt.natAbs ≤ 2 ^ (j + 1) := by
  intro a3 a4
  have ⟨hu1, hu2, hv1, hv2⟩ := natAbs_sum_bounds huvB hj
  have ⟨hq1, hq2, hr1, hr2⟩ := natAbs_sum_bounds hqrB hj
  have hg1 : (g0.toNat : Int) % 2 = g % 2 := by
    have := mod_two_pow_mono (k1 := 1) (k2 := k) (by omega) hgMod; simpa using this
  have hodd : g0.toNat % 2 = 1 ↔ g % 2 = 1 := by omega
  have hneg : m.toInt < 0 ↔ 0 < d := by omega
  by_cases hg1b : g0.toNat % 2 = 1
  · have hgOdd : g % 2 = 1 := hodd.mp hg1b
    have ha3 : a3 = 0xffffffff#32 := by
      change (g0 <<< 31).sshiftRight 31 = _; rw [bv32_godd_mask]; simp only [hg1b, ↓reduceIte]
    by_cases hmNeg : m.toInt < 0
    · have hdPos : 0 < d := hneg.mp hmNeg
      have ha4 : a4 = 0xffffffff#32 := by
        change m.sshiftRight 31 &&& a3 = _
        rw [ha3, bv32_srai31]; simp only [hmNeg, ↓reduceIte, bv32_and_all1]
      dsimp only; rw [ha3, ha4]
      simp only [bv32_and_all1, divstep2Spec, divstep2MatStep,
        hgOdd, hdPos, and_self, ↓reduceIte, DivstepMat.mul]
      rw [bv32_xor_cancel f0 g0, bv32_xor_cancel u q, bv32_xor_cancel v r]
      have hm' := bv32_m_flip_sub1 m hmB.1 hmB.2
      have hu' := bv32_shl1_29 q hq1 hq2
      have hv' := bv32_shl1_29 r hr1 hr2
      have hq' := bv32_add_neg_twiddle q u hq1 hq2 hu1 hu2
      have hr' := bv32_add_neg_twiddle r v hr1 hr2 hv1 hv2
      have ⟨hm1, hm2, hmd⟩ := step_m_flip hmB.1 hmB.2 hdEq
      have hf1m : (g0.toNat : Int) % (2 ^ (k - 1) : Int) = g % (2 ^ (k - 1) : Int) :=
        mod_two_pow_mono (Nat.sub_le k 1) hgMod
      have hg1m : (((g0 +
        ((f0 ^^^ 0xffffffff#32) -
          0xffffffff#32)).sshiftRight 1).toNat : Int) % (2 ^ (k - 1) : Int) =
          ((g - f) / 2) % (2 ^ (k - 1) : Int) :=
        bv32_half_mod k hk hk32 _ (g - f) (bv32_sub_mod k hk32 g0 f0 g f hgMod hfMod)
          (int_odd_sub_even hfOdd hgOdd)
      refine ⟨by rw [hm']; exact hm1, by rw [hm']; exact hm2, by rw [hm']; exact hmd,
        trivial, hf1m, hg1m,
        by rw [hu', Int.zero_mul, Int.zero_add],
        by rw [hv', Int.zero_mul, Int.zero_add],
        by rw [hq']; exact int_sub_eq_m1 q.toInt u.toInt,
        by rw [hr']; exact int_sub_eq_m1 r.toInt v.toInt,
        by rw [hu', hv']; exact natAbs_scale2_bound hqrB,
        by rw [hq', hr']; exact natAbs_sub_pair_bound huvB hqrB⟩
    · have hdLe : ¬(0 < d) := fun h => hmNeg (hneg.mpr h)
      have ha4 : a4 = 0#32 := by
        change m.sshiftRight 31 &&& a3 = _
        rw [ha3, bv32_srai31]; simp only [hmNeg, ↓reduceIte, bv32_and_all1]
      dsimp only; rw [ha3, ha4]
      simp only [bv32_and_all1, BitVec.and_zero, BitVec.xor_zero,
        BitVec.sub_zero, divstep2Spec, divstep2MatStep, hgOdd, hdLe, false_and, ↓reduceIte,
        DivstepMat.mul]
      have hm' := bv32_m_sub1 m hmB.1 hmB.2
      have hu' := bv32_shl1_29 u hu1 hu2
      have hv' := bv32_shl1_29 v hv1 hv2
      have hq' := bv32_add_29 q u hq1 hq2 hu1 hu2
      have hr' := bv32_add_29 r v hr1 hr2 hv1 hv2
      have ⟨hm1, hm2, hmd⟩ := step_m_sub hmB.1 hmB.2 hdEq
      have hf1m : (f0.toNat : Int) % (2 ^ (k - 1) : Int) = f % (2 ^ (k - 1) : Int) :=
        mod_two_pow_mono (Nat.sub_le k 1) hfMod
      have hg1m : (((g0 + f0).sshiftRight 1).toNat : Int) % (2 ^ (k - 1) : Int) =
          ((g + f) / 2) % (2 ^ (k - 1) : Int) :=
        bv32_half_mod k hk hk32 (g0 + f0) (g + f) (bv32_add_mod k hk32 g0 f0 g f hgMod hfMod)
          (int_odd_add_even hfOdd hgOdd)
      refine ⟨by rw [hm']; exact hm1, by rw [hm']; exact hm2, by rw [hm']; exact hmd,
        hfOdd, hf1m, by rw [Int.one_mul]; exact hg1m,
        by rw [hu', Int.zero_mul, Int.add_zero],
        by rw [hv', Int.zero_mul, Int.add_zero],
        by rw [hq', Int.one_mul, Int.one_mul, Int.add_comm],
        by rw [hr', Int.one_mul, Int.one_mul, Int.add_comm],
        by rw [hu', hv']; exact natAbs_scale2_bound huvB,
        by rw [hq', hr']; exact natAbs_add_pair_bound huvB hqrB⟩
  · have hgEv : g % 2 = 0 := by
      have : g % 2 ≠ 1 := fun h => hg1b (hodd.mpr h); omega
    have hgNotOdd : ¬(g % 2 = 1) := fun h => hg1b (hodd.mpr h)
    have ha3 : a3 = 0#32 := by
      change (g0 <<< 31).sshiftRight 31 = _; rw [bv32_godd_mask]; simp only [hg1b, ↓reduceIte]
    have ha4 : a4 = 0#32 := by
      change m.sshiftRight 31 &&& a3 = _; rw [ha3, BitVec.and_zero]
    dsimp only; rw [ha3, ha4]
    simp only [BitVec.and_zero, BitVec.xor_zero, BitVec.sub_zero, BitVec.add_zero,
      divstep2Spec, divstep2MatStep, hgNotOdd, and_false, ↓reduceIte, DivstepMat.mul]
    have hm' := bv32_m_sub1 m hmB.1 hmB.2
    have hu' := bv32_shl1_29 u hu1 hu2
    have hv' := bv32_shl1_29 v hv1 hv2
    have ⟨hm1, hm2, hmd⟩ := step_m_sub hmB.1 hmB.2 hdEq
    have hf1m : (f0.toNat : Int) % (2 ^ (k - 1) : Int) = f % (2 ^ (k - 1) : Int) :=
      mod_two_pow_mono (Nat.sub_le k 1) hfMod
    have hg1m : ((g0.sshiftRight 1).toNat : Int) % (2 ^ (k - 1) : Int) =
        (g / 2) % (2 ^ (k - 1) : Int) := bv32_half_mod k hk hk32 g0 g hgMod hgEv
    refine ⟨by rw [hm']; exact hm1, by rw [hm']; exact hm2, by rw [hm']; exact hmd,
      hfOdd, hf1m, by rw [hgEv, Int.zero_mul, Int.add_zero]; exact hg1m,
      by rw [hu', Int.zero_mul, Int.add_zero],
      by rw [hv', Int.zero_mul, Int.add_zero],
      by rw [Int.zero_mul, Int.one_mul, Int.zero_add],
      by rw [Int.zero_mul, Int.one_mul, Int.zero_add],
      by rw [hu', hv']; exact natAbs_scale2_bound huvB,
      natAbs_keep_bound hqrB⟩

/-! ## Decoded Straight-Line Blocks for `divsteps_n` (`0x0dbc..0x0e1e`) & `sg_mac_u`
  (`0x0e20..0x0e50`) -/

private noncomputable def dsProOps : List (Nat × MiniOp × Nat) :=
  [(3516, .imm .addi .x8 .x0 1, 2), (3518, .imm .addi .x9 .x0 0, 2),
   (3520, .imm .addi .x5 .x0 0, 2), (3522, .imm .addi .x6 .x0 1, 2)]

private noncomputable def dsBody1Ops : List (Nat × MiniOp × Nat) :=
  [(3524, .imm .slli .x13 .x12 31, 4), (3528, .imm .srai .x14 .x10 31, 4),
   (3532, .imm .srai .x13 .x13 31, 2), (3534, .bin .and .x14 .x14 .x13, 2),
   (3536, .bin .xor .x10 .x10 .x14, 2), (3538, .imm .addi .x10 .x10 (-1), 2)]

private noncomputable def dsBody2Ops : List (Nat × MiniOp × Nat) :=
  [(3540, .bin .and .x15 .x11 .x13, 4), (3544, .bin .xor .x15 .x15 .x14, 2),
   (3546, .bin .sub .x15 .x15 .x14, 2), (3548, .bin .xor .x3 .x11 .x12, 4),
   (3552, .bin .and .x3 .x3 .x14, 4), (3556, .bin .xor .x11 .x11 .x3, 4),
   (3560, .bin .add .x12 .x12 .x15, 2), (3562, .imm .srai .x12 .x12 1, 2)]

private noncomputable def dsBody3Ops : List (Nat × MiniOp × Nat) :=
  [(3564, .bin .and .x15 .x8 .x13, 4), (3568, .bin .xor .x15 .x15 .x14, 2),
   (3570, .bin .sub .x15 .x15 .x14, 2), (3572, .bin .xor .x3 .x8 .x5, 4),
   (3576, .bin .and .x3 .x3 .x14, 4), (3580, .bin .xor .x8 .x8 .x3, 4),
   (3584, .bin .add .x5 .x5 .x15, 2), (3586, .imm .slli .x8 .x8 1, 2)]

private noncomputable def dsBody4Ops : List (Nat × MiniOp × Nat) :=
  [(3588, .bin .and .x15 .x9 .x13, 4), (3592, .bin .xor .x15 .x15 .x14, 2),
   (3594, .bin .sub .x15 .x15 .x14, 2), (3596, .bin .xor .x13 .x9 .x6, 4),
   (3600, .bin .and .x13 .x13 .x14, 2), (3602, .bin .xor .x9 .x9 .x13, 2),
   (3604, .bin .add .x6 .x6 .x15, 2), (3606, .imm .slli .x9 .x9 1, 2),
   (3608, .imm .addi .x7 .x7 (-1), 2)]

private noncomputable def sgMacHeadOps : List (Nat × MiniOp × Nat) :=
  [(3616, .lw .x13 .x11 0, 2), (3618, .lw .x14 .x12 0, 2),
   (3620, .bin .mul .x15 .x8 .x13, 4), (3624, .bin .mulhsu .x3 .x8 .x13, 4),
   (3628, .bin .mul .x13 .x9 .x14, 4), (3632, .bin .mulhsu .x4 .x9 .x14, 4)]

private noncomputable def sgMacTail1Ops : List (Nat × MiniOp × Nat) :=
  [(3636, .bin .add .x15 .x15 .x13, 2), (3638, .imm .addi .x11 .x11 4, 2),
   (3640, .bin .sltu .x13 .x15 .x13, 4), (3644, .bin .add .x15 .x15 .x5, 2),
   (3646, .imm .addi .x12 .x12 4, 2), (3648, .bin .sltu .x14 .x15 .x5, 4)]

private noncomputable def sgMacTail2Ops : List (Nat × MiniOp × Nat) :=
  [(3652, .imm .srai .x5 .x5 31, 4), (3656, .bin .add .x3 .x3 .x4, 2),
   (3658, .bin .add .x5 .x5 .x3, 2), (3660, .bin .add .x5 .x5 .x13, 2),
   (3662, .bin .add .x5 .x5 .x14, 2)]

private theorem dsPro_dec : decodeSLBlock 0x0dbc 4 = some dsProOps := by decide
private theorem dsBody1_dec : decodeSLBlock 0x0dc4 6 = some dsBody1Ops := by decide
private theorem dsBody2_dec : decodeSLBlock 0x0dd4 8 = some dsBody2Ops := by decide
private theorem dsBody3_dec : decodeSLBlock 0x0dec 8 = some dsBody3Ops := by decide
private theorem dsBody4_dec : decodeSLBlock 0x0e04 9 = some dsBody4Ops := by decide
private theorem sgMacHead_dec : decodeSLBlock 0x0e20 6 = some sgMacHeadOps := by decide
private theorem sgMacTail1_dec : decodeSLBlock 0x0e34 6 = some sgMacTail1Ops := by decide
private theorem sgMacTail2_dec : decodeSLBlock 0x0e44 5 = some sgMacTail2Ops := by decide

@[expose] public section

def divstepsIterPCs : List (BitVec 32) :=
  [0x0dc4#32, 0x0dc8#32, 0x0dcc#32, 0x0dce#32, 0x0dd0#32, 0x0dd2#32,
   0x0dd4#32, 0x0dd8#32, 0x0dda#32, 0x0ddc#32, 0x0de0#32, 0x0de4#32, 0x0de8#32, 0x0dea#32,
   0x0dec#32, 0x0df0#32, 0x0df2#32, 0x0df4#32, 0x0df8#32, 0x0dfc#32, 0x0e00#32, 0x0e02#32,
   0x0e04#32, 0x0e08#32, 0x0e0a#32, 0x0e0c#32, 0x0e10#32, 0x0e12#32, 0x0e14#32, 0x0e16#32,
   0x0e18#32, 0x0e1a#32]

def divstepsLoopPCs : Nat → List (BitVec 32)
  | 0 => []
  | k + 1 => divstepsIterPCs ++ divstepsLoopPCs k

def divstepsNPCs (n : Nat) : List (BitVec 32) :=
  [0x0dbc#32, 0x0dbe#32, 0x0dc0#32, 0x0dc2#32] ++ divstepsLoopPCs n ++ [0x0e1e#32]

def sgMacTailPCs : List (BitVec 32) :=
  [0x0e34#32, 0x0e36#32, 0x0e38#32, 0x0e3c#32, 0x0e3e#32, 0x0e40#32,
   0x0e44#32, 0x0e48#32, 0x0e4a#32, 0x0e4c#32, 0x0e4e#32, 0x0e50#32]

def sgMacUPCs : List (BitVec 32) :=
  [0x0e20#32, 0x0e22#32, 0x0e24#32, 0x0e28#32, 0x0e2c#32, 0x0e30#32] ++ sgMacTailPCs

end

/-! ## `divsteps_n` Loop & Public Specification (`0x0dbc`) -/

private theorem divstep_body_exec {sh : BioSharedState}
    {x1 x2 x3 x4 q r cnt u v m f0 g0 x13 x14 x15 gm em : BitVec 32}
    (hload : x25519Loaded sh) :
    let a3 := (g0 <<< 31).sshiftRight 31
    let a4 := m.sshiftRight 31 &&& a3
    let m' := (m ^^^ a4) + 0xffffffff#32
    let af := ((f0 &&& a3) ^^^ a4) - a4
    let f0' := f0 ^^^ ((f0 ^^^ g0) &&& a4)
    let g0' := (g0 + af).sshiftRight 1
    let au := ((u &&& a3) ^^^ a4) - a4
    let u' := (u ^^^ ((u ^^^ q) &&& a4)) <<< 1
    let q' := q + au
    let av := ((v &&& a3) ^^^ a4) - a4
    let v' := (v ^^^ ((v ^^^ r) &&& a4)) <<< 1
    let r' := r + av
    ∃ c',
      BioExecPCs
        [0x0dc4#32, 0x0dc8#32, 0x0dcc#32, 0x0dce#32, 0x0dd0#32, 0x0dd2#32,
         0x0dd4#32, 0x0dd8#32, 0x0dda#32, 0x0ddc#32, 0x0de0#32, 0x0de4#32, 0x0de8#32, 0x0dea#32,
         0x0dec#32, 0x0df0#32, 0x0df2#32, 0x0df4#32, 0x0df8#32, 0x0dfc#32, 0x0e00#32, 0x0e02#32,
         0x0e04#32, 0x0e08#32, 0x0e0a#32, 0x0e0c#32, 0x0e10#32, 0x0e12#32, 0x0e14#32, 0x0e16#32,
         0x0e18#32]
        ⟨0x0dc4#32, ⟨x1, x2, x3, x4, q, r, cnt, u, v, m, f0, g0, x13, x14, x15⟩, gm, em, false,
          none⟩
        sh c' sh ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = 0x0e1a#32 ∧
      c'.regs.X1 = x1 ∧ c'.regs.X2 = x2 ∧ c'.regs.X5 = q' ∧ c'.regs.X6 = r' ∧
      c'.regs.X7 = cnt + 0xffffffff#32 ∧ c'.regs.X8 = u' ∧ c'.regs.X9 = v' ∧
      c'.regs.X10 = m' ∧ c'.regs.X11 = f0' ∧ c'.regs.X12 = g0' ∧
      c'.gpioMask = gm ∧ c'.eventMask = em := by
  let cIn : BioCoreState :=
    ⟨0x0dc4#32, ⟨x1, x2, x3, x4, q, r, cnt, u, v, m, f0, g0, x13, x14, x15⟩, gm, em, false, none⟩
  obtain ⟨hex1, hld1, _, _, _⟩ :=
    bioExecPCs_of_slBlock 6 0x0dc4 dsBody1Ops cIn sh dsBody1_dec hload rfl rfl rfl
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  dsimp only [cIn, dsBody1Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp, evalImmOp,
    BioRegs.set, BioRegs.get, List.map] at hex1 hld1
  simp only [i64_31_nat, i64_m1_w32] at hex1 hld1
  have hpc1 : ((0x0dc4#32 : BitVec 32) + 4#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32) = 0x0dd4#32 := rfl
  rw [hpc1] at hex1
  let a3 := (g0 <<< 31).sshiftRight 31
  let a4 := m.sshiftRight 31 &&& a3
  let m' := (m ^^^ a4) + 0xffffffff#32
  let c1 : BioCoreState :=
    ⟨0x0dd4#32, ⟨x1, x2, x3, x4, q, r, cnt, u, v, m', f0, g0, a3, a4, x15⟩, gm, em, false, none⟩
  obtain ⟨hex2, hld2, _, _, _⟩ :=
    bioExecPCs_of_slBlock 8 0x0dd4 dsBody2Ops c1 sh dsBody2_dec hld1 rfl rfl rfl
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  dsimp only [c1, dsBody2Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp, evalImmOp,
    BioRegs.set, BioRegs.get, List.map] at hex2 hld2
  simp only [i64_1_nat] at hex2 hld2
  have hpc2 : ((0x0dd4#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 2#32 + 2#32) =
    0x0dec#32 := rfl
  rw [hpc2] at hex2
  let af := ((f0 &&& a3) ^^^ a4) - a4
  let f0' := f0 ^^^ ((f0 ^^^ g0) &&& a4)
  let g0' := (g0 + af).sshiftRight 1
  let c2 : BioCoreState :=
    ⟨0x0dec#32, ⟨x1, x2, (f0 ^^^ g0) &&& a4, x4, q, r, cnt, u, v, m', f0', g0', a3, a4, af⟩,
      gm, em, false, none⟩
  obtain ⟨hex3, hld3, _, _, _⟩ :=
    bioExecPCs_of_slBlock 8 0x0dec dsBody3Ops c2 sh dsBody3_dec hld2 rfl rfl rfl
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  dsimp only [c2, dsBody3Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp, evalImmOp,
    BioRegs.set, BioRegs.get, List.map] at hex3 hld3
  simp only [i64_1_nat] at hex3 hld3
  have hpc3 : ((0x0dec#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 2#32 + 2#32) =
    0x0e04#32 := rfl
  rw [hpc3] at hex3
  let au := ((u &&& a3) ^^^ a4) - a4
  let u' := (u ^^^ ((u ^^^ q) &&& a4)) <<< 1
  let q' := q + au
  let c3 : BioCoreState :=
    ⟨0x0e04#32, ⟨x1, x2, (u ^^^ q) &&& a4, x4, q', r, cnt, u', v, m', f0', g0', a3, a4, au⟩,
      gm, em, false, none⟩
  obtain ⟨hex4, _, _, _, _⟩ :=
    bioExecPCs_of_slBlock 9 0x0e04 dsBody4Ops c3 sh dsBody4_dec hld3 rfl rfl rfl
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  dsimp only [c3, dsBody4Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp, evalImmOp,
    BioRegs.set, BioRegs.get, List.map] at hex4
  simp only [i64_1_nat, i64_m1_w32] at hex4
  have hpc4 : ((0x0e04#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 +
    2#32) = 0x0e1a#32 := rfl
  rw [hpc4] at hex4
  exact ⟨_, ((hex1.trans hex2).trans hex3).trans hex4, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem divstep2Iter_add (n1 n2 : Nat) (d f g : Int) :
    let (d1, f1, g1, m1) := divstep2Iter n1 d f g
    let (d2, f2, g2, m2) := divstep2Iter n2 d1 f1 g1
    divstep2Iter (n1 + n2) d f g = (d2, f2, g2, m2.mul m1) := by
  induction n2 with
  | zero =>
    simp only [Nat.add_zero, divstep2Iter]
    rcases divstep2Iter n1 d f g with ⟨d1, f1, g1, m1⟩
    simp [DivstepMat.mul, DivstepMat.id]
  | succ n2 ih =>
    rw [show n1 + (n2 + 1) = (n1 + n2) + 1 by omega]
    rcases h1 : divstep2Iter n1 d f g with ⟨d1, f1, g1, m1⟩
    rcases h2 : divstep2Iter n2 d1 f1 g1 with ⟨d2, f2, g2, m2⟩
    simp only [h1, h2] at ih
    simp only [divstep2Iter, ih, h2]
    rcases divstep2Spec d2 f2 g2 with ⟨d3, f3, g3⟩
    have hmulAssoc : ∀ a b c : DivstepMat, (a.mul b).mul c = a.mul (b.mul c) := by
      intro ⟨au, av, aq, ar⟩ ⟨bu, bv, bq, br⟩ ⟨cu, cv, cq, cr⟩
      simp only [DivstepMat.mul]; congr 1 <;> grind
    rw [hmulAssoc]

private theorem divsteps_loop_aux (k j : Nat) (d f g : Int) (c : BioCoreState) (sh : BioSharedState)
    (hk0 : 0 < k) (hkj : j + k ≤ 30)
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0dc4#32) (hcnt : c.regs.X7 = BitVec.ofNat 32 k)
    (hmB : -2 ^ 27 - j ≤ c.regs.X10.toInt ∧ c.regs.X10.toInt ≤ 2 ^ 27 + j)
    (hdEq : d = -(2 * c.regs.X10.toInt + 1)) (hfOdd : f % 2 = 1)
    (hfMod : (c.regs.X11.toNat : Int) % (2 ^ (k + 1) : Int) = f % (2 ^ (k + 1) : Int))
    (hgMod : (c.regs.X12.toNat : Int) % (2 ^ (k + 1) : Int) = g % (2 ^ (k + 1) : Int))
    (huvB : c.regs.X8.toInt.natAbs + c.regs.X9.toInt.natAbs ≤ 2 ^ j)
    (hqrB : c.regs.X5.toInt.natAbs + c.regs.X6.toInt.natAbs ≤ 2 ^ j) :
    let (d', _, _, Mstep) := divstep2Iter k d f g
    let Min : DivstepMat := ⟨c.regs.X8.toInt, c.regs.X9.toInt, c.regs.X5.toInt, c.regs.X6.toInt⟩
    let Mtot := Mstep.mul Min
    ∃ c',
      BioExecPCs (divstepsLoopPCs k) c sh c' sh ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = 0x0e1e#32 ∧
      c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = c.regs.X2 ∧
      c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      d' = -(2 * c'.regs.X10.toInt + 1) ∧
      -2 ^ 27 - (j + k) ≤ c'.regs.X10.toInt ∧ c'.regs.X10.toInt ≤ 2 ^ 27 + (j + k) ∧
      c'.regs.X8.toInt = Mtot.u ∧ c'.regs.X9.toInt = Mtot.v ∧
      c'.regs.X5.toInt = Mtot.q ∧ c'.regs.X6.toInt = Mtot.r ∧
      c'.regs.X8.toInt.natAbs + c'.regs.X9.toInt.natAbs ≤ 2 ^ (j + k) ∧
      c'.regs.X5.toInt.natAbs + c'.regs.X6.toInt.natAbs ≤ 2 ^ (j + k) := by
  induction k generalizing j d f g c with
  | zero => omega
  | succ m ih =>
    rcases c with ⟨pc0, ⟨x1, x2, x3, x4, q, r, cnt, u, v, m0, f0, g0, x13, x14, x15⟩, gm, em, tr,
      pw⟩
    dsimp only at hnt hnp hpc hcnt hmB hdEq hfMod hgMod huvB hqrB
    subst tr; subst pw; subst pc0; subst cnt
    obtain ⟨cB, hexB, hntB, hnpB, hpcB, hx1B, hx2B, hqB, hrB, hcntB, huB, hvB, hmB', hfB, hgB, hgmB,
      hemB⟩ :=
      divstep_body_exec (sh := sh) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (q := q) (r := r)
        (cnt := BitVec.ofNat 32 (m + 1)) (u := u) (v := v) (m := m0) (f0 := f0) (g0 := g0)
        (x13 := x13) (x14 := x14) (x15 := x15) (gm := gm) (em := em) hload
    have hstep :=
      divstep_bv32_step m0 f0 g0 u v q r d f g (m + 2) j (by omega) (by omega) (by omega)
      (by omega) hdEq hfOdd hfMod hgMod huvB hqrB
    rcases cB with ⟨pcB, ⟨y1, y2, y3, y4, q1, r1, cnt1, u1, v1, m1, f1, g1, y13, y14, y15⟩, gm1,
      em1, tr1, pw1⟩
    dsimp only at hntB hnpB hpcB hx1B hx2B hqB hrB hcntB huB hvB hmB' hfB hgB hgmB hemB
    subst tr1; subst pw1; subst pcB; subst y1; subst y2; subst gm1; subst em1
    have hcntSub : cnt1 = BitVec.ofNat 32 m := by
      rw [hcntB]; exact bv32_sub_one_eq_ofNat (by omega) (by omega)
    subst hcntSub
    have hexBr := hexB.trans (bioExecPCs_branch_tgt 0x0e1a 1 .x7 .x0 (-86) 4 0x0dc4#32 0x0e1e#32
      (by decide) (by decide) (by decide) hload rfl rfl rfl)
    dsimp only [getSReg, BioRegs.get] at hexBr
    rcases hsp : divstep2Spec d f g with ⟨d1, f1s, g1s⟩
    rw [hsp] at hstep
    dsimp only at hstep
    rw [← hmB', ← hfB, ← hgB, ← huB, ← hvB, ← hqB, ← hrB] at hstep
    rcases hstep with ⟨_, _, hd1Eq, hf1Odd, hf1Mod, hg1Mod, hu1Eq, hv1Eq, hq1Eq, hr1Eq, huv1B,
      hqr1B⟩
    have hm1Bound : -2 ^ 27 - ((j + 1 : Nat) : Int) ≤ m1.toInt ∧
      m1.toInt ≤ 2 ^ 27 + ((j + 1 : Nat) : Int) := by
      have : (0 < d ∧ d1 = 2 - d) ∨ d1 = d + 2 := by
        unfold divstep2Spec at hsp; split at hsp <;> simp at hsp <;> omega
      omega
    cases m with
    | zero =>
      have htk : (BitVec.ofNat 32 0 != 0#32) = false := rfl
      simp only [htk, Bool.false_eq_true, ↓reduceIte] at hexBr
      have hpc1 : [0x0dc4#32, 0x0dc8#32, 0x0dcc#32, 0x0dce#32, 0x0dd0#32, 0x0dd2#32,
          0x0dd4#32, 0x0dd8#32, 0x0dda#32, 0x0ddc#32, 0x0de0#32, 0x0de4#32, 0x0de8#32, 0x0dea#32,
          0x0dec#32, 0x0df0#32, 0x0df2#32, 0x0df4#32, 0x0df8#32, 0x0dfc#32, 0x0e00#32, 0x0e02#32,
          0x0e04#32, 0x0e08#32, 0x0e0a#32, 0x0e0c#32, 0x0e10#32, 0x0e12#32, 0x0e14#32, 0x0e16#32,
          0x0e18#32] ++ [0x0e1a#32] = divstepsLoopPCs 1 := rfl
      rw [hpc1] at hexBr
      have hiter1 : divstep2Iter 1 d f g = (d1, f1s, g1s, (divstep2MatStep d f g).mul .id) := by
        simp only [divstep2Iter, hsp]
      have hmulId : ∀ a : DivstepMat, a.mul .id = a := by
        intro ⟨au, av, aq, ar⟩; simp [DivstepMat.mul, DivstepMat.id]
      rw [hiter1, hmulId]
      exact ⟨_, hexBr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hd1Eq, hm1Bound.1, hm1Bound.2,
        hu1Eq, hv1Eq, hq1Eq, hr1Eq, huv1B, hqr1B⟩
    | succ m' =>
      have htk : (BitVec.ofNat 32 (m' + 1) != 0#32) = true :=
        bv32_ofNat_bne_zero (by omega) (by omega)
      simp only [htk, ↓reduceIte] at hexBr
      let cNext : BioCoreState :=
        ⟨0x0dc4#32,
          ⟨x1, x2, y3, y4, q1, r1, BitVec.ofNat 32 (m' + 1), u1, v1, m1, f1, g1, y13, y14, y15⟩,
          gm, em, false, none⟩
      have hrec := ih (j + 1) d1 f1s g1s cNext (by omega) (by omega) rfl rfl rfl rfl
        (by dsimp only [cNext]; exact hm1Bound) hd1Eq hf1Odd hf1Mod hg1Mod huv1B hqr1B
      have hadd := divstep2Iter_add 1 (m' + 1) d f g
      have hiter1 : divstep2Iter 1 d f g = (d1, f1s, g1s, divstep2MatStep d f g) := by
        have hmulId : ∀ a : DivstepMat, a.mul .id = a := by
          intro ⟨au, av, aq, ar⟩; simp [DivstepMat.mul, DivstepMat.id]
        simp only [divstep2Iter, hsp, hmulId]
      rw [show 1 + (m' + 1) = m' + 2 by omega] at hadd
      dsimp only at hadd
      rw [hiter1] at hadd
      rcases hiterR : divstep2Iter (m' + 1) d1 f1s g1s with ⟨dF, fF, gF, mR⟩
      dsimp only at hadd
      rw [hiterR] at hadd hrec
      dsimp only [cNext] at hadd hrec
      rcases hrec with ⟨cF, hexR, hntF, hnpF, hpcF, hx1F, hx2F, hgmF, hemF, hdF, hmFLo, hmFHi,
        huF, hvF, hqF, hrF, huvF, hqrF⟩
      rw [show m' + 1 + 1 = m' + 2 from rfl, hadd]
      dsimp only
      have hmatEq : (mR.mul (divstep2MatStep d f g)).mul ⟨u.toInt, v.toInt, q.toInt, r.toInt⟩ =
          mR.mul ⟨u1.toInt, v1.toInt, q1.toInt, r1.toInt⟩ := by
        have h1 : (⟨u1.toInt, v1.toInt, q1.toInt, r1.toInt⟩ : DivstepMat) =
            (divstep2MatStep d f g).mul ⟨u.toInt, v.toInt, q.toInt, r.toInt⟩ := by
          cases hM : (divstep2MatStep d f g).mul ⟨u.toInt, v.toInt, q.toInt, r.toInt⟩
          simp only [hM] at hu1Eq hv1Eq hq1Eq hr1Eq; simp [hu1Eq, hv1Eq, hq1Eq, hr1Eq]
        rw [h1]
        cases mR; cases divstep2MatStep d f g
        simp only [DivstepMat.mul]; congr 1 <;> grind
      have hpcCat : ([0x0dc4#32, 0x0dc8#32, 0x0dcc#32, 0x0dce#32, 0x0dd0#32, 0x0dd2#32,
          0x0dd4#32, 0x0dd8#32, 0x0dda#32, 0x0ddc#32, 0x0de0#32, 0x0de4#32, 0x0de8#32, 0x0dea#32,
          0x0dec#32, 0x0df0#32, 0x0df2#32, 0x0df4#32, 0x0df8#32, 0x0dfc#32, 0x0e00#32, 0x0e02#32,
          0x0e04#32, 0x0e08#32, 0x0e0a#32, 0x0e0c#32, 0x0e10#32, 0x0e12#32, 0x0e14#32, 0x0e16#32,
          0x0e18#32] ++ [0x0e1a#32]) ++ divstepsLoopPCs (m' + 1) = divstepsLoopPCs (m' + 2) := rfl
      have hexAll := hexBr.trans hexR
      rw [hpcCat] at hexAll
      rw [hmatEq]
      refine ⟨cF, hexAll, hntF, hnpF, hpcF, hx1F, hx2F, hgmF, hemF, hdF,
        by omega, by omega, huF, hvF, hqF, hrF,
        by rw [show j + (m' + 2) = j + 1 + (m' + 1) by omega]; exact huvF,
        by rw [show j + (m' + 2) = j + 1 + (m' + 1) by omega]; exact hqrF⟩

@[expose] public section

/-- Machine-code specification of `divsteps_n` (`0x0dbc`): computes `n` (`1 ≤ n ≤ 30`)
Bernstein-Yang
`divstep2` iterations using algebraic `m = -delta - 1/2`, preserving `x1, x2, x26, x27` and all
memory/FIFOs, and returning exact `M = (s0=u, s1=v, t0=q, t1=r)` matching `divstep2Iter n d f g`. -/
theorem divsteps_n_spec {c : BioCoreState} {sh : BioSharedState} {n : Nat} {d f g : Int}
    (hn0 : 0 < n) (hn30 : n ≤ 30)
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0dbc#32) (hcnt : c.regs.X7 = BitVec.ofNat 32 n)
    (hmB : -2 ^ 27 ≤ c.regs.X10.toInt ∧ c.regs.X10.toInt ≤ 2 ^ 27)
    (hdEq : d = -(2 * c.regs.X10.toInt + 1)) (hfOdd : f % 2 = 1)
    (hfMod : (c.regs.X11.toNat : Int) % (2 ^ (n + 1) : Int) = f % (2 ^ (n + 1) : Int))
    (hgMod : (c.regs.X12.toNat : Int) % (2 ^ (n + 1) : Int) = g % (2 ^ (n + 1) : Int)) :
    let (d', _, _, M) := divstep2Iter n d f g
    ∃ c',
      BioExecPCs (divstepsNPCs n) c sh c' sh ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧
      c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = c.regs.X2 ∧
      c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      d' = -(2 * c'.regs.X10.toInt + 1) ∧
      -2 ^ 27 - n ≤ c'.regs.X10.toInt ∧ c'.regs.X10.toInt ≤ 2 ^ 27 + n ∧
      c'.regs.X8.toInt = M.u ∧ c'.regs.X9.toInt = M.v ∧
      c'.regs.X5.toInt = M.q ∧ c'.regs.X6.toInt = M.r ∧
      c'.regs.X8.toInt.natAbs + c'.regs.X9.toInt.natAbs ≤ 2 ^ n ∧
      c'.regs.X5.toInt.natAbs + c'.regs.X6.toInt.natAbs ≤ 2 ^ n := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, m0, f0, g0, x13, x14, x15⟩, gm, em, tr,
    pw⟩
  dsimp only at hnt hnp hpc hcnt hmB hdEq hfMod hgMod
  subst tr; subst pw; subst pc0; subst x7
  let cIn : BioCoreState :=
    ⟨0x0dbc#32, ⟨x1, x2, x3, x4, x5, x6, BitVec.ofNat 32 n, x8, x9, m0, f0, g0, x13, x14, x15⟩,
      gm, em, false, none⟩
  obtain ⟨hexP, hldP, _, _, _⟩ :=
    bioExecPCs_of_slBlock 4 0x0dbc dsProOps cIn sh dsPro_dec hload rfl rfl rfl
      ⟨trivial, trivial, trivial, trivial, trivial⟩
  dsimp only [cIn, dsProOps, evalSLBlock, execMini, setSReg, getSReg, evalImmOp,
    BioRegs.set, BioRegs.get, List.map] at hexP hldP
  simp only [i64_0_w32, i64_1_w32, BitVec.zero_add] at hexP hldP
  have hpcP : ((0x0dbc#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32) = 0x0dc4#32 := rfl
  rw [hpcP] at hexP
  let cL0 : BioCoreState :=
    ⟨0x0dc4#32,
      ⟨x1, x2, x3, x4, 0#32, 1#32, BitVec.ofNat 32 n, 1#32, 0#32, m0, f0, g0, x13, x14, x15⟩,
      gm, em, false, none⟩
  have hloop := divsteps_loop_aux n 0 d f g cL0 sh hn0 (by omega) hldP rfl rfl rfl rfl
    (by dsimp only [cL0]; omega) hdEq hfOdd hfMod hgMod (by dsimp only [cL0]; decide)
      (by dsimp only [cL0]; decide)
  rcases hiter : divstep2Iter n d f g with ⟨d', f', g', M⟩
  rw [hiter] at hloop
  dsimp only [cL0] at hloop
  rcases hloop with ⟨cL, hexL, hntL, hnpL, hpcL, hx1L, hx2L, hgmL, hemL, hd', hmLo, hmHi,
    huL, hvL, hqL, hrL, huvL, hqrL⟩
  have hret := bioExecPCs_ret_at 0x0e1e (by decide) hldP hntL hnpL hpcL
  have hexAll := (hexP.trans hexL).trans hret
  have hpcEq : ([0x0dbc#32, 0x0dbe#32, 0x0dc0#32, 0x0dc2#32] ++ divstepsLoopPCs n) ++ [0x0e1e#32] =
      divstepsNPCs n := rfl
  rw [hpcEq, hx1L] at hexAll
  have hmulId : M.mul ⟨(1#32 : BitVec 32).toInt, (0#32 : BitVec 32).toInt,
      (0#32 : BitVec 32).toInt, (1#32 : BitVec 32).toInt⟩ = M := by
    cases M; simp [DivstepMat.mul]
  rw [hmulId] at huL hvL hqL hrL
  exact ⟨_, hexAll, hntL, hnpL, rfl, hx1L, hx2L, hgmL, hemL, hd',
    by dsimp only; omega, by dsimp only; omega,
    huL, hvL, hqL, hrL, by simpa using huvL, by simpa using hqrL⟩

end

/-! ## `sg_mac_tail` (`0x0e34`) & `sg_mac_u` (`0x0e20`) -/

private theorem sg_mac_tail_arith (lo0 hi0 lo1 hi1 cin : BitVec 32)
    (hB : -2 ^ 31 ≤ hi0.toInt + hi1.toInt + (if cin.toInt < 0 then -1 else 0) ∧
      hi0.toInt + hi1.toInt + (if cin.toInt < 0 then -1 else 0) + 2 < 2 ^ 31) :
    let s1 := lo0 + lo1
    let c1 : BitVec 32 := if s1.ult lo1 then 1#32 else 0#32
    let loOut := s1 + cin
    let c2 : BitVec 32 := if loOut.ult cin then 1#32 else 0#32
    let hiOut := cin.sshiftRight 31 + (hi0 + hi1) + c1 + c2
    (loOut.toNat : Int) + 2 ^ 32 * hiOut.toInt =
      ((lo0.toNat : Int) + 2 ^ 32 * hi0.toInt) +
      ((lo1.toNat : Int) + 2 ^ 32 * hi1.toInt) + cin.toInt := by
  dsimp only
  have hc1 := bv32_add_carry_eq lo0 lo1
  have hc2 := bv32_add_carry_eq (lo0 + lo1) cin
  have hsr := bv32_srai31 cin
  have hcinEq : (cin.toNat : Int) + 2 ^ 32 * (if cin.toInt < 0 then -1 else 0) = cin.toInt := by
    rw [BitVec.toInt_eq_toNat_cond]; have := cin.isLt; split <;> omega
  have hsrI : (cin.sshiftRight 31).toInt = if cin.toInt < 0 then -1 else 0 := by
    rw [hsr]; split <;> rfl
  have hc1I : (if (lo0 + lo1).ult lo1 then (1#32 : BitVec 32) else 0#32).toInt =
      if (lo0 + lo1).ult lo1 then 1 else 0 := by split <;> rfl
  have hc2I : (if (lo0 + lo1 + cin).ult cin then (1#32 : BitVec 32) else 0#32).toInt =
      if (lo0 + lo1 + cin).ult cin then 1 else 0 := by split <;> rfl
  have hhi01 : (hi0 + hi1).toInt = hi0.toInt + hi1.toInt := by
    have := hi0.le_toInt; have := hi0.toInt_lt; have := hi1.le_toInt; have := hi1.toInt_lt
    -- Use hiOut directly via BitVec.toInt_add + bmod
    rw [BitVec.toInt_add]
    have hsum : -2 ^ 31 ≤ hi0.toInt + hi1.toInt ∧ hi0.toInt + hi1.toInt < 2 ^ 31 := by
      split at hB <;> omega
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hhiS1 : (cin.sshiftRight 31 + (hi0 + hi1)).toInt =
      (if cin.toInt < 0 then -1 else 0) + (hi0.toInt + hi1.toInt) := by
    rw [bv32_toInt_add_of_bounds (by rw [hsrI, hhi01]; omega) (by rw [hsrI, hhi01]; omega), hsrI,
      hhi01]
  have hc1Le : (0 : Int) ≤ (if (lo0 + lo1).ult lo1 then 1 else 0) ∧
      (if (lo0 + lo1).ult lo1 then 1 else 0) ≤ 1 := by split <;> decide
  have hc2Le : (0 : Int) ≤ (if (lo0 + lo1 + cin).ult cin then 1 else 0) ∧
      (if (lo0 + lo1 + cin).ult cin then 1 else 0) ≤ 1 := by split <;> decide
  have hhiS2 : (cin.sshiftRight 31 + (hi0 + hi1) +
      (if (lo0 + lo1).ult lo1 then 1#32 else 0#32)).toInt =
      (if cin.toInt < 0 then -1 else 0) + hi0.toInt + hi1.toInt +
        (if (lo0 + lo1).ult lo1 then 1 else 0) := by
    rw [bv32_toInt_add_of_bounds (by rw [hhiS1, hc1I]; omega) (by rw [hhiS1, hc1I]; omega),
      hhiS1, hc1I]; omega
  have hhiS3 : (cin.sshiftRight 31 + (hi0 + hi1) +
      (if (lo0 + lo1).ult lo1 then 1#32 else 0#32) +
      (if (lo0 + lo1 + cin).ult cin then 1#32 else 0#32)).toInt =
      (if cin.toInt < 0 then -1 else 0) + hi0.toInt + hi1.toInt +
        (if (lo0 + lo1).ult lo1 then 1 else 0) + (if (lo0 + lo1 + cin).ult cin then 1 else 0) := by
    rw [bv32_toInt_add_of_bounds (by rw [hhiS2, hc2I]; omega) (by rw [hhiS2, hc2I]; omega),
      hhiS2, hc2I]
  rw [hhiS3]
  cases h1 : (lo0 + lo1).ult lo1 <;> cases h2 : (lo0 + lo1 + cin).ult cin <;>
    simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] at hc1 hc2 ⊢ <;> omega

@[expose] public section

/-- Machine-code specification of `sg_mac_tail` (`0x0e34`). -/
theorem sg_mac_tail_spec {c : BioCoreState} {sh : BioSharedState}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0e34#32)
    (hB : -2 ^ 31 ≤ c.regs.X3.toInt + c.regs.X4.toInt + (if c.regs.X5.toInt < 0 then -1 else 0) ∧
      c.regs.X3.toInt + c.regs.X4.toInt + (if c.regs.X5.toInt < 0 then -1 else 0) + 2 < 2 ^ 31) :
    ∃ c',
      BioExecPCs sgMacTailPCs c sh c' sh ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧
      c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = c.regs.X2 ∧
      c'.regs.X6 = c.regs.X6 ∧ c'.regs.X7 = c.regs.X7 ∧
      c'.regs.X8 = c.regs.X8 ∧ c'.regs.X9 = c.regs.X9 ∧ c'.regs.X10 = c.regs.X10 ∧
      c'.regs.X11 = c.regs.X11 + 4#32 ∧ c'.regs.X12 = c.regs.X12 + 4#32 ∧
      c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      (c'.regs.X15.toNat : Int) + 2 ^ 32 * c'.regs.X5.toInt =
        ((c.regs.X15.toNat : Int) + 2 ^ 32 * c.regs.X3.toInt) +
        ((c.regs.X13.toNat : Int) + 2 ^ 32 * c.regs.X4.toInt) + c.regs.X5.toInt := by
  rcases c with ⟨pc0, ⟨x1, x2, hi0, hi1, cin, x6, x7, s0, s1, a0, a1, a2, lo1, x14, lo0⟩, gm, em,
    tr, pw⟩
  dsimp only at hnt hnp hpc hB
  subst tr; subst pw; subst pc0
  let cIn : BioCoreState :=
    ⟨0x0e34#32, ⟨x1, x2, hi0, hi1, cin, x6, x7, s0, s1, a0, a1, a2, lo1, x14, lo0⟩, gm, em, false,
      none⟩
  obtain ⟨hex1, hld1, _, _, _⟩ :=
    bioExecPCs_of_slBlock 6 0x0e34 sgMacTail1Ops cIn sh sgMacTail1_dec hload rfl rfl rfl
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  dsimp only [cIn, sgMacTail1Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp, evalImmOp,
    BioRegs.set, BioRegs.get, List.map] at hex1 hld1
  simp only [i64_4_w32] at hex1 hld1
  have hpc1 : ((0x0e34#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32) = 0x0e44#32 := rfl
  rw [hpc1] at hex1
  let s1w := lo0 + lo1
  let c1 : BitVec 32 := if s1w.ult lo1 then 1#32 else 0#32
  let loOut := s1w + cin
  let c2 : BitVec 32 := if loOut.ult cin then 1#32 else 0#32
  let cMid : BioCoreState :=
    ⟨0x0e44#32, ⟨x1, x2, hi0, hi1, cin, x6, x7, s0, s1, a0, a1 + 4#32, a2 + 4#32, c1, c2, loOut⟩,
      gm, em, false, none⟩
  obtain ⟨hex2, hld2, _, _, _⟩ :=
    bioExecPCs_of_slBlock 5 0x0e44 sgMacTail2Ops cMid sh sgMacTail2_dec hld1 rfl rfl rfl
      ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  dsimp only [cMid, sgMacTail2Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp, evalImmOp,
    BioRegs.set, BioRegs.get, List.map] at hex2 hld2
  simp only [i64_31_nat] at hex2 hld2
  have hpc2 : ((0x0e44#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 2#32 + 2#32) = 0x0e50#32 := rfl
  rw [hpc2] at hex2
  have hexAll := (hex1.trans hex2).trans (bioExecPCs_ret_at 0x0e50 (by decide) hld2 rfl rfl rfl)
  have hpcEq : ([0x0e34#32, 0x0e36#32, 0x0e38#32, 0x0e3c#32, 0x0e3e#32, 0x0e40#32] ++
      [0x0e44#32, 0x0e48#32, 0x0e4a#32, 0x0e4c#32, 0x0e4e#32]) ++ [0x0e50#32] = sgMacTailPCs := rfl
  rw [hpcEq] at hexAll
  exact ⟨_, hexAll, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    sg_mac_tail_arith lo0 hi0 lo1 hi1 cin hB⟩

/-- Machine-code specification of `sg_mac_u` (`0x0e20`): signed-by-unsigned dual MAC step for
`|u| + |v| ≤ 2^30` and `|t0| ≤ 2^30`. Preserves `|t0'| ≤ 2^30` and all memory/FIFOs. -/
theorem sg_mac_u_spec {c : BioCoreState} {sh : BioSharedState}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0e20#32)
    (ha1Hi : c.regs.X11.toNat < 0x1000) (ha1Al : c.regs.X11.toNat % 4 = 0)
    (ha2Hi : c.regs.X12.toNat < 0x1000) (ha2Al : c.regs.X12.toNat % 4 = 0)
    (huvB : c.regs.X8.toInt.natAbs + c.regs.X9.toInt.natAbs ≤ 2 ^ 30)
    (ht0B : c.regs.X5.toInt.natAbs ≤ 2 ^ 30) :
    let w1 := (sh.imems.get 0).readWord (c.regs.X11.extractLsb' 2 10)
    let w2 := (sh.imems.get 0).readWord (c.regs.X12.extractLsb' 2 10)
    ∃ c',
      BioExecPCs sgMacUPCs c sh c' sh ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧
      c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = c.regs.X2 ∧
      c'.regs.X6 = c.regs.X6 ∧ c'.regs.X7 = c.regs.X7 ∧
      c'.regs.X8 = c.regs.X8 ∧ c'.regs.X9 = c.regs.X9 ∧ c'.regs.X10 = c.regs.X10 ∧
      c'.regs.X11 = c.regs.X11 + 4#32 ∧ c'.regs.X12 = c.regs.X12 + 4#32 ∧
      c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      c'.regs.X5.toInt.natAbs ≤ 2 ^ 30 ∧
      (c'.regs.X15.toNat : Int) + 2 ^ 32 * c'.regs.X5.toInt =
        c.regs.X8.toInt * (w1.toNat : Int) + c.regs.X9.toInt * (w2.toNat : Int) + c.regs.X5.toInt :=
          by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, cin, x6, x7, u, v, a0, a1, a2, x13, x14, x15⟩, gm, em, tr,
    pw⟩
  rcases sh with ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
  dsimp only [v4_get0] at hnt hnp hpc ha1Hi ha1Al ha2Hi ha2Al huvB ht0B
  subst tr; subst pw; subst pc0
  let cIn : BioCoreState :=
    ⟨0x0e20#32, ⟨x1, x2, x3, x4, cin, x6, x7, u, v, a0, a1, a2, x13, x14, x15⟩, gm, em, false, none⟩
  let shIn : BioSharedState := ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
  have hpreH : SLBlockPre sgMacHeadOps cIn shIn := by
    dsimp only [cIn, shIn, sgMacHeadOps, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
      evalBinOp, evalImmOp, BioRegs.get, BioRegs.set]
    simp only [i64_0_w32, BitVec.add_zero]
    exact ⟨⟨ha1Hi, ha1Al⟩, ⟨ha2Hi, ha2Al⟩, trivial, trivial, trivial, trivial, trivial⟩
  obtain ⟨hexH, hldH, _, _, _⟩ :=
    bioExecPCs_of_slBlock 6 0x0e20 sgMacHeadOps cIn shIn sgMacHead_dec hload rfl rfl rfl hpreH
  dsimp only [cIn, shIn, sgMacHeadOps, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
    evalImmOp,
    BioRegs.set, BioRegs.get, List.map] at hexH hldH
  simp only [v4_get0, i64_0_w32, BitVec.add_zero] at hexH hldH
  have hpcH : ((0x0e20#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 4#32) = 0x0e34#32 := rfl
  rw [hpcH] at hexH
  let w1 := im0.readWord (a1.extractLsb' 2 10)
  let w2 := im0.readWord (a2.extractLsb' 2 10)
  have hm1 := bv32_mul_mulhsu_eq u w1
  have hm2 := bv32_mul_mulhsu_eq v w2
  have hw1Lt := w1.isLt; have hw2Lt := w2.isLt
  have hlo1Lt := (u * w1).isLt; have hlo2Lt := (v * w2).isLt
  have hhi1B : -((u.toInt.natAbs : Int)) ≤ (Kraken.RISCV.rvMulhsu u w1).toInt ∧
      (Kraken.RISCV.rvMulhsu u w1).toInt ≤ (u.toInt.natAbs : Int) := by
    have hprod1 : -((u.toInt.natAbs : Int) * (2 ^ 32 - 1)) ≤ u.toInt * (w1.toNat : Int) ∧
        u.toInt * (w1.toNat : Int) ≤ (u.toInt.natAbs : Int) * (2 ^ 32 - 1) := by
      have h1 : -(u.toInt.natAbs : Int) ≤ u.toInt ∧ u.toInt ≤ (u.toInt.natAbs : Int) := by omega
      have h2 := Int.mul_le_mul_of_nonneg_right h1.1 (by omega : (0 : Int) ≤ w1.toNat)
      have h3 := Int.mul_le_mul_of_nonneg_right h1.2 (by omega : (0 : Int) ≤ w1.toNat)
      have h4 := Int.mul_le_mul_of_nonneg_left (by omega : (w1.toNat : Int) ≤ 2 ^ 32 - 1)
        (by omega : (0 : Int) ≤ u.toInt.natAbs)
      rw [Int.neg_mul] at h2; omega
    omega
  have hhi2B : -((v.toInt.natAbs : Int)) ≤ (Kraken.RISCV.rvMulhsu v w2).toInt ∧
      (Kraken.RISCV.rvMulhsu v w2).toInt ≤ (v.toInt.natAbs : Int) := by
    have hprod2 : -((v.toInt.natAbs : Int) * (2 ^ 32 - 1)) ≤ v.toInt * (w2.toNat : Int) ∧
        v.toInt * (w2.toNat : Int) ≤ (v.toInt.natAbs : Int) * (2 ^ 32 - 1) := by
      have h1 : -(v.toInt.natAbs : Int) ≤ v.toInt ∧ v.toInt ≤ (v.toInt.natAbs : Int) := by omega
      have h2 := Int.mul_le_mul_of_nonneg_right h1.1 (by omega : (0 : Int) ≤ w2.toNat)
      have h3 := Int.mul_le_mul_of_nonneg_right h1.2 (by omega : (0 : Int) ≤ w2.toNat)
      have h4 := Int.mul_le_mul_of_nonneg_left (by omega : (w2.toNat : Int) ≤ 2 ^ 32 - 1)
        (by omega : (0 : Int) ≤ v.toInt.natAbs)
      rw [Int.neg_mul] at h2; omega
    omega
  let cMid : BioCoreState :=
    ⟨0x0e34#32, ⟨x1, x2, Kraken.RISCV.rvMulhsu u w1, Kraken.RISCV.rvMulhsu v w2, cin, x6, x7,
      u, v, a0, a1, a2, v * w2, w2, u * w1⟩, gm, em, false, none⟩
  obtain ⟨c', hexT, hnt', hnp', hpc', hx1', hx2', hx6', hx7', hx8', hx9', hx10', hx11', hx12',
    hgm', hem', hEqT⟩ := sg_mac_tail_spec (c := cMid) (sh := shIn) hldH rfl rfl rfl (by
    dsimp only [cMid]; split <;> omega)
  dsimp only [cMid] at hpc' hx1' hx2' hx6' hx7' hx8' hx9' hx10' hx11' hx12' hgm' hem' hEqT
  have hEq : (c'.regs.X15.toNat : Int) + 2 ^ 32 * c'.regs.X5.toInt =
      u.toInt * (w1.toNat : Int) + v.toInt * (w2.toNat : Int) + cin.toInt := by
    rw [hEqT, hm1, hm2]
  have hcoutB : c'.regs.X5.toInt.natAbs ≤ 2 ^ 30 := by
    have hloO := c'.regs.X15.isLt
    have hsumB : -(2 ^ 30 * (2 ^ 32 - 1) : Int) ≤
      u.toInt * (w1.toNat : Int) + v.toInt * (w2.toNat : Int) ∧
        u.toInt * (w1.toNat : Int) + v.toInt * (w2.toNat : Int) ≤ 2 ^ 30 * (2 ^ 32 - 1) := by
      have h1 : -(u.toInt.natAbs : Int) ≤ u.toInt ∧ u.toInt ≤ (u.toInt.natAbs : Int) := by omega
      have h2 : -(v.toInt.natAbs : Int) ≤ v.toInt ∧ v.toInt ≤ (v.toInt.natAbs : Int) := by omega
      have h3 := Int.mul_le_mul_of_nonneg_right h1.1 (by omega : (0 : Int) ≤ w1.toNat)
      have h4 := Int.mul_le_mul_of_nonneg_right h1.2 (by omega : (0 : Int) ≤ w1.toNat)
      have h5 := Int.mul_le_mul_of_nonneg_right h2.1 (by omega : (0 : Int) ≤ w2.toNat)
      have h6 := Int.mul_le_mul_of_nonneg_right h2.2 (by omega : (0 : Int) ≤ w2.toNat)
      have h7 := Int.mul_le_mul_of_nonneg_left (by omega : (w1.toNat : Int) ≤ 2 ^ 32 - 1)
        (by omega : (0 : Int) ≤ u.toInt.natAbs)
      have h8 := Int.mul_le_mul_of_nonneg_left (by omega : (w2.toNat : Int) ≤ 2 ^ 32 - 1)
        (by omega : (0 : Int) ≤ v.toInt.natAbs)
      rw [Int.neg_mul] at h3 h5
      have h9 : ((u.toInt.natAbs : Int) + (v.toInt.natAbs : Int)) * (2 ^ 32 - 1) ≤
        2 ^ 30 * (2 ^ 32 - 1) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by decide)
      rw [Int.add_mul] at h9; omega
    omega
  exact ⟨c', hexH.trans hexT, hnt', hnp', hpc', hx1', hx2', hx6', hx7', hx8', hx9', hx10',
    hx11', hx12', hgm', hem', hcoutB, hEq⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
