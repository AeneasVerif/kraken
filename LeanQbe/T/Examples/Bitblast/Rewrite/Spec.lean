/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.BVProgInit
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.Bvp1
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.Rules

/-!
# `Bitblast.Rewrite.Spec`: `BVP1` Word-Level Rewriter & KnownBits Specification

Pure semantic definitions and soundness theorems (`<= std3`, `0` `sorry`) for:
1. 64-bit `BitVec` helpers (`mask64`, `modInv64`, `isPow2_64`, `ctz64`, `clzW`, `cpopW`, `revW`,
   `rotlW`, `rotrW`, `ashrW`).
2. Sound KnownBits `(known0, known1)` abstract domain (`KnownBitsSound`) with exact transfer
   lemmas for `const`, `not`, `and`, `or`, `xor`, `add` (monotone carry-bounds formula),
   `extract`, `append`, `mul` trailing-zeros, constant folding, `eq`/`ult`/`getLsbD` folding,
   and bit-mask absorption.
3. All Bitwuzla/Boolector algebraic, bitwise, shift, slice, pow2 `mul`/`udiv`/`umod`, odd-const
   modular-inverse cancellation, equality cancellation, and boolean/`ite` rewrite equivalence
   lemmas.
4. `BVP1` output DAG invariant (`OutDagInv`) and top-level `bvp1_rewrite_bytes` semantic
   equivalence contract (`rewriteBytesSpec`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Rewrite

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Src

public section

/-! ## 1. 64-Bit Helper Mirrors & Arithmetic Lemmas -/

/-- Low `min(w, 64)` bit mask (`0` when `w = 0`, `allOnes` when `w ≥ 64`). -/
@[expose] def mask64 (w : Nat) : BitVec 64 :=
  if w == 0 then 0#64
  else if 64 ≤ w then BitVec.allOnes 64
  else (1#64 <<< w) - 1#64

theorem mask64_getLsbD (w j : Nat) :
    (mask64 w).getLsbD j = decide (j < w ∧ j < 64) := by
  unfold mask64
  by_cases hw0 : w = 0
  · subst hw0; simp
  · simp only [beq_iff_eq, hw0, ↓reduceIte]
    by_cases hw64 : 64 ≤ w
    · simp only [hw64, ↓reduceIte, BitVec.getLsbD_allOnes]
      by_cases hj : j < 64 <;> simp [hj] <;> omega
    · simp only [hw64, ↓reduceIte]
      have hwlt : w < 64 := by omega
      have h1 : ((1#64 <<< w) - 1#64).toNat = 2 ^ w - 1 := by
        have hpow : 2 ^ w < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hwlt
        have hpos : 1 ≤ 2 ^ w := Nat.one_le_two_pow
        have hsh : (1#64 <<< w).toNat = 2 ^ w := by
          simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hpow]
        rw [BitVec.toNat_sub, hsh]
        simp only [BitVec.toNat_ofNat]
        omega
      rw [← BitVec.testBit_toNat, h1, Nat.testBit_two_pow_sub_one]
      by_cases hj : j < w
      · have hj64 : j < 64 := by omega
        simp [hj, hj64]
      · simp [hj]

theorem toNat_and_mask64 {w : Nat} (hw : w ≤ 64) (x : BitVec 64) :
    (x &&& mask64 w).toNat = x.toNat % 2 ^ w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [BitVec.testBit_toNat, BitVec.getLsbD_and, mask64_getLsbD, Nat.testBit_mod_two_pow]
  by_cases hi : i < w
  · have hi64 : i < 64 := by omega
    simp [hi, hi64, BitVec.testBit_toNat]
  · simp [hi]

theorem ofNat_and_mask64 {w : Nat} (hw : w ≤ 64) (x : BitVec 64) :
    BitVec.ofNat w (x &&& mask64 w).toNat = BitVec.ofNat w x.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp [toNat_and_mask64 hw]

theorem bv_toNat_lt_64 {w : Nat} (hw : w ≤ 64) (v : BitVec w) : v.toNat < 2 ^ 64 :=
  Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) hw)

theorem ofNat64_and_mask64 {w : Nat} (hw : w ≤ 64) (v : BitVec w) :
    (BitVec.ofNat 64 v.toNat &&& mask64 w) = BitVec.ofNat 64 v.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_and_mask64 hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bv_toNat_lt_64 hw v),
    Nat.mod_eq_of_lt v.isLt]

/-- 6-step Newton-Raphson multiplicative inverse modulo `2^64` for odd `a`. -/
@[expose] def modInv64 (a : BitVec 64) : BitVec 64 :=
  let i0 : BitVec 64 := 1#64
  let i1 := i0 * (2#64 - a * i0)
  let i2 := i1 * (2#64 - a * i1)
  let i3 := i2 * (2#64 - a * i2)
  let i4 := i3 * (2#64 - a * i3)
  let i5 := i4 * (2#64 - a * i4)
  i5 * (2#64 - a * i5)

private theorem bv64_nr_alg (a inv : BitVec 64) :
    a * (inv * (2#64 - a * inv)) - 1#64 = -((a * inv - 1#64) * (a * inv - 1#64)) := by
  have hl : a * (inv * (2#64 - a * inv)) = (a * inv) * (2#64 - a * inv) := by
    rw [← BitVec.mul_assoc]
  rw [hl]
  generalize a * inv = p
  have h1 : p * (2#64 - p) - 1#64 = p + p - p * p - 1#64 := by
    rw [BitVec.mul_sub]
    have h2 : p * 2#64 = p + p := by bv_omega
    rw [h2]
  have h2 : (p - 1#64) * (p - 1#64) = p * p - p - p + 1#64 := by
    have hsm : ∀ u v z : BitVec 64, (u - v) * z = u * z - v * z := fun u v z => by
      rw [BitVec.mul_comm, BitVec.mul_sub, BitVec.mul_comm z u, BitVec.mul_comm z v]
    rw [BitVec.mul_sub, hsm, hsm, BitVec.mul_one, BitVec.one_mul]
    bv_omega
  rw [h1, h2]
  bv_omega

private theorem nr_step_dvd {a inv : BitVec 64} {k : Nat}
    (hk : (2 ^ k) ∣ (a * inv - 1#64).toNat) :
    (2 ^ (2 * k)) ∣ (a * (inv * (2#64 - a * inv)) - 1#64).toNat ∨ 64 ≤ 2 * k := by
  have halg := bv64_nr_alg a inv
  by_cases h64 : 64 ≤ 2 * k
  · exact .inr h64
  · left
    rw [halg]
    obtain ⟨q, hq⟩ := hk
    let d := a * inv - 1#64
    have hmul_dvd : 2 ^ (2 * k) ∣ (d * d).toNat := by
      rw [BitVec.toNat_mul]
      change 2 ^ (2 * k) ∣ ((a * inv - 1#64).toNat * (a * inv - 1#64).toNat) % 2 ^ 64
      rw [hq]
      have hsq' : (2 ^ k * q) * (2 ^ k * q) = 2 ^ (2 * k) * (q * q) := by
        rw [Nat.two_mul, Nat.pow_add]
        calc (2 ^ k * q) * (2 ^ k * q)
            = 2 ^ k * (q * (2 ^ k * q)) := Nat.mul_assoc _ _ _
          _ = 2 ^ k * ((2 ^ k * q) * q) := by rw [Nat.mul_comm q (2 ^ k * q)]
          _ = 2 ^ k * (2 ^ k * (q * q)) := by rw [Nat.mul_assoc]
          _ = (2 ^ k * 2 ^ k) * (q * q) := (Nat.mul_assoc _ _ _).symm
      rw [hsq']
      have hdiv64 : 2 ^ (2 * k) ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
      exact (Nat.dvd_mod_iff hdiv64).mpr (Nat.dvd_mul_right _ _)
    change 2 ^ (2 * k) ∣ (-(d * d)).toNat
    rw [BitVec.toNat_neg]
    have hdiv64 : 2 ^ (2 * k) ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
    rcases hmul_dvd with ⟨m, hm⟩
    rcases hdiv64 with ⟨p, hp⟩
    have hle : (d * d).toNat ≤ 2 ^ 64 := Nat.le_of_lt (d * d).isLt
    by_cases hz : (d * d).toNat = 0
    · simp [hz]
    · have hlt : 2 ^ 64 - (d * d).toNat < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hlt, hp, hm, ← Nat.mul_sub_left_distrib]
      exact Nat.dvd_mul_right _ _

theorem modInv64_mul {a : BitVec 64} (hodd : (a &&& 1#64) = 1#64) :
    a * modInv64 a = 1#64 := by
  have h0 : (2 ^ 1) ∣ (a * 1#64 - 1#64).toNat := by
    have hlsb : a.toNat % 2 = 1 := by
      have h := congrArg BitVec.toNat hodd
      simp [BitVec.toNat_and] at h
      omega
    have h1 : (a * 1#64 - 1#64).toNat = a.toNat - 1 := by
      simp only [BitVec.mul_one, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have hpos : 1 ≤ a.toNat := by omega
      have hlt : a.toNat < 2 ^ 64 := a.isLt
      omega
    rw [h1]; omega
  let i0 : BitVec 64 := 1#64
  let i1 := i0 * (2#64 - a * i0)
  let i2 := i1 * (2#64 - a * i1)
  let i3 := i2 * (2#64 - a * i2)
  let i4 := i3 * (2#64 - a * i3)
  let i5 := i4 * (2#64 - a * i4)
  have h1 : (2 ^ 2) ∣ (a * i1 - 1#64).toNat := by
    rcases nr_step_dvd h0 with h | h
    · exact h
    · omega
  have h2 : (2 ^ 4) ∣ (a * i2 - 1#64).toNat := by
    rcases nr_step_dvd h1 with h | h
    · exact h
    · omega
  have h3 : (2 ^ 8) ∣ (a * i3 - 1#64).toNat := by
    rcases nr_step_dvd h2 with h | h
    · exact h
    · omega
  have h4 : (2 ^ 16) ∣ (a * i4 - 1#64).toNat := by
    rcases nr_step_dvd h3 with h | h
    · exact h
    · omega
  have h5 : (2 ^ 32) ∣ (a * i5 - 1#64).toNat := by
    rcases nr_step_dvd h4 with h | h
    · exact h
    · omega
  have h6 : a * (i5 * (2#64 - a * i5)) - 1#64 = 0#64 := by
    rw [bv64_nr_alg]
    rcases h5 with ⟨q, hq⟩
    have hzero : (a * i5 - 1#64) * (a * i5 - 1#64) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, hq]
      have hsq : (2 ^ 32 * q) * (2 ^ 32 * q) = 2 ^ 64 * (q * q) := by
        have h64 : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
        rw [h64]
        calc (2 ^ 32 * q) * (2 ^ 32 * q)
            = 2 ^ 32 * (q * (2 ^ 32 * q)) := Nat.mul_assoc _ _ _
          _ = 2 ^ 32 * ((2 ^ 32 * q) * q) := by rw [Nat.mul_comm q (2 ^ 32 * q)]
          _ = 2 ^ 32 * (2 ^ 32 * (q * q)) := by rw [Nat.mul_assoc]
          _ = (2 ^ 32 * 2 ^ 32) * (q * q) := (Nat.mul_assoc _ _ _).symm
      rw [hsq, Nat.mul_mod_right]; rfl
    rw [hzero]; rfl
  change a * (i5 * (2#64 - a * i5)) = 1#64
  bv_omega

/-- Check whether `x` is a non-zero power of 2. -/
@[expose] def isPow2_64 (x : BitVec 64) : Bool :=
  x != 0#64 && (x &&& (x - 1#64)) == 0#64

/-- Count trailing zeros of a 64-bit word (`0..64`). -/
@[expose] def ctz64Aux : Nat → BitVec 64 → Nat → Nat
  | 0, _, acc => acc
  | k + 1, x, acc =>
    if (x &&& 1#64) != 0#64 then acc
    else ctz64Aux k (x >>> 1) (acc + 1)

@[expose] def ctz64 (x : BitVec 64) : Nat :=
  if x == 0#64 then 64 else ctz64Aux 64 x 0

theorem ctz64Aux_le (k : Nat) (x : BitVec 64) (acc : Nat) :
    ctz64Aux k x acc ≤ acc + k := by
  induction k generalizing x acc with
  | zero => simp [ctz64Aux]
  | succ k ih =>
    unfold ctz64Aux
    split
    · omega
    · have := ih (x >>> 1) (acc + 1); omega

private theorem ctz64Aux_ge (k : Nat) (x : BitVec 64) (acc : Nat) :
    acc ≤ ctz64Aux k x acc := by
  induction k generalizing x acc with
  | zero => simp [ctz64Aux]
  | succ m ihm =>
    unfold ctz64Aux; split
    · omega
    · have := ihm (x >>> 1) (acc + 1); omega

theorem ctz64Aux_spec : ∀ (k : Nat) (x : BitVec 64) (acc : Nat),
    x.toNat < 2 ^ k → x ≠ 0#64 →
    let c := ctz64Aux k x acc - acc
    c < k ∧ x.toNat % 2 ^ c = 0 ∧ (x.toNat / 2 ^ c) % 2 = 1
  | 0, x, _, hlt, hne => by
    exfalso; apply hne; apply BitVec.eq_of_toNat_eq
    change x.toNat = 0; simp at hlt; omega
  | k + 1, x, acc, hlt, hne => by
    unfold ctz64Aux
    by_cases hodd : (x &&& 1#64) != 0#64
    · simp only [hodd, ↓reduceIte, Nat.sub_self, Nat.pow_zero, Nat.mod_one, Nat.div_one,
        true_and]
      have h1 : x.toNat % 2 = 1 := by
        simp only [bne_iff_ne, ne_eq] at hodd
        have : (x &&& 1#64).toNat ≠ 0 := fun hz => hodd (BitVec.eq_of_toNat_eq hz)
        simp [BitVec.toNat_and] at this; omega
      exact ⟨by omega, h1⟩
    · simp only [hodd, Bool.false_eq_true, ↓reduceIte]
      have heven : x.toNat % 2 = 0 := by
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hodd
        have := congrArg BitVec.toNat hodd
        simp [BitVec.toNat_and] at this; omega
      have hsh : (x >>> 1).toNat = x.toNat / 2 := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have hlt' : (x >>> 1).toNat < 2 ^ k := by
        rw [hsh, Nat.pow_succ] at *; omega
      have hne' : x >>> 1 ≠ 0#64 := by
        intro hz
        have h0 : (x >>> 1).toNat = 0 := by simpa using congrArg BitVec.toNat hz
        rw [hsh] at h0
        apply hne; apply BitVec.eq_of_toNat_eq; change x.toNat = 0; omega
      have ih := ctz64Aux_spec k (x >>> 1) (acc + 1) hlt' hne'
      have hge := ctz64Aux_ge k (x >>> 1) (acc + 1)
      let c' := ctz64Aux k (x >>> 1) (acc + 1) - (acc + 1)
      have hsub : ctz64Aux k (x >>> 1) (acc + 1) - acc = c' + 1 := by omega
      change ctz64Aux k (x >>> 1) (acc + 1) - acc < k + 1 ∧
        x.toNat % 2 ^ (ctz64Aux k (x >>> 1) (acc + 1) - acc) = 0 ∧
        (x.toNat / 2 ^ (ctz64Aux k (x >>> 1) (acc + 1) - acc)) % 2 = 1
      rw [hsub]
      refine ⟨by omega, ?_, ?_⟩
      · rw [Nat.pow_succ, Nat.mul_comm]
        have hdiv := ih.2.1
        rw [hsh] at hdiv
        have hx2 : x.toNat = 2 * (x.toNat / 2) := by omega
        rw [hx2, Nat.mul_mod_mul_left, hdiv, Nat.mul_zero]
      · rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, ← hsh]
        exact ih.2.2

theorem isPow2_64_eq_shl {x : BitVec 64} (hp : isPow2_64 x = true) :
    ctz64 x < 64 ∧ x.toNat = 2 ^ ctz64 x := by
  unfold isPow2_64 at hp
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hp
  rcases hp with ⟨hne, hand⟩
  have hctz : ctz64 x = ctz64Aux 64 x 0 := by
    unfold ctz64; simp [hne]
  rw [hctz]
  have hsp := ctz64Aux_spec 64 x 0 x.isLt hne
  simp only [Nat.sub_zero] at hsp
  rcases hsp with ⟨hlt, hmod, hodd⟩
  refine ⟨hlt, ?_⟩
  generalize ctz64Aux 64 x 0 = c at hlt hmod hodd ⊢
  have h1 : x.toNat = 2 ^ c * (x.toNat / 2 ^ c) := by
    have := Nat.div_add_mod x.toNat (2 ^ c); omega
  have hqpos : 1 ≤ x.toNat / 2 ^ c := by
    cases hq : x.toNat / 2 ^ c with
    | zero => rw [hq] at hodd; simp at hodd
    | succ _ => omega
  have hxpos : 1 ≤ x.toNat := by
    have hposc : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    have hmul : 1 * 1 ≤ 2 ^ c * (x.toNat / 2 ^ c) := Nat.mul_le_mul hposc hqpos
    omega
  have hsub : (x - 1#64).toNat = x.toNat - 1 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := x.isLt; omega
  by_cases hq1 : x.toNat / 2 ^ c = 1
  · rw [hq1, Nat.mul_one] at h1; exact h1
  · exfalso
    have hqge : 2 ≤ x.toNat / 2 ^ c := by omega
    have hdiv_pos : x.toNat / 2 ^ (c + 1) ≠ 0 := by
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]; omega
    have hbit_ex : ∃ m, (x.toNat / 2 ^ (c + 1)).testBit m = true := by
      apply Classical.byContradiction
      intro hall
      have hz : x.toNat / 2 ^ (c + 1) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        cases ht : (x.toNat / 2 ^ (c + 1)).testBit i
        · simp
        · exact absurd ⟨i, ht⟩ hall
      exact hdiv_pos hz
    obtain ⟨m, hm⟩ := hbit_ex
    have hj_x : x.toNat.testBit (c + 1 + m) = true := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_add, ← Nat.div_div_eq_div_mul]
      simpa [Nat.testBit, Nat.shiftRight_eq_div_pow] using hm
    have hdecomp : x.toNat - 1 = 2 ^ (c + 1) * (x.toNat / 2 ^ (c + 1)) + (2 ^ c - 1) := by
      have hposc : 1 ≤ 2 ^ c := Nat.one_le_two_pow
      have hd1 : x.toNat / 2 ^ c = 2 * ((x.toNat / 2 ^ c) / 2) + 1 := by omega
      have hd2 : (x.toNat / 2 ^ c) / 2 = x.toNat / 2 ^ (c + 1) := by
        rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      rw [hd2] at hd1
      have hmul : x.toNat = 2 ^ c * (2 * (x.toNat / 2 ^ (c + 1)) + 1) := by
        rw [← hd1]; exact h1
      have hpow : 2 ^ c * 2 = 2 ^ (c + 1) := (Nat.pow_succ 2 c).symm
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, hpow] at hmul
      omega
    have hj_xm1 : (x.toNat - 1).testBit (c + 1 + m) = true := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_add, ← Nat.div_div_eq_div_mul]
      have hdiv_eq : (x.toNat - 1) / 2 ^ (c + 1) = x.toNat / 2 ^ (c + 1) := by
        have hlt2 : 2 ^ c - 1 < 2 ^ (c + 1) := by
          rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := c); omega
        rw [hdecomp, Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
          Nat.div_eq_of_lt hlt2, Nat.zero_add]
      rw [hdiv_eq]
      simpa [Nat.testBit, Nat.shiftRight_eq_div_pow] using hm
    have hj_and : (x &&& (x - 1#64)).toNat.testBit (c + 1 + m) = true := by
      rw [BitVec.toNat_and, Nat.testBit_and, hsub, hj_x, hj_xm1]; rfl
    rw [hand] at hj_and
    simp at hj_and

/-! ## 2. KnownBits `(known0, known1)` Abstract Domain & Soundness -/

/-- Soundness of `(k0, k1)` bit masks for a `w`-bit bitvector `v`:
whenever `w ≤ 64`, every bit marked in `k0` is `0` in `v` and every bit marked in `k1` is `1`. -/
@[expose] def KnownBitsSound (w : Nat) (k0 k1 : BitVec 64) (v : BitVec w) : Prop :=
  w ≤ 64 → ∀ j < w,
    (k0.getLsbD j = true → v.getLsbD j = false) ∧
    (k1.getLsbD j = true → v.getLsbD j = true)

theorem kb_top (w : Nat) (v : BitVec w) : KnownBitsSound w 0#64 0#64 v := by
  intro _ j _
  simp

theorem kb_const {w : Nat} (c : BitVec 64) :
    KnownBitsSound w (~~~c &&& mask64 w) (c &&& mask64 w) (BitVec.ofNat w c.toNat) := by
  intro hw j hj
  have hj64 : j < 64 := by omega
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, mask64_getLsbD, hj, hj64, and_self,
    decide_true, Bool.and_true, BitVec.getLsbD_ofNat, BitVec.testBit_toNat, Bool.true_and]
  constructor
  · intro h; simp only [Bool.not_eq_true'] at h; exact h
  · intro h; exact h

theorem kb_not {w : Nat} {k0 k1 : BitVec 64} {v : BitVec w}
    (hv : KnownBitsSound w k0 k1 v) :
    KnownBitsSound w (k1 &&& mask64 w) (k0 &&& mask64 w) (~~~v) := by
  intro hw j hj
  have ⟨h0, h1⟩ := hv hw j hj
  have hj64 : j < 64 := by omega
  simp only [BitVec.getLsbD_and, mask64_getLsbD, hj, hj64, and_self, decide_true, Bool.and_true,
    BitVec.getLsbD_not]
  exact ⟨fun hk => by simp [h1 hk], fun hk => by simp [h0 hk]⟩

theorem kb_and {w : Nat} {k0a k1a k0b k1b : BitVec 64} {va vb : BitVec w}
    (ha : KnownBitsSound w k0a k1a va) (hb : KnownBitsSound w k0b k1b vb) :
    KnownBitsSound w ((k0a ||| k0b) &&& mask64 w) ((k1a &&& k1b) &&& mask64 w) (va &&& vb) := by
  intro hw j hj
  have ⟨ha0, ha1⟩ := ha hw j hj
  have ⟨hb0, hb1⟩ := hb hw j hj
  have hj64 : j < 64 := by omega
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, mask64_getLsbD, hj, hj64, and_self,
    decide_true, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_false_iff]
  constructor
  · rintro (h | h); exact .inl (ha0 h); exact .inr (hb0 h)
  · rintro ⟨h1, h2⟩; exact ⟨ha1 h1, hb1 h2⟩

theorem kb_or {w : Nat} {k0a k1a k0b k1b : BitVec 64} {va vb : BitVec w}
    (ha : KnownBitsSound w k0a k1a va) (hb : KnownBitsSound w k0b k1b vb) :
    KnownBitsSound w ((k0a &&& k0b) &&& mask64 w) ((k1a ||| k1b) &&& mask64 w) (va ||| vb) := by
  intro hw j hj
  have ⟨ha0, ha1⟩ := ha hw j hj
  have ⟨hb0, hb1⟩ := hb hw j hj
  have hj64 : j < 64 := by omega
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, mask64_getLsbD, hj, hj64, and_self,
    decide_true, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_false_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨ha0 h1, hb0 h2⟩
  · rintro (h | h); exact .inl (ha1 h); exact .inr (hb1 h)

theorem kb_xor {w : Nat} {k0a k1a k0b k1b : BitVec 64} {va vb : BitVec w}
    (ha : KnownBitsSound w k0a k1a va) (hb : KnownBitsSound w k0b k1b vb) :
    KnownBitsSound w
      (((k0a &&& k0b) ||| (k1a &&& k1b)) &&& mask64 w)
      (((k0a &&& k1b) ||| (k1a &&& k0b)) &&& mask64 w)
      (va ^^^ vb) := by
  intro hw j hj
  have ⟨ha0, ha1⟩ := ha hw j hj
  have ⟨hb0, hb1⟩ := hb hw j hj
  have hj64 : j < 64 := by omega
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, mask64_getLsbD, hj, hj64,
    and_self, decide_true, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp [ha0, ha1, hb0, hb1, h1, h2]
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp [ha0, ha1, hb0, hb1, h1, h2]

/-! ### Exact LLVM/Bitwuzla Monotone-Carry KnownBits Transfer for `ADD` -/

private theorem nat_le_of_testBit_imp {a b : Nat}
    (h : ∀ i, a.testBit i = true → b.testBit i = true) : a ≤ b := by
  -- Induction on max(a, b) via Nat.div 2
  suffices ∀ n a b, a < 2 ^ n → b < 2 ^ n →
      (∀ i, a.testBit i = true → b.testBit i = true) → a ≤ b by
    exact this (max a b + 1) a b
      (Nat.lt_of_le_of_lt (Nat.le_max_left a b)
        (Nat.lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self))
      (Nat.lt_of_le_of_lt (Nat.le_max_right a b)
        (Nat.lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self)) h
  intro n
  induction n with
  | zero => intro a b ha hb _; simp at ha hb; omega
  | succ n ih =>
    intro a b ha hb himp
    have hdiv : a / 2 ≤ b / 2 := by
      apply ih (a / 2) (b / 2)
      · rw [Nat.pow_succ] at ha; omega
      · rw [Nat.pow_succ] at hb; omega
      · intro i hi
        have := himp (i + 1)
        simp only [Nat.testBit_succ] at this
        exact this hi
    have h0 : a % 2 ≤ b % 2 := by
      by_cases ha0 : a % 2 = 0
      · omega
      · have ht : a.testBit 0 = true := by simp [Nat.testBit]; omega
        have hb0 := himp 0 ht
        simp [Nat.testBit] at hb0; omega
    omega

private theorem mod_two_pow_le_of_bits {a b k : Nat}
    (h : ∀ i < k, a.testBit i = true → b.testBit i = true) : a % 2 ^ k ≤ b % 2 ^ k := by
  apply nat_le_of_testBit_imp
  intro i hi
  rw [Nat.testBit_mod_two_pow] at hi ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi ⊢
  exact ⟨hi.1, h i hi.1 hi.2⟩

private theorem add_carry_bit_eq (x y : BitVec 64) (j : Nat) (hj : j < 64) :
    ((x ^^^ y) ^^^ (x + y)).getLsbD j = decide (2 ^ j ≤ x.toNat % 2 ^ j + y.toNat % 2 ^ j) := by
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_add hj]
  cases x.getLsbD j <;> cases y.getLsbD j <;>
    simp [BitVec.carry]

/-- Exact Bitwuzla/LLVM KnownBits `known0` for `ADD`. -/
@[expose] def kbAddK0 (w : Nat) (k0a k1a k0b k1b : BitVec 64) : BitVec 64 :=
  let m := mask64 w
  let minA := k1a &&& m
  let minB := k1b &&& m
  let maxA := ~~~k0a &&& m
  let maxB := ~~~k0b &&& m
  let cMin := ((minA ^^^ minB) ^^^ (minA + minB)) &&& m
  let cMax := ((maxA ^^^ maxB) ^^^ (maxA + maxB)) &&& m
  let ck0 := ~~~cMax &&& m
  let ck1 := cMin
  let x0 := ((k0a &&& k0b) ||| (k1a &&& k1b)) &&& m
  let x1 := ((k0a &&& k1b) ||| (k1a &&& k0b)) &&& m
  ((x0 &&& ck0) ||| (x1 &&& ck1)) &&& m

/-- Exact Bitwuzla/LLVM KnownBits `known1` for `ADD`. -/
@[expose] def kbAddK1 (w : Nat) (k0a k1a k0b k1b : BitVec 64) : BitVec 64 :=
  let m := mask64 w
  let minA := k1a &&& m
  let minB := k1b &&& m
  let maxA := ~~~k0a &&& m
  let maxB := ~~~k0b &&& m
  let cMin := ((minA ^^^ minB) ^^^ (minA + minB)) &&& m
  let cMax := ((maxA ^^^ maxB) ^^^ (maxA + maxB)) &&& m
  let ck0 := ~~~cMax &&& m
  let ck1 := cMin
  let x0 := ((k0a &&& k0b) ||| (k1a &&& k1b)) &&& m
  let x1 := ((k0a &&& k1b) ||| (k1a &&& k0b)) &&& m
  ((x0 &&& ck1) ||| (x1 &&& ck0)) &&& m

theorem kb_add {w : Nat} {k0a k1a k0b k1b : BitVec 64} {va vb : BitVec w}
    (ha : KnownBitsSound w k0a k1a va) (hb : KnownBitsSound w k0b k1b vb) :
    KnownBitsSound w (kbAddK0 w k0a k1a k0b k1b) (kbAddK1 w k0a k1a k0b k1b) (va + vb) := by
  intro hw j hj
  have hj64 : j < 64 := by omega
  let m := mask64 w
  let minA := k1a &&& m
  let minB := k1b &&& m
  let maxA := ~~~k0a &&& m
  let maxB := ~~~k0b &&& m
  have hminA_le : minA.toNat % 2 ^ j ≤ va.toNat % 2 ^ j := by
    apply mod_two_pow_le_of_bits
    intro i hi hbi
    rw [BitVec.testBit_toNat, BitVec.getLsbD_and, mask64_getLsbD] at hbi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbi
    rw [BitVec.testBit_toNat]
    exact (ha hw i (by omega)).2 hbi.1
  have hminB_le : minB.toNat % 2 ^ j ≤ vb.toNat % 2 ^ j := by
    apply mod_two_pow_le_of_bits
    intro i hi hbi
    rw [BitVec.testBit_toNat, BitVec.getLsbD_and, mask64_getLsbD] at hbi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbi
    rw [BitVec.testBit_toNat]
    exact (hb hw i (by omega)).2 hbi.1
  have hva_le : va.toNat % 2 ^ j ≤ maxA.toNat % 2 ^ j := by
    apply mod_two_pow_le_of_bits
    intro i hi hbi
    rw [BitVec.testBit_toNat] at hbi ⊢
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, mask64_getLsbD]
    have hiw : i < w := by omega
    have hi64 : i < 64 := by omega
    have hk0 : k0a.getLsbD i = false := by
      cases hk : k0a.getLsbD i
      · rfl
      · have := (ha hw i hiw).1 hk; rw [hbi] at this; cases this
    simp only [hiw, hi64, and_self, decide_true, Bool.and_true, hk0, Bool.not_false]
  have hvb_le : vb.toNat % 2 ^ j ≤ maxB.toNat % 2 ^ j := by
    apply mod_two_pow_le_of_bits
    intro i hi hbi
    rw [BitVec.testBit_toNat] at hbi ⊢
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, mask64_getLsbD]
    have hiw : i < w := by omega
    have hi64 : i < 64 := by omega
    have hk0 : k0b.getLsbD i = false := by
      cases hk : k0b.getLsbD i
      · rfl
      · have := (hb hw i hiw).1 hk; rw [hbi] at this; cases this
    simp only [hiw, hi64, and_self, decide_true, Bool.and_true, hk0, Bool.not_false]
  have hcarry_min : ((minA ^^^ minB) ^^^ (minA + minB)).getLsbD j = true →
      BitVec.carry j va vb false = true := by
    rw [add_carry_bit_eq _ _ j hj64, BitVec.carry]
    simp only [decide_eq_true_eq, Bool.toNat_false, Nat.add_zero]
    intro h; omega
  have hcarry_max : ((maxA ^^^ maxB) ^^^ (maxA + maxB)).getLsbD j = false →
      BitVec.carry j va vb false = false := by
    rw [add_carry_bit_eq _ _ j hj64, BitVec.carry]
    simp only [decide_eq_false_iff_not, Bool.toNat_false, Nat.add_zero]
    intro h; omega
  have hxor := kb_xor ha hb hw j hj
  rw [BitVec.getLsbD_add hj]
  have hsum : (va.getLsbD j ^^ (vb.getLsbD j ^^ BitVec.carry j va vb false)) =
      ((va ^^^ vb).getLsbD j ^^ BitVec.carry j va vb false) := by
    rw [BitVec.getLsbD_xor, Bool.xor_assoc]
  rw [hsum]
  dsimp only [kbAddK0, kbAddK1]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, mask64_getLsbD,
    hj, hj64, and_self, decide_true, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true']
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, mask64_getLsbD, hj, hj64, and_self,
    decide_true, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true] at hxor
  constructor
  · rintro (⟨hx0, hc0⟩ | ⟨hx1, hc1⟩)
    · rw [hxor.1 hx0, hcarry_max hc0.2]; rfl
    · rw [hxor.2 hx1, hcarry_min hc1]; rfl
  · rintro (⟨hx0, hc1⟩ | ⟨hx1, hc0⟩)
    · rw [hxor.1 hx0, hcarry_min hc1]; rfl
    · rw [hxor.2 hx1, hcarry_max hc0.2]; rfl

theorem kb_extract {w len start : Nat} {k0 k1 : BitVec 64} {v : BitVec w}
    (hw : w ≤ 64) (hv : KnownBitsSound w k0 k1 v) :
    let z :=
      if start ≥ w then mask64 len
      else
        let bz := if start < 64 then k0 >>> start else 0#64
        let avail := w - start
        (if avail < len then bz ||| (~~~mask64 avail) else bz) &&& mask64 len
    let o :=
      if start ≥ w then 0#64
      else
        let bo := if start < 64 then k1 >>> start else 0#64
        let avail := w - start
        (if avail < len then bo &&& mask64 avail else bo) &&& mask64 len
    KnownBitsSound len z o (BitVec.extractLsb' start len v) := by
  intro z o hlen j hj
  have hj64 : j < 64 := by omega
  rw [BitVec.getLsbD_extractLsb']
  simp only [hj, decide_true, Bool.true_and]
  by_cases hst : start ≥ w
  · simp only [z, o, hst, ↓reduceIte, mask64_getLsbD, hj, hj64, and_self, decide_true,
      BitVec.getLsbD_zero]
    exact ⟨fun _ => BitVec.getLsbD_of_ge v (start + j) (by omega), fun h => by cases h⟩
  · have hst64 : start < 64 := by omega
    simp only [z, o, hst, hst64, ↓reduceIte, BitVec.getLsbD_and, mask64_getLsbD, hj, hj64,
      and_self, decide_true, Bool.and_true]
    by_cases hin : start + j < w
    · have hlt_av : j < w - start := by omega
      have ⟨h0, h1⟩ := hv hw (start + j) hin
      constructor
      · intro hk
        split at hk
        · rw [BitVec.getLsbD_or, BitVec.getLsbD_not, mask64_getLsbD] at hk
          simp only [hlt_av, hj64, and_self, decide_true, Bool.not_true,
            BitVec.getLsbD_ushiftRight] at hk
          exact h0 (by simpa [Nat.add_comm] using hk)
        · rw [BitVec.getLsbD_ushiftRight] at hk
          exact h0 (by simpa [Nat.add_comm] using hk)
      · intro hk
        split at hk
        · rw [BitVec.getLsbD_and, mask64_getLsbD, BitVec.getLsbD_ushiftRight] at hk
          simp only [hlt_av, hj64, and_self, decide_true, Bool.and_true] at hk
          exact h1 (by simpa [Nat.add_comm] using hk)
        · rw [BitVec.getLsbD_ushiftRight] at hk
          exact h1 (by simpa [Nat.add_comm] using hk)
    · have hge : w ≤ start + j := by omega
      have hge_av : w - start < len := by omega
      have hnot_av : ¬ (j < w - start) := by omega
      constructor
      · intro _; exact BitVec.getLsbD_of_ge v (start + j) hge
      · intro hk
        simp only [hge_av, ↓reduceIte, BitVec.getLsbD_and, mask64_getLsbD, hnot_av, false_and,
          decide_false, Bool.and_false] at hk
        cases hk

theorem kb_append {lw rw_ w : Nat} (hw : w = lw + rw_)
    {k0h k1h k0l k1l : BitVec 64} {hi : BitVec lw} {lo : BitVec rw_}
    (hh : KnownBitsSound lw k0h k1h hi) (hl : KnownBitsSound rw_ k0l k1l lo) :
    let m := mask64 w
    let ml := mask64 rw_
    let hz := if rw_ < 64 then ((k0h &&& mask64 lw) <<< rw_) else 0#64
    let ho := if rw_ < 64 then ((k1h &&& mask64 lw) <<< rw_) else 0#64
    KnownBitsSound w ((hz ||| (k0l &&& ml)) &&& m) ((ho ||| (k1l &&& ml)) &&& m)
      (hw ▸ (hi ++ lo)) := by
  subst hw
  intro m ml hz ho hw64 j hj
  have hj64 : j < 64 := by omega
  have hlw64 : lw ≤ 64 := by omega
  have hrw64 : rw_ ≤ 64 := by omega
  rw [BitVec.getLsbD_append]
  simp only [m, ml, hz, ho, BitVec.getLsbD_and, BitVec.getLsbD_or, mask64_getLsbD, hj, hj64,
    and_self, decide_true, Bool.and_true, Bool.or_eq_true]
  by_cases hjr : j < rw_
  · by_cases hrw64lt : rw_ < 64
    · simp only [hjr, ↓reduceIte, hrw64lt, BitVec.getLsbD_shiftLeft,
        Bool.not_true, Bool.and_false, Bool.false_and, hj64, and_self,
        decide_true, Bool.and_true, Bool.false_eq_true, false_or]
      exact hl hrw64 j hjr
    · simp only [hjr, ↓reduceIte, hrw64lt, BitVec.getLsbD_zero, and_self,
        decide_true, Bool.and_true, Bool.false_eq_true, false_or]
      exact hl hrw64 j hjr
  · have hjl : j - rw_ < lw := by omega
    have hjl64 : j - rw_ < 64 := by omega
    have hrw_lt64 : rw_ < 64 := by omega
    simp only [hjr, ↓reduceIte, hrw_lt64, BitVec.getLsbD_shiftLeft,
      Bool.true_and, Bool.not_false, BitVec.getLsbD_and, mask64_getLsbD, hjl, hjl64, and_self,
      decide_true, Bool.and_true, false_and, decide_false, Bool.and_false, hj64,
      Bool.false_eq_true, or_false]
    exact hh hlw64 (j - rw_) hjl

/-! ## 3. KnownBits Folding & Constant Detection Lemmas -/

theorem kb_is_const {w : Nat} {k0 k1 : BitVec 64} {v : BitVec w}
    (hw : w ≤ 64) (hv : KnownBitsSound w k0 k1 v)
    (hfull : ((k0 ||| k1) &&& mask64 w) = mask64 w) :
    v = BitVec.ofNat w k1.toNat := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi64 : i < 64 := by omega
  have hf := congrArg (fun x => x.getLsbD i) hfull
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, mask64_getLsbD, hi, hi64, and_self,
    decide_true, Bool.and_true, Bool.or_eq_true] at hf
  have ⟨h0, h1⟩ := hv hw i hi
  rw [BitVec.getLsbD_ofNat, BitVec.testBit_toNat]
  simp only [hi, decide_true, Bool.true_and]
  cases hk1 : k1.getLsbD i
  · rcases hf with hk0 | hk1'
    · exact h0 hk0
    · rw [hk1] at hk1'; cases hk1'
  · exact h1 hk1

theorem kb_eq_false {w : Nat} {k0a k1a k0b k1b : BitVec 64} {va vb : BitVec w}
    (hw : w ≤ 64) (ha : KnownBitsSound w k0a k1a va) (hb : KnownBitsSound w k0b k1b vb)
    (hcon : (((k0a &&& k1b) ||| (k1a &&& k0b)) &&& mask64 w) ≠ 0#64) :
    (va == vb) = false := by
  cases h : (va == vb)
  · rfl
  · exfalso
    simp only [beq_iff_eq] at h
    subst h
    apply hcon
    apply BitVec.eq_of_getLsbD_eq
    intro i hi64
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, mask64_getLsbD, hi64, and_true,
      BitVec.getLsbD_zero]
    by_cases hiw : i < w
    · simp only [hiw, decide_true, Bool.and_true]
      have ⟨ha0, ha1⟩ := ha hw i hiw
      have ⟨hb0, hb1⟩ := hb hw i hiw
      cases hka0 : k0a.getLsbD i <;> cases hkb1 : k1b.getLsbD i <;>
      cases hka1 : k1a.getLsbD i <;> cases hkb0 : k0b.getLsbD i <;> simp_all
    · simp [hiw]

theorem kb_bounds {w : Nat} {k0 k1 : BitVec 64} {v : BitVec w}
    (hw : w ≤ 64) (hv : KnownBitsSound w k0 k1 v) :
    (k1 &&& mask64 w).toNat ≤ v.toNat ∧ v.toNat ≤ (~~~k0 &&& mask64 w).toNat := by
  constructor
  · apply nat_le_of_testBit_imp
    intro i hi
    rw [BitVec.testBit_toNat, BitVec.getLsbD_and, mask64_getLsbD] at hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    rw [BitVec.testBit_toNat]
    exact (hv hw i hi.2.1).2 hi.1
  · apply nat_le_of_testBit_imp
    intro i hi
    rw [BitVec.testBit_toNat] at hi ⊢
    have hiw : i < w := by
      apply Classical.byContradiction; intro hge
      have := BitVec.getLsbD_of_ge v i (by omega)
      rw [hi] at this; cases this
    have hi64 : i < 64 := by omega
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, mask64_getLsbD]
    have hk0 : k0.getLsbD i = false := by
      cases hk : k0.getLsbD i
      · rfl
      · have := (hv hw i hiw).1 hk; rw [hi] at this; cases this
    simp only [hiw, hi64, and_self, decide_true, Bool.and_true, hk0, Bool.not_false]

theorem kb_ult_true {w : Nat} {k0a k1a k0b k1b : BitVec 64} {va vb : BitVec w}
    (hw : w ≤ 64) (ha : KnownBitsSound w k0a k1a va) (hb : KnownBitsSound w k0b k1b vb)
    (hlt : (~~~k0a &&& mask64 w).toNat < (k1b &&& mask64 w).toNat) :
    BitVec.ult va vb = true := by
  have ⟨_, ha_hi⟩ := kb_bounds hw ha
  have ⟨hb_lo, _⟩ := kb_bounds hw hb
  simp only [BitVec.ult, decide_eq_true_eq]
  omega

theorem kb_ult_false {w : Nat} {k0a k1a k0b k1b : BitVec 64} {va vb : BitVec w}
    (hw : w ≤ 64) (ha : KnownBitsSound w k0a k1a va) (hb : KnownBitsSound w k0b k1b vb)
    (hge : (~~~k0b &&& mask64 w).toNat ≤ (k1a &&& mask64 w).toNat) :
    BitVec.ult va vb = false := by
  have ⟨ha_lo, _⟩ := kb_bounds hw ha
  have ⟨_, hb_hi⟩ := kb_bounds hw hb
  simp only [BitVec.ult, decide_eq_false_iff_not]
  omega

theorem kb_and_absorb {w : Nat} {k0 k1 c : BitVec 64} {v : BitVec w}
    (hw : w ≤ 64) (hv : KnownBitsSound w k0 k1 v)
    (h : ((c ||| k0) &&& mask64 w) = mask64 w) :
    v &&& BitVec.ofNat w c.toNat = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi64 : i < 64 := by omega
  have hf := congrArg (fun x => x.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, mask64_getLsbD, hi, hi64, and_self,
    decide_true, Bool.and_true, Bool.or_eq_true] at hf
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.testBit_toNat]
  simp only [hi, decide_true, Bool.true_and]
  rcases hf with hc | hk0
  · simp [hc]
  · simp [(hv hw i hi).1 hk0]

theorem kb_or_absorb {w : Nat} {k0 k1 c : BitVec 64} {v : BitVec w}
    (hw : w ≤ 64) (hv : KnownBitsSound w k0 k1 v)
    (h : ((c &&& ~~~k1) &&& mask64 w) = 0#64) :
    v ||| BitVec.ofNat w c.toNat = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi64 : i < 64 := by omega
  have hf := congrArg (fun x => x.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, mask64_getLsbD, hi, hi64, and_self,
    decide_true, Bool.and_true, BitVec.getLsbD_zero] at hf
  rw [BitVec.getLsbD_or, BitVec.getLsbD_ofNat, BitVec.testBit_toNat]
  simp only [hi, decide_true, Bool.true_and]
  cases hc : c.getLsbD i
  · simp
  · rw [hc, Bool.true_and] at hf
    have hk1 : k1.getLsbD i = true := by
      cases hk : k1.getLsbD i <;> simp [hk] at hf; rfl
    simp [(hv hw i hi).2 hk1]

/-! ## 4. Algebraic, Bitwise, Shift, Div, Slice, Eq & ITE Rewrite Soundness Lemmas -/

theorem rw_not_not {w : Nat} (x : BitVec w) : ~~~(~~~x) = x := BitVec.not_not

theorem rw_and_zero {w : Nat} (x : BitVec w) : x &&& 0#w = 0#w := BitVec.and_zero
theorem rw_and_allOnes {w : Nat} (x : BitVec w) : x &&& BitVec.allOnes w = x := BitVec.and_allOnes
theorem rw_and_self {w : Nat} (x : BitVec w) : x &&& x = x := BitVec.and_self
theorem rw_and_not_self {w : Nat} (x : BitVec w) : x &&& ~~~x = 0#w := BitVec.and_not_self x
theorem rw_and_or_absorb {w : Nat} (x y : BitVec w) : x &&& (x ||| y) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i _; simp; cases x.getLsbD i <;> simp

theorem rw_or_zero {w : Nat} (x : BitVec w) : x ||| 0#w = x := BitVec.or_zero
theorem rw_or_allOnes {w : Nat} (x : BitVec w) : x ||| BitVec.allOnes w = BitVec.allOnes w :=
  BitVec.or_allOnes
theorem rw_or_self {w : Nat} (x : BitVec w) : x ||| x = x := BitVec.or_self
theorem rw_or_not_self {w : Nat} (x : BitVec w) : x ||| ~~~x = BitVec.allOnes w :=
  BitVec.or_not_self x
theorem rw_or_and_absorb {w : Nat} (x y : BitVec w) : x ||| (x &&& y) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i _; simp; cases x.getLsbD i <;> simp

theorem rw_xor_zero {w : Nat} (x : BitVec w) : x ^^^ 0#w = x := BitVec.xor_zero
theorem rw_xor_allOnes {w : Nat} (x : BitVec w) : x ^^^ BitVec.allOnes w = ~~~x :=
  BitVec.xor_allOnes
theorem rw_xor_self {w : Nat} (x : BitVec w) : x ^^^ x = 0#w := BitVec.xor_self
theorem rw_xor_not_self {w : Nat} (x : BitVec w) : x ^^^ ~~~x = BitVec.allOnes w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
theorem rw_xor_cancel_right {w : Nat} (x y : BitVec w) : (x ^^^ y) ^^^ y = x := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem bv_add_neg_self {w : Nat} (x : BitVec w) : x + -x = 0#w := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

theorem rw_add_zero {w : Nat} (x : BitVec w) : x + 0#w = x := BitVec.add_zero x
theorem rw_add_not_self {w : Nat} (x : BitVec w) : x + ~~~x = BitVec.allOnes w := by
  have hneg : -x = ~~~x + 1#w := BitVec.neg_eq_not_add x
  have h0 : x + (~~~x + 1#w) = 0#w := by rw [← hneg, bv_add_neg_self]
  have hall : BitVec.allOnes w + 1#w = 0#w := by
    apply BitVec.eq_of_toNat_eq
    cases w with
    | zero => simp
    | succ n =>
      simp only [BitVec.toNat_add, BitVec.toNat_allOnes, BitVec.toNat_ofNat]
      have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
      have h1lt : 1 < 2 ^ (n + 1) := by
        rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := n); omega
      rw [Nat.mod_eq_of_lt h1lt, show 2 ^ (n + 1) - 1 + 1 = 2 ^ (n + 1) by omega, Nat.mod_self]
      rfl
  calc x + ~~~x = (x + ~~~x) + (1#w + BitVec.allOnes w) := by
        rw [BitVec.add_comm 1#w, hall, BitVec.add_zero]
    _ = ((x + ~~~x) + 1#w) + BitVec.allOnes w := by rw [← BitVec.add_assoc]
    _ = (x + (~~~x + 1#w)) + BitVec.allOnes w := by rw [BitVec.add_assoc x]
    _ = BitVec.allOnes w := by rw [h0, BitVec.zero_add]

theorem rw_add_neg_self {w : Nat} (x : BitVec w) : x + (~~~x + 1#w) = 0#w := by
  rw [← BitVec.neg_eq_not_add, bv_add_neg_self]

theorem rw_neg_neg {w : Nat} (x : BitVec w) : ~~~(~~~x + 1#w) + 1#w = x := by
  rw [← BitVec.neg_eq_not_add, ← BitVec.neg_eq_not_add, BitVec.neg_neg]

theorem rw_mul_zero {w : Nat} (x : BitVec w) : x * 0#w = 0#w := BitVec.mul_zero
theorem rw_mul_one {w : Nat} (x : BitVec w) : x * 1#w = x := BitVec.mul_one x
theorem rw_mul_allOnes {w : Nat} (x : BitVec w) : x * BitVec.allOnes w = ~~~x + 1#w := by
  rw [← BitVec.neg_eq_not_add]
  have hall : BitVec.allOnes w = -(1#w) := by
    apply BitVec.eq_of_toNat_eq
    cases w with
    | zero => simp
    | succ n =>
      simp only [BitVec.toNat_allOnes, BitVec.toNat_neg, BitVec.toNat_ofNat]
      have h1lt : 1 < 2 ^ (n + 1) := by
        rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := n); omega
      rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt (by omega)]
  rw [hall, BitVec.mul_neg, BitVec.mul_one]

theorem rw_mul_pow2_append {w k : Nat} (_hk0 : 0 < k) (hkw : k < w) (x : BitVec w) :
    x * BitVec.ofNat w (2 ^ k) =
      (show w = (w - k) + k by omega) ▸
        (BitVec.extractLsb' 0 (w - k) x ++ 0#k) := by
  have h1 : x * BitVec.ofNat w (2 ^ k) = x <<< k := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hkw)]
  rw [h1]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hcast : ∀ {a b : Nat} (h : a = b) (v : BitVec b) (j : Nat),
      (h ▸ v).getLsbD j = v.getLsbD j := by
    intro a b h v j; subst h; rfl
  rw [hcast (show w = (w - k) + k by omega), BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append]
  by_cases hik : i < k
  · simp [hik]
  · have hsub : i - k < w - k := by omega
    simp [hik, hi, hsub]

theorem rw_udiv_zero {w : Nat} (x : BitVec w) : x / 0#w = 0#w := BitVec.udiv_zero
theorem rw_umod_zero {w : Nat} (x : BitVec w) : x % 0#w = x := by
  apply BitVec.eq_of_toNat_eq; simp
theorem rw_udiv_one {w : Nat} (x : BitVec w) : x / 1#w = x := BitVec.udiv_one
theorem rw_umod_one {w : Nat} (x : BitVec w) : x % 1#w = 0#w := by
  apply BitVec.eq_of_toNat_eq
  cases w
  · have := x.isLt; simp at this; omega
  · simp
theorem rw_zero_udiv {w : Nat} (y : BitVec w) : 0#w / y = 0#w := by
  apply BitVec.eq_of_toNat_eq; simp
theorem rw_zero_umod {w : Nat} (y : BitVec w) : 0#w % y = 0#w := by
  apply BitVec.eq_of_toNat_eq; simp
theorem rw_umod_self {w : Nat} (x : BitVec w) : x % x = 0#w := by
  apply BitVec.eq_of_toNat_eq; simp

theorem rw_udiv_pow2_append {w k : Nat} (_hk0 : 0 < k) (hkw : k < w) (x : BitVec w) :
    x / BitVec.ofNat w (2 ^ k) =
      (show w = k + (w - k) by omega) ▸
        (0#k ++ BitVec.extractLsb' k (w - k) x) := by
  have h1 : x / BitVec.ofNat w (2 ^ k) = x >>> k := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hkw)]
  rw [h1]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hcast : ∀ {a b : Nat} (h : a = b) (v : BitVec b) (j : Nat),
      (h ▸ v).getLsbD j = v.getLsbD j := by
    intro a b h v j; subst h; rfl
  rw [hcast (show w = k + (w - k) by omega), BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
  by_cases hiw : i < w - k
  · simp [hiw]
  · simp [hiw, BitVec.getLsbD_of_ge x (k + i) (by omega)]

theorem rw_umod_pow2_append {w k : Nat} (_hk0 : 0 < k) (hkw : k < w) (x : BitVec w) :
    x % BitVec.ofNat w (2 ^ k) =
      (show w = (w - k) + k by omega) ▸
        (0#(w - k) ++ BitVec.extractLsb' 0 k x) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hcast : ∀ {a b : Nat} (h : a = b) (v : BitVec b) (j : Nat),
      (h ▸ v).getLsbD j = v.getLsbD j := by
    intro a b h v j; subst h; rfl
  rw [hcast (show w = (w - k) + k by omega), BitVec.getLsbD_append, ← BitVec.testBit_toNat,
    BitVec.toNat_umod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hkw), Nat.testBit_mod_two_pow]
  by_cases hik : i < k
  · simp [hik, BitVec.testBit_toNat]
  · simp [hik]

theorem rw_shl_const_append {w k : Nat} (hk0 : 0 < k) (hkw : k < w) (x : BitVec w)
    {nw : Nat} (s : BitVec nw) (hs : s.toNat = k) :
    x <<< s =
      (show w = (w - k) + k by omega) ▸
        (BitVec.extractLsb' 0 (w - k) x ++ 0#k) := by
  have h1 : x <<< s = x <<< k := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, hs]
  rw [h1]
  have h2 := rw_mul_pow2_append hk0 hkw x
  have h3 : x * BitVec.ofNat w (2 ^ k) = x <<< k := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hkw)]
  rw [← h3]; exact h2

theorem rw_ushr_const_append {w k : Nat} (hk0 : 0 < k) (hkw : k < w) (x : BitVec w)
    {nw : Nat} (s : BitVec nw) (hs : s.toNat = k) :
    x >>> s =
      (show w = k + (w - k) by omega) ▸
        (0#k ++ BitVec.extractLsb' k (w - k) x) := by
  have h1 : x >>> s = x >>> k := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ushiftRight, hs]
  rw [h1]
  have h2 := rw_udiv_pow2_append hk0 hkw x
  have h3 : x / BitVec.ofNat w (2 ^ k) = x >>> k := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hkw)]
  rw [← h3]; exact h2

theorem rw_extract_full {w : Nat} (x : BitVec w) : BitVec.extractLsb' 0 w x = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem rw_extract_ge {w start len : Nat} (h : w ≤ start) (x : BitVec w) :
    BitVec.extractLsb' start len x = 0#len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi, BitVec.getLsbD_of_ge x (start + i) (by omega)]

theorem rw_extract_extract {w s1 l1 s2 l2 : Nat} (h : s1 + l1 ≤ l2) (x : BitVec w) :
    BitVec.extractLsb' s1 l1 (BitVec.extractLsb' s2 l2 x) =
      BitVec.extractLsb' (s1 + s2) l1 x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hlt : s1 + i < l2 := by omega
  simp [hi, hlt, Nat.add_assoc, Nat.add_comm s1 s2]

theorem rw_extract_append_lo {lw rw_ w start len : Nat} (hw : w = lw + rw_)
    (h : start + len ≤ rw_) (hi : BitVec lw) (lo : BitVec rw_) :
    BitVec.extractLsb' start len (hw ▸ (hi ++ lo)) = BitVec.extractLsb' start len lo := by
  subst hw
  apply BitVec.eq_of_getLsbD_eq; intro i hii
  have hlt : start + i < rw_ := by omega
  simp [BitVec.getLsbD_append, hii, hlt]

theorem rw_extract_append_hi {lw rw_ w start len : Nat} (hw : w = lw + rw_)
    (h : rw_ ≤ start) (hi : BitVec lw) (lo : BitVec rw_) :
    BitVec.extractLsb' start len (hw ▸ (hi ++ lo)) = BitVec.extractLsb' (start - rw_) len hi := by
  subst hw
  apply BitVec.eq_of_getLsbD_eq; intro i hii
  have hge : ¬ (start + i < rw_) := by omega
  have hsub : start + i - rw_ = start - rw_ + i := by omega
  simp [BitVec.getLsbD_append, hii, hge, hsub]

theorem rw_extract_mul_lo {w len : Nat} (hle : len ≤ w) (x y : BitVec w) :
    BitVec.extractLsb' 0 len (x * y) =
      BitVec.extractLsb' 0 len x * BitVec.extractLsb' 0 len y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_mul]
  have hdvd : 2 ^ len ∣ 2 ^ w := Nat.pow_dvd_pow 2 hle
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mul_mod]

theorem rw_eq_add_cancel {w : Nat} (x y z : BitVec w) :
    ((x + y) == (x + z)) = (y == z) := by
  cases h : (y == z)
  · simp only [beq_eq_false_iff_ne] at h ⊢
    intro heq
    apply h
    have := congrArg (fun t => (-x) + t) heq
    have hnx : -x + x = 0#w := by rw [BitVec.add_comm, bv_add_neg_self]
    simpa [← BitVec.add_assoc, hnx, BitVec.zero_add] using this
  · simp only [beq_iff_eq] at h ⊢; rw [h]

theorem rw_eq_xor_cancel {w : Nat} (x y z : BitVec w) :
    ((x ^^^ y) == (x ^^^ z)) = (y == z) := by
  cases h : (y == z)
  · simp only [beq_eq_false_iff_ne] at h ⊢
    intro heq
    apply h
    have := congrArg (fun t => x ^^^ t) heq
    simpa [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] using this
  · simp only [beq_iff_eq] at h ⊢; rw [h]

theorem rw_eq_not_not {w : Nat} (x y : BitVec w) :
    (~~~x == ~~~y) = (x == y) := by
  cases h : (x == y)
  · simp only [beq_eq_false_iff_ne] at h ⊢
    intro heq; apply h
    have := congrArg (~~~ ·) heq; simpa using this
  · simp only [beq_iff_eq] at h ⊢; rw [h]

theorem rw_eq_add_const {w : Nat} (x c1 c2 : BitVec w) :
    ((x + c1) == c2) = (x == (c2 - c1)) := by
  cases h : (x == (c2 - c1))
  · simp only [beq_eq_false_iff_ne] at h ⊢
    intro heq; apply h; subst heq
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, bv_add_neg_self, BitVec.add_zero]
  · simp only [beq_iff_eq] at h ⊢; subst h
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-c1), bv_add_neg_self,
      BitVec.add_zero]

theorem rw_eq_xor_const {w : Nat} (x c1 c2 : BitVec w) :
    ((x ^^^ c1) == c2) = (x == (c2 ^^^ c1)) := by
  cases h : (x == (c2 ^^^ c1))
  · simp only [beq_eq_false_iff_ne] at h ⊢
    intro heq; apply h; subst heq
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  · simp only [beq_iff_eq] at h ⊢; subst h
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Odd-constant modular-inverse cancellation: `(c * x == d) = (x == c⁻¹ * d)` for `w ≤ 64`. -/
theorem rw_eq_mul_odd_const {w : Nat} (hw : w ≤ 64) {c64 : BitVec 64}
    (hodd : (c64 &&& 1#64) = 1#64) (x d : BitVec w) :
    ((BitVec.ofNat w c64.toNat * x) == d) =
      (x == (BitVec.ofNat w (modInv64 c64).toNat * d)) := by
  have hinv : BitVec.ofNat w c64.toNat * BitVec.ofNat w (modInv64 c64).toNat = 1#w := by
    have h64 := modInv64_mul hodd
    apply BitVec.eq_of_toNat_eq
    have hdvd : 2 ^ w ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hw
    have hmul : (c64.toNat * (modInv64 c64).toNat) % 2 ^ 64 = 1 % 2 ^ 64 := by
      have := congrArg BitVec.toNat h64
      simpa [BitVec.toNat_mul] using this
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      ← Nat.mul_mod, ← Nat.mod_mod_of_dvd (c64.toNat * (modInv64 c64).toNat) hdvd, hmul,
      Nat.mod_mod_of_dvd _ hdvd]
  have hinv' : BitVec.ofNat w (modInv64 c64).toNat * BitVec.ofNat w c64.toNat = 1#w := by
    rw [BitVec.mul_comm]; exact hinv
  cases h : (x == (BitVec.ofNat w (modInv64 c64).toNat * d))
  · simp only [beq_eq_false_iff_ne] at h ⊢
    intro heq; apply h; subst heq
    rw [← BitVec.mul_assoc, hinv', BitVec.one_mul]
  · simp only [beq_iff_eq] at h ⊢; subst h
    rw [← BitVec.mul_assoc, hinv, BitVec.one_mul]

/-- Odd-constant modular-inverse cancellation: `(c * x == c * y) = (x == y)` for `w ≤ 64`. -/
theorem rw_eq_mul_odd_cancel {w : Nat} (hw : w ≤ 64) {c64 : BitVec 64}
    (hodd : (c64 &&& 1#64) = 1#64) (x y : BitVec w) :
    ((BitVec.ofNat w c64.toNat * x) == (BitVec.ofNat w c64.toNat * y)) = (x == y) := by
  rw [rw_eq_mul_odd_const hw hodd x (BitVec.ofNat w c64.toNat * y)]
  have hinv' : BitVec.ofNat w (modInv64 c64).toNat * BitVec.ofNat w c64.toNat = 1#w := by
    have h64 := modInv64_mul hodd
    apply BitVec.eq_of_toNat_eq
    have hdvd : 2 ^ w ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hw
    have hmul : ((modInv64 c64).toNat * c64.toNat) % 2 ^ 64 = 1 % 2 ^ 64 := by
      have := congrArg BitVec.toNat h64
      rw [Nat.mul_comm]
      simpa [BitVec.toNat_mul] using this
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      ← Nat.mul_mod, ← Nat.mod_mod_of_dvd _ hdvd, hmul, Nat.mod_mod_of_dvd _ hdvd]
  rw [← BitVec.mul_assoc, hinv', BitVec.one_mul]

theorem rw_ult_self {w : Nat} (x : BitVec w) : BitVec.ult x x = false := by
  simp [BitVec.ult]

theorem rw_ult_zero {w : Nat} (x : BitVec w) : BitVec.ult x 0#w = false := by
  simp [BitVec.ult]

theorem rw_zero_ult {w : Nat} (x : BitVec w) : BitVec.ult 0#w x = !(x == 0#w) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.zero_mod]
  cases h : (x == 0#w)
  · simp only [beq_eq_false_iff_ne] at h
    have hne : x.toNat ≠ 0 := fun hz => h (BitVec.eq_of_toNat_eq hz)
    simp [Nat.pos_of_ne_zero hne]
  · simp only [beq_iff_eq] at h; subst h; simp

theorem rw_reverse_reverse {w : Nat} (x : BitVec w) : x.reverse.reverse = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem rw_rotl_zero {w : Nat} (x : BitVec w) : x.rotateLeft 0 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem rw_rotr_zero {w : Nat} (x : BitVec w) : x.rotateRight 0 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem rw_ashrc_zero {w : Nat} (x : BitVec w) : x.sshiftRight 0 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

end

end LeanQbe.T.Examples.Bitblast.Rewrite
