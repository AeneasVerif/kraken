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

private theorem bv_cast_getLsbD {a b : Nat} (h : a = b) (v : BitVec b) (j : Nat) :
    (h ▸ v).getLsbD j = v.getLsbD j := by
  subst h; rfl

private theorem bv_sub_one_toNat {w : Nat} {x : BitVec w} (hpos : 1 ≤ x.toNat) :
    (x - 1#w).toNat = x.toNat - 1 := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have h1lt : 1 < 2 ^ w := Nat.lt_of_le_of_lt hpos x.isLt
  rw [Nat.mod_eq_of_lt h1lt]
  have hrew : 2 ^ w - 1 + x.toNat = 2 ^ w + (x.toNat - 1) := by
    rw [← Nat.sub_add_comm (Nat.le_of_lt h1lt), Nat.add_sub_assoc hpos]
  rw [hrew, Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.isLt)

private theorem bv_mul_pow2_eq_shl {w k : Nat} (hkw : k < w) (x : BitVec w) :
    x * BitVec.ofNat w (2 ^ k) = x <<< k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hkw)]

private theorem bv_udiv_pow2_eq_ushr {w k : Nat} (hkw : k < w) (x : BitVec w) :
    x / BitVec.ofNat w (2 ^ k) = x >>> k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hkw)]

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
      by_cases hj : j < 64
      · simp [hj, Nat.lt_of_lt_of_le hj hw64]
      · simp [hj]
    · simp only [hw64, ↓reduceIte]
      have hwlt : w < 64 := Nat.lt_of_not_le hw64
      have h1 : ((1#64 <<< w) - 1#64).toNat = 2 ^ w - 1 := by
        have hpow : 2 ^ w < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hwlt
        have hsh : (1#64 <<< w).toNat = 2 ^ w := by
          simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hpow]
        rw [bv_sub_one_toNat (hsh ▸ Nat.one_le_two_pow), hsh]
      rw [← BitVec.testBit_toNat, h1, Nat.testBit_two_pow_sub_one]
      by_cases hj : j < w
      · simp [hj, Nat.lt_trans hj hwlt]
      · simp [hj]

theorem toNat_and_mask64 {w : Nat} (hw : w ≤ 64) (x : BitVec 64) :
    (x &&& mask64 w).toNat = x.toNat % 2 ^ w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [BitVec.testBit_toNat, BitVec.getLsbD_and, mask64_getLsbD, Nat.testBit_mod_two_pow]
  by_cases hi : i < w
  · simp [hi, Nat.lt_of_lt_of_le hi hw, BitVec.testBit_toNat]
  · simp [hi]

theorem ofNat_and_mask64 {w : Nat} (hw : w ≤ 64) (x : BitVec 64) :
    BitVec.ofNat w (x &&& mask64 w).toNat = BitVec.ofNat w x.toNat := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ofNat, BitVec.testBit_toNat, BitVec.getLsbD_and, mask64_getLsbD,
    hi, Nat.lt_of_lt_of_le hi hw, and_self, decide_true, Bool.and_true]

theorem bv_toNat_lt_64 {w : Nat} (hw : w ≤ 64) (v : BitVec w) : v.toNat < 2 ^ 64 :=
  Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) hw)

theorem ofNat64_and_mask64 {w : Nat} (hw : w ≤ 64) (v : BitVec w) :
    (BitVec.ofNat 64 v.toNat &&& mask64 w) = BitVec.ofNat 64 v.toNat := by
  let _ := hw
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  rw [BitVec.getLsbD_and, mask64_getLsbD, BitVec.getLsbD_ofNat, BitVec.testBit_toNat]
  by_cases hiw : i < w
  · simp [hiw, hi64]
  · simp [hiw, BitVec.getLsbD_of_ge v i (Nat.le_of_not_lt hiw)]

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
  rw [← BitVec.mul_assoc]
  generalize a * inv = p
  have h2p : p * 2#64 = p + p := by
    rw [show (2#64 : BitVec 64) = 1#64 + 1#64 from rfl, BitVec.mul_add, BitVec.mul_one]
  have hlhs : p * (2#64 - p) - 1#64 = p + p + -(p * p) + -(1#64) := by
    rw [BitVec.mul_sub, h2p, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
  have hrhs : -((p - 1#64) * (p - 1#64)) = -(p * p) + p + p + -(1#64) := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_mul, BitVec.mul_add, BitVec.mul_add,
      BitVec.neg_mul, BitVec.one_mul, BitVec.mul_neg, BitVec.mul_one,
      BitVec.neg_mul, BitVec.one_mul, BitVec.neg_neg,
      BitVec.neg_add, BitVec.neg_add, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      BitVec.neg_add, BitVec.sub_eq_add_neg, BitVec.neg_neg, ← BitVec.add_assoc]
  rw [hlhs, hrhs, BitVec.add_comm (p + p) (-(p * p)), ← BitVec.add_assoc]

private theorem nr_step_dvd {a inv : BitVec 64} {k : Nat}
    (hk : (2 ^ k) ∣ (a * inv - 1#64).toNat) (h64 : 2 * k ≤ 64) :
    (2 ^ (2 * k)) ∣ (a * (inv * (2#64 - a * inv)) - 1#64).toNat := by
  rw [bv64_nr_alg]
  obtain ⟨q, hq⟩ := hk
  let d := a * inv - 1#64
  have hdiv64 : 2 ^ (2 * k) ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 h64
  have hmul_dvd : 2 ^ (2 * k) ∣ (d * d).toNat := by
    rw [BitVec.toNat_mul]
    change 2 ^ (2 * k) ∣ ((a * inv - 1#64).toNat * (a * inv - 1#64).toNat) % 2 ^ 64
    rw [hq, show (2 ^ k * q) * (2 ^ k * q) = 2 ^ (2 * k) * (q * q) by
      rw [Nat.two_mul, Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm q, ← Nat.mul_assoc]]
    exact (Nat.dvd_mod_iff hdiv64).mpr (Nat.dvd_mul_right _ _)
  change 2 ^ (2 * k) ∣ (-(d * d)).toNat
  rw [BitVec.toNat_neg]
  rcases hmul_dvd with ⟨m, hm⟩
  rcases hdiv64 with ⟨p, hp⟩
  by_cases hz : (d * d).toNat = 0
  · simp [hz]
  · have hlt : 2 ^ 64 - (d * d).toNat < 2 ^ 64 := Nat.sub_lt (by decide) (Nat.pos_of_ne_zero hz)
    rw [Nat.mod_eq_of_lt hlt, hp, hm, ← Nat.mul_sub_left_distrib]
    exact Nat.dvd_mul_right _ _

private theorem modInv64_mul {a : BitVec 64} (hodd : (a &&& 1#64) = 1#64) :
    a * modInv64 a = 1#64 := by
  have h0 : (2 ^ 1) ∣ (a * 1#64 - 1#64).toNat := by
    have hlsb : a.toNat % 2 = 1 := by
      have h := congrArg BitVec.toNat hodd
      rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod] at h
      exact h
    have hpos : 1 ≤ a.toNat := Nat.pos_of_ne_zero (fun hz => by rw [hz] at hlsb; cases hlsb)
    rw [BitVec.mul_one, bv_sub_one_toNat hpos, Nat.pow_one]
    have hdm := Nat.div_add_mod a.toNat 2
    rw [hlsb] at hdm
    exact ⟨a.toNat / 2, (congrArg (· - 1) hdm.symm).trans (Nat.add_sub_cancel _ 1)⟩
  let i0 : BitVec 64 := 1#64
  let i1 := i0 * (2#64 - a * i0)
  let i2 := i1 * (2#64 - a * i1)
  let i3 := i2 * (2#64 - a * i2)
  let i4 := i3 * (2#64 - a * i3)
  let i5 := i4 * (2#64 - a * i4)
  have h1 : (2 ^ 2) ∣ (a * i1 - 1#64).toNat := nr_step_dvd h0 (by decide)
  have h2 : (2 ^ 4) ∣ (a * i2 - 1#64).toNat := nr_step_dvd h1 (by decide)
  have h3 : (2 ^ 8) ∣ (a * i3 - 1#64).toNat := nr_step_dvd h2 (by decide)
  have h4 : (2 ^ 16) ∣ (a * i4 - 1#64).toNat := nr_step_dvd h3 (by decide)
  have h5 : (2 ^ 32) ∣ (a * i5 - 1#64).toNat := nr_step_dvd h4 (by decide)
  have h6 : a * (i5 * (2#64 - a * i5)) - 1#64 = 0#64 := by
    have hd64 : (2 ^ 64) ∣ (a * (i5 * (2#64 - a * i5)) - 1#64).toNat := nr_step_dvd h5 (by decide)
    apply BitVec.eq_of_toNat_eq
    rcases hd64 with ⟨q, hq⟩
    have hlt := (a * (i5 * (2#64 - a * i5)) - 1#64).isLt
    cases q with
    | zero => simpa using hq
    | succ q' =>
      exfalso
      have hge : 2 ^ 64 ≤ 2 ^ 64 * (q' + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos q')
      exact Nat.not_lt_of_ge (hq ▸ hge) hlt
  change a * (i5 * (2#64 - a * i5)) = 1#64
  rw [← BitVec.sub_add_cancel (a * (i5 * (2#64 - a * i5))) 1#64, h6, BitVec.zero_add]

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
    by_cases h : (x &&& 1#64) != 0#64
    · simp only [h, ↓reduceIte]; exact Nat.le_add_right acc (k + 1)
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      have hle := ih (x >>> 1) (acc + 1)
      rwa [Nat.add_right_comm, Nat.add_assoc] at hle

private theorem ctz64Aux_ge (k : Nat) (x : BitVec 64) (acc : Nat) :
    acc ≤ ctz64Aux k x acc := by
  induction k generalizing x acc with
  | zero => simp [ctz64Aux]
  | succ m ihm =>
    unfold ctz64Aux
    by_cases h : (x &&& 1#64) != 0#64
    · simp only [h, ↓reduceIte]; exact Nat.le_refl acc
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact Nat.le_trans (Nat.le_succ acc) (ihm (x >>> 1) (acc + 1))

theorem ctz64Aux_spec : ∀ (k : Nat) (x : BitVec 64) (acc : Nat),
    x.toNat < 2 ^ k → x ≠ 0#64 →
    let c := ctz64Aux k x acc - acc
    c < k ∧ x.toNat % 2 ^ c = 0 ∧ (x.toNat / 2 ^ c) % 2 = 1
  | 0, x, _, hlt, hne => by
    exfalso; apply hne; apply BitVec.eq_of_toNat_eq
    exact Nat.lt_one_iff.mp hlt
  | k + 1, x, acc, hlt, hne => by
    unfold ctz64Aux
    by_cases hodd : (x &&& 1#64) != 0#64
    · simp only [hodd, ↓reduceIte, Nat.sub_self, Nat.pow_zero, Nat.mod_one, Nat.div_one,
        true_and]
      have h1 : x.toNat % 2 = 1 := by
        simp only [bne_iff_ne, ne_eq] at hodd
        have hnz : (x &&& 1#64).toNat ≠ 0 := fun hz => hodd (BitVec.eq_of_toNat_eq hz)
        rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.and_one_is_mod] at hnz
        rcases Nat.mod_two_eq_zero_or_one x.toNat with h0 | h1
        · exact absurd h0 hnz
        · exact h1
      exact ⟨Nat.zero_lt_succ k, h1⟩
    · simp only [hodd, Bool.false_eq_true, ↓reduceIte]
      have heven : x.toNat % 2 = 0 := by
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hodd
        have h := congrArg BitVec.toNat hodd
        rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.and_one_is_mod] at h
        exact h
      have hsh : (x >>> 1).toNat = x.toNat / 2 := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have hlt' : (x >>> 1).toNat < 2 ^ k := by
        rw [hsh]
        exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm, ← Nat.pow_succ])
      have hne' : x >>> 1 ≠ 0#64 := by
        intro hz
        have h0 : (x >>> 1).toNat = 0 := by simpa using congrArg BitVec.toNat hz
        rw [hsh] at h0
        apply hne; apply BitVec.eq_of_toNat_eq
        have hdm := Nat.div_add_mod x.toNat 2
        simp [h0, heven] at hdm; exact hdm.symm
      have ih := ctz64Aux_spec k (x >>> 1) (acc + 1) hlt' hne'
      have hge := ctz64Aux_ge k (x >>> 1) (acc + 1)
      let c' := ctz64Aux k (x >>> 1) (acc + 1) - (acc + 1)
      have hsub : ctz64Aux k (x >>> 1) (acc + 1) - acc = c' + 1 :=
        (Nat.sub_eq_iff_eq_add (Nat.le_trans (Nat.le_succ _) hge)).mpr
          (by dsimp [c']; rw [Nat.add_right_comm, Nat.add_assoc, Nat.sub_add_cancel hge])
      change ctz64Aux k (x >>> 1) (acc + 1) - acc < k + 1 ∧
        x.toNat % 2 ^ (ctz64Aux k (x >>> 1) (acc + 1) - acc) = 0 ∧
        (x.toNat / 2 ^ (ctz64Aux k (x >>> 1) (acc + 1) - acc)) % 2 = 1
      rw [hsub]
      refine ⟨Nat.succ_lt_succ ih.1, ?_, ?_⟩
      · rw [Nat.pow_succ, Nat.mul_comm]
        have hdiv := ih.2.1; rw [hsh] at hdiv
        have hx2 : x.toNat = 2 * (x.toNat / 2) := by
          have hdm := Nat.div_add_mod x.toNat 2
          rw [heven, Nat.add_zero] at hdm; exact hdm.symm
        rw [hx2, Nat.mul_mod_mul_left, hdiv, Nat.mul_zero]
      · rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, ← hsh]
        exact ih.2.2

theorem isPow2_64_eq_shl {x : BitVec 64} (hp : isPow2_64 x = true) :
    ctz64 x < 64 ∧ x.toNat = 2 ^ ctz64 x := by
  unfold isPow2_64 at hp
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hp
  rcases hp with ⟨hne, hand⟩
  have hctz : ctz64 x = ctz64Aux 64 x 0 := by unfold ctz64; simp [hne]
  rw [hctz]
  have hsp := ctz64Aux_spec 64 x 0 x.isLt hne
  simp only [Nat.sub_zero] at hsp
  rcases hsp with ⟨hlt, hmod, hodd⟩
  refine ⟨hlt, ?_⟩
  generalize ctz64Aux 64 x 0 = c at hlt hmod hodd ⊢
  have h1 : x.toNat = 2 ^ c * (x.toNat / 2 ^ c) := by
    have hdm := Nat.div_add_mod x.toNat (2 ^ c)
    rw [hmod, Nat.add_zero] at hdm; exact hdm.symm
  have hqpos : 1 ≤ x.toNat / 2 ^ c := by
    cases hq : x.toNat / 2 ^ c with
    | zero => rw [hq] at hodd; cases hodd
    | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  have hxpos : 1 ≤ x.toNat := h1 ▸ Nat.mul_le_mul Nat.one_le_two_pow hqpos
  have hsub : (x - 1#64).toNat = x.toNat - 1 := bv_sub_one_toNat hxpos
  by_cases hq1 : x.toNat / 2 ^ c = 1
  · rw [hq1, Nat.mul_one] at h1; exact h1
  · exfalso
    have hqge : 2 ≤ x.toNat / 2 ^ c :=
      Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hqpos (Ne.symm hq1))
    have hdiv_pos : x.toNat / 2 ^ (c + 1) ≠ 0 := by
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      exact Nat.ne_of_gt (Nat.div_pos hqge (by decide))
    have hbit_ex : ∃ m, (x.toNat / 2 ^ (c + 1)).testBit m = true := by
      apply Classical.byContradiction
      intro hall
      apply hdiv_pos
      apply Nat.eq_of_testBit_eq; intro i
      cases ht : (x.toNat / 2 ^ (c + 1)).testBit i
      · simp
      · exact absurd ⟨i, ht⟩ hall
    obtain ⟨m, hm⟩ := hbit_ex
    have hj_x : x.toNat.testBit (c + 1 + m) = true := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_add, ← Nat.div_div_eq_div_mul]
      simpa [Nat.testBit, Nat.shiftRight_eq_div_pow] using hm
    have hdecomp : x.toNat - 1 = 2 ^ (c + 1) * (x.toNat / 2 ^ (c + 1)) + (2 ^ c - 1) := by
      have hd1 : x.toNat / 2 ^ c = 2 * ((x.toNat / 2 ^ c) / 2) + 1 := by
        have hdm := Nat.div_add_mod (x.toNat / 2 ^ c) 2
        rw [hodd] at hdm; exact hdm.symm
      rw [show (x.toNat / 2 ^ c) / 2 = x.toNat / 2 ^ (c + 1) by
        rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]] at hd1
      have hmul : x.toNat = 2 ^ (c + 1) * (x.toNat / 2 ^ (c + 1)) + 2 ^ c := by
        calc x.toNat = 2 ^ c * (2 * (x.toNat / 2 ^ (c + 1)) + 1) := by rw [← hd1]; exact h1
          _ = (2 ^ c * 2) * (x.toNat / 2 ^ (c + 1)) + 2 ^ c := by
            rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
          _ = 2 ^ (c + 1) * (x.toNat / 2 ^ (c + 1)) + 2 ^ c := by rw [← Nat.pow_succ]
      exact (congrArg (· - 1) hmul).trans (Nat.add_sub_assoc Nat.one_le_two_pow _)
    have hj_xm1 : (x.toNat - 1).testBit (c + 1 + m) = true := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_add, ← Nat.div_div_eq_div_mul]
      have hdiv_eq : (x.toNat - 1) / 2 ^ (c + 1) = x.toNat / 2 ^ (c + 1) := by
        have hlt2 : 2 ^ c - 1 < 2 ^ (c + 1) :=
          Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos c) (by decide))
            (Nat.pow_le_pow_right (by decide) (Nat.le_succ c))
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
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, mask64_getLsbD, hj, Nat.lt_of_lt_of_le hj hw,
    and_self, decide_true, Bool.and_true, BitVec.getLsbD_ofNat, BitVec.testBit_toNat,
    Bool.true_and]
  cases c.getLsbD j <;> simp

theorem kb_not {w : Nat} {k0 k1 : BitVec 64} {v : BitVec w}
    (hv : KnownBitsSound w k0 k1 v) :
    KnownBitsSound w (k1 &&& mask64 w) (k0 &&& mask64 w) (~~~v) := by
  intro hw j hj
  have ⟨h0, h1⟩ := hv hw j hj
  simp only [BitVec.getLsbD_and, mask64_getLsbD, hj, Nat.lt_of_lt_of_le hj hw, and_self,
    decide_true, Bool.and_true, BitVec.getLsbD_not]
  exact ⟨fun hk => by simp [h1 hk], fun hk => by simp [h0 hk]⟩

theorem kb_and {w : Nat} {k0a k1a k0b k1b : BitVec 64} {va vb : BitVec w}
    (ha : KnownBitsSound w k0a k1a va) (hb : KnownBitsSound w k0b k1b vb) :
    KnownBitsSound w ((k0a ||| k0b) &&& mask64 w) ((k1a &&& k1b) &&& mask64 w) (va &&& vb) := by
  intro hw j hj
  have ⟨ha0, ha1⟩ := ha hw j hj
  have ⟨hb0, hb1⟩ := hb hw j hj
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, mask64_getLsbD, hj, Nat.lt_of_lt_of_le hj hw,
    and_self, decide_true, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true,
    Bool.and_eq_false_iff]
  constructor
  · rintro (h | h); exact .inl (ha0 h); exact .inr (hb0 h)
  · rintro ⟨h1, h2⟩; exact ⟨ha1 h1, hb1 h2⟩

theorem kb_or {w : Nat} {k0a k1a k0b k1b : BitVec 64} {va vb : BitVec w}
    (ha : KnownBitsSound w k0a k1a va) (hb : KnownBitsSound w k0b k1b vb) :
    KnownBitsSound w ((k0a &&& k0b) &&& mask64 w) ((k1a ||| k1b) &&& mask64 w) (va ||| vb) := by
  intro hw j hj
  have ⟨ha0, ha1⟩ := ha hw j hj
  have ⟨hb0, hb1⟩ := hb hw j hj
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, mask64_getLsbD, hj, Nat.lt_of_lt_of_le hj hw,
    and_self, decide_true, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true,
    Bool.or_eq_false_iff]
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
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, mask64_getLsbD, hj,
    Nat.lt_of_lt_of_le hj hw, and_self, decide_true, Bool.and_true, Bool.or_eq_true,
    Bool.and_eq_true]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp [ha0, ha1, hb0, hb1, h1, h2]
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp [ha0, ha1, hb0, hb1, h1, h2]

/-! ### Exact LLVM/Bitwuzla Monotone-Carry KnownBits Transfer for `ADD` -/

private theorem nat_le_of_testBit_imp {a b : Nat}
    (h : ∀ i, a.testBit i = true → b.testBit i = true) : a ≤ b := by
  suffices ∀ n a b, a < 2 ^ n → b < 2 ^ n →
      (∀ i, a.testBit i = true → b.testBit i = true) → a ≤ b by
    exact this (max a b + 1) a b
      (Nat.lt_of_le_of_lt (Nat.le_max_left a b)
        (Nat.lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self))
      (Nat.lt_of_le_of_lt (Nat.le_max_right a b)
        (Nat.lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self)) h
  intro n
  induction n with
  | zero =>
    intro a b ha hb _
    rw [Nat.pow_zero] at ha hb
    rw [Nat.lt_one_iff.mp ha, Nat.lt_one_iff.mp hb]
    exact Nat.le_refl 0
  | succ n ih =>
    intro a b ha hb himp
    have hdiv : a / 2 ≤ b / 2 := by
      apply ih (a / 2) (b / 2)
      · exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm, ← Nat.pow_succ])
      · exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm, ← Nat.pow_succ])
      · intro i hi
        have := himp (i + 1)
        simp only [Nat.testBit_succ] at this
        exact this hi
    have h0 : a % 2 ≤ b % 2 := by
      rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1
      · rw [ha0]; exact Nat.zero_le _
      · have ht : a.testBit 0 = true := by rw [Nat.testBit_zero, ha1]; rfl
        have hb0 := himp 0 ht
        rw [Nat.testBit_zero] at hb0
        have hb1 : b % 2 = 1 := of_decide_eq_true hb0
        rw [ha1, hb1]; exact Nat.le_refl 1
    rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2]
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 hdiv) h0

private theorem mod_two_pow_le_of_bits {a b k : Nat}
    (h : ∀ i < k, a.testBit i = true → b.testBit i = true) : a % 2 ^ k ≤ b % 2 ^ k := by
  apply nat_le_of_testBit_imp
  intro i hi
  rw [Nat.testBit_mod_two_pow] at hi ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi ⊢
  exact ⟨hi.1, h i hi.1 hi.2⟩

private theorem kb_min_mod_le {w j : Nat} {k0 k1 : BitVec 64} {v : BitVec w}
    (hw : w ≤ 64) (hj : j < w) (hv : KnownBitsSound w k0 k1 v) :
    (k1 &&& mask64 w).toNat % 2 ^ j ≤ v.toNat % 2 ^ j := by
  apply mod_two_pow_le_of_bits
  intro i hi hbi
  rw [BitVec.testBit_toNat, BitVec.getLsbD_and, mask64_getLsbD] at hbi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbi
  rw [BitVec.testBit_toNat]
  exact (hv hw i (Nat.lt_trans hi hj)).2 hbi.1

private theorem kb_max_mod_le {w j : Nat} {k0 k1 : BitVec 64} {v : BitVec w}
    (hw : w ≤ 64) (hj : j < w) (hv : KnownBitsSound w k0 k1 v) :
    v.toNat % 2 ^ j ≤ (~~~k0 &&& mask64 w).toNat % 2 ^ j := by
  apply mod_two_pow_le_of_bits
  intro i hi hbi
  rw [BitVec.testBit_toNat] at hbi ⊢
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, mask64_getLsbD]
  have hiw : i < w := Nat.lt_trans hi hj
  have hi64 : i < 64 := Nat.lt_of_lt_of_le hiw hw
  have hk0 : k0.getLsbD i = false := by
    cases hk : k0.getLsbD i
    · rfl
    · have := (hv hw i hiw).1 hk; rw [hbi] at this; cases this
  simp only [hiw, hi64, and_self, decide_true, Bool.and_true, hk0, Bool.not_false]

private theorem add_carry_bit_eq (x y : BitVec 64) (j : Nat) (hj : j < 64) :
    ((x ^^^ y) ^^^ (x + y)).getLsbD j = decide (2 ^ j ≤ x.toNat % 2 ^ j + y.toNat % 2 ^ j) := by
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_add hj]
  cases x.getLsbD j <;> cases y.getLsbD j <;> simp [BitVec.carry]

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
  have hj64 : j < 64 := Nat.lt_of_lt_of_le hj hw
  let m := mask64 w
  let minA := k1a &&& m
  let minB := k1b &&& m
  let maxA := ~~~k0a &&& m
  let maxB := ~~~k0b &&& m
  have hminA_le : minA.toNat % 2 ^ j ≤ va.toNat % 2 ^ j := kb_min_mod_le hw hj ha
  have hminB_le : minB.toNat % 2 ^ j ≤ vb.toNat % 2 ^ j := kb_min_mod_le hw hj hb
  have hva_le : va.toNat % 2 ^ j ≤ maxA.toNat % 2 ^ j := kb_max_mod_le hw hj ha
  have hvb_le : vb.toNat % 2 ^ j ≤ maxB.toNat % 2 ^ j := kb_max_mod_le hw hj hb
  have hcarry_min : ((minA ^^^ minB) ^^^ (minA + minB)).getLsbD j = true →
      BitVec.carry j va vb false = true := by
    rw [add_carry_bit_eq _ _ j hj64, BitVec.carry]
    simp only [decide_eq_true_eq, Bool.toNat_false, Nat.add_zero]
    exact fun h => Nat.le_trans h (Nat.add_le_add hminA_le hminB_le)
  have hcarry_max : ((maxA ^^^ maxB) ^^^ (maxA + maxB)).getLsbD j = false →
      BitVec.carry j va vb false = false := by
    rw [add_carry_bit_eq _ _ j hj64, BitVec.carry]
    simp only [decide_eq_false_iff_not, Bool.toNat_false, Nat.add_zero]
    exact fun h hge => h (Nat.le_trans hge (Nat.add_le_add hva_le hvb_le))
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
  have hj64 : j < 64 := Nat.lt_of_lt_of_le hj hlen
  rw [BitVec.getLsbD_extractLsb']
  simp only [hj, decide_true, Bool.true_and]
  by_cases hst : start ≥ w
  · simp only [z, o, hst, ↓reduceIte, mask64_getLsbD, hj, hj64, and_self, decide_true,
      BitVec.getLsbD_zero]
    exact ⟨fun _ => BitVec.getLsbD_of_ge v (start + j) (Nat.le_trans hst (Nat.le_add_right _ _)),
      fun h => by cases h⟩
  · have hstlt : start < w := Nat.lt_of_not_le hst
    have hst64 : start < 64 := Nat.lt_of_lt_of_le hstlt hw
    simp only [z, o, hst, hst64, ↓reduceIte, BitVec.getLsbD_and, mask64_getLsbD, hj, hj64,
      and_self, decide_true, Bool.and_true]
    by_cases hin : start + j < w
    · have hlt_av : j < w - start := Nat.lt_sub_of_add_lt (Nat.add_comm start j ▸ hin)
      have ⟨h0, h1⟩ := hv hw (start + j) hin
      by_cases hav : w - start < len
      · simp only [hav, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
          mask64_getLsbD, hlt_av, hj64, and_self, decide_true, Bool.not_true, Bool.and_false,
          Bool.or_false, Bool.and_true, BitVec.getLsbD_ushiftRight]
        exact ⟨h0, h1⟩
      · simp only [hav, ↓reduceIte, BitVec.getLsbD_ushiftRight]
        exact ⟨h0, h1⟩
    · have hge : w ≤ start + j := Nat.le_of_not_lt hin
      have hnot_av : ¬ (j < w - start) :=
        Nat.not_lt.mpr (Nat.sub_le_of_le_add (Nat.add_comm start j ▸ hge))
      have hge_av : w - start < len :=
        Nat.lt_of_le_of_lt (Nat.le_of_not_lt hnot_av) hj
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
  have hj64 : j < 64 := Nat.lt_of_lt_of_le hj hw64
  have hlw64 : lw ≤ 64 := Nat.le_trans (Nat.le_add_right lw rw_) hw64
  have hrw64 : rw_ ≤ 64 := Nat.le_trans (Nat.le_add_left rw_ lw) hw64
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
  · have hrwj : rw_ ≤ j := Nat.le_of_not_lt hjr
    have hjl : j - rw_ < lw := Nat.sub_lt_left_of_lt_add hrwj (Nat.add_comm lw rw_ ▸ hj)
    have hjl64 : j - rw_ < 64 := Nat.lt_of_lt_of_le hjl hlw64
    have hrw_lt64 : rw_ < 64 := Nat.lt_of_le_of_lt hrwj hj64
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
  have hi64 : i < 64 := Nat.lt_of_lt_of_le hi hw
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
      cases hka1 : k1a.getLsbD i <;> cases hkb0 : k0b.getLsbD i <;>
      first | rfl | exact Bool.noConfusion ((ha0 hka0).symm.trans (hb1 hkb1)) |
        exact Bool.noConfusion ((hb0 hkb0).symm.trans (ha1 hka1))
    · simp [hiw]

private theorem kb_bounds {w : Nat} {k0 k1 : BitVec 64} {v : BitVec w}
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
      have := BitVec.getLsbD_of_ge v i (Nat.le_of_not_lt hge)
      rw [hi] at this; cases this
    have hi64 : i < 64 := Nat.lt_of_lt_of_le hiw hw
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
  exact Nat.lt_of_le_of_lt ha_hi (Nat.lt_of_lt_of_le hlt hb_lo)

theorem kb_ult_false {w : Nat} {k0a k1a k0b k1b : BitVec 64} {va vb : BitVec w}
    (hw : w ≤ 64) (ha : KnownBitsSound w k0a k1a va) (hb : KnownBitsSound w k0b k1b vb)
    (hge : (~~~k0b &&& mask64 w).toNat ≤ (k1a &&& mask64 w).toNat) :
    BitVec.ult va vb = false := by
  have ⟨ha_lo, _⟩ := kb_bounds hw ha
  have ⟨_, hb_hi⟩ := kb_bounds hw hb
  simp only [BitVec.ult, decide_eq_false_iff_not]
  exact Nat.not_lt.mpr (Nat.le_trans hb_hi (Nat.le_trans hge ha_lo))

theorem kb_and_absorb {w : Nat} {k0 k1 c : BitVec 64} {v : BitVec w}
    (hw : w ≤ 64) (hv : KnownBitsSound w k0 k1 v)
    (h : ((c ||| k0) &&& mask64 w) = mask64 w) :
    v &&& BitVec.ofNat w c.toNat = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi64 : i < 64 := Nat.lt_of_lt_of_le hi hw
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
  have hi64 : i < 64 := Nat.lt_of_lt_of_le hi hw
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

theorem rw_and_self {w : Nat} (x : BitVec w) : x &&& x = x := BitVec.and_self
theorem rw_and_not_self {w : Nat} (x : BitVec w) : x &&& ~~~x = 0#w := BitVec.and_not_self x
theorem rw_and_or_absorb {w : Nat} (x y : BitVec w) : x &&& (x ||| y) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  rw [BitVec.getLsbD_and, BitVec.getLsbD_or]; cases x.getLsbD i <;> rfl

theorem rw_or_self {w : Nat} (x : BitVec w) : x ||| x = x := BitVec.or_self
theorem rw_or_not_self {w : Nat} (x : BitVec w) : x ||| ~~~x = BitVec.allOnes w :=
  BitVec.or_not_self x
theorem rw_or_and_absorb {w : Nat} (x y : BitVec w) : x ||| (x &&& y) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and]; cases x.getLsbD i <;> rfl

theorem rw_xor_zero {w : Nat} (x : BitVec w) : x ^^^ 0#w = x := BitVec.xor_zero
theorem rw_xor_allOnes {w : Nat} (x : BitVec w) : x ^^^ BitVec.allOnes w = ~~~x :=
  BitVec.xor_allOnes
theorem rw_xor_self {w : Nat} (x : BitVec w) : x ^^^ x = 0#w := BitVec.xor_self
theorem rw_xor_not_self {w : Nat} (x : BitVec w) : x ^^^ ~~~x = BitVec.allOnes w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_allOnes, hi, decide_true]
  cases x.getLsbD i <;> rfl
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
      have h1lt : 1 < 2 ^ (n + 1) := by
        rw [Nat.pow_succ]
        exact Nat.lt_of_lt_of_le (by decide : 1 < 1 * 2) (Nat.mul_le_mul_right 2 Nat.one_le_two_pow)
      rw [Nat.mod_eq_of_lt h1lt, Nat.sub_add_cancel Nat.one_le_two_pow, Nat.mod_self]; rfl
  calc x + ~~~x = (x + ~~~x) + (1#w + BitVec.allOnes w) := by
        rw [BitVec.add_comm 1#w, hall, BitVec.add_zero]
    _ = ((x + ~~~x) + 1#w) + BitVec.allOnes w := by rw [← BitVec.add_assoc]
    _ = (x + (~~~x + 1#w)) + BitVec.allOnes w := by rw [BitVec.add_assoc x]
    _ = BitVec.allOnes w := by rw [h0, BitVec.zero_add]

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
        rw [Nat.pow_succ]
        exact Nat.lt_of_lt_of_le (by decide : 1 < 1 * 2) (Nat.mul_le_mul_right 2 Nat.one_le_two_pow)
      rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos _) (by decide))]
  rw [hall, BitVec.mul_neg, BitVec.mul_one]

theorem rw_mul_pow2_append {w k : Nat} (_hk0 : 0 < k) (hkw : k < w) (x : BitVec w) :
    x * BitVec.ofNat w (2 ^ k) =
      (Nat.sub_add_cancel (Nat.le_of_lt hkw)).symm ▸
        (BitVec.extractLsb' 0 (w - k) x ++ 0#k) := by
  rw [bv_mul_pow2_eq_shl hkw]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [bv_cast_getLsbD (Nat.sub_add_cancel (Nat.le_of_lt hkw)).symm, BitVec.getLsbD_append,
    BitVec.getLsbD_shiftLeft]
  by_cases hik : i < k
  · simp [hik]
  · have hisub : i - k < w - k := Nat.sub_lt_sub_right (Nat.le_of_not_lt hik) hi
    simp [hik, hi, hisub]

theorem rw_udiv_zero {w : Nat} (x : BitVec w) : x / 0#w = 0#w := BitVec.udiv_zero
theorem rw_umod_zero {w : Nat} (x : BitVec w) : x % 0#w = x := by
  apply BitVec.eq_of_toNat_eq; simp
theorem rw_udiv_one {w : Nat} (x : BitVec w) : x / 1#w = x := BitVec.udiv_one
theorem rw_umod_one {w : Nat} (x : BitVec w) : x % 1#w = 0#w := by
  apply BitVec.eq_of_toNat_eq
  cases w
  · rw [BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.pow_zero, Nat.mod_one, Nat.mod_zero,
      Nat.lt_one_iff.mp x.isLt]; rfl
  · simp
theorem rw_zero_udiv {w : Nat} (y : BitVec w) : 0#w / y = 0#w := by
  apply BitVec.eq_of_toNat_eq; simp
theorem rw_zero_umod {w : Nat} (y : BitVec w) : 0#w % y = 0#w := by
  apply BitVec.eq_of_toNat_eq; simp
theorem rw_umod_self {w : Nat} (x : BitVec w) : x % x = 0#w := by
  apply BitVec.eq_of_toNat_eq; simp

theorem rw_udiv_pow2_append {w k : Nat} (_hk0 : 0 < k) (hkw : k < w) (x : BitVec w) :
    x / BitVec.ofNat w (2 ^ k) =
      (Nat.add_sub_of_le (Nat.le_of_lt hkw)).symm ▸
        (0#k ++ BitVec.extractLsb' k (w - k) x) := by
  rw [bv_udiv_pow2_eq_ushr hkw]
  apply BitVec.eq_of_getLsbD_eq; intro i _
  rw [bv_cast_getLsbD (Nat.add_sub_of_le (Nat.le_of_lt hkw)).symm, BitVec.getLsbD_append,
    BitVec.getLsbD_ushiftRight]
  by_cases hil : i < w - k
  · simp only [hil, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
  · simp only [hil, ↓reduceIte, BitVec.getLsbD_zero]
    have hge : w ≤ k + i := by
      have h2 := Nat.add_le_add_left (Nat.le_of_not_lt hil) k
      rwa [Nat.add_sub_of_le (Nat.le_of_lt hkw)] at h2
    exact BitVec.getLsbD_of_ge x _ hge

theorem rw_umod_pow2_append {w k : Nat} (_hk0 : 0 < k) (hkw : k < w) (x : BitVec w) :
    x % BitVec.ofNat w (2 ^ k) =
      (Nat.sub_add_cancel (Nat.le_of_lt hkw)).symm ▸
        (0#(w - k) ++ BitVec.extractLsb' 0 k x) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  rw [bv_cast_getLsbD (Nat.sub_add_cancel (Nat.le_of_lt hkw)).symm, BitVec.getLsbD_append,
    ← BitVec.testBit_toNat, BitVec.toNat_umod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hkw), Nat.testBit_mod_two_pow]
  by_cases hik : i < k
  · simp [hik, BitVec.testBit_toNat]
  · simp [hik]

theorem rw_shl_const_append {w k : Nat} (hk0 : 0 < k) (hkw : k < w) (x : BitVec w)
    {nw : Nat} (s : BitVec nw) (hs : s.toNat = k) :
    x <<< s =
      (Nat.sub_add_cancel (Nat.le_of_lt hkw)).symm ▸
        (BitVec.extractLsb' 0 (w - k) x ++ 0#k) := by
  have h1 : x <<< s = x <<< k := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, hs]
  rw [h1, ← bv_mul_pow2_eq_shl hkw]
  exact rw_mul_pow2_append hk0 hkw x

theorem rw_ushr_const_append {w k : Nat} (hk0 : 0 < k) (hkw : k < w) (x : BitVec w)
    {nw : Nat} (s : BitVec nw) (hs : s.toNat = k) :
    x >>> s =
      (Nat.add_sub_of_le (Nat.le_of_lt hkw)).symm ▸
        (0#k ++ BitVec.extractLsb' k (w - k) x) := by
  have h1 : x >>> s = x >>> k := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ushiftRight, hs]
  rw [h1, ← bv_udiv_pow2_eq_ushr hkw]
  exact rw_udiv_pow2_append hk0 hkw x

theorem rw_extract_full {w : Nat} (x : BitVec w) : BitVec.extractLsb' 0 w x = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]

theorem rw_extract_ge {w start len : Nat} (h : w ≤ start) (x : BitVec w) :
    BitVec.extractLsb' start len x = 0#len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_zero]
  exact BitVec.getLsbD_of_ge x _ (Nat.le_trans h (Nat.le_add_right _ _))

theorem rw_extract_extract {w s1 l1 s2 l2 : Nat} (h : s1 + l1 ≤ l2) (x : BitVec w) :
    BitVec.extractLsb' s1 l1 (BitVec.extractLsb' s2 l2 x) =
      BitVec.extractLsb' (s1 + s2) l1 x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi2 : s1 + i < l2 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi s1) h
  simp only [BitVec.getLsbD_extractLsb', hi, hi2, decide_true, Bool.true_and]
  rw [← Nat.add_assoc, Nat.add_comm s2 s1]

theorem rw_extract_append_lo {lw rw_ w start len : Nat} (hw : w = lw + rw_)
    (h : start + len ≤ rw_) (hi : BitVec lw) (lo : BitVec rw_) :
    BitVec.extractLsb' start len (hw ▸ (hi ++ lo)) = BitVec.extractLsb' start len lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hil
  have hir : start + i < rw_ := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hil start) h
  simp only [BitVec.getLsbD_extractLsb', hil, decide_true, Bool.true_and, bv_cast_getLsbD hw,
    BitVec.getLsbD_append, hir, ↓reduceIte]

theorem rw_extract_append_hi {lw rw_ w start len : Nat} (hw : w = lw + rw_)
    (h : rw_ ≤ start) (hi : BitVec lw) (lo : BitVec rw_) :
    BitVec.extractLsb' start len (hw ▸ (hi ++ lo)) = BitVec.extractLsb' (start - rw_) len hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hil
  have hge : ¬(start + i < rw_) := Nat.not_lt.mpr (Nat.le_trans h (Nat.le_add_right _ _))
  simp only [BitVec.getLsbD_extractLsb', hil, decide_true, Bool.true_and, bv_cast_getLsbD hw,
    BitVec.getLsbD_append, hge, ↓reduceIte, Nat.sub_add_comm h]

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

private theorem modInv_ofNat_mul {w : Nat} (hw : w ≤ 64) {c64 : BitVec 64}
    (hodd : (c64 &&& 1#64) = 1#64) :
    BitVec.ofNat w c64.toNat * BitVec.ofNat w (modInv64 c64).toNat = 1#w := by
  have h64 := modInv64_mul hodd
  apply BitVec.eq_of_toNat_eq
  have hdvd : 2 ^ w ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hw
  have hmul : (c64.toNat * (modInv64 c64).toNat) % 2 ^ 64 = 1 % 2 ^ 64 := by
    have := congrArg BitVec.toNat h64
    simpa [BitVec.toNat_mul] using this
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    ← Nat.mul_mod, ← Nat.mod_mod_of_dvd (c64.toNat * (modInv64 c64).toNat) hdvd, hmul,
    Nat.mod_mod_of_dvd _ hdvd]

/-- Odd-constant modular-inverse cancellation: `(c * x == d) = (x == c⁻¹ * d)` for `w ≤ 64`. -/
theorem rw_eq_mul_odd_const {w : Nat} (hw : w ≤ 64) {c64 : BitVec 64}
    (hodd : (c64 &&& 1#64) = 1#64) (x d : BitVec w) :
    ((BitVec.ofNat w c64.toNat * x) == d) =
      (x == (BitVec.ofNat w (modInv64 c64).toNat * d)) := by
  have hinv := modInv_ofNat_mul hw hodd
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
    rw [BitVec.mul_comm]; exact modInv_ofNat_mul hw hodd
  rw [← BitVec.mul_assoc, hinv', BitVec.one_mul]

theorem rw_ult_self {w : Nat} (x : BitVec w) : BitVec.ult x x = false := by
  simp [BitVec.ult]

theorem rw_zero_ult {w : Nat} (x : BitVec w) : BitVec.ult 0#w x = !(x == 0#w) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.zero_mod]
  cases h : (x == 0#w)
  · simp only [beq_eq_false_iff_ne] at h
    have hne : x.toNat ≠ 0 := fun hz => h (BitVec.eq_of_toNat_eq hz)
    simp [Nat.pos_of_ne_zero hne]
  · simp only [beq_iff_eq] at h; subst h; simp

theorem rw_reverse_reverse {w : Nat} (x : BitVec w) : x.reverse.reverse = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  rw [BitVec.getLsbD_reverse, BitVec.getMsbD_reverse]

theorem rw_ashrc_zero {w : Nat} (x : BitVec w) : x.sshiftRight 0 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

end

end LeanQbe.T.Examples.Bitblast.Rewrite
