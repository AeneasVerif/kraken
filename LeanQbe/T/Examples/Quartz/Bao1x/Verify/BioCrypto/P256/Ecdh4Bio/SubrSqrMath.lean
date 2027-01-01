/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.SubrMul2Master

/-!
# Certified Compact Comba Montgomery Squaring (`Ecdh4Bio.SubrSqrCompact`)

1. Pure 8-limb Comba squaring (`combaSqr16`, `combaSqr16_val`), shared by BOTH
   `FE_SQR_COMPACT` (`c0@0x08e8`, `c1@0x092c`, `c3@0x0910`) AND Core 2's inline
   `fe_sqr` (`c2@0x038c`).
2. Reflective macro executor for `FE_SQR_COMPACT` (`.Lsqc_acc`, `.Lsqc_acc_odd`,
   `.Lsqc_fin_odd`, `.Lsqc_fin_even`, 187 instructions) gluing directly into
   `montRed8Lazy_c{0,1,3}_exec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (bv32_even_and_not1)

@[expose] public section

/-! ## 1. Pure Comba Squaring Primitives & Arithmetic -/

private theorem bv32_add_carry_sq (a b : BitVec 32) :
    (a + b).toNat + 2 ^ 32 * (if (a + b).ult b then 1#32 else 0#32).toNat =
      a.toNat + b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  simp only [BitVec.ult, BitVec.toNat_add]
  by_cases h : (a.toNat + b.toNat) % 2 ^ 32 < b.toNat <;>
    simp only [h, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
      show (1#32 : BitVec 32).toNat = 1 from rfl, show (0#32 : BitVec 32).toNat = 0 from rfl] <;>
    omega

private theorem bv32_mul_mulhu_exact (a b : BitVec 32) :
    (a * b).toNat + 2 ^ 32 * (rvMulhu a b).toNat = a.toNat * b.toNat := by
  have hlo : (a * b).toNat = (a.toNat * b.toNat) % 2 ^ 32 := BitVec.toNat_mul a b
  have hhi : (rvMulhu a b).toNat = (a.toNat * b.toNat) / 2 ^ 32 := by
    unfold rvMulhu
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_mul, BitVec.toNat_setWidth,
      Nat.shiftRight_eq_div_pow]
    have ha := a.isLt; have hb := b.isLt
    have h1 : a.toNat % 2 ^ 64 = a.toNat := Nat.mod_eq_of_lt (by omega)
    have h2 : b.toNat % 2 ^ 64 = b.toNat := Nat.mod_eq_of_lt (by omega)
    have hmul : a.toNat * b.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt
        (Nat.mul_le_mul (by omega : a.toNat ≤ 2 ^ 32 - 1) (by omega : b.toNat ≤ 2 ^ 32 - 1))
        (by decide)
    rw [h1, h2, Nat.mod_eq_of_lt hmul]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hlo, hhi]
  exact Nat.mod_add_div (a.toNat * b.toNat) (2 ^ 32)

private theorem bv32_ite01_le (b : Bool) : (if b then 1#32 else 0#32).toNat ≤ 1 := by
  cases b <;> decide

private theorem bv32_mulhu_le (a b : BitVec 32) : (rvMulhu a b).toNat ≤ 2 ^ 32 - 2 := by
  have hm := bv32_mul_mulhu_exact a b
  have ha := a.isLt; have hb := b.isLt
  have hle : a.toNat * b.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hbd : (2 ^ 32 - 1) * (2 ^ 32 - 1) < 2 ^ 32 * (2 ^ 32 - 1) := by decide
  have hlt : 2 ^ 32 * (rvMulhu a b).toNat < 2 ^ 32 * (2 ^ 32 - 1) := by omega
  have hlt2 := Nat.lt_of_mul_lt_mul_left hlt
  omega

private theorem bv32_sq_lo_le (a : BitVec 32) : (a * a).toNat ≤ 2 ^ 32 - 7 := by
  have hlt := (a * a).isLt
  have hmod16 : (a * a).toNat % 16 = (a.toNat % 16) * (a.toNat % 16) % 16 := by
    rw [BitVec.toNat_mul]
    have hdiv : 2 ^ 32 % 16 = 0 := by decide
    have h1 : (a.toNat * a.toNat) % 2 ^ 32 % 16 = (a.toNat * a.toNat) % 16 := by
      have hk : 2 ^ 32 = 16 * 2 ^ 28 := by decide
      rw [hk, Nat.mod_mul_right_mod]
    rw [h1, Nat.mul_mod]
  have hrem : (a.toNat % 16) * (a.toNat % 16) % 16 ≤ 9 := by
    have hlt16 : a.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
    generalize a.toNat % 16 = r at hlt16
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
        r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl <;>
      decide
  omega

private theorem bv32_shl1_pair (w : BitVec 32) :
    (w <<< 1).toNat + 2 ^ 32 * (w.ushiftRight 31).toNat = 2 * w.toNat ∧
    (w <<< 1).toNat % 2 = 0 ∧ (w.ushiftRight 31).toNat ≤ 1 := by
  have hw := w.isLt
  have hsh : (w <<< 1).toNat = (2 * w.toNat) % 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft]; simp only [Nat.shiftLeft_eq]; rw [Nat.mul_comm]
  have hsr : (w.ushiftRight 31).toNat = w.toNat / 2 ^ 31 := by
    rw [show w.ushiftRight 31 = w >>> 31 from rfl, BitVec.toNat_ushiftRight]
    simp only [Nat.shiftRight_eq_div_pow]
  rw [hsh, hsr]; omega

/-- `.Lsqc_acc`: accumulate `(lo, hi)` into 3-limb accumulator `(t0, t1, t2)`. -/
def sqcAcc (t0 t1 t2 lo hi : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 :=
  let t0' := t0 + lo
  let c0 := if t0'.ult lo then 1#32 else 0#32
  let hi' := hi + c0
  let t1' := t1 + hi'
  let c1 := if t1'.ult hi' then 1#32 else 0#32
  let t2' := t2 + c1
  (t0', t1', t2')

/-- `.Lsqc_fin_odd`: emit odd column `2 * t0 + a5 + a0` and shift `(t1, t2) -> (t0', t1')`. -/
def sqcFinOdd (t0 a0 a5 : BitVec 32) : BitVec 32 × BitVec 32 :=
  let a4 := t0.ushiftRight 31
  let out := ((t0 <<< 1) + a5) + a0
  let c := if out.ult a0 then 1#32 else 0#32
  (out, c + a4)

/-- `.Lsqc_fin_even`: emit even column `a_i^2 + a0 + 2 * t0` and produce `(out, a0', a5')`. -/
def sqcFinEven (t0 a0 sqLo sqHi : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 :=
  let a5' := t0.ushiftRight 31
  let s := t0 <<< 1
  let out := (sqLo + a0) + s
  let c := if out.ult s then 1#32 else 0#32
  (out, sqHi + c, a5')

theorem sqcAcc_arith {t0 t1 t2 a b t0' t1' t2' : BitVec 32} (ht2 : t2.toNat < 16)
    (h : sqcAcc t0 t1 t2 (a * b) (rvMulhu a b) = (t0', t1', t2')) :
    t0'.toNat + 2 ^ 32 * t1'.toNat + 2 ^ 64 * t2'.toNat =
      t0.toNat + 2 ^ 32 * t1.toNat + 2 ^ 64 * t2.toNat + a.toNat * b.toNat ∧
    t2'.toNat ≤ t2.toNat + 1 := by
  unfold sqcAcc at h; simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  have hm := bv32_mul_mulhu_exact a b
  have hhi := bv32_mulhu_le a b
  have ha0 := bv32_add_carry_sq t0 (a * b)
  have hc0 : (if (t0 + a * b).ult (a * b) then 1#32 else 0#32).toNat ≤ 1 := bv32_ite01_le _
  have hhi' : (rvMulhu a b + if (t0 + a * b).ult (a * b) then 1#32 else 0#32).toNat =
      (rvMulhu a b).toNat + (if (t0 + a * b).ult (a * b) then 1#32 else 0#32).toNat := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have ha1 := bv32_add_carry_sq t1 (rvMulhu a b + if (t0 + a * b).ult (a * b) then 1#32 else 0#32)
  have hc1 : (if (t1 + (rvMulhu a b + if (t0 + a * b).ult (a * b) then 1#32 else 0#32)).ult
      (rvMulhu a b + if (t0 + a * b).ult (a *
        b) then 1#32 else 0#32) then 1#32 else 0#32).toNat ≤ 1 :=
    bv32_ite01_le _
  have ht2' : (t2 + if (t1 + (rvMulhu a b + if (t0 + a * b).ult (a * b) then 1#32 else 0#32)).ult
      (rvMulhu a b + if (t0 + a * b).ult (a * b) then 1#32 else 0#32) then 1#32 else 0#32).toNat =
      t2.toNat + (if (t1 + (rvMulhu a b + if (t0 + a * b).ult (a * b) then 1#32 else 0#32)).ult
        (rvMulhu a b + if (t0 + a * b).ult (a *
          b) then 1#32 else 0#32) then 1#32 else 0#32).toNat := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  rw [ht2']; rw [hhi'] at ha1
  have h64 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
  refine ⟨?_, by omega⟩
  lia

theorem sqcFinOdd_arith {t0 a0 a5 out a0' : BitVec 32} (ha5 : a5.toNat ≤ 1)
    (h : sqcFinOdd t0 a0 a5 = (out, a0')) :
    out.toNat + 2 ^ 32 * a0'.toNat = 2 * t0.toNat + a5.toNat + a0.toNat ∧ a0'.toNat ≤ 2 := by
  unfold sqcFinOdd at h; simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  have ⟨hsh, hev, htop⟩ := bv32_shl1_pair t0
  have hlt := (t0 <<< 1).isLt
  have h1 : ((t0 <<< 1) + a5).toNat = (t0 <<< 1).toNat + a5.toNat := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have ha := bv32_add_carry_sq ((t0 <<< 1) + a5) a0
  have hc : (if ((t0 <<< 1) + a5 + a0).ult a0 then 1#32 else 0#32).toNat ≤ 1 := bv32_ite01_le _
  have ha0' : ((if ((t0 <<< 1) + a5 + a0).ult a0 then 1#32 else 0#32) + t0.ushiftRight 31).toNat =
      (if ((t0 <<< 1) + a5 + a0).ult a0 then 1#32 else 0#32).toNat + (t0.ushiftRight 31).toNat := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  rw [ha0']; rw [h1] at ha
  exact ⟨by omega, by omega⟩

theorem sqcFinEven_arith {t0 a0 a out a0' a5' : BitVec 32} (ha0 : a0.toNat ≤ 2)
    (h : sqcFinEven t0 a0 (a * a) (rvMulhu a a) = (out, a0', a5')) :
    out.toNat + 2 ^ 32 * (a0'.toNat + a5'.toNat) = a.toNat * a.toNat + a0.toNat + 2 * t0.toNat ∧
    a5'.toNat ≤ 1 := by
  unfold sqcFinEven at h; simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  have hm := bv32_mul_mulhu_exact a a
  have hlo := bv32_sq_lo_le a
  have hhi := bv32_mulhu_le a a
  have ⟨hsh, _, htop⟩ := bv32_shl1_pair t0
  have h1 : (a * a + a0).toNat = (a * a).toNat + a0.toNat := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have ha := bv32_add_carry_sq (a * a + a0) (t0 <<< 1)
  have hc : (if (a * a + a0 + (t0 <<< 1)).ult (t0 <<< 1) then 1#32 else 0#32).toNat ≤ 1 :=
    bv32_ite01_le _
  have ha0' : (rvMulhu a a +
    if (a * a + a0 + (t0 <<< 1)).ult (t0 <<< 1) then 1#32 else 0#32).toNat =
      (rvMulhu a a).toNat +
        (if (a * a + a0 + (t0 <<< 1)).ult (t0 <<< 1) then 1#32 else 0#32).toNat := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  rw [ha0']; rw [h1] at ha
  exact ⟨by omega, htop⟩

def sqcB2 {α β δ : Type} (p : α × β) (f : α → β → δ) : δ := f p.1 p.2
def sqcB3 {α β γ δ : Type} (p : α × β × γ) (f : α → β → γ → δ) : δ := f p.1 p.2.1 p.2.2
theorem sqcB2_mk {α β δ : Type} (a : α) (b : β) (f : α → β → δ) :
    sqcB2 (a, b) f = f a b := rfl
theorem sqcB3_mk {α β γ δ : Type} (a : α) (b : β) (c : γ) (f : α → β → γ → δ) :
    sqcB3 (a, b, c) f = f a b c := rfl

/-- Pure 15-column Comba squaring computing `x^2` as `Fe16` (exact bit-for-bit model of
    BOTH `FE_SQR_COMPACT` on `c0/c1/c3` and inline `fe_sqr` on `c2`). -/
noncomputable def combaSqr16 (x : Fe8) : Fe16 :=
  sqcB2 (sqcFinOdd (x.l0 * x.l1) (rvMulhu x.l0 x.l0) 0#32) fun w1 a0_1 =>
  sqcB3 (sqcAcc (rvMulhu x.l0 x.l1) 0#32 0#32 (x.l0 * x.l2) (rvMulhu x.l0 x.l2)) fun t0_2 t1_2 _ =>
  sqcB3 (sqcFinEven t0_2 a0_1 (x.l1 * x.l1) (rvMulhu x.l1 x.l1)) fun w2 a0_2 a5_2 =>
  sqcB3 (sqcAcc t1_2 0#32 0#32 (x.l0 * x.l3) (rvMulhu x.l0 x.l3)) fun t0_3a t1_3a _ =>
  sqcB3 (sqcAcc t0_3a t1_3a 0#32 (x.l1 * x.l2) (rvMulhu x.l1 x.l2)) fun t0_3 t1_3 t2_3 =>
  sqcB2 (sqcFinOdd t0_3 a0_2 a5_2) fun w3 a0_3 =>
  sqcB3 (sqcAcc t1_3 t2_3 0#32 (x.l0 * x.l4) (rvMulhu x.l0 x.l4)) fun t0_4a t1_4a t2_4a =>
  sqcB3 (sqcAcc t0_4a t1_4a t2_4a (x.l1 * x.l3) (rvMulhu x.l1 x.l3)) fun t0_4 t1_4 t2_4 =>
  sqcB3 (sqcFinEven t0_4 a0_3 (x.l2 * x.l2) (rvMulhu x.l2 x.l2)) fun w4 a0_4 a5_4 =>
  sqcB3 (sqcAcc t1_4 t2_4 0#32 (x.l0 * x.l5) (rvMulhu x.l0 x.l5)) fun t0_5a t1_5a t2_5a =>
  sqcB3 (sqcAcc t0_5a t1_5a t2_5a (x.l1 * x.l4) (rvMulhu x.l1 x.l4)) fun t0_5b t1_5b t2_5b =>
  sqcB3 (sqcAcc t0_5b t1_5b t2_5b (x.l2 * x.l3) (rvMulhu x.l2 x.l3)) fun t0_5 t1_5 t2_5 =>
  sqcB2 (sqcFinOdd t0_5 a0_4 a5_4) fun w5 a0_5 =>
  sqcB3 (sqcAcc t1_5 t2_5 0#32 (x.l0 * x.l6) (rvMulhu x.l0 x.l6)) fun t0_6a t1_6a t2_6a =>
  sqcB3 (sqcAcc t0_6a t1_6a t2_6a (x.l1 * x.l5) (rvMulhu x.l1 x.l5)) fun t0_6b t1_6b t2_6b =>
  sqcB3 (sqcAcc t0_6b t1_6b t2_6b (x.l2 * x.l4) (rvMulhu x.l2 x.l4)) fun t0_6 t1_6 t2_6 =>
  sqcB3 (sqcFinEven t0_6 a0_5 (x.l3 * x.l3) (rvMulhu x.l3 x.l3)) fun w6 a0_6 a5_6 =>
  sqcB3 (sqcAcc t1_6 t2_6 0#32 (x.l0 * x.l7) (rvMulhu x.l0 x.l7)) fun t0_7a t1_7a t2_7a =>
  sqcB3 (sqcAcc t0_7a t1_7a t2_7a (x.l1 * x.l6) (rvMulhu x.l1 x.l6)) fun t0_7b t1_7b t2_7b =>
  sqcB3 (sqcAcc t0_7b t1_7b t2_7b (x.l2 * x.l5) (rvMulhu x.l2 x.l5)) fun t0_7c t1_7c t2_7c =>
  sqcB3 (sqcAcc t0_7c t1_7c t2_7c (x.l3 * x.l4) (rvMulhu x.l3 x.l4)) fun t0_7 t1_7 t2_7 =>
  sqcB2 (sqcFinOdd t0_7 a0_6 a5_6) fun w7 a0_7 =>
  sqcB3 (sqcAcc t1_7 t2_7 0#32 (x.l1 * x.l7) (rvMulhu x.l1 x.l7)) fun t0_8a t1_8a t2_8a =>
  sqcB3 (sqcAcc t0_8a t1_8a t2_8a (x.l2 * x.l6) (rvMulhu x.l2 x.l6)) fun t0_8b t1_8b t2_8b =>
  sqcB3 (sqcAcc t0_8b t1_8b t2_8b (x.l3 * x.l5) (rvMulhu x.l3 x.l5)) fun t0_8 t1_8 t2_8 =>
  sqcB3 (sqcFinEven t0_8 a0_7 (x.l4 * x.l4) (rvMulhu x.l4 x.l4)) fun w8 a0_8 a5_8 =>
  sqcB3 (sqcAcc t1_8 t2_8 0#32 (x.l2 * x.l7) (rvMulhu x.l2 x.l7)) fun t0_9a t1_9a t2_9a =>
  sqcB3 (sqcAcc t0_9a t1_9a t2_9a (x.l3 * x.l6) (rvMulhu x.l3 x.l6)) fun t0_9b t1_9b t2_9b =>
  sqcB3 (sqcAcc t0_9b t1_9b t2_9b (x.l4 * x.l5) (rvMulhu x.l4 x.l5)) fun t0_9 t1_9 t2_9 =>
  sqcB2 (sqcFinOdd t0_9 a0_8 a5_8) fun w9 a0_9 =>
  sqcB3 (sqcAcc t1_9 t2_9 0#32 (x.l3 * x.l7) (rvMulhu x.l3 x.l7)) fun t0_10a t1_10a t2_10a =>
  sqcB3 (sqcAcc t0_10a t1_10a t2_10a (x.l4 * x.l6) (rvMulhu x.l4 x.l6)) fun t0_10 t1_10 t2_10 =>
  sqcB3 (sqcFinEven t0_10 a0_9 (x.l5 * x.l5) (rvMulhu x.l5 x.l5)) fun w10 a0_10 a5_10 =>
  sqcB3 (sqcAcc t1_10 t2_10 0#32 (x.l4 * x.l7) (rvMulhu x.l4 x.l7)) fun t0_11a t1_11a t2_11a =>
  sqcB3 (sqcAcc t0_11a t1_11a t2_11a (x.l5 * x.l6) (rvMulhu x.l5 x.l6)) fun t0_11 t1_11 t2_11 =>
  sqcB2 (sqcFinOdd t0_11 a0_10 a5_10) fun w11 a0_11 =>
  sqcB3 (sqcAcc t1_11 t2_11 0#32 (x.l5 * x.l7) (rvMulhu x.l5 x.l7)) fun t0_12 t1_12 _ =>
  sqcB3 (sqcFinEven t0_12 a0_11 (x.l6 * x.l6) (rvMulhu x.l6 x.l6)) fun w12 a0_12 a5_12 =>
  sqcB3 (sqcAcc t1_12 0#32 0#32 (x.l6 * x.l7) (rvMulhu x.l6 x.l7)) fun t0_13 t1_13 _ =>
  sqcB2 (sqcFinOdd t0_13 a0_12 a5_12) fun w13 a0_13 =>
  sqcB3 (sqcFinEven t1_13 a0_13 (x.l7 * x.l7) (rvMulhu x.l7 x.l7)) fun w14 a0_14 a5_14 =>
    { lo := { l0 := x.l0 * x.l0, l1 := w1, l2 := w2, l3 := w3, l4 := w4, l5 := w5, l6 := w6,
              l7 := w7 },
      hi := { l0 := w8, l1 := w9, l2 := w10, l3 := w11, l4 := w12, l5 := w13, l6 := w14,
              l7 := a0_14 + a5_14 } }

/-- Pure symbolic 8-limb square identity in Horner form (valid for any radix `B : Nat`). -/
private theorem horner8_sq_sym (B x0 x1 x2 x3 x4 x5 x6 x7 : Nat) :
    let X := x0 + B * (x1 + B * (x2 + B * (x3 + B * (x4 + B * (x5 + B * (x6 + B * x7))))))
    X * X =
      x0 * x0 + B * (
      2 * (x0 * x1) + B * (
      (x1 * x1 + 2 * (x0 * x2)) + B * (
      2 * (x0 * x3 + x1 * x2) + B * (
      (x2 * x2 + 2 * (x0 * x4 + x1 * x3)) + B * (
      2 * (x0 * x5 + x1 * x4 + x2 * x3) + B * (
      (x3 * x3 + 2 * (x0 * x6 + x1 * x5 + x2 * x4)) + B * (
      2 * (x0 * x7 + x1 * x6 + x2 * x5 + x3 * x4) + B * (
      (x4 * x4 + 2 * (x1 * x7 + x2 * x6 + x3 * x5)) + B * (
      2 * (x2 * x7 + x3 * x6 + x4 * x5) + B * (
      (x5 * x5 + 2 * (x3 * x7 + x4 * x6)) + B * (
      2 * (x4 * x7 + x5 * x6) + B * (
      (x6 * x6 + 2 * (x5 * x7)) + B * (
      2 * (x6 * x7) + B * (x7 * x7)))))))))))))) := by
  dsimp only
  grind

/-- Single Horner telescoping step: `w + B * (c + R) = rhs + B * R` when `w + B * c = rhs`. -/
private theorem horner_col_eq (B w c R rhs : Nat) (h : w + B * c = rhs) :
    w + B * (c + R) = rhs + B * R := by
  rw [Nat.mul_add, ← Nat.add_assoc, h]

/-- Odd column telescoping step: given `t0 + B*t1 + B^2*t2 = t1_prev + B*t2_prev + S` and
    `w + B*a0' = 2*t0 + a5 + a0`, push `(w, a0', t1, t2)` one Horner level. -/
private theorem comba_odd_tel (B w a0 a5 a0' t0 t1 t2 t1p t2p S R : Nat)
    (hacc : t0 + B * t1 + B * B * t2 = t1p + B * t2p + S)
    (hfin : w + B * a0' = 2 * t0 + a5 + a0) :
    w + B * (a0' + 2 * t1 + B * (2 * t2) + R) =
      (a0 + a5 + 2 * t1p) + B * (2 * t2p + R) + 2 * S := by
  have h1 : w + B * (a0' + 2 * t1 + B * (2 * t2) + R) =
      (2 * t0 + a5 + a0) + B * (2 * t1 + B * (2 * t2) + R) := by
    have := horner_col_eq B w a0' (2 * t1 + B * (2 * t2) + R) (2 * t0 + a5 + a0) hfin
    simpa only [Nat.add_assoc] using this
  rw [h1]
  have h2 : 2 * t0 + B * (2 * t1) + B * (B * (2 * t2)) = 2 * (t0 + B * t1 + B * B * t2) := by
    grind
  rw [Nat.mul_add, Nat.mul_add]
  have h3 : 2 * (t0 + B * t1 + B * B * t2) = 2 * t1p + B * (2 * t2p) + 2 * S := by
    rw [hacc]; grind
  grind

/-- Even column telescoping step: given `t0 + B*t1 + B^2*t2 = t1_prev + B*t2_prev + S` and
    `w + B*(a0' + a5') = diag + a0 + 2*t0`, push `(w, a0', a5', t1, t2)` one Horner level. -/
private theorem comba_even_tel (B w a0 a0' a5' t0 t1 t2 t1p t2p diag S R : Nat)
    (hacc : t0 + B * t1 + B * B * t2 = t1p + B * t2p + S)
    (hfin : w + B * (a0' + a5') = diag + a0 + 2 * t0) :
    w + B * (a0' + a5' + 2 * t1 + B * (2 * t2) + R) =
      (a0 + 2 * t1p) + B * (2 * t2p + R) + (diag + 2 * S) := by
  have h1 : w + B * ((a0' + a5') + (2 * t1 + B * (2 * t2) + R)) =
      (diag + a0 + 2 * t0) + B * (2 * t1 + B * (2 * t2) + R) :=
    horner_col_eq B w (a0' + a5') (2 * t1 + B * (2 * t2) + R) (diag + a0 + 2 * t0) hfin
  have h1' : w + B * (a0' + a5' + 2 * t1 + B * (2 * t2) + R) =
      (diag + a0 + 2 * t0) + B * (2 * t1 + B * (2 * t2) + R) := by
    simpa only [Nat.add_assoc] using h1
  rw [h1']
  have h2 : 2 * (t0 + B * t1 + B * B * t2) = 2 * t1p + B * (2 * t2p) + 2 * S := by
    rw [hacc]; grind
  grind

private theorem comba_odd_step {B w a0 a5 a0' t0 t1 t2 t1p t2p S R1 R2 K : Nat}
    (hprev : K = (a0' + 2 * t1) + B * (2 * t2 + R1) + R2)
    (hacc : t0 + B * t1 + B * B * t2 = t1p + B * t2p + S)
    (hfin : w + B * a0' = 2 * t0 + a5 + a0) :
    w + B * K = (a0 + a5 + 2 * t1p) + B * (2 * t2p + (R2 + B * R1)) + 2 * S := by
  rw [hprev]
  have hr : (a0' + 2 * t1) + B * (2 * t2 + R1) + R2 =
      a0' + 2 * t1 + B * (2 * t2) + (R2 + B * R1) := by rw [Nat.mul_add]; omega
  rw [hr]
  exact comba_odd_tel B w a0 a5 a0' t0 t1 t2 t1p t2p S (R2 + B * R1) hacc hfin

private theorem comba_even_step {B w a0 a0' a5' t0 t1 t2 t1p t2p diag S R1 R2 K : Nat}
    (hprev : K = (a0' + a5' + 2 * t1) + B * (2 * t2 + R1) + R2)
    (hacc : t0 + B * t1 + B * B * t2 = t1p + B * t2p + S)
    (hfin : w + B * (a0' + a5') = diag + a0 + 2 * t0) :
    w + B * K = (a0 + 2 * t1p) + B * (2 * t2p + (R2 + B * R1)) + (diag + 2 * S) := by
  rw [hprev]
  have hr : (a0' + a5' + 2 * t1) + B * (2 * t2 + R1) + R2 =
      a0' + a5' + 2 * t1 + B * (2 * t2) + (R2 + B * R1) := by rw [Nat.mul_add]; omega
  rw [hr]
  exact comba_even_tel B w a0 a0' a5' t0 t1 t2 t1p t2p diag S (R2 + B * R1) hacc hfin

private theorem acc1_z {t0 t1 t2 t1p a b : BitVec 32}
    (h : t0.toNat + 2 ^ 32 * t1.toNat + 2 ^ 64 * t2.toNat =
      t1p.toNat + 2 ^ 32 * 0 + 2 ^ 64 * 0 + a.toNat * b.toNat) :
    t0.toNat + 2 ^ 32 * t1.toNat + 2 ^ 32 * 2 ^ 32 * 0 =
      t1p.toNat + 2 ^ 32 * 0 + a.toNat * b.toNat := by
  have h1 := t1p.isLt; have ha := a.isLt; have hb := b.isLt
  have hmul : a.toNat * b.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hbd : (2 ^ 32 - 1) + (2 ^ 32 - 1) * (2 ^ 32 - 1) < 2 ^ 64 := by decide
  have ht2 : t2.toNat = 0 := by omega
  have h64 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
  rw [h64]; omega

private theorem acc1_z12 {t0 t1 t2 t0p t1p t2p t0pp t1pp t2pp t0q t1q t2q t1r t2r
    a b c d e f g h i j k l m n p q : BitVec 32}
    (h9 : t0q.toNat + 2 ^ 32 * t1q.toNat + 2 ^ 32 * 2 ^ 32 * t2q.toNat =
      t1r.toNat + 2 ^ 32 * t2r.toNat + (k.toNat * l.toNat + m.toNat * n.toNat + p.toNat * q.toNat))
    (ht2r : t2r.toNat ≤ 3)
    (h10 : t0pp.toNat + 2 ^ 32 * t1pp.toNat + 2 ^ 32 * 2 ^ 32 * t2pp.toNat =
      t1q.toNat + 2 ^ 32 * t2q.toNat + (g.toNat * h.toNat + i.toNat * j.toNat))
    (h11 : t0p.toNat + 2 ^ 32 * t1p.toNat + 2 ^ 32 * 2 ^ 32 * t2p.toNat =
      t1pp.toNat + 2 ^ 32 * t2pp.toNat + (c.toNat * d.toNat + e.toNat * f.toNat))
    (h12 : t0.toNat + 2 ^ 32 * t1.toNat + 2 ^ 64 * t2.toNat =
      t1p.toNat + 2 ^ 32 * t2p.toNat + 2 ^ 64 * 0 + a.toNat * b.toNat) :
    t0.toNat + 2 ^ 32 * t1.toNat + 2 ^ 32 * 2 ^ 32 * 0 =
      t1p.toNat + 2 ^ 32 * t2p.toNat + a.toNat * b.toNat := by
  have hB2 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
  have mul_bd : ∀ u v : BitVec 32, u.toNat * v.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    fun u v => Nat.mul_le_mul (Nat.le_sub_one_of_lt u.isLt) (Nat.le_sub_one_of_lt v.isLt)
  have hkl := mul_bd k l; have hmn := mul_bd m n; have hpq := mul_bd p q
  have hgh := mul_bd g h; have hij := mul_bd i j
  have hcd := mul_bd c d; have hef := mul_bd e f; have hab := mul_bd a b
  have h1r := t1r.isLt
  have hsub9 : (2 ^ 32 - 1) + 2 ^ 32 * 3 + 3 * ((2 ^ 32 - 1) * (2 ^ 32 - 1)) < 3 * 2 ^ 64 := by
    decide
  have ht9 : t1q.toNat + 2 ^ 32 * t2q.toNat ≤ 3 * 2 ^ 32 - 1 := by
    have hlt : 2 ^ 32 * (t1q.toNat + 2 ^ 32 * t2q.toNat) < 2 ^ 32 * (3 * 2 ^ 32) := by
      have h1 : 2 ^ 32 * (3 * 2 ^ 32) = 3 * 2 ^ 64 := by decide
      rw [h1, Nat.mul_add, ← Nat.mul_assoc]; omega
    have := Nat.lt_of_mul_lt_mul_left hlt; omega
  have hsub10 : (3 * 2 ^ 32 - 1) + 2 * ((2 ^ 32 - 1) * (2 ^ 32 - 1)) < 2 * 2 ^ 64 := by decide
  have ht10 : t1pp.toNat + 2 ^ 32 * t2pp.toNat ≤ 2 * 2 ^ 32 - 1 := by
    have hlt : 2 ^ 32 * (t1pp.toNat + 2 ^ 32 * t2pp.toNat) < 2 ^ 32 * (2 * 2 ^ 32) := by
      have h1 : 2 ^ 32 * (2 * 2 ^ 32) = 2 * 2 ^ 64 := by decide
      rw [h1, Nat.mul_add, ← Nat.mul_assoc]; omega
    have := Nat.lt_of_mul_lt_mul_left hlt; omega
  have hsub11 : (2 * 2 ^ 32 - 1) + 2 * ((2 ^ 32 - 1) * (2 ^ 32 - 1)) < 2 * 2 ^ 64 - 2 ^ 32 := by
    decide
  have ht11 : t1p.toNat + 2 ^ 32 * t2p.toNat ≤ 2 * 2 ^ 32 - 2 := by
    have hlt : 2 ^ 32 * (t1p.toNat + 2 ^ 32 * t2p.toNat) < 2 ^ 32 * (2 * 2 ^ 32 - 1) := by
      have h1 : 2 ^ 32 * (2 * 2 ^ 32 - 1) = 2 * 2 ^ 64 - 2 ^ 32 := by decide
      rw [h1, Nat.mul_add, ← Nat.mul_assoc]; omega
    have := Nat.lt_of_mul_lt_mul_left hlt; omega
  have hbd2 : (2 * 2 ^ 32 - 2) + (2 ^ 32 - 1) * (2 ^ 32 - 1) < 2 ^ 64 := by decide
  rw [hB2]; omega

private theorem acc2_comb {t0a t1a t2a t0 t1 t2 t1p t2p s1 s2 : Nat}
    (h1 : t0a + 2 ^ 32 * t1a + 2 ^ 64 * t2a = t1p + 2 ^ 32 * t2p + 2 ^ 64 * 0 + s1)
    (h2 : t0 + 2 ^ 32 * t1 + 2 ^ 64 * t2 = t0a + 2 ^ 32 * t1a + 2 ^ 64 * t2a + s2) :
    t0 + 2 ^ 32 * t1 + 2 ^ 32 * 2 ^ 32 * t2 = t1p + 2 ^ 32 * t2p + (s1 + s2) := by
  have h64 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
  rw [h64, h2, h1]; simp only [Nat.mul_zero, Nat.add_zero, Nat.add_assoc]

private theorem acc3_comb {t0a t1a t2a t0b t1b t2b t0 t1 t2 t1p t2p s1 s2 s3 : Nat}
    (h1 : t0a + 2 ^ 32 * t1a + 2 ^ 64 * t2a = t1p + 2 ^ 32 * t2p + 2 ^ 64 * 0 + s1)
    (h2 : t0b + 2 ^ 32 * t1b + 2 ^ 64 * t2b = t0a + 2 ^ 32 * t1a + 2 ^ 64 * t2a + s2)
    (h3 : t0 + 2 ^ 32 * t1 + 2 ^ 64 * t2 = t0b + 2 ^ 32 * t1b + 2 ^ 64 * t2b + s3) :
    t0 + 2 ^ 32 * t1 + 2 ^ 32 * 2 ^ 32 * t2 = t1p + 2 ^ 32 * t2p + (s1 + s2 + s3) := by
  have h64 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
  rw [h64, h3, h2, h1]; simp only [Nat.mul_zero, Nat.add_zero, Nat.add_assoc]

private theorem acc4_comb {t0a t1a t2a t0b t1b t2b t0c t1c t2c t0 t1 t2 t1p t2p s1 s2 s3 s4 : Nat}
    (h1 : t0a + 2 ^ 32 * t1a + 2 ^ 64 * t2a = t1p + 2 ^ 32 * t2p + 2 ^ 64 * 0 + s1)
    (h2 : t0b + 2 ^ 32 * t1b + 2 ^ 64 * t2b = t0a + 2 ^ 32 * t1a + 2 ^ 64 * t2a + s2)
    (h3 : t0c + 2 ^ 32 * t1c + 2 ^ 64 * t2c = t0b + 2 ^ 32 * t1b + 2 ^ 64 * t2b + s3)
    (h4 : t0 + 2 ^ 32 * t1 + 2 ^ 64 * t2 = t0c + 2 ^ 32 * t1c + 2 ^ 64 * t2c + s4) :
    t0 + 2 ^ 32 * t1 + 2 ^ 32 * 2 ^ 32 * t2 = t1p + 2 ^ 32 * t2p + (s1 + s2 + s3 + s4) := by
  have h64 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
  rw [h64, h4, h3, h2, h1]; simp only [Nat.mul_zero, Nat.add_zero, Nat.add_assoc]

private theorem lt16_s1 {n : Nat} (h : n ≤ 0 + 1) : n < 16 := Nat.lt_of_le_of_lt h (by decide)
private theorem lt16_s2 {n m : Nat} (h1 : m ≤ 0 + 1) (h2 : n ≤ m + 1) : n < 16 := by omega
private theorem lt16_s3 {n m k : Nat} (h1 : k ≤ 0 + 1) (h2 : m ≤ k + 1) (h3 : n ≤ m +
    1) : n < 16 := by omega
private theorem le3_s3 {n m k : Nat} (h1 : k ≤ 0 + 1) (h2 : m ≤ k + 1) (h3 : n ≤ m +
    1) : n ≤ 3 := by omega

private theorem horner15_top_lt (B w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 top X : Nat)
    (hBpos : 0 < B)
    (heq : w0 + B * (w1 + B * (w2 + B * (w3 + B * (w4 + B * (w5 + B * (w6 + B * (w7 +
           B * (w8 + B * (w9 + B *
             (w10 + B * (w11 + B * (w12 + B * (w13 + B * (w14 + B * top)))))))))))))) = X * X)
    (hX : X < B * (B * (B * (B * (B * (B * (B * B))))))) :
    top < B := by
  have hstep : ∀ (u v r : Nat), v ≤ r → B * v ≤ u + B * r :=
    fun u v r h => Nat.le_trans (Nat.mul_le_mul_left B h) (Nat.le_add_left _ _)
  have hge : B * (B *
    (B * (B * (B * (B * (B * (B * (B * (B * (B * (B * (B * (B * (B * top)))))))))))))) ≤ X * X := by
    rw [← heq]
    apply hstep; apply hstep; apply hstep; apply hstep; apply hstep
    apply hstep; apply hstep; apply hstep; apply hstep; apply hstep
    apply hstep; apply hstep; apply hstep; apply hstep; exact Nat.le_add_left _ _
  let B8 := B * (B * (B * (B * (B * (B * (B * B))))))
  have hB8pos : 0 < B8 := by
    have p2 := Nat.mul_pos hBpos hBpos; have p3 := Nat.mul_pos hBpos p2
    have p4 := Nat.mul_pos hBpos p3; have p5 := Nat.mul_pos hBpos p4
    have p6 := Nat.mul_pos hBpos p5; have p7 := Nat.mul_pos hBpos p6
    exact Nat.mul_pos hBpos p7
  have hsq : X * X < B8 * B8 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right X (Nat.le_of_lt hX))
      (Nat.mul_lt_mul_of_pos_left hX hB8pos)
  have hB16 : B8 * B8 = B *
    (B * (B * (B * (B * (B * (B * (B * (B * (B * (B * (B * (B * (B * (B * B)))))))))))))) := by
    dsimp only [B8]; simp only [Nat.mul_assoc]
  rw [hB16] at hsq
  have hlt := Nat.lt_of_le_of_lt hge hsq
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_mul_lt_mul_left
      (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left hlt))))))))))))))

private theorem fe8_val_horner_nat (x : Fe8) :
    x.val =
      x.l0.toNat + 2 ^ 32 * (x.l1.toNat + 2 ^ 32 * (x.l2.toNat + 2 ^ 32 * (x.l3.toNat +
      2 ^ 32 * (x.l4.toNat + 2 ^ 32 *
        (x.l5.toNat + 2 ^ 32 * (x.l6.toNat + 2 ^ 32 * x.l7.toNat)))))) := by
  unfold Fe8.val
  have h1 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
  have h2 : 2 ^ 32 * 2 ^ 64 = 2 ^ 96 := by decide
  have h3 : 2 ^ 32 * 2 ^ 96 = 2 ^ 128 := by decide
  have h4 : 2 ^ 32 * 2 ^ 128 = 2 ^ 160 := by decide
  have h5 : 2 ^ 32 * 2 ^ 160 = 2 ^ 192 := by decide
  have h6 : 2 ^ 32 * 2 ^ 192 = 2 ^ 224 := by decide
  simp only [Nat.mul_add, ← Nat.mul_assoc, h1, h2, h3, h4, h5, h6, Nat.add_assoc]

private theorem fe16_val_horner_nat (t : Fe16) :
    t.val =
      t.lo.l0.toNat + 2 ^ 32 * (t.lo.l1.toNat + 2 ^ 32 * (t.lo.l2.toNat + 2 ^ 32 * (t.lo.l3.toNat +
      2 ^ 32 * (t.lo.l4.toNat + 2 ^ 32 *
        (t.lo.l5.toNat + 2 ^ 32 * (t.lo.l6.toNat + 2 ^ 32 * (t.lo.l7.toNat +
      2 ^ 32 * (t.hi.l0.toNat + 2 ^ 32 *
        (t.hi.l1.toNat + 2 ^ 32 * (t.hi.l2.toNat + 2 ^ 32 * (t.hi.l3.toNat +
      2 ^ 32 * (t.hi.l4.toNat + 2 ^ 32 *
        (t.hi.l5.toNat + 2 ^ 32 * (t.hi.l6.toNat + 2 ^ 32 * t.hi.l7.toNat)))))))))))))) := by
  rw [Fe16.val, fe8_val_horner_nat t.lo, fe8_val_horner_nat t.hi]
  have h256 : 2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * 2 ^ 32)))))) =
    2 ^ 256 := by
    simp only [← Nat.pow_add]
  simp only [Nat.mul_add, ← Nat.mul_assoc, h256, Nat.add_assoc]

/-- Master arithmetic theorem: `(combaSqr16 x).val = x.val * x.val ≤ (2^256 - 1)^2`. -/
theorem combaSqr16_val (x : Fe8) :
    (combaSqr16 x).val = x.val * x.val ∧
      (combaSqr16 x).val ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1) := by
  have hxSqLe : x.val * x.val ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1) :=
    Nat.mul_le_mul (Nat.le_sub_one_of_lt x.val_lt) (Nat.le_sub_one_of_lt x.val_lt)
  -- Name every intermediate column value cleanly (zero let-duplication!)
  let w0 := x.l0 * x.l0; let a0_0 := rvMulhu x.l0 x.l0
  let t0_1 := x.l0 * x.l1; let t1_1 := rvMulhu x.l0 x.l1
  obtain ⟨w1, a0_1, hf1⟩ : ∃ w a, sqcFinOdd t0_1 a0_0 0#32 = (w, a) := ⟨_, _, rfl⟩
  obtain ⟨t0_2, t1_2, t2_2, ha2⟩ : ∃ a b c,
    sqcAcc t1_1 0#32 0#32 (x.l0 * x.l2) (rvMulhu x.l0 x.l2) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨w2, a0_2, a5_2, hf2⟩ : ∃ w a b,
    sqcFinEven t0_2 a0_1 (x.l1 * x.l1) (rvMulhu x.l1 x.l1) = (w, a, b) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_3a, t1_3a, t2_3a, ha3a⟩ : ∃ a b c,
    sqcAcc t1_2 0#32 0#32 (x.l0 * x.l3) (rvMulhu x.l0 x.l3) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_3, t1_3, t2_3, ha3⟩ : ∃ a b c,
    sqcAcc t0_3a t1_3a 0#32 (x.l1 * x.l2) (rvMulhu x.l1 x.l2) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨w3, a0_3, hf3⟩ : ∃ w a, sqcFinOdd t0_3 a0_2 a5_2 = (w, a) := ⟨_, _, rfl⟩
  obtain ⟨t0_4a, t1_4a, t2_4a, ha4a⟩ : ∃ a b c,
    sqcAcc t1_3 t2_3 0#32 (x.l0 * x.l4) (rvMulhu x.l0 x.l4) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_4, t1_4, t2_4, ha4⟩ : ∃ a b c,
    sqcAcc t0_4a t1_4a t2_4a (x.l1 * x.l3) (rvMulhu x.l1 x.l3) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨w4, a0_4, a5_4, hf4⟩ : ∃ w a b,
    sqcFinEven t0_4 a0_3 (x.l2 * x.l2) (rvMulhu x.l2 x.l2) = (w, a, b) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_5a, t1_5a, t2_5a, ha5a⟩ : ∃ a b c,
    sqcAcc t1_4 t2_4 0#32 (x.l0 * x.l5) (rvMulhu x.l0 x.l5) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_5b, t1_5b, t2_5b, ha5b⟩ : ∃ a b c,
    sqcAcc t0_5a t1_5a t2_5a (x.l1 * x.l4) (rvMulhu x.l1 x.l4) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_5, t1_5, t2_5, ha5⟩ : ∃ a b c,
    sqcAcc t0_5b t1_5b t2_5b (x.l2 * x.l3) (rvMulhu x.l2 x.l3) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨w5, a0_5, hf5⟩ : ∃ w a, sqcFinOdd t0_5 a0_4 a5_4 = (w, a) := ⟨_, _, rfl⟩
  obtain ⟨t0_6a, t1_6a, t2_6a, ha6a⟩ : ∃ a b c,
    sqcAcc t1_5 t2_5 0#32 (x.l0 * x.l6) (rvMulhu x.l0 x.l6) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_6b, t1_6b, t2_6b, ha6b⟩ : ∃ a b c,
    sqcAcc t0_6a t1_6a t2_6a (x.l1 * x.l5) (rvMulhu x.l1 x.l5) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_6, t1_6, t2_6, ha6⟩ : ∃ a b c,
    sqcAcc t0_6b t1_6b t2_6b (x.l2 * x.l4) (rvMulhu x.l2 x.l4) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨w6, a0_6, a5_6, hf6⟩ : ∃ w a b,
    sqcFinEven t0_6 a0_5 (x.l3 * x.l3) (rvMulhu x.l3 x.l3) = (w, a, b) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_7a, t1_7a, t2_7a, ha7a⟩ : ∃ a b c,
    sqcAcc t1_6 t2_6 0#32 (x.l0 * x.l7) (rvMulhu x.l0 x.l7) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_7b, t1_7b, t2_7b, ha7b⟩ : ∃ a b c,
    sqcAcc t0_7a t1_7a t2_7a (x.l1 * x.l6) (rvMulhu x.l1 x.l6) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_7c, t1_7c, t2_7c, ha7c⟩ : ∃ a b c,
    sqcAcc t0_7b t1_7b t2_7b (x.l2 * x.l5) (rvMulhu x.l2 x.l5) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_7, t1_7, t2_7, ha7⟩ : ∃ a b c,
    sqcAcc t0_7c t1_7c t2_7c (x.l3 * x.l4) (rvMulhu x.l3 x.l4) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨w7, a0_7, hf7⟩ : ∃ w a, sqcFinOdd t0_7 a0_6 a5_6 = (w, a) := ⟨_, _, rfl⟩
  obtain ⟨t0_8a, t1_8a, t2_8a, ha8a⟩ : ∃ a b c,
    sqcAcc t1_7 t2_7 0#32 (x.l1 * x.l7) (rvMulhu x.l1 x.l7) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_8b, t1_8b, t2_8b, ha8b⟩ : ∃ a b c,
    sqcAcc t0_8a t1_8a t2_8a (x.l2 * x.l6) (rvMulhu x.l2 x.l6) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_8, t1_8, t2_8, ha8⟩ : ∃ a b c,
    sqcAcc t0_8b t1_8b t2_8b (x.l3 * x.l5) (rvMulhu x.l3 x.l5) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨w8, a0_8, a5_8, hf8⟩ : ∃ w a b,
    sqcFinEven t0_8 a0_7 (x.l4 * x.l4) (rvMulhu x.l4 x.l4) = (w, a, b) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_9a, t1_9a, t2_9a, ha9a⟩ : ∃ a b c,
    sqcAcc t1_8 t2_8 0#32 (x.l2 * x.l7) (rvMulhu x.l2 x.l7) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_9b, t1_9b, t2_9b, ha9b⟩ : ∃ a b c,
    sqcAcc t0_9a t1_9a t2_9a (x.l3 * x.l6) (rvMulhu x.l3 x.l6) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_9, t1_9, t2_9, ha9⟩ : ∃ a b c,
    sqcAcc t0_9b t1_9b t2_9b (x.l4 * x.l5) (rvMulhu x.l4 x.l5) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨w9, a0_9, hf9⟩ : ∃ w a, sqcFinOdd t0_9 a0_8 a5_8 = (w, a) := ⟨_, _, rfl⟩
  obtain ⟨t0_10a, t1_10a, t2_10a, ha10a⟩ : ∃ a b c,
    sqcAcc t1_9 t2_9 0#32 (x.l3 * x.l7) (rvMulhu x.l3 x.l7) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_10, t1_10, t2_10, ha10⟩ : ∃ a b c,
    sqcAcc t0_10a t1_10a t2_10a (x.l4 * x.l6) (rvMulhu x.l4 x.l6) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨w10, a0_10, a5_10, hf10⟩ : ∃ w a b,
    sqcFinEven t0_10 a0_9 (x.l5 * x.l5) (rvMulhu x.l5 x.l5) = (w, a, b) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_11a, t1_11a, t2_11a, ha11a⟩ : ∃ a b c,
    sqcAcc t1_10 t2_10 0#32 (x.l4 * x.l7) (rvMulhu x.l4 x.l7) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_11, t1_11, t2_11, ha11⟩ : ∃ a b c,
    sqcAcc t0_11a t1_11a t2_11a (x.l5 * x.l6) (rvMulhu x.l5 x.l6) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨w11, a0_11, hf11⟩ : ∃ w a, sqcFinOdd t0_11 a0_10 a5_10 = (w, a) := ⟨_, _, rfl⟩
  obtain ⟨t0_12, t1_12, t2_12, ha12⟩ : ∃ a b c,
    sqcAcc t1_11 t2_11 0#32 (x.l5 * x.l7) (rvMulhu x.l5 x.l7) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨w12, a0_12, a5_12, hf12⟩ : ∃ w a b,
    sqcFinEven t0_12 a0_11 (x.l6 * x.l6) (rvMulhu x.l6 x.l6) = (w, a, b) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_13, t1_13, t2_13, ha13⟩ : ∃ a b c,
    sqcAcc t1_12 0#32 0#32 (x.l6 * x.l7) (rvMulhu x.l6 x.l7) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨w13, a0_13, hf13⟩ : ∃ w a, sqcFinOdd t0_13 a0_12 a5_12 = (w, a) := ⟨_, _, rfl⟩
  obtain ⟨w14, a0_14, a5_14, hf14⟩ : ∃ w a b,
    sqcFinEven t1_13 a0_13 (x.l7 * x.l7) (rvMulhu x.l7 x.l7) = (w, a, b) := ⟨_, _, _, rfl⟩
  -- Unfold combaSqr16 to these exact 16 words
  have hSqrEq : combaSqr16 x =
      Fe16.mk (Fe8.mk w0 w1 w2 w3 w4 w5 w6 w7) (Fe8.mk w8 w9 w10 w11 w12 w13 w14 (a0_14 +
        a5_14)) := by
    unfold combaSqr16
    rw [hf1, sqcB2_mk, ha2, sqcB3_mk, hf2, sqcB3_mk,
        ha3a, sqcB3_mk, ha3, sqcB3_mk, hf3, sqcB2_mk,
        ha4a, sqcB3_mk, ha4, sqcB3_mk, hf4, sqcB3_mk,
        ha5a, sqcB3_mk, ha5b, sqcB3_mk, ha5, sqcB3_mk, hf5, sqcB2_mk,
        ha6a, sqcB3_mk, ha6b, sqcB3_mk, ha6, sqcB3_mk, hf6, sqcB3_mk,
        ha7a, sqcB3_mk, ha7b, sqcB3_mk, ha7c, sqcB3_mk, ha7, sqcB3_mk, hf7, sqcB2_mk,
        ha8a, sqcB3_mk, ha8b, sqcB3_mk, ha8, sqcB3_mk, hf8, sqcB3_mk,
        ha9a, sqcB3_mk, ha9b, sqcB3_mk, ha9, sqcB3_mk, hf9, sqcB2_mk,
        ha10a, sqcB3_mk, ha10, sqcB3_mk, hf10, sqcB3_mk,
        ha11a, sqcB3_mk, ha11, sqcB3_mk, hf11, sqcB2_mk,
        ha12, sqcB3_mk, hf12, sqcB3_mk, ha13, sqcB3_mk, hf13, sqcB2_mk,
        hf14, sqcB3_mk]
  -- Gather per-column equations via sqcAcc_arith / sqcFinOdd_arith / sqcFinEven_arith (ZERO omega!)
  have hz0 : (0#32 : BitVec 32).toNat = 0 := rfl
  have hm0 := bv32_mul_mulhu_exact x.l0 x.l0
  have hm1 := bv32_mul_mulhu_exact x.l0 x.l1
  have ⟨e1, b1⟩ := sqcFinOdd_arith (by decide) hf1; rw [hz0] at e1
  have ⟨e2a, _⟩ := sqcAcc_arith (by decide) ha2; rw [hz0] at e2a
  have c2acc := acc1_z e2a
  have ⟨e2, b2⟩ := sqcFinEven_arith b1 hf2
  have ⟨e3a, _⟩ := sqcAcc_arith (by decide) ha3a; rw [hz0] at e3a
  have c3a := acc1_z e3a
  have ⟨e3b, _⟩ := sqcAcc_arith (by decide) ha3; rw [hz0] at e3b
  have c3acc : t0_3.toNat + 2 ^ 32 * t1_3.toNat + 2 ^ 32 * 2 ^ 32 * t2_3.toNat =
      t1_2.toNat + 2 ^ 32 * 0 + (x.l0.toNat * x.l3.toNat + x.l1.toNat * x.l2.toNat) := by
    have h64 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
    rw [h64, e3b]; simp only [Nat.mul_zero, Nat.add_zero]
    rw [h64] at c3a; simp only [Nat.mul_zero, Nat.add_zero] at c3a
    rw [c3a, Nat.add_assoc]
  have ⟨e3, b3⟩ := sqcFinOdd_arith b2 hf3
  have ⟨e4a, b4a⟩ := sqcAcc_arith (by decide) ha4a; rw [hz0] at e4a b4a
  have ⟨e4b, _⟩ := sqcAcc_arith (lt16_s1 b4a) ha4
  have c4acc := acc2_comb e4a e4b
  have ⟨e4, b4⟩ := sqcFinEven_arith b3 hf4
  have ⟨e5a, b5a⟩ := sqcAcc_arith (by decide) ha5a; rw [hz0] at e5a b5a
  have ⟨e5b, b5b⟩ := sqcAcc_arith (lt16_s1 b5a) ha5b
  have ⟨e5c, _⟩ := sqcAcc_arith (lt16_s2 b5a b5b) ha5
  have c5acc := acc3_comb e5a e5b e5c
  have ⟨e5, b5⟩ := sqcFinOdd_arith b4 hf5
  have ⟨e6a, b6a⟩ := sqcAcc_arith (by decide) ha6a; rw [hz0] at e6a b6a
  have ⟨e6b, b6b⟩ := sqcAcc_arith (lt16_s1 b6a) ha6b
  have ⟨e6c, _⟩ := sqcAcc_arith (lt16_s2 b6a b6b) ha6
  have c6acc := acc3_comb e6a e6b e6c
  have ⟨e6, b6⟩ := sqcFinEven_arith b5 hf6
  have ⟨e7a, b7a⟩ := sqcAcc_arith (by decide) ha7a; rw [hz0] at e7a b7a
  have ⟨e7b, b7b⟩ := sqcAcc_arith (lt16_s1 b7a) ha7b
  have ⟨e7c, b7c⟩ := sqcAcc_arith (lt16_s2 b7a b7b) ha7c
  have ⟨e7d, _⟩ := sqcAcc_arith (lt16_s3 b7a b7b b7c) ha7
  have c7acc := acc4_comb e7a e7b e7c e7d
  have ⟨e7, b7⟩ := sqcFinOdd_arith b6 hf7
  have ⟨e8a, b8a⟩ := sqcAcc_arith (by decide) ha8a; rw [hz0] at e8a b8a
  have ⟨e8b, b8b⟩ := sqcAcc_arith (lt16_s1 b8a) ha8b
  have ⟨e8c, b8c⟩ := sqcAcc_arith (lt16_s2 b8a b8b) ha8
  have c8acc := acc3_comb e8a e8b e8c
  have ⟨e8, b8⟩ := sqcFinEven_arith b7 hf8
  have ⟨e9a, b9a⟩ := sqcAcc_arith (by decide) ha9a; rw [hz0] at e9a b9a
  have ⟨e9b, b9b⟩ := sqcAcc_arith (lt16_s1 b9a) ha9b
  have ⟨e9c, _⟩ := sqcAcc_arith (lt16_s2 b9a b9b) ha9
  have c9acc := acc3_comb e9a e9b e9c
  have ⟨e9, b9⟩ := sqcFinOdd_arith b8 hf9
  have ⟨e10a, b10a⟩ := sqcAcc_arith (by decide) ha10a; rw [hz0] at e10a b10a
  have ⟨e10b, _⟩ := sqcAcc_arith (lt16_s1 b10a) ha10
  have c10acc := acc2_comb e10a e10b
  have ⟨e10, b10⟩ := sqcFinEven_arith b9 hf10
  have ⟨e11a, b11a⟩ := sqcAcc_arith (by decide) ha11a; rw [hz0] at e11a b11a
  have ⟨e11b, _⟩ := sqcAcc_arith (lt16_s1 b11a) ha11
  have c11acc := acc2_comb e11a e11b
  have ⟨e11, b11⟩ := sqcFinOdd_arith b10 hf11
  have ⟨e12a, _⟩ := sqcAcc_arith (by decide) ha12; rw [hz0] at e12a
  have c12acc := acc1_z12 c9acc (le3_s3 b8a b8b b8c) c10acc c11acc e12a
  have ⟨e12, b12⟩ := sqcFinEven_arith b11 hf12
  have ⟨e13a, _⟩ := sqcAcc_arith (by decide) ha13; rw [hz0] at e13a
  have c13acc := acc1_z e13a
  have ⟨e13, b13⟩ := sqcFinOdd_arith b12 hf13
  have ⟨e14, _⟩ := sqcFinEven_arith b13 hf14
  -- Telescope columns 14 -> 0 in pure Horner form (ZERO omega, ZERO metavariable search!)
  let B : Nat := 2 ^ 32
  have hB : B = 2 ^ 32 := rfl
  have h14 : w14.toNat + B * (a0_14.toNat + a5_14.toNat) =
      (a0_13.toNat + 2 * t1_13.toNat) + B * (2 * 0 + 0) + x.l7.toNat * x.l7.toNat := by
    rw [hB, e14]; simp only [Nat.mul_zero, Nat.add_zero]; ac_rfl
  have h13 := comba_odd_step h14 c13acc e13
  have h12 := comba_even_step h13 c12acc e12
  have h11 := comba_odd_step h12 c11acc e11
  have h10 := comba_even_step h11 c10acc e10
  have h9 := comba_odd_step h10 c9acc e9
  have h8 := comba_even_step h9 c8acc e8
  have h7 := comba_odd_step h8 c7acc e7
  have h6 := comba_even_step h7 c6acc e6
  have h5 := comba_odd_step h6 c5acc e5
  have h4 := comba_even_step h5 c4acc e4
  have h3 := comba_odd_step h4 c3acc e3
  have h2 := comba_even_step h3 c2acc e2
  have c1acc : t0_1.toNat + B * t1_1.toNat + B * B * 0 = 0 + B * 0 + x.l0.toNat * x.l1.toNat := by
    rw [hB]; simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]; exact hm1
  have h1 := comba_odd_step h2 c1acc e1
  have h0 : w0.toNat + B * (w1.toNat + B * (w2.toNat + B * (w3.toNat + B * (w4.toNat +
      B * (w5.toNat + B * (w6.toNat + B * (w7.toNat + B * (w8.toNat + B * (w9.toNat +
      B * (w10.toNat + B * (w11.toNat + B * (w12.toNat + B * (w13.toNat +
      B * (w14.toNat + B * (a0_14.toNat + a5_14.toNat))))))))))))))) = x.val * x.val := by
    rw [h1]
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]
    have hcomm : ∀ a b c : Nat, a + B * c + b = a + (b + B * c) := fun a b c => by
      rw [Nat.add_assoc, Nat.add_comm (B * c) b]
    rw [hcomm, horner_col_eq B w0.toNat a0_0.toNat _ (x.l0.toNat * x.l0.toNat) hm0,
        fe8_val_horner_nat x]
    exact (horner8_sq_sym B x.l0.toNat x.l1.toNat x.l2.toNat x.l3.toNat x.l4.toNat x.l5.toNat
      x.l6.toNat x.l7.toNat).symm
  -- Deduce no-overflow for w15 = a0_14 + a5_14 directly from h0 and x.val < 2^256 (ZERO 2^480!)
  have hw15NoOv : a0_14.toNat + a5_14.toNat < 2 ^ 32 := by
    have h256 : B * (B * (B * (B * (B * (B * (B * B)))))) = 2 ^ 256 := by
      simp only [hB, ← Nat.pow_add]
    exact horner15_top_lt B w0.toNat w1.toNat w2.toNat w3.toNat w4.toNat w5.toNat w6.toNat w7.toNat
      w8.toNat w9.toNat w10.toNat w11.toNat w12.toNat w13.toNat w14.toNat
      (a0_14.toNat + a5_14.toNat) x.val (by decide) h0 (h256.symm ▸ x.val_lt)
  have hw15T : (a0_14 + a5_14).toNat = a0_14.toNat + a5_14.toNat := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt hw15NoOv
  have hVal : (combaSqr16 x).val = x.val * x.val := by
    rw [hSqrEq, fe16_val_horner_nat]
    dsimp only
    rw [hw15T]
    exact h0
  exact ⟨hVal, hVal ▸ hxSqLe⟩


end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
