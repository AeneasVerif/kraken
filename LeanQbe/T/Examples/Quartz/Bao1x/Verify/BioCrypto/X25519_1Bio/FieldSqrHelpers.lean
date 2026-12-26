/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.Common
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.StepEngine

/-!
# Rotating Comba Squaring Helpers (`X25519_1Bio.FieldSqrHelpers`)

Private-Tactics / internal execution & arithmetic building blocks for `fe_sqr` (`0x019c`):
generic `CMAC`, `CMAC_FIRST`, `CMAC_NOC2`, `CMAC_C1Z`, `FIN_ODD`, `FIN_EVEN` step lemmas
with opaque existential outputs (zero term blowup) and abstract-base polynomial recombination.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

/-! ## Private BitVec & Comba Arithmetic Lemmas -/

private theorem ite_bv1_toNat (c : Bool) :
    (if c then (1#32 : BitVec 32) else 0#32).toNat = if c then 1 else 0 := by
  cases c <;> rfl

private theorem bv32_srli31_toNat (x : BitVec 32) :
    (x.ushiftRight 31).toNat = x.toNat / 2 ^ 31 := by
  simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv32_dbl_add_bit (c0 dbl : BitVec 32) (hdbl : dbl.toNat ≤ 1) :
    let dbl' := c0.ushiftRight 31
    let c0d := (c0 <<< 1) + dbl
    dbl'.toNat ≤ 1 ∧ c0d.toNat + 2 ^ 32 * dbl'.toNat = 2 * c0.toNat + dbl.toNat := by
  dsimp only
  have hc := c0.isLt
  have hsr := bv32_srli31_toNat c0
  have hsl : (c0 <<< 1).toNat = (c0.toNat * 2) % 2 ^ 32 := by
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have heven : (c0 <<< 1).toNat % 2 = 0 := by omega
  have hadd : ((c0 <<< 1) + dbl).toNat = (c0 <<< 1).toNat + dbl.toNat := by
    rw [BitVec.toNat_add]; omega
  omega

@[expose] public section

theorem sqr_cmac_arith (x y c0 c1 c2 : BitVec 32) (hc2 : c2.toNat + 2 < 2 ^ 32) :
    let lo := x * y
    let hi := Kraken.RISCV.rvMulhu x y
    let c0' := c0 + lo
    let s0 : BitVec 32 := if c0'.ult lo then 1#32 else 0#32
    let c1a := c1 + hi
    let s1 : BitVec 32 := if c1a.ult hi then 1#32 else 0#32
    let c1' := c1a + s0
    let s2 : BitVec 32 := if c1'.ult s0 then 1#32 else 0#32
    let c2' := c2 + s1 + s2
    c2'.toNat ≤ c2.toNat + 2 ∧
    c0'.toNat + 2 ^ 32 * c1'.toNat + 2 ^ 64 * c2'.toNat =
      c0.toNat + 2 ^ 32 * c1.toNat + 2 ^ 64 * c2.toNat + x.toNat * y.toNat := by
  dsimp only
  have hmul := bv32_mul_mulhu_eq x y
  have hs0 := bv32_add_carry_eq c0 (x * y)
  have hs1 := bv32_add_carry_eq c1 (Kraken.RISCV.rvMulhu x y)
  have hs2 := bv32_add_carry_eq (c1 + Kraken.RISCV.rvMulhu x y)
    (if (c0 + x * y).ult (x * y) then 1#32 else 0#32)
  have hs1Le : (if (c1 + Kraken.RISCV.rvMulhu x y).ult (Kraken.RISCV.rvMulhu x y) then
      (1#32 : BitVec 32) else 0#32).toNat ≤ 1 := by split <;> decide
  have hs2Le : (if (c1 + Kraken.RISCV.rvMulhu x y +
      if (c0 + x * y).ult (x * y) then 1#32 else 0#32).ult
      (if (c0 + x * y).ult (x * y) then 1#32 else 0#32) then
      (1#32 : BitVec 32) else 0#32).toNat ≤ 1 := by
    rw [ite_bv1_toNat]; cases ((c1 + Kraken.RISCV.rvMulhu x y +
      if (c0 + x * y).ult (x * y) then 1#32 else 0#32).ult
      (if (c0 + x * y).ult (x * y) then 1#32 else 0#32)) <;> decide
  have hc2' : (c2 +
    (if (c1 + Kraken.RISCV.rvMulhu x y).ult (Kraken.RISCV.rvMulhu x y) then 1#32 else 0#32) +
      if (c1 + Kraken.RISCV.rvMulhu x y + if (c0 + x * y).ult (x * y) then 1#32 else 0#32).ult
        (if (c0 + x * y).ult (x * y) then 1#32 else 0#32) then 1#32 else 0#32).toNat =
      c2.toNat +
      (if (c1 + Kraken.RISCV.rvMulhu x y).ult (Kraken.RISCV.rvMulhu x y) then (1#32 : BitVec 32)
        else 0#32).toNat +
      (if (c1 + Kraken.RISCV.rvMulhu x y + if (c0 + x * y).ult (x * y) then 1#32 else 0#32).ult
        (if (c0 + x * y).ult (x *
          y) then 1#32 else 0#32) then (1#32 : BitVec 32) else 0#32).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add]; omega
  refine ⟨by omega, ?_⟩
  rw [hc2', ite_bv1_toNat, ite_bv1_toNat]
  rw [ite_bv1_toNat] at hs2
  omega

theorem sqr_cmac_first_arith (x y c0 c1 : BitVec 32) :
    let lo := x * y
    let hi := Kraken.RISCV.rvMulhu x y
    let c0' := c0 + lo
    let s0 : BitVec 32 := if c0'.ult lo then 1#32 else 0#32
    let c1a := c1 + hi
    let s1 : BitVec 32 := if c1a.ult hi then 1#32 else 0#32
    let c1' := c1a + s0
    let s2 : BitVec 32 := if c1'.ult s0 then 1#32 else 0#32
    let c2' := s1 + s2
    c2'.toNat ≤ 2 ∧
    c0'.toNat + 2 ^ 32 * c1'.toNat + 2 ^ 64 * c2'.toNat =
      c0.toNat + 2 ^ 32 * c1.toNat + x.toNat * y.toNat := by
  have h := sqr_cmac_arith x y c0 c1 0#32 (by decide)
  simpa only [BitVec.zero_add, show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.mul_zero,
    Nat.add_zero] using h

theorem sqr_cmac_noc2_arith (x y c0 c1 : BitVec 32)
    (hlt : c0.toNat + 2 ^ 32 * c1.toNat + x.toNat * y.toNat < 2 ^ 64) :
    let lo := x * y
    let hi := Kraken.RISCV.rvMulhu x y
    let c0' := c0 + lo
    let s0 : BitVec 32 := if c0'.ult lo then 1#32 else 0#32
    let c1' := (c1 + hi) + s0
    c0'.toNat + 2 ^ 32 * c1'.toNat = c0.toNat + 2 ^ 32 * c1.toNat + x.toNat * y.toNat := by
  have h := sqr_cmac_first_arith x y c0 c1
  dsimp only at h ⊢
  have hz : ((if (c1 +
    Kraken.RISCV.rvMulhu x y).ult (Kraken.RISCV.rvMulhu x y) then 1#32 else 0#32) +
      if (c1 + Kraken.RISCV.rvMulhu x y + if (c0 + x * y).ult (x * y) then 1#32 else 0#32).ult
        (if (c0 + x * y).ult (x * y) then 1#32 else 0#32) then 1#32 else 0#32).toNat = 0 := by
    omega
  rw [hz, Nat.mul_zero, Nat.add_zero] at h; exact h.2

theorem sqr_cmac_c1z_arith (x y c0 : BitVec 32) :
    let lo := x * y
    let hi := Kraken.RISCV.rvMulhu x y
    let c0' := c0 + lo
    let s0 : BitVec 32 := if c0'.ult lo then 1#32 else 0#32
    let c1' := hi + s0
    c0'.toNat + 2 ^ 32 * c1'.toNat = c0.toNat + x.toNat * y.toNat := by
  have hx := x.isLt; have hy := y.isLt; have hc0 := c0.isLt
  have hprod : x.toNat * y.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h := sqr_cmac_noc2_arith x y c0 0#32
    (by rw [show (0#32 : BitVec 32).toNat = 0 from rfl]; omega)
  simpa only [BitVec.zero_add, show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.mul_zero,
    Nat.add_zero] using h

theorem sqr_fin_odd_arith (c0 dbl sqC : BitVec 32) (hdbl : dbl.toNat ≤ 1) :
    let dbl' := c0.ushiftRight 31
    let c0d := (c0 <<< 1) + dbl
    let out := c0d + sqC
    let sqC' : BitVec 32 := if out.ult sqC then 1#32 else 0#32
    dbl'.toNat ≤ 1 ∧ sqC'.toNat ≤ 1 ∧
    out.toNat + 2 ^ 32 * (dbl'.toNat + sqC'.toNat) = 2 * c0.toNat + dbl.toNat + sqC.toNat := by
  dsimp only
  have hd := bv32_dbl_add_bit c0 dbl hdbl
  have hc := bv32_add_carry_eq ((c0 <<< 1) + dbl) sqC
  have hsq : (if ((c0 <<< 1) + dbl + sqC).ult sqC then (1#32 : BitVec 32) else 0#32).toNat ≤ 1 := by
    split <;> decide
  refine ⟨hd.1, hsq, ?_⟩
  rw [ite_bv1_toNat]; omega

theorem sqr_fin_even_arith (ai c0 dbl sqC : BitVec 32) (hdbl : dbl.toNat ≤ 1) (hsq : sqC.toNat ≤
  1) :
    let pLo := ai * ai
    let pHi := Kraken.RISCV.rvMulhu ai ai
    let dbl' := c0.ushiftRight 31
    let c0d := (c0 <<< 1) + dbl
    let s1 := pLo + sqC
    let ca : BitVec 32 := if s1.ult sqC then 1#32 else 0#32
    let out := s1 + c0d
    let cb : BitVec 32 := if out.ult c0d then 1#32 else 0#32
    let sqC' := pHi + ca + cb
    dbl'.toNat ≤ 1 ∧
    out.toNat + 2 ^ 32 * (dbl'.toNat + sqC'.toNat) =
      ai.toNat * ai.toNat + 2 * c0.toNat + dbl.toNat + sqC.toNat := by
  dsimp only
  have hmul := bv32_mul_mulhu_eq ai ai
  have hd := bv32_dbl_add_bit c0 dbl hdbl
  have hca := bv32_add_carry_eq (ai * ai) sqC
  have hcb := bv32_add_carry_eq (ai * ai + sqC) ((c0 <<< 1) + dbl)
  have hai := ai.isLt; have hc0d := ((c0 <<< 1) + dbl).isLt
  have hprod : ai.toNat * ai.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hlt : (Kraken.RISCV.rvMulhu ai ai).toNat +
      (if (ai * ai + sqC).ult sqC then (1#32 : BitVec 32) else 0#32).toNat +
      (if (ai * ai + sqC + ((c0 <<< 1) + dbl)).ult ((c0 <<< 1) + dbl) then
        (1#32 : BitVec 32) else 0#32).toNat < 2 ^ 32 := by
    rw [ite_bv1_toNat, ite_bv1_toNat]; omega
  have hsq' : (Kraken.RISCV.rvMulhu ai ai +
      (if (ai * ai + sqC).ult sqC then 1#32 else 0#32) +
      (if (ai * ai + sqC + ((c0 <<< 1) + dbl)).ult ((c0 <<< 1) + dbl) then 1#32 else 0#32)).toNat =
      (Kraken.RISCV.rvMulhu ai ai).toNat +
      (if (ai * ai + sqC).ult sqC then (1#32 : BitVec 32) else 0#32).toNat +
      (if (ai * ai + sqC + ((c0 <<< 1) + dbl)).ult ((c0 <<< 1) + dbl) then
        (1#32 : BitVec 32) else 0#32).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add]; omega
  refine ⟨hd.1, ?_⟩
  rw [hsq', ite_bv1_toNat, ite_bv1_toNat]; omega

/-! ## Abstract-Base 16-Column Comba Squaring Polynomial Identity -/

private theorem comba_col_fold (B t d cIn cOut accIn accOut restT restVal : Nat)
    (hcol : t + B * (cOut + 2 * accOut) = d + cIn + 2 * accIn)
    (hrest : restT = restVal + cOut + 2 * accOut) :
    t + B * restT = d + B * restVal + cIn + 2 * accIn := by
  have h1 : B * restT = B * restVal + B * (cOut + 2 * accOut) := by
    rw [hrest, Nat.add_assoc, Nat.mul_add]
  omega

private theorem sqr_poly_expand (B a0 a1 a2 a3 a4 a5 a6 a7 : Nat) :
    a0 * a0 + B * (2 * (a0 * a1) + B * (a1 * a1 + 2 * (a0 * a2) + B * (2 * (a0 * a3 + a1 * a2) +
      B * (a2 * a2 + 2 * (a0 * a4 + a1 * a3) + B * (2 * (a0 * a5 + a1 * a4 + a2 * a3) +
      B * (a3 * a3 + 2 * (a0 * a6 + a1 * a5 + a2 * a4) + B *
        (2 * (a0 * a7 + a1 * a6 + a2 * a5 + a3 * a4) +
      B * (a4 * a4 + 2 * (a1 * a7 + a2 * a6 + a3 * a5) + B * (2 * (a2 * a7 + a3 * a6 + a4 * a5) +
      B * (a5 * a5 + 2 * (a3 * a7 + a4 * a6) + B * (2 * (a4 * a7 + a5 * a6) +
      B * (a6 * a6 + 2 * (a5 * a7) + B * (2 * (a6 * a7) + B * (a7 * a7)))))))))))))) =
    (a0 + B * (a1 + B * (a2 + B * (a3 + B * (a4 + B * (a5 + B * (a6 + B * a7))))))) *
    (a0 + B * (a1 + B * (a2 + B * (a3 + B * (a4 + B * (a5 + B * (a6 + B * a7))))))) := by
  exact Int.natCast_inj.mp (by simp only [Int.natCast_add, Int.natCast_mul]; grind)

/-- Recombines 16 Comba column equations into `limbs32Val T16 = (limbs32Val A)^2` (0.01s!). -/
theorem sqr_comba_recombine
    (a0 a1 a2 a3 a4 a5 a6 a7 : Nat)
    (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 : Nat)
    (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 : Nat)
    (w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 : Nat)
    (h0 : t0 + 2 ^ 32 * k0 = a0 * a0)
    (h1 : t1 + 2 ^ 32 * (k1 + 2 * w1) = 2 * (a0 * a1) + k0)
    (h2 : t2 + 2 ^ 32 * (k2 + 2 * w2) = a1 * a1 + 2 * (a0 * a2) + k1 + 2 * w1)
    (h3 : t3 + 2 ^ 32 * (k3 + 2 * w3) = 2 * (a0 * a3 + a1 * a2) + k2 + 2 * w2)
    (h4 : t4 + 2 ^ 32 * (k4 + 2 * w4) = a2 * a2 + 2 * (a0 * a4 + a1 * a3) + k3 + 2 * w3)
    (h5 : t5 + 2 ^ 32 * (k5 + 2 * w5) = 2 * (a0 * a5 + a1 * a4 + a2 * a3) + k4 + 2 * w4)
    (h6 : t6 + 2 ^ 32 * (k6 + 2 * w6) = a3 * a3 + 2 * (a0 * a6 + a1 * a5 + a2 * a4) + k5 + 2 * w5)
    (h7 : t7 + 2 ^ 32 * (k7 + 2 * w7) = 2 * (a0 * a7 + a1 * a6 + a2 * a5 + a3 * a4) + k6 + 2 * w6)
    (h8 : t8 + 2 ^ 32 * (k8 + 2 * w8) = a4 * a4 + 2 * (a1 * a7 + a2 * a6 + a3 * a5) + k7 + 2 * w7)
    (h9 : t9 + 2 ^ 32 * (k9 + 2 * w9) = 2 * (a2 * a7 + a3 * a6 + a4 * a5) + k8 + 2 * w8)
    (h10 : t10 + 2 ^ 32 * (k10 + 2 * w10) = a5 * a5 + 2 * (a3 * a7 + a4 * a6) + k9 + 2 * w9)
    (h11 : t11 + 2 ^ 32 * (k11 + 2 * w11) = 2 * (a4 * a7 + a5 * a6) + k10 + 2 * w10)
    (h12 : t12 + 2 ^ 32 * (k12 + 2 * w12) = a6 * a6 + 2 * (a5 * a7) + k11 + 2 * w11)
    (h13 : t13 + 2 ^ 32 * (k13 + 2 * w13) = 2 * (a6 * a7) + k12 + 2 * w12)
    (h14 : t14 + 2 ^ 32 * t15 = a7 * a7 + k13 + 2 * w13) :
    let B := 2 ^ 32
    t0 + B * (t1 + B * (t2 + B * (t3 + B * (t4 + B * (t5 + B * (t6 + B * (t7 +
      B * (t8 + B *
        (t9 + B * (t10 + B * (t11 + B * (t12 + B * (t13 + B * (t14 + B * t15)))))))))))))) =
    (a0 + B * (a1 + B * (a2 + B * (a3 + B * (a4 + B * (a5 + B * (a6 + B * a7))))))) *
    (a0 + B * (a1 + B * (a2 + B * (a3 + B * (a4 + B * (a5 + B * (a6 + B * a7))))))) := by
  have hpoly : ∀ (B : Nat),
      t0 + B * k0 = a0 * a0 →
      t1 + B * (k1 + 2 * w1) = 2 * (a0 * a1) + k0 →
      t2 + B * (k2 + 2 * w2) = a1 * a1 + 2 * (a0 * a2) + k1 + 2 * w1 →
      t3 + B * (k3 + 2 * w3) = 2 * (a0 * a3 + a1 * a2) + k2 + 2 * w2 →
      t4 + B * (k4 + 2 * w4) = a2 * a2 + 2 * (a0 * a4 + a1 * a3) + k3 + 2 * w3 →
      t5 + B * (k5 + 2 * w5) = 2 * (a0 * a5 + a1 * a4 + a2 * a3) + k4 + 2 * w4 →
      t6 + B * (k6 + 2 * w6) = a3 * a3 + 2 * (a0 * a6 + a1 * a5 + a2 * a4) + k5 + 2 * w5 →
      t7 + B * (k7 + 2 * w7) = 2 * (a0 * a7 + a1 * a6 + a2 * a5 + a3 * a4) + k6 + 2 * w6 →
      t8 + B * (k8 + 2 * w8) = a4 * a4 + 2 * (a1 * a7 + a2 * a6 + a3 * a5) + k7 + 2 * w7 →
      t9 + B * (k9 + 2 * w9) = 2 * (a2 * a7 + a3 * a6 + a4 * a5) + k8 + 2 * w8 →
      t10 + B * (k10 + 2 * w10) = a5 * a5 + 2 * (a3 * a7 + a4 * a6) + k9 + 2 * w9 →
      t11 + B * (k11 + 2 * w11) = 2 * (a4 * a7 + a5 * a6) + k10 + 2 * w10 →
      t12 + B * (k12 + 2 * w12) = a6 * a6 + 2 * (a5 * a7) + k11 + 2 * w11 →
      t13 + B * (k13 + 2 * w13) = 2 * (a6 * a7) + k12 + 2 * w12 →
      t14 + B * t15 = a7 * a7 + k13 + 2 * w13 →
      t0 + B * (t1 + B * (t2 + B * (t3 + B * (t4 + B * (t5 + B * (t6 + B * (t7 +
        B * (t8 + B *
          (t9 + B * (t10 + B * (t11 + B * (t12 + B * (t13 + B * (t14 + B * t15)))))))))))))) =
      (a0 + B * (a1 + B * (a2 + B * (a3 + B * (a4 + B * (a5 + B * (a6 + B * a7))))))) *
      (a0 + B * (a1 + B * (a2 + B * (a3 + B * (a4 + B * (a5 + B * (a6 + B * a7))))))) := by
    intro B e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
    have f13 := comba_col_fold B t13 (2 * (a6 * a7)) k12 k13 w12 w13 (t14 + B * t15) (a7 *
      a7) e13 e14
    have f12 := comba_col_fold B t12 _ k11 k12 w11 w12 _ _ e12 f13
    have f11 := comba_col_fold B t11 _ k10 k11 w10 w11 _ _ e11 f12
    have f10 := comba_col_fold B t10 _ k9 k10 w9 w10 _ _ e10 f11
    have f9 := comba_col_fold B t9 _ k8 k9 w8 w9 _ _ e9 f10
    have f8 := comba_col_fold B t8 _ k7 k8 w7 w8 _ _ e8 f9
    have f7 := comba_col_fold B t7 _ k6 k7 w6 w7 _ _ e7 f8
    have f6 := comba_col_fold B t6 _ k5 k6 w5 w6 _ _ e6 f7
    have f5 := comba_col_fold B t5 _ k4 k5 w4 w5 _ _ e5 f6
    have f4 := comba_col_fold B t4 _ k3 k4 w3 w4 _ _ e4 f5
    have f3 := comba_col_fold B t3 _ k2 k3 w2 w3 _ _ e3 f4
    have f2 := comba_col_fold B t2 _ k1 k2 w1 w2 _ _ e2 f3
    have f1 := comba_col_fold B t1 (2 * (a0 * a1)) k0 k1 0 w1 _ _
      (by rw [Nat.mul_zero, Nat.add_zero]; exact e1) f2
    have f0 := comba_col_fold B t0 (a0 * a0) 0 k0 0 0 _ _
      (by simp only [Nat.mul_zero, Nat.add_zero]; exact e0) f1
    simp only [Nat.mul_zero, Nat.add_zero] at f0
    rw [f0]; exact sqr_poly_expand B a0 a1 a2 a3 a4 a5 a6 a7
  exact hpoly (2 ^ 32) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
