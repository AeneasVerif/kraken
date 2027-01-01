/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.Common
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.StepEngine

/-!
# Rotating Comba Squaring Helpers (`X25519_1Bio.FieldSqrHelpers`)

Internal arithmetic building blocks for `fe_sqr` (`0x019c`): `CMAC`, `CMAC_FIRST`, `CMAC_NOC2`,
`CMAC_C1Z`, `FIN_ODD`, `FIN_EVEN` step arithmetic and abstract-base polynomial recombination.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

/-! ## Private BitVec & Comba Arithmetic Lemmas -/

private theorem bv32_dbl_add_bit (c0 dbl : BitVec 32) (hdbl : dbl.toNat ≤ 1) :
    let dbl' := c0.ushiftRight 31
    let c0d := (c0 <<< 1) + dbl
    dbl'.toNat ≤ 1 ∧ c0d.toNat + 2 ^ 32 * dbl'.toNat = 2 * c0.toNat + dbl.toNat := by
  dsimp only
  have hc := c0.isLt
  have hsr : (c0.ushiftRight 31).toNat = c0.toNat / 2 ^ 31 := by
    simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
  have hsl : (c0 <<< 1).toNat = (c0.toNat * 2) % 2 ^ 32 := by
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hadd : ((c0 <<< 1) + dbl).toNat = (c0 <<< 1).toNat + dbl.toNat := by
    rw [BitVec.toNat_add]
    omega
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
  intro lo hi c0' s0 c1a s1 c1' s2 c2'
  have hmul : lo.toNat + 2 ^ 32 * hi.toNat = x.toNat * y.toNat := bv32_mul_mulhu_eq x y
  have hs0 : c0'.toNat + 2 ^ 32 * s0.toNat = c0.toNat + lo.toNat := by
    rw [show s0.toNat = if c0'.ult lo then 1 else 0 from ite_bv1_toNat _]
    exact bv32_add_carry_eq c0 lo
  have hs1 : c1a.toNat + 2 ^ 32 * s1.toNat = c1.toNat + hi.toNat := by
    rw [show s1.toNat = if c1a.ult hi then 1 else 0 from ite_bv1_toNat _]
    exact bv32_add_carry_eq c1 hi
  have hs2 : c1'.toNat + 2 ^ 32 * s2.toNat = c1a.toNat + s0.toNat := by
    rw [show s2.toNat = if c1'.ult s0 then 1 else 0 from ite_bv1_toNat _]
    exact bv32_add_carry_eq c1a s0
  have h1 : s1.toNat ≤ 1 := by
    rw [show s1.toNat = _ from ite_bv1_toNat _]
    split <;> omega
  have h2 : s2.toNat ≤ 1 := by
    rw [show s2.toNat = _ from ite_bv1_toNat _]
    split <;> omega
  have hc2' : c2'.toNat = c2.toNat + s1.toNat + s2.toNat := by
    simp only [c2', BitVec.toNat_add]
    omega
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
  simpa only [BitVec.zero_add, show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.mul_zero,
    Nat.add_zero] using sqr_cmac_arith x y c0 c1 0#32 (by decide)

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
  omega

theorem sqr_cmac_c1z_arith (x y c0 : BitVec 32) :
    let lo := x * y
    let hi := Kraken.RISCV.rvMulhu x y
    let c0' := c0 + lo
    let s0 : BitVec 32 := if c0'.ult lo then 1#32 else 0#32
    let c1' := hi + s0
    c0'.toNat + 2 ^ 32 * c1'.toNat = c0.toNat + x.toNat * y.toNat := by
  have hprod : x.toNat * y.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by have := x.isLt; omega) (by have := y.isLt; omega)
  have h := sqr_cmac_noc2_arith x y c0 0#32
    (by have := c0.isLt; rw [show (0#32 : BitVec 32).toNat = 0 from rfl]; omega)
  simpa only [BitVec.zero_add, show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.mul_zero,
    Nat.add_zero] using h

theorem sqr_fin_odd_arith (c0 dbl sqC : BitVec 32) (hdbl : dbl.toNat ≤ 1) :
    let dbl' := c0.ushiftRight 31
    let c0d := (c0 <<< 1) + dbl
    let out := c0d + sqC
    let sqC' : BitVec 32 := if out.ult sqC then 1#32 else 0#32
    dbl'.toNat ≤ 1 ∧ sqC'.toNat ≤ 1 ∧
    out.toNat + 2 ^ 32 * (dbl'.toNat + sqC'.toNat) = 2 * c0.toNat + dbl.toNat + sqC.toNat := by
  intro dbl' c0d out sqC'
  have hd : dbl'.toNat ≤ 1 ∧ c0d.toNat + 2 ^ 32 * dbl'.toNat = 2 * c0.toNat + dbl.toNat :=
    bv32_dbl_add_bit c0 dbl hdbl
  have hc : out.toNat + 2 ^ 32 * sqC'.toNat = c0d.toNat + sqC.toNat := by
    rw [show sqC'.toNat = if out.ult sqC then 1 else 0 from ite_bv1_toNat _]
    exact bv32_add_carry_eq c0d sqC
  have hsq : sqC'.toNat ≤ 1 := by
    rw [show sqC'.toNat = _ from ite_bv1_toNat _]
    split <;> omega
  omega

theorem sqr_fin_even_arith (ai c0 dbl sqC : BitVec 32) (hdbl : dbl.toNat ≤ 1)
    (hsq : sqC.toNat ≤ 1) :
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
  intro pLo pHi dbl' c0d s1 ca out cb sqC'
  have hmul : pLo.toNat + 2 ^ 32 * pHi.toNat = ai.toNat * ai.toNat := bv32_mul_mulhu_eq ai ai
  have hd : dbl'.toNat ≤ 1 ∧ c0d.toNat + 2 ^ 32 * dbl'.toNat = 2 * c0.toNat + dbl.toNat :=
    bv32_dbl_add_bit c0 dbl hdbl
  have hca : s1.toNat + 2 ^ 32 * ca.toNat = pLo.toNat + sqC.toNat := by
    rw [show ca.toNat = if s1.ult sqC then 1 else 0 from ite_bv1_toNat _]
    exact bv32_add_carry_eq pLo sqC
  have hcb : out.toNat + 2 ^ 32 * cb.toNat = s1.toNat + c0d.toNat := by
    rw [show cb.toNat = if out.ult c0d then 1 else 0 from ite_bv1_toNat _]
    exact bv32_add_carry_eq s1 c0d
  have hprod : ai.toNat * ai.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by have := ai.isLt; omega) (by have := ai.isLt; omega)
  have ha : ca.toNat ≤ 1 := by
    rw [show ca.toNat = _ from ite_bv1_toNat _]
    split <;> omega
  have hb : cb.toNat ≤ 1 := by
    rw [show cb.toNat = _ from ite_bv1_toNat _]
    split <;> omega
  have hsq' : sqC'.toNat = pHi.toNat + ca.toNat + cb.toNat := by
    simp only [sqC', BitVec.toNat_add]
    omega
  omega

/-! ## Abstract-Base 16-Column Comba Squaring Polynomial Identity -/

private theorem fold_col {B t c s r p : Int} (h : t + B * c = s) :
    t + B * r - p = s - p + B * (r - c) := by grobner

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
  dsimp only
  revert h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  generalize (2 ^ 32 : Nat) = B
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  simp only [← Int.natCast_inj, Int.natCast_add, Int.natCast_mul,
    show ((2 : Nat) : Int) = 2 from rfl] at *
  rw [← Int.sub_zero (_ + _), fold_col h0, fold_col h1, fold_col h2, fold_col h3, fold_col h4,
    fold_col h5, fold_col h6, fold_col h7, fold_col h8, fold_col h9, fold_col h10, fold_col h11,
    fold_col h12, fold_col h13, h14]
  clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  grobner

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
