/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio.FeMulFold

/-!
# P-256 16-Column 0-Mul Montgomery Reduction (`Verify1Bio.FeMulRed`)

Symbolic verification over `Eventually verifyStep` of `.Lmont_red8_lazy` (`0x32c..0x500`) in
`p256_verify_1core.S` (`p256_field_lazy.inc`), using O(1) per-column register abstraction,
`grobner` column algebra, `montRed8Lazy_fold_spec` (`VerifySpecMath.lean`), and
`lazy_fold_add_spec` (`FeMulFold.lean`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Pure-Integer 16-Column Telescoping Algebra (`grobner`) -/

private theorem mont_red8_column_algebra_int
    (B : Int) (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 : Int)
    (q3 q4 q5 q6 q7 u0 u1 u2 u3 u4 u5 u6 u7 : Int)
    (c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : Int)
    (h3 : q3 + c3 * B = t3 + t0)
    (h4 : q4 + c4 * B = t4 + t1 + c3)
    (h5 : q5 + c5 * B = t5 + t2 + c4)
    (h6 : q6 + c6 * B = t6 + q3 + t0 + c5)
    (h7 : q7 + c7 * B = t7 + (B - t0) + q4 + t1 + c6)
    (h8 : u0 + c8 * B = t8 + (B - 1 - t1) + q5 + t2 + t0 + c7)
    (h9 : u1 + c9 * B = t9 + (B - 1 - t2) + q6 + q3 + t1 + c8)
    (h10 : u2 + c10 * B = t10 + (B - 1 - q3) + q7 + q4 + t2 + c9)
    (h11 : u3 + c11 * B = t11 + (B - 1 - q4) + q5 + q3 + c10)
    (h12 : u4 + c12 * B = t12 + (B - 1 - q5) + q6 + q4 + c11)
    (h13 : u5 + c13 * B = t13 + (B - 1 - q6) + q7 + q5 + c12)
    (h14 : u6 + c14 * B = t14 + (B - 1 - q7) + q6 + c13)
    (h15 : u7 + c15 * B + 1 = t15 + q7 + c14) :
    let T := t0 + t1 * B + t2 * B^2 + t3 * B^3 + t4 * B^4 + t5 * B^5 + t6 * B^6 + t7 * B^7 +
      t8 * B^8 + t9 * B^9 + t10 * B^10 + t11 * B^11 + t12 * B^12 + t13 * B^13 + t14 * B^14 +
      t15 * B^15
    let Q := t0 + t1 * B + t2 * B^2 + q3 * B^3 + q4 * B^4 + q5 * B^5 + q6 * B^6 + q7 * B^7
    let U := u0 + u1 * B + u2 * B^2 + u3 * B^3 + u4 * B^4 + u5 * B^5 + u6 * B^6 + u7 * B^7
    let P := B^8 - B^7 + B^6 + B^3 - 1
    T + Q * P = (U + c15 * B^8) * B^8 := by
  have ht3 : t3 = q3 + c3 * B - t0 := by omega
  have ht4 : t4 = q4 + c4 * B - t1 - c3 := by omega
  have ht5 : t5 = q5 + c5 * B - t2 - c4 := by omega
  have ht6 : t6 = q6 + c6 * B - q3 - t0 - c5 := by omega
  have ht7 : t7 = q7 + c7 * B - (B - t0) - q4 - t1 - c6 := by omega
  have ht8 : t8 = u0 + c8 * B - (B - 1 - t1) - q5 - t2 - t0 - c7 := by omega
  have ht9 : t9 = u1 + c9 * B - (B - 1 - t2) - q6 - q3 - t1 - c8 := by omega
  have ht10 : t10 = u2 + c10 * B - (B - 1 - q3) - q7 - q4 - t2 - c9 := by omega
  have ht11 : t11 = u3 + c11 * B - (B - 1 - q4) - q5 - q3 - c10 := by omega
  have ht12 : t12 = u4 + c12 * B - (B - 1 - q5) - q6 - q4 - c11 := by omega
  have ht13 : t13 = u5 + c13 * B - (B - 1 - q6) - q7 - q5 - c12 := by omega
  have ht14 : t14 = u6 + c14 * B - (B - 1 - q7) - q6 - c13 := by omega
  have ht15 : t15 = u7 + c15 * B + 1 - q7 - c14 := by omega
  dsimp only
  rw [ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11, ht12, ht13, ht14, ht15]
  clear h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10 ht11 ht12 ht13 ht14 ht15
  grobner

private theorem mont_red8_l15_pos_int
    (B : Int) (hB1 : 1 ≤ B)
    {t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 : Nat}
    {q3 q4 q5 q6 q7 u0 u1 u2 u3 u4 u5 u6 : Nat}
    {c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 : Nat}
    (hu0 : (u0 : Int) < B) (hu1 : (u1 : Int) < B) (hu2 : (u2 : Int) < B)
    (hu3 : (u3 : Int) < B) (hu4 : (u4 : Int) < B) (hu5 : (u5 : Int) < B) (hu6 : (u6 : Int) < B)
    (h3 : (q3 : Int) + c3 * B = t3 + t0)
    (h4 : (q4 : Int) + c4 * B = t4 + t1 + c3)
    (h5 : (q5 : Int) + c5 * B = t5 + t2 + c4)
    (h6 : (q6 : Int) + c6 * B = t6 + q3 + t0 + c5)
    (h7 : (q7 : Int) + c7 * B = t7 + (B - t0) + q4 + t1 + c6)
    (h8 : (u0 : Int) + c8 * B = t8 + (B - 1 - t1) + q5 + t2 + t0 + c7)
    (h9 : (u1 : Int) + c9 * B = t9 + (B - 1 - t2) + q6 + q3 + t1 + c8)
    (h10 : (u2 : Int) + c10 * B = t10 + (B - 1 - q3) + q7 + q4 + t2 + c9)
    (h11 : (u3 : Int) + c11 * B = t11 + (B - 1 - q4) + q5 + q3 + c10)
    (h12 : (u4 : Int) + c12 * B = t12 + (B - 1 - q5) + q6 + q4 + c11)
    (h13 : (u5 : Int) + c13 * B = t13 + (B - 1 - q6) + q7 + q5 + c12)
    (h14 : (u6 : Int) + c14 * B = t14 + (B - 1 - q7) + q6 + c13) :
    1 ≤ q7 + c14 := by
  by_cases hge : 1 ≤ q7 + c14
  · exact hge
  exfalso
  have hq0 : q7 = 0 := by omega
  have hc0 : c14 = 0 := by omega
  have hBpos : (0 : Int) < B := by omega
  have hBnn : (0 : Int) ≤ B := by omega
  have hBp : ∀ k : Nat, (0 : Int) ≤ B ^ k := fun k => Int.pow_nonneg hBnn
  have hPpos : (0 : Int) ≤ B ^ 8 - B ^ 7 + B ^ 6 + B ^ 3 - 1 := by
    have h78 : B ^ 7 ≤ B ^ 8 := by
      have := Int.mul_le_mul_of_nonneg_left hB1 (hBp 7)
      simpa [Int.pow_succ] using this
    have h3 : (1 : Int) ≤ B ^ 3 := by
      have h1 : (1 : Int) ≤ B * B := by
        have := Int.mul_le_mul_of_nonneg_left hB1 hBnn; omega
      have h2 : (1 : Int) ≤ (B * B) * B := by
        have := Int.mul_le_mul_of_nonneg_left hB1 (by omega : (0 : Int) ≤ B * B); omega
      simpa [Int.pow_succ, Int.pow_zero, Int.one_mul] using h2
    have h6 := hBp 6
    omega
  have hnn : ∀ (a : Nat) (k : Nat), (0 : Int) ≤ (a : Int) * B ^ k := fun a k =>
    Int.mul_nonneg (Int.natCast_nonneg a) (hBp k)
  have hadd : ∀ {x y : Int}, 0 ≤ x → 0 ≤ y → 0 ≤ x + y := fun hx hy => Int.add_nonneg hx hy
  have hTnn : (0 : Int) ≤ (t0 : Int) + t1 * B + t2 * B ^ 2 + t3 * B ^ 3 + t4 * B ^ 4 +
      t5 * B ^ 5 + t6 * B ^ 6 + t7 * B ^ 7 + t8 * B ^ 8 + t9 * B ^ 9 + t10 * B ^ 10 +
      t11 * B ^ 11 + t12 * B ^ 12 + t13 * B ^ 13 + t14 * B ^ 14 + 0 * B ^ 15 :=
    hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd
      (hadd (Int.natCast_nonneg t0) (Int.mul_nonneg (Int.natCast_nonneg _) hBnn))
      (hnn _ 2)) (hnn _ 3)) (hnn _ 4)) (hnn _ 5)) (hnn _ 6)) (hnn _ 7)) (hnn _ 8))
      (hnn _ 9)) (hnn _ 10)) (hnn _ 11)) (hnn _ 12)) (hnn _ 13)) (hnn _ 14)) (by simp)
  have hQnn : (0 : Int) ≤ (t0 : Int) + t1 * B + t2 * B ^ 2 + q3 * B ^ 3 + q4 * B ^ 4 +
      q5 * B ^ 5 + q6 * B ^ 6 + q7 * B ^ 7 :=
    hadd (hadd (hadd (hadd (hadd (hadd (hadd (Int.natCast_nonneg t0)
      (Int.mul_nonneg (Int.natCast_nonneg _) hBnn)) (hnn _ 2)) (hnn _ 3)) (hnn _ 4))
      (hnn _ 5)) (hnn _ 6)) (hnn _ 7)
  have hstep : ∀ {s u : Int} {k : Nat}, s < B ^ k → u + 1 ≤ B → s + u * B ^ k < B ^ (k + 1) := by
    intro s u k hs hu
    have hmul : (u + 1) * B ^ k ≤ B * B ^ k := Int.mul_le_mul_of_nonneg_right hu (hBp k)
    rw [Int.add_mul, Int.one_mul, Int.mul_comm B, ← Int.pow_succ] at hmul
    exact Int.lt_of_lt_of_le (Int.add_lt_add_right hs (u * B ^ k))
      (by rw [Int.add_comm (B ^ k)]; exact hmul)
  have hu0' : (u0 : Int) < B ^ 1 := by rw [Int.pow_one]; exact hu0
  have hu1' := hstep hu0' (Int.add_one_le_iff.mpr hu1)
  have hu2' := hstep hu1' (Int.add_one_le_iff.mpr hu2)
  have hu3' := hstep hu2' (Int.add_one_le_iff.mpr hu3)
  have hu4' := hstep hu3' (Int.add_one_le_iff.mpr hu4)
  have hu5' := hstep hu4' (Int.add_one_le_iff.mpr hu5)
  have hu6' := hstep hu5' (Int.add_one_le_iff.mpr hu6)
  rw [Int.pow_one] at hu6'
  have hUneg : (u0 : Int) + u1 * B + u2 * B ^ 2 + u3 * B ^ 3 + u4 * B ^ 4 + u5 * B ^ 5 +
      u6 * B ^ 6 + (-1 : Int) * B ^ 7 + 0 * B ^ 8 < 0 := by
    rw [Int.zero_mul, Int.add_zero, Int.neg_mul, Int.one_mul]
    have h := Int.add_lt_add_right hu6' (-(B ^ 7))
    rwa [Int.add_right_neg] at h
  have hI := mont_red8_column_algebra_int B t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
    t12 t13 t14 0 q3 q4 q5 q6 q7 u0 u1 u2 u3 u4 u5 u6 (-1) c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13
    c14 0 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 (by rw [hq0, hc0]; simp)
  dsimp only at hI
  have hLHS : (0 : Int) ≤ _ + _ * (B ^ 8 - B ^ 7 + B ^ 6 + B ^ 3 - 1) :=
    Int.add_nonneg hTnn (Int.mul_nonneg hQnn hPpos)
  have hRHS : ((u0 : Int) + u1 * B + u2 * B ^ 2 + u3 * B ^ 3 + u4 * B ^ 4 + u5 * B ^ 5 +
      u6 * B ^ 6 + (-1 : Int) * B ^ 7 + 0 * B ^ 8) * B ^ 8 < 0 :=
    Int.mul_neg_of_neg_of_pos hUneg (Int.pow_pos hBpos)
  rw [hI] at hLHS
  exact Int.not_le.mpr hRHS hLHS

private theorem cast_sub0_5 {a c d b e f g : Nat} (hb : b < 2 ^ 32)
    (h : a + c * 2 ^ 32 = d + (2 ^ 32 - b) + e + f + g) :
    (a : Int) + c * (2 ^ 32 : Int) = d + ((2 ^ 32 : Int) - b) + e + f + g := by omega

private theorem cast_sub1_6 {a c d b e f g k : Nat} (hb : b < 2 ^ 32)
    (h : a + c * 2 ^ 32 = d + (2 ^ 32 - 1 - b) + e + f + g + k) :
    (a : Int) + c * (2 ^ 32 : Int) = d + ((2 ^ 32 : Int) - 1 - b) + e + f + g + k := by omega

private theorem cast_sub1_5 {a c d b e f g : Nat} (hb : b < 2 ^ 32)
    (h : a + c * 2 ^ 32 = d + (2 ^ 32 - 1 - b) + e + f + g) :
    (a : Int) + c * (2 ^ 32 : Int) = d + ((2 ^ 32 : Int) - 1 - b) + e + f + g := by omega

private theorem cast_sub1_4 {a c d b e f : Nat} (hb : b < 2 ^ 32)
    (h : a + c * 2 ^ 32 = d + (2 ^ 32 - 1 - b) + e + f) :
    (a : Int) + c * (2 ^ 32 : Int) = d + ((2 ^ 32 : Int) - 1 - b) + e + f := by omega

private theorem mont_red8_l15_pos
    {t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 : Nat}
    {q3 q4 q5 q6 q7 u0 u1 u2 u3 u4 u5 u6 : Nat}
    {c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 : Nat}
    (ht0 : t0 < 2 ^ 32) (ht1 : t1 < 2 ^ 32) (ht2 : t2 < 2 ^ 32)
    (hq3 : q3 < 2 ^ 32) (hq4 : q4 < 2 ^ 32) (hq5 : q5 < 2 ^ 32)
    (hq6 : q6 < 2 ^ 32) (hq7 : q7 < 2 ^ 32)
    (hu0 : u0 < 2 ^ 32) (hu1 : u1 < 2 ^ 32) (hu2 : u2 < 2 ^ 32)
    (hu3 : u3 < 2 ^ 32) (hu4 : u4 < 2 ^ 32) (hu5 : u5 < 2 ^ 32) (hu6 : u6 < 2 ^ 32)
    (h3 : q3 + c3 * 2 ^ 32 = t3 + t0)
    (h4 : q4 + c4 * 2 ^ 32 = t4 + t1 + c3)
    (h5 : q5 + c5 * 2 ^ 32 = t5 + t2 + c4)
    (h6 : q6 + c6 * 2 ^ 32 = t6 + q3 + t0 + c5)
    (h7 : q7 + c7 * 2 ^ 32 = t7 + (2 ^ 32 - t0) + q4 + t1 + c6)
    (h8 : u0 + c8 * 2 ^ 32 = t8 + (2 ^ 32 - 1 - t1) + q5 + t2 + t0 + c7)
    (h9 : u1 + c9 * 2 ^ 32 = t9 + (2 ^ 32 - 1 - t2) + q6 + q3 + t1 + c8)
    (h10 : u2 + c10 * 2 ^ 32 = t10 + (2 ^ 32 - 1 - q3) + q7 + q4 + t2 + c9)
    (h11 : u3 + c11 * 2 ^ 32 = t11 + (2 ^ 32 - 1 - q4) + q5 + q3 + c10)
    (h12 : u4 + c12 * 2 ^ 32 = t12 + (2 ^ 32 - 1 - q5) + q6 + q4 + c11)
    (h13 : u5 + c13 * 2 ^ 32 = t13 + (2 ^ 32 - 1 - q6) + q7 + q5 + c12)
    (h14 : u6 + c14 * 2 ^ 32 = t14 + (2 ^ 32 - 1 - q7) + q6 + c13) :
    1 ≤ q7 + c14 :=
  mont_red8_l15_pos_int (2 ^ 32 : Int) (by decide)
    (by exact_mod_cast hu0) (by exact_mod_cast hu1) (by exact_mod_cast hu2)
    (by exact_mod_cast hu3) (by exact_mod_cast hu4) (by exact_mod_cast hu5) (by exact_mod_cast hu6)
    (by exact_mod_cast h3) (by exact_mod_cast h4) (by exact_mod_cast h5) (by exact_mod_cast h6)
    (cast_sub0_5 ht0 h7) (cast_sub1_6 ht1 h8) (cast_sub1_6 ht2 h9) (cast_sub1_6 hq3 h10)
    (cast_sub1_5 hq4 h11) (cast_sub1_5 hq5 h12) (cast_sub1_5 hq6 h13) (cast_sub1_4 hq7 h14)

/-! ## 2. O(1) Abstracted Column Steppers (`L0..L7`, `L8..L10`, `L11..L13`) -/

private theorem step_red5_col {d : MachineData 32} {pcLw pcAlu pcEnd : Nat}
    {off : Int64} {rA rB rC rNot : Reg} {sp80 tk cin nq vA vB vC vNot : BitVec 32}
    {ops : List (Nat × Operation)} {post : MachineState 32 → Prop}
    (hLw : checkOp pcLw 2 (.LW .x13 ⟨.x2, .int64 off⟩) = true)
    (hRun : extractAluRun pcAlu 15 = some (pcEnd, ops))
    (hp : pcLw + 2 = pcAlu)
    (hops : ops =
      [(pcAlu, .ADD .x13 .x13 .x5), (pcAlu + 2, .SLTU .x5 .x13 .x5),
       (pcAlu + 6, .ADD .x13 .x13 .x15), (pcAlu + 10, .SLTU .x14 .x13 .x15),
       (pcAlu + 14, .ADD .x5 .x5 .x14), (pcAlu + 16, .ADD .x13 .x13 rA),
       (pcAlu + 18, .SLTU .x14 .x13 rA), (pcAlu + 22, .ADD .x5 .x5 .x14),
       (pcAlu + 24, .ADD .x13 .x13 rB), (pcAlu + 26, .SLTU .x14 .x13 rB),
       (pcAlu + 30, .ADD .x5 .x5 .x14), (pcAlu + 32, .ADD rC rC .x13),
       (pcAlu + 34, .SLTU .x14 rC .x13), (pcAlu + 38, .ADD .x5 .x5 .x14),
       (pcAlu + 42, .XORI .x15 rNot (.int64 (-1)))])
    (hne : rA ≠ .x13 ∧ rA ≠ .x5 ∧ rA ≠ .x14 ∧ rA ≠ .x15 ∧ rA ≠ rC ∧
           rB ≠ .x13 ∧ rB ≠ .x5 ∧ rB ≠ .x14 ∧ rB ≠ .x15 ∧ rB ≠ rC ∧
           rC ≠ .x13 ∧ rC ≠ .x5 ∧ rC ≠ .x14 ∧ rC ≠ .x15 ∧ rC ≠ .x0 ∧
           rNot ≠ .x13 ∧ rNot ≠ .x5 ∧ rNot ≠ .x14 ∧ rNot ≠ .x15 ∧ rNot ≠ rC)
    (hsp : d.regs.get .x2 = sp80) (hcin : d.regs.get .x5 = cin) (hnq : d.regs.get .x15 = nq)
    (hrA : d.regs.get rA = vA) (hrB : d.regs.get rB = vB) (hrC : d.regs.get rC = vC)
    (hrNot : d.regs.get rNot = vNot)
    (hhas : MemHasU32 d.dmem (sp80 + off.toBitVec.setWidth 32) tk)
    (hal : isAligned .W32 (sp80 + off.toBitVec.setWidth 32) = true)
    (hcont : ∀ (d' : MachineData 32) (u cout : BitVec 32),
      d'.dmem = d.dmem → cout.toNat ≤ 5 →
      u.toNat + cout.toNat * 2 ^ 32 =
        tk.toNat + nq.toNat + vA.toNat + vB.toNat + vC.toNat + cin.toNat →
      d'.regs.get rC = u → d'.regs.get .x5 = cout →
      d'.regs.get .x15 = (vNot ^^^ (-1 : Int64).toBitVec.setWidth 32) →
      (∀ reg, reg ≠ .x13 → reg ≠ .x5 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ rC →
        d'.regs.get reg = d.regs.get reg) →
      Eventually verifyStep post ⟨d', Int64.ofNat pcEnd⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat pcLw⟩ := by
  refine verifyStep_lw hLw (by rw [hsp]; exact hhas) (by rw [hsp]; exact hal) ?_
  rw [hp]
  refine verifyStep_aluRun hRun ?_
  subst hops
  have ⟨h1l, h1e⟩ := u32_add_sltu_r tk cin
  generalize hs1 : tk + cin = s1 at h1l h1e
  generalize hk1 : (if s1.ult cin then 1#32 else 0#32) = k1 at h1l h1e
  have ⟨h2l, h2e⟩ := u32_acc_add (acc := s1) (c := k1) nq (by omega)
  generalize hs2 : s1 + nq = s2 at h2l h2e
  generalize hk2 : k1 + (if s2.ult nq then 1#32 else 0#32) = k2 at h2l h2e
  have ⟨h3l, h3e⟩ := u32_acc_add (acc := s2) (c := k2) vA (by omega)
  generalize hs3 : s2 + vA = s3 at h3l h3e
  generalize hk3 : k2 + (if s3.ult vA then 1#32 else 0#32) = k3 at h3l h3e
  have ⟨h4l, h4e⟩ := u32_acc_add (acc := s3) (c := k3) vB (by omega)
  generalize hs4 : s3 + vB = s4 at h4l h4e
  generalize hk4 : k3 + (if s4.ult vB then 1#32 else 0#32) = k4 at h4l h4e
  have ⟨h5l, h5e⟩ := u32_acc_add (acc := vC) (c := k4) s4 (by omega)
  generalize hu : vC + s4 = u at h5l h5e
  generalize hcout : k4 + (if u.ult s4 then 1#32 else 0#32) = cout at h5l h5e
  rcases hne with ⟨hA13, hA5, hA14, hA15, hAC, hB13, hB5, hB14, hB15, hBC,
    hC13, hC5, hC14, hC15, hC0, hN13, hN5, hN14, hN15, hNC⟩
  have hget : ∀ (rf : RegFile 32), rf = applyAluRun (d.regs.set .x13 tk)
      [(pcAlu, .ADD .x13 .x13 .x5), (pcAlu + 2, .SLTU .x5 .x13 .x5),
       (pcAlu + 6, .ADD .x13 .x13 .x15), (pcAlu + 10, .SLTU .x14 .x13 .x15),
       (pcAlu + 14, .ADD .x5 .x5 .x14), (pcAlu + 16, .ADD .x13 .x13 rA),
       (pcAlu + 18, .SLTU .x14 .x13 rA), (pcAlu + 22, .ADD .x5 .x5 .x14),
       (pcAlu + 24, .ADD .x13 .x13 rB), (pcAlu + 26, .SLTU .x14 .x13 rB),
       (pcAlu + 30, .ADD .x5 .x5 .x14), (pcAlu + 32, .ADD rC rC .x13),
       (pcAlu + 34, .SLTU .x14 rC .x13), (pcAlu + 38, .ADD .x5 .x5 .x14),
       (pcAlu + 42, .XORI .x15 rNot (.int64 (-1)))] →
      rf.get rC = u ∧ rf.get .x5 = cout ∧
      rf.get .x15 = (vNot ^^^ (-1 : Int64).toBitVec.setWidth 32) ∧
      (∀ reg, reg ≠ .x13 → reg ≠ .x5 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ rC →
        rf.get reg = d.regs.get reg) := by
    intro rf hrf; subst hrf
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [applyAluRun, execAluOp, stepAluOp, Option.getD_some,
        RegFile.get_set_same, RegFile.get_set_of_ne, hA13.symm, hA5.symm, hA14.symm,
        hB13.symm, hB5.symm, hB14.symm, hC13.symm, hC5.symm, hC14.symm, hC15.symm,
        hC0, ne_eq, reduceCtorEq, not_false_eq_true, hcin, hnq, hrA, hrB, hrC,
        hs1, hk1, hs2, hk2, hs3, hk3, hs4, hk4, hu]
    · simp only [applyAluRun, execAluOp, stepAluOp, Option.getD_some,
        RegFile.get_set_same, RegFile.get_set_of_ne, hA13.symm, hA5.symm, hA14.symm,
        hB13.symm, hB5.symm, hB14.symm, hC13, hC13.symm, hC5, hC5.symm, hC14.symm,
        hC0, ne_eq, reduceCtorEq, not_false_eq_true, hcin, hnq, hrA, hrB, hrC,
        hs1, hk1, hs2, hk2, hs3, hk3, hs4, hk4, hu, hcout]
    · simp only [applyAluRun, execAluOp, stepAluOp, Option.getD_some,
        RegFile.get_set_same, RegFile.get_set_of_ne, hN13.symm, hN5.symm, hN14.symm,
        hNC.symm, ne_eq, reduceCtorEq, not_false_eq_true, hrNot]
    · intro reg h13 h5 h14 h15 hC
      simp only [applyAluRun, execAluOp, stepAluOp, Option.getD_some,
        RegFile.get_set_of_ne _ h13.symm, RegFile.get_set_of_ne _ h5.symm,
        RegFile.get_set_of_ne _ h14.symm, RegFile.get_set_of_ne _ h15.symm,
        RegFile.get_set_of_ne _ hC.symm]
  obtain ⟨hrC', hr5', hr15', hpres'⟩ := hget _ rfl
  exact hcont _ u cout rfl (by omega) (by omega) hrC' hr5' hr15' hpres'

private theorem step_red4_col {d : MachineData 32} {pcLw pcAlu pcEnd : Nat}
    {off : Int64} {rA rC rNot : Reg} {sp80 tk cin nq vA vC vNot : BitVec 32}
    {ops : List (Nat × Operation)} {post : MachineState 32 → Prop}
    (hLw : checkOp pcLw 2 (.LW .x13 ⟨.x2, .int64 off⟩) = true)
    (hRun : extractAluRun pcAlu 12 = some (pcEnd, ops))
    (hp : pcLw + 2 = pcAlu)
    (hops : ops =
      [(pcAlu, .ADD .x13 .x13 .x5), (pcAlu + 2, .SLTU .x5 .x13 .x5),
       (pcAlu + 6, .ADD .x13 .x13 .x15), (pcAlu + 10, .SLTU .x14 .x13 .x15),
       (pcAlu + 14, .ADD .x5 .x5 .x14), (pcAlu + 16, .ADD .x13 .x13 rA),
       (pcAlu + 18, .SLTU .x14 .x13 rA), (pcAlu + 22, .ADD .x5 .x5 .x14),
       (pcAlu + 24, .ADD rC rC .x13), (pcAlu + 26, .SLTU .x14 rC .x13),
       (pcAlu + 30, .ADD .x5 .x5 .x14), (pcAlu + 34, .XORI .x15 rNot (.int64 (-1)))])
    (hne : rA ≠ .x13 ∧ rA ≠ .x5 ∧ rA ≠ .x14 ∧ rA ≠ .x15 ∧ rA ≠ rC ∧
           rC ≠ .x13 ∧ rC ≠ .x5 ∧ rC ≠ .x14 ∧ rC ≠ .x15 ∧ rC ≠ .x0 ∧
           rNot ≠ .x13 ∧ rNot ≠ .x5 ∧ rNot ≠ .x14 ∧ rNot ≠ .x15 ∧ rNot ≠ rC)
    (hsp : d.regs.get .x2 = sp80) (hcin : d.regs.get .x5 = cin) (hnq : d.regs.get .x15 = nq)
    (hrA : d.regs.get rA = vA) (hrC : d.regs.get rC = vC) (hrNot : d.regs.get rNot = vNot)
    (hhas : MemHasU32 d.dmem (sp80 + off.toBitVec.setWidth 32) tk)
    (hal : isAligned .W32 (sp80 + off.toBitVec.setWidth 32) = true)
    (hcont : ∀ (d' : MachineData 32) (u cout : BitVec 32),
      d'.dmem = d.dmem → cout.toNat ≤ 4 →
      u.toNat + cout.toNat * 2 ^ 32 = tk.toNat + nq.toNat + vA.toNat + vC.toNat + cin.toNat →
      d'.regs.get rC = u → d'.regs.get .x5 = cout →
      d'.regs.get .x15 = (vNot ^^^ (-1 : Int64).toBitVec.setWidth 32) →
      (∀ reg, reg ≠ .x13 → reg ≠ .x5 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ rC →
        d'.regs.get reg = d.regs.get reg) →
      Eventually verifyStep post ⟨d', Int64.ofNat pcEnd⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat pcLw⟩ := by
  refine verifyStep_lw hLw (by rw [hsp]; exact hhas) (by rw [hsp]; exact hal) ?_
  rw [hp]
  refine verifyStep_aluRun hRun ?_
  subst hops
  have ⟨h1l, h1e⟩ := u32_add_sltu_r tk cin
  generalize hs1 : tk + cin = s1 at h1l h1e
  generalize hk1 : (if s1.ult cin then 1#32 else 0#32) = k1 at h1l h1e
  have ⟨h2l, h2e⟩ := u32_acc_add (acc := s1) (c := k1) nq (by omega)
  generalize hs2 : s1 + nq = s2 at h2l h2e
  generalize hk2 : k1 + (if s2.ult nq then 1#32 else 0#32) = k2 at h2l h2e
  have ⟨h3l, h3e⟩ := u32_acc_add (acc := s2) (c := k2) vA (by omega)
  generalize hs3 : s2 + vA = s3 at h3l h3e
  generalize hk3 : k2 + (if s3.ult vA then 1#32 else 0#32) = k3 at h3l h3e
  have ⟨h4l, h4e⟩ := u32_acc_add (acc := vC) (c := k3) s3 (by omega)
  generalize hu : vC + s3 = u at h4l h4e
  generalize hcout : k3 + (if u.ult s3 then 1#32 else 0#32) = cout at h4l h4e
  rcases hne with ⟨hA13, hA5, hA14, hA15, hAC, hC13, hC5, hC14, hC15, hC0,
    hN13, hN5, hN14, hN15, hNC⟩
  have hget : ∀ (rf : RegFile 32), rf = applyAluRun (d.regs.set .x13 tk)
      [(pcAlu, .ADD .x13 .x13 .x5), (pcAlu + 2, .SLTU .x5 .x13 .x5),
       (pcAlu + 6, .ADD .x13 .x13 .x15), (pcAlu + 10, .SLTU .x14 .x13 .x15),
       (pcAlu + 14, .ADD .x5 .x5 .x14), (pcAlu + 16, .ADD .x13 .x13 rA),
       (pcAlu + 18, .SLTU .x14 .x13 rA), (pcAlu + 22, .ADD .x5 .x5 .x14),
       (pcAlu + 24, .ADD rC rC .x13), (pcAlu + 26, .SLTU .x14 rC .x13),
       (pcAlu + 30, .ADD .x5 .x5 .x14), (pcAlu + 34, .XORI .x15 rNot (.int64 (-1)))] →
      rf.get rC = u ∧ rf.get .x5 = cout ∧
      rf.get .x15 = (vNot ^^^ (-1 : Int64).toBitVec.setWidth 32) ∧
      (∀ reg, reg ≠ .x13 → reg ≠ .x5 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ rC →
        rf.get reg = d.regs.get reg) := by
    intro rf hrf; subst hrf
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [applyAluRun, execAluOp, stepAluOp, Option.getD_some,
        RegFile.get_set_same, RegFile.get_set_of_ne, hA13.symm, hA5.symm, hA14.symm,
        hC13.symm, hC5.symm, hC14.symm, hC15.symm, hC0, ne_eq, reduceCtorEq, not_false_eq_true,
        hcin, hnq, hrA, hrC, hs1, hk1, hs2, hk2, hs3, hk3, hu]
    · simp only [applyAluRun, execAluOp, stepAluOp, Option.getD_some,
        RegFile.get_set_same, RegFile.get_set_of_ne, hA13.symm, hA5.symm, hA14.symm,
        hC13, hC13.symm, hC5, hC5.symm, hC14.symm, hC0, ne_eq, reduceCtorEq, not_false_eq_true,
        hcin, hnq, hrA, hrC, hs1, hk1, hs2, hk2, hs3, hk3, hu, hcout]
    · simp only [applyAluRun, execAluOp, stepAluOp, Option.getD_some,
        RegFile.get_set_same, RegFile.get_set_of_ne, hN13.symm, hN5.symm, hN14.symm,
        hNC.symm, ne_eq, reduceCtorEq, not_false_eq_true, hrNot]
    · intro reg h13 h5 h14 h15 hC
      simp only [applyAluRun, execAluOp, stepAluOp, Option.getD_some,
        RegFile.get_set_of_ne _ h13.symm, RegFile.get_set_of_ne _ h5.symm,
        RegFile.get_set_of_ne _ h14.symm, RegFile.get_set_of_ne _ h15.symm,
        RegFile.get_set_of_ne _ hC.symm]
  obtain ⟨hrC', hr5', hr15', hpres'⟩ := hget _ rfl
  exact hcont _ u cout rfl (by omega) (by omega) hrC' hr5' hr15' hpres'

private theorem step_red_l6_l7 {d : MachineData 32}
    {sp80 t0 t1 t2 q3 q4 q5 c5 t6 t7 : BitVec 32} {post : MachineState 32 → Prop}
    (hsp : d.regs.get .x2 = sp80)
    (hx8 : d.regs.get .x8 = t0) (hx9 : d.regs.get .x9 = t1) (hx3 : d.regs.get .x3 = t2)
    (hx4 : d.regs.get .x4 = q3) (hx26 : d.regs.get .x26 = q4) (hx27 : d.regs.get .x27 = q5)
    (hx5 : d.regs.get .x5 = c5)
    (h6 : MemHasU32 d.dmem (sp80 + (24 : Int64).toBitVec.setWidth 32) t6)
    (h7 : MemHasU32 d.dmem (sp80 + (28 : Int64).toBitVec.setWidth 32) t7)
    (hal6 : isAligned .W32 (sp80 + (24 : Int64).toBitVec.setWidth 32) = true)
    (hal7 : isAligned .W32 (sp80 + (28 : Int64).toBitVec.setWidth 32) = true)
    (hcont : ∀ (d' : MachineData 32) (q6 q7 c6 c7 : BitVec 32),
      d'.dmem = d.dmem →
      q6.toNat + c6.toNat * 2 ^ 32 = t6.toNat + q3.toNat + t0.toNat + c5.toNat →
      q7.toNat + c7.toNat * 2 ^ 32 = t7.toNat + (2 ^ 32 - t0.toNat) + q4.toNat + t1.toNat +
        c6.toNat →
      d'.regs.get .x2 = sp80 → d'.regs.get .x7 = d.regs.get .x7 →
      d'.regs.get .x8 = t0 → d'.regs.get .x9 = t1 → d'.regs.get .x3 = t2 →
      d'.regs.get .x4 = q3 → d'.regs.get .x26 = q4 → d'.regs.get .x27 = q5 →
      d'.regs.get .x11 = q6 → d'.regs.get .x12 = q7 → d'.regs.get .x5 = c7 →
      d'.regs.get .x15 = (t1 ^^^ (-1 : Int64).toBitVec.setWidth 32) →
      Eventually verifyStep post ⟨d', Int64.ofNat 0x3b8⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x368⟩ := by
  refine verifyStep_lw (pc := 0x368) (sz := 4) (rd := .x13) (rs1 := .x2) (off := 24) (v := t6)
    (by decide) (by rw [hsp]; exact h6) (by rw [hsp]; exact hal6) ?_
  refine verifyStep_aluRun (pc := 0x36c) (n := 8) (pcEnd := 0x388)
    (ops := [(0x36c, .ADD .x11 .x13 .x4), (0x370, .SLTU .x14 .x11 .x4),
      (0x374, .ADD .x11 .x11 .x8), (0x378, .SLTU .x15 .x11 .x8),
      (0x37c, .ADD .x14 .x14 .x15), (0x37e, .ADD .x11 .x11 .x5),
      (0x380, .SLTU .x5 .x11 .x5), (0x384, .ADD .x5 .x5 .x14)]) (by decide) ?_
  have ⟨h6al, h6ae⟩ := u32_add_sltu_r t6 q3
  generalize hs6a : t6 + q3 = s6a at h6al h6ae
  generalize hk6a : (if s6a.ult q3 then 1#32 else 0#32) = k6a at h6al h6ae
  have ⟨h6bl, h6be⟩ := u32_acc_add (acc := s6a) (c := k6a) t0 (by omega)
  generalize hs6b : s6a + t0 = s6b at h6bl h6be
  generalize hk6b : k6a + (if s6b.ult t0 then 1#32 else 0#32) = k6b at h6bl h6be
  have ⟨h6cl, h6ce⟩ := u32_acc_add (acc := s6b) (c := k6b) c5 (by omega)
  generalize hq6d : s6b + c5 = q6 at h6cl h6ce
  have hc6c : k6b + (if q6.ult c5 then 1#32 else 0#32) = (if q6.ult c5 then 1#32 else 0#32) + k6b :=
    BitVec.add_comm ..
  rw [hc6c] at h6cl h6ce
  generalize hc6d : (if q6.ult c5 then 1#32 else 0#32) + k6b = c6 at h6cl h6ce
  refine verifyStep_lw (pc := 0x388) (sz := 4) (rd := .x13) (rs1 := .x2) (off := 28) (v := t7)
    (by decide) (by vreg_norm; rw [hsp]; exact h7) (by vreg_norm; rw [hsp]; exact hal7) ?_
  refine verifyStep_aluRun (pc := 0x38c) (n := 13) (pcEnd := 0x3b8)
    (ops := [(0x38c, .SUB .x12 .x13 .x8), (0x390, .SLTU .x15 .x13 .x8),
      (0x394, .XORI .x15 .x15 (.int64 1)), (0x398, .ADD .x12 .x12 .x26),
      (0x39c, .SLTU .x14 .x12 .x26), (0x3a0, .ADD .x15 .x15 .x14),
      (0x3a2, .ADD .x12 .x12 .x9), (0x3a4, .SLTU .x14 .x12 .x9),
      (0x3a8, .ADD .x15 .x15 .x14), (0x3aa, .ADD .x12 .x12 .x5),
      (0x3ac, .SLTU .x5 .x12 .x5), (0x3b0, .ADD .x5 .x5 .x15),
      (0x3b4, .XORI .x15 .x9 (.int64 (-1)))]) (by decide) ?_
  have ⟨h7al, h7ae⟩ := u32_sub_not_borrow t7 t0
  generalize hs7a : t7 - t0 = s7a at h7al h7ae
  generalize hk7a : ((if t7.ult t0 then 1#32 else 0#32) ^^^ (1 : Int64).toBitVec.setWidth 32) =
    k7a at h7al h7ae
  have ⟨h7bl, h7be⟩ := u32_acc_add (acc := s7a) (c := k7a) q4 (by omega)
  generalize hs7b : s7a + q4 = s7b at h7bl h7be
  generalize hk7b : k7a + (if s7b.ult q4 then 1#32 else 0#32) = k7b at h7bl h7be
  have ⟨h7cl, h7ce⟩ := u32_acc_add (acc := s7b) (c := k7b) t1 (by omega)
  generalize hs7c : s7b + t1 = s7c at h7cl h7ce
  generalize hk7c : k7b + (if s7c.ult t1 then 1#32 else 0#32) = k7c at h7cl h7ce
  have ⟨h7dl, h7de⟩ := u32_acc_add (acc := s7c) (c := k7c) c6 (by omega)
  generalize hq7d : s7c + c6 = q7 at h7dl h7de
  have hc7c : k7c + (if q7.ult c6 then 1#32 else 0#32) = (if q7.ult c6 then 1#32 else 0#32) + k7c :=
    BitVec.add_comm ..
  rw [hc7c] at h7dl h7de
  generalize hc7d : (if q7.ult c6 then 1#32 else 0#32) + k7c = c7 at h7dl h7de
  exact hcont _ q6 q7 c6 c7 rfl (by omega) (by omega)
    (by vreg_norm; exact hsp) (by vreg_norm)
    (by vreg_norm; exact hx8) (by vreg_norm; exact hx9) (by vreg_norm; exact hx3)
    (by vreg_norm; exact hx4) (by vreg_norm; exact hx26) (by vreg_norm; exact hx27)
    (by vreg_norm; rw [hx4, hx8, hx5, hs6a, hs6b, hq6d])
    (by vreg_norm; rw [hx8, hx9, hx4, hx26, hx5, hs6a, hk6a, hs6b, hk6b, hq6d, hc6d,
        hs7a, hs7b, hs7c, hq7d])
    (by vreg_norm; rw [hx8, hx9, hx4, hx26, hx5, hs6a, hk6a, hs6b, hk6b, hq6d, hc6d,
        hs7a, hk7a, hs7b, hk7b, hs7c, hk7c, hq7d, hc7d])
    (by vreg_norm; rw [hx9])

private theorem step_red_lo {d : MachineData 32} {sp80 t0 t1 t2 t3 t4 t5 t6 t7 : BitVec 32}
    {post : MachineState 32 → Prop}
    (hsp : d.regs.get .x2 = sp80)
    (h0 : MemHasU32 d.dmem (sp80 + (0 : Int64).toBitVec.setWidth 32) t0)
    (h1 : MemHasU32 d.dmem (sp80 + (4 : Int64).toBitVec.setWidth 32) t1)
    (h2 : MemHasU32 d.dmem (sp80 + (8 : Int64).toBitVec.setWidth 32) t2)
    (h3 : MemHasU32 d.dmem (sp80 + (12 : Int64).toBitVec.setWidth 32) t3)
    (h4 : MemHasU32 d.dmem (sp80 + (16 : Int64).toBitVec.setWidth 32) t4)
    (h5 : MemHasU32 d.dmem (sp80 + (20 : Int64).toBitVec.setWidth 32) t5)
    (h6 : MemHasU32 d.dmem (sp80 + (24 : Int64).toBitVec.setWidth 32) t6)
    (h7 : MemHasU32 d.dmem (sp80 + (28 : Int64).toBitVec.setWidth 32) t7)
    (hal : ∀ k < 8, isAligned .W32 (sp80 + (Int64.ofNat (4 * k)).toBitVec.setWidth 32) = true)
    (hcont : ∀ (d' : MachineData 32) (q3 q4 q5 q6 q7 c3 c4 c5 c6 c7 : BitVec 32),
      d'.dmem = d.dmem →
      q3.toNat + c3.toNat * 2 ^ 32 = t3.toNat + t0.toNat →
      q4.toNat + c4.toNat * 2 ^ 32 = t4.toNat + t1.toNat + c3.toNat →
      q5.toNat + c5.toNat * 2 ^ 32 = t5.toNat + t2.toNat + c4.toNat →
      q6.toNat + c6.toNat * 2 ^ 32 = t6.toNat + q3.toNat + t0.toNat + c5.toNat →
      q7.toNat + c7.toNat * 2 ^ 32 = t7.toNat + (2 ^ 32 - t0.toNat) + q4.toNat + t1.toNat +
        c6.toNat →
      d'.regs.get .x2 = sp80 → d'.regs.get .x7 = d.regs.get .x7 →
      d'.regs.get .x8 = t0 → d'.regs.get .x9 = t1 → d'.regs.get .x3 = t2 →
      d'.regs.get .x4 = q3 → d'.regs.get .x26 = q4 → d'.regs.get .x27 = q5 →
      d'.regs.get .x11 = q6 → d'.regs.get .x12 = q7 → d'.regs.get .x5 = c7 →
      d'.regs.get .x15 = (t1 ^^^ (-1 : Int64).toBitVec.setWidth 32) →
      Eventually verifyStep post ⟨d', Int64.ofNat 0x3b8⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x32c⟩ := by
  refine verifyStep_lw (pc := 0x32c) (sz := 2) (rd := .x8) (rs1 := .x2) (off := 0) (v := t0)
    (by decide) (by rw [hsp]; exact h0) (by rw [hsp]; exact hal 0 (by decide)) ?_
  refine verifyStep_lw (pc := 0x32e) (sz := 2) (rd := .x9) (rs1 := .x2) (off := 4) (v := t1)
    (by decide) (by vreg_norm; rw [hsp]; exact h1) (by vreg_norm; rw [hsp]; exact hal 1 (by decide))
      ?_
  refine verifyStep_lw (pc := 0x330) (sz := 2) (rd := .x3) (rs1 := .x2) (off := 8) (v := t2)
    (by decide) (by vreg_norm; rw [hsp]; exact h2) (by vreg_norm; rw [hsp]; exact hal 2 (by decide))
      ?_
  refine verifyStep_lw (pc := 0x332) (sz := 2) (rd := .x13) (rs1 := .x2) (off := 12) (v := t3)
    (by decide) (by vreg_norm; rw [hsp]; exact h3) (by vreg_norm; rw [hsp]; exact hal 3 (by decide))
      ?_
  refine verifyStep_aluRun (pc := 0x334) (n := 2) (pcEnd := 0x33c)
    (ops := [(0x334, .ADD .x4 .x13 .x8), (0x338, .SLTU .x5 .x4 .x8)]) (by decide) ?_
  have ⟨hc3l, hc3e⟩ := u32_add_sltu_r t3 t0
  generalize hq3d : t3 + t0 = q3 at hc3l hc3e
  generalize hc3d : (if q3.ult t0 then 1#32 else 0#32) = c3 at hc3l hc3e
  refine verifyStep_lw (pc := 0x33c) (sz := 4) (rd := .x13) (rs1 := .x2) (off := 16) (v := t4)
    (by decide) (by vreg_norm; rw [hsp]; exact h4) (by vreg_norm; rw [hsp]; exact hal 4 (by decide))
      ?_
  refine verifyStep_aluRun (pc := 0x340) (n := 5) (pcEnd := 0x352)
    (ops := [(0x340, .ADD .x26 .x13 .x9), (0x344, .SLTU .x14 .x26 .x9),
      (0x348, .ADD .x26 .x26 .x5), (0x34c, .SLTU .x5 .x26 .x5),
      (0x350, .ADD .x5 .x5 .x14)]) (by decide) ?_
  have ⟨h4al, h4ae⟩ := u32_add_sltu_r t4 t1
  generalize hs4a : t4 + t1 = s4a at h4al h4ae
  generalize hk4a : (if s4a.ult t1 then 1#32 else 0#32) = k4a at h4al h4ae
  have ⟨h4bl, h4be⟩ := u32_acc_add (acc := s4a) (c := k4a) c3 (by omega)
  generalize hq4d : s4a + c3 = q4 at h4bl h4be
  have hc4c : k4a + (if q4.ult c3 then 1#32 else 0#32) = (if q4.ult c3 then 1#32 else 0#32) + k4a :=
    BitVec.add_comm ..
  rw [hc4c] at h4bl h4be
  generalize hc4d : (if q4.ult c3 then 1#32 else 0#32) + k4a = c4 at h4bl h4be
  refine verifyStep_lw (pc := 0x352) (sz := 2) (rd := .x13) (rs1 := .x2) (off := 20) (v := t5)
    (by decide) (by vreg_norm; rw [hsp]; exact h5) (by vreg_norm; rw [hsp]; exact hal 5 (by decide))
      ?_
  refine verifyStep_aluRun (pc := 0x354) (n := 5) (pcEnd := 0x368)
    (ops := [(0x354, .ADD .x27 .x13 .x3), (0x358, .SLTU .x14 .x27 .x3),
      (0x35c, .ADD .x27 .x27 .x5), (0x360, .SLTU .x5 .x27 .x5),
      (0x364, .ADD .x5 .x5 .x14)]) (by decide) ?_
  have ⟨h5al, h5ae⟩ := u32_add_sltu_r t5 t2
  generalize hs5a : t5 + t2 = s5a at h5al h5ae
  generalize hk5a : (if s5a.ult t2 then 1#32 else 0#32) = k5a at h5al h5ae
  have ⟨h5bl, h5be⟩ := u32_acc_add (acc := s5a) (c := k5a) c4 (by omega)
  generalize hq5d : s5a + c4 = q5 at h5bl h5be
  have hc5c : k5a + (if q5.ult c4 then 1#32 else 0#32) = (if q5.ult c4 then 1#32 else 0#32) + k5a :=
    BitVec.add_comm ..
  rw [hc5c] at h5bl h5be
  generalize hc5d : (if q5.ult c4 then 1#32 else 0#32) + k5a = c5 at h5bl h5be
  refine step_red_l6_l7 (sp80 := sp80) (t0 := t0) (t1 := t1) (t2 := t2) (q3 := q3) (q4 := q4)
    (q5 := q5) (c5 := c5) (t6 := t6) (t7 := t7) (by vreg_norm; exact hsp)
    (by vreg_norm) (by vreg_norm) (by vreg_norm) (by vreg_norm; exact hq3d)
    (by vreg_norm; rw [hq3d, hc3d, hs4a, hq4d])
    (by vreg_norm; rw [hq3d, hc3d, hs4a, hk4a, hq4d, hc4d, hs5a, hq5d])
    (by vreg_norm; rw [hq3d, hc3d, hs4a, hk4a, hq4d, hc4d, hs5a, hk5a, hq5d, hc5d])
    h6 h7 (hal 6 (by decide)) (hal 7 (by decide)) ?_
  intro d' q6 q7 c6 c7 hd'm hc6e hc7e hsp' ht7' hx8' hx9' hx3' hx4' hx26' hx27' hx11' hx12' hc7'
    hn1'
  exact hcont d' q3 q4 q5 q6 q7 c3 c4 c5 c6 c7 hd'm hc3e (by omega) (by omega) hc6e hc7e
    hsp' (by rw [ht7']; vreg_norm) hx8' hx9' hx3' hx4' hx26' hx27' hx11' hx12' hc7' hn1'

private theorem step_red_l14 {d : MachineData 32} {sp80 t14 c13 q6 q7 : BitVec 32}
    {post : MachineState 32 → Prop}
    (hsp : d.regs.get .x2 = sp80) (hc13 : d.regs.get .x5 = c13)
    (hn7 : d.regs.get .x15 = (q7 ^^^ (-1 : Int64).toBitVec.setWidth 32))
    (hq6 : d.regs.get .x11 = q6)
    (h14 : MemHasU32 d.dmem (sp80 + (56 : Int64).toBitVec.setWidth 32) t14)
    (hal14 : isAligned .W32 (sp80 + (56 : Int64).toBitVec.setWidth 32) = true)
    (hcont : ∀ (d' : MachineData 32) (u6 c14 : BitVec 32),
      d'.dmem = d.dmem →
      u6.toNat + c14.toNat * 2 ^ 32 = t14.toNat + (2 ^ 32 - 1 - q7.toNat) + q6.toNat + c13.toNat →
      d'.regs.get .x11 = u6 → d'.regs.get .x5 = c14 →
      (∀ reg, reg ≠ .x13 → reg ≠ .x5 → reg ≠ .x14 → reg ≠ .x11 → d'.regs.get reg = d.regs.get reg) →
      Eventually verifyStep post ⟨d', Int64.ofNat 0x4dc⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x4c0⟩ := by
  refine verifyStep_lw (pc := 0x4c0) (sz := 2) (rd := .x13) (rs1 := .x2) (off := 56) (v := t14)
    (by decide) (by rw [hsp]; exact h14) (by rw [hsp]; exact hal14) ?_
  refine verifyStep_aluRun (pc := 0x4c2) (n := 8) (pcEnd := 0x4dc)
    (ops := [(0x4c2, .ADD .x13 .x13 .x5), (0x4c4, .SLTU .x5 .x13 .x5),
      (0x4c8, .ADD .x13 .x13 .x15), (0x4cc, .SLTU .x14 .x13 .x15),
      (0x4d0, .ADD .x5 .x5 .x14), (0x4d2, .ADD .x11 .x11 .x13),
      (0x4d4, .SLTU .x14 .x11 .x13), (0x4d8, .ADD .x5 .x5 .x14)]) (by decide) ?_
  let nq7 := q7 ^^^ (-1 : Int64).toBitVec.setWidth 32
  have ⟨h14al, h14ae⟩ := u32_add_sltu_r t14 c13
  generalize hs14a : t14 + c13 = s14a at h14al h14ae
  generalize hk14a : (if s14a.ult c13 then 1#32 else 0#32) = k14a at h14al h14ae
  have ⟨h14bl, h14be⟩ := u32_acc_add (acc := s14a) (c := k14a) nq7 (by omega)
  generalize hs14b : s14a + nq7 = s14b at h14bl h14be
  generalize hk14b : k14a + (if s14b.ult nq7 then 1#32 else 0#32) = k14b at h14bl h14be
  have ⟨h14cl, h14ce⟩ := u32_acc_add (acc := q6) (c := k14b) s14b (by omega)
  generalize hu6d : q6 + s14b = u6 at h14cl h14ce
  generalize hc14d : k14b + (if u6.ult s14b then 1#32 else 0#32) = c14 at h14cl h14ce
  have hc14e : u6.toNat + c14.toNat * 2 ^ 32 = t14.toNat + (2 ^ 32 - 1 - q7.toNat) + q6.toNat +
    c13.toNat := by
    have hnot := u32_not_toNat q7
    dsimp only [nq7] at h14be
    omega
  refine hcont _ u6 c14 rfl hc14e
    (by vreg_norm; rw [hc13, hn7, hq6, hs14a, hs14b, hu6d])
    (by vreg_norm; rw [hc13, hn7, hq6, hs14a, hk14a, hs14b, hk14b, hu6d, hc14d]) ?_
  intro reg h13 h5 h14r h11
  simp only [applyAluRun, execAluOp, stepAluOp, Option.getD_some,
    RegFile.get_set_of_ne _ h13.symm, RegFile.get_set_of_ne _ h5.symm,
    RegFile.get_set_of_ne _ h14r.symm, RegFile.get_set_of_ne _ h11.symm]

private theorem step_red_l15_sub {t15 q7 c14 s15b k15b : BitVec 32}
    (h15ge : 1 ≤ t15.toNat + q7.toNat + c14.toNat)
    (heq : s15b.toNat + k15b.toNat * 2 ^ 32 = t15.toNat + q7.toNat + c14.toNat) :
    let b15 : BitVec 32 := if s15b.ult ((1 : Int64).toBitVec.setWidth 32) then 1#32 else 0#32
    let u7 := s15b + (-1 : Int64).toBitVec.setWidth 32
    let c15 := k15b - b15
    u7.toNat + c15.toNat * 2 ^ 32 + 1 = t15.toNat + q7.toNat + c14.toNat := by
  dsimp only
  have hs15 := s15b.isLt
  have hsub : (s15b + (-1 : Int64).toBitVec.setWidth 32).toNat + 1 =
      s15b.toNat + (if s15b.ult ((1 : Int64).toBitVec.setWidth 32) then 1#32 else 0#32).toNat *
        2 ^ 32 := by
    rw [bv32_neg1, bv32_pos1, BitVec.toNat_add, BitVec.ult_eq_decide,
      show (0xffffffff#32).toNat = 2 ^ 32 - 1 by decide, show (1#32).toNat = 1 by decide]
    by_cases hz : s15b.toNat = 0
    · rw [hz, decide_eq_true (by omega), ite_eq_left rfl, show (1#32).toNat = 1 by decide]
    · rw [decide_eq_false (by omega), ite_eq_right (by decide), show (0#32).toNat = 0 by decide]
      omega
  have hkge : (if s15b.ult ((1 : Int64).toBitVec.setWidth 32) then 1#32 else 0#32).toNat ≤
    k15b.toNat := by
    rw [bv32_pos1, BitVec.ult_eq_decide, show (1#32).toNat = 1 by decide]
    by_cases hz : s15b.toNat = 0
    · rw [hz, decide_eq_true (by omega), ite_eq_left rfl, show (1#32).toNat = 1 by decide]
      omega
    · rw [decide_eq_false (by omega), ite_eq_right (by decide), show (0#32).toNat = 0 by decide]
      exact Nat.zero_le _
  have hc15n : (k15b - (if s15b.ult ((1 : Int64).toBitVec.setWidth 32) then 1#32 else 0#32)).toNat =
      k15b.toNat - (if s15b.ult ((1 : Int64).toBitVec.setWidth 32) then 1#32 else 0#32).toNat := by
    rw [BitVec.toNat_sub]
    omega
  rw [hc15n, Nat.sub_mul]
  omega

private theorem int_pow32_eq (k : Nat) :
    ((2 ^ 32 : Int) ^ k) = ((2 ^ (32 * k) : Nat) : Int) := by
  have h1 : (2 ^ 32 : Int) = ((2 ^ 32 : Nat) : Int) := rfl
  rw [h1, ← Int.natCast_pow, ← Nat.pow_mul]

private theorem p256_int_pow_eq :
    (2 ^ 32 : Int) ^ 8 - (2 ^ 32 : Int) ^ 7 + (2 ^ 32 : Int) ^ 6 +
      (2 ^ 32 : Int) ^ 3 - 1 = (p256 : Int) := by
  rw [int_pow32_eq 8, int_pow32_eq 7, int_pow32_eq 6, int_pow32_eq 3, show 32 * 8 = 256 by decide,
    show 32 * 7 = 224 by decide, show 32 * 6 = 192 by decide, show 32 * 3 = 96 by decide]
  have hpNat : p256 + 2 ^ 224 + 1 = 2 ^ 256 + 2 ^ 192 + 2 ^ 96 := by decide
  have hcast : ((p256 + 2 ^ 224 + 1 : Nat) : Int) = ((2 ^ 256 + 2 ^ 192 + 2 ^ 96 : Nat) : Int) :=
    congrArg Int.ofNat hpNat
  simp only [Int.natCast_add] at hcast
  generalize ((2 ^ 256 : Nat) : Int) = a, ((2 ^ 224 : Nat) : Int) = b,
    ((2 ^ 192 : Nat) : Int) = c, ((2 ^ 96 : Nat) : Int) = d, (p256 : Int) = p at hcast ⊢
  omega

/-! ## 3. Master `.Lmont_red8_lazy` Theorem (`0x32c..0x500`) -/

/-- **`.Lmont_red8_lazy` (`0x32c`) Spec:** reduces `T[0..15]` (with `evalWords32 T = A * B`,
`A, B < 2^256`) modulo `p256`, restores `sp (+80)`, `ra`, `a0 = dst`, and stores lazy Montgomery
product `out` at `dst` (`evalWords32 out % p256 = montMul A B`). -/
theorem mont_red8_lazy_spec {d : MachineData 32} {sp80 dst : BitVec 32}
    {t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 : BitVec 32}
    {stkHi dstOld : List (BitVec 32)} {A B retPc : Nat} {R F : Mem 32 → Prop}
    {post : MachineState 32 → Prop}
    (hdLen : dstOld.length = 8) (hstkHiLen : stkHi.length = 5)
    (hA : A < 2 ^ 256) (hB : B < 2 ^ 256)
    (hAB : evalWords32 [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15] =
      A * B)
    (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (hspAl : sp80.toNat % 4 = 0) (hspFit : sp80.toNat + 80 ≤ 2 ^ 32)
    (hdAl : dst.toNat % 4 = 0) (hdFit : dst.toNat + 32 ≤ 2 ^ 32)
    (hF : FramePreserved dst 8 F)
    (hsp : d.regs.get .x2 = sp80) (ht2 : d.regs.get .x7 = t15)
    (hstkRa : stkHi[1]'(by omega) = BitVec.ofNat 32 retPc)
    (hstkDst : stkHi[2]'(by omega) = dst)
    (hmem : d.dmem =⋆ WordsAt sp80
      ([t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14] ++ stkHi) ⋆
      (WordsAt dst dstOld ⋆ R))
    (hFd : F d.dmem)
    (hpost : ∀ (d' : MachineData 32) (out : List (BitVec 32)),
      out.length = 8 → evalWords32 out % p256 = montMul A B →
      d'.regs.get .x2 = sp80 + 80#32 → d'.regs.get .x10 = dst →
      (d'.dmem =⋆ WordsAt sp80
        ([t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14] ++ stkHi) ⋆
        (WordsAt dst out ⋆ R)) →
      F d'.dmem → post ⟨d', Int64.ofNat retPc⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x32c⟩ := by
  let stkAll := [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14] ++ stkHi
  have hstkLen : stkAll.length = 20 := by simp [stkAll, hstkHiLen]
  have hstkHas : MemHasWords d.dmem sp80 stkAll :=
    memHasWords_of_sep hmem (by rw [hstkLen]; decide)
  have h4kEq : ∀ (k : Nat), k < 20 →
      (Int64.ofNat (4 * k)).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * k) := fun k hk => by
    apply BitVec.eq_of_toNat_eq
    change ((BitVec.ofNat 64 (4 * k)).setWidth 32).toNat = (BitVec.ofNat 32 (4 * k)).toNat
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hld : ∀ (k : Nat) (hk : k < 20),
      MemHasU32 d.dmem (sp80 + (Int64.ofNat (4 * k)).toBitVec.setWidth 32) (stkAll[k]'(by omega)) :=
    fun k hk =>
      by rw [h4kEq k hk]; exact memHasWords_idx hstkHas (by rw [hstkLen]; decide) (by omega)
  have halK : ∀ (k : Nat) (hk : k < 20),
      isAligned .W32 (sp80 + (Int64.ofNat (4 * k)).toBitVec.setWidth 32) = true :=
    fun k hk => by rw [h4kEq k hk]; exact aligned_base_idx hspAl (by omega)
  refine step_red_lo hsp (hld 0 (by decide)) (hld 1 (by decide)) (hld 2 (by decide))
    (hld 3 (by decide)) (hld 4 (by decide)) (hld 5 (by decide)) (hld 6 (by decide))
    (hld 7 (by decide)) (fun k hk => halK k (by omega)) ?_
  intro d7 q3 q4 q5 q6 q7 c3 c4 c5 c6 c7 hd7m hc3e hc4e hc5e hc6e hc7e
    hsp7 ht7 hx8_7 hx9_7 hx3_7 hx4_7 hx26_7 hx27_7 hx11_7 hx12_7 hc7_7 hn1_7
  refine step_red5_col (pcLw := 0x3b8) (pcAlu := 0x3ba) (pcEnd := 0x3e8) (off := 32)
    (rA := .x27) (rB := .x3) (rC := .x8) (rNot := .x3) (vA := q5) (vB := t2) (vC := t0) (vNot := t2)
    (by decide) (by decide) rfl rfl (by decide)
    hsp7 hc7_7 hn1_7 hx27_7 hx3_7 hx8_7 hx3_7
    (by rw [hd7m]; exact hld 8 (by decide)) (halK 8 (by decide)) ?_
  intro d8 u0 c8 hd8m _ hc8e hu0_8 hc8_8 hn2_8 hp8
  rw [u32_not_toNat] at hc8e
  refine step_red5_col (pcLw := 0x3e8) (pcAlu := 0x3ea) (pcEnd := 0x418) (off := 36)
    (rA := .x11) (rB := .x4) (rC := .x9) (rNot := .x4) (vA := q6) (vB := q3) (vC := t1) (vNot := q3)
    (by decide) (by decide) rfl rfl (by decide)
    (by rw [hp8 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hsp7)
    hc8_8 hn2_8
    (by rw [hp8 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx11_7)
    (by rw [hp8 .x4 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx4_7)
    (by rw [hp8 .x9 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx9_7)
    (by rw [hp8 .x4 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx4_7)
    (by rw [hd8m, hd7m]; exact hld 9 (by decide)) (halK 9 (by decide)) ?_
  intro d9 u1 c9 hd9m _ hc9e hu1_9 hc9_9 hn3_9 hp9
  rw [u32_not_toNat] at hc9e
  refine step_red5_col (pcLw := 0x418) (pcAlu := 0x41a) (pcEnd := 0x448) (off := 40)
    (rA := .x12) (rB := .x26) (rC := .x3) (rNot := .x26) (vA := q7) (vB := q4) (vC := t2) (vNot :=
      q4)
    (by decide) (by decide) rfl rfl (by decide)
    (by rw [hp9 .x2 (by decide) (by decide) (by decide) (by decide) (by decide),
            hp8 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hsp7)
    hc9_9 hn3_9
    (by rw [hp9 .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
            hp8 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx12_7)
    (by rw [hp9 .x26 (by decide) (by decide) (by decide) (by decide) (by decide),
            hp8 .x26 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx26_7)
    (by rw [hp9 .x3 (by decide) (by decide) (by decide) (by decide) (by decide),
            hp8 .x3 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx3_7)
    (by rw [hp9 .x26 (by decide) (by decide) (by decide) (by decide) (by decide),
            hp8 .x26 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx26_7)
    (by rw [hd9m, hd8m, hd7m]; exact hld 10 (by decide)) (halK 10 (by decide)) ?_
  intro d10 u2 c10 hd10m _ hc10e hu2_10 hc10_10 hn4_10 hp10
  rw [u32_not_toNat] at hc10e
  have hsp10 : d10.regs.get .x2 = sp80 := by
    rw [hp10 .x2 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp9 .x2 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp8 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hsp7
  have hx27_10 : d10.regs.get .x27 = q5 := by
    rw [hp10 .x27 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp9 .x27 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp8 .x27 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx27_7
  have hx4_10 : d10.regs.get .x4 = q3 := by
    rw [hp10 .x4 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp9 .x4 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp8 .x4 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx4_7
  have hx11_10 : d10.regs.get .x11 = q6 := by
    rw [hp10 .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp9 .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp8 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx11_7
  have hx12_10 : d10.regs.get .x12 = q7 := by
    rw [hp10 .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp9 .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp8 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx12_7
  have hx26_10 : d10.regs.get .x26 = q4 := by
    rw [hp10 .x26 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp9 .x26 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp8 .x26 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx26_7
  have ht15_10 : d10.regs.get .x7 = t15 := by
    rw [hp10 .x7 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp9 .x7 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp8 .x7 (by decide) (by decide) (by decide) (by decide) (by decide), ht7]; exact ht2
  have hu0_10 : d10.regs.get .x8 = u0 := by
    rw [hp10 .x8 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp9 .x8 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hu0_8
  have hu1_10 : d10.regs.get .x9 = u1 := by
    rw [hp10 .x9 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hu1_9
  have hd10d : d10.dmem = d.dmem := by rw [hd10m, hd9m, hd8m, hd7m]
  refine step_red4_col (pcLw := 0x448) (pcAlu := 0x44a) (pcEnd := 0x470) (off := 44)
    (rA := .x27) (rC := .x4) (rNot := .x27) (vA := q5) (vC := q3) (vNot := q5)
    (by decide) (by decide) rfl rfl (by decide)
    hsp10 hc10_10 hn4_10 hx27_10 hx4_10 hx27_10
    (by rw [hd10d]; exact hld 11 (by decide)) (halK 11 (by decide)) ?_
  intro d11 u3 c11 hd11m _ hc11e hu3_11 hc11_11 hn5_11 hp11
  rw [u32_not_toNat] at hc11e
  refine step_red4_col (pcLw := 0x470) (pcAlu := 0x472) (pcEnd := 0x498) (off := 48)
    (rA := .x11) (rC := .x26) (rNot := .x11) (vA := q6) (vC := q4) (vNot := q6)
    (by decide) (by decide) rfl rfl (by decide)
    (by rw [hp11 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hsp10)
    hc11_11 hn5_11
    (by rw [hp11 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx11_10)
    (by rw [hp11 .x26 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx26_10)
    (by rw [hp11 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx11_10)
    (by rw [hd11m, hd10d]; exact hld 12 (by decide)) (halK 12 (by decide)) ?_
  intro d12 u4 c12 hd12m _ hc12e hu4_12 hc12_12 hn6_12 hp12
  rw [u32_not_toNat] at hc12e
  refine step_red4_col (pcLw := 0x498) (pcAlu := 0x49a) (pcEnd := 0x4c0) (off := 52)
    (rA := .x12) (rC := .x27) (rNot := .x12) (vA := q7) (vC := q5) (vNot := q7)
    (by decide) (by decide) rfl rfl (by decide)
    (by rw [hp12 .x2 (by decide) (by decide) (by decide) (by decide) (by decide),
            hp11 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hsp10)
    hc12_12 hn6_12
    (by rw [hp12 .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
            hp11 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx12_10)
    (by rw [hp12 .x27 (by decide) (by decide) (by decide) (by decide) (by decide),
            hp11 .x27 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx27_10)
    (by rw [hp12 .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
            hp11 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx12_10)
    (by rw [hd12m, hd11m, hd10d]; exact hld 13 (by decide)) (halK 13 (by decide)) ?_
  intro d13 u5 c13 hd13m _ hc13e hu5_13 hc13_13 hn7_13 hp13
  rw [u32_not_toNat] at hc13e
  have hsp13 : d13.regs.get .x2 = sp80 := by
    rw [hp13 .x2 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp12 .x2 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp11 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hsp10
  have hd13d : d13.dmem = d.dmem := by rw [hd13m, hd12m, hd11m, hd10d]
  have hx11_13 : d13.regs.get .x11 = q6 := by
    rw [hp13 .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp12 .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp11 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx11_10
  have hx12_13 : d13.regs.get .x12 = q7 := by
    rw [hp13 .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp12 .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp11 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx12_10
  have ht15_13 : d13.regs.get .x7 = t15 := by
    rw [hp13 .x7 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp12 .x7 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp11 .x7 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact ht15_10
  have hu0_13 : d13.regs.get .x8 = u0 := by
    rw [hp13 .x8 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp12 .x8 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp11 .x8 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hu0_10
  have hu1_13 : d13.regs.get .x9 = u1 := by
    rw [hp13 .x9 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp12 .x9 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp11 .x9 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hu1_10
  have hu2_13 : d13.regs.get .x3 = u2 := by
    rw [hp13 .x3 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp12 .x3 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp11 .x3 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hu2_10
  have hu3_13 : d13.regs.get .x4 = u3 := by
    rw [hp13 .x4 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp12 .x4 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hu3_11
  have hu4_13 : d13.regs.get .x26 = u4 := by
    rw [hp13 .x26 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hu4_12
  refine step_red_l14 hsp13 hc13_13 hn7_13 hx11_13 (by rw [hd13d]; exact hld 14 (by decide))
    (halK 14 (by decide)) ?_
  intro d14 u6 c14 hd14m hc14e hu6_14 hc14_14 hp14
  have hd14d : d14.dmem = d.dmem := by rw [hd14m, hd13d]
  have hsp14 : d14.regs.get .x2 = sp80 := by
    rw [hp14 .x2 (by decide) (by decide) (by decide) (by decide)]; exact hsp13
  have ht15_14 : d14.regs.get .x7 = t15 := by
    rw [hp14 .x7 (by decide) (by decide) (by decide) (by decide)]; exact ht15_13
  have hx12_14 : d14.regs.get .x12 = q7 := by
    rw [hp14 .x12 (by decide) (by decide) (by decide) (by decide)]; exact hx12_13
  have hu0_14 : d14.regs.get .x8 = u0 := by
    rw [hp14 .x8 (by decide) (by decide) (by decide) (by decide)]; exact hu0_13
  have hu1_14 : d14.regs.get .x9 = u1 := by
    rw [hp14 .x9 (by decide) (by decide) (by decide) (by decide)]; exact hu1_13
  have hu2_14 : d14.regs.get .x3 = u2 := by
    rw [hp14 .x3 (by decide) (by decide) (by decide) (by decide)]; exact hu2_13
  have hu3_14 : d14.regs.get .x4 = u3 := by
    rw [hp14 .x4 (by decide) (by decide) (by decide) (by decide)]; exact hu3_13
  have hu4_14 : d14.regs.get .x26 = u4 := by
    rw [hp14 .x26 (by decide) (by decide) (by decide) (by decide)]; exact hu4_13
  have hu5_14 : d14.regs.get .x27 = u5 := by
    rw [hp14 .x27 (by decide) (by decide) (by decide) (by decide)]; exact hu5_13
  refine verifyStep_aluRun (pc := 0x4dc) (n := 8) (pcEnd := 0x4f8)
    (ops := [(0x4dc, .ADD .x13 .x7 .x5), (0x4e0, .SLTU .x5 .x13 .x5),
      (0x4e4, .ADD .x12 .x12 .x13), (0x4e8, .SLTU .x14 .x12 .x13),
      (0x4ec, .SLTIU .x15 .x12 (.int64 1)), (0x4f0, .ADD .x5 .x5 .x14),
      (0x4f2, .ADDI .x12 .x12 (.int64 (-1))), (0x4f4, .SUB .x15 .x5 .x15)]) (by decide) ?_
  have ⟨h15al, h15ae⟩ := u32_add_sltu_r t15 c14
  generalize hs15a : t15 + c14 = s15a at h15al h15ae
  generalize hk15a : (if s15a.ult c14 then 1#32 else 0#32) = k15a at h15al h15ae
  have ⟨h15bl, h15be⟩ := u32_acc_add (acc := q7) (c := k15a) s15a (by omega)
  generalize hs15b : q7 + s15a = s15b at h15bl h15be
  generalize hk15b : k15a + (if s15b.ult s15a then 1#32 else 0#32) = k15b at h15bl h15be
  let b15 : BitVec 32 := if s15b.ult ((1 : Int64).toBitVec.setWidth 32) then 1#32 else 0#32
  let u7 := s15b + (-1 : Int64).toBitVec.setWidth 32
  let c15 := k15b - b15
  have h15_ge : 1 ≤ t15.toNat + q7.toNat + c14.toNat := by
    have hpos := mont_red8_l15_pos t0.isLt t1.isLt t2.isLt q3.isLt q4.isLt q5.isLt q6.isLt q7.isLt
      u0.isLt u1.isLt u2.isLt u3.isLt u4.isLt u5.isLt u6.isLt
      hc3e hc4e hc5e hc6e hc7e hc8e hc9e hc10e hc11e hc12e hc13e hc14e
    exact Nat.le_trans hpos (by rw [Nat.add_assoc]; exact Nat.le_add_left _ _)
  have hs15eq : s15b.toNat + k15b.toNat * 2 ^ 32 = t15.toNat + q7.toNat + c14.toNat := by
    have : s15b.toNat + k15b.toNat * 2 ^ 32 = q7.toNat + (s15a.toNat + k15a.toNat * 2 ^ 32) := by
      rw [h15be, Nat.add_assoc]
    rw [this, h15ae, Nat.add_left_comm, Nat.add_assoc]
  have hc15e : u7.toNat + c15.toNat * 2 ^ 32 + 1 = t15.toNat + q7.toNat + c14.toNat :=
    step_red_l15_sub h15_ge hs15eq
  have hColNat : A * B +
      evalWords32 [t0, t1, t2, q3, q4, q5, q6, q7] * p256 =
      (evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] + c15.toNat * 2 ^ 256) * 2 ^ 256 := by
    have hI := mont_red8_column_algebra_int (2 ^ 32 : Int) t0.toNat t1.toNat t2.toNat t3.toNat
      t4.toNat t5.toNat t6.toNat t7.toNat t8.toNat t9.toNat t10.toNat t11.toNat t12.toNat
      t13.toNat t14.toNat t15.toNat q3.toNat q4.toNat q5.toNat q6.toNat q7.toNat
      u0.toNat u1.toNat u2.toNat u3.toNat u4.toNat u5.toNat u6.toNat u7.toNat
      c3.toNat c4.toNat c5.toNat c6.toNat c7.toNat c8.toNat c9.toNat c10.toNat c11.toNat
      c12.toNat c13.toNat c14.toNat c15.toNat
      (by exact_mod_cast hc3e) (by exact_mod_cast hc4e) (by exact_mod_cast hc5e)
      (by exact_mod_cast hc6e) (cast_sub0_5 t0.isLt hc7e) (cast_sub1_6 t1.isLt hc8e)
      (cast_sub1_6 t2.isLt hc9e) (cast_sub1_6 q3.isLt hc10e) (cast_sub1_5 q4.isLt hc11e)
      (cast_sub1_5 q5.isLt hc12e) (cast_sub1_5 q6.isLt hc13e) (cast_sub1_4 q7.isLt hc14e)
      (by exact_mod_cast hc15e)
    dsimp only at hI
    rw [p256_int_pow_eq] at hI
    simp only [int_pow32_eq, show 32 * 2 = 64 by decide,
      show 32 * 3 = 96 by decide, show 32 * 4 = 128 by decide, show 32 * 5 = 160 by decide,
      show 32 * 6 = 192 by decide, show 32 * 7 = 224 by decide, show 32 * 8 = 256 by decide,
      show 32 * 9 = 288 by decide, show 32 * 10 = 320 by decide, show 32 * 11 = 352 by decide,
      show 32 * 12 = 384 by decide, show 32 * 13 = 416 by decide, show 32 * 14 = 448 by decide,
      show 32 * 15 = 480 by decide] at hI
    have hT_eq : evalWords32 [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14,
      t15] =
        t0.toNat + t1.toNat * 2 ^ 32 + t2.toNat * 2 ^ 64 + t3.toNat * 2 ^ 96 +
        t4.toNat * 2 ^ 128 + t5.toNat * 2 ^ 160 + t6.toNat * 2 ^ 192 + t7.toNat * 2 ^ 224 +
        t8.toNat * 2 ^ 256 + t9.toNat * 2 ^ 288 + t10.toNat * 2 ^ 320 + t11.toNat * 2 ^ 352 +
        t12.toNat * 2 ^ 384 + t13.toNat * 2 ^ 416 + t14.toNat * 2 ^ 448 + t15.toNat * 2 ^ 480 := by
      have hsp : [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15] =
          [t0, t1, t2, t3, t4, t5, t6, t7] ++ [t8, t9, t10, t11, t12, t13, t14, t15] := rfl
      rw [hsp, evalWords32_append, evalWords32_8, evalWords32_8]
      have hlen8 : ([t0, t1, t2, t3, t4, t5, t6, t7] : List (BitVec 32)).length = 8 := rfl
      rw [hlen8, show 32 * 8 = 256 by decide]
      have hmul : ∀ x a b : Nat, 2 ^ a * (x * 2 ^ b) = x * 2 ^ (a + b) := fun x a b => by
        rw [Nat.pow_add, Nat.mul_left_comm]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
        hmul, hmul, hmul, hmul, hmul, hmul, hmul, Nat.mul_comm (2 ^ 256) t8.toNat,
        show 256 + 32 = 288 by decide, show 256 + 64 = 320 by decide,
        show 256 + 96 = 352 by decide, show 256 + 128 = 384 by decide,
        show 256 + 160 = 416 by decide, show 256 + 192 = 448 by decide,
        show 256 + 224 = 480 by decide]
      simp only [Nat.add_assoc]
    rw [← hAB, hT_eq, evalWords32_8, evalWords32_8]
    exact_mod_cast hI
  have ⟨hc15Le, hfoldFit, hfoldMod⟩ := montRed8Lazy_fold_spec hA hB
    (evalWords32_8_lt (ws := [t0, t1, t2, q3, q4, q5, q6, q7]) rfl)
    (evalWords32_8_lt (ws := [u0, u1, u2, u3, u4, u5, u6, u7]) rfl) hColNat
  refine verifyStep_lw (pc := 0x4f8) (sz := 4) (rd := .x1) (rs1 := .x2) (off := 64)
    (v := BitVec.ofNat 32 retPc) (by decide)
    (by vreg_norm; rw [hsp14, hd14d]
        have h := hld 16 (by decide)
        have hidx : stkAll[16]'(by omega) = BitVec.ofNat 32 retPc := by simp [stkAll, hstkRa]
        rwa [hidx] at h)
    (by vreg_norm; rw [hsp14]; exact halK 16 (by decide)) ?_
  refine verifyStep_lw (pc := 0x4fc) (sz := 2) (rd := .x10) (rs1 := .x2) (off := 68)
    (v := dst) (by decide)
    (by vreg_norm; rw [hsp14, hd14d]
        have h := hld 17 (by decide)
        have hidx : stkAll[17]'(by omega) = dst := by simp [stkAll, hstkDst]
        rwa [hidx] at h)
    (by vreg_norm; rw [hsp14]; exact halK 17 (by decide)) ?_
  refine verifyStep_alu (pc := 0x4fe) (sz := 2) (op := .ADDI .x2 .x2 (.int64 80)) (by decide) rfl ?_
  refine verifyStep_jal (pc := 0x500) (sz := 4) (tgt := 0x008) (rd := .x0) (off := -1272)
    (by decide) (by decide) (by decide) (by decide) ?_
  have hmemDst : d14.dmem =⋆ WordsAt dst dstOld ⋆ (WordsAt sp80 stkAll ⋆ R) := by
    have hre : WordsAt sp80 stkAll ⋆ (WordsAt dst dstOld ⋆ R) =
        WordsAt dst dstOld ⋆ (WordsAt sp80 stkAll ⋆ R) := Std.ExtHashMap.sep_comm_l ..
    rw [hd14d]; exact hre ▸ hmem
  refine lazy_fold_add_spec hdLen hc15Le hfoldFit hretEven hretLt hdAl hdFit hF
    (by vreg_norm) (by vreg_norm)
    (by vreg_norm; rw [ht15_14, hc14_14, hx12_14, hs15a, hk15a, hs15b, hk15b])
    (by vreg_norm; exact hu0_14) (by vreg_norm; exact hu1_14) (by vreg_norm; exact hu2_14)
    (by vreg_norm; exact hu3_14) (by vreg_norm; exact hu4_14) (by vreg_norm; exact hu5_14)
    (by vreg_norm; exact hu6_14)
    (by vreg_norm; rw [ht15_14, hc14_14, hx12_14, hs15a, hs15b])
    hmemDst (hd14d.symm ▸ hFd) ?_
  intro d' out hoLen houtEq hsp' ha0' hmem' hF'
  have hmemRe : d'.dmem =⋆ WordsAt sp80 stkAll ⋆ (WordsAt dst out ⋆ R) := by
    have hre : WordsAt dst out ⋆ (WordsAt sp80 stkAll ⋆ R) =
        WordsAt sp80 stkAll ⋆ (WordsAt dst out ⋆ R) := Std.ExtHashMap.sep_comm_l ..
    exact hre ▸ hmem'
  have hsp80Eq : d'.regs.get .x2 = sp80 + 80#32 := by
    rw [hsp']; vreg_norm; rw [hsp14, show (80 : Int64).toBitVec.setWidth 32 = 80#32 by decide]
  exact hpost d' out hoLen (by rw [houtEq, hfoldMod]) hsp80Eq ha0' hmemRe hF'

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio
