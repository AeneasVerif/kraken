/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.SubrFeMulRedExec
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# P-256 Montgomery Multiplier 4×8-Limb Shared Pass (`.Le14_sh_pass`, `0x258..0x460`)

Exact 270-step `XyzzExec` proof for `.Le14_sh_pass` (`0x258..0x460`), computing
`S[0..11] = W[0..7] + A[0..3] * B[0..7]` with `A[0..3]` in stack, `B[0..7]` in `MemSrc`
(stack or `.rodata`), `W[0..7]` in FIFO0 (`x16`),
  and preserving `x27 = w8_prev` and `a2 = B.baseAddr`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Pure Arithmetic for Peeled `j = 0` + 7×`cios4Step` -/

/-- Pure 4×1 peeled `j = 0` step (no incoming accumulator `(w0..w3)`). -/
noncomputable def cios4J0Step (a0 a1 a2 a3 b w0 : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let lo0 := a0 * b
  let hi0 := BitVec.extractLsb' 32 32 (a0.zeroExtend 64 * b.zeroExtend 64)
  let s0 := lo0 + w0
  let c0a := if BitVec.ult s0 lo0 then 1#32 else 0#32
  let c0 := hi0 + c0a
  let lo1 := a1 * b
  let hi1 := BitVec.extractLsb' 32 32 (a1.zeroExtend 64 * b.zeroExtend 64)
  let t1 := lo1 + c0
  let c1a := if BitVec.ult t1 c0 then 1#32 else 0#32
  let c1 := hi1 + c1a
  let lo2 := a2 * b
  let hi2 := BitVec.extractLsb' 32 32 (a2.zeroExtend 64 * b.zeroExtend 64)
  let t2 := lo2 + c1
  let c2a := if BitVec.ult t2 c1 then 1#32 else 0#32
  let c2 := hi2 + c2a
  let lo3 := a3 * b
  let hi3 := BitVec.extractLsb' 32 32 (a3.zeroExtend 64 * b.zeroExtend 64)
  let x26 := lo3 + c2
  let c3a := if BitVec.ult x26 c2 then 1#32 else 0#32
  let t0 := hi3 + c3a
  (s0, t1, t2, x26, t0)

private theorem mulAdd1_spec (a b c : BitVec 32) :
    let lo := a * b
    let hi := BitVec.extractLsb' 32 32 (a.zeroExtend 64 * b.zeroExtend 64)
    let t := lo + c
    let k := if BitVec.ult t c then 1#32 else 0#32
    t.toNat + 2 ^ 32 * (hi + k).toNat = a.toNat * b.toNat + c.toNat := by
  have hm := mul32_spec a b
  have ha := adc32_spec (a * b) c
  have h1 := a.isLt; have h2 := b.isLt; have h3 := c.isLt
  have htot : a.toNat * b.toNat + c.toNat < 2 ^ 64 := by
    have hprod : a.toNat * b.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hk := ha.1
  have hsum : (BitVec.extractLsb' 32 32 (a.zeroExtend 64 * b.zeroExtend 64) +
      (if BitVec.ult (a * b + c) c then 1#32 else 0#32)).toNat =
      (BitVec.extractLsb' 32 32 (a.zeroExtend 64 * b.zeroExtend 64)).toNat +
      (if BitVec.ult (a * b + c) c then 1#32 else 0#32).toNat := by
    simp only [BitVec.toNat_add]
    omega
  dsimp only
  rw [hsum]
  omega

theorem cios4J0Step_spec {a0 a1 a2 a3 b w0 s0 t1 t2 x26 t0 : BitVec 32}
    (heq : cios4J0Step a0 a1 a2 a3 b w0 = (s0, t1, t2, x26, t0)) :
    s0.toNat + 2 ^ 32 * t1.toNat + 2 ^ 64 * t2.toNat + 2 ^ 96 * x26.toNat + 2 ^ 128 * t0.toNat =
      w0.toNat +
        (a0.toNat + 2 ^ 32 * a1.toNat + 2 ^ 64 * a2.toNat + 2 ^ 96 * a3.toNat) * b.toNat := by
  unfold cios4J0Step at heq
  rcases Prod.mk.inj heq with ⟨rfl, h1⟩
  rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
  rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
  rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
  have h0 := mulAdd1_spec a0 b w0
  have hca : (if BitVec.ult (a0 * b + w0) (a0 * b) then 1#32 else 0#32) =
      (if BitVec.ult (a0 * b + w0) w0 then 1#32 else 0#32) := by
    apply BitVec.eq_of_toNat_eq
    have ha := adc32_spec (a0 * b) w0
    have hb := adc32_spec w0 (a0 * b)
    rw [BitVec.add_comm w0 (a0 * b)] at hb
    omega
  rw [hca]
  let c0 := BitVec.extractLsb' 32 32 (a0.zeroExtend 64 * b.zeroExtend 64) +
    if BitVec.ult (a0 * b + w0) w0 then 1#32 else 0#32
  let c1 := BitVec.extractLsb' 32 32 (a1.zeroExtend 64 * b.zeroExtend 64) +
    if BitVec.ult (a1 * b + c0) c0 then 1#32 else 0#32
  let c2 := BitVec.extractLsb' 32 32 (a2.zeroExtend 64 * b.zeroExtend 64) +
    if BitVec.ult (a2 * b + c1) c1 then 1#32 else 0#32
  have h1s := mulAdd1_spec a1 b c0
  have h2s := mulAdd1_spec a2 b c1
  have h3s := mulAdd1_spec a3 b c2
  have hmul : (a0.toNat + 2 ^ 32 * a1.toNat + 2 ^ 64 * a2.toNat + 2 ^ 96 * a3.toNat) * b.toNat =
      a0.toNat * b.toNat + 2 ^ 32 * (a1.toNat * b.toNat) + 2 ^ 64 * (a2.toNat * b.toNat) +
        2 ^ 96 * (a3.toNat * b.toNat) := by
    simp only [Nat.add_mul, Nat.mul_assoc]
  rw [hmul]
  dsimp only at h0 h1s h2s h3s
  lia

/-- 8-step CIOS pass arithmetic identity over `Nat` (proved cleanly via `evalWords32` telescoping).
-/
theorem shPass_arith
    {a0 a1 a2 a3 b0 b1 b2 b3 b4 b5 b6 b7 w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32}
    {s0 s1 s2 s3 s4 s5 s6 s7 r0_1 r0_2 r0_3 r0_0
     r1_1 r1_2 r1_3 r1_0 r2_1 r2_2 r2_3 r2_0 r3_1 r3_2 r3_3 r3_0
     r4_1 r4_2 r4_3 r4_0 r5_1 r5_2 r5_3 r5_0 r6_1 r6_2 r6_3 r6_0
     s8 s9 s10 s11 : BitVec 32}
    (h0 : cios4J0Step a0 a1 a2 a3 b0 w0 = (s0, r0_1, r0_2, r0_3, r0_0))
    (h1 : cios4Step a0 a1 a2 a3 b1 w1 r0_1 r0_2 r0_3 r0_0 = (s1, r1_1, r1_2, r1_3, r1_0))
    (h2 : cios4Step a0 a1 a2 a3 b2 w2 r1_1 r1_2 r1_3 r1_0 = (s2, r2_1, r2_2, r2_3, r2_0))
    (h3 : cios4Step a0 a1 a2 a3 b3 w3 r2_1 r2_2 r2_3 r2_0 = (s3, r3_1, r3_2, r3_3, r3_0))
    (h4 : cios4Step a0 a1 a2 a3 b4 w4 r3_1 r3_2 r3_3 r3_0 = (s4, r4_1, r4_2, r4_3, r4_0))
    (h5 : cios4Step a0 a1 a2 a3 b5 w5 r4_1 r4_2 r4_3 r4_0 = (s5, r5_1, r5_2, r5_3, r5_0))
    (h6 : cios4Step a0 a1 a2 a3 b6 w6 r5_1 r5_2 r5_3 r5_0 = (s6, r6_1, r6_2, r6_3, r6_0))
    (h7 : cios4Step a0 a1 a2 a3 b7 w7 r6_1 r6_2 r6_3 r6_0 = (s7, s8, s9, s10, s11)) :
    evalWords32 [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11] =
      evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] +
        evalWords32 [a0, a1, a2, a3] * evalWords32 [b0, b1, b2, b3, b4, b5, b6, b7] := by
  have e0 := cios4J0Step_spec h0
  have e1 := cios4Step_spec h1
  have e2 := cios4Step_spec h2
  have e3 := cios4Step_spec h3
  have e4 := cios4Step_spec h4
  have e5 := cios4Step_spec h5
  have e6 := cios4Step_spec h6
  have e7 := cios4Step_spec h7
  let A := a0.toNat + 2 ^ 32 * a1.toNat + 2 ^ 64 * a2.toNat + 2 ^ 96 * a3.toNat
  have hA : evalWords32 [a0, a1, a2, a3] = A := by
    simp only [A, evalWords32, LimbGrind.evalRadix, List.map]
    lia
  let R0 := r0_1.toNat + 2 ^ 32 * r0_2.toNat + 2 ^ 64 * r0_3.toNat + 2 ^ 96 * r0_0.toNat
  let R1 := r1_1.toNat + 2 ^ 32 * r1_2.toNat + 2 ^ 64 * r1_3.toNat + 2 ^ 96 * r1_0.toNat
  let R2 := r2_1.toNat + 2 ^ 32 * r2_2.toNat + 2 ^ 64 * r2_3.toNat + 2 ^ 96 * r2_0.toNat
  let R3 := r3_1.toNat + 2 ^ 32 * r3_2.toNat + 2 ^ 64 * r3_3.toNat + 2 ^ 96 * r3_0.toNat
  let R4 := r4_1.toNat + 2 ^ 32 * r4_2.toNat + 2 ^ 64 * r4_3.toNat + 2 ^ 96 * r4_0.toNat
  let R5 := r5_1.toNat + 2 ^ 32 * r5_2.toNat + 2 ^ 64 * r5_3.toNat + 2 ^ 96 * r5_0.toNat
  let R6 := r6_1.toNat + 2 ^ 32 * r6_2.toNat + 2 ^ 64 * r6_3.toNat + 2 ^ 96 * r6_0.toNat
  let R7 := s8.toNat + 2 ^ 32 * s9.toNat + 2 ^ 64 * s10.toNat + 2 ^ 96 * s11.toNat
  have f0 : s0.toNat + 2 ^ 32 * R0 = w0.toNat + A * b0.toNat := by dsimp only [R0, A]; lia
  have f1 : s1.toNat + 2 ^ 32 * R1 = w1.toNat + R0 + A * b1.toNat := by dsimp only [R0, R1, A]; lia
  have f2 : s2.toNat + 2 ^ 32 * R2 = w2.toNat + R1 + A * b2.toNat := by dsimp only [R1, R2, A]; lia
  have f3 : s3.toNat + 2 ^ 32 * R3 = w3.toNat + R2 + A * b3.toNat := by dsimp only [R2, R3, A]; lia
  have f4 : s4.toNat + 2 ^ 32 * R4 = w4.toNat + R3 + A * b4.toNat := by dsimp only [R3, R4, A]; lia
  have f5 : s5.toNat + 2 ^ 32 * R5 = w5.toNat + R4 + A * b5.toNat := by dsimp only [R4, R5, A]; lia
  have f6 : s6.toNat + 2 ^ 32 * R6 = w6.toNat + R5 + A * b6.toNat := by dsimp only [R5, R6, A]; lia
  have f7 : s7.toNat + 2 ^ 32 * R7 = w7.toNat + R6 + A * b7.toNat := by dsimp only [R6, R7, A]; lia
  have hS : evalWords32 [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11] =
      s0.toNat + 2 ^ 32 * (s1.toNat + 2 ^ 32 * (s2.toNat + 2 ^ 32 * (s3.toNat + 2 ^ 32 *
        (s4.toNat + 2 ^ 32 * (s5.toNat + 2 ^ 32 * (s6.toNat + 2 ^ 32 * (s7.toNat +
          2 ^ 32 * R7))))))) := by
    simp only [R7, evalWords32, LimbGrind.evalRadix, List.map, Nat.mul_zero, Nat.add_zero]
    lia
  have hW : evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] =
      w0.toNat + 2 ^ 32 * (w1.toNat + 2 ^ 32 * (w2.toNat + 2 ^ 32 * (w3.toNat + 2 ^ 32 *
        (w4.toNat + 2 ^ 32 * (w5.toNat + 2 ^ 32 * (w6.toNat + 2 ^ 32 * w7.toNat)))))) := by
    simp only [evalWords32, LimbGrind.evalRadix, List.map, Nat.mul_zero, Nat.add_zero]
  have hB : evalWords32 [b0, b1, b2, b3, b4, b5, b6, b7] =
      b0.toNat + 2 ^ 32 * (b1.toNat + 2 ^ 32 * (b2.toNat + 2 ^ 32 * (b3.toNat + 2 ^ 32 *
        (b4.toNat + 2 ^ 32 * (b5.toNat + 2 ^ 32 * (b6.toNat + 2 ^ 32 * b7.toNat)))))) := by
    simp only [evalWords32, LimbGrind.evalRadix, List.map, Nat.mul_zero, Nat.add_zero]
  rw [hS, hW, hA, hB]
  clear e0 e1 e2 e3 e4 e5 e6 e7 hS hW hA hB h0 h1 h2 h3 h4 h5 h6 h7
  grind

/-! ## 2. Instruction Tables & Checks for `.Le14_sh_pass` (`0x258..0x460`) -/

noncomputable def shJ0PreSpecs : List (Nat × Instr) :=
  [ (2, ⟨.LW .x8 { base := .x11, offset := .int64 0 }⟩)
  , (2, ⟨.LW .x9 { base := .x11, offset := .int64 4 }⟩)
  , (4, ⟨.LW .x10 { base := .x12, offset := .int64 0 }⟩)
  , (4, ⟨.LW .x3 { base := .x11, offset := .int64 8 }⟩)
  , (4, ⟨.LW .x4 { base := .x11, offset := .int64 12 }⟩)
  , (4, ⟨.MUL .x13 .x8 .x10⟩)
  , (4, ⟨.MULHU .x1 .x8 .x10⟩) ]

noncomputable def shJ0Post1Specs : List (Nat × Instr) :=
  [ (2, ⟨.ADD .x1 .x1 .x15⟩)
  , (4, ⟨.MUL .x6 .x9 .x10⟩)
  , (4, ⟨.MULHU .x14 .x9 .x10⟩)
  , (4, ⟨.ADD .x6 .x6 .x1⟩)
  , (4, ⟨.SLTU .x15 .x6 .x1⟩)
  , (4, ⟨.MUL .x7 .x3 .x10⟩)
  , (4, ⟨.MULHU .x1 .x3 .x10⟩)
  , (2, ⟨.ADD .x14 .x14 .x15⟩) ]

noncomputable def shJ0Post2Specs : List (Nat × Instr) :=
  [ (2, ⟨.ADD .x7 .x7 .x14⟩)
  , (4, ⟨.SLTU .x15 .x7 .x14⟩)
  , (4, ⟨.MUL .x26 .x4 .x10⟩)
  , (4, ⟨.MULHU .x5 .x4 .x10⟩)
  , (2, ⟨.ADD .x1 .x1 .x15⟩)
  , (2, ⟨.ADD .x26 .x26 .x1⟩)
  , (4, ⟨.SLTU .x15 .x26 .x1⟩)
  , (2, ⟨.ADD .x5 .x5 .x15⟩)
  , (2, ⟨.LW .x10 { base := .x12, offset := .int64 4 }⟩)
  , (4, ⟨.ADDI .x11 .x0 (.int64 2)⟩) ]

theorem shPass_checks_1 :
    checkHalfSpecs 0x258 shJ0PreSpecs = true ∧
    checkBioIoOp 0x270 4 (.ADD .x14 .x13 .x16) = true ∧
    checkHalfSpecs 0x274 [(4, ⟨.SLTU .x15 .x14 .x13⟩)] = true ∧
    checkBioIoOp 0x278 2 (.ADD .x16 .x0 .x14) = true ∧
    checkHalfSpecs 0x27a (shJ0Post1Specs ++ shJ0Post2Specs) = true ∧
    checkHalfSpecs 0x31a [(2, ⟨.LW .x10 { base := .x12, offset := .int64 8 }⟩)] = true ∧
    checkHalfSpecs 0x382 [(2, ⟨.LW .x10 { base := .x12, offset := .int64 12 }⟩)] = true ∧
    checkHalfSpecs 0x3e8 [(2, ⟨.ADDI .x11 .x11 (.int64 (-1))⟩)] = true ∧
    checkHalfSpecs 0x3ea [(2, ⟨.BEQ .x11 .x0 (.int64 114)⟩)] = true ∧
    checkHalfSpecs 0x3ec [(2, ⟨.LW .x10 { base := .x12, offset := .int64 16 }⟩),
      (2, ⟨.ADDI .x12 .x12 (.int64 16)⟩)] = true ∧
    checkHalfSpecs 0x456 [(2, ⟨.LW .x10 { base := .x12, offset := .int64 4 }⟩)] = true ∧
    checkHalfSpecs 0x458 [(4, ⟨.JAL .x0 (.int64 (-420))⟩)] = true ∧
    checkHalfSpecs 0x45c [(4, ⟨.ADDI .x12 .x12 (.int64 (-16))⟩)] = true := by
  decide +kernel

theorem shPass_checks_steps :
    (checkHalfSpecs 0x2b4 [(4, ⟨.MUL .x13 .x8 .x10⟩), (4, ⟨.MULHU .x1 .x8 .x10⟩)] = true ∧
     checkBioIoOp 0x2bc 4 (.ADD .x14 .x13 .x16) = true ∧
     checkHalfSpecs 0x2c0 [(4, ⟨.SLTU .x15 .x14 .x13⟩), (2, ⟨.ADD .x14 .x14 .x6⟩)] = true ∧
     checkBioIoOp 0x2c6 2 (.ADD .x16 .x0 .x14) = true ∧
     checkHalfSpecs 0x2c8 (e14P2TailSpecs .x6 .x7 .x26 .x5 4) = true) ∧
    (checkHalfSpecs 0x31c [(4, ⟨.MUL .x13 .x8 .x10⟩), (4, ⟨.MULHU .x1 .x8 .x10⟩)] = true ∧
     checkBioIoOp 0x324 4 (.ADD .x14 .x13 .x16) = true ∧
     checkHalfSpecs 0x328 [(4, ⟨.SLTU .x15 .x14 .x13⟩), (2, ⟨.ADD .x14 .x14 .x7⟩)] = true ∧
     checkBioIoOp 0x32e 2 (.ADD .x16 .x0 .x14) = true ∧
     checkHalfSpecs 0x330 (e14P2TailSpecs .x7 .x26 .x5 .x6 4) = true) ∧
    (checkHalfSpecs 0x384 [(4, ⟨.MUL .x13 .x8 .x10⟩), (4, ⟨.MULHU .x1 .x8 .x10⟩)] = true ∧
     checkBioIoOp 0x38c 4 (.ADD .x14 .x13 .x16) = true ∧
     checkHalfSpecs 0x390 [(4, ⟨.SLTU .x15 .x14 .x13⟩), (2, ⟨.ADD .x14 .x14 .x26⟩)] = true ∧
     checkBioIoOp 0x396 2 (.ADD .x16 .x0 .x14) = true ∧
     checkHalfSpecs 0x398 (e14P2TailSpecs .x26 .x5 .x6 .x7 2) = true) ∧
    (checkHalfSpecs 0x3f0 [(4, ⟨.MUL .x13 .x8 .x10⟩), (4, ⟨.MULHU .x1 .x8 .x10⟩)] = true ∧
     checkBioIoOp 0x3f8 4 (.ADD .x14 .x13 .x16) = true ∧
     checkHalfSpecs 0x3fc [(4, ⟨.SLTU .x15 .x14 .x13⟩), (2, ⟨.ADD .x14 .x14 .x5⟩)] = true ∧
     checkBioIoOp 0x402 2 (.ADD .x16 .x0 .x14) = true ∧
     checkHalfSpecs 0x404 (e14P2TailSpecs .x5 .x6 .x7 .x26 4) = true) := by
  decide +kernel

private theorem shPass_pure_pcs :
    checkPcsValidPureFast (blockPcs 0x258 shJ0PreSpecs) = true ∧
    checkPcsValidPureFast [0x274] = true ∧
    checkPcsValidPureFast (blockPcs 0x27a (shJ0Post1Specs ++ shJ0Post2Specs)) = true ∧
    checkPcsValidPureFast [0x2b4, 0x2b8] = true ∧
    checkPcsValidPureFast [0x2c0, 0x2c4] = true ∧
    checkPcsValidPureFast (blockPcs 0x2c8 (e14P2TailSpecs .x6 .x7 .x26 .x5 4)) = true ∧
    checkPcsValidPureFast [0x31a] = true ∧
    checkPcsValidPureFast [0x31c, 0x320] = true ∧
    checkPcsValidPureFast [0x328, 0x32c] = true ∧
    checkPcsValidPureFast (blockPcs 0x330 (e14P2TailSpecs .x7 .x26 .x5 .x6 4)) = true ∧
    checkPcsValidPureFast [0x382] = true ∧
    checkPcsValidPureFast [0x384, 0x388] = true ∧
    checkPcsValidPureFast [0x390, 0x394] = true ∧
    checkPcsValidPureFast (blockPcs 0x398 (e14P2TailSpecs .x26 .x5 .x6 .x7 2)) = true ∧
    checkPcsValidPureFast [0x3e8] = true ∧
    checkPcsValidPureFast [0x3ea] = true ∧
    checkPcsValidPureFast [0x3ec, 0x3ee] = true ∧
    checkPcsValidPureFast [0x3f0, 0x3f4] = true ∧
    checkPcsValidPureFast [0x3fc, 0x400] = true ∧
    checkPcsValidPureFast (blockPcs 0x404 (e14P2TailSpecs .x5 .x6 .x7 .x26 4)) = true ∧
    checkPcsValidPureFast [0x456] = true ∧
    checkPcsValidPureFast [0x458] = true ∧
    checkPcsValidPureFast [0x45c] = true := by
  decide +kernel

/-- Exact secret-independent PC trace of `.Le14_sh_pass` (`0x258..0x460`, 272 steps). -/
noncomputable def shPassPcs : List (BitVec 32) :=
  (blockPcs 0x258 shJ0PreSpecs).map (BitVec.ofNat 32) ++ [0x270#32, 0x274#32, 0x278#32] ++
  (blockPcs 0x27a (shJ0Post1Specs ++ shJ0Post2Specs)).map (BitVec.ofNat 32) ++
  e14P2StepPcs 0x2b4 .x6 .x7 .x26 .x5 4 ++ [0x31a#32] ++
  e14P2StepPcs 0x31c .x7 .x26 .x5 .x6 4 ++ [0x382#32] ++
  e14P2StepPcs 0x384 .x26 .x5 .x6 .x7 2 ++ [0x3e8#32, 0x3ea#32, 0x3ec#32, 0x3ee#32] ++
  e14P2StepPcs 0x3f0 .x5 .x6 .x7 .x26 4 ++ [0x456#32, 0x458#32] ++
  e14P2StepPcs 0x2b4 .x6 .x7 .x26 .x5 4 ++ [0x31a#32] ++
  e14P2StepPcs 0x31c .x7 .x26 .x5 .x6 4 ++ [0x382#32] ++
  e14P2StepPcs 0x384 .x26 .x5 .x6 .x7 2 ++ [0x3e8#32, 0x3ea#32, 0x45c#32]

theorem shPassPcs_length : shPassPcs.length = 272 := by
  unfold shPassPcs
  simp only [List.length_append, List.length_map, blockPcs_length, e14P2StepPcs_length,
    List.length_cons, List.length_nil]
  decide

/-! ## 3. Helper for `LW a0, off(a2)` When `a2 = s2.baseAddr` or `s2.baseAddr + 16` -/

private theorem execPureOp_lw_memSrc_shift {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {pc sz : Nat} {s : MemSrc} {i : Fin 8} {shift : Nat} {off : Int64}
    (hbase : regs.get .x12 = s.baseAddr + BitVec.ofNat 32 (4 * shift))
    (hoff : BitVec.ofNat 32 (4 * shift) + off.toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * i.val)) :
    execPureOp regs st pc sz (.LW .x10 { base := .x12, offset := .int64 off }) =
      some (regs.set .x10 (s.word st i), st,
        [.fetch (BitVec.ofNat 32 pc) sz,
         .load (s.baseAddr + BitVec.ofNat 32 (4 * i.val)) .W32]) := by
  have haddr : regs.get .x12 + off.toBitVec.setWidth 32 = s.baseAddr +
    BitVec.ofNat 32 (4 * i.val) := by
    rw [hbase, BitVec.add_assoc, hoff]
  cases s with
  | stack ptr hptr =>
    have hb : 0x0efc ≤ (0x0efc#32 + BitVec.ofNat 32 (4 * ptr) + BitVec.ofNat 32 (4 * i.val)).toNat ∧
        (0x0efc#32 + BitVec.ofNat 32 (4 * ptr) + BitVec.ofNat 32 (4 * i.val)).toNat < 0x1000 ∧
        (0x0efc#32 + BitVec.ofNat 32 (4 * ptr) + BitVec.ofNat 32 (4 * i.val)).toNat % 4 = 0 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hi : ((0x0efc#32 + BitVec.ofNat 32 (4 * ptr) +
      BitVec.ofNat 32 (4 * i.val)).toNat - 0x0efc) / 4 =
        ptr + i.val := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    simp only [execPureOp, haddr, MemSrc.baseAddr, MemSrc.word, hb, and_self, ↓reduceDIte, hi]
    rfl
  | rodata ridx hridx =>
    have hns : ¬ (0x0efc ≤ (0x0adc#32 + BitVec.ofNat 32 (4 * ridx) +
      BitVec.ofNat 32 (4 * i.val)).toNat) := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hb : 0x0adc ≤ (0x0adc#32 + BitVec.ofNat 32 (4 * ridx) +
      BitVec.ofNat 32 (4 * i.val)).toNat ∧
        (0x0adc#32 + BitVec.ofNat 32 (4 * ridx) + BitVec.ofNat 32 (4 * i.val)).toNat < 0x0efc ∧
        (0x0adc#32 + BitVec.ofNat 32 (4 * ridx) + BitVec.ofNat 32 (4 * i.val)).toNat % 4 = 0 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hi : ((0x0adc#32 + BitVec.ofNat 32 (4 * ridx) +
      BitVec.ofNat 32 (4 * i.val)).toNat - 0x0adc) / 4 =
        ridx + i.val := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    simp only [execPureOp, haddr, MemSrc.baseAddr, MemSrc.word, hns, false_and, ↓reduceDIte,
      hb, and_self, hi]
    rfl

private theorem xyzz_lw_a0_memSrc {c : BioCoreState} {sh : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {pc : Nat} {s : MemSrc} {i : Fin 8} {shift : Nat} {off : Int64}
    (hrel : XyzzRel c sh regs st pc) (hpcEv : pc % 2 = 0) (hfit : pc + 2 < 2780)
    (hchk : checkHalfSpecs pc [(2, ⟨.LW .x10 { base := .x12, offset := .int64 off }⟩)] = true)
    (hpure : checkPcsValidPureFast [pc] = true)
    (hbase : regs.get .x12 = s.baseAddr + BitVec.ofNat 32 (4 * shift))
    (hoff : BitVec.ofNat 32 (4 * shift) + off.toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * i.val)) :
    ∃ c' sh',
      (∀ clk : BitVec 30, XyzzExec c sh [clk] c' sh' [] [BitVec.ofNat 32 pc]) ∧
      XyzzRel c' sh' (regs.set .x10 (s.word st i)) st (pc + 2) ∧
      sh'.fifos = sh.fifos := by
  have hex : execPureBlock regs st pc [(2, ⟨.LW .x10 { base := .x12, offset := .int64 off }⟩)] =
      some (regs.set .x10 (s.word st i), st,
        [.fetch (BitVec.ofNat 32 pc) 2, .load (s.baseAddr + BitVec.ofNat 32 (4 * i.val)) .W32]) :=
          by
    simp only [execPureBlock, execPureOp_lw_memSrc_shift hbase hoff, List.append_nil]
  obtain ⟨c', sh', hEx, hrel', hfif'⟩ := xyzz_exec_pureBlock (pcEnd := pc + 2) hrel hpcEv
    (by simp [instrsBytes]) hfit (by omega) hchk hpure hex
  exact ⟨c', sh', fun clk => hEx [clk] rfl, hrel', hfif'⟩

/-! ## 4. Stage A: Peeled `j = 0` (`0x258..0x2b4`, 28 Steps) -/

private theorem shPass_j0_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {aOff : Nat} {s2 : MemSrc} {w0 : BitVec 32} {f0Rest : List (BitVec 32)}
    (haOff : aOff + 4 ≤ 65)
    (hrel : XyzzRel c₀ sh₀ regs st 0x258)
    (ha1 : regs.get .x11 = 0x0efc#32 + BitVec.ofNat 32 (4 * aOff))
    (ha2 : regs.get .x12 = s2.baseAddr)
    (hf0 : (sh₀.fifos.get 0).entries = w0 :: f0Rest)
    (hf0Len : f0Rest.length < bioFifoDepth) :
    let a0 := st ⟨aOff + 0, by omega⟩
    let a1 := st ⟨aOff + 1, by omega⟩
    let a2 := st ⟨aOff + 2, by omega⟩
    let a3 := st ⟨aOff + 3, by omega⟩
    let (s0, t1, t2, x26, t0) := cios4J0Step a0 a1 a2 a3 (s2.word st ⟨0, by decide⟩) w0
    ∃ c₁ sh₁ r₁,
      (∀ clks : List (BitVec 30), clks.length = 28 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ [.fifoPop 0 w0, .fifoPush 0 s0]
          ((blockPcs 0x258 shJ0PreSpecs).map (BitVec.ofNat 32) ++ [0x270#32, 0x274#32, 0x278#32] ++
           (blockPcs 0x27a (shJ0Post1Specs ++ shJ0Post2Specs)).map (BitVec.ofNat 32))) ∧
      XyzzRel c₁ sh₁ r₁ st 0x2b4 ∧
      r₁.get .x8 = a0 ∧ r₁.get .x9 = a1 ∧ r₁.get .x3 = a2 ∧ r₁.get .x4 = a3 ∧
      r₁.get .x6 = t1 ∧ r₁.get .x7 = t2 ∧ r₁.get .x26 = x26 ∧ r₁.get .x5 = t0 ∧
      r₁.get .x10 = s2.word st ⟨1, by decide⟩ ∧ r₁.get .x11 = 2#32 ∧ r₁.get .x12 = s2.baseAddr ∧
      (∀ r : Reg, r = .x2 ∨ r = .x27 → r₁.get r = regs.get r) ∧
      (sh₁.fifos.get 0).entries = f0Rest ++ [s0] ∧
      (∀ fid : FifoId, fid ≠ 0 → sh₁.fifos.get fid = sh₀.fifos.get fid) := by
  have hc := shPass_checks_1
  have hp := shPass_pure_pcs
  obtain ⟨a0, ha0w⟩ : ∃ v, st ⟨aOff + 0, by omega⟩ = v := ⟨_, rfl⟩
  obtain ⟨a1, ha1w⟩ : ∃ v, st ⟨aOff + 1, by omega⟩ = v := ⟨_, rfl⟩
  obtain ⟨a2, ha2w⟩ : ∃ v, st ⟨aOff + 2, by omega⟩ = v := ⟨_, rfl⟩
  obtain ⟨a3, ha3w⟩ : ∃ v, st ⟨aOff + 3, by omega⟩ = v := ⟨_, rfl⟩
  obtain ⟨b0, hb0w⟩ : ∃ v, s2.word st ⟨0, by decide⟩ = v := ⟨_, rfl⟩
  obtain ⟨b1, hb1w⟩ : ∃ v, s2.word st ⟨1, by decide⟩ = v := ⟨_, rfl⟩
  obtain ⟨lo0, hlo0⟩ : ∃ v, a0 * b0 = v := ⟨_, rfl⟩
  obtain ⟨hi0, hhi0⟩ : ∃ v, BitVec.extractLsb' 32 32 (a0.zeroExtend 64 * b0.zeroExtend 64) = v :=
    ⟨_, rfl⟩
  obtain ⟨s0, hs0⟩ : ∃ v, lo0 + w0 = v := ⟨_, rfl⟩
  obtain ⟨c0a, hc0a⟩ : ∃ v, (if BitVec.ult s0 lo0 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ v, hi0 + c0a = v := ⟨_, rfl⟩
  obtain ⟨lo1, hlo1⟩ : ∃ v, a1 * b0 = v := ⟨_, rfl⟩
  obtain ⟨hi1, hhi1⟩ : ∃ v, BitVec.extractLsb' 32 32 (a1.zeroExtend 64 * b0.zeroExtend 64) = v :=
    ⟨_, rfl⟩
  obtain ⟨t1, ht1⟩ : ∃ v, lo1 + c0 = v := ⟨_, rfl⟩
  obtain ⟨c1a, hc1a⟩ : ∃ v, (if BitVec.ult t1 c0 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ v, hi1 + c1a = v := ⟨_, rfl⟩
  obtain ⟨lo2, hlo2⟩ : ∃ v, a2 * b0 = v := ⟨_, rfl⟩
  obtain ⟨hi2, hhi2⟩ : ∃ v, BitVec.extractLsb' 32 32 (a2.zeroExtend 64 * b0.zeroExtend 64) = v :=
    ⟨_, rfl⟩
  obtain ⟨t2, ht2⟩ : ∃ v, lo2 + c1 = v := ⟨_, rfl⟩
  obtain ⟨c2a, hc2a⟩ : ∃ v, (if BitVec.ult t2 c1 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ v, hi2 + c2a = v := ⟨_, rfl⟩
  obtain ⟨lo3, hlo3⟩ : ∃ v, a3 * b0 = v := ⟨_, rfl⟩
  obtain ⟨hi3, hhi3⟩ : ∃ v, BitVec.extractLsb' 32 32 (a3.zeroExtend 64 * b0.zeroExtend 64) = v :=
    ⟨_, rfl⟩
  obtain ⟨x26, hx26⟩ : ∃ v, lo3 + c2 = v := ⟨_, rfl⟩
  obtain ⟨c3a, hc3a⟩ : ∃ v, (if BitVec.ult x26 c2 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨t0, ht0⟩ : ∃ v, hi3 + c3a = v := ⟨_, rfl⟩
  -- Pre block `0x258..0x270` (7 instrs)
  have hexPre : ∃ rA LA, execPureBlock regs st 0x258 shJ0PreSpecs = some (rA, st, LA) ∧
      rA.get .x8 = a0 ∧ rA.get .x9 = a1 ∧ rA.get .x10 = b0 ∧ rA.get .x3 = a2 ∧ rA.get .x4 = a3 ∧
      rA.get .x13 = lo0 ∧ rA.get .x1 = hi0 ∧
      (∀ r : Reg, r = .x2 ∨ r = .x12 ∨ r = .x27 → rA.get r = regs.get r) := by
    have hlwB0 := execPureOp_lw_memSrc ((regs.set .x8 a0).set .x9 a1) st 0x25c 4 .x10 .x12 s2
      ⟨0, by decide⟩ 0 (by simp [RegFile.get_set_of_ne, ha2]) rfl
    rw [hb0w] at hlwB0
    simp only [shJ0PreSpecs, execPureBlock]
    have h0' : execPureOp regs st 0x258 2 (.LW .x8 { base := .x11, offset := .int64 0 }) =
        some (regs.set .x8 a0, st, [.fetch 0x258#32 2, .load (regs.get .x11 + 0#32) .W32]) := by
      simp only [execPureOp, ha1, stackAddr_bounds aOff 0 0 rfl (by omega), and_self, ↓reduceDIte,
        stackAddr_idx aOff 0 0 rfl (by omega), ha0w]
      rfl
    have h1' :
        execPureOp (regs.set .x8 a0) st 0x25a 2 (.LW .x9 { base := .x11, offset := .int64 4 }) =
        some ((regs.set .x8 a0).set .x9 a1, st,
          [.fetch 0x25a#32 2, .load (regs.get .x11 + 4#32) .W32]) := by
      simp only [execPureOp, RegFile.get_set_of_ne, ha1, stackAddr_bounds aOff 1 4 rfl (by omega),
        and_self, ↓reduceDIte, stackAddr_idx aOff 1 4 rfl (by omega), ha1w, ne_eq, reduceCtorEq,
        not_false_eq_true]
      rfl
    rw [h0']; dsimp only; rw [h1']; dsimp only; rw [hlwB0]; dsimp only
    simp only [execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne, ha1,
      stackAddr_bounds aOff 2 8 rfl (by omega), stackAddr_bounds aOff 3 12 rfl (by omega),
      and_self, ↓reduceDIte, stackAddr_idx aOff 2 8 rfl (by omega),
      stackAddr_idx aOff 3 12 rfl (by omega), ha2w, ha3w, hlo0, hhi0,
      ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_same], fun r hr => ?_⟩
    rcases hr with rfl | rfl | rfl <;> simp [RegFile.get_set_of_ne]
  obtain ⟨rA, LA, hxPre, hA8, hA9, hA10, hA3, hA4, hA13, hA1, hpA⟩ := hexPre
  obtain ⟨cA, shA, hExA, hrelA, hfifA⟩ := xyzz_exec_pureBlock (pcEnd := 0x270) hrel (by decide)
    (by decide) (by decide) (by decide) hc.1 hp.1 hxPre
  -- Pop w0 (`0x270`), SLTU (`0x274`), Push s0 (`0x278`)
  obtain ⟨ePop, rPop, f0Pop, oPop⟩ := xyzz_step_add_fifoPop_chk (fid := 0) hc.2.1
    (by decide) (by decide) (by decide) (by decide) hrelA (by rw [hfifA]; exact hf0)
  rw [hA13, hs0] at ePop rPop
  let rB := rA.set .x14 s0
  have hx274 : execPureBlock rB st 0x274 [(4, ⟨.SLTU .x15 .x14 .x13⟩)] =
      some (rB.set .x15 c0a, st, [.fetch 0x274#32 4]) := by
    simp only [execPureBlock, execPureOp, rB, RegFile.get_set_same, RegFile.get_set_of_ne, hA13,
      hc0a, List.append_nil, ne_eq, reduceCtorEq, not_false_eq_true]
  obtain ⟨cB, shB, hExB, hrelB, hfifB⟩ := xyzz_exec_pureBlock (pcEnd := 0x278) rPop (by decide)
    (by decide) (by decide) (by decide) hc.2.2.1 hp.2.1 hx274
  let rC := rB.set .x15 c0a
  obtain ⟨ePush, rPush, f0Push, oPush⟩ := xyzz_step_mv_fifoPush (fid := 0) hc.2.2.2.1
    (by decide) (by decide) hrelB
    (by unfold BioFifo.writable; rw [hfifB, f0Pop]; simpa using hf0Len)
  have hrC14 : rC.get .x14 = s0 := by simp [rC, rB, RegFile.get_set_of_ne, RegFile.get_set_same]
  rw [hrC14] at ePush rPush f0Push oPush
  -- Post1 (`0x27a..0x296`) + Post2 (`0x296..0x2b4`)
  have hexP1 : ∃ rD LD, execPureBlock rC st 0x27a shJ0Post1Specs = some (rD, st, LD) ∧
      rD.get .x6 = t1 ∧ rD.get .x7 = lo2 ∧ rD.get .x1 = hi2 ∧ rD.get .x14 = c1 ∧
      (∀ r : Reg, r = .x2 ∨ r = .x3 ∨ r = .x4 ∨ r = .x8 ∨ r = .x9 ∨ r = .x10 ∨ r = .x12 ∨ r = .x27 →
        rD.get r = rA.get r) := by
    have hC1 : rC.get .x1 = hi0 := by simp [rC, rB, RegFile.get_set_of_ne, hA1]
    have hC15 : rC.get .x15 = c0a := by simp [rC, RegFile.get_set_same]
    have hC9 : rC.get .x9 = a1 := by simp [rC, rB, RegFile.get_set_of_ne, hA9]
    have hC10 : rC.get .x10 = b0 := by simp [rC, rB, RegFile.get_set_of_ne, hA10]
    have hC3 : rC.get .x3 = a2 := by simp [rC, rB, RegFile.get_set_of_ne, hA3]
    simp only [shJ0Post1Specs, execPureBlock, execPureOp, RegFile.get_set_same,
      RegFile.get_set_of_ne, hC1, hC15, hC9, hC10, hC3, hc0, hlo1, hhi1, ht1, hc1a, hlo2, hhi2,
      hc1, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_same], fun r hr => ?_⟩
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [rC, rB, RegFile.get_set_of_ne]
  obtain ⟨rD, LD, hxP1, hD6, hD7, hD1, hD14, hpD⟩ := hexP1
  have hexP2 : ∃ rE LE, execPureBlock rD st 0x296 shJ0Post2Specs = some (rE, st, LE) ∧
      rE.get .x7 = t2 ∧ rE.get .x26 = x26 ∧ rE.get .x5 = t0 ∧ rE.get .x10 = b1 ∧
        rE.get .x11 = 2#32 ∧
      (∀ r : Reg, r = .x2 ∨ r = .x3 ∨ r = .x4 ∨ r = .x6 ∨ r = .x8 ∨ r = .x9 ∨ r = .x12 ∨ r = .x27 →
        rE.get r = rD.get r) := by
    have hD4 : rD.get .x4 = a3 := by rw [hpD .x4 (by simp), hA4]
    have hD10 : rD.get .x10 = b0 := by rw [hpD .x10 (by simp), hA10]
    have hD12 : rD.get .x12 = s2.baseAddr := by rw [hpD .x12 (by simp), hpA .x12 (by simp), ha2]
    let rD' := (((((((rD.set .x7 t2).set .x15 c2a).set .x26 lo3).set .x5 hi3).set .x1 c2).set
      .x26 x26).set .x15 c3a).set .x5 t0
    have hlwB1 := execPureOp_lw_memSrc rD' st 0x2ae 2 .x10 .x12 s2 ⟨1, by decide⟩ 4
      (by simp [rD', RegFile.get_set_of_ne, hD12]) rfl
    rw [hb1w] at hlwB1
    let bA : List (Nat × Instr) :=
      [ (2, ⟨.ADD .x7 .x7 .x14⟩), (4, ⟨.SLTU .x15 .x7 .x14⟩), (4, ⟨.MUL .x26 .x4 .x10⟩),
        (4, ⟨.MULHU .x5 .x4 .x10⟩), (2, ⟨.ADD .x1 .x1 .x15⟩), (2, ⟨.ADD .x26 .x26 .x1⟩),
        (4, ⟨.SLTU .x15 .x26 .x1⟩), (2, ⟨.ADD .x5 .x5 .x15⟩) ]
    let bB : List (Nat × Instr) :=
      [ (2, ⟨.LW .x10 { base := .x12, offset := .int64 4 }⟩), (4, ⟨.ADDI .x11 .x0 (.int64 2)⟩) ]
    have hxA : ∃ LA', execPureBlock rD st 0x296 bA = some (rD', st, LA') := by
      simp only [bA, execPureBlock, execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne,
        hD7, hD14, hD4, hD10, hD1, ht2, hc2a, hlo3, hhi3, hc2, hx26, hc3a, ht0,
        ne_eq, reduceCtorEq, not_false_eq_true]
      exact ⟨_, rfl⟩
    obtain ⟨LA', hxA'⟩ := hxA
    have hxB : ∃ LB', execPureBlock rD' st 0x2ae bB =
        some ((rD'.set .x10 b1).set .x11 2#32, st, LB') := by
      simp only [bB, execPureBlock]
      rw [hlwB1]
      dsimp only
      simp only [execPureOp, RegFile.get_x0, BitVec.zero_add]
      exact ⟨_, rfl⟩
    obtain ⟨LB', hxB'⟩ := hxB
    have hAB := execPureBlock_append_at (by decide) hxA' hxB'
    have hEqSp : bA ++ bB = shJ0Post2Specs := rfl
    rw [hEqSp] at hAB
    refine ⟨_, _, hAB, by simp [rD', RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [rD', RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [rD', RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_same], fun r hr => ?_⟩
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [rD', RegFile.get_set_of_ne]
  obtain ⟨rE, LE, hxP2, hE7, hE26, hE5, hE10, hE11, hpE⟩ := hexP2
  have hxPost := execPureBlock_append_at (by decide) hxP1 hxP2
  obtain ⟨cE, shE, hExE, hrelE, hfifE⟩ := xyzz_exec_pureBlock (pcEnd := 0x2b4) rPush (by decide)
    (by decide) (by decide) (by decide) hc.2.2.2.2.1 hp.2.2.1 hxPost
  have hcios : cios4J0Step a0 a1 a2 a3 b0 w0 = (s0, t1, t2, x26, t0) := by
    unfold cios4J0Step
    simp only [hlo0, hhi0, hs0, hc0a, hc0, hlo1, hhi1, ht1, hc1a, hc1, hlo2, hhi2, ht2, hc2a,
      hc2, hlo3, hhi3, hx26, hc3a, ht0]
  dsimp only
  rw [ha0w, ha1w, ha2w, ha3w, hb0w, hb1w, hcios]
  refine ⟨cE, shE, rE, fun clks hcl => ?_, hrelE,
    by rw [hpE .x8 (by simp), hpD .x8 (by simp), hA8],
    by rw [hpE .x9 (by simp), hpD .x9 (by simp), hA9],
    by rw [hpE .x3 (by simp), hpD .x3 (by simp), hA3],
    by rw [hpE .x4 (by simp), hpD .x4 (by simp), hA4],
    by rw [hpE .x6 (by simp), hD6], hE7, hE26, hE5, hE10, hE11,
    by rw [hpE .x12 (by simp), hpD .x12 (by simp), hpA .x12 (by simp), ha2],
    fun r hr => by rcases hr with rfl | rfl <;> rw [hpE _ (by simp), hpD _ (by simp),
      hpA _ (by simp)],
    by rw [hfifE, f0Push, hfifB, f0Pop],
    fun fid hne => by rw [hfifE, oPush fid hne, hfifB, oPop fid hne, hfifA]⟩
  have hsp : clks = clks.take 7 ++ [clks[7]'(by omega)] ++ [clks[8]'(by omega)] ++
      [clks[9]'(by omega)] ++ clks.drop 10 := by
    have h1' := (List.take_append_drop 7 clks).symm
    have hd1 : clks.drop 7 = clks[7]'(by omega) :: clks.drop 8 :=
      List.drop_eq_getElem_cons (by omega)
    have hd2 : clks.drop 8 = clks[8]'(by omega) :: clks.drop 9 :=
      List.drop_eq_getElem_cons (by omega)
    have hd3 : clks.drop 9 = clks[9]'(by omega) :: clks.drop 10 :=
      List.drop_eq_getElem_cons (by omega)
    rw [hd1, hd2, hd3] at h1'
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h1'
  rw [hsp]
  have eA := hExA (clks.take 7) (by simp [hcl, shJ0PreSpecs])
  have eB := ePop (clks[7]'(by omega))
  have eC := hExB [clks[8]'(by omega)] rfl
  have eD := ePush (clks[9]'(by omega))
  have eE := hExE (clks.drop 10) (by simp [hcl, shJ0Post1Specs, shJ0Post2Specs])
  have hcomp := (((eA.trans eB).trans eC).trans eD).trans eE
  have hP274 : (blockPcs 0x274 [(4, ⟨.SLTU .x15 .x14 .x13⟩)]).map (BitVec.ofNat 32) = [0x274#32] :=
    rfl
  rw [hP274] at hcomp
  simpa only [List.nil_append, List.append_nil, List.append_assoc, List.cons_append] using hcomp

/-! ## 5. Stage B: One 3-Step Half-Loop (`0x2b4..0x3e8`, 101 Steps) -/

private theorem shPass_halfLoop_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {s2 : MemSrc} {shift : Nat} (hsh : shift = 0 ∨ shift = 4)
    {wA wB wC : BitVec 32} {f0Rest : List (BitVec 32)}
    (hrel : XyzzRel c₀ sh₀ regs st 0x2b4)
    (ha0 : regs.get .x10 = s2.word st ⟨shift + 1, by omega⟩)
    (ha2 : regs.get .x12 = s2.baseAddr + BitVec.ofNat 32 (4 * shift))
    (hf0 : (sh₀.fifos.get 0).entries = wA :: wB :: wC :: f0Rest)
    (hf0Len : f0Rest.length + 2 < bioFifoDepth) :
    let (sA, u1, u2, u3, u0) := cios4Step (regs.get .x8) (regs.get .x9) (regs.get .x3)
      (regs.get .x4) (s2.word st ⟨shift + 1, by omega⟩) wA (regs.get .x6) (regs.get .x7)
      (regs.get .x26) (regs.get .x5)
    let (sB, v1, v2, v3, v0) := cios4Step (regs.get .x8) (regs.get .x9) (regs.get .x3)
      (regs.get .x4) (s2.word st ⟨shift + 2, by omega⟩) wB u1 u2 u3 u0
    let (sC, t0', t1', t2', x26') := cios4Step (regs.get .x8) (regs.get .x9) (regs.get .x3)
      (regs.get .x4) (s2.word st ⟨shift + 3, by omega⟩) wC v1 v2 v3 v0
    ∃ c₁ sh₁ r₁,
      (∀ clks : List (BitVec 30), clks.length = 101 →
        XyzzExec c₀ sh₀ clks c₁ sh₁
          [.fifoPop 0 wA, .fifoPush 0 sA, .fifoPop 0 wB, .fifoPush 0 sB,
           .fifoPop 0 wC, .fifoPush 0 sC]
          (e14P2StepPcs 0x2b4 .x6 .x7 .x26 .x5 4 ++ [0x31a#32] ++
           e14P2StepPcs 0x31c .x7 .x26 .x5 .x6 4 ++ [0x382#32] ++
           e14P2StepPcs 0x384 .x26 .x5 .x6 .x7 2)) ∧
      XyzzRel c₁ sh₁ r₁ st 0x3e8 ∧
      r₁.get .x5 = t0' ∧ r₁.get .x6 = t1' ∧ r₁.get .x7 = t2' ∧ r₁.get .x26 = x26' ∧
      (∀ r : Reg, r = .x2 ∨ r = .x8 ∨ r = .x9 ∨ r = .x3 ∨ r = .x4 ∨
        r = .x11 ∨ r = .x12 ∨ r = .x27 → r₁.get r = regs.get r) ∧
      (sh₁.fifos.get 0).entries = f0Rest ++ [sA, sB, sC] ∧
      (∀ fid : FifoId, fid ≠ 0 → sh₁.fifos.get fid = sh₀.fifos.get fid) := by
  have hc1 := shPass_checks_1
  have hcs := shPass_checks_steps
  have hp := shPass_pure_pcs
  have hoff2 : BitVec.ofNat 32 (4 * shift) + (8 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (4 * (shift + 2)) := by rcases hsh with rfl | rfl <;> decide
  have hoff3 : BitVec.ofNat 32 (4 * shift) + (12 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (4 * (shift + 3)) := by rcases hsh with rfl | rfl <;> decide
  obtain ⟨sA, u1, u2, u3, u0, hsA⟩ : ∃ a b c d e,
      cios4Step (regs.get .x8) (regs.get .x9) (regs.get .x3) (regs.get .x4)
        (s2.word st ⟨shift + 1, by omega⟩) wA (regs.get .x6) (regs.get .x7)
        (regs.get .x26) (regs.get .x5) = (a, b, c, d, e) := ⟨_, _, _, _, _, rfl⟩
  obtain ⟨sB, v1, v2, v3, v0, hsB⟩ : ∃ a b c d e,
      cios4Step (regs.get .x8) (regs.get .x9) (regs.get .x3) (regs.get .x4)
        (s2.word st ⟨shift + 2, by omega⟩) wB u1 u2 u3 u0 = (a, b, c, d, e) := ⟨_, _, _, _, _, rfl⟩
  obtain ⟨sC, t0', t1', t2', x26', hsC⟩ : ∃ a b c d e,
      cios4Step (regs.get .x8) (regs.get .x9) (regs.get .x3) (regs.get .x4)
        (s2.word st ⟨shift + 3, by omega⟩) wC v1 v2 v3 v0 = (a, b, c, d, e) := ⟨_, _, _, _, _, rfl⟩
  rw [hsA]; dsimp only; rw [hsB]; dsimp only; rw [hsC]; dsimp only
  -- Step 1 (`0x2b4..0x31a`) + `lw a0, 8(a2)` (`0x31a`)
  have h1raw := e14P2Step_exec (pc0 := 0x2b4) (szAdd5 := 4)
    (w0 := .x6) (w1 := .x7) (w2 := .x26) (w3 := .x5)
    (Or.inr rfl) (by decide) (by decide) (by decide)
    hcs.1.1 hcs.1.2.1 hcs.1.2.2.1 hcs.1.2.2.2.1 hcs.1.2.2.2.2
    hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1 hrel hf0 (by simp; omega)
  rw [ha0, hsA] at h1raw
  obtain ⟨c1, sh1, r1, hEx1, hrel1, h1_7, h1_26, h1_5, h1_6, hp1, hf0_1, ho1⟩ := h1raw
  obtain ⟨c1b, sh1b, hEx1b, hrel1b, hfif1b⟩ := xyzz_lw_a0_memSrc (s := s2)
    (i := ⟨shift + 2, by omega⟩) (shift := shift) (off := 8) hrel1 (by decide) (by decide)
    hc1.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 (by rw [hp1 .x12 (by simp), ha2]) hoff2
  -- Step 2 (`0x31c..0x382`) + `lw a0, 12(a2)` (`0x382`)
  let r1b := r1.set .x10 (s2.word st ⟨shift + 2, by omega⟩)
  have hr1b : r1b.get .x8 = regs.get .x8 ∧ r1b.get .x9 = regs.get .x9 ∧
      r1b.get .x3 = regs.get .x3 ∧ r1b.get .x4 = regs.get .x4 ∧
      r1b.get .x10 = s2.word st ⟨shift + 2, by omega⟩ ∧
      r1b.get .x7 = u1 ∧ r1b.get .x26 = u2 ∧ r1b.get .x5 = u3 ∧ r1b.get .x6 = u0 := by
    refine ⟨?_, ?_, ?_, ?_, by simp [r1b, RegFile.get_set_same],
      by simp [r1b, RegFile.get_set_of_ne, h1_7], by simp [r1b, RegFile.get_set_of_ne, h1_26],
      by simp [r1b, RegFile.get_set_of_ne, h1_5], by simp [r1b, RegFile.get_set_of_ne, h1_6]⟩ <;>
      simp [r1b, RegFile.get_set_of_ne, hp1]
  have h2raw := e14P2Step_exec (pc0 := 0x31c) (szAdd5 := 4)
    (w0 := .x7) (w1 := .x26) (w2 := .x5) (w3 := .x6)
    (Or.inr rfl) (by decide) (by decide) (by decide)
    hcs.2.1.1 hcs.2.1.2.1 hcs.2.1.2.2.1 hcs.2.1.2.2.2.1 hcs.2.1.2.2.2.2
    hp.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.1 hrel1b
    (by rw [hfif1b, hf0_1]; rfl) (by simp; omega)
  rw [hr1b.1, hr1b.2.1, hr1b.2.2.1, hr1b.2.2.2.1, hr1b.2.2.2.2.1,
      hr1b.2.2.2.2.2.1, hr1b.2.2.2.2.2.2.1, hr1b.2.2.2.2.2.2.2.1, hr1b.2.2.2.2.2.2.2.2,
      hsB] at h2raw
  obtain ⟨c2, sh2, r2, hEx2, hrel2, h2_26, h2_5, h2_6, h2_7, hp2, hf0_2, ho2⟩ := h2raw
  obtain ⟨c2b, sh2b, hEx2b, hrel2b, hfif2b⟩ := xyzz_lw_a0_memSrc (s := s2)
    (i := ⟨shift + 3, by omega⟩) (shift := shift) (off := 12) hrel2 (by decide) (by decide)
    hc1.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.1
    (by rw [hp2 .x12 (by simp)]; simp [RegFile.get_set_of_ne, hp1 .x12 (by simp), ha2]) hoff3
  -- Step 3 (`0x384..0x3e8`)
  let r2b := r2.set .x10 (s2.word st ⟨shift + 3, by omega⟩)
  have hr2b : r2b.get .x8 = regs.get .x8 ∧ r2b.get .x9 = regs.get .x9 ∧
      r2b.get .x3 = regs.get .x3 ∧ r2b.get .x4 = regs.get .x4 ∧
      r2b.get .x10 = s2.word st ⟨shift + 3, by omega⟩ ∧
      r2b.get .x26 = v1 ∧ r2b.get .x5 = v2 ∧ r2b.get .x6 = v3 ∧ r2b.get .x7 = v0 := by
    refine ⟨?_, ?_, ?_, ?_, by simp [r2b, RegFile.get_set_same],
      by simp [r2b, RegFile.get_set_of_ne, h2_26], by simp [r2b, RegFile.get_set_of_ne, h2_5],
      by simp [r2b, RegFile.get_set_of_ne, h2_6], by simp [r2b, RegFile.get_set_of_ne, h2_7]⟩
    · simp only [r2b, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
      rw [hp2 .x8 (by simp)]; exact hr1b.1
    · simp only [r2b, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
      rw [hp2 .x9 (by simp)]; exact hr1b.2.1
    · simp only [r2b, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
      rw [hp2 .x3 (by simp)]; exact hr1b.2.2.1
    · simp only [r2b, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
      rw [hp2 .x4 (by simp)]; exact hr1b.2.2.2.1
  have h3raw := e14P2Step_exec (pc0 := 0x384) (szAdd5 := 2)
    (w0 := .x26) (w1 := .x5) (w2 := .x6) (w3 := .x7)
    (Or.inl rfl) (by decide) (by decide) (by decide)
    hcs.2.2.1.1 hcs.2.2.1.2.1 hcs.2.2.1.2.2.1 hcs.2.2.1.2.2.2.1 hcs.2.2.1.2.2.2.2
    hp.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hrel2b (by rw [hfif2b, hf0_2]; rfl) (by simp; omega)
  rw [hr2b.1, hr2b.2.1, hr2b.2.2.1, hr2b.2.2.2.1, hr2b.2.2.2.2.1,
      hr2b.2.2.2.2.2.1, hr2b.2.2.2.2.2.2.1, hr2b.2.2.2.2.2.2.2.1, hr2b.2.2.2.2.2.2.2.2,
      hsC] at h3raw
  obtain ⟨c3, sh3, r3, hEx3, hrel3, h3_5, h3_6, h3_7, h3_26, hp3, hf0_3, ho3⟩ := h3raw
  refine ⟨c3, sh3, r3, fun clks hcl => ?_, hrel3, h3_5, h3_6, h3_7, h3_26,
    fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [hp3 _ (by simp)]; simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true]; rw [hp2 _ (by simp)]; simp only [RegFile.get_set_of_ne,
          ne_eq, reduceCtorEq, not_false_eq_true]; exact hp1 _ (by simp)),
    by simpa only [List.append_eq, List.append_assoc, List.cons_append,
      List.nil_append] using hf0_3,
    fun fid hne => by rw [ho3 fid hne, hfif2b, ho2 fid hne, hfif1b, ho1 fid hne]⟩
  have hsp : clks = clks.take 33 ++ [clks[33]'(by omega)] ++ (clks.drop 34).take 33 ++
      [clks[67]'(by omega)] ++ clks.drop 68 := by
    have ht : ∀ (a b : Nat), clks.drop a = (clks.drop a).take b ++ clks.drop (a + b) :=
      fun a b => by
      simpa only [List.drop_drop] using (List.take_append_drop b (clks.drop a)).symm
    have hdrop : ∀ (n : Nat) (hn : n < clks.length),
      clks.drop n = clks[n]'hn :: clks.drop (n + 1) :=
      fun _ hn => List.drop_eq_getElem_cons hn
    have hch : clks.drop 0 = (clks.drop 0).take 33 ++ (clks[33]'(by omega) ::
        ((clks.drop 34).take 33 ++ (clks[67]'(by omega) :: clks.drop 68))) := by
      conv => lhs; rw [ht 0 33, hdrop 33 (by omega), ht 34 33, hdrop 67 (by omega)]
    simpa only [List.drop_zero, List.append_assoc, List.cons_append, List.nil_append] using hch
  rw [hsp]
  have e1 := hEx1 (clks.take 33) (by simp [hcl])
  have e1b := hEx1b (clks[33]'(by omega))
  have e2 := hEx2 ((clks.drop 34).take 33) (by simp [hcl])
  have e2b := hEx2b (clks[67]'(by omega))
  have e3 := hEx3 (clks.drop 68) (by simp [hcl])
  have hcomp := (((e1.trans e1b).trans e2).trans e2b).trans e3
  simpa only [List.nil_append, List.append_nil, List.append_assoc, List.cons_append] using hcomp

/-! ## 6. Complete `.Le14_sh_pass` (`0x258..0x460`, 272 Steps) -/

/-- Full 272-step `XyzzExec` spec for `.Le14_sh_pass` (`0x258..0x460`):
computes `S[0..11] = W[0..7] + A[0..3] * B[0..7]` with `S[0..7]` in FIFO0, `(S8..S11)` in
`(t0, t1, t2, x26)`, preserving `a2 = B.baseAddr`, `x27`, `sp`, and all other FIFOs. -/
theorem e14ShPass_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {aOff : Nat} {s2 : MemSrc} {w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32}
    (haOff : aOff + 4 ≤ 65)
    (hrel : XyzzRel c₀ sh₀ regs st 0x258)
    (ha1 : regs.get .x11 = 0x0efc#32 + BitVec.ofNat 32 (4 * aOff))
    (ha2 : regs.get .x12 = s2.baseAddr)
    (hf0 : (sh₀.fifos.get 0).entries = [w0, w1, w2, w3, w4, w5, w6, w7]) :
    ∃ c₁ sh₁ r₁ s0 s1 s2' s3 s4 s5 s6 s7 s8 s9 s10 s11 ops,
      evalWords32 [s0, s1, s2', s3, s4, s5, s6, s7, s8, s9, s10, s11] =
        evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] +
          evalWords32 (stackSlice st aOff 4 haOff) * s2.eval st ∧
      (∀ clks : List (BitVec 30), clks.length = 272 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops shPassPcs) ∧
      XyzzRel c₁ sh₁ r₁ st 0x460 ∧
      r₁.get .x5 = s8 ∧ r₁.get .x6 = s9 ∧ r₁.get .x7 = s10 ∧ r₁.get .x26 = s11 ∧
      r₁.get .x12 = s2.baseAddr ∧
      (∀ r : Reg, r = .x2 ∨ r = .x27 → r₁.get r = regs.get r) ∧
      (sh₁.fifos.get 0).entries = [s0, s1, s2', s3, s4, s5, s6, s7] ∧
      (∀ fid : FifoId, fid ≠ 0 → sh₁.fifos.get fid = sh₀.fifos.get fid) := by
  have hc1 := shPass_checks_1
  have hcs := shPass_checks_steps
  have hp := shPass_pure_pcs
  -- Bind all 8 CIOS step outputs as opaque FVars before stepping
  let a0 := st ⟨aOff + 0, by omega⟩; let a1 := st ⟨aOff + 1, by omega⟩
  let a2 := st ⟨aOff + 2, by omega⟩; let a3 := st ⟨aOff + 3, by omega⟩
  obtain ⟨s0, r0_1, r0_2, r0_3, r0_0, hs0eq⟩ :
      ∃ x y z u v, cios4J0Step a0 a1 a2 a3 (s2.word st ⟨0, by decide⟩) w0 = (x, y, z, u, v) :=
    ⟨_, _, _, _, _, rfl⟩
  obtain ⟨s1, r1_1, r1_2, r1_3, r1_0, hs1eq⟩ :
      ∃ x y z u v, cios4Step a0 a1 a2 a3 (s2.word st ⟨1, by decide⟩) w1 r0_1 r0_2 r0_3 r0_0 =
        (x, y, z, u, v) := ⟨_, _, _, _, _, rfl⟩
  obtain ⟨s2v, r2_1, r2_2, r2_3, r2_0, hs2eq⟩ :
      ∃ x y z u v, cios4Step a0 a1 a2 a3 (s2.word st ⟨2, by decide⟩) w2 r1_1 r1_2 r1_3 r1_0 =
        (x, y, z, u, v) := ⟨_, _, _, _, _, rfl⟩
  obtain ⟨s3, r3_1, r3_2, r3_3, r3_0, hs3eq⟩ :
      ∃ x y z u v, cios4Step a0 a1 a2 a3 (s2.word st ⟨3, by decide⟩) w3 r2_1 r2_2 r2_3 r2_0 =
        (x, y, z, u, v) := ⟨_, _, _, _, _, rfl⟩
  obtain ⟨s4, r4_1, r4_2, r4_3, r4_0, hs4eq⟩ :
      ∃ x y z u v, cios4Step a0 a1 a2 a3 (s2.word st ⟨4, by decide⟩) w4 r3_1 r3_2 r3_3 r3_0 =
        (x, y, z, u, v) := ⟨_, _, _, _, _, rfl⟩
  obtain ⟨s5, r5_1, r5_2, r5_3, r5_0, hs5eq⟩ :
      ∃ x y z u v, cios4Step a0 a1 a2 a3 (s2.word st ⟨5, by decide⟩) w5 r4_1 r4_2 r4_3 r4_0 =
        (x, y, z, u, v) := ⟨_, _, _, _, _, rfl⟩
  obtain ⟨s6, r6_1, r6_2, r6_3, r6_0, hs6eq⟩ :
      ∃ x y z u v, cios4Step a0 a1 a2 a3 (s2.word st ⟨6, by decide⟩) w6 r5_1 r5_2 r5_3 r5_0 =
        (x, y, z, u, v) := ⟨_, _, _, _, _, rfl⟩
  obtain ⟨s7, s8, s9, s10, s11, hs7eq⟩ :
      ∃ x y z u v, cios4Step a0 a1 a2 a3 (s2.word st ⟨7, by decide⟩) w7 r6_1 r6_2 r6_3 r6_0 =
        (x, y, z, u, v) := ⟨_, _, _, _, _, rfl⟩
  -- Stage 1: j = 0 (`0x258..0x2b4`, 28 steps)
  have hAraw := shPass_j0_exec haOff hrel ha1 ha2 hf0 (by simp [bioFifoDepth])
  dsimp only at hAraw; rw [hs0eq] at hAraw
  obtain ⟨cA, shA, rA, hExA, hrelA, hA8, hA9, hA3, hA4, hA6, hA7, hA26, hA5, hA10, hA11, hA12,
    hpA, hf0A, hoA⟩ := hAraw
  -- Stage 2: j = 1, 2, 3 (`0x2b4..0x3e8`, 101 steps)
  have hBraw := shPass_halfLoop_exec (s2 := s2) (shift := 0) (Or.inl rfl) hrelA hA10
    (by simp [hA12]) hf0A (by simp [bioFifoDepth])
  rw [hA8, hA9, hA3, hA4, hA6, hA7, hA26, hA5, hs1eq] at hBraw
  dsimp only at hBraw; rw [hs2eq] at hBraw; dsimp only at hBraw; rw [hs3eq] at hBraw
  obtain ⟨cB, shB, rB, hExB, hrelB, hB5, hB6, hB7, hB26, hpB, hf0B, hoB⟩ := hBraw
  -- Stage 3: loop-control #1 (`0x3e8..0x3f0`, 4 steps: addi a1 -1, beqz not taken, lw a0 16(a2),
  -- addi a2 16)
  have hx3e8 : execPureBlock rB st 0x3e8 [(2, ⟨.ADDI .x11 .x11 (.int64 (-1))⟩)] =
      some (rB.set .x11 1#32, st, [.fetch 0x3e8#32 2]) := by
    have hrB11 : rB.get .x11 = 2#32 := by rw [hpB .x11 (by simp), hA11]
    simp only [execPureBlock, execPureOp, hrB11, List.append_nil]
    have h21 : (2#32 : BitVec 32) + (-1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
    rw [h21]
  obtain ⟨cC1, shC1, hExC1, hrelC1, hfifC1⟩ := xyzz_exec_pureBlock (pcEnd := 0x3ea) hrelB
    (by decide) (by decide) (by decide) (by decide) hc1.2.2.2.2.2.2.2.1
    hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hx3e8
  let rC1 := rB.set .x11 1#32
  have hfd3ea := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc1.2.2.2.2.2.2.2.2.1).1
  have hbr1 := ct_step_branch (d := ⟨rC1, mkXyzzKgMem st, {}⟩) (tgt := 0x45c) (taken := false)
    (by decide) (by decide) (by decide) hfd3ea
    (Or.inl ⟨.x11, .x0, 114, rfl, by simp [rC1, RegFile.get_set_same, RegFile.get_x0], by decide⟩)
  have hbr1P : checkLeakValidPure [.fetch 0x3ea#32 2, .branch false] = true :=
    checkLeakValidPure_of_fetch_mem hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> first | decide | trivial)
  obtain ⟨cC2, shC2, hExC2, hrelC2, hfifC2⟩ := xyzzExec_of_ctReach hrelC1 hbr1 hbr1P
    (by decide) (by decide)
  have hrC1_12 : rC1.get .x12 = s2.baseAddr := by
    simp [rC1, RegFile.get_set_of_ne, hpB .x12 (by simp), hA12]
  have hx3ec : ∃ L3ec, execPureBlock rC1 st 0x3ec
      [(2, ⟨.LW .x10 { base := .x12, offset := .int64 16 }⟩),
       (2, ⟨.ADDI .x12 .x12 (.int64 16)⟩)] =
      some ((rC1.set .x10 (s2.word st ⟨4, by decide⟩)).set .x12 (s2.baseAddr + 16#32), st, L3ec) :=
        by
    have hlw4 := execPureOp_lw_memSrc rC1 st 0x3ec 2 .x10 .x12 s2 ⟨4, by decide⟩ 16 hrC1_12 rfl
    simp only [execPureBlock]
    rw [hlw4]
    dsimp only
    simp only [execPureOp, RegFile.get_set_of_ne, hrC1_12, ne_eq, reduceCtorEq, not_false_eq_true]
    exact ⟨_, rfl⟩
  obtain ⟨L3ec, hx3ec'⟩ := hx3ec
  obtain ⟨cC3, shC3, hExC3, hrelC3, hfifC3⟩ := xyzz_exec_pureBlock (pcEnd := 0x3f0) hrelC2
    (by decide) (by decide) (by decide) (by decide) hc1.2.2.2.2.2.2.2.2.2.1
    hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hx3ec'
  let rC3 := (rC1.set .x10 (s2.word st ⟨4, by decide⟩)).set .x12 (s2.baseAddr + 16#32)
  have hrC3v : rC3.get .x8 = a0 ∧ rC3.get .x9 = a1 ∧ rC3.get .x3 = a2 ∧ rC3.get .x4 = a3 ∧
      rC3.get .x10 = s2.word st ⟨4, by decide⟩ ∧
      rC3.get .x5 = r3_1 ∧ rC3.get .x6 = r3_2 ∧ rC3.get .x7 = r3_3 ∧ rC3.get .x26 = r3_0 := by
    refine ⟨?_, ?_, ?_, ?_, by simp [rC3, RegFile.get_set_of_ne, RegFile.get_set_same],
      ?_, ?_, ?_, ?_⟩
    · simp [rC3, rC1, RegFile.get_set_of_ne, hpB .x8 (by simp), hA8, a0]
    · simp [rC3, rC1, RegFile.get_set_of_ne, hpB .x9 (by simp), hA9, a1]
    · simp [rC3, rC1, RegFile.get_set_of_ne, hpB .x3 (by simp), hA3, a2]
    · simp [rC3, rC1, RegFile.get_set_of_ne, hpB .x4 (by simp), hA4, a3]
    · simp [rC3, rC1, RegFile.get_set_of_ne, hB5]
    · simp [rC3, rC1, RegFile.get_set_of_ne, hB6]
    · simp [rC3, rC1, RegFile.get_set_of_ne, hB7]
    · simp [rC3, rC1, RegFile.get_set_of_ne, hB26]
  -- Stage 4: j = 4 (`0x3f0..0x456`, 33 steps) + `lw a0, 4(a2)` (`0x456`) + `j 0x2b4` (`0x458`)
  have hDraw := e14P2Step_exec (pc0 := 0x3f0) (szAdd5 := 4)
    (w0 := .x5) (w1 := .x6) (w2 := .x7) (w3 := .x26)
    (Or.inr rfl) (by decide) (by decide) (by decide)
    hcs.2.2.2.1 hcs.2.2.2.2.1 hcs.2.2.2.2.2.1 hcs.2.2.2.2.2.2.1 hcs.2.2.2.2.2.2.2
    hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hrelC3
    (by rw [hfifC3, hfifC2, hfifC1, hf0B]; rfl) (by simp [bioFifoDepth])
  rw [hrC3v.1, hrC3v.2.1, hrC3v.2.2.1, hrC3v.2.2.2.1, hrC3v.2.2.2.2.1,
      hrC3v.2.2.2.2.2.1, hrC3v.2.2.2.2.2.2.1, hrC3v.2.2.2.2.2.2.2.1, hrC3v.2.2.2.2.2.2.2.2,
      hs4eq] at hDraw
  obtain ⟨cD, shD, rD, hExD, hrelD, hD6, hD7, hD26, hD5, hpD, hf0D, hoD⟩ := hDraw
  obtain ⟨cD1, shD1, hExD1, hrelD1, hfifD1⟩ := xyzz_lw_a0_memSrc (s := s2)
    (i := ⟨5, by decide⟩) (shift := 4) (off := 4) hrelD (by decide) (by decide)
    hc1.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by rw [hpD .x12 (by simp)]; simp [RegFile.get_set_same]) (by decide)
  let rD1 := rD.set .x10 (s2.word st ⟨5, by decide⟩)
  have hfd458 := (fetchDecode_of_halfSpecs_head (by decide) (by decide)
    hc1.2.2.2.2.2.2.2.2.2.2.2.1).1
  have hjmp := ct_step_jal (d := ⟨rD1, mkXyzzKgMem st, {}⟩) (tgt := 0x2b4)
    (by decide) (by decide) (by decide) hfd458 (by decide)
  have hset0 : rD1.set .x0 (BitVec.ofNat 32 (0x458 + 4)) = rD1 := by cases rD1; rfl
  have hjmp' : CtReach ⟨⟨rD1, mkXyzzKgMem st, {}⟩, Int64.ofNat 0x458⟩
      ⟨⟨rD1, mkXyzzKgMem st, {}⟩, Int64.ofNat 0x2b4⟩ [.fetch 0x458#32 4, .jump] :=
    ctReach_cast hjmp rfl (by simp only [hset0]) rfl
  have hjmpP : checkLeakValidPure [.fetch 0x458#32 4, .jump] = true :=
    checkLeakValidPure_of_fetch_mem hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> first | decide | trivial)
  obtain ⟨cD2, shD2, hExD2, hrelD2, hfifD2⟩ := xyzzExec_of_ctReach hrelD1 hjmp' hjmpP
    (by decide) (by decide)
  have hrD1v : rD1.get .x8 = a0 ∧ rD1.get .x9 = a1 ∧ rD1.get .x3 = a2 ∧ rD1.get .x4 = a3 ∧
      rD1.get .x6 = r4_1 ∧ rD1.get .x7 = r4_2 ∧ rD1.get .x26 = r4_3 ∧ rD1.get .x5 = r4_0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [rD1, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
      rw [hpD .x8 (by simp)]; exact hrC3v.1
    · simp only [rD1, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
      rw [hpD .x9 (by simp)]; exact hrC3v.2.1
    · simp only [rD1, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
      rw [hpD .x3 (by simp)]; exact hrC3v.2.2.1
    · simp only [rD1, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
      rw [hpD .x4 (by simp)]; exact hrC3v.2.2.2.1
    · simp [rD1, RegFile.get_set_of_ne, hD6]
    · simp [rD1, RegFile.get_set_of_ne, hD7]
    · simp [rD1, RegFile.get_set_of_ne, hD26]
    · simp [rD1, RegFile.get_set_of_ne, hD5]
  -- Stage 5: j = 5, 6, 7 (`0x2b4..0x3e8`, 101 steps)
  have hEraw := shPass_halfLoop_exec (s2 := s2) (shift := 4) (Or.inr rfl) hrelD2
    (by simp [rD1, RegFile.get_set_same])
    (by simp [rD1, RegFile.get_set_of_ne, hpD .x12 (by simp), RegFile.get_set_same])
    (by rw [hfifD2, hfifD1, hf0D]; rfl) (by simp [bioFifoDepth])
  rw [hrD1v.1, hrD1v.2.1, hrD1v.2.2.1, hrD1v.2.2.2.1,
      hrD1v.2.2.2.2.1, hrD1v.2.2.2.2.2.1, hrD1v.2.2.2.2.2.2.1, hrD1v.2.2.2.2.2.2.2,
      hs5eq] at hEraw
  dsimp only at hEraw; rw [hs6eq] at hEraw; dsimp only at hEraw; rw [hs7eq] at hEraw
  obtain ⟨cE, shE, rE, hExE, hrelE, hE5, hE6, hE7, hE26, hpE, hf0E, hoE⟩ := hEraw
  -- Stage 6: loop-control #2 (`0x3e8..0x460`, 3 steps: addi a1 -1, beqz taken -> 0x45c, addi a2
  -- -16)
  have hrE11 : rE.get .x11 = 1#32 := by
    rw [hpE .x11 (by simp)]
    simp [rD1, RegFile.get_set_of_ne, hpD .x11 (by simp), rC1, RegFile.get_set_same]
  have hx3e8_2 : execPureBlock rE st 0x3e8 [(2, ⟨.ADDI .x11 .x11 (.int64 (-1))⟩)] =
      some (rE.set .x11 0#32, st, [.fetch 0x3e8#32 2]) := by
    simp only [execPureBlock, execPureOp, hrE11, List.append_nil]
    have h10 : (1#32 : BitVec 32) + (-1 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    rw [h10]
  obtain ⟨cF1, shF1, hExF1, hrelF1, hfifF1⟩ := xyzz_exec_pureBlock (pcEnd := 0x3ea) hrelE
    (by decide) (by decide) (by decide) (by decide) hc1.2.2.2.2.2.2.2.1
    hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hx3e8_2
  let rF1 := rE.set .x11 0#32
  have hbr2 := ct_step_branch (d := ⟨rF1, mkXyzzKgMem st, {}⟩) (tgt := 0x45c) (taken := true)
    (by decide) (by decide) (by decide) hfd3ea
    (Or.inl ⟨.x11, .x0, 114, rfl, by simp [rF1, RegFile.get_set_same, RegFile.get_x0], by decide⟩)
  have hbr2P : checkLeakValidPure [.fetch 0x3ea#32 2, .branch true] = true :=
    checkLeakValidPure_of_fetch_mem hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> first | decide | trivial)
  obtain ⟨cF2, shF2, hExF2, hrelF2, hfifF2⟩ := xyzzExec_of_ctReach hrelF1 hbr2 hbr2P
    (by decide) (by decide)
  have hrF1_12 : rF1.get .x12 = s2.baseAddr + 16#32 := by
    simp [rF1, RegFile.get_set_of_ne, hpE .x12 (by simp), rD1, hpD .x12 (by simp),
      RegFile.get_set_same]
  have hsub16 : s2.baseAddr + 16#32 + (-16 : Int64).toBitVec.setWidth 32 = s2.baseAddr := by
    rw [BitVec.add_assoc,
      show (16#32 : BitVec 32) + (-16 : Int64).toBitVec.setWidth 32 = 0#32 by decide,
      BitVec.add_zero]
  have hx45c : execPureBlock rF1 st 0x45c [(4, ⟨.ADDI .x12 .x12 (.int64 (-16))⟩)] =
      some (rF1.set .x12 s2.baseAddr, st, [.fetch 0x45c#32 4]) := by
    simp only [execPureBlock, execPureOp, hrF1_12, hsub16, List.append_nil]
  obtain ⟨cF3, shF3, hExF3, hrelF3, hfifF3⟩ := xyzz_exec_pureBlock (pcEnd := 0x460) hrelF2
    (by decide) (by decide) (by decide) (by decide) hc1.2.2.2.2.2.2.2.2.2.2.2.2
    hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hx45c
  -- Connect all 8 CIOS steps arithmetically via `shPass_arith`
  have harith := shPass_arith hs0eq hs1eq hs2eq hs3eq hs4eq hs5eq hs6eq hs7eq
  have hSlA : stackSlice st aOff 4 haOff = [a0, a1, a2, a3] := rfl
  have hEvB : s2.eval st = evalWords32
      [s2.word st ⟨0, by decide⟩, s2.word st ⟨1, by decide⟩,
       s2.word st ⟨2, by decide⟩, s2.word st ⟨3, by decide⟩,
       s2.word st ⟨4, by decide⟩, s2.word st ⟨5, by decide⟩,
       s2.word st ⟨6, by decide⟩, s2.word st ⟨7, by decide⟩] := MemSrc.eval_eq_8 st s2
  refine ⟨cF3, shF3, rF1.set .x12 s2.baseAddr, s0, s1, s2v, s3, s4, s5, s6, s7, s8, s9, s10, s11,
    [.fifoPop 0 w0, .fifoPush 0 s0, .fifoPop 0 w1, .fifoPush 0 s1, .fifoPop 0 w2, .fifoPush 0 s2v,
     .fifoPop 0 w3, .fifoPush 0 s3, .fifoPop 0 w4, .fifoPush 0 s4, .fifoPop 0 w5, .fifoPush 0 s5,
     .fifoPop 0 w6, .fifoPush 0 s6, .fifoPop 0 w7, .fifoPush 0 s7],
    by rw [hSlA, hEvB]; exact harith, fun clks hcl => ?_, hrelF3,
    by simp [rF1, RegFile.get_set_of_ne, hE5],
    by simp [rF1, RegFile.get_set_of_ne, hE6],
    by simp [rF1, RegFile.get_set_of_ne, hE7],
    by simp [rF1, RegFile.get_set_of_ne, hE26],
    by simp [RegFile.get_set_same],
    fun r hr => by
      rcases hr with rfl | rfl <;>
        (simp only [rF1, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
         rw [hpE _ (by simp)]; simp only [rD1, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
           not_false_eq_true]; rw [hpD _ (by simp)]; simp only [rC1, RegFile.get_set_of_ne,
           ne_eq, reduceCtorEq, not_false_eq_true]; rw [hpB _ (by simp), hpA _ (by simp)]),
    by rw [hfifF3, hfifF2, hfifF1, hf0E]; rfl,
    fun fid hne => by
      rw [hfifF3, hfifF2, hfifF1, hoE fid hne, hfifD2, hfifD1, hoD fid hne,
          hfifC3, hfifC2, hfifC1, hoB fid hne, hoA fid hne]⟩
  have hsp : clks = clks.take 28 ++ (clks.drop 28).take 101 ++ [clks[129]'(by omega)] ++
      [clks[130]'(by omega)] ++ (clks.drop 131).take 2 ++ (clks.drop 133).take 33 ++
      [clks[166]'(by omega)] ++ [clks[167]'(by omega)] ++ (clks.drop 168).take 101 ++
      [clks[269]'(by omega)] ++ [clks[270]'(by omega)] ++ [clks[271]'(by omega)] := by
    have ht : ∀ (a b : Nat), clks.drop a = (clks.drop a).take b ++ clks.drop (a + b) :=
      fun a b => by
      simpa only [List.drop_drop] using (List.take_append_drop b (clks.drop a)).symm
    have hdrop : ∀ (n : Nat) (hn : n < clks.length),
      clks.drop n = clks[n]'hn :: clks.drop (n + 1) :=
      fun _ hn => List.drop_eq_getElem_cons hn
    have hfin : clks.drop 272 = [] := List.drop_eq_nil_of_le (by omega)
    have hch : clks.drop 0 = (clks.drop 0).take 28 ++ ((clks.drop 28).take 101 ++
        (clks[129]'(by omega) :: clks[130]'(by omega) :: ((clks.drop 131).take 2 ++
        ((clks.drop 133).take 33 ++ (clks[166]'(by omega) :: clks[167]'(by omega) ::
        ((clks.drop 168).take 101 ++ (clks[269]'(by omega) :: clks[270]'(by omega) ::
        clks[271]'(by omega) :: []))))))) := by
      conv =>
        lhs
        rw [ht 0 28, ht 28 101, hdrop 129 (by omega), hdrop 130 (by omega), ht 131 2,
            ht 133 33, hdrop 166 (by omega), hdrop 167 (by omega), ht 168 101,
            hdrop 269 (by omega), hdrop 270 (by omega), hdrop 271 (by omega), hfin]
    simpa only [List.drop_zero, List.append_assoc, List.cons_append, List.nil_append] using hch
  rw [hsp]
  have z0 := hExA (clks.take 28) (by simp [hcl])
  have z1 := hExB ((clks.drop 28).take 101) (by simp [hcl])
  have z2 := hExC1 [clks[129]'(by omega)] rfl
  have z3 := hExC2 [clks[130]'(by omega)] rfl
  have z4 := hExC3 ((clks.drop 131).take 2) (by simp [hcl])
  have z5 := hExD ((clks.drop 133).take 33) (by simp [hcl])
  have z6 := hExD1 (clks[166]'(by omega))
  have z7 := hExD2 [clks[167]'(by omega)] rfl
  have z8 := hExE ((clks.drop 168).take 101) (by simp [hcl])
  have z9 := hExF1 [clks[269]'(by omega)] rfl
  have z10 := hExF2 [clks[270]'(by omega)] rfl
  have z11 := hExF3 [clks[271]'(by omega)] rfl
  have hcomp := ((((((((((z0.trans z1).trans z2).trans z3).trans z4).trans z5).trans z6).trans
    z7).trans z8).trans z9).trans z10).trans z11
  have hP0 : (blockPcs 0x3e8 [(2, ⟨.ADDI .x11 .x11 (.int64 (-1))⟩)]).map (BitVec.ofNat 32) =
      [0x3e8#32] := rfl
  have hP1 : fetchPcsOfLeak [.fetch 0x3ea#32 2, .branch false] = [0x3ea#32] := rfl
  have hP2 : (blockPcs 0x3ec [(2, ⟨.LW .x10 { base := .x12, offset := .int64 16 }⟩),
      (2, ⟨.ADDI .x12 .x12 (.int64 16)⟩)]).map (BitVec.ofNat 32) = [0x3ec#32, 0x3ee#32] := rfl
  have hP3 : fetchPcsOfLeak [.fetch 0x458#32 4, .jump] = [0x458#32] := rfl
  have hP4 : fetchPcsOfLeak [.fetch 0x3ea#32 2, .branch true] = [0x3ea#32] := rfl
  have hP5 : (blockPcs 0x45c [(4, ⟨.ADDI .x12 .x12 (.int64 (-16))⟩)]).map (BitVec.ofNat 32) =
      [0x45c#32] := rfl
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd] at hcomp
  rw [hP0, hP1, hP2, hP3, hP4, hP5] at hcomp
  simpa only [shPassPcs, List.nil_append, List.append_nil, List.append_assoc,
    List.cons_append] using hcomp

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio
