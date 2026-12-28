/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.RunKit
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# `divsteps_swar_15` (`0x6e8`) & `divsteps_n` (`0x758`) CT Specs (`Ecdh1Bio.SubrDivsteps`)

Verifies the 30-step SWAR divsteps kernel of `p256_ecdh_1core` directly against
`SwarDivstepMath` (`divstepsSwarHalf_15_sound`, `divsteps_15_15_compose_30`,
`swarMatMul_bv32_exact`), reusing the landed `P256.Subr.SafeGcdKernel.dsMul2x2_spec`
(`ecdh_dsMul2x2_spec` at `0x768#32`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

/-! ## 1. `divsteps_swar_15` (`0x6e8..0x756`) -/

/-- Prologue ALU ops of `divsteps_swar_15` (`0x6e8..0x6ef`, 8 B). -/
noncomputable def ecdhDsProOps : List (Nat × Operation) :=
  [(2, .ADDI .s0 .x0 (.int64 1)), (2, .LUI .s1 (.int64 16)),
   (2, .ADDI .tp .x0 (.int64 15)), (2, .ADDI .x0 .x0 (.int64 0))]

/-- Single SWAR divstep iteration + loop decrement (`0x6f0..0x72d`, 62 B). -/
noncomputable def ecdhDsStepOps : List (Nat × Operation) :=
  [(4, .SLLI .a3 .a2 31), (4, .SRAI .a4 .a0 31), (2, .SRAI .a3 .a3 31),
   (2, .AND .a4 .a4 .a3), (2, .XOR .a0 .a0 .a4), (2, .ADDI .a0 .a0 (.int64 (-1))),
   (4, .AND .a5 .a1 .a3), (2, .XOR .a5 .a5 .a4), (2, .SUB .a5 .a5 .a4),
   (4, .XOR .gp .a1 .a2), (4, .AND .gp .gp .a4), (4, .XOR .a1 .a1 .gp),
   (2, .ADD .a2 .a2 .a5), (2, .SRAI .a2 .a2 1),
   (4, .AND .a5 .s0 .a3), (2, .XOR .a5 .a5 .a4), (2, .SUB .a5 .a5 .a4),
   (4, .XOR .a3 .s0 .s1), (2, .AND .a3 .a3 .a4), (2, .XOR .s0 .s0 .a3),
   (2, .ADD .s1 .s1 .a5), (2, .SLLI .s0 .s0 1), (2, .ADDI .tp .tp (.int64 (-1)))]

/-- Unpack ALU ops of `divsteps_swar_15` (`0x732..0x755`, 36 B). -/
noncomputable def ecdhDsUnpackOps : List (Nat × Operation) :=
  [(4, .LUI .a5 (.int64 0x60000)), (4, .LUI .a4 (.int64 6)),
   (4, .ADD .a3 .s0 .a4), (2, .SLLI .a3 .a3 16), (2, .SRLI .a3 .a3 16),
   (2, .SUB .a3 .a3 .a4), (2, .SUB .s0 .s0 .a3), (2, .ADD .s0 .s0 .a5),
   (2, .SRLI .s0 .s0 16), (2, .SUB .s0 .s0 .a4),
   (2, .ADD .a5 .x0 .s1), (2, .SLLI .a5 .a5 16), (2, .SRAI .a5 .a5 16),
   (2, .SUB .s1 .s1 .a5), (2, .SRAI .s1 .s1 16)]

/-- Loop leakage of `divsteps_swar_15` for `n` remaining iterations. -/
noncomputable def ecdhDsLoopLeak : Nat → LeakTrace 32
  | 0 => []
  | k + 1 =>
    aluBlockLeak 0#32 0x6f0 ecdhDsStepOps ++
    [.fetch 0x72e#32 4, .branch (decide (k ≠ 0))] ++
    ecdhDsLoopLeak k

/-- Full `CtProfile.bao1x` leakage of `divsteps_swar_15` (`0x6e8..0x756`). -/
noncomputable def ecdhDsSwar15Leak (ra : BitVec 32) : LeakTrace 32 :=
  aluBlockLeak 0#32 0x6e8 ecdhDsProOps ++
  ecdhDsLoopLeak 15 ++
  aluBlockLeak 0#32 0x732 ecdhDsUnpackOps ++
  [.fetch 0x756#32 2, .jalr (ra &&& ~~~1#32)]

private theorem evalAluOps_ecdhDsPro (rf : RegFile 32) :
    let rf' := evalAluOps rf ecdhDsProOps
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 ∧ rf'.get .a2 = rf.get .a2 ∧
    rf'.get .s0 = 0x00000001#32 ∧ rf'.get .s1 = 0x00010000#32 ∧ rf'.get .tp = 15#32 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra ∧
    rf'.get .t0 = rf.get .t0 ∧ rf'.get .t1 = rf.get .t1 ∧
    rf'.get .x26 = rf.get .x26 ∧ rf'.get .x27 = rf.get .x27 := by
  cases rf
  have h1 : (0#32 + (1 : Int64).toBitVec.setWidth 32) = 0x00000001#32 := by decide
  have h2 : ((16 : Int64).toBitVec.setWidth 32) <<< 12 = 0x00010000#32 := by decide
  have h3 : (0#32 + (15 : Int64).toBitVec.setWidth 32) = 15#32 := by decide
  dsimp only [ecdhDsProOps, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  rw [h1, h2, h3]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalAluOps_ecdhDsStepA (rf : RegFile 32) :
    let gOdd := (rf.get .a2 <<< 31).sshiftRight 31
    let swap := (rf.get .a0).sshiftRight 31 &&& gOdd
    let rf' := evalAluOps rf
      [(4, .SLLI .a3 .a2 31), (4, .SRAI .a4 .a0 31), (2, .SRAI .a3 .a3 31),
       (2, .AND .a4 .a4 .a3), (2, .XOR .a0 .a0 .a4), (2, .ADDI .a0 .a0 (.int64 (-1)))]
    rf'.get .a0 = (rf.get .a0 ^^^ swap) - 1#32 ∧
    rf'.get .a1 = rf.get .a1 ∧ rf'.get .a2 = rf.get .a2 ∧
    rf'.get .a3 = gOdd ∧ rf'.get .a4 = swap ∧
    rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧ rf'.get .tp = rf.get .tp ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra ∧
    rf'.get .t0 = rf.get .t0 ∧ rf'.get .t1 = rf.get .t1 ∧
    rf'.get .x26 = rf.get .x26 ∧ rf'.get .x27 = rf.get .x27 := by
  cases rf
  have hsub : ∀ x : BitVec 32, x + (-1 : Int64).toBitVec.setWidth 32 = x - 1#32 := fun x => by
    wnf_bv
  dsimp only [evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  rw [hsub]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalAluOps_ecdhDsStepB (rf : RegFile 32) :
    let f0 := rf.get .a1; let g0 := rf.get .a2
    let gOdd := rf.get .a3; let swap := rf.get .a4
    let deltaF := ((f0 &&& gOdd) ^^^ swap) - swap
    let rf' := evalAluOps rf
      [(4, .AND .a5 .a1 .a3), (2, .XOR .a5 .a5 .a4), (2, .SUB .a5 .a5 .a4),
       (4, .XOR .gp .a1 .a2), (4, .AND .gp .gp .a4), (4, .XOR .a1 .a1 .gp),
       (2, .ADD .a2 .a2 .a5), (2, .SRAI .a2 .a2 1)]
    rf'.get .a0 = rf.get .a0 ∧
    rf'.get .a1 = f0 ^^^ ((f0 ^^^ g0) &&& swap) ∧
    rf'.get .a2 = (g0 + deltaF).sshiftRight 1 ∧
    rf'.get .a3 = gOdd ∧ rf'.get .a4 = swap ∧
    rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧ rf'.get .tp = rf.get .tp ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra ∧
    rf'.get .t0 = rf.get .t0 ∧ rf'.get .t1 = rf.get .t1 ∧
    rf'.get .x26 = rf.get .x26 ∧ rf'.get .x27 = rf.get .x27 := by
  cases rf
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalAluOps_ecdhDsStepC1 (rf : RegFile 32) :
    let uv := rf.get .s0; let gOdd := rf.get .a3; let swap := rf.get .a4
    let rf' := evalAluOps rf
      [(4, .AND .a5 .s0 .a3), (2, .XOR .a5 .a5 .a4), (2, .SUB .a5 .a5 .a4),
       (4, .XOR .a3 .s0 .s1), (2, .AND .a3 .a3 .a4)]
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 ∧ rf'.get .a2 = rf.get .a2 ∧
    rf'.get .a3 = (uv ^^^ rf.get .s1) &&& swap ∧
    rf'.get .a5 = ((uv &&& gOdd) ^^^ swap) - swap ∧
    rf'.get .s0 = uv ∧ rf'.get .s1 = rf.get .s1 ∧ rf'.get .tp = rf.get .tp ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra ∧
    rf'.get .t0 = rf.get .t0 ∧ rf'.get .t1 = rf.get .t1 ∧
    rf'.get .x26 = rf.get .x26 ∧ rf'.get .x27 = rf.get .x27 := by
  cases rf
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalAluOps_ecdhDsStepC2 (rf : RegFile 32) :
    let rf' := evalAluOps rf
      [(2, .XOR .s0 .s0 .a3), (2, .ADD .s1 .s1 .a5),
       (2, .SLLI .s0 .s0 1), (2, .ADDI .tp .tp (.int64 (-1)))]
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 ∧ rf'.get .a2 = rf.get .a2 ∧
    rf'.get .s0 = (rf.get .s0 ^^^ rf.get .a3) <<< 1 ∧
    rf'.get .s1 = rf.get .s1 + rf.get .a5 ∧
    rf'.get .tp = rf.get .tp + (-1 : Int64).toBitVec.setWidth 32 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra ∧
    rf'.get .t0 = rf.get .t0 ∧ rf'.get .t1 = rf.get .t1 ∧
    rf'.get .x26 = rf.get .x26 ∧ rf'.get .x27 = rf.get .x27 := by
  cases rf
  dsimp only [evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalAluOps_ecdhDsStepC (rf : RegFile 32) :
    let uv := rf.get .s0; let qr := rf.get .s1
    let gOdd := rf.get .a3; let swap := rf.get .a4
    let deltaU := ((uv &&& gOdd) ^^^ swap) - swap
    let rf' := evalAluOps rf
      [(4, .AND .a5 .s0 .a3), (2, .XOR .a5 .a5 .a4), (2, .SUB .a5 .a5 .a4),
       (4, .XOR .a3 .s0 .s1), (2, .AND .a3 .a3 .a4), (2, .XOR .s0 .s0 .a3),
       (2, .ADD .s1 .s1 .a5), (2, .SLLI .s0 .s0 1), (2, .ADDI .tp .tp (.int64 (-1)))]
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 ∧ rf'.get .a2 = rf.get .a2 ∧
    rf'.get .s0 = (uv ^^^ ((uv ^^^ qr) &&& swap)) <<< 1 ∧
    rf'.get .s1 = qr + deltaU ∧
    rf'.get .tp = rf.get .tp + (-1 : Int64).toBitVec.setWidth 32 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra ∧
    rf'.get .t0 = rf.get .t0 ∧ rf'.get .t1 = rf.get .t1 ∧
    rf'.get .x26 = rf.get .x26 ∧ rf'.get .x27 = rf.get .x27 := by
  have hsp :
      ([(4, .AND .a5 .s0 .a3), (2, .XOR .a5 .a5 .a4), (2, .SUB .a5 .a5 .a4),
       (4, .XOR .a3 .s0 .s1), (2, .AND .a3 .a3 .a4), (2, .XOR .s0 .s0 .a3),
       (2, .ADD .s1 .s1 .a5), (2, .SLLI .s0 .s0 1), (2, .ADDI .tp .tp (.int64 (-1)))] :
        List (Nat × Operation)) =
      [(4, .AND .a5 .s0 .a3), (2, .XOR .a5 .a5 .a4), (2, .SUB .a5 .a5 .a4),
       (4, .XOR .a3 .s0 .s1), (2, .AND .a3 .a3 .a4)] ++
      [(2, .XOR .s0 .s0 .a3), (2, .ADD .s1 .s1 .a5),
       (2, .SLLI .s0 .s0 1), (2, .ADDI .tp .tp (.int64 (-1)))] := rfl
  dsimp only
  rw [hsp, evalAluOps_append]
  have h1 := evalAluOps_ecdhDsStepC1 rf
  dsimp only at h1
  have h2 := evalAluOps_ecdhDsStepC2 (evalAluOps rf
      [(4, .AND .a5 .s0 .a3), (2, .XOR .a5 .a5 .a4), (2, .SUB .a5 .a5 .a4),
       (4, .XOR .a3 .s0 .s1), (2, .AND .a3 .a3 .a4)])
  dsimp only at h2
  exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
    by rw [h2.2.2.2.1, h1.2.2.2.1, h1.2.2.2.2.2.1],
    by rw [h2.2.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.2.1],
    by rw [h2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1],
    h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem evalAluOps_ecdhDsStep (rf : RegFile 32) :
    let st := divstep2SwarStep ⟨rf.get .a0, rf.get .a1, rf.get .a2, rf.get .s0, rf.get .s1⟩
    let rf' := evalAluOps rf ecdhDsStepOps
    rf'.get .a0 = st.m ∧ rf'.get .a1 = st.f0 ∧ rf'.get .a2 = st.g0 ∧
    rf'.get .s0 = st.uv ∧ rf'.get .s1 = st.qr ∧
    rf'.get .tp = rf.get .tp + (-1 : Int64).toBitVec.setWidth 32 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra ∧
    rf'.get .t0 = rf.get .t0 ∧ rf'.get .t1 = rf.get .t1 ∧
    rf'.get .x26 = rf.get .x26 ∧ rf'.get .x27 = rf.get .x27 := by
  have hsp : ecdhDsStepOps =
      [(4, .SLLI .a3 .a2 31), (4, .SRAI .a4 .a0 31), (2, .SRAI .a3 .a3 31),
       (2, .AND .a4 .a4 .a3), (2, .XOR .a0 .a0 .a4), (2, .ADDI .a0 .a0 (.int64 (-1)))] ++
      [(4, .AND .a5 .a1 .a3), (2, .XOR .a5 .a5 .a4), (2, .SUB .a5 .a5 .a4),
       (4, .XOR .gp .a1 .a2), (4, .AND .gp .gp .a4), (4, .XOR .a1 .a1 .gp),
       (2, .ADD .a2 .a2 .a5), (2, .SRAI .a2 .a2 1)] ++
      [(4, .AND .a5 .s0 .a3), (2, .XOR .a5 .a5 .a4), (2, .SUB .a5 .a5 .a4),
       (4, .XOR .a3 .s0 .s1), (2, .AND .a3 .a3 .a4), (2, .XOR .s0 .s0 .a3),
       (2, .ADD .s1 .s1 .a5), (2, .SLLI .s0 .s0 1), (2, .ADDI .tp .tp (.int64 (-1)))] := rfl
  dsimp only [divstep2SwarStep]
  rw [hsp, evalAluOps_append, evalAluOps_append]
  have hA := evalAluOps_ecdhDsStepA rf
  dsimp only at hA
  let rf1 := evalAluOps rf
    [(4, .SLLI .a3 .a2 31), (4, .SRAI .a4 .a0 31), (2, .SRAI .a3 .a3 31),
     (2, .AND .a4 .a4 .a3), (2, .XOR .a0 .a0 .a4), (2, .ADDI .a0 .a0 (.int64 (-1)))]
  have hB := evalAluOps_ecdhDsStepB rf1
  dsimp only at hB
  let rf2 := evalAluOps rf1
    [(4, .AND .a5 .a1 .a3), (2, .XOR .a5 .a5 .a4), (2, .SUB .a5 .a5 .a4),
     (4, .XOR .gp .a1 .a2), (4, .AND .gp .gp .a4), (4, .XOR .a1 .a1 .gp),
     (2, .ADD .a2 .a2 .a5), (2, .SRAI .a2 .a2 1)]
  have hC := evalAluOps_ecdhDsStepC rf2
  dsimp only at hC
  exact ⟨by rw [hC.1, hB.1, hA.1]; wnf_bv,
    by rw [hC.2.1, hB.2.1, hA.2.1, hA.2.2.1, hA.2.2.2.2.1],
    by rw [hC.2.2.1, hB.2.2.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1],
    by rw [hC.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2.1, hB.2.2.2.2.2.2.1,
           hA.2.2.2.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2.1],
    by rw [hC.2.2.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2.1, hB.2.2.2.2.2.2.1,
           hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2.1],
    by rw [hC.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.1],
    by rw [hC.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.1],
    by rw [hC.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.1],
    by rw [hC.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.1],
    by rw [hC.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.1],
    by rw [hC.2.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.1],
    by rw [hC.2.2.2.2.2.2.2.2.2.2.2, hB.2.2.2.2.2.2.2.2.2.2.2.2.2, hA.2.2.2.2.2.2.2.2.2.2.2.2.2]⟩

private theorem evalAluOps_ecdhDsUnpackA (rf : RegFile 32) :
    let rf' := evalAluOps rf
      [(4, .LUI .a5 (.int64 0x60000)), (4, .LUI .a4 (.int64 6)),
       (4, .ADD .a3 .s0 .a4), (2, .SLLI .a3 .a3 16), (2, .SRLI .a3 .a3 16),
       (2, .SUB .a3 .a3 .a4)]
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 ∧ rf'.get .a2 = rf.get .a2 ∧
    rf'.get .a3 = (unpackBiasedUV (rf.get .s0)).1 ∧ rf'.get .a4 = 0x00006000#32 ∧
    rf'.get .a5 = 0x60000000#32 ∧ rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra ∧
    rf'.get .t0 = rf.get .t0 ∧ rf'.get .t1 = rf.get .t1 ∧
    rf'.get .x26 = rf.get .x26 ∧ rf'.get .x27 = rf.get .x27 := by
  cases rf
  have hbias : ((6 : Int64).toBitVec.setWidth 32) <<< 12 = 0x00006000#32 := by decide
  have hbiasHi : ((0x60000 : Int64).toBitVec.setWidth 32) <<< 12 = 0x60000000#32 := by decide
  dsimp only [evalAluOps, evalAluOp32, RegFile.get, RegFile.set, unpackBiasedUV]
  rw [hbias, hbiasHi]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalAluOps_ecdhDsUnpackB (rf : RegFile 32) :
    let rf' := evalAluOps rf
      [(2, .SUB .s0 .s0 .a3), (2, .ADD .s0 .s0 .a5), (2, .SRLI .s0 .s0 16),
       (2, .SUB .s0 .s0 .a4), (2, .ADD .a5 .x0 .s1), (2, .SLLI .a5 .a5 16),
       (2, .SRAI .a5 .a5 16), (2, .SUB .s1 .s1 .a5), (2, .SRAI .s1 .s1 16)]
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 ∧ rf'.get .a2 = rf.get .a2 ∧
    rf'.get .a3 = rf.get .a3 ∧
    rf'.get .s0 = ((rf.get .s0 - rf.get .a3 + rf.get .a5).ushiftRight 16) - rf.get .a4 ∧
    rf'.get .a5 = (unpackSignedQR (rf.get .s1)).1 ∧
    rf'.get .s1 = (unpackSignedQR (rf.get .s1)).2 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra ∧
    rf'.get .t0 = rf.get .t0 ∧ rf'.get .t1 = rf.get .t1 ∧
    rf'.get .x26 = rf.get .x26 ∧ rf'.get .x27 = rf.get .x27 := by
  cases rf
  dsimp only [evalAluOps, evalAluOp32, RegFile.get, RegFile.set, unpackSignedQR]
  rw [BitVec.zero_add]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalAluOps_ecdhDsUnpack (rf : RegFile 32) :
    let rf' := evalAluOps rf ecdhDsUnpackOps
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 ∧ rf'.get .a2 = rf.get .a2 ∧
    rf'.get .a3 = (unpackBiasedUV (rf.get .s0)).1 ∧
    rf'.get .s0 = (unpackBiasedUV (rf.get .s0)).2 ∧
    rf'.get .a5 = (unpackSignedQR (rf.get .s1)).1 ∧
    rf'.get .s1 = (unpackSignedQR (rf.get .s1)).2 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra ∧
    rf'.get .t0 = rf.get .t0 ∧ rf'.get .t1 = rf.get .t1 ∧
    rf'.get .x26 = rf.get .x26 ∧ rf'.get .x27 = rf.get .x27 := by
  have hsp : ecdhDsUnpackOps =
      [(4, .LUI .a5 (.int64 0x60000)), (4, .LUI .a4 (.int64 6)),
       (4, .ADD .a3 .s0 .a4), (2, .SLLI .a3 .a3 16), (2, .SRLI .a3 .a3 16),
       (2, .SUB .a3 .a3 .a4)] ++
      [(2, .SUB .s0 .s0 .a3), (2, .ADD .s0 .s0 .a5), (2, .SRLI .s0 .s0 16),
       (2, .SUB .s0 .s0 .a4), (2, .ADD .a5 .x0 .s1), (2, .SLLI .a5 .a5 16),
       (2, .SRAI .a5 .a5 16), (2, .SUB .s1 .s1 .a5), (2, .SRAI .s1 .s1 16)] := rfl
  rw [hsp, evalAluOps_append]
  have hA := evalAluOps_ecdhDsUnpackA rf
  dsimp only at hA
  have hB := evalAluOps_ecdhDsUnpackB (evalAluOps rf
      [(4, .LUI .a5 (.int64 0x60000)), (4, .LUI .a4 (.int64 6)),
       (4, .ADD .a3 .s0 .a4), (2, .SLLI .a3 .a3 16), (2, .SRLI .a3 .a3 16),
       (2, .SUB .a3 .a3 .a4)])
  dsimp only at hB
  exact ⟨hB.1.trans hA.1, hB.2.1.trans hA.2.1, hB.2.2.1.trans hA.2.2.1,
    hB.2.2.2.1.trans hA.2.2.2.1,
    by rw [hB.2.2.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2.1]; rfl,
    by rw [hB.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.1],
    by rw [hB.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.1],
    hB.2.2.2.2.2.2.2.1.trans hA.2.2.2.2.2.2.2.2.1,
    hB.2.2.2.2.2.2.2.2.1.trans hA.2.2.2.2.2.2.2.2.2.1,
    hB.2.2.2.2.2.2.2.2.2.1.trans hA.2.2.2.2.2.2.2.2.2.2.1,
    hB.2.2.2.2.2.2.2.2.2.2.1.trans hA.2.2.2.2.2.2.2.2.2.2.2.1,
    hB.2.2.2.2.2.2.2.2.2.2.2.1.trans hA.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hB.2.2.2.2.2.2.2.2.2.2.2.2.trans hA.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Sub-blocks of `ecdhDsStepOps` (each `≤ 6` ops so `decide +kernel` runs in < 0.2s). -/
noncomputable def ecdhDsStepOpsA : List (Nat × Operation) :=
  [(4, .SLLI .a3 .a2 31), (4, .SRAI .a4 .a0 31), (2, .SRAI .a3 .a3 31),
   (2, .AND .a4 .a4 .a3), (2, .XOR .a0 .a0 .a4), (2, .ADDI .a0 .a0 (.int64 (-1)))]

noncomputable def ecdhDsStepOpsB1 : List (Nat × Operation) :=
  [(4, .AND .a5 .a1 .a3), (2, .XOR .a5 .a5 .a4), (2, .SUB .a5 .a5 .a4),
   (4, .XOR .gp .a1 .a2), (4, .AND .gp .gp .a4)]

noncomputable def ecdhDsStepOpsB2 : List (Nat × Operation) :=
  [(4, .XOR .a1 .a1 .gp), (2, .ADD .a2 .a2 .a5), (2, .SRAI .a2 .a2 1)]

noncomputable def ecdhDsStepOpsC1 : List (Nat × Operation) :=
  [(4, .AND .a5 .s0 .a3), (2, .XOR .a5 .a5 .a4), (2, .SUB .a5 .a5 .a4),
   (4, .XOR .a3 .s0 .s1), (2, .AND .a3 .a3 .a4)]

noncomputable def ecdhDsStepOpsC2 : List (Nat × Operation) :=
  [(2, .XOR .s0 .s0 .a3), (2, .ADD .s1 .s1 .a5),
   (2, .SLLI .s0 .s0 1), (2, .ADDI .tp .tp (.int64 (-1)))]

noncomputable def ecdhDsUnpackOpsA : List (Nat × Operation) :=
  [(4, .LUI .a5 (.int64 0x60000)), (4, .LUI .a4 (.int64 6)),
   (4, .ADD .a3 .s0 .a4), (2, .SLLI .a3 .a3 16), (2, .SRLI .a3 .a3 16),
   (2, .SUB .a3 .a3 .a4)]

noncomputable def ecdhDsUnpackOpsB1 : List (Nat × Operation) :=
  [(2, .SUB .s0 .s0 .a3), (2, .ADD .s0 .s0 .a5), (2, .SRLI .s0 .s0 16),
   (2, .SUB .s0 .s0 .a4), (2, .ADD .a5 .x0 .s1)]

noncomputable def ecdhDsUnpackOpsB2 : List (Nat × Operation) :=
  [(2, .SLLI .a5 .a5 16), (2, .SRAI .a5 .a5 16),
   (2, .SUB .s1 .s1 .a5), (2, .SRAI .s1 .s1 16)]

private theorem ecdhDs_step_block {d : MachineData 32} {tr : LeakTrace 32}
    {post : MachineStateCT 32 → Prop}
    (hcont : ∀ rf1 : RegFile 32, rf1 = evalAluOps d.regs ecdhDsStepOps →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32) post
        ⟨⟨{ d with regs := rf1 }, pcAt 0#32 0x72e⟩,
          tr ++ aluBlockLeak 0#32 0x6f0 ecdhDsStepOps⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32) post
      ⟨⟨d, pcAt 0#32 0x6f0⟩, tr⟩ := by
  refine ecdh_aluBlock_step (byteLen := 16) ecdhDsStepOpsA
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine ecdh_aluBlock_step (byteLen := 16) ecdhDsStepOpsB1
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine ecdh_aluBlock_step (byteLen := 8) ecdhDsStepOpsB2
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine ecdh_aluBlock_step (byteLen := 14) ecdhDsStepOpsC1
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine ecdh_aluBlock_step (byteLen := 8) ecdhDsStepOpsC2
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hrfEq : evalAluOps (evalAluOps (evalAluOps (evalAluOps (evalAluOps d.regs
      ecdhDsStepOpsA) ecdhDsStepOpsB1) ecdhDsStepOpsB2) ecdhDsStepOpsC1) ecdhDsStepOpsC2 =
      evalAluOps d.regs ecdhDsStepOps := by
    have hsp : ecdhDsStepOps =
        ecdhDsStepOpsA ++ ecdhDsStepOpsB1 ++ ecdhDsStepOpsB2 ++ ecdhDsStepOpsC1 ++
          ecdhDsStepOpsC2 := rfl
    rw [hsp, evalAluOps_append, evalAluOps_append, evalAluOps_append, evalAluOps_append]
  have hlkEq : tr ++ aluBlockLeak 0#32 0x6f0 ecdhDsStepOpsA ++
      aluBlockLeak 0#32 (0x6f0 + blockByteSize ecdhDsStepOpsA) ecdhDsStepOpsB1 ++
      aluBlockLeak 0#32 (0x6f0 + blockByteSize ecdhDsStepOpsA + blockByteSize ecdhDsStepOpsB1)
        ecdhDsStepOpsB2 ++
      aluBlockLeak 0#32 (0x6f0 + blockByteSize ecdhDsStepOpsA + blockByteSize ecdhDsStepOpsB1 +
        blockByteSize ecdhDsStepOpsB2) ecdhDsStepOpsC1 ++
      aluBlockLeak 0#32 (0x6f0 + blockByteSize ecdhDsStepOpsA + blockByteSize ecdhDsStepOpsB1 +
        blockByteSize ecdhDsStepOpsB2 + blockByteSize ecdhDsStepOpsC1) ecdhDsStepOpsC2 =
      tr ++ aluBlockLeak 0#32 0x6f0 ecdhDsStepOps := by
    dsimp only [ecdhDsStepOps, ecdhDsStepOpsA, ecdhDsStepOpsB1, ecdhDsStepOpsB2,
      ecdhDsStepOpsC1, ecdhDsStepOpsC2, aluBlockLeak, blockByteSize]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hpcEq : 0x6f0 + blockByteSize ecdhDsStepOpsA + blockByteSize ecdhDsStepOpsB1 +
      blockByteSize ecdhDsStepOpsB2 + blockByteSize ecdhDsStepOpsC1 +
      blockByteSize ecdhDsStepOpsC2 = 0x72e := rfl
  rw [hrfEq, hlkEq, hpcEq]
  exact hcont _ rfl

private theorem divstep2SwarN_one' (st : SwarRegState) :
    divstep2SwarN 1 st = divstep2SwarStep st := rfl

private theorem divstep2SwarN_succ' (k : Nat) (st : SwarRegState) :
    divstep2SwarN (k + 1) st = divstep2SwarN k (divstep2SwarStep st) :=
  divstep2SwarN.eq_2 st k

private theorem divstepsSwarHalf_fields' (k : Nat) (m f0 g0 : BitVec 32) :
    let st := divstep2SwarN k ⟨m, f0, g0, 0x00000001#32, 0x00010000#32⟩
    let out := divstepsSwarHalf k m f0 g0
    st.m = out.m ∧ st.f0 = out.f0 ∧ st.g0 = out.g0 ∧
    (unpackBiasedUV st.uv).1 = out.u ∧ (unpackBiasedUV st.uv).2 = out.v ∧
    (unpackSignedQR st.qr).1 = out.q ∧ (unpackSignedQR st.qr).2 = out.r :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ecdhDs_loop_spec :
    ∀ (k : Nat), k < 15 → ∀ (d : MachineData 32) (tr : LeakTrace 32),
      d.regs.get .tp = BitVec.ofNat 32 (k + 1) →
      let stN := divstep2SwarN (k + 1)
        ⟨d.regs.get .a0, d.regs.get .a1, d.regs.get .a2, d.regs.get .s0, d.regs.get .s1⟩
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
        (fun st =>
          st.ms.pc = pcAt 0#32 0x732 ∧ st.ms.data.dmem = d.dmem ∧
          st.ms.data.regs.get .a0 = stN.m ∧ st.ms.data.regs.get .a1 = stN.f0 ∧
          st.ms.data.regs.get .a2 = stN.g0 ∧ st.ms.data.regs.get .s0 = stN.uv ∧
          st.ms.data.regs.get .s1 = stN.qr ∧ st.ms.data.regs.get .sp = d.regs.get .sp ∧
          st.ms.data.regs.get .ra = d.regs.get .ra ∧ st.ms.data.regs.get .t0 = d.regs.get .t0 ∧
          st.ms.data.regs.get .t1 = d.regs.get .t1 ∧ st.ms.data.regs.get .x26 = d.regs.get .x26 ∧
          st.ms.data.regs.get .x27 = d.regs.get .x27 ∧
          st.leak = tr ++ ecdhDsLoopLeak (k + 1))
        ⟨⟨d, pcAt 0#32 0x6f0⟩, tr⟩ := by
  have hdBne : decodeAt ecdhImg 0x72e = some (4, ⟨.BNE .tp .x0 (.int64 (-62))⟩) :=
    ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)
  intro k
  induction k with
  | zero =>
    intro _ d tr htp
    refine ecdhDs_step_block fun rf1 hrf1 => ?_
    have hst := evalAluOps_ecdhDsStep d.regs
    rw [← hrf1] at hst
    have htp1 : rf1.get .tp = 0#32 := by
      rw [hst.2.2.2.2.2.1, htp]
      decide
    have hnt : (rf1.get .tp != rf1.get .x0) = false := by
      rw [htp1, RegFile.get_x0]
      decide
    refine reloc_bne_step (off := 0x72e) (sz := 4) (rs1 := .tp) (rs2 := .x0) (delta := -62)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      hdBne (fun h => by rw [hnt] at h; cases h) (fun h => by rw [hnt] at h; cases h)
      (fun h => by rw [hnt] at h; cases h) ?_
    dsimp only
    rw [hnt]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine .done _ ⟨rfl, rfl,
      hst.1.trans (congrArg SwarRegState.m (divstep2SwarN_one' _).symm),
      hst.2.1.trans (congrArg SwarRegState.f0 (divstep2SwarN_one' _).symm),
      hst.2.2.1.trans (congrArg SwarRegState.g0 (divstep2SwarN_one' _).symm),
      hst.2.2.2.1.trans (congrArg SwarRegState.uv (divstep2SwarN_one' _).symm),
      hst.2.2.2.2.1.trans (congrArg SwarRegState.qr (divstep2SwarN_one' _).symm),
      hst.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.2.1,
      hst.2.2.2.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.2.2.2, ?_⟩
    dsimp only [ecdhDsLoopLeak]
    simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]
    rfl
  | succ j ih =>
    intro hlt d tr htp
    refine ecdhDs_step_block fun rf1 hrf1 => ?_
    have hst := evalAluOps_ecdhDsStep d.regs
    rw [← hrf1] at hst
    have htp1 : rf1.get .tp = BitVec.ofNat 32 (j + 1) := by
      rw [hst.2.2.2.2.2.1, htp]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, show ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 from rfl,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    have ht : (rf1.get .tp != rf1.get .x0) = true := by
      rw [htp1, RegFile.get_x0]
      simp only [bne_iff_ne, ne_eq]
      intro h
      have := congrArg BitVec.toNat h
      simp [BitVec.toNat_ofNat] at this
      omega
    refine reloc_bne_step (off := 0x72e) (sz := 4) (rs1 := .tp) (rs2 := .x0) (delta := -62)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      hdBne (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
    dsimp only
    rw [ht]
    simp only [↓reduceIte]
    have hback : pcAt 0#32 (((0x72e : Nat) : Int) + (-62 : Int64).toInt).toNat =
        pcAt 0#32 0x6f0 := by unfold pcAt; decide
    rw [hback]
    have hrec := ih (by omega) { d with regs := rf1 }
      (tr ++ aluBlockLeak 0#32 0x6f0 ecdhDsStepOps ++ [.fetch (0#32 + 0x72e#32) 4, .branch true])
      htp1
    refine eventually_trans _ _ _ _ hrec fun st
        ⟨hpc, hdm, ha0, ha1, ha2, hs0, hs1, hsp, hra, ht0, ht1, hx26, hx27, hlk⟩ => ?_
    have hst1 : (⟨rf1.get .a0, rf1.get .a1, rf1.get .a2, rf1.get .s0, rf1.get .s1⟩ :
        SwarRegState) =
        divstep2SwarStep ⟨d.regs.get .a0, d.regs.get .a1, d.regs.get .a2,
          d.regs.get .s0, d.regs.get .s1⟩ := by
      rw [hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1]
    rw [hst1] at ha0 ha1 ha2 hs0 hs1
    refine .done _ ⟨hpc, hdm,
      ha0.trans (congrArg SwarRegState.m (divstep2SwarN_succ' (j + 1) _).symm),
      ha1.trans (congrArg SwarRegState.f0 (divstep2SwarN_succ' (j + 1) _).symm),
      ha2.trans (congrArg SwarRegState.g0 (divstep2SwarN_succ' (j + 1) _).symm),
      hs0.trans (congrArg SwarRegState.uv (divstep2SwarN_succ' (j + 1) _).symm),
      hs1.trans (congrArg SwarRegState.qr (divstep2SwarN_succ' (j + 1) _).symm),
      hsp.trans hst.2.2.2.2.2.2.1, hra.trans hst.2.2.2.2.2.2.2.1,
      ht0.trans hst.2.2.2.2.2.2.2.2.1, ht1.trans hst.2.2.2.2.2.2.2.2.2.1,
      hx26.trans hst.2.2.2.2.2.2.2.2.2.2.1, hx27.trans hst.2.2.2.2.2.2.2.2.2.2.2, ?_⟩
    rw [hlk]
    dsimp only [ecdhDsLoopLeak]
    simp only [Nat.succ_ne_zero, ne_eq, not_false_eq_true, decide_true,
      List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]

/-- **`divsteps_swar_15` (`0x6e8`) CT Spec:** computes exact `divstepsSwarHalf 15` over
`(a0, a1, a2) = (m, f0, g0)` returning `(a0, a1, a2, a3, s0, a5, s1) = (m', f0', g0', u, v, q, r)`
while preserving `dmem, sp, ra, t0, t1, x26, x27`. -/
theorem ecdh_divstepsSwar15_spec {d : MachineData 32} {tr : LeakTrace 32} :
    let out := divstepsSwarHalf 15 (d.regs.get .a0) (d.regs.get .a1) (d.regs.get .a2)
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.dmem = d.dmem ∧
        st.ms.data.regs.get .a0 = out.m ∧ st.ms.data.regs.get .a1 = out.f0 ∧
        st.ms.data.regs.get .a2 = out.g0 ∧ st.ms.data.regs.get .a3 = out.u ∧
        st.ms.data.regs.get .s0 = out.v ∧ st.ms.data.regs.get .a5 = out.q ∧
        st.ms.data.regs.get .s1 = out.r ∧ st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧ st.ms.data.regs.get .t0 = d.regs.get .t0 ∧
        st.ms.data.regs.get .t1 = d.regs.get .t1 ∧ st.ms.data.regs.get .x26 = d.regs.get .x26 ∧
        st.ms.data.regs.get .x27 = d.regs.get .x27 ∧
        st.leak = tr ++ ecdhDsSwar15Leak (d.regs.get .ra))
      ⟨⟨d, pcAt 0x6e8#32 0⟩, tr⟩ := by
  have hpc0 : pcAt 0x6e8#32 0 = pcAt 0#32 0x6e8 := by unfold pcAt; simp
  rw [hpc0]
  refine ecdh_aluBlock_step (byteLen := 8) ecdhDsProOps
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hpro := evalAluOps_ecdhDsPro d.regs
  have hlp := ecdhDs_loop_spec 14 (by decide)
    { d with regs := evalAluOps d.regs ecdhDsProOps }
    (tr ++ aluBlockLeak 0#32 0x6e8 ecdhDsProOps) hpro.2.2.2.2.2.1
  refine eventually_trans _ _ _ _ hlp fun st1
      ⟨hpc1, hdm1, ha01, ha11, ha21, hs01, hs11, hsp1, hra1, ht01, ht11, hx261, hx271, hlk1⟩ => ?_
  rcases st1 with ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩
  dsimp only at hpc1 hdm1 ha01 ha11 ha21 hs01 hs11 hsp1 hra1 ht01 ht11 hx261 hx271 hlk1
  subst hpc1 hdm1 hlk1
  refine ecdh_aluBlock_step (byteLen := 18) ecdhDsUnpackOpsA
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine ecdh_aluBlock_step (byteLen := 10) ecdhDsUnpackOpsB1
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine ecdh_aluBlock_step (byteLen := 8) ecdhDsUnpackOpsB2
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hrfU : evalAluOps (evalAluOps (evalAluOps rf1 ecdhDsUnpackOpsA) ecdhDsUnpackOpsB1)
      ecdhDsUnpackOpsB2 = evalAluOps rf1 ecdhDsUnpackOps := by
    have hsp : ecdhDsUnpackOps = ecdhDsUnpackOpsA ++ ecdhDsUnpackOpsB1 ++ ecdhDsUnpackOpsB2 := rfl
    rw [hsp, evalAluOps_append, evalAluOps_append]
  have hlkU : (tr ++ aluBlockLeak 0#32 0x6e8 ecdhDsProOps ++ ecdhDsLoopLeak 15) ++
      aluBlockLeak 0#32 0x732 ecdhDsUnpackOpsA ++
      aluBlockLeak 0#32 (0x732 + blockByteSize ecdhDsUnpackOpsA) ecdhDsUnpackOpsB1 ++
      aluBlockLeak 0#32 (0x732 + blockByteSize ecdhDsUnpackOpsA +
        blockByteSize ecdhDsUnpackOpsB1) ecdhDsUnpackOpsB2 =
      (tr ++ aluBlockLeak 0#32 0x6e8 ecdhDsProOps ++ ecdhDsLoopLeak 15) ++
        aluBlockLeak 0#32 0x732 ecdhDsUnpackOps := by
    dsimp only [ecdhDsUnpackOps, ecdhDsUnpackOpsA, ecdhDsUnpackOpsB1, ecdhDsUnpackOpsB2,
      aluBlockLeak, blockByteSize]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have h756 : 0x732 + blockByteSize ecdhDsUnpackOpsA + blockByteSize ecdhDsUnpackOpsB1 +
      blockByteSize ecdhDsUnpackOpsB2 = 0x756 := rfl
  rw [hrfU, hlkU, h756]
  have hun := evalAluOps_ecdhDsUnpack rf1
  generalize hrf2 : evalAluOps rf1 ecdhDsUnpackOps = rf2 at hun ⊢
  clear hrf2
  refine reloc_ret_step (off := 0x756) (sz := 2)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)) ?_
  have hst0 : (⟨(evalAluOps d.regs ecdhDsProOps).get .a0,
      (evalAluOps d.regs ecdhDsProOps).get .a1, (evalAluOps d.regs ecdhDsProOps).get .a2,
      (evalAluOps d.regs ecdhDsProOps).get .s0, (evalAluOps d.regs ecdhDsProOps).get .s1⟩ :
      SwarRegState) =
      ⟨d.regs.get .a0, d.regs.get .a1, d.regs.get .a2, 0x00000001#32, 0x00010000#32⟩ := by
    rw [hpro.1, hpro.2.1, hpro.2.2.1, hpro.2.2.2.1, hpro.2.2.2.2.1]
  rw [hst0] at ha01 ha11 ha21 hs01 hs11
  have hf := divstepsSwarHalf_fields' 15 (d.regs.get .a0) (d.regs.get .a1) (d.regs.get .a2)
  dsimp only at hf
  have hraF : rf2.get .ra = d.regs.get .ra :=
    hun.2.2.2.2.2.2.2.2.1.trans (hra1.trans hpro.2.2.2.2.2.2.2.1)
  refine .done _ ⟨by rw [hraF], rfl,
    hun.1.trans (ha01.trans hf.1), hun.2.1.trans (ha11.trans hf.2.1),
    hun.2.2.1.trans (ha21.trans hf.2.2.1),
    hun.2.2.2.1.trans ((congrArg (fun x => (unpackBiasedUV x).1) hs01).trans hf.2.2.2.1),
    hun.2.2.2.2.1.trans ((congrArg (fun x => (unpackBiasedUV x).2) hs01).trans hf.2.2.2.2.1),
    hun.2.2.2.2.2.1.trans ((congrArg (fun x => (unpackSignedQR x).1) hs11).trans hf.2.2.2.2.2.1),
    hun.2.2.2.2.2.2.1.trans ((congrArg (fun x => (unpackSignedQR x).2) hs11).trans hf.2.2.2.2.2.2),
    hun.2.2.2.2.2.2.2.1.trans (hsp1.trans hpro.2.2.2.2.2.2.1), hraF,
    hun.2.2.2.2.2.2.2.2.2.1.trans (ht01.trans hpro.2.2.2.2.2.2.2.2.1),
    hun.2.2.2.2.2.2.2.2.2.2.1.trans (ht11.trans hpro.2.2.2.2.2.2.2.2.2.1),
    hun.2.2.2.2.2.2.2.2.2.2.2.1.trans (hx261.trans hpro.2.2.2.2.2.2.2.2.2.2.1),
    hun.2.2.2.2.2.2.2.2.2.2.2.2.trans (hx271.trans hpro.2.2.2.2.2.2.2.2.2.2.2), ?_⟩
  rw [hraF]
  dsimp only [ecdhDsSwar15Leak]
  simp only [List.append_assoc, BitVec.zero_add]

/-! ## 2. `divsteps_n` (`0x758..0x798`) -/

/-- Save-half-1 ALU ops of `divsteps_n` (`0x75e..0x765`, 8 B). -/
noncomputable def ecdhDsMidOps : List (Nat × Operation) :=
  [(2, .ADD .x26 .x0 .a3), (2, .ADD .x27 .x0 .s0),
   (2, .ADD .t0 .x0 .a5), (2, .ADD .t1 .x0 .s1)]

/-- Full `CtProfile.bao1x` leakage of `divsteps_n` (`0x758..0x798`). -/
noncomputable def ecdhDivstepsNLeak (sp0 ra : BitVec 32) : LeakTrace 32 :=
  [.fetch 0x758#32 2, .fetch 0x75a#32 2, .store (sp0 - 16#32) .W32,
   .fetch 0x75c#32 2, .jump] ++
  ecdhDsSwar15Leak 0x75e#32 ++
  aluBlockLeak 0#32 0x75e ecdhDsMidOps ++
  [.fetch 0x766#32 2, .jump] ++
  ecdhDsSwar15Leak 0x768#32 ++
  aluBlockLeak 0x768#32 0 dsMul2x2Ops ++
  [.fetch (0x768#32 + 44#32) 2, .load (sp0 - 16#32) .W32,
   .fetch (0x768#32 + 46#32) 2, .fetch (0x768#32 + 48#32) 2, .jalr (ra &&& ~~~1#32)]

private theorem evalAluOps_ecdhDsMid (rf : RegFile 32) :
    let rf' := evalAluOps rf ecdhDsMidOps
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 ∧ rf'.get .a2 = rf.get .a2 ∧
    rf'.get .x26 = rf.get .a3 ∧ rf'.get .x27 = rf.get .s0 ∧
    rf'.get .t0 = rf.get .a5 ∧ rf'.get .t1 = rf.get .s1 ∧
    rf'.get .sp = rf.get .sp := by
  cases rf
  dsimp only [ecdhDsMidOps, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  simp only [BitVec.zero_add]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

private theorem bv32_ofInt_mod_pow2 (n : Nat) (x : Int) (hn : n ≤ 32) :
    ((BitVec.ofInt 32 x).toNat : Int) % (2 ^ n : Int) = x % (2 ^ n : Int) := by
  rw [BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg x (by decide))]
  have hdvd : (2 ^ n : Int) ∣ (2 ^ 32 : Int) := ⟨(2 ^ (32 - n) : Int), by
    rw [← Int.pow_add]; congr 1; omega⟩
  exact Int.emod_emod_of_dvd x hdvd

private theorem divstep2_f0g0_mod (n b r : Nat) (s : DivstepState) (f0 g0 : BitVec 32)
    (hle : n + b ≤ 32) (hlo : -(2 ^ 30 : Int) + 2 * (n : Int) + (r : Int) ≤ s.m)
    (hhi : s.m ≤ (2 ^ 30 : Int) - 2 * (n : Int) - (r : Int))
    (hf0 : (f0.toNat : Int) % (2 ^ (n + b) : Int) = s.f % (2 ^ (n + b) : Int))
    (hg0 : (g0.toNat : Int) % (2 ^ (n + b) : Int) = s.g % (2 ^ (n + b) : Int)) :
    ((divstep2SwarN n ⟨BitVec.ofInt 32 s.m, f0, g0, packUV s.mat.u s.mat.v,
        packQR s.mat.q s.mat.r⟩).f0.toNat : Int) % (2 ^ b : Int) =
      (mDivstep2N n s).f % (2 ^ b : Int) ∧
    ((divstep2SwarN n ⟨BitVec.ofInt 32 s.m, f0, g0, packUV s.mat.u s.mat.v,
        packQR s.mat.q s.mat.r⟩).g0.toNat : Int) % (2 ^ b : Int) =
      (mDivstep2N n s).g % (2 ^ b : Int) ∧
    -(2 ^ 30 : Int) + (r : Int) ≤ (mDivstep2N n s).m ∧
    (mDivstep2N n s).m ≤ (2 ^ 30 : Int) - (r : Int) := by
  induction n generalizing s f0 g0 with
  | zero =>
    rw [Nat.zero_add] at hf0 hg0
    dsimp only [mDivstep2N, divstep2SwarN]
    refine ⟨hf0, hg0, ?_, ?_⟩ <;> (clear hf0 hg0; omega)
  | succ j ih =>
    have hmlo' : -(2 ^ 31 : Int) + 2 ≤ s.m := by clear hf0 hg0; omega
    have hmhi' : s.m < (2 ^ 31 : Int) - 2 := by clear hf0 hg0; omega
    let st0 : SwarRegState :=
      ⟨BitVec.ofInt 32 s.m, f0, g0, packUV s.mat.u s.mat.v, packQR s.mat.q s.mat.r⟩
    have h1 := divstep2SwarStep_preserves_pack s (j + 1 + b) (by clear hf0 hg0; omega)
      (by clear hf0 hg0; omega) hmlo' hmhi' f0 g0 hf0 hg0
    rcases hst : divstep2SwarStep st0 with ⟨m1, f1, g1, uv1, qr1⟩
    rw [hst] at h1
    rcases h1 with ⟨hm1', hf1, hg1, huv1, hqr1⟩
    dsimp only at hm1' hf1 hg1 huv1 hqr1
    have hmb : -(2 ^ 30 : Int) + 2 * (j : Int) + (r : Int) ≤ (mDivstep2Step s).m ∧
        (mDivstep2Step s).m ≤ (2 ^ 30 : Int) - 2 * (j : Int) - (r : Int) := by
      clear hf0 hg0 hf1 hg1 hm1' huv1 hqr1 hst
      unfold mDivstep2Step
      split <;> (try split) <;> (dsimp only; omega)
    have hsub : j + 1 + b - 1 = j + b := by clear hf0 hg0 hf1 hg1 hm1' huv1 hqr1 hst; omega
    rw [hsub] at hf1 hg1
    rw [mDivstep2N, divstep2SwarN, hst, hm1', huv1, hqr1]
    exact ih (mDivstep2Step s) f1 g1 (by clear hf0 hg0 hf1 hg1; omega) hmb.1 hmb.2 hf1 hg1

private theorem divsteps2x_bv_sound (k k2 : Nat) (hk1 : 1 ≤ k) (hk15 : k ≤ 15)
    (hk2 : k + k = k2) (m f g : Int) (hmLo : -10000 ≤ m) (hmHi : m ≤ 10000) :
    let o1 := divstepsSwarHalf k (BitVec.ofInt 32 m) (BitVec.ofInt 32 f) (BitVec.ofInt 32 g)
    let o2 := divstepsSwarHalf k o1.m o1.f0 o1.g0
    let s := mDivstep2N k2 ⟨m, f, g, SwarMat.id⟩
    o2.m = BitVec.ofInt 32 s.m ∧
    o2.u * o1.u + o2.v * o1.q = BitVec.ofInt 32 s.mat.u ∧
    o2.u * o1.v + o2.v * o1.r = BitVec.ofInt 32 s.mat.v ∧
    o2.q * o1.u + o2.r * o1.q = BitVec.ofInt 32 s.mat.q ∧
    o2.q * o1.v + o2.r * o1.r = BitVec.ofInt 32 s.mat.r := by
  subst hk2
  have hcomp := mDivstep2N_compose k k m f g
  have hcompM : (mDivstep2N (k + k) ⟨m, f, g, SwarMat.id⟩).m =
      (mDivstep2N k ⟨(mDivstep2N k ⟨m, f, g, SwarMat.id⟩).m,
        (mDivstep2N k ⟨m, f, g, SwarMat.id⟩).f,
        (mDivstep2N k ⟨m, f, g, SwarMat.id⟩).g, SwarMat.id⟩).m := by
    simpa only using congrArg DivstepState.m hcomp
  have hcompMat : (mDivstep2N (k + k) ⟨m, f, g, SwarMat.id⟩).mat =
      (mDivstep2N k ⟨(mDivstep2N k ⟨m, f, g, SwarMat.id⟩).m,
        (mDivstep2N k ⟨m, f, g, SwarMat.id⟩).f,
        (mDivstep2N k ⟨m, f, g, SwarMat.id⟩).g, SwarMat.id⟩).mat.mul
      (mDivstep2N k ⟨m, f, g, SwarMat.id⟩).mat := by
    simpa only using congrArg DivstepState.mat hcomp
  have hf1 := divstep2_f0g0_mod k k k ⟨m, f, g, SwarMat.id⟩ (BitVec.ofInt 32 f) (BitVec.ofInt 32 g)
    (by omega) (by dsimp only; omega) (by dsimp only; omega)
    (bv32_ofInt_mod_pow2 (k + k) f (by omega)) (bv32_ofInt_mod_pow2 (k + k) g (by omega))
  have hidPack : packUV SwarMat.id.u SwarMat.id.v = 0x00000001#32 ∧
      packQR SwarMat.id.q SwarMat.id.r = 0x00010000#32 := ⟨rfl, rfl⟩
  have hfld :=
    divstepsSwarHalf_fields' k (BitVec.ofInt 32 m) (BitVec.ofInt 32 f) (BitVec.ofInt 32 g)
  rw [hidPack.1, hidPack.2, hfld.2.1, hfld.2.2.1] at hf1
  have h1 := divstepsSwarHalf_sound k hk1 hk15 m f g (by omega) (by omega)
    (BitVec.ofInt 32 f) (BitVec.ofInt 32 g)
    (bv32_ofInt_mod_pow2 k f (by omega)) (bv32_ofInt_mod_pow2 k g (by omega))
  have hmb1 := hf1.2.2.1
  have hmb2 := hf1.2.2.2
  have h2 := divstepsSwarHalf_sound k hk1 hk15
    (mDivstep2N k ⟨m, f, g, SwarMat.id⟩).m
    (mDivstep2N k ⟨m, f, g, SwarMat.id⟩).f
    (mDivstep2N k ⟨m, f, g, SwarMat.id⟩).g hmb1 hmb2
    (divstepsSwarHalf k (BitVec.ofInt 32 m) (BitVec.ofInt 32 f) (BitVec.ofInt 32 g)).f0
    (divstepsSwarHalf k (BitVec.ofInt 32 m) (BitVec.ofInt 32 f) (BitVec.ofInt 32 g)).g0
    hf1.1 hf1.2.1
  have hmul := swarMatMul_bv32_exact
    (mDivstep2N k ⟨(mDivstep2N k ⟨m, f, g, SwarMat.id⟩).m,
      (mDivstep2N k ⟨m, f, g, SwarMat.id⟩).f,
      (mDivstep2N k ⟨m, f, g, SwarMat.id⟩).g, SwarMat.id⟩).mat
    (mDivstep2N k ⟨m, f, g, SwarMat.id⟩).mat
  dsimp only at h1 h2 hmul ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hcompM, h1.1, h2.1]
  · rw [hcompMat, h1.1, h1.2.1, h1.2.2.2.1, h2.2.1, h2.2.2.1]
    exact hmul.1
  · rw [hcompMat, h1.1, h1.2.2.1, h1.2.2.2.2, h2.2.1, h2.2.2.1]
    exact hmul.2.1
  · rw [hcompMat, h1.1, h1.2.1, h1.2.2.2.1, h2.2.2.2.1, h2.2.2.2.2]
    exact hmul.2.2.1
  · rw [hcompMat, h1.1, h1.2.2.1, h1.2.2.2.2, h2.2.2.2.1, h2.2.2.2.2]
    exact hmul.2.2.2

private theorem ecdh_divstepsN_raw {sp0 oldRa m0 f0 g0 : BitVec 32}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hspAl : isAligned .W32 sp0 = true) (hsp : d.regs.get .sp = sp0)
    (ha0 : d.regs.get .a0 = m0) (ha1 : d.regs.get .a1 = f0) (ha2 : d.regs.get .a2 = g0)
    (hmem : d.dmem =⋆ Eq ((UInt32.ofBitVec oldRa).At (sp0 - 16#32)) ⋆ R) :
    let o1 := divstepsSwarHalf 15 m0 f0 g0
    let o2 := divstepsSwarHalf 15 o1.m o1.f0 o1.g0
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .sp = sp0 ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        st.ms.data.regs.get .a0 = o2.m ∧
        st.ms.data.regs.get .s0 = o2.u * o1.u + o2.v * o1.q ∧
        st.ms.data.regs.get .s1 = o2.u * o1.v + o2.v * o1.r ∧
        st.ms.data.regs.get .t0 = o2.q * o1.u + o2.r * o1.q ∧
        st.ms.data.regs.get .t1 = o2.q * o1.v + o2.r * o1.r ∧
        (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec (d.regs.get .ra)).At (sp0 - 16#32)) ⋆ R) ∧
        st.leak = tr ++ ecdhDivstepsNLeak sp0 (d.regs.get .ra))
      ⟨⟨d, pcAt 0x758#32 0⟩, tr⟩ := by
  have hpc0 : pcAt 0x758#32 0 = pcAt 0#32 0x758 := by unfold pcAt; simp
  rw [hpc0]
  have hsp16 : sp0 + (-16 : Int64).toBitVec.setWidth 32 = sp0 - 16#32 := by wnf_bv
  have hsp16Al : isAligned .W32 (sp0 - 16#32) = true := by
    have h1 := isAligned32_add_const hspAl (2 ^ 32 - 16) (by decide)
    have heq : sp0 + BitVec.ofNat 32 (2 ^ 32 - 16) = sp0 - 16#32 := by wnf_bv
    rwa [heq] at h1
  refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .sp .sp (.int64 (-16)))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hsp' : (evalAluOps d.regs [(2, .ADDI .sp .sp (.int64 (-16)))]).get .sp = sp0 - 16#32 := by
    dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_same _ (by decide), hsp, hsp16]
  have hra0 : (evalAluOps d.regs [(2, .ADDI .sp .sp (.int64 (-16)))]).get .ra = d.regs.get .ra := by
    dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_of_ne _ (by decide)]
  refine reloc_sw_off (sz := 2) (off := 0) (rs2 := .ra) (rs1 := .sp) (old := oldRa)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp', BitVec.add_zero]; exact hmem) (by rw [hsp', BitVec.add_zero]; exact hsp16Al)
    fun dm1 hdm1 => ?_
  rw [hra0, hsp', BitVec.add_zero] at hdm1
  refine reloc_jal_step (sz := 2) (rd := .ra) (delta := -116)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpc1 : pcAt 0#32 (((0x758 + blockByteSize [(2, .ADDI .sp .sp (.int64 (-16)))] + 2 : Nat) :
      Int) + (-116 : Int64).toInt).toNat = pcAt 0x6e8#32 0 := by unfold pcAt blockByteSize; decide
  rw [hpc1]
  refine eventually_trans _ _ _ _ ecdh_divstepsSwar15_spec fun st1
      ⟨hpc1', hdm1', ha01, ha11, ha21, ha31, hs01, ha51, hs11, hsp1, _, _, _, _, _, hlk1⟩ => ?_
  have hpc75e : st1.ms.pc = pcAt 0#32 0x75e := by
    rw [hpc1', RegFile.get_set_same _ (by decide)]
    unfold pcAt blockByteSize
    decide
  have hsp1' : st1.ms.data.regs.get .sp = sp0 - 16#32 := by
    rw [hsp1, RegFile.get_set_of_ne _ (by decide), hsp']
  have hin1 : ∀ r, r = .a0 ∨ r = .a1 ∨ r = .a2 →
      (((evalAluOps d.regs [(2, .ADDI .sp .sp (.int64 (-16)))]).set .ra
        (0#32 + BitVec.ofNat 32 (0x758 + blockByteSize [(2, .ADDI .sp .sp (.int64 (-16)))] + 2 +
          2))).get r) =
      d.regs.get r := fun r hr => by
    rcases hr with rfl | rfl | rfl <;>
      (dsimp only [evalAluOps, evalAluOp32]
       rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)])
  rw [hin1 .a0 (Or.inl rfl), hin1 .a1 (Or.inr (Or.inl rfl)),
    hin1 .a2 (Or.inr (Or.inr rfl)), ha0, ha1, ha2] at ha01 ha11 ha21 ha31 hs01 ha51 hs11
  rcases st1 with ⟨⟨⟨rf1, dm1', csrs1⟩, pc1⟩, tr1⟩
  dsimp only at hpc75e hdm1' hsp1' hlk1
  subst hpc75e hdm1'
  refine ecdh_aluBlock_step (byteLen := 8) ecdhDsMidOps
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hmid := evalAluOps_ecdhDsMid rf1
  refine reloc_jal_step (sz := 2) (rd := .ra) (delta := -126)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpc2 : pcAt 0#32 (((0x75e + blockByteSize ecdhDsMidOps : Nat) : Int) +
      (-126 : Int64).toInt).toNat = pcAt 0x6e8#32 0 := by
        unfold pcAt blockByteSize ecdhDsMidOps; decide
  rw [hpc2]
  refine eventually_trans _ _ _ _ ecdh_divstepsSwar15_spec fun st2
      ⟨hpc2', hdm2', ha02, _, _, ha32, hs02, ha52, hs12, hsp2, _, ht02, ht12, hx262, hx272, hlk2⟩ =>
        ?_
  have hpc768 : st2.ms.pc = pcAt 0x768#32 0 := by
    rw [hpc2', RegFile.get_set_same _ (by decide)]
    unfold pcAt blockByteSize ecdhDsMidOps
    decide
  have hsp2' : st2.ms.data.regs.get .sp = sp0 - 16#32 := by
    rw [hsp2, RegFile.get_set_of_ne _ (by decide), hmid.2.2.2.2.2.2.2, hsp1']
  have hx26' : st2.ms.data.regs.get .x26 = (divstepsSwarHalf 15 m0 f0 g0).u := by
    rw [hx262, RegFile.get_set_of_ne _ (by decide), hmid.2.2.2.1]; exact ha31
  have hx27' : st2.ms.data.regs.get .x27 = (divstepsSwarHalf 15 m0 f0 g0).v := by
    rw [hx272, RegFile.get_set_of_ne _ (by decide), hmid.2.2.2.2.1]; exact hs01
  have ht0' : st2.ms.data.regs.get .t0 = (divstepsSwarHalf 15 m0 f0 g0).q := by
    rw [ht02, RegFile.get_set_of_ne _ (by decide), hmid.2.2.2.2.2.1]; exact ha51
  have ht1' : st2.ms.data.regs.get .t1 = (divstepsSwarHalf 15 m0 f0 g0).r := by
    rw [ht12, RegFile.get_set_of_ne _ (by decide), hmid.2.2.2.2.2.2.1]; exact hs11
  have hmidIn : ∀ r, r = .a0 ∨ r = .a1 ∨ r = .a2 →
      ((evalAluOps rf1 ecdhDsMidOps).set .ra
        (0#32 + BitVec.ofNat 32 (0x75e + blockByteSize ecdhDsMidOps + 2))).get r = rf1.get r :=
    fun r hr => by
      rcases hr with rfl | rfl | rfl
      · rw [RegFile.get_set_of_ne _ (by decide), hmid.1]
      · rw [RegFile.get_set_of_ne _ (by decide), hmid.2.1]
      · rw [RegFile.get_set_of_ne _ (by decide), hmid.2.2.1]
  rw [hmidIn .a0 (Or.inl rfl), hmidIn .a1 (Or.inr (Or.inl rfl)),
    hmidIn .a2 (Or.inr (Or.inr rfl)), ha01, ha11, ha21] at ha02 ha32 hs02 ha52 hs12
  rcases st2 with ⟨⟨⟨rf2, dm2', csrs2⟩, pc2⟩, tr2⟩
  dsimp only at hpc768 hdm2' hsp2' hlk2
  subst hpc768 hdm2'
  refine eventually_trans _ _ _ _ (ecdh_dsMul2x2_spec (sp0 := sp0 - 16#32)
    (savedRa := d.regs.get .ra) hsp16Al hsp2' hx26' hx27' ht0' ht1' ha32 hs02 ha52 hs12 hdm1)
    fun st3 ⟨hpc3, hdm3, ha03, hsp3, hra3, hs03, hs13, ht03, ht13, hlk3⟩ => ?_
  have hspBack : sp0 - 16#32 + 16#32 = sp0 := by wnf_bv
  refine .done _ ⟨hpc3, by rw [hsp3, hspBack], hra3,
    ha03.trans ha02, hs03, hs13, ht03, ht13, by rw [hdm3]; exact hdm1, ?_⟩
  rw [hlk3, hlk2, hlk1, RegFile.get_set_same _ (by decide), RegFile.get_set_same _ (by decide),
    hsp', BitVec.add_zero]
  dsimp only [ecdhDivstepsNLeak, aluBlockLeak, blockByteSize, ecdhDsMidOps]
  simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]

private theorem ecdh_divstepsN_compose {a0 s0 s1 t0 t1 : BitVec 32}
    {k k2 : Nat} {m f g : Int}
    (hk1 : 1 ≤ k) (hk15 : k ≤ 15) (hk2 : k + k = k2) (hmLo : -10000 ≤ m) (hmHi : m ≤ 10000)
    (hres :
      let o1 := divstepsSwarHalf k (BitVec.ofInt 32 m) (BitVec.ofInt 32 f) (BitVec.ofInt 32 g)
      let o2 := divstepsSwarHalf k o1.m o1.f0 o1.g0
      a0 = o2.m ∧ s0 = o2.u * o1.u + o2.v * o1.q ∧ s1 = o2.u * o1.v + o2.v * o1.r ∧
      t0 = o2.q * o1.u + o2.r * o1.q ∧ t1 = o2.q * o1.v + o2.r * o1.r) :
    let s := mDivstep2N k2 ⟨m, f, g, SwarMat.id⟩
    a0 = BitVec.ofInt 32 s.m ∧ s0 = BitVec.ofInt 32 s.mat.u ∧ s1 = BitVec.ofInt 32 s.mat.v ∧
    t0 = BitVec.ofInt 32 s.mat.q ∧ t1 = BitVec.ofInt 32 s.mat.r := by
  have h := divsteps2x_bv_sound k k2 hk1 hk15 hk2 m f g hmLo hmHi
  exact ⟨hres.1.trans h.1, hres.2.1.trans h.2.1, hres.2.2.1.trans h.2.2.1,
    hres.2.2.2.1.trans h.2.2.2.1, hres.2.2.2.2.trans h.2.2.2.2⟩

/-- **`divsteps_n` (`0x758`) CT Spec:** composes two 15-step SWAR halves via landed
`ecdh_dsMul2x2_spec` (`0x768`), matching exact 30-step `mDivstep2N 30` (via `divsteps_30_s32_exact`)
on `(m, f, g)` with `f % 2 ≠ 0` and `-1 ≤ m ≤ 600`. -/
theorem ecdh_divstepsN_spec {sp0 oldRa : BitVec 32} {m f g : Int}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hspAl : isAligned .W32 sp0 = true) (hsp : d.regs.get .sp = sp0)
    (ha0 : d.regs.get .a0 = BitVec.ofInt 32 m)
    (ha1 : d.regs.get .a1 = BitVec.ofInt 32 f)
    (ha2 : d.regs.get .a2 = BitVec.ofInt 32 g)
    (hfOdd : f % 2 ≠ 0) (hmLo : -10000 ≤ m) (hmHi : m ≤ 10000)
    (hmem : d.dmem =⋆ Eq ((UInt32.ofBitVec oldRa).At (sp0 - 16#32)) ⋆ R) :
    let s30 := mDivstep2N 30 ⟨m, f, g, SwarMat.id⟩
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .sp = sp0 ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        st.ms.data.regs.get .a0 = BitVec.ofInt 32 s30.m ∧
        st.ms.data.regs.get .s0 = BitVec.ofInt 32 s30.mat.u ∧
        st.ms.data.regs.get .s1 = BitVec.ofInt 32 s30.mat.v ∧
        st.ms.data.regs.get .t0 = BitVec.ofInt 32 s30.mat.q ∧
        st.ms.data.regs.get .t1 = BitVec.ofInt 32 s30.mat.r ∧
        (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec (d.regs.get .ra)).At (sp0 - 16#32)) ⋆ R) ∧
        st.leak = tr ++ ecdhDivstepsNLeak sp0 (d.regs.get .ra))
      ⟨⟨d, pcAt 0x758#32 0⟩, tr⟩ := by
  have _ : True := by have _ := hfOdd; trivial
  refine eventually_trans _ _ _ _ (ecdh_divstepsN_raw hspAl hsp ha0 ha1 ha2 hmem) fun st
      ⟨hpc, hsp', hra, ha0', hs0', hs1', ht0', ht1', hdm', hlk⟩ => ?_
  have ⟨e0, e1, e2, e3, e4⟩ := ecdh_divstepsN_compose (k := 15) (k2 := 30)
    (by decide) (by decide) rfl hmLo hmHi ⟨ha0', hs0', hs1', ht0', ht1'⟩
  exact .done _ ⟨hpc, hsp', hra, e0, e1, e2, e3, e4, hdm', hlk⟩

/-! ## 3. `EcdhPureLeakOk` Certificates for `divsteps_swar_15` & `divsteps_n` -/

theorem ecdhPureLeakOk_ecdhDsLoop (n : Nat) : EcdhPureLeakOk (ecdhDsLoopLeak n) := by
  have hstep : EcdhPureLeakOk (aluBlockLeak 0#32 0x6f0 ecdhDsStepOps) :=
    ecdhPureLeakOk_aluBlock (by decide +kernel)
  have hbr : EcdhPureLeakOk [.fetch 0x72e#32 4, .branch true] :=
    ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                  decide +kernel) (fun _ _ h => by simp at h)
  induction n with
  | zero => trivial
  | succ k ih =>
    dsimp only [ecdhDsLoopLeak]
    refine EcdhPureLeakOk.append (EcdhPureLeakOk.append hstep ?_) ih
    exact ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                        decide +kernel) (fun _ _ h => by simp at h)

theorem ecdhPureLeakOk_ecdhDsSwar15 (ra : BitVec 32) :
    EcdhPureLeakOk (ecdhDsSwar15Leak ra) :=
  EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
    (ecdhPureLeakOk_aluBlock (by decide +kernel))
    (ecdhPureLeakOk_ecdhDsLoop 15))
    (ecdhPureLeakOk_aluBlock (by decide +kernel)))
    (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                   decide +kernel) (fun _ _ h => by simp at h))

theorem ecdhPureLeakOk_ecdhDivstepsN {sp0 ra : BitVec 32}
    (hsp : 0x0d30 ≤ (sp0 - 16#32).toNat ∧ (sp0 - 16#32).toNat < 0x1000) :
    EcdhPureLeakOk (ecdhDivstepsNLeak sp0 ra) := by
  unfold ecdhDivstepsNLeak
  refine EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
    (EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
      (ecdhPureLeakOk_of_fetch_store (by dsimp only [fetchPcsOfLeak]
                                         decide +kernel) fun a w h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
          LeakEvent.store.injEq] at h
        rcases h with ⟨rfl, _⟩
        exact hsp)
      (ecdhPureLeakOk_ecdhDsSwar15 0x75e#32))
      (ecdhPureLeakOk_aluBlock (by decide +kernel)))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                     decide +kernel) (fun _ _ h => by simp at h)))
      (ecdhPureLeakOk_ecdhDsSwar15 0x768#32))
      (ecdhPureLeakOk_of_noStore
        (by dsimp only [aluBlockLeak, dsMul2x2Ops, fetchPcsOfLeak]; decide +kernel)
        (fun a w h => by
          dsimp only [aluBlockLeak, dsMul2x2Ops] at h
          simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at h)))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                     decide +kernel) (fun _ _ h => by simp at h))

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio
