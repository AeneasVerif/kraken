/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB.Divsteps
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB.UpdateFg
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Verified SafeGCD `sg_update_fg_pair` (`P256.PhaseB.UpdateFgPair`)

Native `byteStepCTPure` (`CtProfile.bao1x`) + `SeparationMem` (`wordsAt`) machine-code proof
directly over `phaseBTextImg` for `sg_update_fg_pair` (`0x0460..0x05f4`), updating both
`outF := (u*f + v*g) >> 30` and in-place `g := (q*f + r*g) >> 30` over `n + 1` limbs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Pure-ALU Blocks & Evaluators -/

theorem aluBlockLeak_append (off : Nat) (b1 b2 : List (Nat × Instr)) :
    aluBlockLeak off (b1 ++ b2) = aluBlockLeak off b1 ++ aluBlockLeak (off + blockBytes b1) b2 := by
  induction b1 generalizing off with
  | nil => simp [aluBlockLeak, blockBytes]
  | cons hd tl ih =>
    rcases hd with ⟨sz, ins⟩
    simp only [List.cons_append, aluBlockLeak, blockBytes, ih, List.cons_append, Nat.add_assoc]

noncomputable def fgpProA : List (Nat × Instr) := [
  (4, ⟨.MUL .x7 .x8 .x13⟩),
  (4, ⟨.MULHSU .x3 .x8 .x13⟩),
  (4, ⟨.MUL .x15 .x9 .x14⟩),
  (4, ⟨.MULHSU .x4 .x9 .x14⟩),
  (2, ⟨.ADD .x7 .x7 .x15⟩),
  (2, ⟨.ADDI .x6 .x6 (.int64 (-1))⟩)
]

noncomputable def fgpProB : List (Nat × Instr) := [
  (4, ⟨.ADD .x5 .x3 .x4⟩),
  (4, ⟨.SLTU .x15 .x7 .x15⟩),
  (2, ⟨.ADD .x5 .x5 .x15⟩)
]

noncomputable def fgpProC : List (Nat × Instr) := [
  (4, ⟨.MUL .x1 .x26 .x13⟩),
  (4, ⟨.MULHSU .x3 .x26 .x13⟩),
  (4, ⟨.MUL .x15 .x27 .x14⟩),
  (4, ⟨.MULHSU .x4 .x27 .x14⟩),
  (2, ⟨.ADD .x1 .x1 .x15⟩),
  (2, ⟨.ADD .x3 .x3 .x4⟩)
]

noncomputable def fgpProD : List (Nat × Instr) := [
  (4, ⟨.SLTU .x15 .x1 .x15⟩),
  (2, ⟨.ADDI .x11 .x11 (.int64 4)⟩),
  (2, ⟨.ADDI .x12 .x12 (.int64 4)⟩),
  (4, ⟨.ADD .x6 .x3 .x15⟩)
]

noncomputable def fgpBodyF1 : List (Nat × Instr) := [
  (4, ⟨.MUL .x15 .x8 .x13⟩),
  (4, ⟨.MULHSU .x3 .x8 .x13⟩),
  (4, ⟨.SRAI .x4 .x5 31⟩),
  (2, ⟨.ADD .x15 .x15 .x5⟩),
  (2, ⟨.ADD .x4 .x4 .x3⟩),
  (4, ⟨.SLTU .x3 .x15 .x5⟩)
]

noncomputable def fgpBodyF2 : List (Nat × Instr) := [
  (4, ⟨.ADD .x5 .x4 .x3⟩),
  (4, ⟨.MUL .x3 .x9 .x14⟩),
  (4, ⟨.MULHSU .x4 .x9 .x14⟩),
  (2, ⟨.ADD .x15 .x15 .x3⟩),
  (2, ⟨.ADDI .x10 .x10 (.int64 4)⟩),
  (4, ⟨.ADD .x5 .x5 .x4⟩)
]

noncomputable def fgpBodyF3 : List (Nat × Instr) := [
  (4, ⟨.SLTU .x3 .x15 .x3⟩),
  (4, ⟨.SRLI .x7 .x7 16⟩),
  (4, ⟨.SRLI .x7 .x7 14⟩),
  (4, ⟨.SLLI .x4 .x15 2⟩),
  (4, ⟨.OR .x7 .x7 .x4⟩)
]

noncomputable def fgpBodyF4 : List (Nat × Instr) := [
  (2, ⟨.ADD .x5 .x5 .x3⟩),
  (2, ⟨.ADD .x7 .x0 .x15⟩)
]

noncomputable def fgpBodyG1 : List (Nat × Instr) := [
  (4, ⟨.MUL .x15 .x26 .x13⟩),
  (4, ⟨.MULHSU .x3 .x26 .x13⟩),
  (4, ⟨.SRAI .x4 .x6 31⟩),
  (2, ⟨.ADD .x15 .x15 .x6⟩),
  (2, ⟨.ADD .x4 .x4 .x3⟩),
  (4, ⟨.SLTU .x3 .x15 .x6⟩)
]

noncomputable def fgpBodyG2 : List (Nat × Instr) := [
  (4, ⟨.ADD .x6 .x4 .x3⟩),
  (4, ⟨.MUL .x3 .x27 .x14⟩),
  (4, ⟨.MULHSU .x4 .x27 .x14⟩),
  (2, ⟨.ADD .x15 .x15 .x3⟩),
  (2, ⟨.ADDI .x12 .x12 (.int64 4)⟩),
  (4, ⟨.ADD .x6 .x6 .x4⟩)
]

noncomputable def fgpBodyG3 : List (Nat × Instr) := [
  (4, ⟨.SLTU .x3 .x15 .x3⟩),
  (4, ⟨.SRLI .x1 .x1 16⟩),
  (4, ⟨.SRLI .x1 .x1 14⟩),
  (4, ⟨.SLLI .x4 .x15 2⟩),
  (4, ⟨.OR .x1 .x1 .x4⟩)
]

noncomputable def fgpBodyTail : List (Nat × Instr) := [
  (2, ⟨.ADDI .x13 .x13 (.int64 (-1))⟩),
  (2, ⟨.ADD .x1 .x0 .x15⟩)
]

noncomputable def fgpFinF1 : List (Nat × Instr) := [
  (4, ⟨.MUL .x15 .x8 .x13⟩),
  (4, ⟨.MULH .x3 .x8 .x13⟩),
  (4, ⟨.SRAI .x4 .x5 31⟩),
  (2, ⟨.ADD .x15 .x15 .x5⟩),
  (2, ⟨.ADD .x4 .x4 .x3⟩),
  (4, ⟨.SLTU .x3 .x15 .x5⟩)
]

noncomputable def fgpFinF2 : List (Nat × Instr) := [
  (4, ⟨.ADD .x5 .x4 .x3⟩),
  (4, ⟨.MUL .x3 .x9 .x14⟩),
  (4, ⟨.MULH .x4 .x9 .x14⟩),
  (2, ⟨.ADD .x15 .x15 .x3⟩),
  (2, ⟨.ADD .x5 .x5 .x4⟩)
]

noncomputable def fgpFinF3 : List (Nat × Instr) := [
  (4, ⟨.SLTU .x3 .x15 .x3⟩),
  (4, ⟨.SRLI .x7 .x7 16⟩),
  (4, ⟨.SRLI .x7 .x7 14⟩),
  (4, ⟨.SLLI .x4 .x15 2⟩),
  (4, ⟨.OR .x7 .x7 .x4⟩)
]

noncomputable def fgpFinF4 : List (Nat × Instr) := [
  (2, ⟨.ADD .x5 .x5 .x3⟩),
  (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩),
  (4, ⟨.SRLI .x7 .x15 16⟩),
  (4, ⟨.SRLI .x7 .x7 14⟩),
  (4, ⟨.SLLI .x5 .x5 2⟩),
  (4, ⟨.OR .x7 .x7 .x5⟩)
]

noncomputable def fgpFinG1 : List (Nat × Instr) := [
  (4, ⟨.MUL .x15 .x26 .x13⟩),
  (4, ⟨.MULH .x3 .x26 .x13⟩),
  (4, ⟨.SRAI .x4 .x6 31⟩),
  (2, ⟨.ADD .x15 .x15 .x6⟩),
  (2, ⟨.ADD .x4 .x4 .x3⟩),
  (4, ⟨.SLTU .x3 .x15 .x6⟩)
]

noncomputable def fgpFinG2 : List (Nat × Instr) := [
  (4, ⟨.ADD .x6 .x4 .x3⟩),
  (4, ⟨.MUL .x3 .x27 .x14⟩),
  (4, ⟨.MULH .x4 .x27 .x14⟩),
  (2, ⟨.ADD .x15 .x15 .x3⟩),
  (2, ⟨.ADD .x6 .x6 .x4⟩)
]

noncomputable def fgpFinG3 : List (Nat × Instr) := [
  (4, ⟨.SLTU .x3 .x15 .x3⟩),
  (4, ⟨.SRLI .x1 .x1 16⟩),
  (4, ⟨.SRLI .x1 .x1 14⟩),
  (4, ⟨.SLLI .x4 .x15 2⟩),
  (4, ⟨.OR .x1 .x1 .x4⟩)
]

noncomputable def fgpFinG4 : List (Nat × Instr) := [
  (2, ⟨.ADD .x6 .x6 .x3⟩),
  (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩),
  (4, ⟨.SRLI .x1 .x15 16⟩),
  (4, ⟨.SRLI .x1 .x1 14⟩),
  (4, ⟨.SLLI .x6 .x6 2⟩),
  (4, ⟨.OR .x15 .x1 .x6⟩)
]

/-! ## 2. Public-Only CT Leak Trace -/

noncomputable def sgUpdateFgPairLoopLeak (sp0 outPtr fPtr gPtr : BitVec 32)
    (j rem : Nat) (retPc : BitVec 32) : LeakTrace 32 :=
  let head : LeakTrace 32 :=
    [.fetch 0x04a8#32 2, .load (fPtr + BitVec.ofNat 32 (4 * j)) .W32,
     .fetch 0x04aa#32 2, .load (gPtr + BitVec.ofNat 32 (4 * j)) .W32,
     .fetch 0x04ac#32 2, .load (sp0 - 16#32 + 4#32) .W32,
     .fetch 0x04ae#32 2]
  match rem with
  | 0 =>
    head ++ [.fetch 0x04b0#32 4, .branch true] ++
    aluBlockLeak 0x0548 fgpFinF1 ++ aluBlockLeak 0x055c fgpFinF2 ++
    aluBlockLeak 0x056c fgpFinF3 ++
    [.fetch 0x0580#32 4, .store (outPtr + BitVec.ofNat 32 (4 * (j - 1))) .W32] ++
    aluBlockLeak 0x0584 fgpFinF4 ++
    [.fetch 0x0598#32 4, .store (outPtr + BitVec.ofNat 32 (4 * j)) .W32] ++
    aluBlockLeak 0x059c fgpFinG1 ++ aluBlockLeak 0x05b0 fgpFinG2 ++
    aluBlockLeak 0x05c0 fgpFinG3 ++
    [.fetch 0x05d4#32 4, .store (gPtr + BitVec.ofNat 32 (4 * (j - 1))) .W32] ++
    aluBlockLeak 0x05d8 fgpFinG4 ++
    [.fetch 0x05ec#32 2, .store (gPtr + BitVec.ofNat 32 (4 * j)) .W32,
     .fetch 0x05ee#32 2, .load (sp0 - 16#32) .W32,
     .fetch 0x05f0#32 2, .fetch 0x05f2#32 2, .jalr retPc]
  | m + 1 =>
    head ++ [.fetch 0x04b0#32 4, .branch false] ++
    aluBlockLeak 0x04b4 fgpBodyF1 ++ aluBlockLeak 0x04c8 fgpBodyF2 ++
    aluBlockLeak 0x04dc fgpBodyF3 ++
    [.fetch 0x04f0#32 4, .store (outPtr + BitVec.ofNat 32 (4 * (j - 1))) .W32] ++
    aluBlockLeak 0x04f4 fgpBodyF4 ++
    aluBlockLeak 0x04f8 fgpBodyG1 ++ aluBlockLeak 0x050c fgpBodyG2 ++
    aluBlockLeak 0x0520 fgpBodyG3 ++
    [.fetch 0x0534#32 4, .store (gPtr + BitVec.ofNat 32 (4 * (j - 1))) .W32,
     .fetch 0x0538#32 2,
     .fetch 0x053a#32 2, .load (sp0 - 16#32 + 4#32) .W32] ++
    aluBlockLeak 0x053c fgpBodyTail ++
    [.fetch 0x0540#32 2, .store (sp0 - 16#32 + 4#32) .W32,
     .fetch 0x0542#32 2, .fetch 0x0544#32 4, .branch true] ++
    sgUpdateFgPairLoopLeak sp0 outPtr fPtr gPtr (j + 1) m retPc

/-- Public-only CT leak trace of `sg_update_fg_pair` (`0x0460..0x05f4`). -/
noncomputable def sgUpdateFgPairLeak (sp0 outPtr fPtr gPtr : BitVec 32) (n : Nat)
    (retPc : BitVec 32) : LeakTrace 32 :=
  [.fetch 0x0460#32 2,
   .fetch 0x0462#32 2, .store (sp0 - 16#32) .W32,
   .fetch 0x0464#32 2, .load (fPtr + 0#32) .W32,
   .fetch 0x0466#32 2, .load (gPtr + 0#32) .W32] ++
  aluBlockLeak 0x0468 fgpProA ++ aluBlockLeak 0x047c fgpProB ++
  [.fetch 0x0486#32 2, .store (sp0 - 16#32 + 4#32) .W32] ++
  aluBlockLeak 0x0488 fgpProC ++ aluBlockLeak 0x049c fgpProD ++
  sgUpdateFgPairLoopLeak sp0 outPtr fPtr gPtr 1 (n - 1) retPc

/-! ## 3. Standalone Block Evaluators & BitVec Helpers -/

private theorem bv32_addr_step (base : BitVec 32) (j : Nat) :
    base + BitVec.ofNat 32 (4 * j) + (4 : Int64).toBitVec.setWidth 32 =
      base + BitVec.ofNat 32 (4 * (j + 1)) := by
  have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  rw [h4, BitVec.add_assoc]
  congr 1
  wnf_omega

private theorem bv32_addr_sub4 (base : BitVec 32) (j : Nat) (hj : 1 ≤ j) :
    base + BitVec.ofNat 32 (4 * j) + (-4 : Int64).toBitVec.setWidth 32 =
      base + BitVec.ofNat 32 (4 * (j - 1)) := by
  have hm4 : (-4 : Int64).toBitVec.setWidth 32 = 0xfffffffc#32 := by decide
  rw [hm4]
  wnf_omega

private theorem bv32_addr_sub8 (base : BitVec 32) (j : Nat) (hj : 1 ≤ j) :
    base + BitVec.ofNat 32 (4 * (j + 1)) + (-8 : Int64).toBitVec.setWidth 32 =
      base + BitVec.ofNat 32 (4 * (j - 1)) := by
  have hm8 : (-8 : Int64).toBitVec.setWidth 32 = 0xfffffff8#32 := by decide
  rw [hm8]
  wnf_omega

private theorem fgp_bge_nonneg {m : Nat} (hm : m ≤ 8) :
    (BitVec.ofNat 32 m).slt 0#32 = false := by
  match m, hm with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => decide

private theorem fgp_bne_succ {m : Nat} (hm : m ≤ 8) :
    (BitVec.ofNat 32 (m + 1) == 0#32) = false := by
  rw [beq_eq_false_iff_ne]
  intro h
  have hn := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at hn
  omega

private theorem fgp_mac_alt_u (u v x y c : BitVec 32)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hc : c.toInt.natAbs ≤ 2 ^ 30) :
    let lo1 := u * x + c
    let acc1 := c.sshiftRight 31 + rvMulhsu u x + (if lo1.ult c then 1#32 else 0#32)
    let lo2 := lo1 + v * y
    let cout := acc1 + rvMulhsu v y + (if lo2.ult (v * y) then 1#32 else 0#32)
    (lo2.toNat : Int) + (2 ^ 32 : Int) * cout.toInt =
      u.toInt * (x.toNat : Int) + v.toInt * (y.toNat : Int) + c.toInt ∧
    cout.toInt.natAbs ≤ 2 ^ 30 :=
  signed_mac2_u_alt_exact u v x y c huv hc

private theorem fgp_mac_alt_s (u v x y c : BitVec 32)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hc : c.toInt.natAbs ≤ 2 ^ 30) :
    let lo1 := u * x + c
    let acc1 := c.sshiftRight 31 + rvMulh u x + (if lo1.ult c then 1#32 else 0#32)
    let lo2 := lo1 + v * y
    let cout := acc1 + rvMulh v y + (if lo2.ult (v * y) then 1#32 else 0#32)
    (lo2.toNat : Int) + (2 ^ 32 : Int) * cout.toInt =
      u.toInt * x.toInt + v.toInt * y.toInt + c.toInt ∧
    cout.toInt.natAbs ≤ 2 ^ 29 + 1 :=
  signed_mac2_s_alt_exact u v x y c huv hc

private theorem fgp_limb0_mac (u v x y : BitVec 32)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30) :
    let lo := u * x + v * y
    let c := rvMulhsu u x + rvMulhsu v y + (if lo.ult (v * y) then 1#32 else 0#32)
    (lo.toNat : Int) + (2 ^ 32 : Int) * c.toInt =
      u.toInt * (x.toNat : Int) + v.toInt * (y.toNat : Int) ∧
    c.toInt.natAbs ≤ 2 ^ 30 := by
  have hm := signed_mac2_u_step_exact u v x y 0#32 huv (by decide)
  dsimp only at hm ⊢
  rw [rvMulhsu_eq_extract, rvMulhsu_eq_extract]
  have h0s : (0#32 : BitVec 32).sshiftRight 31 = 0#32 := by decide
  have h0u : ∀ w : BitVec 32, w.ult 0#32 = false := fun w => by simp [BitVec.ult]
  simp only [h0s, BitVec.zero_add, BitVec.add_zero, h0u, Bool.false_eq_true, ↓reduceIte,
    show (0#32 : BitVec 32).toInt = 0 from rfl, Int.add_zero] at hm
  exact hm

private def fgpBodyFPost (rf rf' : RegFile 32) : Prop :=
  let u := rf.get .x8
  let v := rf.get .x9
  let x := rf.get .x13
  let y := rf.get .x14
  let lo0 := rf.get .x7
  let c0 := rf.get .x5
  let lo1 := u * x + c0
  let acc1 := c0.sshiftRight 31 + rvMulhsu u x + (if lo1.ult c0 then 1#32 else 0#32)
  let lo2 := lo1 + v * y
  let c2 := acc1 + rvMulhsu v y
  let car := if lo2.ult (v * y) then 1#32 else 0#32
  rf'.get .x1 = rf.get .x1 ∧ rf'.get .x2 = rf.get .x2 ∧
  rf'.get .x5 = c2 ∧ rf'.get .x6 = rf.get .x6 ∧
  rf'.get .x7 = (((lo0 >>> 16) >>> 14) ||| (lo2 <<< 2)) ∧
  rf'.get .x8 = u ∧ rf'.get .x9 = v ∧
  rf'.get .x10 = rf.get .x10 + (4 : Int64).toBitVec.setWidth 32 ∧
  rf'.get .x11 = rf.get .x11 ∧ rf'.get .x12 = rf.get .x12 ∧
  rf'.get .x13 = x ∧ rf'.get .x14 = y ∧
  rf'.get .x15 = lo2 ∧ rf'.get .x3 = car ∧
  rf'.get .x26 = rf.get .x26 ∧ rf'.get .x27 = rf.get .x27

private theorem fgpBodyF_eval (rf : RegFile 32) :
    fgpBodyFPost rf (evalAluBlock 0x04dc fgpBodyF3
      (evalAluBlock 0x04c8 fgpBodyF2 (evalAluBlock 0x04b4 fgpBodyF1 rf))) := by
  dsimp only [fgpBodyFPost, fgpBodyF1, fgpBodyF2, fgpBodyF3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rf_norm
     try rfl)

private def fgpBodyGPost (rf rf' : RegFile 32) : Prop :=
  let q := rf.get .x26
  let r := rf.get .x27
  let x := rf.get .x13
  let y := rf.get .x14
  let lo0 := rf.get .x1
  let c0 := rf.get .x6
  let lo1 := q * x + c0
  let acc1 := c0.sshiftRight 31 + rvMulhsu q x + (if lo1.ult c0 then 1#32 else 0#32)
  let lo2 := lo1 + r * y
  let c2 := acc1 + rvMulhsu r y
  let car := if lo2.ult (r * y) then 1#32 else 0#32
  rf'.get .x1 = (((lo0 >>> 16) >>> 14) ||| (lo2 <<< 2)) ∧
  rf'.get .x2 = rf.get .x2 ∧
  rf'.get .x5 = rf.get .x5 ∧ rf'.get .x6 = c2 ∧
  rf'.get .x7 = rf.get .x7 ∧
  rf'.get .x8 = rf.get .x8 ∧ rf'.get .x9 = rf.get .x9 ∧
  rf'.get .x10 = rf.get .x10 ∧ rf'.get .x11 = rf.get .x11 ∧
  rf'.get .x12 = rf.get .x12 + (4 : Int64).toBitVec.setWidth 32 ∧
  rf'.get .x15 = lo2 ∧ rf'.get .x3 = car ∧
  rf'.get .x26 = q ∧ rf'.get .x27 = r

private theorem fgpBodyG_eval (rf : RegFile 32) :
    fgpBodyGPost rf (evalAluBlock 0x0520 fgpBodyG3
      (evalAluBlock 0x050c fgpBodyG2 (evalAluBlock 0x04f8 fgpBodyG1 rf))) := by
  dsimp only [fgpBodyGPost, fgpBodyG1, fgpBodyG2, fgpBodyG3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rf_norm
     try rfl)

private def fgpFinFPost (rf rf' : RegFile 32) : Prop :=
  let u := rf.get .x8
  let v := rf.get .x9
  let x := rf.get .x13
  let y := rf.get .x14
  let lo0 := rf.get .x7
  let c0 := rf.get .x5
  let lo1 := u * x + c0
  let acc1 := c0.sshiftRight 31 + rvMulh u x + (if lo1.ult c0 then 1#32 else 0#32)
  let lo2 := lo1 + v * y
  let c2 := acc1 + rvMulh v y
  let car := if lo2.ult (v * y) then 1#32 else 0#32
  rf'.get .x1 = rf.get .x1 ∧ rf'.get .x2 = rf.get .x2 ∧
  rf'.get .x5 = c2 ∧ rf'.get .x6 = rf.get .x6 ∧
  rf'.get .x7 = (((lo0 >>> 16) >>> 14) ||| (lo2 <<< 2)) ∧
  rf'.get .x8 = u ∧ rf'.get .x9 = v ∧
  rf'.get .x10 = rf.get .x10 ∧ rf'.get .x12 = rf.get .x12 ∧
  rf'.get .x13 = x ∧ rf'.get .x14 = y ∧
  rf'.get .x15 = lo2 ∧ rf'.get .x3 = car ∧
  rf'.get .x26 = rf.get .x26 ∧ rf'.get .x27 = rf.get .x27

private theorem fgpFinF_eval (rf : RegFile 32) :
    fgpFinFPost rf (evalAluBlock 0x056c fgpFinF3
      (evalAluBlock 0x055c fgpFinF2 (evalAluBlock 0x0548 fgpFinF1 rf))) := by
  dsimp only [fgpFinFPost, fgpFinF1, fgpFinF2, fgpFinF3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rf_norm
     try rfl)

private def fgpFinF4Post (rf rf' : RegFile 32) : Prop :=
  rf'.get .x1 = rf.get .x1 ∧ rf'.get .x2 = rf.get .x2 ∧
  rf'.get .x6 = rf.get .x6 ∧
  rf'.get .x7 = (((rf.get .x15 >>> 16) >>> 14) ||| ((rf.get .x5 + rf.get .x3) <<< 2)) ∧
  rf'.get .x8 = rf.get .x8 ∧ rf'.get .x9 = rf.get .x9 ∧
  rf'.get .x10 = rf.get .x10 ∧ rf'.get .x12 = rf.get .x12 ∧
  rf'.get .x13 = rf.get .x13 ∧ rf'.get .x14 = rf.get .x14 ∧
  rf'.get .x26 = rf.get .x26 ∧ rf'.get .x27 = rf.get .x27

private theorem fgpFinF4_eval (pc : Nat) (rf : RegFile 32) :
    fgpFinF4Post rf (evalAluBlock pc fgpFinF4 rf) := by
  dsimp only [fgpFinF4Post, fgpFinF4]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rf_norm
     try rfl)

private def fgpFinG4Post (rf rf' : RegFile 32) : Prop :=
  rf'.get .x2 = rf.get .x2 ∧ rf'.get .x8 = rf.get .x8 ∧ rf'.get .x9 = rf.get .x9 ∧
  rf'.get .x12 = rf.get .x12 ∧
  rf'.get .x15 = (((rf.get .x15 >>> 16) >>> 14) ||| ((rf.get .x6 + rf.get .x3) <<< 2))

private theorem fgpFinG4_eval (pc : Nat) (rf : RegFile 32) :
    fgpFinG4Post rf (evalAluBlock pc fgpFinG4 rf) := by
  dsimp only [fgpFinG4Post, fgpFinG4]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rf_norm
     try rfl)

private def fgpFinGPost (rf rf' : RegFile 32) : Prop :=
  let q := rf.get .x26
  let r := rf.get .x27
  let x := rf.get .x13
  let y := rf.get .x14
  let lo0 := rf.get .x1
  let c0 := rf.get .x6
  let lo1 := q * x + c0
  let acc1 := c0.sshiftRight 31 + rvMulh q x + (if lo1.ult c0 then 1#32 else 0#32)
  let lo2 := lo1 + r * y
  let c2 := acc1 + rvMulh r y
  let car := if lo2.ult (r * y) then 1#32 else 0#32
  rf'.get .x1 = (((lo0 >>> 16) >>> 14) ||| (lo2 <<< 2)) ∧
  rf'.get .x2 = rf.get .x2 ∧
  rf'.get .x6 = c2 ∧ rf'.get .x8 = rf.get .x8 ∧ rf'.get .x9 = rf.get .x9 ∧
  rf'.get .x12 = rf.get .x12 ∧
  rf'.get .x15 = lo2 ∧ rf'.get .x3 = car

private theorem fgpFinG_eval (rf : RegFile 32) :
    fgpFinGPost rf (evalAluBlock 0x05c0 fgpFinG3
      (evalAluBlock 0x05b0 fgpFinG2 (evalAluBlock 0x059c fgpFinG1 rf))) := by
  dsimp only [fgpFinGPost, fgpFinG1, fgpFinG2, fgpFinG3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rf_norm
     try rfl)

/-! ## 4. Loop Induction (`0x04a8..0x05f4`) -/

set_option maxHeartbeats 600000 in
private theorem sg_update_fg_pair_base {n : Nat} {sp0 outPtr fPtr gPtr retPc u v q r : BitVec 32}
    {fWs gWs : List (BitVec 32)} {R : Mem 32 → Prop}
    (hn1 : 1 ≤ n) (hn8 : n ≤ 8)
    (hspAl : sp0.toNat % 4 = 0) (hoAl : outPtr.toNat % 4 = 0)
    (hfAl : fPtr.toNat % 4 = 0) (hgAl : gPtr.toNat % 4 = 0) (hev : retPc.toNat % 2 = 0)
    (hfL : n < fWs.length) (hgL : n < gWs.length)
    (hfFit : 4 * fWs.length ≤ 2 ^ 32) (hgFit : 4 * gWs.length ≤ 2 ^ 32)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hqr : q.toInt.natAbs + r.toInt.natAbs ≤ 2 ^ 30)
    (hfBound : ((u.toInt * evalSigned32 (fWs.take (n + 1)) +
      v.toInt * evalSigned32 (gWs.take (n + 1))) / 2 ^ 30).natAbs < 2 ^ (32 * (n + 1) - 1))
    (hgBound : ((q.toInt * evalSigned32 (fWs.take (n + 1)) +
      r.toInt * evalSigned32 (gWs.take (n + 1))) / 2 ^ 30).natAbs < 2 ^ (32 * (n + 1) - 1))
    (j : Nat) (d : MachineData 32) (tr : LeakTrace 32) (outCur gCur stk4 : List (BitVec 32))
    (hj1 : 1 ≤ j) (hjn : j + 0 = n)
    (hoL : n < outCur.length) (hoFit : 4 * outCur.length ≤ 2 ^ 32)
    (hgCurL : gCur.length = gWs.length) (hstkL : stk4.length = 4)
    (hstk0 : stk4[0]'(by omega) = retPc) (hstk1 : stk4[1]'(by omega) = BitVec.ofNat 32 0)
    (hgSuf : ∀ k (hk : k < gWs.length), j ≤ k → gCur[k]'(by omega) = gWs[k]'hk)
    (hsp : d.regs.get .x2 = sp0 - 16#32)
    (hu : d.regs.get .x8 = u) (hv : d.regs.get .x9 = v)
    (hq : d.regs.get .x26 = q) (hr : d.regs.get .x27 = r)
    (hout : d.regs.get .x10 = outPtr + BitVec.ofNat 32 (4 * (j - 1)))
    (hfPtr : d.regs.get .x11 = fPtr + BitVec.ofNat 32 (4 * j))
    (hgPtr : d.regs.get .x12 = gPtr + BitVec.ofNat 32 (4 * j))
    (hcF : (d.regs.get .x5).toInt.natAbs ≤ 2 ^ 30)
    (hcG : (d.regs.get .x6).toInt.natAbs ≤ 2 ^ 30)
    (hInvF : (2 ^ 30 : Int) * (evalWords32 (outCur.take (j - 1)) : Int) +
      (2 ^ (32 * (j - 1)) : Int) *
        ((2 ^ 30 : Int) * ((d.regs.get .x7).toNat / 2 ^ 30 : Int) +
          (2 ^ 32 : Int) * (d.regs.get .x5).toInt) =
      u.toInt * (evalWords32 (fWs.take j) : Int) +
        v.toInt * (evalWords32 (gWs.take j) : Int))
    (hInvG : (2 ^ 30 : Int) * (evalWords32 (gCur.take (j - 1)) : Int) +
      (2 ^ (32 * (j - 1)) : Int) *
        ((2 ^ 30 : Int) * ((d.regs.get .x1).toNat / 2 ^ 30 : Int) +
          (2 ^ 32 : Int) * (d.regs.get .x6).toInt) =
      q.toInt * (evalWords32 (fWs.take j) : Int) +
        r.toInt * (evalWords32 (gWs.take j) : Int))
    (hmem : d.dmem =⋆ wordsAt (sp0 - 16#32) stk4 ⋆ wordsAt outPtr outCur ⋆
      wordsAt fPtr fWs ⋆ wordsAt gPtr gCur ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) :
    Eventually byteStepCTPure
      (fun st =>
        st.ms.pc = Int64.ofBitVec (BitVec.zeroExtend 64 retPc) ∧
        st.ms.data.regs.get .x2 = sp0 ∧
        st.ms.data.regs.get .x1 = retPc ∧
        st.ms.data.regs.get .x8 = u ∧
        st.ms.data.regs.get .x9 = v ∧
        (∃ outWs' gWs' stk4',
          outWs'.length = outCur.length ∧ gWs'.length = gWs.length ∧ stk4'.length = 4 ∧
          evalSigned32 (outWs'.take (n + 1)) =
            (u.toInt * evalSigned32 (fWs.take (n + 1)) +
              v.toInt * evalSigned32 (gWs.take (n + 1))) / 2 ^ 30 ∧
          evalSigned32 (gWs'.take (n + 1)) =
            (q.toInt * evalSigned32 (fWs.take (n + 1)) +
              r.toInt * evalSigned32 (gWs.take (n + 1))) / 2 ^ 30 ∧
          (st.ms.data.dmem =⋆ wordsAt (sp0 - 16#32) stk4' ⋆ wordsAt outPtr outWs' ⋆
            wordsAt fPtr fWs ⋆ wordsAt gPtr gWs' ⋆
            wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
        st.leak = tr ++ sgUpdateFgPairLoopLeak sp0 outPtr fPtr gPtr j 0 retPc)
      ⟨⟨d, Int64.ofNat 0x04a8⟩, tr⟩ := by
  have hjeq : j = n := by omega
  subst j
  have hro : RodataInv d.dmem :=
    ⟨wordsAt (sp0 - 16#32) stk4 ⋆ wordsAt outPtr outCur ⋆
      wordsAt fPtr fWs ⋆ wordsAt gPtr gCur ⋆ R, fperm% hmem⟩
  have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h4i : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have hfAlN : isAligned .W32 (fPtr + BitVec.ofNat 32 (4 * n)) = true :=
    isAligned_w32_of_mod (by wnf_omega)
  have hgAlN : isAligned .W32 (gPtr + BitVec.ofNat 32 (4 * n)) = true :=
    isAligned_w32_of_mod (by wnf_omega)
  have hspAl0 : isAligned .W32 (sp0 - 16#32 + BitVec.ofNat 32 (4 * 0)) = true := by
    rw [BitVec.add_zero]
    exact isAligned_w32_of_mod (by wnf_omega)
  have hspAl4 : isAligned .W32 (sp0 - 16#32 + BitVec.ofNat 32 (4 * 1)) = true :=
    isAligned_w32_of_mod (by wnf_omega)
  have hoAlPrev : isAligned .W32 (outPtr + BitVec.ofNat 32 (4 * (n - 1))) = true :=
    isAligned_w32_of_mod (by wnf_omega)
  have hoAlN : isAligned .W32 (outPtr + BitVec.ofNat 32 (4 * n)) = true :=
    isAligned_w32_of_mod (by wnf_omega)
  have hgAlPrev : isAligned .W32 (gPtr + BitVec.ofNat 32 (4 * (n - 1))) = true :=
    isAligned_w32_of_mod (by wnf_omega)
  refine pure_step_lw (sz := 2) (rd := .x13) (rs1 := .x11) (imm := 0)
    (base := fPtr) (ws := fWs) (i := n)
    (R := wordsAt (sp0 - 16#32) stk4 ⋆ wordsAt outPtr outCur ⋆ wordsAt gPtr gCur ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
    (by decide) hro (by decide) (by decide) (by rw [hfPtr, h0i, BitVec.add_zero])
    hfL hfFit hfAlN (fperm% hmem) ?_
  refine pure_step_lw (sz := 2) (rd := .x14) (rs1 := .x12) (imm := 0)
    (base := gPtr) (ws := gCur) (i := n)
    (R := wordsAt (sp0 - 16#32) stk4 ⋆ wordsAt outPtr outCur ⋆ wordsAt fPtr fWs ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
    (by decide) hro (by decide) (by decide) (by rf_norm [hgPtr, h0i, BitVec.add_zero])
    (by omega) (by omega) hgAlN (fperm% hmem) ?_
  refine pure_step_lw (sz := 2) (rd := .x15) (rs1 := .x2) (imm := 4)
    (base := sp0 - 16#32) (ws := stk4) (i := 1)
    (R := wordsAt outPtr outCur ⋆ wordsAt fPtr fWs ⋆ wordsAt gPtr gCur ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
    (by decide) hro (by decide) (by decide) (by rf_norm [hsp, h4i])
    (by omega) (by omega) hspAl4 (fperm% hmem) ?_
  refine aluBlockPure_sound (block := [(2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)]) hro (by decide) ?_
  rw [show blockBytes [(2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)] = 2 by decide]
  refine pure_step_branch (sz := 4) (op := .BEQ .x15 .x0 (.int64 152))
    (taken := true) (tgt := 0x0548)
    (by decide) hro (by decide) (by decide)
    ⟨.x15, .x0, Or.inl ⟨rfl, (by
      rf_norm [hstk1]
      rfl)⟩⟩
    (fun _ => ⟨by decide, by decide, by decide⟩) ?_
  -- Final signed limb for F (`0x0548..0x059c`)
  refine aluBlockPure_bind (block := fgpFinF1 ++ fgpFinF2 ++ fgpFinF3) hro (by decide)
    (P := fgpFinFPost _) (by
      rw [show fgpFinF1 ++ fgpFinF2 ++ fgpFinF3 = fgpFinF1 ++ (fgpFinF2 ++ fgpFinF3) from
        List.append_assoc _ _ _, evalAluBlock_append, evalAluBlock_append]
      exact fgpFinF_eval _) fun rfF eF => ?_
  rw [show blockBytes (fgpFinF1 ++ fgpFinF2 ++ fgpFinF3) = 56 by decide]
  have hgN : gCur[n]'(by omega) = gWs[n]'hgL := hgSuf n hgL (Nat.le_refl n)
  have hF_in :
      (evalAluBlock 0x04ae [(2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)]
        (((d.regs.set .x13 (fWs[n]'hfL)).set .x14 (gCur[n]'(by omega))).set .x15
          (stk4[1]'(by omega)))).get .x8 = u ∧
      (evalAluBlock 0x04ae [(2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)]
        (((d.regs.set .x13 (fWs[n]'hfL)).set .x14 (gCur[n]'(by omega))).set .x15
          (stk4[1]'(by omega)))).get .x9 = v ∧
      (evalAluBlock 0x04ae [(2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)]
        (((d.regs.set .x13 (fWs[n]'hfL)).set .x14 (gCur[n]'(by omega))).set .x15
          (stk4[1]'(by omega)))).get .x13 = fWs[n]'hfL ∧
      (evalAluBlock 0x04ae [(2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)]
        (((d.regs.set .x13 (fWs[n]'hfL)).set .x14 (gCur[n]'(by omega))).set .x15
          (stk4[1]'(by omega)))).get .x14 = gWs[n]'hgL ∧
      (evalAluBlock 0x04ae [(2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)]
        (((d.regs.set .x13 (fWs[n]'hfL)).set .x14 (gCur[n]'(by omega))).set .x15
          (stk4[1]'(by omega)))).get .x7 = d.regs.get .x7 ∧
      (evalAluBlock 0x04ae [(2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)]
        (((d.regs.set .x13 (fWs[n]'hfL)).set .x14 (gCur[n]'(by omega))).set .x15
          (stk4[1]'(by omega)))).get .x5 = d.regs.get .x5 ∧
      (evalAluBlock 0x04ae [(2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)]
        (((d.regs.set .x13 (fWs[n]'hfL)).set .x14 (gCur[n]'(by omega))).set .x15
          (stk4[1]'(by omega)))).get .x10 = outPtr + BitVec.ofNat 32 (4 * (n - 1)) ∧
      (evalAluBlock 0x04ae [(2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)]
        (((d.regs.set .x13 (fWs[n]'hfL)).set .x14 (gCur[n]'(by omega))).set .x15
          (stk4[1]'(by omega)))).get .x12 = gPtr + BitVec.ofNat 32 (4 * n) ∧
      (evalAluBlock 0x04ae [(2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)]
        (((d.regs.set .x13 (fWs[n]'hfL)).set .x14 (gCur[n]'(by omega))).set .x15
          (stk4[1]'(by omega)))).get .x2 = sp0 - 16#32 ∧
      (evalAluBlock 0x04ae [(2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)]
        (((d.regs.set .x13 (fWs[n]'hfL)).set .x14 (gCur[n]'(by omega))).set .x15
          (stk4[1]'(by omega)))).get .x1 = d.regs.get .x1 ∧
      (evalAluBlock 0x04ae [(2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)]
        (((d.regs.set .x13 (fWs[n]'hfL)).set .x14 (gCur[n]'(by omega))).set .x15
          (stk4[1]'(by omega)))).get .x6 = d.regs.get .x6 ∧
      (evalAluBlock 0x04ae [(2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)]
        (((d.regs.set .x13 (fWs[n]'hfL)).set .x14 (gCur[n]'(by omega))).set .x15
          (stk4[1]'(by omega)))).get .x26 = q ∧
      (evalAluBlock 0x04ae [(2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)]
        (((d.regs.set .x13 (fWs[n]'hfL)).set .x14 (gCur[n]'(by omega))).set .x15
          (stk4[1]'(by omega)))).get .x27 = r := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rf_norm
       try (first | exact hgN | assumption | rfl))
  rcases eF with ⟨eF1, eF2, eF5, eF6, eF7, eF8, eF9, eF10, eF12, eF13, eF14, eF15, eF3, eF26,
    eF27⟩
  dsimp only at eF1 eF2 eF5 eF6 eF7 eF8 eF9 eF10 eF12 eF13 eF14 eF15 eF3 eF26 eF27
  simp only [hF_in.1, hF_in.2.1, hF_in.2.2.1, hF_in.2.2.2.1, hF_in.2.2.2.2.1, hF_in.2.2.2.2.2.1,
    hF_in.2.2.2.2.2.2.1, hF_in.2.2.2.2.2.2.2.1, hF_in.2.2.2.2.2.2.2.2.1,
    hF_in.2.2.2.2.2.2.2.2.2.1, hF_in.2.2.2.2.2.2.2.2.2.2.1, hF_in.2.2.2.2.2.2.2.2.2.2.2.1,
    hF_in.2.2.2.2.2.2.2.2.2.2.2.2]
    at eF1 eF2 eF5 eF6 eF7 eF8 eF9 eF10 eF12 eF13 eF14 eF15 eF3 eF26 eF27
  let loFN := u * (fWs[n]'hfL) + d.regs.get .x5 + v * (gWs[n]'hgL)
  let cFN := (d.regs.get .x5).sshiftRight 31 + rvMulh u (fWs[n]'hfL) +
    (if (u * (fWs[n]'hfL) + d.regs.get .x5).ult (d.regs.get .x5) then 1#32 else 0#32) +
    rvMulh v (gWs[n]'hgL) + (if loFN.ult (v * (gWs[n]'hgL)) then 1#32 else 0#32)
  refine pure_step_sw (sz := 4) (rs2 := .x7) (rs1 := .x10) (imm := 0)
    (base := outPtr) (ws := outCur) (i := n - 1)
    (R := wordsAt (sp0 - 16#32) stk4 ⋆ wordsAt fPtr fWs ⋆ wordsAt gPtr gCur ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
    (by decide) (by decide) (by decide) (by rw [eF10, h0i, BitVec.add_zero])
    (by omega) hoFit hoAlPrev (fperm% hmem) fun dm1 hdm1 =>
    ⟨⟨wordsAt (sp0 - 16#32) stk4 ⋆ wordsAt outPtr (outCur.set (n - 1) (rfF.get .x7)) ⋆
      wordsAt fPtr fWs ⋆ wordsAt gPtr gCur ⋆ R, fperm% hdm1⟩, ?_⟩
  have hro1 : RodataInv dm1 :=
    ⟨wordsAt (sp0 - 16#32) stk4 ⋆ wordsAt outPtr (outCur.set (n - 1) (rfF.get .x7)) ⋆
      wordsAt fPtr fWs ⋆ wordsAt gPtr gCur ⋆ R, fperm% hdm1⟩
  refine aluBlockPure_bind (block := fgpFinF4) hro1 (by decide)
    (P := fgpFinF4Post _) (fgpFinF4_eval _ _) fun rfF4 eF4 => ?_
  rw [show blockBytes fgpFinF4 = 20 by decide]
  rcases eF4 with ⟨eF4_1, eF4_2, eF4_6, eF4_7, eF4_8, eF4_9, eF4_10, eF4_12, eF4_13, eF4_14,
    eF4_26, eF4_27⟩
  dsimp only at eF4_1 eF4_2 eF4_6 eF4_7 eF4_8 eF4_9 eF4_10 eF4_12 eF4_13 eF4_14 eF4_26 eF4_27
  rw [eF15, eF5, eF3] at eF4_7
  rw [eF1] at eF4_1
  rw [eF2] at eF4_2
  rw [eF6] at eF4_6
  rw [eF8] at eF4_8
  rw [eF9] at eF4_9
  rw [eF10] at eF4_10
  rw [eF12] at eF4_12
  rw [eF13] at eF4_13
  rw [eF14] at eF4_14
  rw [eF26] at eF4_26
  rw [eF27] at eF4_27
  refine pure_step_sw (sz := 4) (rs2 := .x7) (rs1 := .x10) (imm := 4)
    (base := outPtr) (ws := outCur.set (n - 1) (rfF.get .x7)) (i := n)
    (R := wordsAt (sp0 - 16#32) stk4 ⋆ wordsAt fPtr fWs ⋆ wordsAt gPtr gCur ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
    (by decide) (by decide) (by decide)
    (by
      rw [eF4_10]
      simpa only [Nat.sub_add_cancel hn1] using bv32_addr_step outPtr (n - 1))
    (by simp [hoL]) (by simp [hoFit]) hoAlN (fperm% hdm1) fun dm2 hdm2 =>
    ⟨⟨wordsAt (sp0 - 16#32) stk4 ⋆
      wordsAt outPtr ((outCur.set (n - 1) (rfF.get .x7)).set n (rfF4.get .x7)) ⋆
      wordsAt fPtr fWs ⋆ wordsAt gPtr gCur ⋆ R, fperm% hdm2⟩, ?_⟩
  have hro2 : RodataInv dm2 :=
    ⟨wordsAt (sp0 - 16#32) stk4 ⋆
      wordsAt outPtr ((outCur.set (n - 1) (rfF.get .x7)).set n (rfF4.get .x7)) ⋆
      wordsAt fPtr fWs ⋆ wordsAt gPtr gCur ⋆ R, fperm% hdm2⟩
  -- Final signed limb for G (`0x059c..0x05ee`)
  refine aluBlockPure_bind (block := fgpFinG1 ++ fgpFinG2 ++ fgpFinG3) hro2 (by decide)
    (P := fgpFinGPost _) (by
      rw [show fgpFinG1 ++ fgpFinG2 ++ fgpFinG3 = fgpFinG1 ++ (fgpFinG2 ++ fgpFinG3) from
        List.append_assoc _ _ _, evalAluBlock_append, evalAluBlock_append]
      exact fgpFinG_eval _) fun rfG eG => ?_
  rw [show blockBytes (fgpFinG1 ++ fgpFinG2 ++ fgpFinG3) = 56 by decide]
  rcases eG with ⟨eG1, eG2, eG6, eG8, eG9, eG12, eG15, eG3⟩
  dsimp only at eG1 eG2 eG6 eG8 eG9 eG12 eG15 eG3
  simp only [eF4_1, eF4_2, eF4_6, eF4_8, eF4_9, eF4_12, eF4_13, eF4_14, eF4_26,
    eF4_27] at eG1 eG2 eG6 eG8 eG9 eG12 eG15 eG3
  let loGN := q * (fWs[n]'hfL) + d.regs.get .x6 + r * (gWs[n]'hgL)
  let cGN := (d.regs.get .x6).sshiftRight 31 + rvMulh q (fWs[n]'hfL) +
    (if (q * (fWs[n]'hfL) + d.regs.get .x6).ult (d.regs.get .x6) then 1#32 else 0#32) +
    rvMulh r (gWs[n]'hgL) + (if loGN.ult (r * (gWs[n]'hgL)) then 1#32 else 0#32)
  refine pure_step_sw (sz := 4) (rs2 := .x1) (rs1 := .x12) (imm := -4)
    (base := gPtr) (ws := gCur) (i := n - 1)
    (R := wordsAt (sp0 - 16#32) stk4 ⋆
      wordsAt outPtr ((outCur.set (n - 1) (rfF.get .x7)).set n (rfF4.get .x7)) ⋆
      wordsAt fPtr fWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
    (by decide) (by decide) (by decide) (by
      rw [eG12]
      exact bv32_addr_sub4 gPtr n hn1)
    (by omega) (by omega) hgAlPrev (fperm% hdm2) fun dm3 hdm3 =>
    ⟨⟨wordsAt (sp0 - 16#32) stk4 ⋆
      wordsAt outPtr ((outCur.set (n - 1) (rfF.get .x7)).set n (rfF4.get .x7)) ⋆
      wordsAt fPtr fWs ⋆ wordsAt gPtr (gCur.set (n - 1) (rfG.get .x1)) ⋆ R,
      fperm% hdm3⟩, ?_⟩
  have hro3 : RodataInv dm3 :=
    ⟨wordsAt (sp0 - 16#32) stk4 ⋆
      wordsAt outPtr ((outCur.set (n - 1) (rfF.get .x7)).set n (rfF4.get .x7)) ⋆
      wordsAt fPtr fWs ⋆ wordsAt gPtr (gCur.set (n - 1) (rfG.get .x1)) ⋆ R,
      fperm% hdm3⟩
  refine aluBlockPure_bind (block := fgpFinG4) hro3 (by decide)
    (P := fgpFinG4Post _) (fgpFinG4_eval _ _) fun rfG4 eG4 => ?_
  rw [show blockBytes fgpFinG4 = 20 by decide]
  rcases eG4 with ⟨eG4_2, eG4_8, eG4_9, eG4_12, eG4_15⟩
  dsimp only at eG4_2 eG4_8 eG4_9 eG4_12 eG4_15
  rw [eG2] at eG4_2
  rw [eG8] at eG4_8
  rw [eG9] at eG4_9
  rw [eG12] at eG4_12
  rw [eG15, eG6, eG3] at eG4_15
  refine pure_step_sw (sz := 2) (rs2 := .x15) (rs1 := .x12) (imm := 0)
    (base := gPtr) (ws := gCur.set (n - 1) (rfG.get .x1)) (i := n)
    (R := wordsAt (sp0 - 16#32) stk4 ⋆
      wordsAt outPtr ((outCur.set (n - 1) (rfF.get .x7)).set n (rfF4.get .x7)) ⋆
      wordsAt fPtr fWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
    (by decide) (by decide) (by decide)
    (by rw [eG4_12, h0i, BitVec.add_zero])
    (by simp [hgCurL, hgL]) (by simp [hgCurL, hgFit]) hgAlN
    (fperm% hdm3) fun dm4 hdm4 =>
    ⟨⟨wordsAt (sp0 - 16#32) stk4 ⋆
      wordsAt outPtr ((outCur.set (n - 1) (rfF.get .x7)).set n (rfF4.get .x7)) ⋆
      wordsAt fPtr fWs ⋆
      wordsAt gPtr ((gCur.set (n - 1) (rfG.get .x1)).set n (rfG4.get .x15)) ⋆ R,
      fperm% hdm4⟩, ?_⟩
  have hro4 : RodataInv dm4 :=
    ⟨wordsAt (sp0 - 16#32) stk4 ⋆
      wordsAt outPtr ((outCur.set (n - 1) (rfF.get .x7)).set n (rfF4.get .x7)) ⋆
      wordsAt fPtr fWs ⋆
      wordsAt gPtr ((gCur.set (n - 1) (rfG.get .x1)).set n (rfG4.get .x15)) ⋆ R,
      fperm% hdm4⟩
  -- Epilogue: `lw ra, 0(sp); addi sp, sp, 16; ret` (`0x05ee..0x05f4`)
  refine pure_step_lw (sz := 2) (rd := .x1) (rs1 := .x2) (imm := 0)
    (base := sp0 - 16#32) (ws := stk4) (i := 0)
    (R := wordsAt outPtr ((outCur.set (n - 1) (rfF.get .x7)).set n (rfF4.get .x7)) ⋆
      wordsAt fPtr fWs ⋆
      wordsAt gPtr ((gCur.set (n - 1) (rfG.get .x1)).set n (rfG4.get .x15)) ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
    (by decide) hro4 (by decide) (by decide)
    (by rw [eG4_2, h0i])
    (by omega) (by omega) hspAl0 (fperm% hdm4) ?_
  refine aluBlockPure_sound (block := [(2, ⟨.ADDI .x2 .x2 (.int64 16)⟩)]) hro4 (by decide) ?_
  rw [show blockBytes [(2, ⟨.ADDI .x2 .x2 (.int64 16)⟩)] = 2 by decide]
  have hraEnd : (evalAluBlock (0x0548 + 56 + 4 + 20 + 4 + 56 + 4 + 20 + 2 + 2)
      [(2, ⟨.ADDI .x2 .x2 (.int64 16)⟩)] (rfG4.set .x1 (stk4[0]'(by omega)))).get .x1 =
        retPc := by
    rf_norm [hstk0]
  refine pure_step_jr (sz := 2) (rs1 := .x1) (by decide) hro4 (by decide) (by decide) hraEnd hev
    (.done _ ?_)
  have hspFin : sp0 - 16#32 + (16 : Int64).toBitVec.setWidth 32 = sp0 := by wnf_omega
  have hmacF := fgp_mac_alt_s u v (fWs[n]'hfL) (gWs[n]'hgL) (d.regs.get .x5) huv hcF
  have hmacG := fgp_mac_alt_s q r (fWs[n]'hfL) (gWs[n]'hgL) (d.regs.get .x6) hqr hcG
  have hF_fin := fg_final_telescope hn1 hfL hgL hoL hInvF hmacF.1 hfBound
  have hG_fin := fg_final_telescope hn1 hfL hgL (by omega : n < gCur.length) hInvG hmacG.1 hgBound
  refine ⟨rfl,
    by
      rf_norm [eG4_2]
      exact hspFin,
    hraEnd,
    by rf_norm [eG4_8],
    by rf_norm [eG4_9],
    ⟨(outCur.set (n - 1) (rfF.get .x7)).set n (rfF4.get .x7),
     (gCur.set (n - 1) (rfG.get .x1)).set n (rfG4.get .x15),
     stk4, by simp, by simp [hgCurL], hstkL,
      by
        rw [eF7, eF4_7]
        exact hF_fin,
      by
        rw [eG1, eG4_15]
        exact hG_fin,
      fperm% hdm4⟩,
    ?_⟩
  dsimp only [sgUpdateFgPairLoopLeak]
  simp only [↓reduceIte]
  rw [show aluBlockLeak (0x04a8 + 2 + 2 + 2) [(2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)] =
    [.fetch 0x04ae#32 2] from rfl]
  rw [show aluBlockLeak (0x0548 + 56 + 4 + 20 + 4 + 56 + 4 + 20 + 2 + 2)
    [(2, ⟨.ADDI .x2 .x2 (.int64 16)⟩)] = [.fetch 0x05f0#32 2] from rfl]
  simp only [aluBlockLeak_append, List.append_assoc, List.cons_append, List.nil_append,
    show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero]
  rfl

set_option maxHeartbeats 600000 in
private theorem sg_update_fg_pair_loop {n : Nat} {sp0 outPtr fPtr gPtr retPc u v q r : BitVec 32}
    {fWs gWs : List (BitVec 32)} {R : Mem 32 → Prop}
    (hn1 : 1 ≤ n) (hn8 : n ≤ 8)
    (hspAl : sp0.toNat % 4 = 0) (hoAl : outPtr.toNat % 4 = 0)
    (hfAl : fPtr.toNat % 4 = 0) (hgAl : gPtr.toNat % 4 = 0) (hev : retPc.toNat % 2 = 0)
    (hfL : n < fWs.length) (hgL : n < gWs.length)
    (hfFit : 4 * fWs.length ≤ 2 ^ 32) (hgFit : 4 * gWs.length ≤ 2 ^ 32)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hqr : q.toInt.natAbs + r.toInt.natAbs ≤ 2 ^ 30)
    (hfBound : ((u.toInt * evalSigned32 (fWs.take (n + 1)) +
      v.toInt * evalSigned32 (gWs.take (n + 1))) / 2 ^ 30).natAbs < 2 ^ (32 * (n + 1) - 1))
    (hgBound : ((q.toInt * evalSigned32 (fWs.take (n + 1)) +
      r.toInt * evalSigned32 (gWs.take (n + 1))) / 2 ^ 30).natAbs < 2 ^ (32 * (n + 1) - 1)) :
    ∀ (rem j : Nat) (d : MachineData 32) (tr : LeakTrace 32)
      (outCur gCur stk4 : List (BitVec 32)),
      1 ≤ j → j + rem = n →
      n < outCur.length → 4 * outCur.length ≤ 2 ^ 32 →
      (hgCurL : gCur.length = gWs.length) → (hstkL : stk4.length = 4) →
      stk4[0]'(by omega) = retPc →
      stk4[1]'(by omega) = BitVec.ofNat 32 rem →
      (∀ k (hk : k < gWs.length), j ≤ k → gCur[k]'(by omega) = gWs[k]'hk) →
      d.regs.get .x2 = sp0 - 16#32 →
      d.regs.get .x8 = u → d.regs.get .x9 = v →
      d.regs.get .x26 = q → d.regs.get .x27 = r →
      d.regs.get .x10 = outPtr + BitVec.ofNat 32 (4 * (j - 1)) →
      d.regs.get .x11 = fPtr + BitVec.ofNat 32 (4 * j) →
      d.regs.get .x12 = gPtr + BitVec.ofNat 32 (4 * j) →
      (d.regs.get .x5).toInt.natAbs ≤ 2 ^ 30 →
      (d.regs.get .x6).toInt.natAbs ≤ 2 ^ 30 →
      ((2 ^ 30 : Int) * (evalWords32 (outCur.take (j - 1)) : Int) +
        (2 ^ (32 * (j - 1)) : Int) *
          ((2 ^ 30 : Int) * ((d.regs.get .x7).toNat / 2 ^ 30 : Int) +
            (2 ^ 32 : Int) * (d.regs.get .x5).toInt) =
        u.toInt * (evalWords32 (fWs.take j) : Int) +
          v.toInt * (evalWords32 (gWs.take j) : Int)) →
      ((2 ^ 30 : Int) * (evalWords32 (gCur.take (j - 1)) : Int) +
        (2 ^ (32 * (j - 1)) : Int) *
          ((2 ^ 30 : Int) * ((d.regs.get .x1).toNat / 2 ^ 30 : Int) +
            (2 ^ 32 : Int) * (d.regs.get .x6).toInt) =
        q.toInt * (evalWords32 (fWs.take j) : Int) +
          r.toInt * (evalWords32 (gWs.take j) : Int)) →
      (d.dmem =⋆ wordsAt (sp0 - 16#32) stk4 ⋆ wordsAt outPtr outCur ⋆
        wordsAt fPtr fWs ⋆ wordsAt gPtr gCur ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) →
      Eventually byteStepCTPure
        (fun st =>
          st.ms.pc = Int64.ofBitVec (BitVec.zeroExtend 64 retPc) ∧
          st.ms.data.regs.get .x2 = sp0 ∧
          st.ms.data.regs.get .x1 = retPc ∧
          st.ms.data.regs.get .x8 = u ∧
          st.ms.data.regs.get .x9 = v ∧
          (∃ outWs' gWs' stk4',
            outWs'.length = outCur.length ∧ gWs'.length = gWs.length ∧ stk4'.length = 4 ∧
            evalSigned32 (outWs'.take (n + 1)) =
              (u.toInt * evalSigned32 (fWs.take (n + 1)) +
                v.toInt * evalSigned32 (gWs.take (n + 1))) / 2 ^ 30 ∧
            evalSigned32 (gWs'.take (n + 1)) =
              (q.toInt * evalSigned32 (fWs.take (n + 1)) +
                r.toInt * evalSigned32 (gWs.take (n + 1))) / 2 ^ 30 ∧
            (st.ms.data.dmem =⋆ wordsAt (sp0 - 16#32) stk4' ⋆ wordsAt outPtr outWs' ⋆
              wordsAt fPtr fWs ⋆ wordsAt gPtr gWs' ⋆
              wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
          st.leak = tr ++ sgUpdateFgPairLoopLeak sp0 outPtr fPtr gPtr j rem retPc)
        ⟨⟨d, Int64.ofNat 0x04a8⟩, tr⟩ := by
  intro rem
  induction rem with
  | zero =>
    exact sg_update_fg_pair_base hn1 hn8 hspAl hoAl hfAl hgAl hev hfL hgL hfFit hgFit
      huv hqr hfBound hgBound
  | succ m ih =>
    intro j d tr outCur gCur stk4 hj1 hjn hoL hoFit hgCurL hstkL hstk0 hstk1 hgSuf
      hsp hu hv hq hr hout hfPtr hgPtr hcF hcG hInvF hInvG hmem
    have hro : RodataInv d.dmem :=
      ⟨wordsAt (sp0 - 16#32) stk4 ⋆ wordsAt outPtr outCur ⋆
        wordsAt fPtr fWs ⋆ wordsAt gPtr gCur ⋆ R, fperm% hmem⟩
    have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have h4i : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
    have hfAlJ : isAligned .W32 (fPtr + BitVec.ofNat 32 (4 * j)) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    have hgAlJ : isAligned .W32 (gPtr + BitVec.ofNat 32 (4 * j)) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    have hspAl4 : isAligned .W32 (sp0 - 16#32 + BitVec.ofNat 32 (4 * 1)) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    have hoAlPrev : isAligned .W32 (outPtr + BitVec.ofNat 32 (4 * (j - 1))) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    have hgAlPrev : isAligned .W32 (gPtr + BitVec.ofNat 32 (4 * (j - 1))) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    have hfJ : j < fWs.length := by omega
    have hgJ : j < gWs.length := by omega
    refine pure_step_lw (sz := 2) (rd := .x13) (rs1 := .x11) (imm := 0)
      (base := fPtr) (ws := fWs) (i := j)
      (R := wordsAt (sp0 - 16#32) stk4 ⋆ wordsAt outPtr outCur ⋆ wordsAt gPtr gCur ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
      (by decide) hro (by decide) (by decide) (by rw [hfPtr, h0i, BitVec.add_zero])
      hfJ hfFit hfAlJ (fperm% hmem) ?_
    refine pure_step_lw (sz := 2) (rd := .x14) (rs1 := .x12) (imm := 0)
      (base := gPtr) (ws := gCur) (i := j)
      (R := wordsAt (sp0 - 16#32) stk4 ⋆ wordsAt outPtr outCur ⋆ wordsAt fPtr fWs ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
      (by decide) hro (by decide) (by decide) (by rf_norm [hgPtr, h0i, BitVec.add_zero])
      (by omega) (by omega) hgAlJ (fperm% hmem) ?_
    refine pure_step_lw (sz := 2) (rd := .x15) (rs1 := .x2) (imm := 4)
      (base := sp0 - 16#32) (ws := stk4) (i := 1)
      (R := wordsAt outPtr outCur ⋆ wordsAt fPtr fWs ⋆ wordsAt gPtr gCur ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
      (by decide) hro (by decide) (by decide) (by rf_norm [hsp, h4i])
      (by omega) (by omega) hspAl4 (fperm% hmem) ?_
    refine aluBlockPure_sound (block := [(2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)]) hro (by decide) ?_
    rw [show blockBytes [(2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)] = 2 by decide]
    refine pure_step_branch (sz := 4) (op := .BEQ .x15 .x0 (.int64 152))
      (taken := false) (tgt := 0x04b4)
      (by decide) hro (by decide) (by decide)
      ⟨.x15, .x0, Or.inl ⟨rfl, (by
        rf_norm [hstk1]
        exact (fgp_bne_succ (by omega)).symm)⟩⟩
      (fun h => absurd h (by decide)) ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show 0x04a8 + 2 + 2 + 2 + 2 + 4 = 0x04b4 from rfl]
    -- Unsigned body for F (`0x04b4..0x04f8`)
    refine aluBlockPure_bind (block := fgpBodyF1 ++ fgpBodyF2 ++ fgpBodyF3) hro (by decide)
      (P := fgpBodyFPost _) (by
        rw [show fgpBodyF1 ++ fgpBodyF2 ++ fgpBodyF3 = fgpBodyF1 ++ (fgpBodyF2 ++ fgpBodyF3) from
          List.append_assoc _ _ _, evalAluBlock_append, evalAluBlock_append]
        exact fgpBodyF_eval _) fun rfF eF => ?_
    rw [show blockBytes (fgpBodyF1 ++ fgpBodyF2 ++ fgpBodyF3) = 60 by decide]
    have hgJeq : gCur[j]'(by omega) = gWs[j]'hgJ := hgSuf j hgJ (Nat.le_refl j)
    have hF_in :
        (evalAluBlock 0x04ae [(2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)]
          (((d.regs.set .x13 (fWs[j]'hfJ)).set .x14 (gCur[j]'(by omega))).set .x15
            (stk4[1]'(by omega)))).get .x8 = u ∧
        (evalAluBlock 0x04ae [(2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)]
          (((d.regs.set .x13 (fWs[j]'hfJ)).set .x14 (gCur[j]'(by omega))).set .x15
            (stk4[1]'(by omega)))).get .x9 = v ∧
        (evalAluBlock 0x04ae [(2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)]
          (((d.regs.set .x13 (fWs[j]'hfJ)).set .x14 (gCur[j]'(by omega))).set .x15
            (stk4[1]'(by omega)))).get .x13 = fWs[j]'hfJ ∧
        (evalAluBlock 0x04ae [(2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)]
          (((d.regs.set .x13 (fWs[j]'hfJ)).set .x14 (gCur[j]'(by omega))).set .x15
            (stk4[1]'(by omega)))).get .x14 = gWs[j]'hgJ ∧
        (evalAluBlock 0x04ae [(2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)]
          (((d.regs.set .x13 (fWs[j]'hfJ)).set .x14 (gCur[j]'(by omega))).set .x15
            (stk4[1]'(by omega)))).get .x7 = d.regs.get .x7 ∧
        (evalAluBlock 0x04ae [(2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)]
          (((d.regs.set .x13 (fWs[j]'hfJ)).set .x14 (gCur[j]'(by omega))).set .x15
            (stk4[1]'(by omega)))).get .x5 = d.regs.get .x5 ∧
        (evalAluBlock 0x04ae [(2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)]
          (((d.regs.set .x13 (fWs[j]'hfJ)).set .x14 (gCur[j]'(by omega))).set .x15
            (stk4[1]'(by omega)))).get .x10 = outPtr + BitVec.ofNat 32 (4 * (j - 1)) ∧
        (evalAluBlock 0x04ae [(2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)]
          (((d.regs.set .x13 (fWs[j]'hfJ)).set .x14 (gCur[j]'(by omega))).set .x15
            (stk4[1]'(by omega)))).get .x11 = fPtr + BitVec.ofNat 32 (4 * (j + 1)) ∧
        (evalAluBlock 0x04ae [(2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)]
          (((d.regs.set .x13 (fWs[j]'hfJ)).set .x14 (gCur[j]'(by omega))).set .x15
            (stk4[1]'(by omega)))).get .x12 = gPtr + BitVec.ofNat 32 (4 * j) ∧
        (evalAluBlock 0x04ae [(2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)]
          (((d.regs.set .x13 (fWs[j]'hfJ)).set .x14 (gCur[j]'(by omega))).set .x15
            (stk4[1]'(by omega)))).get .x2 = sp0 - 16#32 ∧
        (evalAluBlock 0x04ae [(2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)]
          (((d.regs.set .x13 (fWs[j]'hfJ)).set .x14 (gCur[j]'(by omega))).set .x15
            (stk4[1]'(by omega)))).get .x1 = d.regs.get .x1 ∧
        (evalAluBlock 0x04ae [(2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)]
          (((d.regs.set .x13 (fWs[j]'hfJ)).set .x14 (gCur[j]'(by omega))).set .x15
            (stk4[1]'(by omega)))).get .x6 = d.regs.get .x6 ∧
        (evalAluBlock 0x04ae [(2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)]
          (((d.regs.set .x13 (fWs[j]'hfJ)).set .x14 (gCur[j]'(by omega))).set .x15
            (stk4[1]'(by omega)))).get .x26 = q ∧
        (evalAluBlock 0x04ae [(2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)]
          (((d.regs.set .x13 (fWs[j]'hfJ)).set .x14 (gCur[j]'(by omega))).set .x15
            (stk4[1]'(by omega)))).get .x27 = r := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (rf_norm
         try
           first
           | exact hgJeq
           | rw [hfPtr]
             exact bv32_addr_step fPtr j
           | assumption
           | rfl)
    rcases eF with ⟨eF1, eF2, eF5, eF6, eF7, eF8, eF9, eF10, eF11, eF12, eF13, eF14, eF15, eF3,
      eF26, eF27⟩
    dsimp only at eF1 eF2 eF5 eF6 eF7 eF8 eF9 eF10 eF11 eF12 eF13 eF14 eF15 eF3 eF26 eF27
    simp only [hF_in.1, hF_in.2.1, hF_in.2.2.1, hF_in.2.2.2.1, hF_in.2.2.2.2.1, hF_in.2.2.2.2.2.1,
      hF_in.2.2.2.2.2.2.1, hF_in.2.2.2.2.2.2.2.1, hF_in.2.2.2.2.2.2.2.2.1,
      hF_in.2.2.2.2.2.2.2.2.2.1, hF_in.2.2.2.2.2.2.2.2.2.2.1, hF_in.2.2.2.2.2.2.2.2.2.2.2.1,
      hF_in.2.2.2.2.2.2.2.2.2.2.2.2.1, hF_in.2.2.2.2.2.2.2.2.2.2.2.2.2]
      at eF1 eF2 eF5 eF6 eF7 eF8 eF9 eF10 eF11 eF12 eF13 eF14 eF15 eF3 eF26 eF27
    have heF10 : rfF.get .x10 = outPtr + BitVec.ofNat 32 (4 * j) := by
      rw [eF10]
      simpa only [Nat.sub_add_cancel hj1] using bv32_addr_step outPtr (j - 1)
    refine pure_step_sw (sz := 4) (rs2 := .x7) (rs1 := .x10) (imm := -4)
      (base := outPtr) (ws := outCur) (i := j - 1)
      (R := wordsAt (sp0 - 16#32) stk4 ⋆ wordsAt fPtr fWs ⋆ wordsAt gPtr gCur ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
      (by decide) (by decide) (by decide) (by
        rw [heF10]
        exact bv32_addr_sub4 outPtr j hj1)
      (by omega) hoFit hoAlPrev (fperm% hmem) fun dm1 hdm1 =>
      ⟨⟨wordsAt (sp0 - 16#32) stk4 ⋆ wordsAt outPtr (outCur.set (j - 1) (rfF.get .x7)) ⋆
        wordsAt fPtr fWs ⋆ wordsAt gPtr gCur ⋆ R, fperm% hdm1⟩, ?_⟩
    have hro1 : RodataInv dm1 :=
      ⟨wordsAt (sp0 - 16#32) stk4 ⋆ wordsAt outPtr (outCur.set (j - 1) (rfF.get .x7)) ⋆
        wordsAt fPtr fWs ⋆ wordsAt gPtr gCur ⋆ R, fperm% hdm1⟩
    refine aluBlockPure_sound (block := fgpBodyF4) hro1 (by decide) ?_
    rw [show blockBytes fgpBodyF4 = 4 by decide]
    -- Unsigned body for G (`0x04f8..0x053a`)
    refine aluBlockPure_bind (block := fgpBodyG1 ++ fgpBodyG2 ++ fgpBodyG3) hro1 (by decide)
      (P := fgpBodyGPost _) (by
        rw [show fgpBodyG1 ++ fgpBodyG2 ++ fgpBodyG3 = fgpBodyG1 ++ (fgpBodyG2 ++ fgpBodyG3) from
          List.append_assoc _ _ _, evalAluBlock_append, evalAluBlock_append]
        exact fgpBodyG_eval _) fun rfG eG => ?_
    rw [show blockBytes (fgpBodyG1 ++ fgpBodyG2 ++ fgpBodyG3) = 60 by decide]
    let loFJ := u * (fWs[j]'hfJ) + d.regs.get .x5 + v * (gWs[j]'hgJ)
    let cFJ := (d.regs.get .x5).sshiftRight 31 + rvMulhsu u (fWs[j]'hfJ) +
      (if (u * (fWs[j]'hfJ) + d.regs.get .x5).ult (d.regs.get .x5) then 1#32 else 0#32) +
      rvMulhsu v (gWs[j]'hgJ) + (if loFJ.ult (v * (gWs[j]'hgJ)) then 1#32 else 0#32)
    have hG_in :
        (evalAluBlock (0x04b4 + 60 + 4) fgpBodyF4 rfF).get .x26 = q ∧
        (evalAluBlock (0x04b4 + 60 + 4) fgpBodyF4 rfF).get .x27 = r ∧
        (evalAluBlock (0x04b4 + 60 + 4) fgpBodyF4 rfF).get .x13 = fWs[j]'hfJ ∧
        (evalAluBlock (0x04b4 + 60 + 4) fgpBodyF4 rfF).get .x14 = gWs[j]'hgJ ∧
        (evalAluBlock (0x04b4 + 60 + 4) fgpBodyF4 rfF).get .x1 = d.regs.get .x1 ∧
        (evalAluBlock (0x04b4 + 60 + 4) fgpBodyF4 rfF).get .x6 = d.regs.get .x6 ∧
        (evalAluBlock (0x04b4 + 60 + 4) fgpBodyF4 rfF).get .x2 = sp0 - 16#32 ∧
        (evalAluBlock (0x04b4 + 60 + 4) fgpBodyF4 rfF).get .x5 = cFJ ∧
        (evalAluBlock (0x04b4 + 60 + 4) fgpBodyF4 rfF).get .x7 = loFJ ∧
        (evalAluBlock (0x04b4 + 60 + 4) fgpBodyF4 rfF).get .x8 = u ∧
        (evalAluBlock (0x04b4 + 60 + 4) fgpBodyF4 rfF).get .x9 = v ∧
        (evalAluBlock (0x04b4 + 60 + 4) fgpBodyF4 rfF).get .x10 = outPtr + BitVec.ofNat 32 (4 * j) ∧
        (evalAluBlock (0x04b4 + 60 + 4) fgpBodyF4 rfF).get .x11 =
          fPtr + BitVec.ofNat 32 (4 * (j + 1)) ∧
        (evalAluBlock (0x04b4 + 60 + 4) fgpBodyF4 rfF).get .x12 =
          gPtr + BitVec.ofNat 32 (4 * j) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (rf_norm [fgpBodyF4]
         first | rw [eF5, eF3] | rw [BitVec.zero_add, eF15] | assumption)
    rcases eG with ⟨eG1, eG2, eG5, eG6, eG7, eG8, eG9, eG10, eG11, eG12, eG15, eG3, eG26, eG27⟩
    dsimp only at eG1 eG2 eG5 eG6 eG7 eG8 eG9 eG10 eG11 eG12 eG15 eG3 eG26 eG27
    simp only [hG_in.1, hG_in.2.1, hG_in.2.2.1, hG_in.2.2.2.1, hG_in.2.2.2.2.1, hG_in.2.2.2.2.2.1,
      hG_in.2.2.2.2.2.2.1, hG_in.2.2.2.2.2.2.2.1, hG_in.2.2.2.2.2.2.2.2.1,
      hG_in.2.2.2.2.2.2.2.2.2.1, hG_in.2.2.2.2.2.2.2.2.2.2.1, hG_in.2.2.2.2.2.2.2.2.2.2.2.1,
      hG_in.2.2.2.2.2.2.2.2.2.2.2.2.1, hG_in.2.2.2.2.2.2.2.2.2.2.2.2.2]
      at eG1 eG2 eG5 eG6 eG7 eG8 eG9 eG10 eG11 eG12 eG15 eG3 eG26 eG27
    have heG12 : rfG.get .x12 = gPtr + BitVec.ofNat 32 (4 * (j + 1)) := by
      rw [eG12]
      exact bv32_addr_step gPtr j
    refine pure_step_sw (sz := 4) (rs2 := .x1) (rs1 := .x12) (imm := -8)
      (base := gPtr) (ws := gCur) (i := j - 1)
      (R := wordsAt (sp0 - 16#32) stk4 ⋆ wordsAt outPtr (outCur.set (j - 1) (rfF.get .x7)) ⋆
        wordsAt fPtr fWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
      (by decide) (by decide) (by decide) (by
        rw [heG12]
        exact bv32_addr_sub8 gPtr j hj1)
      (by omega) (by omega) hgAlPrev (fperm% hdm1) fun dm2 hdm2 =>
      ⟨⟨wordsAt (sp0 - 16#32) stk4 ⋆ wordsAt outPtr (outCur.set (j - 1) (rfF.get .x7)) ⋆
        wordsAt fPtr fWs ⋆ wordsAt gPtr (gCur.set (j - 1) (rfG.get .x1)) ⋆ R,
        fperm% hdm2⟩, ?_⟩
    have hro2 : RodataInv dm2 :=
      ⟨wordsAt (sp0 - 16#32) stk4 ⋆ wordsAt outPtr (outCur.set (j - 1) (rfF.get .x7)) ⋆
        wordsAt fPtr fWs ⋆ wordsAt gPtr (gCur.set (j - 1) (rfG.get .x1)) ⋆ R,
        fperm% hdm2⟩
    refine aluBlockPure_sound (block := [(2, ⟨.ADD .x6 .x6 .x3⟩)]) hro2 (by decide) ?_
    rw [show blockBytes [(2, ⟨.ADD .x6 .x6 .x3⟩)] = 2 by decide]
    refine pure_step_lw (sz := 2) (rd := .x13) (rs1 := .x2) (imm := 4)
      (base := sp0 - 16#32) (ws := stk4) (i := 1)
      (R := wordsAt outPtr (outCur.set (j - 1) (rfF.get .x7)) ⋆
        wordsAt fPtr fWs ⋆ wordsAt gPtr (gCur.set (j - 1) (rfG.get .x1)) ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
      (by decide) hro2 (by decide) (by decide) (by rf_norm [eG2, h4i])
      (by omega) (by omega) hspAl4 (fperm% hdm2) ?_
    refine aluBlockPure_sound (block := fgpBodyTail) hro2 (by decide) ?_
    rw [show blockBytes fgpBodyTail = 4 by decide]
    have hcntDec : (evalAluBlock (0x04b4 + 60 + 4 + 4 + 60 + 4 + 2 + 2) fgpBodyTail
        ((evalAluBlock (0x04b4 + 60 + 4 + 4 + 60 + 4) [(2, ⟨.ADD .x6 .x6 .x3⟩)] rfG).set .x13
          (stk4[1]'(by omega)))).get .x13 = BitVec.ofNat 32 m := by
      rf_norm [fgpBodyTail, hstk1]
      exact bv32_add_neg1_eq (by omega) (by omega)
    refine pure_step_sw (sz := 2) (rs2 := .x13) (rs1 := .x2) (imm := 4)
      (base := sp0 - 16#32) (ws := stk4) (i := 1)
      (R := wordsAt outPtr (outCur.set (j - 1) (rfF.get .x7)) ⋆
        wordsAt fPtr fWs ⋆ wordsAt gPtr (gCur.set (j - 1) (rfG.get .x1)) ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
      (by decide) (by decide) (by decide)
      (by rf_norm [fgpBodyTail, eG2, h4i])
      (by omega) (by omega) hspAl4 (fperm% hdm2) fun dm3 hdm3 =>
      ⟨⟨wordsAt (sp0 - 16#32) (stk4.set 1 ((evalAluBlock
        (0x04b4 + 60 + 4 + 4 + 60 + 4 + 2 + 2) fgpBodyTail
          ((evalAluBlock (0x04b4 + 60 + 4 + 4 + 60 + 4) [(2, ⟨.ADD .x6 .x6 .x3⟩)] rfG).set .x13
            (stk4[1]'(by omega)))).get .x13)) ⋆
        wordsAt outPtr (outCur.set (j - 1) (rfF.get .x7)) ⋆
        wordsAt fPtr fWs ⋆ wordsAt gPtr (gCur.set (j - 1) (rfG.get .x1)) ⋆ R,
        fperm% hdm3⟩, ?_⟩
    have hro3 : RodataInv dm3 :=
      ⟨wordsAt (sp0 - 16#32) (stk4.set 1 ((evalAluBlock
        (0x04b4 + 60 + 4 + 4 + 60 + 4 + 2 + 2) fgpBodyTail
          ((evalAluBlock (0x04b4 + 60 + 4 + 4 + 60 + 4) [(2, ⟨.ADD .x6 .x6 .x3⟩)] rfG).set .x13
            (stk4[1]'(by omega)))).get .x13)) ⋆
        wordsAt outPtr (outCur.set (j - 1) (rfF.get .x7)) ⋆
        wordsAt fPtr fWs ⋆ wordsAt gPtr (gCur.set (j - 1) (rfG.get .x1)) ⋆ R,
        fperm% hdm3⟩
    refine aluBlockPure_sound (block := [(2, ⟨.ADDI .x0 .x0 (.int64 0)⟩)]) hro3 (by decide) ?_
    rw [show blockBytes [(2, ⟨.ADDI .x0 .x0 (.int64 0)⟩)] = 2 by decide]
    refine pure_step_branch (sz := 4) (op := .BGE .x13 .x0 (.int64 (-156)))
      (taken := true) (tgt := 0x04a8)
      (by decide) hro3 (by decide) (by decide)
      ⟨.x13, .x0, Or.inr (Or.inr (Or.inr ⟨rfl, by
        rf_norm [fgpBodyTail]
        rw [hstk1, bv32_add_neg1_eq (by omega) (by omega),
          show m + 1 - 1 = m from Nat.add_sub_cancel m 1, fgp_bge_nonneg (by omega)]
        rfl⟩))⟩
      (fun _ => ⟨by decide, by decide, by decide⟩) ?_
    have hmacF := fgp_mac_alt_u u v (fWs[j]'hfJ) (gWs[j]'hgJ) (d.regs.get .x5) huv hcF
    have hmacG := fgp_mac_alt_u q r (fWs[j]'hfJ) (gWs[j]'hgJ) (d.regs.get .x6) hqr hcG
    have hInvF' := fg_step_telescope (u := u) (v := v) (fWs := fWs) (gWs := gWs) (outWs := outCur)
      (j := j - 1) (by omega) (by omega) (by omega)
      (by simpa only [Nat.sub_add_cancel hj1] using hInvF)
      (by simpa only [Nat.sub_add_cancel hj1] using hmacF.1)
    have hInvG' := fg_step_telescope (u := q) (v := r) (fWs := fWs) (gWs := gWs) (outWs := gCur)
      (j := j - 1) (by omega) (by omega) (by omega : j - 1 < gCur.length)
      (by simpa only [Nat.sub_add_cancel hj1] using hInvG)
      (by simpa only [Nat.sub_add_cancel hj1] using hmacG.1)
    have hsub1 : j - 1 + 1 = j := Nat.sub_add_cancel hj1
    have hsub2 : j - 1 + 2 = j + 1 := by omega
    rw [hsub1, hsub2] at hInvF' hInvG'
    let stkNext := stk4.set 1 ((evalAluBlock (0x04b4 + 60 + 4 + 4 + 60 + 4 + 2 + 2) fgpBodyTail
      ((evalAluBlock (0x04b4 + 60 + 4 + 4 + 60 + 4) [(2, ⟨.ADD .x6 .x6 .x3⟩)] rfG).set .x13
        (stk4[1]'(by omega)))).get .x13)
    refine eventually_mono
      (ih (j + 1) _ _ (outCur.set (j - 1) (rfF.get .x7)) (gCur.set (j - 1) (rfG.get .x1)) stkNext
        (by omega) (by omega) (by simp [hoL]) (by simp [hoFit]) (by simp [hgCurL])
        (by simp [stkNext, hstkL])
        (by
          dsimp only [stkNext]
          rw [List.getElem_set_ne (by decide)]
          exact hstk0)
        (by
          dsimp only [stkNext]
          rw [List.getElem_set_self (by simp [hstkL])]
          exact hcntDec)
        (fun k hk hkj => by
          rw [List.getElem_set_ne (by omega)]
          exact hgSuf k hk (by omega))
        (by rf_norm [fgpBodyTail, eG2])
        (by rf_norm [fgpBodyTail, eG8])
        (by rf_norm [fgpBodyTail, eG9])
        (by rf_norm [fgpBodyTail, eG26])
        (by rf_norm [fgpBodyTail, eG27])
        (by
          rf_norm [fgpBodyTail, eG10]
          rfl)
        (by rf_norm [fgpBodyTail, eG11])
        (by rf_norm [fgpBodyTail, heG12])
        (by
          rf_norm [fgpBodyTail, eG5]
          exact hmacF.2)
        (by
          rf_norm [fgpBodyTail, eG6, eG3]
          exact hmacG.2)
        (by
          rf_norm [fgpBodyTail, eG5, eG7, eF7]
          exact hInvF')
        (by
          rf_norm [fgpBodyTail, BitVec.zero_add, eG15, eG6, eG3, eG1]
          exact hInvG')
        (by
          dsimp only [stkNext]
          fperm hdm3))
      fun st hst => ?_
    rcases hst with ⟨hpc, hsp', hra', hu', hv', ⟨outWs', gWs', stk4', hoL', hgL', hsL',
      hEvF, hEvG, hdm'⟩, hlk⟩
    refine ⟨hpc, hsp', hra', hu', hv',
      ⟨outWs', gWs', stk4', by simpa using hoL', hgL', hsL', hEvF, hEvG, hdm'⟩, ?_⟩
    rw [hlk]
    dsimp only [sgUpdateFgPairLoopLeak]
    rw [show aluBlockLeak (0x04a8 + 2 + 2 + 2) [(2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)] =
      [.fetch 0x04ae#32 2] from rfl]
    rw [show aluBlockLeak (0x04b4 + 60 + 4 + 4 + 60 + 4) [(2, ⟨.ADD .x6 .x6 .x3⟩)] =
      [.fetch 0x0538#32 2] from rfl]
    rw [show aluBlockLeak (0x04b4 + 60 + 4 + 4 + 60 + 4 + 2 + 2 + 4 + 2)
      [(2, ⟨.ADDI .x0 .x0 (.int64 0)⟩)] = [.fetch 0x0542#32 2] from rfl]
    simp only [aluBlockLeak_append, List.append_assoc, List.cons_append, List.nil_append]
    rfl

/-! ## 5. Top-Level `sg_update_fg_pair_spec` (`0x0460..0x05f4`) -/

private def fgpProABPost (rf rf' : RegFile 32) : Prop :=
  let u := rf.get .x8
  let v := rf.get .x9
  let f0 := rf.get .x13
  let g0 := rf.get .x14
  let lo := u * f0 + v * g0
  let c := rvMulhsu u f0 + rvMulhsu v g0 + (if lo.ult (v * g0) then 1#32 else 0#32)
  rf'.get .x2 = rf.get .x2 ∧ rf'.get .x5 = c ∧
  rf'.get .x6 = rf.get .x6 + (-1 : Int64).toBitVec.setWidth 32 ∧
  rf'.get .x7 = lo ∧ rf'.get .x8 = u ∧ rf'.get .x9 = v ∧
  rf'.get .x10 = rf.get .x10 ∧ rf'.get .x11 = rf.get .x11 ∧ rf'.get .x12 = rf.get .x12 ∧
  rf'.get .x13 = f0 ∧ rf'.get .x14 = g0 ∧
  rf'.get .x26 = rf.get .x26 ∧ rf'.get .x27 = rf.get .x27

private theorem fgpProAB_eval (rf : RegFile 32) :
    fgpProABPost rf (evalAluBlock 0x047c fgpProB (evalAluBlock 0x0468 fgpProA rf)) := by
  dsimp only [fgpProABPost, fgpProA, fgpProB]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rf_norm

private def fgpProCDPost (rf rf' : RegFile 32) : Prop :=
  let q := rf.get .x26
  let r := rf.get .x27
  let f0 := rf.get .x13
  let g0 := rf.get .x14
  let lo := q * f0 + r * g0
  let c := rvMulhsu q f0 + rvMulhsu r g0 + (if lo.ult (r * g0) then 1#32 else 0#32)
  rf'.get .x1 = lo ∧ rf'.get .x2 = rf.get .x2 ∧
  rf'.get .x5 = rf.get .x5 ∧ rf'.get .x6 = c ∧
  rf'.get .x7 = rf.get .x7 ∧ rf'.get .x8 = rf.get .x8 ∧ rf'.get .x9 = rf.get .x9 ∧
  rf'.get .x10 = rf.get .x10 ∧
  rf'.get .x11 = rf.get .x11 + (4 : Int64).toBitVec.setWidth 32 ∧
  rf'.get .x12 = rf.get .x12 + (4 : Int64).toBitVec.setWidth 32 ∧
  rf'.get .x26 = q ∧ rf'.get .x27 = r

private theorem fgpProCD_eval (rf : RegFile 32) :
    fgpProCDPost rf (evalAluBlock 0x049c fgpProD (evalAluBlock 0x0488 fgpProC rf)) := by
  dsimp only [fgpProCDPost, fgpProC, fgpProD]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rf_norm

/-- Exact CT machine-code spec for `sg_update_fg_pair` (`0x0460..0x05f4`):
simultaneously computes `outF := (u*f + v*g) >> 30` and in-place `g := (q*f + r*g) >> 30`
over `n + 1` signed limbs (`1 ≤ n ≤ 8`) with public-only CT leak trace. -/
theorem sg_update_fg_pair_spec {d : MachineData 32} {tr : LeakTrace 32}
    {sp0 outPtr fPtr gPtr retPc u v q r : BitVec 32} {n : Nat}
    {outWs fWs gWs stk4 : List (BitVec 32)} {R : Mem 32 → Prop}
    (hn1 : 1 ≤ n) (hn8 : n ≤ 8) (hstkL : stk4.length = 4)
    (hspAl : sp0.toNat % 4 = 0) (hoAl : outPtr.toNat % 4 = 0)
    (hfAl : fPtr.toNat % 4 = 0) (hgAl : gPtr.toNat % 4 = 0) (hev : retPc.toNat % 2 = 0)
    (hoL : n < outWs.length) (hfL : n < fWs.length) (hgL : n < gWs.length)
    (hoFit : 4 * outWs.length ≤ 2 ^ 32) (hfFit : 4 * fWs.length ≤ 2 ^ 32)
    (hgFit : 4 * gWs.length ≤ 2 ^ 32)
    (hsp : d.regs.get .x2 = sp0) (hra : d.regs.get .x1 = retPc)
    (hout : d.regs.get .x10 = outPtr) (hfPtr : d.regs.get .x11 = fPtr)
    (hgPtr : d.regs.get .x12 = gPtr)
    (hu : d.regs.get .x8 = u) (hv : d.regs.get .x9 = v)
    (hq : d.regs.get .x26 = q) (hr : d.regs.get .x27 = r)
    (hnReg : d.regs.get .x6 = BitVec.ofNat 32 n)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hqr : q.toInt.natAbs + r.toInt.natAbs ≤ 2 ^ 30)
    (hdvdF : (2 ^ 30 : Int) ∣
      (u.toInt * evalSigned32 (fWs.take (n + 1)) + v.toInt * evalSigned32 (gWs.take (n + 1))))
    (hdvdG : (2 ^ 30 : Int) ∣
      (q.toInt * evalSigned32 (fWs.take (n + 1)) + r.toInt * evalSigned32 (gWs.take (n + 1))))
    (hfBound : ((u.toInt * evalSigned32 (fWs.take (n + 1)) +
      v.toInt * evalSigned32 (gWs.take (n + 1))) / 2 ^ 30).natAbs < 2 ^ (32 * (n + 1) - 1))
    (hgBound : ((q.toInt * evalSigned32 (fWs.take (n + 1)) +
      r.toInt * evalSigned32 (gWs.take (n + 1))) / 2 ^ 30).natAbs < 2 ^ (32 * (n + 1) - 1))
    (hmem : d.dmem =⋆ wordsAt (sp0 - 16#32) stk4 ⋆ wordsAt outPtr outWs ⋆
      wordsAt fPtr fWs ⋆ wordsAt gPtr gWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) :
    Eventually byteStepCTPure
      (fun st =>
        st.ms.pc = Int64.ofBitVec (BitVec.zeroExtend 64 retPc) ∧
        st.ms.data.regs.get .x2 = sp0 ∧
        st.ms.data.regs.get .x1 = retPc ∧
        st.ms.data.regs.get .x8 = u ∧
        st.ms.data.regs.get .x9 = v ∧
        (∃ outWs' gWs' stk4',
          outWs'.length = outWs.length ∧ gWs'.length = gWs.length ∧ stk4'.length = 4 ∧
          evalSigned32 (outWs'.take (n + 1)) =
            (u.toInt * evalSigned32 (fWs.take (n + 1)) +
              v.toInt * evalSigned32 (gWs.take (n + 1))) / 2 ^ 30 ∧
          evalSigned32 (gWs'.take (n + 1)) =
            (q.toInt * evalSigned32 (fWs.take (n + 1)) +
              r.toInt * evalSigned32 (gWs.take (n + 1))) / 2 ^ 30 ∧
          (st.ms.data.dmem =⋆ wordsAt (sp0 - 16#32) stk4' ⋆ wordsAt outPtr outWs' ⋆
            wordsAt fPtr fWs ⋆ wordsAt gPtr gWs' ⋆
            wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
        st.leak = tr ++ sgUpdateFgPairLeak sp0 outPtr fPtr gPtr n retPc)
      ⟨⟨d, Int64.ofNat 0x0460⟩, tr⟩ := by
  have hro : RodataInv d.dmem :=
    ⟨wordsAt (sp0 - 16#32) stk4 ⋆ wordsAt outPtr outWs ⋆
      wordsAt fPtr fWs ⋆ wordsAt gPtr gWs ⋆ R, fperm% hmem⟩
  have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h4i : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have hsp16 : sp0 + (-16 : Int64).toBitVec.setWidth 32 = sp0 - 16#32 := by wnf_omega
  have hspAl0 : isAligned .W32 (sp0 - 16#32 + BitVec.ofNat 32 (4 * 0)) = true := by
    rw [BitVec.add_zero]
    exact isAligned_w32_of_mod (by wnf_omega)
  have hspAl4 : isAligned .W32 (sp0 - 16#32 + BitVec.ofNat 32 (4 * 1)) = true :=
    isAligned_w32_of_mod (by wnf_omega)
  have hfAl0 : isAligned .W32 (fPtr + BitVec.ofNat 32 (4 * 0)) = true := by
    rw [BitVec.add_zero]
    exact isAligned_w32_of_mod hfAl
  have hgAl0 : isAligned .W32 (gPtr + BitVec.ofNat 32 (4 * 0)) = true := by
    rw [BitVec.add_zero]
    exact isAligned_w32_of_mod hgAl
  refine aluBlockPure_sound (block := [(2, ⟨.ADDI .x2 .x2 (.int64 (-16))⟩)]) hro (by decide) ?_
  rw [show blockBytes [(2, ⟨.ADDI .x2 .x2 (.int64 (-16))⟩)] = 2 by decide]
  refine pure_step_sw (sz := 2) (rs2 := .x1) (rs1 := .x2) (imm := 0)
    (base := sp0 - 16#32) (ws := stk4) (i := 0)
    (R := wordsAt outPtr outWs ⋆ wordsAt fPtr fWs ⋆ wordsAt gPtr gWs ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
    (by decide) (by decide) (by decide) (by rf_norm [hsp, hsp16, h0i])
    (by omega) (by omega) hspAl0 (fperm% hmem) fun dm1 hdm1 =>
    ⟨⟨wordsAt (sp0 - 16#32) (stk4.set 0 _) ⋆ wordsAt outPtr outWs ⋆
      wordsAt fPtr fWs ⋆ wordsAt gPtr gWs ⋆ R, fperm% hdm1⟩, ?_⟩
  have hro1 : RodataInv dm1 :=
    ⟨wordsAt (sp0 - 16#32) (stk4.set 0 _) ⋆ wordsAt outPtr outWs ⋆
      wordsAt fPtr fWs ⋆ wordsAt gPtr gWs ⋆ R, fperm% hdm1⟩
  have hra0 : (evalAluBlock 0x0460 [(2, ⟨.ADDI .x2 .x2 (.int64 (-16))⟩)] d.regs).get .x1 =
      retPc := by rf_norm [hra]
  refine pure_step_lw (sz := 2) (rd := .x13) (rs1 := .x11) (imm := 0)
    (base := fPtr) (ws := fWs) (i := 0)
    (R := wordsAt (sp0 - 16#32) (stk4.set 0 _) ⋆ wordsAt outPtr outWs ⋆ wordsAt gPtr gWs ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
    (by decide) hro1 (by decide) (by decide) (by rf_norm [hfPtr, h0i])
    (by omega) hfFit hfAl0 (fperm% hdm1) ?_
  refine pure_step_lw (sz := 2) (rd := .x14) (rs1 := .x12) (imm := 0)
    (base := gPtr) (ws := gWs) (i := 0)
    (R := wordsAt (sp0 - 16#32) (stk4.set 0 _) ⋆ wordsAt outPtr outWs ⋆ wordsAt fPtr fWs ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
    (by decide) hro1 (by decide) (by decide) (by rf_norm [hgPtr, h0i])
    (by omega) hgFit hgAl0 (fperm% hdm1) ?_
  refine aluBlockPure_bind (block := fgpProA ++ fgpProB) hro1 (by decide) (P := fgpProABPost _)
    (by
      rw [evalAluBlock_append]
      exact fgpProAB_eval _) fun rfAB eAB => ?_
  rw [show blockBytes (fgpProA ++ fgpProB) = 30 by decide]
  have hAB_in :
      (((evalAluBlock 0x0460 [(2, ⟨.ADDI .x2 .x2 (.int64 (-16))⟩)] d.regs).set .x13
        (fWs[0]'(by omega))).set .x14 (gWs[0]'(by omega))).get .x8 = u ∧
      (((evalAluBlock 0x0460 [(2, ⟨.ADDI .x2 .x2 (.int64 (-16))⟩)] d.regs).set .x13
        (fWs[0]'(by omega))).set .x14 (gWs[0]'(by omega))).get .x9 = v ∧
      (((evalAluBlock 0x0460 [(2, ⟨.ADDI .x2 .x2 (.int64 (-16))⟩)] d.regs).set .x13
        (fWs[0]'(by omega))).set .x14 (gWs[0]'(by omega))).get .x13 = fWs[0]'(by omega) ∧
      (((evalAluBlock 0x0460 [(2, ⟨.ADDI .x2 .x2 (.int64 (-16))⟩)] d.regs).set .x13
        (fWs[0]'(by omega))).set .x14 (gWs[0]'(by omega))).get .x14 = gWs[0]'(by omega) ∧
      (((evalAluBlock 0x0460 [(2, ⟨.ADDI .x2 .x2 (.int64 (-16))⟩)] d.regs).set .x13
        (fWs[0]'(by omega))).set .x14 (gWs[0]'(by omega))).get .x2 = sp0 - 16#32 ∧
      (((evalAluBlock 0x0460 [(2, ⟨.ADDI .x2 .x2 (.int64 (-16))⟩)] d.regs).set .x13
        (fWs[0]'(by omega))).set .x14 (gWs[0]'(by omega))).get .x6 = BitVec.ofNat 32 n ∧
      (((evalAluBlock 0x0460 [(2, ⟨.ADDI .x2 .x2 (.int64 (-16))⟩)] d.regs).set .x13
        (fWs[0]'(by omega))).set .x14 (gWs[0]'(by omega))).get .x10 = outPtr ∧
      (((evalAluBlock 0x0460 [(2, ⟨.ADDI .x2 .x2 (.int64 (-16))⟩)] d.regs).set .x13
        (fWs[0]'(by omega))).set .x14 (gWs[0]'(by omega))).get .x11 = fPtr ∧
      (((evalAluBlock 0x0460 [(2, ⟨.ADDI .x2 .x2 (.int64 (-16))⟩)] d.regs).set .x13
        (fWs[0]'(by omega))).set .x14 (gWs[0]'(by omega))).get .x12 = gPtr ∧
      (((evalAluBlock 0x0460 [(2, ⟨.ADDI .x2 .x2 (.int64 (-16))⟩)] d.regs).set .x13
        (fWs[0]'(by omega))).set .x14 (gWs[0]'(by omega))).get .x26 = q ∧
      (((evalAluBlock 0x0460 [(2, ⟨.ADDI .x2 .x2 (.int64 (-16))⟩)] d.regs).set .x13
        (fWs[0]'(by omega))).set .x14 (gWs[0]'(by omega))).get .x27 = r := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rf_norm [hu]
    · rf_norm [hv]
    · rf_norm
    · rf_norm
    · rf_norm [hsp, hsp16]
    · rf_norm [hnReg]
    · rf_norm [hout]
    · rf_norm [hfPtr]
    · rf_norm [hgPtr]
    · rf_norm [hq]
    · rf_norm [hr]
  rcases eAB with ⟨eAB2, eAB5, eAB6, eAB7, eAB8, eAB9, eAB10, eAB11, eAB12, eAB13, eAB14,
    eAB26, eAB27⟩
  dsimp only at eAB2 eAB5 eAB6 eAB7 eAB8 eAB9 eAB10 eAB11 eAB12 eAB13 eAB14 eAB26 eAB27
  simp only [hAB_in.1, hAB_in.2.1, hAB_in.2.2.1, hAB_in.2.2.2.1, hAB_in.2.2.2.2.1,
    hAB_in.2.2.2.2.2.1,
    hAB_in.2.2.2.2.2.2.1, hAB_in.2.2.2.2.2.2.2.1, hAB_in.2.2.2.2.2.2.2.2.1,
    hAB_in.2.2.2.2.2.2.2.2.2.1, hAB_in.2.2.2.2.2.2.2.2.2.2]
    at eAB2 eAB5 eAB6 eAB7 eAB8 eAB9 eAB10 eAB11 eAB12 eAB13 eAB14 eAB26 eAB27
  have heAB6 : rfAB.get .x6 = BitVec.ofNat 32 (n - 1) := by
    rw [eAB6]
    exact bv32_add_neg1_eq (by omega) hn8
  refine pure_step_sw (sz := 2) (rs2 := .x6) (rs1 := .x2) (imm := 4)
    (base := sp0 - 16#32) (ws := stk4.set 0 _) (i := 1)
    (R := wordsAt outPtr outWs ⋆ wordsAt fPtr fWs ⋆ wordsAt gPtr gWs ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
    (by decide) (by decide) (by decide) (by rw [eAB2, h4i])
    (by simp [hstkL]) (by simp [hstkL]) hspAl4 (fperm% hdm1) fun dm2 hdm2 =>
    ⟨⟨wordsAt (sp0 - 16#32) ((stk4.set 0 _).set 1 (rfAB.get .x6)) ⋆ wordsAt outPtr outWs ⋆
      wordsAt fPtr fWs ⋆ wordsAt gPtr gWs ⋆ R, fperm% hdm2⟩, ?_⟩
  have hro2 : RodataInv dm2 :=
    ⟨wordsAt (sp0 - 16#32) ((stk4.set 0 _).set 1 (rfAB.get .x6)) ⋆ wordsAt outPtr outWs ⋆
      wordsAt fPtr fWs ⋆ wordsAt gPtr gWs ⋆ R, fperm% hdm2⟩
  refine aluBlockPure_bind (block := fgpProC ++ fgpProD) hro2 (by decide) (P := fgpProCDPost _)
    (by
      rw [evalAluBlock_append]
      exact fgpProCD_eval _) fun rfCD eCD => ?_
  rw [show blockBytes (fgpProC ++ fgpProD) = 32 by decide]
  rcases eCD with ⟨eCD1, eCD2, eCD5, eCD6, eCD7, eCD8, eCD9, eCD10, eCD11, eCD12, eCD26, eCD27⟩
  dsimp only at eCD1 eCD2 eCD5 eCD6 eCD7 eCD8 eCD9 eCD10 eCD11 eCD12 eCD26 eCD27
  simp only [eAB2, eAB5, eAB7, eAB8, eAB9, eAB10, eAB11, eAB12, eAB13, eAB14, eAB26,
    eAB27] at eCD1 eCD2 eCD5 eCD6 eCD7 eCD8 eCD9 eCD10 eCD11 eCD12 eCD26 eCD27
  have hmacF0 := fgp_limb0_mac u v (fWs[0]'(by omega)) (gWs[0]'(by omega)) huv
  have hmacG0 := fgp_limb0_mac q r (fWs[0]'(by omega)) (gWs[0]'(by omega)) hqr
  have hdivF0 := fg_limb0_div30 hfL hgL hdvdF
  have hdivG0 := fg_limb0_div30 hfL hgL hdvdG
  have hInvF0 : (2 ^ 30 : Int) * (evalWords32 (outWs.take 0) : Int) +
      (2 ^ (32 * 0) : Int) *
        ((2 ^ 30 : Int) * ((u * fWs[0]'(by omega) + v * gWs[0]'(by omega)).toNat / 2 ^ 30 : Int) +
          (2 ^ 32 : Int) * (rfCD.get .x5).toInt) =
      u.toInt * (evalWords32 (fWs.take 1) : Int) + v.toInt * (evalWords32 (gWs.take 1) : Int) := by
    rw [eCD5]
    have hf1 : evalWords32 (fWs.take 1) = (fWs[0]'(by omega)).toNat := by
      rw [evalWords32_take_succ fWs (by omega)]
      simp [evalWords32_nil]
    have hg1 : evalWords32 (gWs.take 1) = (gWs[0]'(by omega)).toNat := by
      rw [evalWords32_take_succ gWs (by omega)]
      simp [evalWords32_nil]
    rw [hf1, hg1, List.take_zero, evalWords32_nil]
    have hsplit : ((u * fWs[0]'(by omega) + v * gWs[0]'(by omega)).toNat : Int) =
        (2 ^ 30 : Int) * ((u * fWs[0]'(by omega) + v * gWs[0]'(by
          omega)).toNat / 2 ^ 30 : Int) := by
      omega
    dsimp only at hmacF0
    omega
  have hInvG0 : (2 ^ 30 : Int) * (evalWords32 (gWs.take 0) : Int) +
      (2 ^ (32 * 0) : Int) *
        ((2 ^ 30 : Int) * ((q * fWs[0]'(by omega) + r * gWs[0]'(by omega)).toNat / 2 ^ 30 : Int) +
          (2 ^ 32 : Int) * (rfCD.get .x6).toInt) =
      q.toInt * (evalWords32 (fWs.take 1) : Int) + r.toInt * (evalWords32 (gWs.take 1) : Int) := by
    rw [eCD6]
    have hf1 : evalWords32 (fWs.take 1) = (fWs[0]'(by omega)).toNat := by
      rw [evalWords32_take_succ fWs (by omega)]
      simp [evalWords32_nil]
    have hg1 : evalWords32 (gWs.take 1) = (gWs[0]'(by omega)).toNat := by
      rw [evalWords32_take_succ gWs (by omega)]
      simp [evalWords32_nil]
    rw [hf1, hg1, List.take_zero, evalWords32_nil]
    have hsplit : ((q * fWs[0]'(by omega) + r * gWs[0]'(by omega)).toNat : Int) =
        (2 ^ 30 : Int) * ((q * fWs[0]'(by omega) + r * gWs[0]'(by
          omega)).toNat / 2 ^ 30 : Int) := by
      omega
    dsimp only at hmacG0
    omega
  let stk4' := (stk4.set 0 ((evalAluBlock 0x0460 [(2, ⟨.ADDI .x2 .x2 (.int64
    (-16))⟩)] d.regs).get .x1)).set 1 (rfAB.get .x6)
  refine eventually_mono
    (sg_update_fg_pair_loop (R := R) hn1 hn8 hspAl hoAl hfAl hgAl hev hfL hgL hfFit hgFit huv hqr
      hfBound hgBound (n - 1) 1 _ _ outWs gWs stk4'
      (Nat.le_refl 1) (by omega) hoL hoFit rfl (by simp [stk4', hstkL])
      (by
        dsimp only [stk4']
        rw [List.getElem_set_ne (by decide), List.getElem_set_self (by simp [hstkL])]
        exact hra0)
      (by
        dsimp only [stk4']
        rw [List.getElem_set_self (by simp [hstkL])]
        exact heAB6)
      (fun _ _ _ => rfl)
      eCD2 eCD8 eCD9 eCD26 eCD27
      (by
        rw [eCD10]
        simp [BitVec.add_zero])
      (by rw [eCD11, h4i])
      (by rw [eCD12, h4i])
      (by
        rw [eCD5]
        exact hmacF0.2)
      (by
        rw [eCD6]
        exact hmacG0.2)
      (by
        rw [eCD7]
        exact hInvF0)
      (by
        rw [eCD1]
        exact hInvG0)
      (by
        dsimp only [stk4']
        fperm hdm2))
    fun st hst => ?_
  rcases hst with ⟨hpc, hsp', hra', hu', hv', hEx, hlk⟩
  refine ⟨hpc, hsp', hra', hu', hv', hEx, ?_⟩
  rw [hlk]
  dsimp only [sgUpdateFgPairLeak]
  rw [show aluBlockLeak 0x0460 [(2, ⟨.ADDI .x2 .x2 (.int64 (-16))⟩)] =
    [.fetch 0x0460#32 2] from rfl]
  simp only [aluBlockLeak_append, List.append_assoc, List.cons_append, List.nil_append,
    show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero]
  rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB
