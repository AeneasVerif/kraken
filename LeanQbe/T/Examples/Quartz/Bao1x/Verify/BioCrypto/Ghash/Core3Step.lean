/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash.Core3Mem
import Kraken.RISCV.Regs
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 3 `CTByteSem` Stepping & `BioIsa.stepCore` Lifter (`BioCrypto.Ghash.Core3Step`)

Provides:
1. CPS `CtReach` judgment over `Kraken.RISCV.CT.byteStepCT` (`Config.rv32imc`, `CtProfile.bao1x`,
   `ghashImg`, `0#32`)
   and 1-step rules (`ct_alu3`, `ct_imm`, `ct_lw`, `ct_sw`, `ct_jal`, `ct_ret`, `ct_branch`) plus
   typed `GhashMemState` wrappers (`ct_lw_sram`, `ct_sw_sram`, `ct_lw_mbCmd`, `ct_lw_mbBody`,
   `ct_sw_mbBody`, `ct_sw_mbAck`, `ct_lw_dma`).
2. Pure `BioIsa` execution judgment `BioCoreExec3` (ZERO Kraken types in its definition!)
   tracking `bioCoreSteps 3`, `StepPrecondStream 3` (for `qPicoRv32`), `NoQuantumAccess`,
   `BioCoreGpioIrrel`, Core 3 IMEM preservation, `peri_gutter_sink` untouched at EVERY step, and
   strict zero-contention framing of Cores `0..2`, `fifos`, `eventBits`, `fifoEvents`, `gpio`,
   `filter`, and `irqCfg`.
3. DMA-capable lifter `bioCoreExec3_of_ctReach` (using `stepCore_simulates_byteStep1_scratch`)
   and 1-step `c.mv rd, x31` clock-read rule `bioCoreExec3_cmv_x31`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. CPS `CtReach` Judgment & 1-Step `byteStepCT` Rules -/

/-- CPS multi-step reachability directly over `Kraken.RISCV.CT.byteStepCT` (`CtProfile.bao1x`)
on the full 708 B `ghashImg` at `baseAddr = 0#32`. -/
noncomputable def CtReach (s₁ s₂ : MachineState 32) (Δ : LeakTrace 32) : Prop :=
  ∀ (k : LeakTrace 32) (Q : MachineStateCT 32 → Prop),
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ghashImg 0#32) Q ⟨s₂, k ++ Δ⟩ →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ghashImg 0#32) Q ⟨s₁, k⟩

theorem CtReach.refl (s : MachineState 32) : CtReach s s [] :=
  fun _ _ h => by simpa using h

theorem CtReach.trans {s₁ s₂ s₃ : MachineState 32} {Δ₁ Δ₂ : LeakTrace 32}
    (h1 : CtReach s₁ s₂ Δ₁) (h2 : CtReach s₂ s₃ Δ₂) :
    CtReach s₁ s₃ (Δ₁ ++ Δ₂) :=
  fun k Q h => h1 k Q (h2 (k ++ Δ₁) Q (by simpa [List.append_assoc] using h))

theorem CtReach.to_eventually {s₁ s₂ : MachineState 32} {Δ : LeakTrace 32}
    (h : CtReach s₁ s₂ Δ) (k₀ : LeakTrace 32) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ghashImg 0#32)
      (fun st => st.ms = s₂ ∧ st.leak = k₀ ++ Δ) ⟨s₁, k₀⟩ :=
  h k₀ _ (.done _ ⟨rfl, rfl⟩)

theorem ctReach_step {s₁ s₂ : MachineState 32} {sz : Nat} {ins : Instr} {Δ : LeakTrace 32}
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 s₁.pc = some (sz, ins))
    (hexec : ∀ (k : LeakTrace 32) (Q : MachineStateCT 32 → Prop),
      Q ⟨s₂, k ++ Δ⟩ → execDecodedCT Config.rv32imc CtProfile.bao1x ⟨s₁, k⟩ sz ins Q) :
    CtReach s₁ s₂ Δ :=
  fun k _ h => byteStepCT_fetch_step hfd (hexec k _ h)

theorem int64_ofNat_sw32 (pc : Nat) (_h : pc < 2 ^ 32) :
    (Int64.ofNat pc).toBitVec.setWidth 32 = BitVec.ofNat 32 pc := by
  change (BitVec.ofNat 64 pc).setWidth 32 = BitVec.ofNat 32 pc
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem int64_ofNat_zx (pc : Nat) (h : pc < 2 ^ 32) :
    Int64.ofBitVec ((BitVec.ofNat 32 pc).zeroExtend 64) = Int64.ofNat pc := by
  apply Int64.toBitVec_inj.mp
  change (BitVec.ofNat 32 pc).zeroExtend 64 = BitVec.ofNat 64 pc
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

private theorem int64_ofNat_nextPc (pc sz : Nat) (h : pc + sz < 2 ^ 32) :
    Int64.ofBitVec
      ((((Int64.ofNat pc).toBitVec.setWidth 32) + BitVec.ofNat 32 sz).zeroExtend 64) =
      Int64.ofNat (pc + sz) := by
  rw [int64_ofNat_sw32 pc (by omega), ← BitVec.ofNat_add]; exact int64_ofNat_zx (pc + sz) h

private theorem effects_all_req {w : Nat}
    {ctor : Std.Rco (Kraken.AddressBound w) → (Unit → Effects w) → Effects w}
    {addr bytes : BitVec w} {ok : Unit → Effects w} {P : MachineState w → Prop}
    (hctor : ∀ sp c, (ctor sp c).All P ↔ (c ()).All P) :
    (Kraken.require_access ctor addr bytes ok).All P ↔ (ok ()).All P := by
  unfold Kraken.require_access; dsimp only; split
  · exact hctor _ _
  · rw [hctor, hctor]

theorem isAligned_w32_of_mod4 {a : BitVec 32} (h : a.toNat % 4 = 0) :
    isAligned .W32 a = true := by
  unfold isAligned; wnf_omega

theorem ct_alu3 {d : MachineData 32} {pc sz : Nat} {op : Operation} {rd : Reg} {v : BitVec 32}
    (hfit : pc + sz < 2 ^ 32)
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) = some (sz, ⟨op⟩))
    (hval :
      (∃ r1 r2, op = .ADD rd r1 r2 ∧ v = d.regs.get r1 + d.regs.get r2) ∨
      (∃ r1 r2, op = .SUB rd r1 r2 ∧ v = d.regs.get r1 - d.regs.get r2) ∨
      (∃ r1 r2, op = .XOR rd r1 r2 ∧ v = d.regs.get r1 ^^^ d.regs.get r2) ∨
      (∃ r1 r2, op = .OR rd r1 r2 ∧ v = d.regs.get r1 ||| d.regs.get r2) ∨
      (∃ r1 r2, op = .AND rd r1 r2 ∧ v = d.regs.get r1 &&& d.regs.get r2)) :
    CtReach ⟨d, Int64.ofNat pc⟩ ⟨{ d with regs := d.regs.set rd v }, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz] := by
  refine ctReach_step hfd fun k Q hQ => ?_
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Config.bits, Xlen.bits, Kraken.Effects.All]
  have hsw := int64_ofNat_sw32 pc (by omega)
  have hnx := int64_ofNat_nextPc pc sz hfit
  rcases hval with ⟨r1, r2, rfl, rfl⟩ | ⟨r1, r2, rfl, rfl⟩ | ⟨r1, r2, rfl, rfl⟩ |
    ⟨r1, r2, rfl, rfl⟩ | ⟨r1, r2, rfl, rfl⟩
  all_goals
    dsimp only [Operation.interp, Operation.leakEvents, Operation.ctClass, MachineData.setReg,
      Kraken.Effects.All, Config.rv32imc, CtProfile.bao1x, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, List.append_nil]
    rw [hnx, hsw]; exact hQ

theorem ct_imm {d : MachineData 32} {pc sz : Nat} {op : Operation} {rd : Reg} {v : BitVec 32}
    (hfit : pc + sz < 2 ^ 32)
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) = some (sz, ⟨op⟩))
    (hval :
      (∃ r1 imm, op = .ADDI rd r1 (.int64 imm) ∧ v = d.regs.get r1 + imm.toBitVec.setWidth 32) ∨
      (∃ imm, op = .LUI rd (.int64 imm) ∧ v = imm.toBitVec.setWidth 32 <<< 12) ∨
      (∃ r1 imm, op = .ANDI rd r1 (.int64 imm) ∧ v = d.regs.get r1 &&& imm.toBitVec.setWidth 32) ∨
      (∃ r1 imm, op = .ORI rd r1 (.int64 imm) ∧ v = d.regs.get r1 ||| imm.toBitVec.setWidth 32) ∨
      (∃ r1 sh, op = .SLLI rd r1 sh ∧ sh < 32 ∧ v = d.regs.get r1 <<< sh) ∨
      (∃ r1 sh, op = .SRLI rd r1 sh ∧ sh < 32 ∧ v = (d.regs.get r1).ushiftRight sh)) :
    CtReach ⟨d, Int64.ofNat pc⟩ ⟨{ d with regs := d.regs.set rd v }, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz] := by
  refine ctReach_step hfd fun k Q hQ => ?_
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Config.bits, Xlen.bits, Kraken.Effects.All]
  have hsw := int64_ofNat_sw32 pc (by omega)
  have hnx := int64_ofNat_nextPc pc sz hfit
  rcases hval with ⟨r1, imm, rfl, rfl⟩ | ⟨imm, rfl, rfl⟩ | ⟨r1, imm, rfl, rfl⟩ |
    ⟨r1, imm, rfl, rfl⟩ | ⟨r1, sh, rfl, hsh, rfl⟩ | ⟨r1, sh, rfl, hsh, rfl⟩
  all_goals
    dsimp only [Operation.interp, Operation.leakEvents, Operation.ctClass, ConstExpr.interp!,
      MachineData.setReg, Kraken.Effects.All, Config.rv32imc, CtProfile.bao1x,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    try simp only [decide_eq_true hsh, Kraken.Effects.All]
    try rw [BitVec.signExtend_eq]
    rw [hnx, hsw]; exact hQ

theorem ct_lw {regs : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {pc sz : Nat} {rd base : Reg} {off : Int64} {addr v : BitVec 32}
    (hfit : pc + sz < 2 ^ 32)
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.LW rd { base := base, offset := .int64 off }⟩))
    (haddr : regs.get base + off.toBitVec.setWidth 32 = addr)
    (hal : isAligned .W32 addr = true)
    (hld : Mem.loadInt dm addr 4 = some (Int.ofBytes (u32ToLEBytes v))) :
    CtReach ⟨⟨regs, dm, csrs⟩, Int64.ofNat pc⟩
      ⟨⟨regs.set rd v, dm, csrs⟩, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .load addr .W32] := by
  refine ctReach_step hfd fun k Q hQ => ?_
  have hsw := int64_ofNat_sw32 pc (by omega); have hnx := int64_ofNat_nextPc pc sz hfit
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp, Operation.leakEvents,
    Operation.ctClass, MemExpr.eval, ConstExpr.interp!, MachineData.load, MachineData.setReg,
    MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits, Config.rv32imc, CtProfile.bao1x,
    Kraken.Effects.All]
  simp only [haddr, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [effects_all_req (ctor := Kraken.Effects.require_read_access) (fun _ _ => Iff.rfl), hld]
  dsimp only [Kraken.Effects.All, MachineData.setReg]
  rw [ofInt_ofBytes_u32ToLEBytes, BitVec.signExtend_eq, hnx, hsw]; exact hQ

theorem ct_sw {regs : RegFile 32} {dm dm' : Mem 32} {csrs : CsrFile 32}
    {pc sz : Nat} {rs2 base : Reg} {off : Int64} {addr old : BitVec 32}
    (hfit : pc + sz < 2 ^ 32)
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.SW rs2 { base := base, offset := .int64 off }⟩))
    (haddr : regs.get base + off.toBitVec.setWidth 32 = addr)
    (hal : isAligned .W32 addr = true)
    (hld : Mem.loadInt dm addr 4 = some (Int.ofBytes (u32ToLEBytes old)))
    (hst : Mem.storeInt dm addr 4 (regs.get rs2).toInt = dm') :
    CtReach ⟨⟨regs, dm, csrs⟩, Int64.ofNat pc⟩
      ⟨⟨regs, dm', csrs⟩, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .store addr .W32] := by
  refine ctReach_step hfd fun k Q hQ => ?_
  have hsw := int64_ofNat_sw32 pc (by omega); have hnx := int64_ofNat_nextPc pc sz hfit
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp, Operation.leakEvents,
    Operation.ctClass, MemExpr.eval, ConstExpr.interp!, MachineData.store,
    MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits, Config.rv32imc, CtProfile.bao1x,
    Kraken.Effects.All]
  simp only [haddr, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [effects_all_req (ctor := Kraken.Effects.require_write_access) (fun _ _ => Iff.rfl),
    hld, BitVec.setWidth_eq, hst, hnx, hsw]
  exact hQ

theorem ct_jal {d : MachineData 32} {pc sz tgt : Nat} {rd : Reg} {imm : Int64}
    (hfit : pc + sz < 2 ^ 32) (htgtLt : tgt < 2 ^ 32) (htgtEven : tgt % 2 = 0)
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.JAL rd (.int64 imm)⟩))
    (htgt : ((Int64.ofNat pc + imm).toBitVec.setWidth 32) = BitVec.ofNat 32 tgt) :
    CtReach ⟨d, Int64.ofNat pc⟩
      ⟨{ d with regs := d.regs.set rd (BitVec.ofNat 32 (pc + sz)) }, Int64.ofNat tgt⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .jump] := by
  refine ctReach_step hfd fun k Q hQ => ?_
  have hsw := int64_ofNat_sw32 pc (by omega); have hnx := int64_ofNat_nextPc pc sz hfit
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp, Operation.leakEvents,
    Operation.ctClass, ConstExpr.evalBranchTarget, MachineData.setReg,
    Config.bits, Config.ialign, Xlen.bits, Config.rv32imc, CtProfile.bao1x, Kraken.Effects.All]
  rw [hnx]; simp only [int64_ofNat_sw32 (pc + sz) hfit, htgt, hsw]
  have hmod : (BitVec.ofNat 32 tgt).toNat % 2 = 0 := by simp [Nat.mod_eq_of_lt htgtLt, htgtEven]
  simp only [hmod, ↓reduceIte, int64_ofNat_zx tgt htgtLt, Kraken.Effects.All]; exact hQ

theorem ct_ret {d : MachineData 32} {pc sz : Nat} {rs1 : Reg} {ra : BitVec 32}
    (hfit : pc + sz < 2 ^ 32) (hraEven : ra.toNat % 2 = 0)
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.JALR .x0 rs1 (.int64 0)⟩))
    (hra : d.regs.get rs1 = ra) :
    CtReach ⟨d, Int64.ofNat pc⟩ ⟨d, Int64.ofBitVec (ra.zeroExtend 64)⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .jalr ra] := by
  refine ctReach_step hfd fun k Q hQ => ?_
  have hraMask : (ra + 0#32) &&& ~~~1#32 = ra := by wnf_omega
  have hraSet : (Int64.ofBitVec (ra.zeroExtend 64)).toBitVec.setWidth 32 = ra := by wnf_omega
  have hset0 : d.regs.set .x0 (BitVec.ofNat 32 (pc + sz)) = d.regs := by cases d; rfl
  have hsw := int64_ofNat_sw32 pc (by omega); have hnx := int64_ofNat_nextPc pc sz hfit
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp, Operation.leakEvents,
    Operation.ctClass, ConstExpr.interp!, MachineData.setReg,
    Config.bits, Config.ialign, Xlen.bits, Config.rv32imc, CtProfile.bao1x, Kraken.Effects.All]
  rw [hnx]; simp only [int64_ofNat_sw32 (pc + sz) hfit, hra,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, hraMask, hraSet, hraEven, ↓reduceIte,
    hset0, hsw, Kraken.Effects.All]
  exact hQ

theorem ct_branch {d : MachineData 32} {pc sz tgt : Nat} {op : Operation} {taken : Bool}
    (hfit : pc + sz < 2 ^ 32) (htgtLt : tgt < 2 ^ 32) (htgtEven : tgt % 2 = 0)
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) = some (sz, ⟨op⟩))
    (hbr :
      (∃ r1 r2 imm, op = .BEQ r1 r2 (.int64 imm) ∧
        (d.regs.get r1 == d.regs.get r2) = taken ∧
        (Int64.ofNat pc + imm).toBitVec.setWidth 32 = BitVec.ofNat 32 tgt) ∨
      (∃ r1 r2 imm, op = .BNE r1 r2 (.int64 imm) ∧
        (d.regs.get r1 != d.regs.get r2) = taken ∧
        (Int64.ofNat pc + imm).toBitVec.setWidth 32 = BitVec.ofNat 32 tgt) ∨
      (∃ r1 r2 imm, op = .BLT r1 r2 (.int64 imm) ∧
        (d.regs.get r1).slt (d.regs.get r2) = taken ∧
        (Int64.ofNat pc + imm).toBitVec.setWidth 32 = BitVec.ofNat 32 tgt) ∨
      (∃ r1 r2 imm, op = .BGE r1 r2 (.int64 imm) ∧
        (!(d.regs.get r1).slt (d.regs.get r2)) = taken ∧
        (Int64.ofNat pc + imm).toBitVec.setWidth 32 = BitVec.ofNat 32 tgt) ∨
      (∃ r1 r2 imm, op = .BLTU r1 r2 (.int64 imm) ∧
        (d.regs.get r1).ult (d.regs.get r2) = taken ∧
        (Int64.ofNat pc + imm).toBitVec.setWidth 32 = BitVec.ofNat 32 tgt) ∨
      (∃ r1 r2 imm, op = .BGEU r1 r2 (.int64 imm) ∧
        (!(d.regs.get r1).ult (d.regs.get r2)) = taken ∧
        (Int64.ofNat pc + imm).toBitVec.setWidth 32 = BitVec.ofNat 32 tgt)) :
    CtReach ⟨d, Int64.ofNat pc⟩ ⟨d, Int64.ofNat (if taken then tgt else pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .branch taken] := by
  refine ctReach_step hfd fun k Q hQ => ?_
  have hsw := int64_ofNat_sw32 pc (by omega); have hnx := int64_ofNat_nextPc pc sz hfit
  have hmod : (BitVec.ofNat 32 tgt).toNat % 2 = 0 := by simp [Nat.mod_eq_of_lt htgtLt, htgtEven]
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Config.bits, Config.ialign, Xlen.bits,
    Config.rv32imc, CtProfile.bao1x, Kraken.Effects.All]
  rcases hbr with ⟨r1, r2, imm, rfl, htk, htgt⟩ | ⟨r1, r2, imm, rfl, htk, htgt⟩ |
    ⟨r1, r2, imm, rfl, htk, htgt⟩ | ⟨r1, r2, imm, rfl, htk, htgt⟩ |
    ⟨r1, r2, imm, rfl, htk, htgt⟩ | ⟨r1, r2, imm, rfl, htk, htgt⟩
  all_goals
    dsimp only [Operation.interp, Operation.leakEvents, Operation.ctClass, Operation.isTaken,
      ConstExpr.evalBranchTarget, Config.bits, Config.ialign, Xlen.bits, Config.rv32imc,
      CtProfile.bao1x, Kraken.Effects.All]
    rw [hnx]; simp only [hsw, htk]
    cases taken
    · simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All] at hQ ⊢; exact hQ
    · simp only [↓reduceIte, htgt, hmod, int64_ofNat_zx tgt htgtLt, Kraken.Effects.All] at hQ ⊢
      exact hQ

/-! ## 2. Typed `GhashMemState` Load/Store Wrappers -/

theorem ct_lw_sram {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    {pc sz : Nat} {rd base : Reg} {off : Int64} {idx : Fin 844}
    (hfit : pc + sz < 2 ^ 32)
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.LW rd { base := base, offset := .int64 off }⟩))
    (haddr : regs.get base + off.toBitVec.setWidth 32 = 0x02D0#32 + BitVec.ofNat 32 (4 * idx.val)) :
    CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat pc⟩
      ⟨⟨regs.set rd (m.sram idx), mkGhashMem m, csrs⟩, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .load (0x02D0#32 + BitVec.ofNat 32 (4 * idx.val)) .W32] :=
  ct_lw hfit hfd haddr (isAligned_w32_of_mod4 (by have := idx.isLt; simp [BitVec.toNat_add]))
    (loadInt_mkGhashMem_sram hcfg m hdma idx)

theorem ct_sw_sram {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    {pc sz : Nat} {rs2 base : Reg} {off : Int64} {idx : Fin 844}
    (hfit : pc + sz < 2 ^ 32)
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.SW rs2 { base := base, offset := .int64 off }⟩))
    (haddr : regs.get base + off.toBitVec.setWidth 32 = 0x02D0#32 + BitVec.ofNat 32 (4 * idx.val)) :
    CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat pc⟩
      ⟨⟨regs, mkGhashMem { m with sram := wordArrSet m.sram idx (regs.get rs2) }, csrs⟩,
        Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .store (0x02D0#32 + BitVec.ofNat 32 (4 * idx.val)) .W32] :=
  ct_sw hfit hfd haddr (isAligned_w32_of_mod4 (by have := idx.isLt; simp [BitVec.toNat_add]))
    (loadInt_mkGhashMem_sram hcfg m hdma idx) (storeInt_mkGhashMem_sram hcfg m hdma idx _)

theorem ct_lw_mbCmd {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    {pc sz : Nat} {rd base : Reg} {off : Int64}
    (hfit : pc + sz < 2 ^ 32)
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.LW rd { base := base, offset := .int64 off }⟩))
    (haddr : regs.get base + off.toBitVec.setWidth 32 = 0x50000004#32) :
    CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat pc⟩
      ⟨⟨regs.set rd m.mbCmd, mkGhashMem m, csrs⟩, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .load 0x50000004#32 .W32] :=
  ct_lw hfit hfd haddr (by decide) (loadInt_mkGhashMem_mbCmd hcfg m hdma)

theorem ct_lw_mbBody {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    {pc sz : Nat} {rd base : Reg} {off : Int64} {idx : Fin 16}
    (hfit : pc + sz < 2 ^ 32)
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.LW rd { base := base, offset := .int64 off }⟩))
    (haddr : regs.get base + off.toBitVec.setWidth 32 =
      0x5000000C#32 + BitVec.ofNat 32 (4 * idx.val)) :
    CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat pc⟩
      ⟨⟨regs.set rd (m.mbBody idx), mkGhashMem m, csrs⟩, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz,
       .load (0x5000000C#32 + BitVec.ofNat 32 (4 * idx.val)) .W32] :=
  ct_lw hfit hfd haddr (isAligned_w32_of_mod4 (by have := idx.isLt; simp [BitVec.toNat_add]))
    (loadInt_mkGhashMem_mbBody hcfg m hdma idx)

theorem ct_sw_mbBody {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    {pc sz : Nat} {rs2 base : Reg} {off : Int64} {idx : Fin 16}
    (hfit : pc + sz < 2 ^ 32)
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.SW rs2 { base := base, offset := .int64 off }⟩))
    (haddr : regs.get base + off.toBitVec.setWidth 32 =
      0x5000000C#32 + BitVec.ofNat 32 (4 * idx.val)) :
    CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat pc⟩
      ⟨⟨regs, mkGhashMem { m with mbBody := wordArrSet m.mbBody idx (regs.get rs2) }, csrs⟩,
        Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz,
       .store (0x5000000C#32 + BitVec.ofNat 32 (4 * idx.val)) .W32] :=
  ct_sw hfit hfd haddr (isAligned_w32_of_mod4 (by have := idx.isLt; simp [BitVec.toNat_add]))
    (loadInt_mkGhashMem_mbBody hcfg m hdma idx) (storeInt_mkGhashMem_mbBody hcfg m hdma idx _)

theorem ct_sw_mbAck {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    {pc sz : Nat} {rs2 base : Reg} {off : Int64} {old : BitVec 32}
    (hack : m.mbAck? = some old) (hfit : pc + sz < 2 ^ 32)
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.SW rs2 { base := base, offset := .int64 off }⟩))
    (haddr : regs.get base + off.toBitVec.setWidth 32 = 0x50000008#32) :
    CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat pc⟩
      ⟨⟨regs, mkGhashMem { m with mbAck? := some (regs.get rs2) }, csrs⟩, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .store 0x50000008#32 .W32] :=
  ct_sw hfit hfd haddr (by decide)
    (loadInt_mkGhashMem_mbAck hcfg m hdma old hack)
    (storeInt_mkGhashMem_mbAck hcfg m hdma old _ hack)

theorem ct_lw_dma {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    {pc sz i : Nat} {rd base : Reg} {off : Int64} (hi : i < m.dmaWords.length)
    (hfit : pc + sz < 2 ^ 32)
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.LW rd { base := base, offset := .int64 off }⟩))
    (haddr : regs.get base + off.toBitVec.setWidth 32 = m.dmaBase + BitVec.ofNat 32 (4 * i)) :
    CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat pc⟩
      ⟨⟨regs.set rd m.dmaWords[i], mkGhashMem m, csrs⟩, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .load (m.dmaBase + BitVec.ofNat 32 (4 * i)) .W32] :=
  ct_lw hfit hfd haddr
    (isAligned_w32_of_mod4 (by
      have hend : ifram0Window0End cfg ≤ 0x5001F000 := by
        unfold ifram0Window0End; have := hcfg.2.2.2.1; omega
      have := hdma.1; have := hdma.2.2; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
    (loadInt_mkGhashMem_dma hcfg m hdma hi)

/-! ## 3. Pure `BioIsa` Judgment `BioCoreExec3` & Lifter from `CtReach` + `c.mv rd, x31` -/

/-- Pure `BioIsa` execution judgment for Core 3 (`ghash_shoup22_dma_c3`): tracks `bioCoreSteps 3`,
exact PC trace, `StepPrecondStream 3` (for `qPicoRv32`), `NoQuantumAccess`, `BioCoreGpioIrrel`,
Core 3 IMEM preservation, `peri_gutter_sink` (`0x5000_004C`) untouched at EVERY step, and strict
zero-contention framing of Cores `0..2`, `fifos`, `eventBits`, `fifoEvents`, `gpio`, `filter`,
and `irqCfg`. Contains ZERO Kraken types in its definition! -/
structure BioCoreExec3 (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (clks : List (BitVec 30)) (c₁ : BioCoreState) (sh₁ : BioSharedState)
    (pcs : List (BitVec 32)) : Prop where
  run_eq : bioCoreSteps 3 c₀ sh₀ (nonQuantumEnvs clks) = (c₁, sh₁)
  pcs_len : pcs.length = clks.length
  pcs_at : ∀ (k : Nat) (hk : k < clks.length),
    (bioCoreSteps 3 c₀ sh₀ (nonQuantumEnvs (clks.take k))).1.pc = pcs[k]'(by omega)
  prefix_safe : ∀ k, k < clks.length →
    let (ck, shk) := bioCoreSteps 3 c₀ sh₀ (nonQuantumEnvs (clks.take k))
    ck.trapped = false ∧ ck.pendingWb = none ∧
    NoQuantumAccess 3 ck shk ∧ BioCoreGpioIrrel 3 ck shk ∧
    (∀ e : BioCoreEnv, StepPrecondStream 3 ck shk e) ∧
    GhashCore3ImemLoaded shk.imems ∧
    shk.extMem.readWord (ifram0PeriGutter.extractLsb' 2 30) =
      sh₀.extMem.readWord (ifram0PeriGutter.extractLsb' 2 30)
  fifos_eq : sh₁.fifos = sh₀.fifos
  eventBits_eq : sh₁.eventBits = sh₀.eventBits
  fifoEvents_eq : sh₁.fifoEvents = sh₀.fifoEvents
  gpio_eq : sh₁.gpio = sh₀.gpio
  filter_eq : sh₁.filter = sh₀.filter
  irqCfg_eq : sh₁.irqCfg = sh₀.irqCfg
  other_imem_eq : ∀ c' : CoreId, c' ≠ 3 → sh₁.imems.get c' = sh₀.imems.get c'
  imem3_ok : GhashCore3ImemLoaded sh₁.imems
  gutter_eq :
    sh₁.extMem.readWord (ifram0PeriGutter.extractLsb' 2 30) =
      sh₀.extMem.readWord (ifram0PeriGutter.extractLsb' 2 30)

theorem BioCoreExec3.refl (c : BioCoreState) (sh : BioSharedState)
    (him : GhashCore3ImemLoaded sh.imems) :
    BioCoreExec3 c sh [] c sh [] :=
  ⟨rfl, rfl, (fun _ h => nomatch h), (fun _ h => nomatch h),
   rfl, rfl, rfl, rfl, rfl, rfl, (fun _ _ => rfl), him, rfl⟩

theorem BioCoreExec3.trans {c₀ c₁ c₂ : BioCoreState} {sh₀ sh₁ sh₂ : BioSharedState}
    {clks₁ clks₂ : List (BitVec 30)} {pcs₁ pcs₂ : List (BitVec 32)}
    (h1 : BioCoreExec3 c₀ sh₀ clks₁ c₁ sh₁ pcs₁)
    (h2 : BioCoreExec3 c₁ sh₁ clks₂ c₂ sh₂ pcs₂) :
    BioCoreExec3 c₀ sh₀ (clks₁ ++ clks₂) c₂ sh₂ (pcs₁ ++ pcs₂) := by
  have hEnvApp : ∀ a b : List (BitVec 30),
      nonQuantumEnvs (a ++ b) = nonQuantumEnvs a ++ nonQuantumEnvs b := fun _ _ => by
    simp [nonQuantumEnvs]
  refine ⟨by rw [hEnvApp, bioCoreSteps_append, h1.run_eq]; exact h2.run_eq,
    by simp [h1.pcs_len, h2.pcs_len], ?_, ?_,
    h2.fifos_eq.trans h1.fifos_eq, h2.eventBits_eq.trans h1.eventBits_eq,
    h2.fifoEvents_eq.trans h1.fifoEvents_eq, h2.gpio_eq.trans h1.gpio_eq,
    h2.filter_eq.trans h1.filter_eq, h2.irqCfg_eq.trans h1.irqCfg_eq,
    fun o ho => (h2.other_imem_eq o ho).trans (h1.other_imem_eq o ho),
    h2.imem3_ok, h2.gutter_eq.trans h1.gutter_eq⟩
  · intro k hk
    by_cases hlt : k < clks₁.length
    · rw [List.take_append_of_le_length (Nat.le_of_lt hlt),
        List.getElem_append_left (h1.pcs_len.symm ▸ hlt)]
      exact h1.pcs_at k hlt
    · have hge : clks₁.length ≤ k := Nat.le_of_not_lt hlt
      have hk2 : k - clks₁.length < clks₂.length := by simp only [List.length_append] at hk; omega
      rw [List.take_append, List.take_of_length_le hge, hEnvApp, bioCoreSteps_append, h1.run_eq,
        List.getElem_append_right (by rw [h1.pcs_len]; omega)]
      simpa [h1.pcs_len] using h2.pcs_at (k - clks₁.length) hk2
  · intro k hk
    by_cases hlt : k < clks₁.length
    · rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]; exact h1.prefix_safe k hlt
    · have hge : clks₁.length ≤ k := Nat.le_of_not_lt hlt
      have hk2 : k - clks₁.length < clks₂.length := by simp only [List.length_append] at hk; omega
      rw [List.take_append, List.take_of_length_le hge, hEnvApp, bioCoreSteps_append, h1.run_eq]
      have hs := h2.prefix_safe (k - clks₁.length) hk2
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.trans h1.gutter_eq⟩

theorem BioCoreExec3.single {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    {clk : BitVec 30}
    (hstep : (stepCore 3 c₀ sh₀ { quantum := false, clkCount := clk }).1 = c₁ ∧
      (stepCore 3 c₀ sh₀ { quantum := false, clkCount := clk }).2.1 = sh₁)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hnoq : NoQuantumAccess 3 c₀ sh₀) (hnog : BioCoreGpioIrrel 3 c₀ sh₀)
    (hpre : ∀ e : BioCoreEnv, StepPrecondStream 3 c₀ sh₀ e)
    (him0 : GhashCore3ImemLoaded sh₀.imems) (him1 : GhashCore3ImemLoaded sh₁.imems)
    (hfif : sh₁.fifos = sh₀.fifos) (hevb : sh₁.eventBits = sh₀.eventBits)
    (hfev : sh₁.fifoEvents = sh₀.fifoEvents) (hgp : sh₁.gpio = sh₀.gpio)
    (hflt : sh₁.filter = sh₀.filter) (hirq : sh₁.irqCfg = sh₀.irqCfg)
    (hoth : ∀ c' : CoreId, c' ≠ 3 → sh₁.imems.get c' = sh₀.imems.get c')
    (hgut : sh₁.extMem.readWord (ifram0PeriGutter.extractLsb' 2 30) =
      sh₀.extMem.readWord (ifram0PeriGutter.extractLsb' 2 30)) :
    BioCoreExec3 c₀ sh₀ [clk] c₁ sh₁ [c₀.pc] := by
  refine ⟨?_, rfl, ?_, ?_, hfif, hevb, hfev, hgp, hflt, hirq, hoth, him1, hgut⟩
  · simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps]
    rcases hst : stepCore 3 c₀ sh₀ { quantum := false, clkCount := clk } with ⟨c', sh', _⟩
    rw [hst] at hstep; exact Prod.ext hstep.1 hstep.2
  · intro k hk; have hk0 : k = 0 := by simp at hk; omega
    subst hk0; rfl
  · intro k hk; have hk0 : k = 0 := by simp at hk; omega
    subst hk0; exact ⟨hnt, hnp, hnoq, hnog, hpre, him0, rfl⟩

/-- Pure-span leakage predicate: every `.fetch` is in `ghashValidPcs` and avoids the 4 `x31`
PCs, and every `.store` targets `addr ≥ 0x02D0` (strictly disjoint from Core 3 code `[0, 708)`). -/
def GhashPureLeak (L : LeakTrace 32) : Prop :=
  ∀ e ∈ L, match e with
  | .fetch pc _ => pc.toNat ∈ ghashValidPcs ∧ isGhashClkPc pc = false
  | .store addr _ => 0x02D0 ≤ addr.toNat
  | _ => True

theorem ghashPureLeak_nil : GhashPureLeak [] := fun _ h => nomatch h

theorem ghashPureLeak_append {a b : LeakTrace 32} (ha : GhashPureLeak a) (hb : GhashPureLeak b) :
    GhashPureLeak (a ++ b) :=
  fun e he => (List.mem_append.mp he).elim (ha e) (hb e)

private theorem ghashImemLoaded_of_offDmem {sh₀ sh₁ : BioSharedState} {dmem : Mem 32}
    (him0 : GhashCore3ImemLoaded sh₀.imems)
    (hdisj : ∀ a : BitVec 32, a ∈ dmem → ¬ (0 ≤ a.toNat ∧ a.toNat < 708))
    (hoff : bioOffDmemPreserved 3 dmem sh₀ sh₁) :
    GhashCore3ImemLoaded sh₁.imems := by
  intro idx hidx
  have hlt : idx < 177 := by
    change idx < ghashImemWords.length at hidx; rw [ghashImemWords_length] at hidx; exact hidx
  have hpres := hoff.2.1 (BitVec.ofNat 10 idx) fun k hk hm => by
    have hnat : ((0#20 ++ BitVec.ofNat 10 idx ++ 0#2) + BitVec.ofNat 32 k).toNat =
        4 * idx + k := by wnf_omega
    exact hdisj _ hm ⟨by omega, by omega⟩
  exact hpres.trans (him0 idx hidx)

private theorem gutter_of_offDmem {sh₀ sh₁ : BioSharedState} {dmem : Mem 32}
    (hgut : ∀ k < 4, 0x5000004C#32 + BitVec.ofNat 32 k ∉ dmem)
    (hoff : bioOffDmemPreserved 3 dmem sh₀ sh₁) :
    sh₁.extMem.readWord (ifram0PeriGutter.extractLsb' 2 30) =
      sh₀.extMem.readWord (ifram0PeriGutter.extractLsb' 2 30) := by
  refine hoff.2.2 (ifram0PeriGutter.extractLsb' 2 30) fun k hk => ?_
  have heq : (ifram0PeriGutter.extractLsb' 2 30 ++ 0#2) + BitVec.ofNat 32 k =
      0x5000004C#32 + BitVec.ofNat 32 k := by unfold ifram0PeriGutter; wnf_omega
  rw [heq]; exact hgut k hk

private theorem bioFetch_eq_readU_ghash {sh : BioSharedState} (him : GhashCore3ImemLoaded sh.imems)
    {pc : BitVec 32} (heven : pc.getLsbD 0 = false) (hlt : pc.toNat < 706) :
    bioFetchHalf 3 sh pc = readU16LE ghashImg pc.toNat ∧
    (pc.toNat + 4 ≤ 708 → bioFetchWord32 3 sh pc = readU32LE ghashImg pc.toNat) := by
  have hcode := ghashCodeMatchesImage him
  have hrb : ∀ k, pc.toNat + k < 708 →
      bioReadByte 3 sh (pc + BitVec.ofNat 32 k) =
        (byteAt ghashImg (pc.toNat + k)).toBitVec := fun k hk => by
    have ha : pc + BitVec.ofNat 32 k = 0#32 + BitVec.ofNat 32 (pc.toNat + k) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.zero_add, BitVec.toNat_ofNat]; omega
    rw [ha]; exact hcode.2.2 (pc.toNat + k) (ghashImg_size ▸ hk)
  have hhalf : ∀ a : BitVec 32, a.getLsbD 0 = false →
      bioReadHalf 3 sh a = bioReadByte 3 sh (a + 1#32) ++ bioReadByte 3 sh a := fun a ha => by
    have hmod2 : a.toNat % 2 = 0 := by
      simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at ha; omega
    have hw : bioReadWord32 3 sh (a + 1#32) = bioReadWord32 3 sh a := by
      unfold bioReadWord32 routeAddr; rw [show (a + 1#32) &&& ~~~3#32 = a &&& ~~~3#32 by wnf_omega]
    have hl0 : (a.extractLsb' 0 2).toNat = if a.getLsbD 1 then 2 else 0 := by
      have hb : a.getLsbD 1 = decide ((a.toNat / 2) % 2 = 1) := by
        simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      have hx : (a.extractLsb' 0 2).toNat = a.toNat % 4 := by simp [BitVec.extractLsb']
      rw [hb, hx]; by_cases h1 : (a.toNat / 2) % 2 = 1 <;> simp [h1] <;> omega
    have hl1 : ((a + 1#32).extractLsb' 0 2).toNat = if a.getLsbD 1 then 3 else 1 := by
      have hb : a.getLsbD 1 = decide ((a.toNat / 2) % 2 = 1) := by
        simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      have haLt := a.isLt
      have hx : ((a + 1#32).extractLsb' 0 2).toNat = (a.toNat + 1) % 4 := by
        simp only [BitVec.extractLsb', BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftRight_zero]
        omega
      rw [hb, hx]; by_cases h1 : (a.toNat / 2) % 2 = 1 <;> simp [h1] <;> omega
    unfold bioReadHalf bioReadByte; rw [hw, hl0, hl1]
    cases a.getLsbD 1 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; wnf_omega)
  refine ⟨?_, fun h4 => ?_⟩
  · unfold bioFetchHalf readU16LE
    rw [hhalf pc heven, show pc + 1#32 = pc + BitVec.ofNat 32 1 from rfl, hrb 1 (by omega),
      show bioReadByte 3 sh pc = (byteAt ghashImg pc.toNat).toBitVec by
        simpa using hrb 0 (by omega)]
  · have he2 : (pc + 2#32).getLsbD 0 = false := by wnf_bv
    unfold bioFetchWord32 readU32LE
    rw [hhalf pc heven, hhalf (pc + 2#32) he2,
      show pc + 2#32 + 1#32 = pc + BitVec.ofNat 32 3 by wnf_omega,
      show pc + 2#32 = pc + BitVec.ofNat 32 2 from rfl,
      show pc + 1#32 = pc + BitVec.ofNat 32 1 from rfl,
      hrb 3 (by omega), hrb 2 (by omega), hrb 1 (by omega),
      show bioReadByte 3 sh pc = (byteAt ghashImg pc.toNat).toBitVec by
        simpa using hrb 0 (by omega)]
    wnf_omega

/-- **DMA-Capable `CtReach` → `BioCoreExec3` Lifter (`bioCoreExec3_of_ctReach`):**
Lifts ANY pure RV32EC `CtReach` span on `ghashImg` directly into `BioCoreExec3`. -/
theorem bioCoreExec3_of_ctReach {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {ks₀ ks₁ : MachineState 32} {L : LeakTrace 32}
    (him₀ : GhashCore3ImemLoaded sh₀.imems)
    (hrel₀ : BioKrakenRelScratch 3 ghashImg 0#32 c₀ sh₀ ks₀)
    (hgut₀ : ∀ k < 4, 0x5000004C#32 + BitVec.ofNat 32 k ∉ ks₀.data.dmem)
    (hreach : CtReach ks₀ ks₁ L) (hPureL : GhashPureLeak L) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak L).length →
        BioCoreExec3 c₀ sh₀ clks c₁ sh₁ (fetchPcsOfLeak L)) ∧
      BioKrakenRelScratch 3 ghashImg 0#32 c₁ sh₁ ks₁ ∧
      (∀ a : BitVec 32, a ∈ ks₁.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 3 ks₀.data.dmem sh₀ sh₁ := by
  have hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ghashImg 0#32)
      (fun st => st.ms = ks₁ ∧ st.leak = L) ⟨ks₀, []⟩ := by
    simpa using hreach.to_eventually []
  suffices hgen : ∀ {img : ByteArray} {st₀ : MachineStateCT 32}
      (hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img 0#32)
        (fun st => st.ms = ks₁ ∧ st.leak = L) st₀)
      {Lrem : LeakTrace 32} {c : BioCoreState} {sh : BioSharedState},
      img = ghashImg →
      st₀.leak ++ Lrem = L →
      GhashCore3ImemLoaded sh.imems →
      BioKrakenRelScratch 3 img 0#32 c sh st₀.ms →
      (∀ k < 4, 0x5000004C#32 + BitVec.ofNat 32 k ∉ st₀.ms.data.dmem) →
      GhashPureLeak Lrem →
      ∃ (c' : BioCoreState) (sh' : BioSharedState),
        (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak Lrem).length →
          BioCoreExec3 c sh clks c' sh' (fetchPcsOfLeak Lrem)) ∧
        BioKrakenRelScratch 3 img 0#32 c' sh' ks₁ ∧
        (∀ a : BitVec 32, a ∈ ks₁.data.dmem ↔ a ∈ st₀.ms.data.dmem) ∧
        bioOffDmemPreserved 3 st₀.ms.data.dmem sh sh' by
    exact hgen hev rfl rfl him₀ hrel₀ hgut₀ hPureL
  intro img st₀ hev
  induction hev with
  | done st hq =>
    intro Lrem c sh _ hpref him hrel hgut _; rcases hq with ⟨rfl, hL⟩
    have hnil : Lrem = [] := by
      have : st.leak ++ Lrem = st.leak ++ [] := by simpa [hL] using hpref
      exact List.append_cancel_left this
    subst hnil
    exact ⟨c, sh, (fun clks hlen => by
        cases clks with
        | nil => exact BioCoreExec3.refl c sh him
        | cons _ _ => cases hlen),
      hrel, (fun _ => Iff.rfl), ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  | step st midP hstep hcont ih =>
    intro Lrem c sh himg hpref him hrel hgut hPure; rcases st with ⟨ks, tr⟩
    have hstep1 :=
      (byteStepCT_iff_byteStep1_delta Config.rv32imc CtProfile.bao1x img 0#32 ⟨ks, tr⟩ midP).mp
        hstep
    by_cases hin : pcInImage 0#32 img.size ks.pc
    · obtain ⟨ksMid, hr1, hmid1⟩ := byteStepRel_exists hstep1
      let Δ := byteStepDelta Config.rv32imc CtProfile.bao1x img 0#32 ks
      have hΔpc : fetchPcsOfLeak Δ = [c.pc] := by
        rw [fetchPcsOfLeak_byteStepDelta_inImage hin hr1, hrel.pcEq]
        congr 1; wnf_omega
      have hExSplit : ∃ Ltail, Lrem = Δ ++ Ltail := by
        have hExQ : ∀ {s : MachineStateCT 32} {P : MachineStateCT 32 → Prop}
            (e : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img 0#32) P s),
            ∃ s', P s' ∧ ∃ suf, s'.leak = s.leak ++ suf := by
          intro s P e
          induction e with
          | done a hq => exact ⟨a, hq, [], by simp⟩
          | step a mP hst' _ ih' =>
            have hs1 :=
              (byteStepCT_iff_byteStep1_delta Config.rv32imc CtProfile.bao1x img 0#32 a mP).mp hst'
            obtain ⟨ms', _, hm'⟩ := byteStepRel_exists hs1
            obtain ⟨s', hq', suf, hsuf⟩ := ih' _ hm'
            exact ⟨s', hq', byteStepDelta Config.rv32imc CtProfile.bao1x img 0#32 a.ms ++ suf,
              by simpa [List.append_assoc] using hsuf⟩
        obtain ⟨s', ⟨_, hLk⟩, suf, hsuf⟩ := hExQ (hcont _ hmid1)
        dsimp only at hLk hsuf; rw [List.append_assoc, hLk, ← hpref] at hsuf
        exact ⟨suf, List.append_cancel_left hsuf⟩
      rcases hExSplit with ⟨Ltail, hLsplit⟩
      have hΔpure : GhashPureLeak Δ := fun e he => hPure e (hLsplit ▸ List.mem_append_left Ltail he)
      have hTailPure : GhashPureLeak Ltail :=
        fun e he => hPure e (hLsplit ▸ List.mem_append_right Δ he)
      have hpcNat : ks.pc.toUInt64.toNat = c.pc.toNat := by rw [hrel.pcEq]; wnf_omega
      have hFetchMem : c.pc.toNat ∈ ghashValidPcs ∧ isGhashClkPc c.pc = false := by
        obtain ⟨sz, tail, _, hΔeq, _⟩ :=
          byteStepDelta_shape_of_inImage (prof := CtProfile.bao1x) hin hr1
        have hmem : LeakEvent.fetch (ks.pc.toBitVec.setWidth 32) sz ∈ Δ := by
          dsimp only [Δ]; rw [hΔeq]; exact List.mem_cons_self ..
        have h0 := hΔpure _ hmem
        have hpcSw : ks.pc.toBitVec.setWidth 32 = c.pc := by rw [hrel.pcEq]; wnf_omega
        rwa [hpcSw] at h0
      have hmeta := List.all_eq_true.mp ghash_validPcs_meta_ok c.pc.toNat hFetchMem.1
      unfold checkGhashPcMeta at hmeta; dsimp only at hmeta
      rw [show BitVec.ofNat 32 c.pc.toNat = c.pc from by apply BitVec.eq_of_toNat_eq; simp] at hmeta
      cases hdec : bioDecode (readU16LE ghashImg c.pc.toNat) (readU32LE ghashImg c.pc.toNat) with
      | none => rw [hdec] at hmeta; cases hmeta
      | some d =>
        rw [hdec] at hmeta
        simp only [Bool.and_eq_true, Bool.or_eq_true, hFetchMem.2, Bool.false_eq_true, false_or,
          decide_eq_true_eq] at hmeta
        obtain ⟨⟨⟨⟨hwf, hpure⟩, ⟨⟨hr1g, hr2g⟩, hrdg⟩⟩, hEnd⟩, hBrSafe⟩ := hmeta
        have hszEven : d.size = 2 ∨ d.size = 4 := (bioDecode_spec hdec).2.2.1
        have hpcLt706 : c.pc.toNat < 706 := by omega
        have ⟨hbioReadH, hbioReadW⟩ := bioFetch_eq_readU_ghash him hrel.pcEven hpcLt706
        have hdecAt : bioDecode (bioFetchHalf 3 sh c.pc) (bioFetchWord32 3 sh c.pc) = some d := by
          rw [hbioReadH]
          by_cases h32 : ((readU16LE ghashImg c.pc.toNat).extractLsb' 0 2 == 3#2) = true
          · have hsz4 : d.size = 4 := by
              unfold bioDecode at hdec; simp [h32] at hdec
              cases hd32 : decode32 .RV32 (readU32LE ghashImg c.pc.toNat) with
              | none => simp [hd32] at hdec
              | some i0 =>
                simp only [hd32] at hdec
                split at hdec <;> cases hdec; rfl
            rw [hbioReadW (by omega), hdec]
          · unfold bioDecode at hdec ⊢; rw [ite_eq_right h32] at hdec ⊢; exact hdec
        have hpureS := isPureRv32eBioInstr_implies_scratch hpure
        have hbio : match bioDecode (bioFetchHalf 3 sh c.pc) (bioFetchWord32 3 sh c.pc) with
            | some d' => isPureRv32eScratchBioInstr d' = true
            | none => False := by rw [hdecAt]; exact hpureS
        have hsim := stepCore_simulates_byteStep1_scratch (env := {}) hrel hin hstep1 hbio
        rcases hst : stepCore 3 c sh {} with ⟨c1, sh1, st1⟩
        dsimp only at hsim; rw [hst] at hsim
        rcases hsim with ⟨rfl, hfif, hgp, hevb, hfev, hflt, hirq, hoth, hoff,
          ks1, hdom1, hrel1, hmid1'⟩
        have hpcAl : c.pc &&& ~~~1#32 = c.pc := by have := hrel.pcEven; wnf_omega
        have hdecPc : bioDecode (bioFetchHalf 3 sh (c.pc &&& ~~~1#32))
            (bioFetchWord32 3 sh (c.pc &&& ~~~1#32)) = some d := by rw [hpcAl]; exact hdecAt
        have hirr : ∀ env, stepCore 3 c sh env = (c1, sh1, .stepped) := fun env => by
          rw [← hst]
          exact stepCore_env_irrelevant_of_pureRv32eScratch 3 c sh env {}
            hrel.notTrapped hrel.noPending hdecPc hpureS
        have hnoq : NoQuantumAccess 3 c sh :=
          noQuantumAccess_of_stepCore_nonQuantum 3 c sh 0#30
            (by rw [hirr]; intro h; cases h) (by rw [hirr]; intro h; cases h)
        have hnog : BioCoreGpioIrrel 3 c sh := by
          have hne : ∀ {r₁ r₂ : Reg}, (r₁ != r₂) = true → r₁ ≠ r₂ :=
            fun {r₁ _} h heq => by subst heq; cases r₁ <;> cases h
          refine bioCoreGpioIrrel_of_noGpioAccess ?_
          unfold NoGpioAccess; rw [hrel.notTrapped, hrel.noPending]
          simp only [Bool.false_eq_true, ↓reduceIte, hdecPc]
          refine ⟨Or.inl ⟨hne hr1g, hne hr2g⟩, ?_⟩
          cases hrd : d.rd with
          | none => trivial
          | some rd =>
            rw [hrd] at hrdg; simp only [Bool.and_eq_true] at hrdg
            exact ⟨hne hrdg.1.1.1.1, hne hrdg.1.1.1.2, hne hrdg.1.1.2, hne hrdg.1.2, hne hrdg.2⟩
        have him1 : GhashCore3ImemLoaded sh1.imems :=
          ghashImemLoaded_of_offDmem him (by
            intro a ha; have h := hrel.codeDisj a ha
            rw [himg, ghashImg_size] at h; simpa using h) hoff
        have hgut1 : sh1.extMem.readWord (ifram0PeriGutter.extractLsb' 2 30) =
            sh.extMem.readWord (ifram0PeriGutter.extractLsb' 2 30) :=
          gutter_of_offDmem hgut hoff
        have hpre : ∀ e : BioCoreEnv, StepPrecondStream 3 c sh e := by
          intro e
          have hpcEvenN : c.pc.toNat % 2 = 0 := by
            have := hrel.pcEven
            simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at this
            omega
          have hNextNoQ : NoQuantaRdAt 3 sh (c.pc + BitVec.ofNat 32 d.size) :=
            ghash_noQuantaRdAt him (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
              (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          refine ⟨?_, ?_⟩
          · unfold StepPrecond; rw [hrel.notTrapped, hrel.noPending]
            simp only [Bool.false_eq_true, ↓reduceIte, hdecPc]
            rw [hpcAl]
            refine ⟨bioWellFormedInstr_implies_refinable hwf, hNextNoQ, ?_⟩
            intro k rs1 rs2 imm64 hop
            have hstoreEv : ∃ addr mw, LeakEvent.store addr mw ∈ Δ ∧
                addr = (buildKrakenEvalRegs 3 c sh e d).get rs1 + imm64.toBitVec.setWidth 32 ∧
                addr ∈ ks.data.dmem := by
              obtain ⟨sz', ins', hfd', _, hexec'⟩ := fetchDecode_some_of_byteStepRel_inImage hin hr1
              have hΔeq : Δ = .fetch (ks.pc.toBitVec.setWidth 32) sz' ::
                  letI : Kraken.Labels := ⟨fun _ => none⟩
                  let nextPc : Int64 := Int64.ofBitVec
                    (((ks.pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz').zeroExtend 64)
                  ins'.op.leakEvents Config.rv32imc CtProfile.bao1x ⟨ks.pc, nextPc⟩ ks.data := by
                unfold Δ byteStepDelta; rw [hfd']
              have hinsEq : ins' = d.instr := by
                unfold fetchDecode at hfd'
                simp only [hin, ↓reduceIte, hpcNat, BitVec.toNat_ofNat, Nat.zero_mod,
                  Nat.sub_zero] at hfd'
                rw [himg] at hfd'
                split at hfd'
                · split at hfd'
                  · by_cases h32 : ((readU16LE ghashImg c.pc.toNat).extractLsb' 0 2 == 3#2) = true
                    · rw [ite_eq_left h32] at hfd'; split at hfd'
                      · dsimp only [Config.rv32imc, Config.hasExt32] at hfd'
                        unfold bioDecode at hdec; rw [ite_eq_left h32] at hdec
                        cases hd : decode32 .RV32 (readU32LE ghashImg c.pc.toNat) with
                        | none => rw [hd] at hfd'; cases hfd'
                        | some i0 =>
                          simp only [hd] at hfd' hdec
                          cases hs : isBioSupportedOp i0.op <;> simp only [hs, Bool.not_false,
                            Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                            Option.some.injEq] at hdec
                          · cases hdec
                          · cases hfd'; rw [← hdec]
                      · cases hfd'
                    · rw [ite_eq_right h32] at hfd'
                      unfold bioDecode at hdec; rw [ite_eq_right h32] at hdec
                      cases hd : decode16 .RV32 (readU16LE ghashImg c.pc.toNat) with
                      | none => rw [hd] at hfd'; cases hfd'
                      | some i0 =>
                        simp only [hd] at hfd' hdec
                        cases hs : isBioSupportedOp i0.op <;> simp only [hs, Bool.not_false,
                          Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdec
                        · cases hdec
                        · cases hfd'; rw [← hdec]
                  · cases hfd'
                · cases hfd'
              have hrs1Lt : rs1.toNat < 16 := by
                have hopP := ((Bool.and_eq_true _ _).mp hpure).2
                unfold opUsesOnlyRv32eRegs at hopP; rw [hop] at hopP
                cases k <;> (simp only [PicoStoreKind.toOp, opSrcRegs, Bool.and_eq_true,
                  decide_eq_true_eq] at hopP; exact hopP.1.2)
              have hrs1Eq : (buildKrakenEvalRegs 3 c sh e d).get rs1 = ks.data.regs.get rs1 := by
                rw [hrel.regsEq rs1 hrs1Lt]
                unfold buildKrakenEvalRegs; dsimp only
                have hne : ∀ r : Reg, r.toNat ≥ 16 → r ≠ rs1 := fun r hr h => by subst h; omega
                by_cases h2 : d.raddr2.toNat ≥ 16
                · rw [ite_eq_left h2, RegFile.get_set_of_ne _ (hne _ h2)]
                  by_cases h1 : d.raddr1.toNat ≥ 16
                  · rw [ite_eq_left h1, RegFile.get_set_of_ne _ (hne _ h1)]
                    exact BioRegs.toRegFile_get_lt16 _ hrs1Lt
                  · rw [ite_eq_right h1]; exact BioRegs.toRegFile_get_lt16 _ hrs1Lt
                · rw [ite_eq_right h2]
                  by_cases h1 : d.raddr1.toNat ≥ 16
                  · rw [ite_eq_left h1, RegFile.get_set_of_ne _ (hne _ h1)]
                    exact BioRegs.toRegFile_get_lt16 _ hrs1Lt
                  · rw [ite_eq_right h1]; exact BioRegs.toRegFile_get_lt16 _ hrs1Lt
              have hmemAddr : ks.data.regs.get rs1 + imm64.toBitVec.setWidth 32 ∈ ks.data.dmem := by
                have hIf : ∀ {b : Bool} {e₁ e₂ : Effects 32},
                    effectsReach ksMid (if b = true then e₁ else e₂) →
                    (b = true ∧ effectsReach ksMid e₁) ∨ (b = false ∧ effectsReach ksMid e₂) :=
                  fun {b} _ _ h => by cases b <;> simp_all
                unfold execDecoded Instr.interp at hexec'; rw [hinsEq, hop] at hexec'
                cases k <;> (
                  unfold PicoStoreKind.toOp Operation.interp at hexec'
                  simp only [MemExpr.eval, ConstExpr.interp!, MachineData.store, MemWidth.bytes,
                    MemWidth.bits, Config.bits, Xlen.bits, Config.rv32imc, effectsReach] at hexec'
                  rcases hIf hexec' with ⟨_, hbad⟩ | ⟨_, hexec'⟩
                  · cases hbad
                  · have hreq : ∀ {ctor a n cont},
                        (∀ sp f, effectsReach ksMid (ctor sp f) → effectsReach ksMid (f ())) →
                        effectsReach ksMid (Kraken.require_access ctor a n cont) →
                        effectsReach ksMid (cont ()) := fun hc hr => by
                      unfold Kraken.require_access at hr; dsimp only at hr; split at hr
                      · exact hc _ _ hr
                      · exact hc _ _ (hc _ _ hr)
                    have hx := hreq (ctor := Kraken.Effects.require_write_access)
                      (fun _ _ h => h) hexec'
                    cases hld : Mem.loadInt ks.data.dmem _ _ with
                    | none => rw [hld] at hx; cases hx
                    | some v =>
                      rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def,
                        Option.map_eq_some_iff] at hld
                      rcases hld with ⟨bs, hbs, _⟩
                      have h0 :
                          (ks.data.dmem[ks.data.regs.get rs1 +
                            imm64.toBitVec.setWidth 32]?).isSome = true := by
                        cases hget :
                            ks.data.dmem[ks.data.regs.get rs1 +
                              imm64.toBitVec.setWidth 32]? with
                        | none =>
                          simp [List.range, List.range.loop, Std.ExtHashMap.get?_eq_getElem?,
                            BitVec.add_zero, hget] at hbs
                        | some _ => rfl
                      exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr h0)
              cases k with
              | sb =>
                refine ⟨ks.data.regs.get rs1 + imm64.toBitVec.setWidth 32, .W8, ?_,
                  congrArg (· + imm64.toBitVec.setWidth 32) hrs1Eq.symm, hmemAddr⟩
                rw [hΔeq, hinsEq, hop]
                simp [PicoStoreKind.toOp, Operation.leakEvents, Operation.ctClass,
                  MemExpr.eval, ConstExpr.interp!, Config.rv32imc]
              | sh =>
                refine ⟨ks.data.regs.get rs1 + imm64.toBitVec.setWidth 32, .W16, ?_,
                  congrArg (· + imm64.toBitVec.setWidth 32) hrs1Eq.symm, hmemAddr⟩
                rw [hΔeq, hinsEq, hop]
                simp [PicoStoreKind.toOp, Operation.leakEvents, Operation.ctClass,
                  MemExpr.eval, ConstExpr.interp!, Config.rv32imc]
              | sw =>
                refine ⟨ks.data.regs.get rs1 + imm64.toBitVec.setWidth 32, .W32, ?_,
                  congrArg (· + imm64.toBitVec.setWidth 32) hrs1Eq.symm, hmemAddr⟩
                rw [hΔeq, hinsEq, hop]
                simp [PicoStoreKind.toOp, Operation.leakEvents, Operation.ctClass,
                  MemExpr.eval, ConstExpr.interp!, Config.rv32imc]
            rcases hstoreEv with ⟨addr, mw, hmemEv, haddrEq, hmemDm⟩
            have hge2d0 : 0x02D0 ≤ addr.toNat := hΔpure _ hmemEv
            have hflat := hrel.memDom addr hmemDm
            have hWriteOk : ∀ (p : BitVec 32) (strb : BitVec 4) (v : BitVec 32), p.toNat < 712 →
                bioReadWord32 3
                  (bioWriteMasked 3 (popMaskedFifos sh (bioFifoRdMask d)) addr v strb) p =
                  bioReadWord32 3 (popMaskedFifos sh (bioFifoRdMask d)) p := fun p strb v hp => by
              have hfltPop : (popMaskedFifos sh (bioFifoRdMask d)).filter = sh.filter := rfl
              have hpLoc :
                  routeAddr sh.filter p = .localRam ((p &&& ~~~3#32).extractLsb' 2 10) := by
                have htop : (p &&& ~~~3#32).extractLsb' 28 4 = 0#4 := by wnf_omega
                unfold routeAddr; dsimp only; rw [htop]; rfl
              unfold bioWriteMasked bioReadWord32; rw [hfltPop]
              rcases hflat with hloc | hperi | hmem
              · have haLoc :
                    routeAddr sh.filter addr = .localRam ((addr &&& ~~~3#32).extractLsb' 2 10) := by
                  have htop : (addr &&& ~~~3#32).extractLsb' 28 4 = 0#4 := by wnf_omega
                  unfold routeAddr; dsimp only; rw [htop]; rfl
                rw [haLoc, hpLoc]; dsimp only; rw [Vec4.get_set_same]
                have hne :
                    (p &&& ~~~3#32).extractLsb' 2 10 ≠ (addr &&& ~~~3#32).extractLsb' 2 10 := by
                  intro heq
                  have h1 : ((p &&& ~~~3#32).extractLsb' 2 10).toNat < 178 := by wnf_omega
                  have h2a : ∀ x : BitVec 32,
                      (x &&& ~~~3#32).extractLsb' 2 10 = x.extractLsb' 2 10 :=
                    fun x => by wnf_bv
                  have h2b : ∀ x : BitVec 32, 720 ≤ x.toNat → x.toNat < 4096 →
                      180 ≤ (x.extractLsb' 2 10).toNat := fun x hx1 hx2 => by wnf_omega
                  have h2 : 180 ≤ ((addr &&& ~~~3#32).extractLsb' 2 10).toNat := by
                    rw [h2a addr]; exact h2b addr hge2d0 hloc
                  have := congrArg BitVec.toNat heq; omega
                unfold WordMem.writeMasked
                split
                · rfl
                · exact WordMem.readWord_writeWord_ne _ hne.symm _
              · rw [hperi, hpLoc]
              · rw [hmem, hpLoc]
            rw [← haddrEq]
            cases k <;> (
              dsimp only [bioWriteByte, bioWriteHalf, bioWriteWord32]
              refine ⟨hWriteOk _ _ _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
                hWriteOk _ _ _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
                hWriteOk _ _ _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)⟩)
          · rw [hrel.notTrapped, hrel.noPending]
            simp only [Bool.false_eq_true, ↓reduceIte, hdecPc]
            rw [hpcAl]
            intro k rs1 rs2 imm64 hop _
            have hTgt : ((c.pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32).toNat < 706 ∧
                ((c.pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32).toNat % 2 = 0 := by
              cases k <;> (
                rw [hop] at hBrSafe
                simpa only [PicoBranchKind.toOp, decide_eq_true_eq] using hBrSafe)
            refine ⟨ghash_noQuantaRdAt him (by omega) hTgt.2, fun _ =>
              ghash_noQuantaRdWord_hiZero him
                (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)⟩
        have hgut1' : ∀ k < 4, 0x5000004C#32 + BitVec.ofNat 32 k ∉ ks1.data.dmem :=
          fun k hk hm => hgut k hk ((hdom1 _).mp hm)
        obtain ⟨c', sh', hEx, hRel', hDom', hOff'⟩ :=
          ih ⟨ks1, tr ++ Δ⟩ hmid1' himg (by simpa [hLsplit, List.append_assoc] using hpref)
            him1 hrel1 hgut1' hTailPure
        refine ⟨c', sh', fun clks hcl => ?_, hRel',
          (fun a => (hDom' a).trans (hdom1 a)),
          ⟨fun a hna hf =>
            (hOff'.1 a (fun h => hna ((hdom1 a).mp h)) (hflt ▸ hf)).trans (hoff.1 a hna hf),
           fun w hw => (hOff'.2.1 w fun k hk hm => hw k hk ((hdom1 _).mp hm)).trans (hoff.2.1 w hw),
           fun w hw =>
            (hOff'.2.2 w fun k hk hm => hw k hk ((hdom1 _).mp hm)).trans (hoff.2.2 w hw)⟩⟩
        rw [hLsplit, fetchPcsOfLeak_append, hΔpc] at hcl ⊢
        cases clks with
        | nil => simp at hcl
        | cons clk rest =>
          have h1 : BioCoreExec3 c sh [clk] c1 sh1 [c.pc] :=
            BioCoreExec3.single (by rw [hirr]; exact ⟨rfl, rfl⟩)
              hrel.notTrapped hrel.noPending hnoq hnog hpre him him1
              hfif hevb hfev hgp hflt hirq hoth hgut1
          simpa using h1.trans (hEx rest (by simp at hcl; exact hcl))
    · have hΔnil : byteStepDelta Config.rv32imc CtProfile.bao1x img 0#32 ks = [] := by
        unfold byteStepDelta fetchDecode; simp [hin]
      have hmid : midP ⟨ks, tr⟩ := by
        unfold byteStep1 stepB at hstep1
        simp only [hin, ↓reduceIte, Kraken.Effects.All, hΔnil, List.append_nil] at hstep1
        exact hstep1
      exact ih ⟨ks, tr⟩ hmid himg hpref him hrel hgut hPure

/-- **1-Step `c.mv rd, x31` (`ADD rd, x0, x31`) Rule for Core 3 (`bioCoreExec3_cmv_x31`):**
Handles all 4 cycle-counter read sites (`0x26`, `0x58`, `0x82`, `0xac`). -/
theorem bioCoreExec3_cmv_x31 {c : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {pc : Nat} {rd : Reg} (clk : BitVec 30)
    (hpc : c.pc = BitVec.ofNat 32 pc)
    (hmemPc : pc ∈ ghashValidPcs) (hlt : pc + 2 < 706) (heven : pc % 2 = 0)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (him : GhashCore3ImemLoaded sh.imems)
    (hrel : BioKrakenRelScratch 3 ghashImg 0#32 c sh ks)
    (hdecOp : bioDecode (readU16LE ghashImg pc) (readU32LE ghashImg pc) =
      some ⟨⟨.ADD rd .x0 .x31⟩, 2, .x0, .x31, true, true, some rd⟩) :
    let clkVal : BitVec 32 := 3#2 ++ clk
    let c' : BioCoreState := { c with pc := BitVec.ofNat 32 (pc + 2), regs := c.regs.set rd clkVal }
    let ks' : MachineState 32 :=
      ⟨{ ks.data with regs := ks.data.regs.set rd clkVal }, Int64.ofNat (pc + 2)⟩
    BioCoreExec3 c sh [clk] c' sh [BitVec.ofNat 32 pc] ∧
    BioKrakenRelScratch 3 ghashImg 0#32 c' sh ks' := by
  intro clkVal c' ks'
  have hmeta := List.all_eq_true.mp ghash_validPcs_meta_ok pc hmemPc
  unfold checkGhashPcMeta at hmeta; dsimp only at hmeta; rw [hdecOp] at hmeta
  simp only [Bool.and_eq_true] at hmeta
  have hwf : bioWellFormedInstr ⟨⟨.ADD rd .x0 .x31⟩, 2, .x0, .x31, true, true, some rd⟩ = true :=
    hmeta.1.1.1.1
  have hpcNat : (BitVec.ofNat 32 pc).toNat = pc := by simp only [BitVec.toNat_ofNat]; omega
  have hpcAl : c.pc &&& ~~~1#32 = BitVec.ofNat 32 pc := by rw [hpc]; wnf_omega
  have ⟨hbioReadH, hbioReadW⟩ :=
    bioFetch_eq_readU_ghash him (hpc ▸ hrel.pcEven) (by rw [hpcNat]; omega)
  rw [hpcNat] at hbioReadH hbioReadW
  have hdecPc : bioDecode (bioFetchHalf 3 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 3 sh (c.pc &&& ~~~1#32)) =
      some ⟨⟨.ADD rd .x0 .x31⟩, 2, .x0, .x31, true, true, some rd⟩ := by
    rw [hpcAl, hbioReadH, hbioReadW (by omega), hdecOp]
  have hstep : ∀ e : BioCoreEnv,
      stepCore 3 c sh e =
        ({ c with pc := BitVec.ofNat 32 (pc + 2), regs := c.regs.set rd (3#2 ++ e.clkCount) },
         sh, .stepped) := fun e => by
    rw [stepCore_eq_clean_of_wellFormed 3 c sh e hrel.notTrapped hrel.noPending hdecPc hwf]
    have hrb : checkArchReadBlock c sh (.ADD rd .x0 .x31) = none := by
      unfold checkArchReadBlock; rw [show archFifoRdMask (.ADD rd .x0 .x31) = 0#4 from rfl]; rfl
    have hpop : popMaskedFifos sh (archFifoRdMask (.ADD rd .x0 .x31)) = sh := by
      rw [show archFifoRdMask (.ADD rd .x0 .x31) = 0#4 from rfl]; cases sh; rfl
    have hget0 : (archEvalRegs 3 c sh e (.ADD rd .x0 .x31)).get .x0 = 0#32 := by
      unfold archEvalRegs; dsimp only [opSrcRegs]
      rw [ite_eq_left (by decide : Reg.toNat .x31 ≥ 16), RegFile.get_set_of_ne _ (by decide)]; rfl
    have hget31 : (archEvalRegs 3 c sh e (.ADD rd .x0 .x31)).get .x31 = 3#2 ++ e.clkCount := by
      unfold archEvalRegs; dsimp only [opSrcRegs]
      rw [ite_eq_left (by decide : Reg.toNat .x31 ≥ 16), RegFile.get_set_same _ (by decide)]; rfl
    have hcw : checkWriteBlock sh e rd = none := by
      cases rd <;> (first | rfl | exact absurd hrd16 (by decide))
    have hwr : ∀ v, applyDeviceWrite c sh rd v = ({ c with regs := c.regs.set rd v }, sh) :=
      fun v => by
      cases rd <;> (first | exact absurd rfl hrd0 | rfl | exact absurd hrd16 (by decide))
    have hnext :
        ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = BitVec.ofNat 32 (pc + 2) := by
      rw [hpcAl, ← BitVec.ofNat_add]; wnf_omega
    have hrdEq : opArchRd (.ADD rd .x0 .x31) = some rd := by
      unfold opArchRd bioDestReg
      cases rd <;> (first | exact absurd rfl hrd0 | rfl | exact absurd hrd16 (by decide))
    unfold stepCoreCleanOp; rw [hrb, hpop, hrdEq]
    dsimp only [execBioDatapathOp, Operation.interp, MachineData.setReg, evalBioEffects,
      Config.bits, Xlen.bits, Config.rv32imc, Option.map, isFenceOp]
    rw [hget0, hget31, BitVec.zero_add, hnext, RegFile.get_set_same _ hrd0, hcw]
    dsimp only; rw [hwr]
    have hpcBack : BitVec.setWidth 32
        (Int64.ofBitVec (BitVec.zeroExtend 64 (BitVec.ofNat 32 (pc + 2)))).toBitVec &&& ~~~1#32 =
        BitVec.ofNat 32 (pc + 2) := by wnf_omega
    rw [hpcBack]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hnoq : NoQuantumAccess 3 c sh :=
    noQuantumAccess_of_stepCore_nonQuantum 3 c sh clk
      (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h)
  have hnog : BioCoreGpioIrrel 3 c sh := by
    refine bioCoreGpioIrrel_of_noGpioAccess ?_
    unfold NoGpioAccess; rw [hrel.notTrapped, hrel.noPending]
    simp only [Bool.false_eq_true, ↓reduceIte, hdecPc]
    refine ⟨Or.inl ⟨by decide, by decide⟩, ?_⟩
    cases rd <;> (first
      | exact ⟨by decide, by decide, by decide, by decide, by decide⟩
      | exact absurd hrd16 (by decide))
  have hpre : ∀ e : BioCoreEnv, StepPrecondStream 3 c sh e := fun e => by
    refine ⟨?_, ?_⟩
    · unfold StepPrecond; rw [hrel.notTrapped, hrel.noPending]
      simp only [Bool.false_eq_true, ↓reduceIte, hdecPc]
      rw [hpcAl]
      refine ⟨bioWellFormedInstr_implies_refinable hwf,
        ghash_noQuantaRdAt him (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
        fun k _ _ _ hop => by cases k <;> cases hop⟩
    · rw [hrel.notTrapped, hrel.noPending]
      simp only [Bool.false_eq_true, ↓reduceIte, hdecPc]
      intro k _ _ _ hop; cases k <;> cases hop
  have hex : BioCoreExec3 c sh [clk] c' sh [BitVec.ofNat 32 pc] := by
    rw [← hpc]
    exact BioCoreExec3.single (by rw [hstep]; exact ⟨rfl, rfl⟩)
      hrel.notTrapped hrel.noPending hnoq hnog hpre him him
      rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) rfl
  have hne26 : rd ≠ .x26 := fun h => by subst h; exact absurd hrd16 (by decide)
  have hne27 : rd ≠ .x27 := fun h => by subst h; exact absurd hrd16 (by decide)
  have hrel' : BioKrakenRelScratch 3 ghashImg 0#32 c' sh ks' :=
    ⟨⟨hrel.notTrapped, hrel.noPending, by dsimp only [c']; wnf_omega,
      by dsimp only [c', ks']; exact (int64_ofNat_zx (pc + 2) (by omega)).symm,
      fun r hr => by
        dsimp only [c', ks']
        by_cases heq : r = rd
        · subst heq; rw [RegFile.get_set_same _ hrd0, BioRegs.get_set_same _ hrd0 hrd16]
        · rw [RegFile.get_set_of_ne _ (Ne.symm heq), BioRegs.get_set_of_ne _ (Ne.symm heq),
            hrel.regsEq r hr],
      hrel.memEq, hrel.memDom, hrel.codeEq, hrel.codeDisj⟩,
     by dsimp only [c', ks']; rw [RegFile.get_set_of_ne _ hne26]; exact hrel.x26Eq,
     by dsimp only [c', ks']; rw [RegFile.get_set_of_ne _ hne27]; exact hrel.x27Eq⟩
  exact ⟨hex, hrel'⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash
