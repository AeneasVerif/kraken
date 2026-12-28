/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23Base
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 2 & 3 Straight-Line & Branch `byteStepCT` Rules (`Ecdsa4Bio.Core23Step`)

Bomb-free `execStraightLineCT` 1-step rules (`sl_*`) and branch/jump `byteStepCT` rules
for `p256_4core_c2` and `p256_4core_c3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 4. Bomb-Free `execStraightLineCT` & Branch/Jump Stepping Rules -/

/-- Bomb-free `execDecodedCT` normalizer keeping `RegFile.get`/`RegFile.set` symbolic. -/
macro "kstep_c23" : tactic =>
  `(tactic|
    dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
      MachineData.setReg, MemExpr.eval, ConstExpr.evalBranchTarget, ConstExpr.interp!,
      Operation.leakEvents, Operation.ctClass, Operation.isTaken,
      Config.rv32imc, Config.rv32im, Config.bits, Config.ialign, Xlen.bits,
      MemWidth.bytes, MemWidth.bits, Kraken.Effects.All, List.cons_append, List.nil_append])

theorem execStraightLineCT_cons {cfg : Config} {prof : CtProfile}
    {st : MachineStateCT cfg.bits} {sz : Nat} {ins : Instr} {rest : List (Nat × Instr)}
    {Q : MachineStateCT cfg.bits → Prop}
    (h : execDecodedCT cfg prof st sz ins fun st₁ =>
      st₁.ms.pc = Int64.ofBitVec
        (((st.ms.pc.toBitVec.setWidth cfg.bits) + BitVec.ofNat cfg.bits sz).zeroExtend 64) ∧
      execStraightLineCT cfg prof st₁ rest Q) :
    execStraightLineCT cfg prof st ((sz, ins) :: rest) Q := h

theorem execStraightLineCT_nil {cfg : Config} {prof : CtProfile}
    {st : MachineStateCT cfg.bits} {Q : MachineStateCT cfg.bits → Prop} (h : Q st) :
    execStraightLineCT cfg prof st [] Q := h

theorem execStraightLineCT_regStep {prof : CtProfile}
    {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base : BitVec 32} {off sz : Nat} {tr : LeakTrace 32} {ins : Instr}
    {rest : List (Nat × Instr)} {Q : MachineStateCT 32 → Prop}
    {rd : Reg} {v : BitVec 32}
    (hstep : execDecodedCT Config.rv32imc prof ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ sz ins
      (fun st₁ =>
        st₁.ms.pc = pcAt base (off + sz) ∧
        st₁.ms.data = ⟨rf.set rd v, dm, csrs⟩ ∧
        st₁.leak = tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]))
    (hcont : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc prof
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc prof ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩
      ((sz, ins) :: rest) Q := by
  refine execStraightLineCT_cons (effects_all_mono (fun ms₁ h1 => ?_) _ hstep)
  rcases h1 with ⟨hpc, hd, htr⟩
  dsimp only at hpc hd htr ⊢
  rw [htr]
  have hms : ms₁ = ⟨⟨rf.set rd v, dm, csrs⟩, pcAt base (off + sz)⟩ := by
    cases ms₁
    cases hd
    cases hpc
    rfl
  rw [hms]
  exact ⟨(pcAt_step base off sz).symm, hcont _ rfl⟩

theorem sl_add {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base off sz tr rd rs1 rs2 rest Q} {v : BitVec 32}
    (hv : rf.get rs1 + rf.get rs2 = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.ADD rd rs1 rs2⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_c23
    rw [hv, pcAt_setWidth32, pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

theorem sl_sub {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base off sz tr rd rs1 rs2 rest Q} {v : BitVec 32}
    (hv : rf.get rs1 - rf.get rs2 = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.SUB rd rs1 rs2⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_c23
    rw [hv, pcAt_setWidth32, pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

theorem sl_sltu {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base off sz tr rd rs1 rs2 rest Q} {v : BitVec 32}
    (hv : (if (rf.get rs1).ult (rf.get rs2) then 1#32 else 0#32) = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.SLTU rd rs1 rs2⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_c23
    rw [hv, pcAt_setWidth32, pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

theorem sl_xor {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base off sz tr rd rs1 rs2 rest Q} {v : BitVec 32}
    (hv : rf.get rs1 ^^^ rf.get rs2 = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.XOR rd rs1 rs2⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_c23
    rw [hv, pcAt_setWidth32, pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

theorem sl_or {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base off sz tr rd rs1 rs2 rest Q} {v : BitVec 32}
    (hv : rf.get rs1 ||| rf.get rs2 = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.OR rd rs1 rs2⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_c23
    rw [hv, pcAt_setWidth32, pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

theorem sl_and {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base off sz tr rd rs1 rs2 rest Q} {v : BitVec 32}
    (hv : rf.get rs1 &&& rf.get rs2 = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.AND rd rs1 rs2⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_c23
    rw [hv, pcAt_setWidth32, pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

theorem sl_addi {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base off sz tr rd rs1 imm rest Q} {v : BitVec 32}
    (hv : rf.get rs1 + imm.toBitVec.setWidth 32 = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.ADDI rd rs1 (.int64 imm)⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_c23
    rw [hv, pcAt_setWidth32, pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

theorem sl_andi {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base off sz tr rd rs1 imm rest Q} {v : BitVec 32}
    (hv : rf.get rs1 &&& imm.toBitVec.setWidth 32 = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.ANDI rd rs1 (.int64 imm)⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_c23
    rw [hv, pcAt_setWidth32, pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

theorem sl_xori {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base off sz tr rd rs1 imm rest Q} {v : BitVec 32}
    (hv : rf.get rs1 ^^^ imm.toBitVec.setWidth 32 = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.XORI rd rs1 (.int64 imm)⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_c23
    rw [hv, pcAt_setWidth32, pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

theorem sl_slli {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base off sz tr rd rs1 sh rest Q} {v : BitVec 32}
    (hsh : sh < 32) (hv : rf.get rs1 <<< sh = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.SLLI rd rs1 sh⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_c23
    simp only [hsh, decide_true, Kraken.Effects.All]
    rw [hv, pcAt_setWidth32, pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

theorem sl_srli {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base off sz tr rd rs1 sh rest Q} {v : BitVec 32}
    (hsh : sh < 32) (hv : (rf.get rs1).ushiftRight sh = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.SRLI rd rs1 sh⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_c23
    simp only [hsh, decide_true, Kraken.Effects.All]
    rw [hv, pcAt_setWidth32, pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

theorem sl_srl {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base off sz tr rd rs1 rs2 rest Q} {v : BitVec 32}
    (hv : (rf.get rs1).ushiftRight ((rf.get rs2).toNat % 32) = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.SRL rd rs1 rs2⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_c23
    dsimp only [CtProfile.bao1x]
    rw [hv, pcAt_setWidth32, pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

theorem sl_srai {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base off sz tr rd rs1 sh rest Q} {v : BitVec 32}
    (hsh : sh < 32) (hv : (rf.get rs1).sshiftRight sh = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.SRAI rd rs1 sh⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_c23
    simp only [hsh, decide_true, Kraken.Effects.All]
    rw [hv, pcAt_setWidth32, pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

theorem sl_lui {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base off sz tr rd imm rest Q} {v : BitVec 32}
    (hv : BitVec.shiftLeft (imm.toBitVec.setWidth 32) 12 = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.LUI rd (.int64 imm)⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_c23
    rw [show (imm.toBitVec.setWidth 32 <<< 12) = v from hv,
        BitVec.signExtend_eq, pcAt_setWidth32, pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

theorem sl_mul {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base off sz tr rd rs1 rs2 rest Q} {v : BitVec 32}
    (hv : rf.get rs1 * rf.get rs2 = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.MUL rd rs1 rs2⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_c23
    rw [hv, pcAt_setWidth32, pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

theorem sl_mulhu {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base off sz tr rd rs1 rs2 rest Q} {v : BitVec 32}
    (hv : rvMulhu (rf.get rs1) (rf.get rs2) = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.MULHU rd rs1 rs2⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_c23
    rw [hv, pcAt_setWidth32, pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

theorem sl_mulh {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base off sz tr rd rs1 rs2 rest Q} {v : BitVec 32}
    (hv : rvMulh (rf.get rs1) (rf.get rs2) = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.MULH rd rs1 rs2⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_c23
    rw [hv, pcAt_setWidth32, pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

theorem sl_mulhsu {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base off sz tr rd rs1 rs2 rest Q} {v : BitVec 32}
    (hv : rvMulhsu (rf.get rs1) (rf.get rs2) = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.MULHSU rd rs1 rs2⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_c23
    rw [hv, pcAt_setWidth32, pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

theorem sl_lw {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base off sz tr rd baseReg imm v} {R : Mem 32 → Prop} {rest Q}
    (hmem : dm =⋆ Eq ((UInt32.ofBitVec v).At (rf.get baseReg + imm.toBitVec.setWidth 32)) ⋆ R)
    (hal : isAligned .W32 (rf.get baseReg + imm.toBitVec.setWidth 32) = true)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz,
                 .load (rf.get baseReg + imm.toBitVec.setWidth 32) .W32]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩
      ((sz, ⟨.LW rd ⟨baseReg, .int64 imm⟩⟩) :: rest) Q := by
  refine execStraightLineCT_cons ?_
  kstep_c23
  rw [load_all_u32_sep (v := UInt32.ofBitVec v) hmem hal]
  kstep_c23
  rw [BitVec.signExtend_eq, pcAt_setWidth32, pcAt_add]
  exact ⟨rfl, hk _ rfl⟩

theorem sl_sw {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base off sz tr rs2 baseReg imm} {old : UInt32} {R : Mem 32 → Prop} {rest Q}
    (hmem : dm =⋆ Eq (old.At (rf.get baseReg + imm.toBitVec.setWidth 32)) ⋆ R)
    (hal : isAligned .W32 (rf.get baseReg + imm.toBitVec.setWidth 32) = true)
    (hk : ∀ dm' : Mem 32, (dm' =⋆ Eq ((UInt32.ofBitVec (rf.get rs2)).At
        (rf.get baseReg + imm.toBitVec.setWidth 32)) ⋆ R) →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf, dm', csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz,
                 .store (rf.get baseReg + imm.toBitVec.setWidth 32) .W32]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩
      ((sz, ⟨.SW rs2 ⟨baseReg, .int64 imm⟩⟩) :: rest) Q := by
  refine execStraightLineCT_cons ?_
  kstep_c23
  refine store_all_u32_sep_cont (old := old) hmem hal fun dm' hmem' => ?_
  kstep_c23
  rw [pcAt_setWidth32, pcAt_add]
  exact ⟨rfl, hk dm' (by simpa only [BitVec.setWidth_eq] using hmem')⟩

private theorem int64_pcAt_add_setWidth32 (base : BitVec 32) (off : Nat) (imm : Int64) :
    (pcAt base off + imm).toBitVec.setWidth 32 =
      base + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32 := by
  unfold pcAt
  generalize base + BitVec.ofNat 32 off = a
  apply BitVec.eq_of_toNat_eq
  have h64 : (Int64.ofBitVec (a.zeroExtend 64) + imm).toBitVec =
      a.zeroExtend 64 + imm.toBitVec := rfl
  rw [h64]
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add]
  have ha := a.isLt
  have hi := imm.toBitVec.isLt
  have hdiv : (2 ^ 32 : Nat) ∣ 2 ^ 64 := ⟨2 ^ 32, by decide⟩
  rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64),
      Nat.mod_mod_of_dvd _ hdiv, Nat.add_mod, Nat.mod_eq_of_lt ha]

theorem sl_lh {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base off sz tr rd baseReg imm} {v : UInt16} {R : Mem 32 → Prop} {rest Q}
    (hmem : dm =⋆ Eq (v.At (rf.get baseReg + imm.toBitVec.setWidth 32)) ⋆ R)
    (hal : isAligned .W16 (rf.get baseReg + imm.toBitVec.setWidth 32) = true)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd (v.toBitVec.signExtend 32) →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz,
                 .load (rf.get baseReg + imm.toBitVec.setWidth 32) .W16]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩
      ((sz, ⟨.LH rd ⟨baseReg, .int64 imm⟩⟩) :: rest) Q := by
  refine execStraightLineCT_cons ?_
  kstep_c23
  rw [load_all_u16_sep (v := v) hmem hal]
  kstep_c23
  rw [pcAt_setWidth32, pcAt_add]
  exact ⟨rfl, hk _ rfl⟩

theorem byteStepCT_jal_step {img : ByteArray} {base : BitVec 32} {off sz : Nat} {rd : Reg}
    {imm : Int64} {tgtOff : Nat} {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {tr : LeakTrace 32} {Q : MachineStateCT 32 → Prop}
    (hfd : fetchDecode Config.rv32imc img base (pcAt base off) =
      some (sz, ⟨.JAL rd (.int64 imm)⟩))
    (htgt : (base + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32) =
      base + BitVec.ofNat 32 tgtOff)
    (heven : (base + BitVec.ofNat 32 tgtOff).toNat % 2 = 0)
    (hcont : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img base) Q
      ⟨⟨⟨rf.set rd (base + BitVec.ofNat 32 (off + sz)), dm, csrs⟩, pcAt base tgtOff⟩,
        tr ++ [.fetch (base + BitVec.ofNat 32 off) sz, .jump]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img base) Q
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ := by
  have hpcS := pcAt_add base off sz
  have hswRet := pcAt_setWidth32 base (off + sz)
  have hbranch : (pcAt base off + imm).toBitVec.setWidth 32 = base + BitVec.ofNat 32 tgtOff :=
    (int64_pcAt_add_setWidth32 base off imm).trans htgt
  refine byteStepCT_fetch_step hfd ?_
  kstep_c23
  simp only [↓reduceIte, pcAt_setWidth32, hpcS, hswRet]
  rw [hbranch]
  simp only [heven, ↓reduceIte, Kraken.Effects.All]
  exact hcont

theorem byteStepCT_jr_done {img : ByteArray} {base linkVal : BitVec 32}
    {off sz : Nat} {linkReg : Reg} {d : MachineData 32} {tr : LeakTrace 32}
    {Q : MachineStateCT 32 → Prop}
    (hfd : fetchDecode Config.rv32imc img base (pcAt base off) =
      some (sz, ⟨.JALR .x0 linkReg (.int64 0)⟩))
    (hreg : d.regs.get linkReg = linkVal)
    (heven : linkVal.getLsbD 0 = false)
    (hQ : Q ⟨⟨d, Int64.ofBitVec (linkVal.zeroExtend 64)⟩,
      tr ++ [.fetch (base + BitVec.ofNat 32 off) sz, .jalr linkVal]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img base) Q
      ⟨⟨d, pcAt base off⟩, tr⟩ := by
  have hmod2 : linkVal.toNat % 2 = 0 := by
    have := heven
    simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at this
    omega
  have hmask : linkVal &&& ~~~1#32 = linkVal := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases i with
    | zero =>
      simp only [heven, Bool.false_and]
    | succ k =>
      have h1 : (1#32 : BitVec 32).getLsbD (k + 1) = false := by
        simp only [BitVec.getLsbD, BitVec.toNat_ofNat]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by
          have : 2 ≤ 2 ^ (k + 1) := by
            simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ (Nat.zero_le k))
          omega)]
        rfl
      rw [h1]
      simp
  have hsw : (Int64.ofBitVec (linkVal.zeroExtend 64)).toBitVec.setWidth 32 = linkVal := by
    apply BitVec.eq_of_toNat_eq
    have hlt := linkVal.isLt
    simp only [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, BitVec.toNat_setWidth]
    omega
  refine byteStepCT_fetch_step hfd ?_
  kstep_c23
  simp only [↓reduceIte]
  split
  · dsimp only [Kraken.Effects.All]
    refine .done _ ?_
    rw [hreg, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
        hmask, hsw, pcAt_setWidth32, RegFile.set_x0]
    exact hQ
  · rename_i hnal
    rw [hreg, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
        hmask, hsw] at hnal
    exact absurd hmod2 hnal

theorem byteStepCT_bne_step {img : ByteArray} {base : BitVec 32} {off sz : Nat}
    {rs1 rs2 : Reg} {imm : Int64} {tgtOff : Nat} {d : MachineData 32}
    {tr : LeakTrace 32} {Q : MachineStateCT 32 → Prop}
    (hfd : fetchDecode Config.rv32imc img base (pcAt base off) =
      some (sz, ⟨.BNE rs1 rs2 (.int64 imm)⟩))
    (htgt : (base + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32) =
      base + BitVec.ofNat 32 tgtOff)
    (heven : (base + BitVec.ofNat 32 tgtOff).toNat % 2 = 0)
    (hcont :
      let taken := d.regs.get rs1 != d.regs.get rs2
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img base) Q
        ⟨⟨d, if taken then pcAt base tgtOff else pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz, .branch taken]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img base) Q
      ⟨⟨d, pcAt base off⟩, tr⟩ := by
  have hbranch : (pcAt base off + imm).toBitVec.setWidth 32 = base + BitVec.ofNat 32 tgtOff :=
    (int64_pcAt_add_setWidth32 base off imm).trans htgt
  refine byteStepCT_fetch_step hfd ?_
  kstep_c23
  cases hcmp : (d.regs.get rs1 != d.regs.get rs2)
  · simp only [hcmp, Bool.false_eq_true, ↓reduceIte, pcAt_setWidth32, pcAt_add,
      Kraken.Effects.All] at hcont ⊢
    exact hcont
  · simp only [hcmp, ↓reduceIte, pcAt_setWidth32, hbranch, heven,
      Kraken.Effects.All] at hcont ⊢
    exact hcont

theorem byteStepCT_beq_step {img : ByteArray} {base : BitVec 32} {off sz : Nat}
    {rs1 rs2 : Reg} {imm : Int64} {tgtOff : Nat} {d : MachineData 32}
    {tr : LeakTrace 32} {Q : MachineStateCT 32 → Prop}
    (hfd : fetchDecode Config.rv32imc img base (pcAt base off) =
      some (sz, ⟨.BEQ rs1 rs2 (.int64 imm)⟩))
    (htgt : (base + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32) =
      base + BitVec.ofNat 32 tgtOff)
    (heven : (base + BitVec.ofNat 32 tgtOff).toNat % 2 = 0)
    (hcont :
      let taken := d.regs.get rs1 == d.regs.get rs2
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img base) Q
        ⟨⟨d, if taken then pcAt base tgtOff else pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz, .branch taken]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img base) Q
      ⟨⟨d, pcAt base off⟩, tr⟩ := by
  have hbranch : (pcAt base off + imm).toBitVec.setWidth 32 = base + BitVec.ofNat 32 tgtOff :=
    (int64_pcAt_add_setWidth32 base off imm).trans htgt
  refine byteStepCT_fetch_step hfd ?_
  kstep_c23
  cases hcmp : (d.regs.get rs1 == d.regs.get rs2)
  · simp only [hcmp, Bool.false_eq_true, ↓reduceIte, pcAt_setWidth32, pcAt_add,
      Kraken.Effects.All] at hcont ⊢
    exact hcont
  · simp only [hcmp, ↓reduceIte, pcAt_setWidth32, hbranch, heven,
      Kraken.Effects.All] at hcont ⊢
    exact hcont

theorem byteStepCT_blt_step {img : ByteArray} {base : BitVec 32} {off sz : Nat}
    {rs1 rs2 : Reg} {imm : Int64} {tgtOff : Nat} {d : MachineData 32}
    {tr : LeakTrace 32} {Q : MachineStateCT 32 → Prop}
    (hfd : fetchDecode Config.rv32imc img base (pcAt base off) =
      some (sz, ⟨.BLT rs1 rs2 (.int64 imm)⟩))
    (htgt : (base + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32) =
      base + BitVec.ofNat 32 tgtOff)
    (heven : (base + BitVec.ofNat 32 tgtOff).toNat % 2 = 0)
    (hcont :
      let taken := (d.regs.get rs1).slt (d.regs.get rs2)
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img base) Q
        ⟨⟨d, if taken then pcAt base tgtOff else pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz, .branch taken]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img base) Q
      ⟨⟨d, pcAt base off⟩, tr⟩ := by
  have hbranch : (pcAt base off + imm).toBitVec.setWidth 32 = base + BitVec.ofNat 32 tgtOff :=
    (int64_pcAt_add_setWidth32 base off imm).trans htgt
  refine byteStepCT_fetch_step hfd ?_
  kstep_c23
  cases hslt : (d.regs.get rs1).slt (d.regs.get rs2)
  · simp only [hslt, Bool.false_eq_true, ↓reduceIte,
      pcAt_setWidth32, pcAt_add, Kraken.Effects.All] at hcont ⊢
    exact hcont
  · simp only [hslt, ↓reduceIte, pcAt_setWidth32, hbranch,
      heven, Kraken.Effects.All] at hcont ⊢
    exact hcont

theorem byteStepCT_bge_step {img : ByteArray} {base : BitVec 32} {off sz : Nat}
    {rs1 rs2 : Reg} {imm : Int64} {tgtOff : Nat} {d : MachineData 32}
    {tr : LeakTrace 32} {Q : MachineStateCT 32 → Prop}
    (hfd : fetchDecode Config.rv32imc img base (pcAt base off) =
      some (sz, ⟨.BGE rs1 rs2 (.int64 imm)⟩))
    (htgt : (base + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32) =
      base + BitVec.ofNat 32 tgtOff)
    (heven : (base + BitVec.ofNat 32 tgtOff).toNat % 2 = 0)
    (hcont :
      let taken := !((d.regs.get rs1).slt (d.regs.get rs2))
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img base) Q
        ⟨⟨d, if taken then pcAt base tgtOff else pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz, .branch taken]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img base) Q
      ⟨⟨d, pcAt base off⟩, tr⟩ := by
  have hbranch : (pcAt base off + imm).toBitVec.setWidth 32 = base + BitVec.ofNat 32 tgtOff :=
    (int64_pcAt_add_setWidth32 base off imm).trans htgt
  refine byteStepCT_fetch_step hfd ?_
  kstep_c23
  cases hslt : (d.regs.get rs1).slt (d.regs.get rs2)
  · simp only [hslt, Bool.not_false, ↓reduceIte, pcAt_setWidth32, hbranch,
      heven, Kraken.Effects.All] at hcont ⊢
    exact hcont
  · simp only [hslt, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      pcAt_setWidth32, pcAt_add, Kraken.Effects.All] at hcont ⊢
    exact hcont

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
