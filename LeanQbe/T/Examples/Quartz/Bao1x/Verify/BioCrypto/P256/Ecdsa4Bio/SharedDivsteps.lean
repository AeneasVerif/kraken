/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.SharedFieldOps
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SwarDivstepMath

/-!
# Shared SWAR `divsteps_swar_15` & `divsteps_n` Verified Once for Cores 1 & 3
(`Ecdsa4Bio.SharedDivsteps`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. Extended 1-Line `execStraightLineCT` & `BEQ` Stepping Rules -/

local macro "rg" : tactic =>
  `(tactic| simp only [↓RegFile.get_set_same, ↓RegFile.get_set_of_ne, ↓RegFile.get_x0,
    ne_eq, reduceCtorEq, not_false_eq_true, BitVec.zero_add])

theorem sl_lui {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base : BitVec 32} {off sz : Nat} {tr : LeakTrace 32} {rd : Reg} {imm : Int64}
    {rest : List (Nat × Instr)} {Q : MachineStateCT 32 → Prop} {v : BitVec 32}
    (hv : imm.toBitVec.setWidth 32 <<< 12 = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.LUI rd (.int64 imm)⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_clean_norm
    try simp only [BitVec.signExtend_eq_setWidth_of_le _ (Nat.le_refl 32), BitVec.setWidth_eq]
    rw [hv, pcAt_setWidth32, pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

theorem sl_and {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base : BitVec 32} {off sz : Nat} {tr : LeakTrace 32} {rd rs1 rs2 : Reg}
    {rest : List (Nat × Instr)} {Q : MachineStateCT 32 → Prop} {v : BitVec 32}
    (hv : rf.get rs1 &&& rf.get rs2 = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.AND rd rs1 rs2⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_clean_norm
    try simp only [BitVec.signExtend_eq_setWidth_of_le _ (Nat.le_refl 32), BitVec.setWidth_eq]
    rw [hv, pcAt_setWidth32, pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

theorem sl_or {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base : BitVec 32} {off sz : Nat} {tr : LeakTrace 32} {rd rs1 rs2 : Reg}
    {rest : List (Nat × Instr)} {Q : MachineStateCT 32 → Prop} {v : BitVec 32}
    (hv : rf.get rs1 ||| rf.get rs2 = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.OR rd rs1 rs2⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_clean_norm
    try simp only [BitVec.signExtend_eq_setWidth_of_le _ (Nat.le_refl 32), BitVec.setWidth_eq]
    rw [hv, pcAt_setWidth32, pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

theorem sl_ori {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base : BitVec 32} {off sz : Nat} {tr : LeakTrace 32} {rd rs1 : Reg} {imm : Int64}
    {rest : List (Nat × Instr)} {Q : MachineStateCT 32 → Prop} {v : BitVec 32}
    (hv : rf.get rs1 ||| imm.toBitVec.setWidth 32 = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.ORI rd rs1 (.int64 imm)⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_clean_norm
    try simp only [BitVec.signExtend_eq_setWidth_of_le _ (Nat.le_refl 32), BitVec.setWidth_eq]
    rw [hv, pcAt_setWidth32, pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

theorem sl_sltiu {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base : BitVec 32} {off sz : Nat} {tr : LeakTrace 32} {rd rs1 : Reg} {imm : Int64}
    {rest : List (Nat × Instr)} {Q : MachineStateCT 32 → Prop} {v : BitVec 32}
    (hv : (if (rf.get rs1).ult (imm.toBitVec.setWidth 32) then 1#32 else 0#32) = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.SLTIU rd rs1 (.int64 imm)⟩) :: rest) Q := by
  subst hv
  exact execStraightLineCT_regStep (by
    kstep_clean_norm
    rw [pcAt_setWidth32, pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

theorem sl_srli {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base : BitVec 32} {off sz sh : Nat} {tr : LeakTrace 32} {rd rs1 : Reg}
    {rest : List (Nat × Instr)} {Q : MachineStateCT 32 → Prop} {v : BitVec 32}
    (hsh : sh < 32) (hv : rf.get rs1 >>> sh = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.SRLI rd rs1 sh⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_clean_norm
    simp only [hsh, decide_true, Kraken.Effects.All]
    rw [show (rf.get rs1).ushiftRight sh = rf.get rs1 >>> sh from rfl, hv, pcAt_setWidth32,
      pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

theorem sl_srai {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base : BitVec 32} {off sz sh : Nat} {tr : LeakTrace 32} {rd rs1 : Reg}
    {rest : List (Nat × Instr)} {Q : MachineStateCT 32 → Prop} {v : BitVec 32}
    (hsh : sh < 32) (hv : (rf.get rs1).sshiftRight sh = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.SRAI rd rs1 sh⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_clean_norm
    simp only [hsh, decide_true, Kraken.Effects.All]
    rw [hv, pcAt_setWidth32, pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

theorem sl_mul {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base : BitVec 32} {off sz : Nat} {tr : LeakTrace 32} {rd rs1 rs2 : Reg}
    {rest : List (Nat × Instr)} {Q : MachineStateCT 32 → Prop} {v : BitVec 32}
    (hv : rf.get rs1 * rf.get rs2 = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.MUL rd rs1 rs2⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_clean_norm
    try simp only [BitVec.signExtend_eq_setWidth_of_le _ (Nat.le_refl 32), BitVec.setWidth_eq]
    rw [hv, pcAt_setWidth32, pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

theorem sl_mulhsu {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base : BitVec 32} {off sz : Nat} {tr : LeakTrace 32} {rd rs1 rs2 : Reg}
    {rest : List (Nat × Instr)} {Q : MachineStateCT 32 → Prop} {v : BitVec 32}
    (hv : rvMulhsu (rf.get rs1) (rf.get rs2) = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.MULHSU rd rs1 rs2⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_clean_norm
    try simp only [BitVec.signExtend_eq_setWidth_of_le _ (Nat.le_refl 32), BitVec.setWidth_eq]
    rw [hv, pcAt_setWidth32, pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

theorem sl_mulhu {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base : BitVec 32} {off sz : Nat} {tr : LeakTrace 32} {rd rs1 rs2 : Reg}
    {rest : List (Nat × Instr)} {Q : MachineStateCT 32 → Prop} {v : BitVec 32}
    (hv : rvMulhu (rf.get rs1) (rf.get rs2) = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.MULHU rd rs1 rs2⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_clean_norm
    try simp only [BitVec.signExtend_eq_setWidth_of_le _ (Nat.le_refl 32), BitVec.setWidth_eq]
    rw [hv, pcAt_setWidth32, pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

theorem byteStepCT_beq_step {img : ByteArray} {base : BitVec 32}
    {off sz tgtOff : Nat} {rs1 rs2 : Reg} {imm : Int64}
    {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32} {tr : LeakTrace 32}
    {Q : MachineStateCT 32 → Prop}
    (hfd : fetchDecode Config.rv32imc img base (pcAt base off) =
      some (sz, ⟨.BEQ rs1 rs2 (.int64 imm)⟩))
    (htgt : base + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32 =
      base + BitVec.ofNat 32 tgtOff)
    (heven : (base + BitVec.ofNat 32 tgtOff).toNat % 2 = 0)
    (hTaken : rf.get rs1 = rf.get rs2 →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img base) Q
        ⟨⟨⟨rf, dm, csrs⟩, pcAt base tgtOff⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz, .branch true]⟩)
    (hFall : rf.get rs1 ≠ rf.get rs2 →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img base) Q
        ⟨⟨⟨rf, dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz, .branch false]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img base) Q
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ := by
  have hbranch : (pcAt base off + imm).toBitVec.setWidth 32 = base + BitVec.ofNat 32 tgtOff := by
    rw [← htgt]
    unfold pcAt
    generalize base + BitVec.ofNat 32 off = a
    apply BitVec.eq_of_toNat_eq
    have ha := a.isLt
    simp only [Int64.toBitVec_add, Int64.toBitVec_ofBitVec, BitVec.zeroExtend,
      BitVec.toNat_setWidth, BitVec.toNat_add]
    rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64),
      Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.add_mod, Nat.mod_eq_of_lt ha]
  refine byteStepCT_fetch_step hfd ?_
  kstep_clean_norm
  simp only [↓reduceIte, pcAt_setWidth32]
  by_cases heq : rf.get rs1 = rf.get rs2
  · simp only [beq_iff_eq.mpr heq, ↓reduceIte, hbranch, heven, Kraken.Effects.All]
    exact hTaken heq
  · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All, pcAt_add]
    exact hFall heq

/-! ## 2. `divsteps_swar_15` (`+0x00..+0xa8`, 168 B) Instruction Streams & Single-Step Lemma -/

def divstepsPrologueInsns : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .s0 .x0 (.int64 1)⟩)
  , (2, ⟨.LUI .gp (.int64 0x10)⟩)
  , (2, ⟨.ADDI .tp .x0 (.int64 8)⟩)
  , (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩) ]

noncomputable def divstepSwarStepInsns : List (Nat × Instr) :=
  [ (4, ⟨.SLLI .a3 .a2 31⟩), (4, ⟨.SRAI .a4 .a0 31⟩), (2, ⟨.SRAI .a3 .a3 31⟩)
  , (2, ⟨.AND .a4 .a4 .a3⟩), (2, ⟨.XOR .a0 .a0 .a4⟩), (2, ⟨.ADDI .a0 .a0 (.int64 (-1))⟩)
  , (4, ⟨.AND .a5 .s0 .a3⟩), (2, ⟨.AND .a3 .a3 .a1⟩), (2, ⟨.XOR .a3 .a3 .a4⟩)
  , (2, ⟨.SUB .a3 .a3 .a4⟩), (2, ⟨.XOR .a5 .a5 .a4⟩), (4, ⟨.XOR .s1 .a1 .a2⟩)
  , (2, ⟨.AND .s1 .s1 .a4⟩), (2, ⟨.XOR .a1 .a1 .s1⟩), (2, ⟨.ADD .a2 .a2 .a3⟩)
  , (2, ⟨.SRAI .a2 .a2 1⟩), (4, ⟨.SUB .a5 .a5 .a4⟩), (4, ⟨.XOR .a3 .s0 .gp⟩)
  , (2, ⟨.AND .a3 .a3 .a4⟩), (2, ⟨.XOR .s0 .s0 .a3⟩), (2, ⟨.ADD .gp .gp .a5⟩)
  , (2, ⟨.SLLI .s0 .s0 1⟩) ]

def divstepsUnpackInsns : List (Nat × Instr) :=
  [ (4, ⟨.LUI .a5 (.int64 0x60000)⟩), (2, ⟨.LUI .a4 (.int64 6)⟩)
  , (4, ⟨.ADD .a3 .s0 .a4⟩), (2, ⟨.SLLI .a3 .a3 16⟩), (2, ⟨.SRLI .a3 .a3 16⟩)
  , (2, ⟨.SUB .a3 .a3 .a4⟩), (2, ⟨.SUB .s0 .s0 .a3⟩), (2, ⟨.ADD .s0 .s0 .a5⟩)
  , (2, ⟨.SRLI .s0 .s0 16⟩), (2, ⟨.SUB .s0 .s0 .a4⟩), (2, ⟨.ADD .a5 .x0 .gp⟩)
  , (2, ⟨.SLLI .a5 .a5 16⟩), (2, ⟨.SRAI .a5 .a5 16⟩), (4, ⟨.SUB .s1 .gp .a5⟩)
  , (2, ⟨.SRAI .s1 .s1 16⟩) ]

noncomputable def divstepsNPrologueInsns : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .sp .sp (.int64 (-16))⟩), (2, ⟨.SW .ra ⟨.sp, .int64 0⟩⟩) ]

def divstepsNSave1Insns : List (Nat × Instr) :=
  [ (2, ⟨.ADD .x26 .x0 .a3⟩), (2, ⟨.ADD .x27 .x0 .s0⟩)
  , (2, ⟨.ADD .t0 .x0 .a5⟩), (2, ⟨.ADD .t1 .x0 .s1⟩) ]

noncomputable def divstepsNMatMulInsns : List (Nat × Instr) :=
  [ (4, ⟨.MUL .a4 .a3 .x26⟩), (4, ⟨.MUL .gp .s0 .t0⟩)
  , (4, ⟨.MUL .tp .a3 .x27⟩), (4, ⟨.MUL .a1 .s0 .t1⟩)
  , (2, ⟨.ADD .a4 .a4 .gp⟩), (2, ⟨.ADD .tp .tp .a1⟩)
  , (4, ⟨.MUL .gp .a5 .x27⟩), (4, ⟨.MUL .t1 .s1 .t1⟩)
  , (4, ⟨.MUL .a1 .a5 .x26⟩), (4, ⟨.MUL .t0 .s1 .t0⟩)
  , (2, ⟨.ADD .t1 .t1 .gp⟩), (2, ⟨.ADD .t0 .t0 .a1⟩)
  , (2, ⟨.ADD .s0 .x0 .a4⟩), (2, ⟨.ADD .s1 .x0 .tp⟩)
  , (2, ⟨.LW .ra ⟨.sp, .int64 0⟩⟩), (2, ⟨.ADDI .sp .sp (.int64 16)⟩) ]

private def blockHalves : List (Nat × Instr) → Nat
  | [] => 0
  | (sz, _) :: tl => sz / 2 + blockHalves tl

private theorem checkHalfInsnStream_append_split {hs : List (BitVec 16)}
    {b1 b2 : List (Nat × Instr)} (h : checkHalfInsnStream hs (b1 ++ b2) = true) :
    checkHalfInsnStream hs b1 = true ∧
    checkHalfInsnStream (hs.drop (blockHalves b1)) b2 = true := by
  induction b1 generalizing hs with
  | nil => exact ⟨by cases hs <;> rfl, by simpa [blockHalves] using h⟩
  | cons hd rest ih =>
    rcases hd with ⟨sz, ins⟩
    cases hs with
    | nil => cases h
    | cons lo tl =>
      match sz, h with
      | 2, h =>
        simp only [List.cons_append, checkHalfInsnStream, Bool.and_eq_true] at h ⊢
        obtain ⟨h1, h2⟩ := ih h.2
        exact ⟨⟨h.1, h1⟩, by rwa [blockHalves, show 2 / 2 = 1 from rfl, Nat.add_comm 1,
          List.drop_succ_cons]⟩
      | 4, h =>
        cases tl with
        | nil => cases h
        | cons hi tl2 =>
          simp only [List.cons_append, checkHalfInsnStream, Bool.and_eq_true] at h ⊢
          obtain ⟨h1, h2⟩ := ih h.2
          exact ⟨⟨h.1, h1⟩, by rwa [blockHalves, show 4 / 2 = 2 from rfl, Nat.add_comm 2,
            List.drop_succ_cons, List.drop_succ_cons]⟩
      | 0, h | 1, h | 3, h | _ + 5, h => cases h

private theorem divsteps_all_stream_ok :
    checkHalfInsnStream (wordsToHalfwords sharedDivstepsWords)
      (divstepsPrologueInsns ++ (divstepSwarStepInsns ++
        ([(4, ⟨.ADDI .tp .tp (.int64 (-1))⟩)] ++ ([(4, ⟨.BEQ .tp .x0 (.int64 62)⟩)] ++
          (divstepSwarStepInsns ++ ([(2, ⟨.JAL .x0 (.int64 (-120))⟩)] ++
            (divstepsUnpackInsns ++ ([(2, ⟨.JALR .x0 .ra (.int64 0)⟩)] ++
              (divstepsNPrologueInsns ++ ([(2, ⟨.JAL .ra (.int64 (-172))⟩)] ++
                (divstepsNSave1Insns ++ ([(2, ⟨.JAL .ra (.int64 (-182))⟩)] ++
                  (divstepsNMatMulInsns ++ [(2, ⟨.JALR .x0 .ra (.int64 0)⟩)]))))))))))))) =
      true := by
  decide +kernel

private theorem divsteps_streams_ok :
    checkHalfInsnStream (wordsToHalfwords sharedDivstepsWords) divstepsPrologueInsns = true ∧
    checkHalfInsnStream ((wordsToHalfwords sharedDivstepsWords).drop 4) divstepSwarStepInsns =
      true ∧
    checkHalfInsnStream ((wordsToHalfwords sharedDivstepsWords).drop 32)
      [(4, ⟨.ADDI .tp .tp (.int64 (-1))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords sharedDivstepsWords).drop 34)
      [(4, ⟨.BEQ .tp .x0 (.int64 62)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords sharedDivstepsWords).drop 36) divstepSwarStepInsns =
      true ∧
    checkHalfInsnStream ((wordsToHalfwords sharedDivstepsWords).drop 64)
      [(2, ⟨.JAL .x0 (.int64 (-120))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords sharedDivstepsWords).drop 65) divstepsUnpackInsns =
      true ∧
    checkHalfInsnStream ((wordsToHalfwords sharedDivstepsWords).drop 83)
      [(2, ⟨.JALR .x0 .ra (.int64 0)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords sharedDivstepsWords).drop 84) divstepsNPrologueInsns =
      true ∧
    checkHalfInsnStream ((wordsToHalfwords sharedDivstepsWords).drop 86)
      [(2, ⟨.JAL .ra (.int64 (-172))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords sharedDivstepsWords).drop 87) divstepsNSave1Insns =
      true ∧
    checkHalfInsnStream ((wordsToHalfwords sharedDivstepsWords).drop 91)
      [(2, ⟨.JAL .ra (.int64 (-182))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords sharedDivstepsWords).drop 92) divstepsNMatMulInsns =
      true ∧
    checkHalfInsnStream ((wordsToHalfwords sharedDivstepsWords).drop 116)
      [(2, ⟨.JALR .x0 .ra (.int64 0)⟩)] = true := by
  obtain ⟨h0, r⟩ := checkHalfInsnStream_append_split divsteps_all_stream_ok
  obtain ⟨h1, r⟩ := checkHalfInsnStream_append_split r
  obtain ⟨h2, r⟩ := checkHalfInsnStream_append_split r
  obtain ⟨h3, r⟩ := checkHalfInsnStream_append_split r
  obtain ⟨h4, r⟩ := checkHalfInsnStream_append_split r
  obtain ⟨h5, r⟩ := checkHalfInsnStream_append_split r
  obtain ⟨h6, r⟩ := checkHalfInsnStream_append_split r
  obtain ⟨h7, r⟩ := checkHalfInsnStream_append_split r
  obtain ⟨h8, r⟩ := checkHalfInsnStream_append_split r
  obtain ⟨h9, r⟩ := checkHalfInsnStream_append_split r
  obtain ⟨h10, r⟩ := checkHalfInsnStream_append_split r
  obtain ⟨h11, r⟩ := checkHalfInsnStream_append_split r
  obtain ⟨h12, h13⟩ := checkHalfInsnStream_append_split r
  simp only [List.drop_drop, blockHalves, divstepsPrologueInsns, divstepSwarStepInsns,
    divstepsUnpackInsns, divstepsNPrologueInsns, divstepsNSave1Insns, divstepsNMatMulInsns]
    at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

def divstepSwarStepLeak (base : BitVec 32) (pcOff : Nat) : LeakTrace 32 :=
  [ .fetch (base + BitVec.ofNat 32 pcOff) 4, .fetch (base + BitVec.ofNat 32 (pcOff + 4)) 4
  , .fetch (base + BitVec.ofNat 32 (pcOff + 8)) 2, .fetch (base + BitVec.ofNat 32 (pcOff + 10)) 2
  , .fetch (base + BitVec.ofNat 32 (pcOff + 12)) 2, .fetch (base + BitVec.ofNat 32 (pcOff + 14)) 2
  , .fetch (base + BitVec.ofNat 32 (pcOff + 16)) 4, .fetch (base + BitVec.ofNat 32 (pcOff + 20)) 2
  , .fetch (base + BitVec.ofNat 32 (pcOff + 22)) 2, .fetch (base + BitVec.ofNat 32 (pcOff + 24)) 2
  , .fetch (base + BitVec.ofNat 32 (pcOff + 26)) 2, .fetch (base + BitVec.ofNat 32 (pcOff + 28)) 4
  , .fetch (base + BitVec.ofNat 32 (pcOff + 32)) 2, .fetch (base + BitVec.ofNat 32 (pcOff + 34)) 2
  , .fetch (base + BitVec.ofNat 32 (pcOff + 36)) 2, .fetch (base + BitVec.ofNat 32 (pcOff + 38)) 2
  , .fetch (base + BitVec.ofNat 32 (pcOff + 40)) 4, .fetch (base + BitVec.ofNat 32 (pcOff + 44)) 4
  , .fetch (base + BitVec.ofNat 32 (pcOff + 48)) 2, .fetch (base + BitVec.ofNat 32 (pcOff + 50)) 2
  , .fetch (base + BitVec.ofNat 32 (pcOff + 52)) 2, .fetch (base + BitVec.ofNat 32 (pcOff + 54)) 2 ]

noncomputable def divstepsLoopLeak (base : BitVec 32) : Nat → LeakTrace 32
  | 0 => []
  | 1 => divstepSwarStepLeak base 8 ++
      [.fetch (base + 64#32) 4, .fetch (base + 68#32) 4, .branch true]
  | k + 2 => divstepSwarStepLeak base 8 ++
      [.fetch (base + 64#32) 4, .fetch (base + 68#32) 4, .branch false] ++
      divstepSwarStepLeak base 72 ++
      [.fetch (base + 128#32) 2, .jump] ++
      divstepsLoopLeak base (k + 1)

noncomputable def divstepsSwar15Leak (base ra : BitVec 32) : LeakTrace 32 :=
  [ .fetch base 2, .fetch (base + 2#32) 2, .fetch (base + 4#32) 2, .fetch (base + 6#32) 2 ] ++
  divstepsLoopLeak base 8 ++
  [ .fetch (base + 130#32) 4, .fetch (base + 134#32) 2, .fetch (base + 136#32) 4
  , .fetch (base + 140#32) 2, .fetch (base + 142#32) 2, .fetch (base + 144#32) 2
  , .fetch (base + 146#32) 2, .fetch (base + 148#32) 2, .fetch (base + 150#32) 2
  , .fetch (base + 152#32) 2, .fetch (base + 154#32) 2, .fetch (base + 156#32) 2
  , .fetch (base + 158#32) 2, .fetch (base + 160#32) 4, .fetch (base + 164#32) 2
  , .fetch (base + 166#32) 2, .jalr ra ]

noncomputable def divstepsNLeak (base sp ra : BitVec 32) : LeakTrace 32 :=
  [ .fetch (base + 168#32) 2, .fetch (base + 170#32) 2, .store (sp + (-16#32)) .W32
  , .fetch (base + 172#32) 2, .jump ] ++
  divstepsSwar15Leak base (base + 174#32) ++
  [ .fetch (base + 174#32) 2, .fetch (base + 176#32) 2, .fetch (base + 178#32) 2
  , .fetch (base + 180#32) 2, .fetch (base + 182#32) 2, .jump ] ++
  divstepsSwar15Leak base (base + 184#32) ++
  [ .fetch (base + 184#32) 4, .fetch (base + 188#32) 4, .fetch (base + 192#32) 4
  , .fetch (base + 196#32) 4, .fetch (base + 200#32) 2, .fetch (base + 202#32) 2
  , .fetch (base + 204#32) 4, .fetch (base + 208#32) 4, .fetch (base + 212#32) 4
  , .fetch (base + 216#32) 4, .fetch (base + 220#32) 2, .fetch (base + 222#32) 2
  , .fetch (base + 224#32) 2, .fetch (base + 226#32) 2
  , .fetch (base + 228#32) 2, .load (sp + (-16#32)) .W32
  , .fetch (base + 230#32) 2, .fetch (base + 232#32) 2, .jalr ra ]

private def isSavedReg (r : Reg) : Prop :=
  r = .ra ∨ r = .sp ∨ r = .t0 ∨ r = .t1 ∨ r = .t2 ∨ r = .x26 ∨ r = .x27

private theorem sl_divstepSwarStep {base : BitVec 32} {pcOff : Nat}
    {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32} {tr : LeakTrace 32}
    {st : SwarRegState} {Q : MachineStateCT 32 → Prop}
    (ha0 : rf.get .a0 = st.m) (ha1 : rf.get .a1 = st.f0) (ha2 : rf.get .a2 = st.g0)
    (hs0 : rf.get .s0 = st.uv) (hgp : rf.get .gp = st.qr)
    (hcont : ∀ rf' : RegFile 32,
      let st' := divstep2SwarStep st
      rf'.get .a0 = st'.m → rf'.get .a1 = st'.f0 → rf'.get .a2 = st'.g0 →
      rf'.get .s0 = st'.uv → rf'.get .gp = st'.qr →
      (∀ r : Reg, r ≠ .a0 → r ≠ .a1 → r ≠ .a2 → r ≠ .a3 → r ≠ .a4 → r ≠ .a5 →
        r ≠ .s0 → r ≠ .s1 → r ≠ .gp → rf'.get r = rf.get r) →
      Q ⟨⟨⟨rf', dm, csrs⟩, pcAt base (pcOff + 56)⟩, tr ++ divstepSwarStepLeak base pcOff⟩) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base pcOff⟩, tr⟩ divstepSwarStepInsns Q := by
  let a3v := (st.g0 <<< 31).sshiftRight 31
  let a4v := (st.m.sshiftRight 31) &&& a3v
  let m' := (st.m ^^^ a4v) + BitVec.ofInt 32 (-1)
  let a5_uv := ((st.uv &&& a3v) ^^^ a4v) - a4v
  let a5_fg := ((st.f0 &&& a3v) ^^^ a4v) - a4v
  let f0' := st.f0 ^^^ ((st.f0 ^^^ st.g0) &&& a4v)
  let g0' := (st.g0 + a5_fg).sshiftRight 1
  let uv_mid := st.uv ^^^ ((st.uv ^^^ st.qr) &&& a4v)
  unfold divstepSwarStepInsns
  refine sl_slli (by decide) (v := st.g0 <<< 31) (by rw [ha2]) ?_
  rintro _ rfl
  refine sl_srai (by decide) (v := st.m.sshiftRight 31) (by rg; simp only [ha0]) ?_
  rintro _ rfl
  refine sl_srai (by decide) (v := a3v) (by rg; rfl) ?_
  rintro _ rfl
  refine sl_and (v := a4v) (by rg; rfl) ?_
  rintro _ rfl
  refine sl_xor (v := st.m ^^^ a4v) (by rg; simp only [ha0]) ?_
  rintro _ rfl
  refine sl_addi (v := m') (by rg; rfl) ?_
  rintro _ rfl
  refine sl_and (v := st.uv &&& a3v) (by rg; simp only [hs0]) ?_
  rintro _ rfl
  refine sl_and (v := st.f0 &&& a3v) (by rg; simp only [ha1, BitVec.and_comm]) ?_
  rintro _ rfl
  refine sl_xor (v := (st.f0 &&& a3v) ^^^ a4v) (by rg) ?_
  rintro _ rfl
  refine sl_sub (v := a5_fg) (by rg; rfl) ?_
  rintro _ rfl
  refine sl_xor (v := (st.uv &&& a3v) ^^^ a4v) (by rg) ?_
  rintro _ rfl
  refine sl_xor (v := st.f0 ^^^ st.g0) (by rg; simp only [ha1, ha2]) ?_
  rintro _ rfl
  refine sl_and (v := (st.f0 ^^^ st.g0) &&& a4v) (by rg) ?_
  rintro _ rfl
  refine sl_xor (v := f0') (by rg; simp only [ha1]; rfl) ?_
  rintro _ rfl
  refine sl_add (v := st.g0 + a5_fg) (by rg; simp only [ha2]) ?_
  rintro _ rfl
  refine sl_srai (by decide) (v := g0') (by rg; rfl) ?_
  rintro _ rfl
  refine sl_sub (v := a5_uv) (by rg; rfl) ?_
  rintro _ rfl
  refine sl_xor (v := st.uv ^^^ st.qr) (by rg; simp only [hs0, hgp]) ?_
  rintro _ rfl
  refine sl_and (v := (st.uv ^^^ st.qr) &&& a4v) (by rg) ?_
  rintro _ rfl
  refine sl_xor (v := uv_mid) (by rg; simp only [hs0]; rfl) ?_
  rintro _ rfl
  refine sl_add (v := st.qr + a5_uv) (by rg; simp only [hgp]) ?_
  rintro _ rfl
  refine sl_slli (by decide) (v := uv_mid <<< 1) (by rg) ?_
  rintro _ rfl
  simp only [Nat.add_assoc, Nat.reduceAdd, List.append_assoc, List.cons_append, List.nil_append]
  refine execStraightLineCT_nil ?_
  simpa only [divstepSwarStepLeak, List.append_assoc, List.cons_append, List.nil_append] using
    hcont _ (by rg; rfl) (by rg; rfl) (by rg; rfl) (by rg; rfl) (by rg; rfl)
      (fun r h0 h1 h2 h3 h4 h5 hs0' hs1' hgp' => by
        simp only [RegFile.get_set_of_ne, h0.symm, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm,
          hs0'.symm, hs1'.symm, hgp'.symm, ne_eq, not_false_eq_true])

private theorem divstep2SwarN_step_comm (n : Nat) (s : SwarRegState) :
    divstep2SwarStep (divstep2SwarN n s) = divstep2SwarN (n + 1) s := by
  induction n generalizing s with
  | zero => simp only [divstep2SwarN]
  | succ n ih =>
    rw [divstep2SwarN, divstep2SwarN]
    exact ih (divstep2SwarStep s)

private theorem divsteps_swar_15_ct_aux (n15 : Nat) (hn15 : n15 = 15)
    {base ra m f0 g0 : BitVec 32}
    {rf0 : RegFile 32} {dm0 : Mem 32} {csrs0 : CsrFile 32} {tr0 : LeakTrace 32}
    (hfit : base.toNat + 236 ≤ 2 ^ 32) (hbaseEven : base.toNat % 2 = 0)
    (ha0 : rf0.get .a0 = m) (ha1 : rf0.get .a1 = f0) (ha2 : rf0.get .a2 = g0)
    (hra : rf0.get .ra = ra) (hraEven : ra.getLsbD 0 = false) :
    let res := divstepsSwarHalf n15 m f0 g0
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedDivstepsImg base)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ st.ms.data.dmem = dm0 ∧
        st.ms.data.csrs = csrs0 ∧
        st.ms.data.regs.get .a0 = res.m ∧ st.ms.data.regs.get .a1 = res.f0 ∧
        st.ms.data.regs.get .a2 = res.g0 ∧ st.ms.data.regs.get .a3 = res.u ∧
        st.ms.data.regs.get .s0 = res.v ∧ st.ms.data.regs.get .a5 = res.q ∧
        st.ms.data.regs.get .s1 = res.r ∧
        (∀ r : Reg, isSavedReg r → st.ms.data.regs.get r = rf0.get r) ∧
        st.leak = tr0 ++ divstepsSwar15Leak base ra)
      ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt base 0⟩, tr0⟩ := by
  have hfit' : base.toNat + 4 * sharedDivstepsWords.length ≤ 2 ^ 32 := by
    rw [sharedDivstepsWords_length]
    omega
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, _⟩ := divsteps_streams_ok
  have hproChk := checkStraightLineBlock_of_halfStream (h0 := 0) hfit' hbaseEven hs0
  have hs1Chk := checkStraightLineBlock_of_halfStream (h0 := 4) hfit' hbaseEven hs1
  have hdecChk := checkStraightLineBlock_of_halfStream (h0 := 32) hfit' hbaseEven hs2
  have hbeqFd := fetchDecode_of_halfStream_single (h0 := 34) hfit' hbaseEven hs3
  have hs2Chk := checkStraightLineBlock_of_halfStream (h0 := 36) hfit' hbaseEven hs4
  have hjalFd := fetchDecode_of_halfStream_single (h0 := 64) hfit' hbaseEven hs5
  have hunpChk := checkStraightLineBlock_of_halfStream (h0 := 65) hfit' hbaseEven hs6
  have hretFd := fetchDecode_of_halfStream_single (h0 := 83) hfit' hbaseEven hs7
  let st0 : SwarRegState := ⟨m, f0, g0, 0x00000001#32, 0x00010000#32⟩
  let st15 : SwarRegState := divstep2SwarN n15 st0
  refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hproChk
    (Q := fun st =>
      st.ms.pc = pcAt base 8 ∧ st.ms.data.dmem = dm0 ∧ st.ms.data.csrs = csrs0 ∧
      st.ms.data.regs.get .a0 = m ∧ st.ms.data.regs.get .a1 = f0 ∧ st.ms.data.regs.get .a2 = g0 ∧
      st.ms.data.regs.get .s0 = 0x00000001#32 ∧ st.ms.data.regs.get .gp = 0x00010000#32 ∧
      st.ms.data.regs.get .tp = 8#32 ∧
      (∀ r, isSavedReg r → st.ms.data.regs.get r = rf0.get r) ∧
      st.leak = tr0 ++ [.fetch base 2, .fetch (base + 2#32) 2, .fetch (base + 4#32) 2,
        .fetch (base + 6#32) 2]) ?_) ?_
  · unfold divstepsPrologueInsns
    refine sl_addi (v := 1#32) (by rw [RegFile.get_x0, BitVec.zero_add]; rfl) ?_
    rintro _ rfl
    refine sl_lui (v := 0x00010000#32) rfl ?_
    rintro _ rfl
    refine sl_addi (v := 8#32) (by rw [RegFile.get_x0, BitVec.zero_add]; rfl) ?_
    rintro _ rfl
    refine sl_addi (v := 0#32) (by rw [RegFile.get_x0, BitVec.zero_add]; rfl) ?_
    rintro _ rfl
    refine execStraightLineCT_nil ⟨rfl, rfl, rfl, by rg; exact ha0, by rg; exact ha1,
      by rg; exact ha2, by rg, by rg, by rg,
      fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rg,
      by simp only [BitVec.add_zero, List.append_assoc, List.cons_append, List.nil_append]⟩
  · rintro ⟨⟨⟨rfL, dmL, csrsL⟩, _⟩, trL⟩
      ⟨rfl, rfl, rfl, hLa0, hLa1, hLa2, hLs0, hLgp, hLtp, hLoth, hLtr⟩
    dsimp only at hLa0 hLa1 hLa2 hLs0 hLgp hLtp hLoth hLtr
    let loopInv : Nat × LeakTrace 32 → MachineStateCT 32 → Prop := fun g s =>
      1 ≤ g.1 ∧ g.1 ≤ 8 ∧
      let st := divstep2SwarN (2 * (8 - g.1)) st0
      s.ms.pc = pcAt base 8 ∧ s.ms.data.dmem = dmL ∧ s.ms.data.csrs = csrsL ∧
      s.ms.data.regs.get .a0 = st.m ∧ s.ms.data.regs.get .a1 = st.f0 ∧
      s.ms.data.regs.get .a2 = st.g0 ∧ s.ms.data.regs.get .s0 = st.uv ∧
      s.ms.data.regs.get .gp = st.qr ∧ s.ms.data.regs.get .tp = BitVec.ofNat 32 g.1 ∧
      (∀ r, isSavedReg r → s.ms.data.regs.get r = rf0.get r) ∧ s.leak = g.2
    let onExit : Nat × LeakTrace 32 → MachineStateCT 32 → Prop := fun g s =>
      s.ms.pc = pcAt base 130 ∧ s.ms.data.dmem = dmL ∧ s.ms.data.csrs = csrsL ∧
      s.ms.data.regs.get .a0 = st15.m ∧ s.ms.data.regs.get .a1 = st15.f0 ∧
      s.ms.data.regs.get .a2 = st15.g0 ∧ s.ms.data.regs.get .s0 = st15.uv ∧
      s.ms.data.regs.get .gp = st15.qr ∧
      (∀ r, isSavedReg r → s.ms.data.regs.get r = rf0.get r) ∧
      s.leak = g.2 ++ divstepsLoopLeak base g.1
    have hLoopStep : ∀ g st, loopInv g st →
        Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedDivstepsImg base)
          (LoopPost loopInv onExit (InvImage (· < ·) Prod.fst) g) st := by
      rintro ⟨rem, trG⟩ ⟨⟨⟨rf, dm, csrs⟩, _⟩, tr⟩
        ⟨hge1, hle8, rfl, rfl, rfl, ha0i, ha1i, ha2i, hs0i, hgpi, htpi, hothi, rfl⟩
      dsimp only at ha0i ha1i ha2i hs0i hgpi htpi hothi
      let stA := divstep2SwarN (2 * (8 - rem)) st0
      let stB := divstep2SwarStep stA
      refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hs1Chk
        (Q := fun s1 =>
          s1.ms.pc = pcAt base 64 ∧ s1.ms.data.dmem = dm ∧ s1.ms.data.csrs = csrs ∧
          s1.ms.data.regs.get .a0 = stB.m ∧ s1.ms.data.regs.get .a1 = stB.f0 ∧
          s1.ms.data.regs.get .a2 = stB.g0 ∧ s1.ms.data.regs.get .s0 = stB.uv ∧
          s1.ms.data.regs.get .gp = stB.qr ∧ s1.ms.data.regs.get .tp = BitVec.ofNat 32 rem ∧
          (∀ r, isSavedReg r → s1.ms.data.regs.get r = rf0.get r) ∧
          s1.leak = tr ++ divstepSwarStepLeak base 8) ?_) ?_
      · exact sl_divstepSwarStep ha0i ha1i ha2i hs0i hgpi fun _ h0 h1 h2 hs0' hgp' ho1 =>
          ⟨rfl, rfl, rfl, h0, h1, h2, hs0', hgp',
            (ho1 .tp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)).trans htpi,
            fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact (ho1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide)).trans (hothi _ (by simp [isSavedReg])), rfl⟩
      · rintro ⟨⟨⟨rf1, dm1, csrs1⟩, _⟩, tr1⟩
          ⟨rfl, rfl, rfl, h1a0, h1a1, h1a2, h1s0, h1gp, h1tp, h1o, h1tr⟩
        dsimp only at h1a0 h1a1 h1a2 h1s0 h1gp h1tp h1o h1tr
        have hremSub : BitVec.ofNat 32 rem + (-1 : Int64).toBitVec.setWidth 32 =
            BitVec.ofNat 32 (rem - 1) := by
          have h8 : rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 ∨ rem = 5 ∨ rem = 6 ∨ rem = 7 ∨
            rem = 8 := by omega
          rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hdecChk
          (Q := fun s2 =>
            s2.ms.pc = pcAt base 68 ∧ s2.ms.data.dmem = dm1 ∧ s2.ms.data.csrs = csrs1 ∧
            s2.ms.data.regs.get .a0 = stB.m ∧ s2.ms.data.regs.get .a1 = stB.f0 ∧
            s2.ms.data.regs.get .a2 = stB.g0 ∧ s2.ms.data.regs.get .s0 = stB.uv ∧
            s2.ms.data.regs.get .gp = stB.qr ∧
            s2.ms.data.regs.get .tp = BitVec.ofNat 32 (rem - 1) ∧
            (∀ r, isSavedReg r → s2.ms.data.regs.get r = rf0.get r) ∧
            s2.leak = tr1 ++ [.fetch (base + 64#32) 4]) ?_) ?_
        · refine sl_addi (v := BitVec.ofNat 32 (rem - 1)) (by rw [h1tp, hremSub]) ?_
          rintro _ rfl
          exact execStraightLineCT_nil ⟨rfl, rfl, rfl, by rg; exact h1a0, by rg; exact h1a1,
            by rg; exact h1a2, by rg; exact h1s0, by rg; exact h1gp, by rg,
              fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                (rg; exact h1o _ (by simp [isSavedReg])), rfl⟩
        · rintro ⟨⟨⟨rf2, dm2, csrs2⟩, _⟩, tr2⟩
            ⟨rfl, rfl, rfl, h2a0, h2a1, h2a2, h2s0, h2gp, h2tp, h2o, h2tr⟩
          dsimp only at h2a0 h2a1 h2a2 h2s0 h2gp h2tp h2o h2tr
          refine byteStepCT_beq_step hbeqFd (tgtOff := 130) (by rw [BitVec.add_assoc]; rfl)
            (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
            (fun heq => .done _ (.break ?_)) (fun hne => ?_)
          · have hrem1 : rem = 1 := by
              rw [h2tp, RegFile.get_x0] at heq
              have hn := congrArg BitVec.toNat heq
              simp only [BitVec.toNat_ofNat] at hn
              omega
            have h15 : stB = st15 := by
              change divstep2SwarStep (divstep2SwarN (2 * (8 - rem)) st0) = divstep2SwarN n15 st0
              rw [divstep2SwarN_step_comm]
              exact congrArg (fun k => divstep2SwarN k st0) (by omega)
            rw [h15] at h2a0 h2a1 h2a2 h2s0 h2gp
            refine ⟨rfl, rfl, rfl, h2a0, h2a1, h2a2, h2s0, h2gp, h2o, ?_⟩
            dsimp only
            rw [hrem1, h2tr, h1tr]
            simp only [divstepsLoopLeak, List.append_assoc, List.cons_append, List.nil_append]
          · have hrem2 : rem ≥ 2 := by
              by_cases h1 : rem = 1
              · rw [h1, Nat.sub_self] at h2tp
                rw [h2tp, RegFile.get_x0] at hne
                exact absurd rfl hne
              · omega
            let stC := divstep2SwarStep stB
            refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hs2Chk
              (Q := fun s3 =>
                s3.ms.pc = pcAt base 128 ∧ s3.ms.data.dmem = dm2 ∧ s3.ms.data.csrs = csrs2 ∧
                s3.ms.data.regs.get .a0 = stC.m ∧ s3.ms.data.regs.get .a1 = stC.f0 ∧
                s3.ms.data.regs.get .a2 = stC.g0 ∧ s3.ms.data.regs.get .s0 = stC.uv ∧
                s3.ms.data.regs.get .gp = stC.qr ∧
                s3.ms.data.regs.get .tp = BitVec.ofNat 32 (rem - 1) ∧
                (∀ r, isSavedReg r → s3.ms.data.regs.get r = rf0.get r) ∧
                s3.leak = tr2 ++ [.fetch (base + 68#32) 4, .branch false] ++
                  divstepSwarStepLeak base 72) ?_) ?_
            · exact sl_divstepSwarStep h2a0 h2a1 h2a2 h2s0 h2gp fun _ h0 h1 h2 hs0' hgp' ho3 =>
                ⟨rfl, rfl, rfl, h0, h1, h2, hs0', hgp',
                  (ho3 .tp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide)).trans h2tp,
                  (fun r (hr : isSavedReg r) => by
                    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                      exact (ho3 _ (by decide) (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide) (by decide)).trans
                          (h2o _ (by simp [isSavedReg]))), rfl⟩
            · rintro ⟨⟨⟨rf3, dm3, csrs3⟩, _⟩, tr3⟩
                ⟨rfl, rfl, rfl, h3a0, h3a1, h3a2, h3s0, h3gp, h3tp, h3o, h3tr⟩
              dsimp only at h3a0 h3a1 h3a2 h3s0 h3gp h3tp h3o h3tr
              refine byteStepCT_jal_step hjalFd (tgtOff := 8) (by rw [BitVec.add_assoc]; rfl)
                (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ?_
              have hstCeq : stC = divstep2SwarN (2 * (8 - (rem - 1))) st0 := by
                rw [show 2 * (8 - (rem - 1)) = 2 * (8 - rem) + 1 + 1 by omega,
                  ← divstep2SwarN_step_comm, ← divstep2SwarN_step_comm]
              rw [hstCeq] at h3a0 h3a1 h3a2 h3s0 h3gp
              refine .done _ (.loop (rem - 1, tr3 ++ [.fetch (base + 128#32) 2, .jump])
                ⟨by omega, by omega, rfl, rfl, rfl, by rg; exact h3a0, by rg; exact h3a1,
                  by rg; exact h3a2, by rg; exact h3s0, by rg; exact h3gp, by rg; exact h3tp,
                  fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                    (rg; exact h3o _ (by simp [isSavedReg])), rfl⟩
                (by change rem - 1 < rem; omega) ?_)
              rintro s ⟨hs0', hs1', hs2', ha0', ha1', ha2', hs0v', hgp', ho', htr'⟩
              refine ⟨hs0', hs1', hs2', ha0', ha1', ha2', hs0v', hgp', ho', ?_⟩
              dsimp only at htr' ⊢
              rw [htr', h3tr, h2tr, h1tr]
              obtain ⟨k, rfl⟩ : ∃ k, rem = k + 2 := ⟨rem - 2, by omega⟩
              rw [show k + 2 - 1 = k + 1 from rfl]
              simp only [divstepsLoopLeak, List.append_assoc, List.cons_append, List.nil_append]
    have hLoopAll := tailrec_loop
      (initial := (⟨⟨⟨rfL, dmL, csrsL⟩, pcAt base 8⟩, trL⟩ : MachineStateCT 32))
      (Ghost := Nat × LeakTrace 32) loopInv onExit
      (InvImage (· < ·) Prod.fst) (InvImage.wf Prod.fst Nat.lt_wfRel.wf) (8, trL)
      ⟨by omega, by omega, rfl, rfl, rfl, hLa0, hLa1, hLa2, hLs0, hLgp, hLtp, hLoth, rfl⟩
      hLoopStep (fun _ h => h)
    refine eventually_trans _ _ _ _ hLoopAll ?_
    rintro ⟨⟨⟨rfE, dmE, csrsE⟩, _⟩, trE⟩ ⟨rfl, rfl, rfl, hEa0, hEa1, hEa2, hEs0, hEgp, hEoth, hEtr⟩
    dsimp only at hEa0 hEa1 hEa2 hEs0 hEgp hEoth hEtr
    let uvU := unpackBiasedUV st15.uv
    let qrU := unpackSignedQR st15.qr
    refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hunpChk
      (Q := fun sU =>
        sU.ms.pc = pcAt base 166 ∧ sU.ms.data.dmem = dmE ∧ sU.ms.data.csrs = csrsE ∧
        sU.ms.data.regs.get .a0 = st15.m ∧ sU.ms.data.regs.get .a1 = st15.f0 ∧
        sU.ms.data.regs.get .a2 = st15.g0 ∧ sU.ms.data.regs.get .a3 = uvU.1 ∧
        sU.ms.data.regs.get .s0 = uvU.2 ∧ sU.ms.data.regs.get .a5 = qrU.1 ∧
        sU.ms.data.regs.get .s1 = qrU.2 ∧
        (∀ r, isSavedReg r → sU.ms.data.regs.get r = rf0.get r) ∧
        sU.leak = trE ++
          [ .fetch (base + 130#32) 4, .fetch (base + 134#32) 2, .fetch (base + 136#32) 4
          , .fetch (base + 140#32) 2, .fetch (base + 142#32) 2, .fetch (base + 144#32) 2
          , .fetch (base + 146#32) 2, .fetch (base + 148#32) 2, .fetch (base + 150#32) 2
          , .fetch (base + 152#32) 2, .fetch (base + 154#32) 2, .fetch (base + 156#32) 2
          , .fetch (base + 158#32) 2, .fetch (base + 160#32) 4, .fetch (base + 164#32) 2 ]) ?_) ?_
    · unfold divstepsUnpackInsns
      refine sl_lui (v := 0x60000000#32) rfl ?_
      rintro _ rfl
      refine sl_lui (v := 0x00006000#32) rfl ?_
      rintro _ rfl
      refine sl_add (v := st15.uv + 0x00006000#32) (by rg; simp only [hEs0]) ?_
      rintro _ rfl
      refine sl_slli (by decide) (v := (st15.uv + 0x00006000#32) <<< 16) (by rg) ?_
      rintro _ rfl
      refine sl_srli (by decide) (v := ((st15.uv + 0x00006000#32) <<< 16) >>> 16) (by rg)
        ?_
      rintro _ rfl
      refine sl_sub (v := uvU.1) (by rg; rfl) ?_
      rintro _ rfl
      refine sl_sub (v := st15.uv - uvU.1) (by rg; simp only [hEs0]) ?_
      rintro _ rfl
      refine sl_add (v := (st15.uv - uvU.1) + 0x60000000#32) (by rg) ?_
      rintro _ rfl
      refine sl_srli (by decide) (v := ((st15.uv - uvU.1) + 0x60000000#32) >>> 16) (by rg)
        ?_
      rintro _ rfl
      refine sl_sub (v := uvU.2) (by rg; rfl) ?_
      rintro _ rfl
      refine sl_add (v := st15.qr) (by rg; simp only [hEgp]) ?_
      rintro _ rfl
      refine sl_slli (by decide) (v := st15.qr <<< 16) (by rg) ?_
      rintro _ rfl
      refine sl_srai (by decide) (v := qrU.1) (by rg; rfl) ?_
      rintro _ rfl
      refine sl_sub (v := st15.qr - qrU.1) (by rg; simp only [hEgp]) ?_
      rintro _ rfl
      refine sl_srai (by decide) (v := qrU.2) (by rg; rfl) ?_
      rintro _ rfl
      refine execStraightLineCT_nil ⟨rfl, rfl, rfl, by rg; exact hEa0, by rg; exact hEa1,
        by rg; exact hEa2,
        by rg, by rg, by rg, by rg,
        fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (rg; exact hEoth _ (by simp [isSavedReg])),
        by simp only [List.append_assoc, List.cons_append, List.nil_append]⟩
    · rintro ⟨⟨⟨rfU, dmU, csrsU⟩, _⟩, trU⟩
        ⟨rfl, rfl, rfl, hUa0, hUa1, hUa2, hUa3, hUs0, hUa5, hUs1, hUo, hUtr⟩
      dsimp only at hUa0 hUa1 hUa2 hUa3 hUs0 hUa5 hUs1 hUo hUtr
      refine byteStepCT_jr_done hretFd (hUo .ra (Or.inl rfl) |>.trans hra) hraEven ?_
      refine ⟨rfl, rfl, rfl, hUa0, hUa1, hUa2, hUa3, hUs0, hUa5, hUs1, hUo, ?_⟩
      rw [hUtr, hEtr, hLtr]
      simp only [divstepsSwar15Leak, List.append_assoc, List.cons_append, List.nil_append]

theorem divsteps_swar_15_ct {base ra m f0 g0 : BitVec 32}
    {rf0 : RegFile 32} {dm0 : Mem 32} {csrs0 : CsrFile 32} {tr0 : LeakTrace 32}
    (hfit : base.toNat + 236 ≤ 2 ^ 32) (hbaseEven : base.toNat % 2 = 0)
    (ha0 : rf0.get .a0 = m) (ha1 : rf0.get .a1 = f0) (ha2 : rf0.get .a2 = g0)
    (hra : rf0.get .ra = ra) (hraEven : ra.getLsbD 0 = false) :
    let res := divstepsSwarHalf 15 m f0 g0
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedDivstepsImg base)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ st.ms.data.dmem = dm0 ∧
        st.ms.data.csrs = csrs0 ∧
        st.ms.data.regs.get .a0 = res.m ∧ st.ms.data.regs.get .a1 = res.f0 ∧
        st.ms.data.regs.get .a2 = res.g0 ∧ st.ms.data.regs.get .a3 = res.u ∧
        st.ms.data.regs.get .s0 = res.v ∧ st.ms.data.regs.get .a5 = res.q ∧
        st.ms.data.regs.get .s1 = res.r ∧
        (∀ r : Reg, r = .ra ∨ r = .sp ∨ r = .t0 ∨ r = .t1 ∨ r = .t2 ∨ r = .x26 ∨ r = .x27 →
          st.ms.data.regs.get r = rf0.get r) ∧
        st.leak = tr0 ++ divstepsSwar15Leak base ra)
      ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt base 0⟩, tr0⟩ :=
  divsteps_swar_15_ct_aux 15 rfl hfit hbaseEven ha0 ha1 ha2 hra hraEven

/-! ## 3. `divsteps_n` (`+0xa8..+0xec`, 68 B): 15+15 Composition & 30-Step Exactness -/

def divstepsN30OutK (k : Nat) (m f0 g0 : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let h1 := divstepsSwarHalf k m f0 g0
  let h2 := divstepsSwarHalf k h1.m h1.f0 h1.g0
  let u := h2.u * h1.u + h2.v * h1.q
  let v := h2.u * h1.v + h2.v * h1.r
  let q := h2.q * h1.u + h2.r * h1.q
  let r := h2.q * h1.v + h2.r * h1.r
  (h2.m, u, v, q, r)

abbrev divstepsN30Out (m f0 g0 : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  divstepsN30OutK 15 m f0 g0

private theorem divstep2SwarN_fg_mod (k r : Nat) (hkr : k + r ≤ 30) (s : DivstepState)
    (hm_lo : -(2 ^ 30 : Int) + ((k + r : Nat) : Int) ≤ s.m)
    (hm_hi : s.m ≤ (2 ^ 30 : Int) - ((k + r : Nat) : Int))
    (f0 g0 : BitVec 32)
    (hf0 : (f0.toNat : Int) % (2 ^ (k + r) : Int) = s.f % (2 ^ (k + r) : Int))
    (hg0 : (g0.toNat : Int) % (2 ^ (k + r) : Int) = s.g % (2 ^ (k + r) : Int)) :
    let s' := mDivstep2N k s
    let st' := divstep2SwarN k
      ⟨BitVec.ofInt 32 s.m, f0, g0, packUV s.mat.u s.mat.v, packQR s.mat.q s.mat.r⟩
    ((-(2 ^ 30 : Int)) + (r : Int) ≤ s'.m) ∧ s'.m ≤ (2 ^ 30 : Int) - (r : Int) ∧
    (st'.f0.toNat : Int) % (2 ^ r : Int) = s'.f % (2 ^ r : Int) ∧
    (st'.g0.toNat : Int) % (2 ^ r : Int) = s'.g % (2 ^ r : Int) := by
  induction k generalizing s f0 g0 with
  | zero =>
    simp only [Nat.zero_add, mDivstep2N, divstep2SwarN] at hm_lo hm_hi hf0 hg0 ⊢
    exact ⟨hm_lo, hm_hi, hf0, hg0⟩
  | succ k ih =>
    have hstep := divstep2SwarStep_preserves_pack s (k + 1 + r)
      (by omega) (by omega) (by omega) (by omega) f0 g0 hf0 hg0
    rcases hst : divstep2SwarStep ⟨BitVec.ofInt 32 s.m, f0, g0,
      packUV s.mat.u s.mat.v, packQR s.mat.q s.mat.r⟩ with ⟨m1, f1, g1, uv1, qr1⟩
    rw [hst] at hstep
    rcases hstep with ⟨hm1', hf1, hg1, huv1, hqr1⟩
    dsimp only at hm1' hf1 hg1 huv1 hqr1 ⊢
    have hm1 : -(2 ^ 30 : Int) + ((k + r : Nat) : Int) ≤ (mDivstep2Step s).m ∧
        (mDivstep2Step s).m ≤ (2 ^ 30 : Int) - ((k + r : Nat) : Int) := by
      clear hf0 hg0 hf1 hg1 hm1' huv1 hqr1 hst
      grind [mDivstep2Step]
    rw [mDivstep2N, divstep2SwarN, hst, hm1', huv1, hqr1]
    exact ih (by omega) (mDivstep2Step s) hm1.1 hm1.2 f1 g1
      (by simpa [show k + 1 + r - 1 = k + r by omega] using hf1)
      (by simpa [show k + 1 + r - 1 = k + r by omega] using hg1)

theorem divstepsN30Out_sound (m f g : Int)
    (hm_lo : -(2 ^ 30 : Int) + 30 ≤ m) (hm_hi : m ≤ (2 ^ 30 : Int) - 30)
    (f0 g0 : BitVec 32)
    (hf0 : (f0.toNat : Int) % (2 ^ 30 : Int) = f % (2 ^ 30 : Int))
    (hg0 : (g0.toNat : Int) % (2 ^ 30 : Int) = g % (2 ^ 30 : Int)) :
    let s30 := mDivstep2N 30 ⟨m, f, g, SwarMat.id⟩
    divstepsN30Out (BitVec.ofInt 32 m) f0 g0 =
      (BitVec.ofInt 32 s30.m, BitVec.ofInt 32 s30.mat.u, BitVec.ofInt 32 s30.mat.v,
       BitVec.ofInt 32 s30.mat.q, BitVec.ofInt 32 s30.mat.r) := by
  have hdvd : (2 ^ 15 : Int) ∣ (2 ^ 30 : Int) := by decide
  have hS1 := divstepsSwarHalf_15_sound m f g (by omega) (by omega) f0 g0
    (by rw [← Int.emod_emod_of_dvd _ hdvd, hf0, Int.emod_emod_of_dvd _ hdvd])
    (by rw [← Int.emod_emod_of_dvd _ hdvd, hg0, Int.emod_emod_of_dvd _ hdvd])
  have hFG1 := divstep2SwarN_fg_mod 15 15 (by omega) ⟨m, f, g, SwarMat.id⟩
    (by omega) (by omega) f0 g0 hf0 hg0
  change _ ∧ _ ∧ ((divstepsSwarHalf 15 _ _ _).f0.toNat : Int) % _ = _ ∧
    ((divstepsSwarHalf 15 _ _ _).g0.toNat : Int) % _ = _ at hFG1
  have hcomp := divsteps_15_15_compose_30 m f g
  dsimp only at hcomp
  generalize mDivstep2N 15 ⟨m, f, g, SwarMat.id⟩ = s1 at hS1 hFG1 hcomp
  have hS2 := divstepsSwarHalf_15_sound s1.m s1.f s1.g hFG1.1 hFG1.2.1
    (divstepsSwarHalf 15 (BitVec.ofInt 32 m) f0 g0).f0
    (divstepsSwarHalf 15 (BitVec.ofInt 32 m) f0 g0).g0 hFG1.2.2.1 hFG1.2.2.2
  generalize mDivstep2N 15 ⟨s1.m, s1.f, s1.g, SwarMat.id⟩ = s2 at hS2 hcomp
  have hmul := swarMatMul_bv32_exact s2.mat s1.mat
  dsimp only [divstepsN30Out, divstepsN30OutK]
  rw [hS1.1, hS1.2.1, hS1.2.2.1, hS1.2.2.2.1, hS1.2.2.2.2,
    hS2.1, hS2.2.1, hS2.2.2.1, hS2.2.2.2.1, hS2.2.2.2.2,
    hmul.1, hmul.2.1, hmul.2.2.1, hmul.2.2.2, hcomp]

private theorem add_even_getLsbD0 {a : BitVec 32} (ha : a.toNat % 2 = 0) {k : Nat}
    (hk : k % 2 = 0) : (a + BitVec.ofNat 32 k).getLsbD 0 = false := by
  simp only [BitVec.getLsbD, Nat.testBit_zero, BitVec.toNat_add, BitVec.toNat_ofNat,
    decide_eq_false_iff_not]; omega

private theorem divsteps_n_ct_aux (n15 : Nat) (hn15 : n15 = 15)
    {base sp ra m f0 g0 oldRa : BitVec 32} {R : Mem 32 → Prop}
    {rf0 : RegFile 32} {dm0 : Mem 32} {csrs0 : CsrFile 32} {tr0 : LeakTrace 32}
    (hfit : base.toNat + 236 ≤ 2 ^ 32) (hbaseEven : base.toNat % 2 = 0)
    (ha0 : rf0.get .a0 = m) (ha1 : rf0.get .a1 = f0) (ha2 : rf0.get .a2 = g0)
    (hsp : rf0.get .sp = sp) (hra : rf0.get .ra = ra)
    (halSp : isAligned .W32 sp = true) (hraEven : ra.getLsbD 0 = false)
    (hmem : dm0 =⋆ Eq ((UInt32.ofBitVec oldRa).At (sp + (-16#32))) ⋆ R) :
    let out := divstepsN30OutK n15 m f0 g0
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedDivstepsImg base)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec ra).At (sp + (-16#32))) ⋆ R) ∧
        st.ms.data.csrs = csrs0 ∧
        st.ms.data.regs.get .a0 = out.1 ∧ st.ms.data.regs.get .s0 = out.2.1 ∧
        st.ms.data.regs.get .s1 = out.2.2.1 ∧ st.ms.data.regs.get .t0 = out.2.2.2.1 ∧
        st.ms.data.regs.get .t1 = out.2.2.2.2 ∧
        st.ms.data.regs.get .sp = sp ∧ st.ms.data.regs.get .ra = ra ∧
        st.ms.data.regs.get .t2 = rf0.get .t2 ∧
        st.leak = tr0 ++ divstepsNLeak base sp ra)
      ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt base 168⟩, tr0⟩ := by
  have hfit' : base.toNat + 4 * sharedDivstepsWords.length ≤ 2 ^ 32 := by
    rw [sharedDivstepsWords_length]
    omega
  obtain ⟨_, _, _, _, _, _, _, _, hs8, hs9, hs10, hs11, hs12, hs13⟩ := divsteps_streams_ok
  have hproChk := checkStraightLineBlock_of_halfStream (h0 := 84) hfit' hbaseEven hs8
  have hjal1Fd := fetchDecode_of_halfStream_single (h0 := 86) hfit' hbaseEven hs9
  have hsv1Chk := checkStraightLineBlock_of_halfStream (h0 := 87) hfit' hbaseEven hs10
  have hjal2Fd := fetchDecode_of_halfStream_single (h0 := 91) hfit' hbaseEven hs11
  have hmulChk := checkStraightLineBlock_of_halfStream (h0 := 92) hfit' hbaseEven hs12
  have hretFd := fetchDecode_of_halfStream_single (h0 := 116) hfit' hbaseEven hs13
  have halSp16 : isAligned .W32 (sp + (-16#32)) = true :=
    isAligned_w32_add halSp 4294967280 (by decide)
  have hbaseEv0 : (base + BitVec.ofNat 32 0).toNat % 2 = 0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  let h1 := divstepsSwarHalf n15 m f0 g0
  let h2 := divstepsSwarHalf n15 h1.m h1.f0 h1.g0
  refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hproChk
    (Q := fun s1 =>
      s1.ms.pc = pcAt base 172 ∧ s1.ms.data.csrs = csrs0 ∧
      (s1.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec ra).At (sp + (-16#32))) ⋆ R) ∧
      s1.ms.data.regs.get .a0 = m ∧ s1.ms.data.regs.get .a1 = f0 ∧ s1.ms.data.regs.get .a2 = g0 ∧
      s1.ms.data.regs.get .sp = sp + (-16#32) ∧ s1.ms.data.regs.get .t2 = rf0.get .t2 ∧
      s1.leak = tr0 ++ [.fetch (base + 168#32) 2, .fetch (base + 170#32) 2,
        .store (sp + (-16#32)) .W32]) ?_) ?_
  · unfold divstepsNPrologueInsns
    refine sl_addi (v := sp + (-16#32)) (by rw [hsp]; rfl) fun r1 hr1 => ?_
    refine sl_sw (a := sp + (-16#32)) (val := ra) (old := oldRa) (R := R)
      (by rw [hr1, RegFile.get_set_same _ (by decide),
        show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero])
      (by rw [hr1]; rg; exact hra) hmem halSp16 fun dm1 hdm1 => ?_
    exact execStraightLineCT_nil ⟨rfl, rfl, hdm1, by rw [hr1]; rg; exact ha0,
      by rw [hr1]; rg; exact ha1, by rw [hr1]; rg; exact ha2, by rw [hr1]; rg, by rw [hr1]; rg,
      by simp only [List.append_assoc, List.cons_append, List.nil_append]⟩
  · rintro ⟨⟨⟨rf1, dm1, csrs1⟩, _⟩, tr1⟩ ⟨rfl, rfl, hdm1, h1a0, h1a1, h1a2, h1sp, h1t2, h1tr⟩
    dsimp only at hdm1 h1a0 h1a1 h1a2 h1sp h1t2 h1tr
    refine byteStepCT_jal_step hjal1Fd (tgtOff := 0) (by rw [BitVec.add_assoc]; rfl) hbaseEv0 ?_
    refine eventually_trans _ _ _ _
      (divsteps_swar_15_ct_aux n15 hn15 (base := base) (ra := base + 174#32) hfit hbaseEven
        (by rg; exact h1a0) (by rg; exact h1a1) (by rg; exact h1a2) (by rg)
        (add_even_getLsbD0 hbaseEven (k := 174) (by decide))) ?_
    rintro ⟨⟨⟨rf2, dm2, csrs2⟩, pc2⟩, tr2⟩
      ⟨h2pc, rfl, rfl, h2a0, h2a1, h2a2, h2a3, h2s0, h2a5, h2s1, h2o, h2tr⟩
    dsimp only at h2pc h2a0 h2a1 h2a2 h2a3 h2s0 h2a5 h2s1 h2o h2tr
    have h2pc' : pc2 = pcAt base 174 := h2pc
    subst h2pc'
    have h2sp : rf2.get .sp = sp + (-16#32) := by
      rw [h2o .sp (by simp [isSavedReg])]
      rg
      simp only [h1sp]
    have h2t2 : rf2.get .t2 = rf0.get .t2 := by
      rw [h2o .t2 (by simp [isSavedReg])]
      rg
      simp only [h1t2]
    refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hsv1Chk
      (Q := fun s3 =>
        s3.ms.pc = pcAt base 182 ∧ s3.ms.data.dmem = dm2 ∧ s3.ms.data.csrs = csrs2 ∧
        s3.ms.data.regs.get .a0 = h1.m ∧ s3.ms.data.regs.get .a1 = h1.f0 ∧
        s3.ms.data.regs.get .a2 = h1.g0 ∧ s3.ms.data.regs.get .x26 = h1.u ∧
        s3.ms.data.regs.get .x27 = h1.v ∧ s3.ms.data.regs.get .t0 = h1.q ∧
        s3.ms.data.regs.get .t1 = h1.r ∧ s3.ms.data.regs.get .sp = sp + (-16#32) ∧
        s3.ms.data.regs.get .t2 = rf0.get .t2 ∧
        s3.leak = tr2 ++ [.fetch (base + 174#32) 2, .fetch (base + 176#32) 2,
          .fetch (base + 178#32) 2, .fetch (base + 180#32) 2]) ?_) ?_
    · unfold divstepsNSave1Insns
      refine sl_add (v := h1.u) (by rg; exact h2a3) ?_
      rintro _ rfl
      refine sl_add (v := h1.v) (by rg; exact h2s0) ?_
      rintro _ rfl
      refine sl_add (v := h1.q) (by rg; exact h2a5) ?_
      rintro _ rfl
      refine sl_add (v := h1.r) (by rg; exact h2s1) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨rfl, rfl, rfl, by rg; exact h2a0, by rg; exact h2a1,
        by rg; exact h2a2, by rg, by rg, by rg, by rg, by rg; exact h2sp, by rg; exact h2t2,
        by simp only [List.append_assoc, List.cons_append, List.nil_append]⟩
    · rintro ⟨⟨⟨rf3, dm3, csrs3⟩, _⟩, tr3⟩
        ⟨rfl, rfl, rfl, h3a0, h3a1, h3a2, h3x26, h3x27, h3t0, h3t1, h3sp, h3t2, h3tr⟩
      dsimp only at h3a0 h3a1 h3a2 h3x26 h3x27 h3t0 h3t1 h3sp h3t2 h3tr
      refine byteStepCT_jal_step hjal2Fd (tgtOff := 0) (by rw [BitVec.add_assoc]; rfl) hbaseEv0 ?_
      refine eventually_trans _ _ _ _
        (divsteps_swar_15_ct_aux n15 hn15 (base := base) (ra := base + 184#32) hfit hbaseEven
          (by rg; exact h3a0) (by rg; exact h3a1) (by rg; exact h3a2) (by rg)
          (add_even_getLsbD0 hbaseEven (k := 184) (by decide))) ?_
      rintro ⟨⟨⟨rf4, dm4, csrs4⟩, pc4⟩, tr4⟩
        ⟨h4pc, rfl, rfl, h4a0, _, _, h4a3, h4s0, h4a5, h4s1, h4o, h4tr⟩
      dsimp only at h4pc h4a0 h4a3 h4s0 h4a5 h4s1 h4o h4tr
      have h4pc' : pc4 = pcAt base 184 := h4pc
      subst h4pc'
      have h4x26 : rf4.get .x26 = h1.u := by
        rw [h4o .x26 (by simp [isSavedReg])]
        rg
        simp only [h3x26]
      have h4x27 : rf4.get .x27 = h1.v := by
        rw [h4o .x27 (by simp [isSavedReg])]
        rg
        simp only [h3x27]
      have h4t0 : rf4.get .t0 = h1.q := by
        rw [h4o .t0 (by simp [isSavedReg])]
        rg
        simp only [h3t0]
      have h4t1 : rf4.get .t1 = h1.r := by
        rw [h4o .t1 (by simp [isSavedReg])]
        rg
        simp only [h3t1]
      have h4sp : rf4.get .sp = sp + (-16#32) := by
        rw [h4o .sp (by simp [isSavedReg])]
        rg
        simp only [h3sp]
      have h4t2 : rf4.get .t2 = rf0.get .t2 := by
        rw [h4o .t2 (by simp [isSavedReg])]
        rg
        simp only [h3t2]
      let uOut := h2.u * h1.u + h2.v * h1.q
      let vOut := h2.u * h1.v + h2.v * h1.r
      let qOut := h2.q * h1.u + h2.r * h1.q
      let rOut := h2.q * h1.v + h2.r * h1.r
      refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hmulChk
        (Q := fun s5 =>
          s5.ms.pc = pcAt base 232 ∧ s5.ms.data.dmem = dm4 ∧ s5.ms.data.csrs = csrs4 ∧
          s5.ms.data.regs.get .a0 = h2.m ∧ s5.ms.data.regs.get .s0 = uOut ∧
          s5.ms.data.regs.get .s1 = vOut ∧ s5.ms.data.regs.get .t0 = qOut ∧
          s5.ms.data.regs.get .t1 = rOut ∧ s5.ms.data.regs.get .sp = sp ∧
          s5.ms.data.regs.get .ra = ra ∧ s5.ms.data.regs.get .t2 = rf0.get .t2 ∧
          s5.leak = tr4 ++
            [ .fetch (base + 184#32) 4, .fetch (base + 188#32) 4, .fetch (base + 192#32) 4
            , .fetch (base + 196#32) 4, .fetch (base + 200#32) 2, .fetch (base + 202#32) 2
            , .fetch (base + 204#32) 4, .fetch (base + 208#32) 4, .fetch (base + 212#32) 4
            , .fetch (base + 216#32) 4, .fetch (base + 220#32) 2, .fetch (base + 222#32) 2
            , .fetch (base + 224#32) 2, .fetch (base + 226#32) 2
            , .fetch (base + 228#32) 2, .load (sp + (-16#32)) .W32,
              .fetch (base + 230#32) 2 ]) ?_) ?_
      · unfold divstepsNMatMulInsns
        refine sl_mul (v := h2.u * h1.u) (by rw [h4a3, h4x26]) ?_
        rintro _ rfl
        refine sl_mul (v := h2.v * h1.q) (by rg; simp only [h4s0, h4t0]; rfl) ?_
        rintro _ rfl
        refine sl_mul (v := h2.u * h1.v) (by rg; simp only [h4a3, h4x27]; rfl) ?_
        rintro _ rfl
        refine sl_mul (v := h2.v * h1.r) (by rg; simp only [h4s0, h4t1]; rfl) ?_
        rintro _ rfl
        refine sl_add (v := uOut) (by rg; rfl) ?_
        rintro _ rfl
        refine sl_add (v := vOut) (by rg; rfl) ?_
        rintro _ rfl
        refine sl_mul (v := h2.q * h1.v) (by rg; simp only [h4a5, h4x27]; rfl) ?_
        rintro _ rfl
        refine sl_mul (v := h2.r * h1.r) (by rg; simp only [h4s1, h4t1]; rfl) ?_
        rintro _ rfl
        refine sl_mul (v := h2.q * h1.u) (by rg; simp only [h4a5, h4x26]; rfl) ?_
        rintro _ rfl
        refine sl_mul (v := h2.r * h1.q) (by rg; simp only [h4s1, h4t0]; rfl) ?_
        rintro _ rfl
        refine sl_add (v := rOut) (by rg; simp only [BitVec.add_comm]; rfl) ?_
        rintro _ rfl
        refine sl_add (v := qOut) (by rg; simp only [BitVec.add_comm]; rfl) ?_
        rintro _ rfl
        refine sl_add (v := uOut) (by rg) ?_
        rintro _ rfl
        refine sl_add (v := vOut) (by rg) ?_
        rintro _ rfl
        refine sl_lw (a := sp + (-16#32)) (v := ra) (R := R)
          (by rg; rw [h4sp, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
            BitVec.add_zero]) hdm1 halSp16 ?_; rintro _ rfl
        refine sl_addi (v := sp) (by
          rg; simp only [h4sp]; rw [show (16 : Int64).toBitVec.setWidth 32 = 16#32 from rfl,
            BitVec.add_assoc, show (-16#32 : BitVec 32) + 16#32 = 0#32 from rfl,
            BitVec.add_zero]) ?_; rintro _ rfl
        exact execStraightLineCT_nil ⟨rfl, rfl, rfl, by rg; exact h4a0, by rg, by rg, by rg,
          by rg, by rg, by rg, by rg; exact h4t2,
          by simp only [List.append_assoc, List.cons_append, List.nil_append]⟩
      · rintro ⟨⟨⟨rf5, dm5, csrs5⟩, _⟩, tr5⟩
          ⟨rfl, rfl, rfl, h5a0, h5s0, h5s1, h5t0, h5t1, h5sp, h5ra, h5t2, h5tr⟩
        dsimp only at h5a0 h5s0 h5s1 h5t0 h5t1 h5sp h5ra h5t2 h5tr
        refine byteStepCT_jr_done hretFd h5ra hraEven ?_
        refine ⟨rfl, hdm1, rfl, h5a0, h5s0, h5s1, h5t0, h5t1, h5sp, h5ra, h5t2, ?_⟩
        rw [h5tr, h4tr, h3tr, h2tr, h1tr]
        simp only [divstepsNLeak, List.append_assoc, List.cons_append, List.nil_append]

theorem divsteps_n_ct {base sp ra m f0 g0 oldRa : BitVec 32} {R : Mem 32 → Prop}
    {rf0 : RegFile 32} {dm0 : Mem 32} {csrs0 : CsrFile 32} {tr0 : LeakTrace 32}
    (hfit : base.toNat + 236 ≤ 2 ^ 32) (hbaseEven : base.toNat % 2 = 0)
    (ha0 : rf0.get .a0 = m) (ha1 : rf0.get .a1 = f0) (ha2 : rf0.get .a2 = g0)
    (hsp : rf0.get .sp = sp) (hra : rf0.get .ra = ra)
    (halSp : isAligned .W32 sp = true) (hraEven : ra.getLsbD 0 = false)
    (hmem : dm0 =⋆ Eq ((UInt32.ofBitVec oldRa).At (sp + (-16#32))) ⋆ R) :
    let out := divstepsN30Out m f0 g0
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedDivstepsImg base)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec ra).At (sp + (-16#32))) ⋆ R) ∧
        st.ms.data.csrs = csrs0 ∧
        st.ms.data.regs.get .a0 = out.1 ∧ st.ms.data.regs.get .s0 = out.2.1 ∧
        st.ms.data.regs.get .s1 = out.2.2.1 ∧ st.ms.data.regs.get .t0 = out.2.2.2.1 ∧
        st.ms.data.regs.get .t1 = out.2.2.2.2 ∧
        st.ms.data.regs.get .sp = sp ∧ st.ms.data.regs.get .ra = ra ∧
        st.ms.data.regs.get .t2 = rf0.get .t2 ∧
        st.leak = tr0 ++ divstepsNLeak base sp ra)
      ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt base 168⟩, tr0⟩ :=
  divsteps_n_ct_aux 15 rfl hfit hbaseEven ha0 ha1 ha2 hsp hra halSp hraEven hmem

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio
