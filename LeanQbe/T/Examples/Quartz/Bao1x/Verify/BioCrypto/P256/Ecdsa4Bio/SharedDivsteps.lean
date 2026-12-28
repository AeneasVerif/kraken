/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.SharedFieldOps
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SwarDivstepMath
import Kraken.SeparationTactics

/-!
# Shared SWAR `divsteps_swar_15` & `divsteps_n` Verified Once for Cores 1 & 3
(`Ecdsa4Bio.SharedDivsteps`)

Verifies `divsteps_swar_15` (`+0x00`, 168 B) and `divsteps_n` (`+0xa8`, 68 B) in relocatable
`sharedDivstepsImg` (59 words = 236 B, byte-for-byte identical in `p256_4core_c1` at `0x06c8`
and `p256_4core_c3` at `0x05e4`), natively on `BioKrakenKit v2` (`Kraken.RISCV.CTByteSem` with
`CtProfile.bao1x` + `Kraken.tailrec_loop` + `SwarDivstepMath`):
1. Reusable 1-line `execStraightLineCT` rules (`sl_lui`, `sl_and`, `sl_or`, `sl_ori`, `sl_sltiu`,
   `sl_srli`, `sl_srai`, `sl_mul`, `sl_mulhsu`, `sl_mulhu`) and `byteStepCT_beq_step`.
2. Single-copy `sl_divstepSwarStep` matching `SwarDivstepMath.divstep2SwarStep` (applied twice per
   iteration in the 8-iter mid-exit loop for `2*7 + 1 = 15` steps).
3. `divsteps_swar_15_ct`: exact `SwarDivstepMath.divstepsSwarHalf 15`, 0 data memory accesses,
   100% pure CT trace `divstepsSwar15Leak base ra`.
4. `divsteps_n_ct`: exact 30-step Bernstein-Yang `SwarDivstepMath.mDivstep2N 30` transition matrix
   `(s0, s1, t0, t1) = (M.u, M.v, M.q, M.r)` with 16 B stack saving `ra`, 100% pure CT trace.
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
    kstep_clean_norm; simp only [BitVec.signExtend_eq_setWidth_of_le _ (Nat.le_refl 32),
      BitVec.setWidth_eq]
    rw [hv, pcAt_setWidth32, pcAt_add]; exact ⟨rfl, rfl, rfl⟩) hk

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
    kstep_clean_norm; rw [hv, pcAt_setWidth32, pcAt_add]; exact ⟨rfl, rfl, rfl⟩) hk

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
    kstep_clean_norm; rw [hv, pcAt_setWidth32, pcAt_add]; exact ⟨rfl, rfl, rfl⟩) hk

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
    kstep_clean_norm; rw [hv, pcAt_setWidth32, pcAt_add]; exact ⟨rfl, rfl, rfl⟩) hk

theorem sl_sltiu {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base : BitVec 32} {off sz : Nat} {tr : LeakTrace 32} {rd rs1 : Reg} {imm : Int64}
    {rest : List (Nat × Instr)} {Q : MachineStateCT 32 → Prop} {v : BitVec 32}
    (hv : (if (rf.get rs1).ult (imm.toBitVec.setWidth 32) then 1#32 else 0#32) = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.SLTIU rd rs1 (.int64 imm)⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_clean_norm
    subst hv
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
    kstep_clean_norm; simp only [hsh, decide_true, Kraken.Effects.All]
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
    kstep_clean_norm; simp only [hsh, decide_true, Kraken.Effects.All]
    rw [hv, pcAt_setWidth32, pcAt_add]; exact ⟨rfl, rfl, rfl⟩) hk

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
    kstep_clean_norm; rw [hv, pcAt_setWidth32, pcAt_add]; exact ⟨rfl, rfl, rfl⟩) hk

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
    kstep_clean_norm; rw [hv, pcAt_setWidth32, pcAt_add]; exact ⟨rfl, rfl, rfl⟩) hk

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
    kstep_clean_norm; rw [hv, pcAt_setWidth32, pcAt_add]; exact ⟨rfl, rfl, rfl⟩) hk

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
    rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64)]
    have hdiv : 2 ^ 32 ∣ 2 ^ 64 := by decide
    rw [Nat.mod_mod_of_dvd _ hdiv, Nat.add_mod, Nat.mod_eq_of_lt ha]
  refine byteStepCT_fetch_step hfd ?_
  kstep_clean_norm
  simp only [↓reduceIte, pcAt_setWidth32]
  by_cases heq : rf.get rs1 = rf.get rs2
  · have hbt : (rf.get rs1 == rf.get rs2) = true := beq_iff_eq.mpr heq
    simp only [hbt, ↓reduceIte]
    rw [hbranch]
    simp only [heven, ↓reduceIte, Kraken.Effects.All]
    exact hTaken heq
  · have hbf : (rf.get rs1 == rf.get rs2) = false := beq_false_of_ne heq
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All, pcAt_add]
    exact hFall heq

/-! ## 2. `divsteps_swar_15` (`+0x00..+0xa8`, 168 B) Instruction Streams & Single-Step Lemma -/

def divstepsPrologueInsns : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .s0 .x0 (.int64 1)⟩)
  , (2, ⟨.LUI .gp (.int64 0x10)⟩)
  , (2, ⟨.ADDI .tp .x0 (.int64 8)⟩)
  , (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩) ]

/-- Single 22-instruction `DS_SWAR_STEP` (56 B), appearing identically at `+0x08` and `+0x48`. -/
noncomputable def divstepSwarStepInsns : List (Nat × Instr) :=
  [ (4, ⟨.SLLI .a3 .a2 31⟩)
  , (4, ⟨.SRAI .a4 .a0 31⟩)
  , (2, ⟨.SRAI .a3 .a3 31⟩)
  , (2, ⟨.AND .a4 .a4 .a3⟩)
  , (2, ⟨.XOR .a0 .a0 .a4⟩)
  , (2, ⟨.ADDI .a0 .a0 (.int64 (-1))⟩)
  , (4, ⟨.AND .a5 .s0 .a3⟩)
  , (2, ⟨.AND .a3 .a3 .a1⟩)
  , (2, ⟨.XOR .a3 .a3 .a4⟩)
  , (2, ⟨.SUB .a3 .a3 .a4⟩)
  , (2, ⟨.XOR .a5 .a5 .a4⟩)
  , (4, ⟨.XOR .s1 .a1 .a2⟩)
  , (2, ⟨.AND .s1 .s1 .a4⟩)
  , (2, ⟨.XOR .a1 .a1 .s1⟩)
  , (2, ⟨.ADD .a2 .a2 .a3⟩)
  , (2, ⟨.SRAI .a2 .a2 1⟩)
  , (4, ⟨.SUB .a5 .a5 .a4⟩)
  , (4, ⟨.XOR .a3 .s0 .gp⟩)
  , (2, ⟨.AND .a3 .a3 .a4⟩)
  , (2, ⟨.XOR .s0 .s0 .a3⟩)
  , (2, ⟨.ADD .gp .gp .a5⟩)
  , (2, ⟨.SLLI .s0 .s0 1⟩) ]

def divstepsUnpackInsns : List (Nat × Instr) :=
  [ (4, ⟨.LUI .a5 (.int64 0x60000)⟩)
  , (2, ⟨.LUI .a4 (.int64 6)⟩)
  , (4, ⟨.ADD .a3 .s0 .a4⟩)
  , (2, ⟨.SLLI .a3 .a3 16⟩)
  , (2, ⟨.SRLI .a3 .a3 16⟩)
  , (2, ⟨.SUB .a3 .a3 .a4⟩)
  , (2, ⟨.SUB .s0 .s0 .a3⟩)
  , (2, ⟨.ADD .s0 .s0 .a5⟩)
  , (2, ⟨.SRLI .s0 .s0 16⟩)
  , (2, ⟨.SUB .s0 .s0 .a4⟩)
  , (2, ⟨.ADD .a5 .x0 .gp⟩)
  , (2, ⟨.SLLI .a5 .a5 16⟩)
  , (2, ⟨.SRAI .a5 .a5 16⟩)
  , (4, ⟨.SUB .s1 .gp .a5⟩)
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
        refine ⟨⟨h.1, h1⟩, ?_⟩
        rw [blockHalves, show 2 / 2 = 1 from rfl, Nat.add_comm 1, List.drop_succ_cons]
        exact h2
      | 4, h =>
        cases tl with
        | nil => cases h
        | cons hi tl2 =>
          simp only [List.cons_append, checkHalfInsnStream, Bool.and_eq_true] at h ⊢
          obtain ⟨h1, h2⟩ := ih h.2
          refine ⟨⟨h.1, h1⟩, ?_⟩
          rw [blockHalves, show 4 / 2 = 2 from rfl, Nat.add_comm 2,
            List.drop_succ_cons, List.drop_succ_cons]
          exact h2
      | 0, h | 1, h | 3, h | _ + 5, h => cases h

private theorem divsteps_all_stream_ok :
    checkHalfInsnStream (wordsToHalfwords sharedDivstepsWords)
      (divstepsPrologueInsns ++
        (divstepSwarStepInsns ++
          ([(4, ⟨.ADDI .tp .tp (.int64 (-1))⟩)] ++
            ([(4, ⟨.BEQ .tp .x0 (.int64 62)⟩)] ++
              (divstepSwarStepInsns ++
                ([(2, ⟨.JAL .x0 (.int64 (-120))⟩)] ++
                  (divstepsUnpackInsns ++
                    ([(2, ⟨.JALR .x0 .ra (.int64 0)⟩)] ++
                      (divstepsNPrologueInsns ++
                        ([(2, ⟨.JAL .ra (.int64 (-172))⟩)] ++
                          (divstepsNSave1Insns ++
                            ([(2, ⟨.JAL .ra (.int64 (-182))⟩)] ++
                              (divstepsNMatMulInsns ++
                                [(2, ⟨.JALR .x0 .ra (.int64 0)⟩)]))))))))))))) = true := by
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

/-- Exact `CtProfile.bao1x` leakage of one 22-insn `DS_SWAR_STEP` at `base + pcOff`. -/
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

/-- Exact `CtProfile.bao1x` leakage of the remaining `rem ∈ 1..8` iterations of `divsteps_swar_15`.
-/
noncomputable def divstepsLoopLeak (base : BitVec 32) : Nat → LeakTrace 32
  | 0 => []
  | 1 => divstepSwarStepLeak base 8 ++
      [.fetch (base + 64#32) 4, .fetch (base + 68#32) 4, .branch true]
  | k + 2 => divstepSwarStepLeak base 8 ++
      [.fetch (base + 64#32) 4, .fetch (base + 68#32) 4, .branch false] ++
      divstepSwarStepLeak base 72 ++
      [.fetch (base + 128#32) 2, .jump] ++
      divstepsLoopLeak base (k + 1)

/-- Exact public `CtProfile.bao1x` leakage trace of `divsteps_swar_15` at `base`, returning to `ra`.
-/
noncomputable def divstepsSwar15Leak (base ra : BitVec 32) : LeakTrace 32 :=
  [ .fetch base 2, .fetch (base + 2#32) 2, .fetch (base + 4#32) 2, .fetch (base + 6#32) 2 ] ++
  divstepsLoopLeak base 8 ++
  [ .fetch (base + 130#32) 4, .fetch (base + 134#32) 2, .fetch (base + 136#32) 4
  , .fetch (base + 140#32) 2, .fetch (base + 142#32) 2, .fetch (base + 144#32) 2
  , .fetch (base + 146#32) 2, .fetch (base + 148#32) 2, .fetch (base + 150#32) 2
  , .fetch (base + 152#32) 2, .fetch (base + 154#32) 2, .fetch (base + 156#32) 2
  , .fetch (base + 158#32) 2, .fetch (base + 160#32) 4, .fetch (base + 164#32) 2
  , .fetch (base + 166#32) 2, .jalr ra ]

/-- Exact public `CtProfile.bao1x` leakage trace of `divsteps_n` at `base`, with stack `sp`,
returning to `ra`. -/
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

/-- **Single-Copy `DS_SWAR_STEP` Stepper:** steps all 22 instructions in one shot and matches
`SwarDivstepMath.divstep2SwarStep` identically (for arbitrary `pcOff`!). -/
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
  let qr' := st.qr + a5_uv
  let uv' := uv_mid <<< 1
  unfold divstepSwarStepInsns
  refine sl_slli (by decide) (v := st.g0 <<< 31) (by rw [ha2]) fun r1 hr1 => ?_
  refine sl_srai (by decide) (v := st.m.sshiftRight 31) (by rw [hr1,
    RegFile.get_set_of_ne _ (by decide), ha0]) fun r2 hr2 => ?_
  refine sl_srai (by decide) (v := a3v) (by rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1,
    RegFile.get_set_same _ (by decide)]) fun r3 hr3 => ?_
  refine sl_and (v := a4v) (by rw [hr3, RegFile.get_set_same _ (by decide),
    RegFile.get_set_of_ne _ (by decide), hr2, RegFile.get_set_same _ (by decide)]) fun r4 hr4 => ?_
  have hr4o : ∀ r, r ≠ .a3 → r ≠ .a4 → r4.get r = rf.get r := fun r h3 h4 => by
    rw [hr4, RegFile.get_set_of_ne _ h4.symm, hr3, RegFile.get_set_of_ne _ h3.symm,
      hr2, RegFile.get_set_of_ne _ h4.symm, hr1, RegFile.get_set_of_ne _ h3.symm]
  have hr4a3 : r4.get .a3 = a3v := by rw [hr4, RegFile.get_set_of_ne _ (by decide), hr3,
    RegFile.get_set_same _ (by decide)]
  have hr4a4 : r4.get .a4 = a4v := by rw [hr4, RegFile.get_set_same _ (by decide)]
  clear hr1 hr2 hr3 hr4
  refine sl_xor (v := st.m ^^^ a4v) (by rw [hr4o .a0 (by decide) (by decide), ha0,
    hr4a4]) fun r5 hr5 => ?_
  refine sl_addi (v := m') (by rw [hr5, RegFile.get_set_same _ (by decide)]; rfl) fun r6 hr6 => ?_
  refine sl_and (v := st.uv &&& a3v) (by
    rw [hr6, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hr5, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hr4o .s0 (by decide) (by decide), hs0, hr4a3]) fun r7 hr7 => ?_
  refine sl_and (v := st.f0 &&& a3v) (by
    rw [hr7, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hr6, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hr5, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hr4o .a1 (by decide) (by decide), ha1, hr4a3, BitVec.and_comm]) fun r8 hr8 => ?_
  refine sl_xor (v := (st.f0 &&& a3v) ^^^ a4v) (by
    rw [hr8, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hr7, RegFile.get_set_of_ne _ (by decide), hr6, RegFile.get_set_of_ne _ (by decide),
      hr5, RegFile.get_set_of_ne _ (by decide), hr4a4]) fun r9 hr9 => ?_
  refine sl_sub (v := a5_fg) (by
    rw [hr9, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hr8, RegFile.get_set_of_ne _ (by decide), hr7, RegFile.get_set_of_ne _ (by decide),
      hr6, RegFile.get_set_of_ne _ (by decide), hr5, RegFile.get_set_of_ne _ (by decide),
        hr4a4]) fun r10 hr10 => ?_
  refine sl_xor (v := (st.uv &&& a3v) ^^^ a4v) (by
    rw [hr10, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hr9, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hr8, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hr7, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hr6, RegFile.get_set_of_ne _ (by decide), hr5, RegFile.get_set_of_ne _ (by decide),
        hr4a4]) fun r11 hr11 => ?_
  have hr11o : ∀ r, r ≠ .a0 → r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r11.get r = rf.get r :=
    fun r h0 h3 h4 h5 => by
    rw [hr11, RegFile.get_set_of_ne _ h5.symm, hr10, RegFile.get_set_of_ne _ h3.symm,
      hr9, RegFile.get_set_of_ne _ h3.symm, hr8, RegFile.get_set_of_ne _ h3.symm,
      hr7, RegFile.get_set_of_ne _ h5.symm, hr6, RegFile.get_set_of_ne _ h0.symm,
      hr5, RegFile.get_set_of_ne _ h0.symm, hr4o r h3 h4]
  have hr11a0 : r11.get .a0 = m' := by
    rw [hr11, RegFile.get_set_of_ne _ (by decide), hr10, RegFile.get_set_of_ne _ (by decide),
      hr9, RegFile.get_set_of_ne _ (by decide), hr8, RegFile.get_set_of_ne _ (by decide),
      hr7, RegFile.get_set_of_ne _ (by decide), hr6, RegFile.get_set_same _ (by decide)]
  have hr11a3 : r11.get .a3 = a5_fg := by
    rw [hr11, RegFile.get_set_of_ne _ (by decide), hr10, RegFile.get_set_same _ (by decide)]
  have hr11a4 : r11.get .a4 = a4v := by
    rw [hr11, RegFile.get_set_of_ne _ (by decide), hr10, RegFile.get_set_of_ne _ (by decide),
      hr9, RegFile.get_set_of_ne _ (by decide), hr8, RegFile.get_set_of_ne _ (by decide),
      hr7, RegFile.get_set_of_ne _ (by decide), hr6, RegFile.get_set_of_ne _ (by decide),
      hr5, RegFile.get_set_of_ne _ (by decide), hr4a4]
  have hr11a5 : r11.get .a5 = (st.uv &&& a3v) ^^^ a4v := by rw [hr11,
    RegFile.get_set_same _ (by decide)]
  clear hr4o hr4a3 hr4a4 hr5 hr6 hr7 hr8 hr9 hr10 hr11
  refine sl_xor (v := st.f0 ^^^ st.g0) (by
    rw [hr11o .a1 (by decide) (by decide) (by decide) (by decide), ha1,
      hr11o .a2 (by decide) (by decide) (by decide) (by decide), ha2]) fun r12 hr12 => ?_
  refine sl_and (v := (st.f0 ^^^ st.g0) &&& a4v) (by
    rw [hr12, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hr11a4]) fun r13 hr13 => ?_
  refine sl_xor (v := f0') (by
    rw [hr13, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hr12, RegFile.get_set_of_ne _ (by decide),
        hr11o .a1 (by decide) (by decide) (by decide) (by decide), ha1]) fun r14 hr14 => ?_
  refine sl_add (v := st.g0 + a5_fg) (by
    rw [hr14, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hr13, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hr12, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hr11o .a2 (by decide) (by decide) (by decide) (by decide), ha2, hr11a3]) fun r15 hr15 => ?_
  refine sl_srai (by decide) (v := g0') (by rw [hr15,
    RegFile.get_set_same _ (by decide)]) fun r16 hr16 => ?_
  refine sl_sub (v := a5_uv) (by
    rw [hr16, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hr15, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hr14, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hr13, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hr12, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hr11a5, hr11a4]) fun r17 hr17 => ?_
  have hr17o : ∀ r, r ≠ .a0 → r ≠ .a1 → r ≠ .a2 → r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .s1 →
      r17.get r = rf.get r := fun r h0 h1 h2 h3 h4 h5 hs1 => by
    rw [hr17, RegFile.get_set_of_ne _ h5.symm, hr16, RegFile.get_set_of_ne _ h2.symm,
      hr15, RegFile.get_set_of_ne _ h2.symm, hr14, RegFile.get_set_of_ne _ h1.symm,
      hr13, RegFile.get_set_of_ne _ hs1.symm, hr12, RegFile.get_set_of_ne _ hs1.symm,
      hr11o r h0 h3 h4 h5]
  have hr17a0 : r17.get .a0 = m' := by
    rw [hr17, RegFile.get_set_of_ne _ (by decide), hr16, RegFile.get_set_of_ne _ (by decide),
      hr15, RegFile.get_set_of_ne _ (by decide), hr14, RegFile.get_set_of_ne _ (by decide),
      hr13, RegFile.get_set_of_ne _ (by decide), hr12, RegFile.get_set_of_ne _ (by decide), hr11a0]
  have hr17a1 : r17.get .a1 = f0' := by
    rw [hr17, RegFile.get_set_of_ne _ (by decide), hr16, RegFile.get_set_of_ne _ (by decide),
      hr15, RegFile.get_set_of_ne _ (by decide), hr14, RegFile.get_set_same _ (by decide)]
  have hr17a2 : r17.get .a2 = g0' := by
    rw [hr17, RegFile.get_set_of_ne _ (by decide), hr16, RegFile.get_set_same _ (by decide)]
  have hr17a4 : r17.get .a4 = a4v := by
    rw [hr17, RegFile.get_set_of_ne _ (by decide), hr16, RegFile.get_set_of_ne _ (by decide),
      hr15, RegFile.get_set_of_ne _ (by decide), hr14, RegFile.get_set_of_ne _ (by decide),
      hr13, RegFile.get_set_of_ne _ (by decide), hr12, RegFile.get_set_of_ne _ (by decide), hr11a4]
  have hr17a5 : r17.get .a5 = a5_uv := by rw [hr17, RegFile.get_set_same _ (by decide)]
  clear hr11o hr11a0 hr11a3 hr11a4 hr11a5 hr12 hr13 hr14 hr15 hr16 hr17
  refine sl_xor (v := st.uv ^^^ st.qr) (by
    rw [hr17o .s0 (by
      decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      decide), hs0,
      hr17o .gp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
        decide), hgp]) fun r18 hr18 => ?_
  refine sl_and (v := (st.uv ^^^ st.qr) &&& a4v) (by
    rw [hr18, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hr17a4]) fun r19 hr19 => ?_
  refine sl_xor (v := uv_mid) (by
    rw [hr19, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hr18, RegFile.get_set_of_ne _ (by decide),
      hr17o .s0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
        decide), hs0]) fun r20 hr20 => ?_
  refine sl_add (v := qr') (by
    rw [hr20, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hr19, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hr18, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hr17o .gp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
        decide), hgp, hr17a5]) fun r21 hr21 => ?_
  refine sl_slli (by
    decide) (v := uv') (by
    rw [hr21, RegFile.get_set_of_ne _ (by decide), hr20,
      RegFile.get_set_same _ (by decide)]) fun r22 hr22 => ?_
  simp only [Nat.add_assoc, Nat.reduceAdd, List.append_assoc, List.cons_append, List.nil_append]
  refine execStraightLineCT_nil ?_
  have hret := hcont r22
    (by rw [hr22, RegFile.get_set_of_ne _ (by decide), hr21, RegFile.get_set_of_ne _ (by decide),
      hr20, RegFile.get_set_of_ne _ (by decide), hr19, RegFile.get_set_of_ne _ (by decide),
      hr18, RegFile.get_set_of_ne _ (by decide), hr17a0]; rfl)
    (by rw [hr22, RegFile.get_set_of_ne _ (by decide), hr21, RegFile.get_set_of_ne _ (by decide),
      hr20, RegFile.get_set_of_ne _ (by decide), hr19, RegFile.get_set_of_ne _ (by decide),
      hr18, RegFile.get_set_of_ne _ (by decide), hr17a1]; rfl)
    (by rw [hr22, RegFile.get_set_of_ne _ (by decide), hr21, RegFile.get_set_of_ne _ (by decide),
      hr20, RegFile.get_set_of_ne _ (by decide), hr19, RegFile.get_set_of_ne _ (by decide),
      hr18, RegFile.get_set_of_ne _ (by decide), hr17a2]; rfl)
    (by rw [hr22, RegFile.get_set_same _ (by decide)]; rfl)
    (by
      rw [hr22, RegFile.get_set_of_ne _ (by decide), hr21,
      RegFile.get_set_same _ (by decide)]; rfl)
    (fun r h0 h1 h2 h3 h4 h5 hs0' hs1' hgp' => by
      rw [hr22, RegFile.get_set_of_ne _ hs0'.symm, hr21, RegFile.get_set_of_ne _ hgp'.symm,
        hr20, RegFile.get_set_of_ne _ hs0'.symm, hr19, RegFile.get_set_of_ne _ h3.symm,
        hr18, RegFile.get_set_of_ne _ h3.symm, hr17o r h0 h1 h2 h3 h4 h5 hs1'])
  simpa only [divstepSwarStepLeak, List.append_assoc, List.cons_append, List.nil_append] using hret

/-- **Shared `divsteps_swar_15` (`+0x00`) CT Theorem (Verified ONCE for Cores 1 & 3!):**
Runs 15 SWAR `divstep2` iterations (8 mid-exit 2x-unrolled iterations via `Kraken.tailrec_loop`)
and unpacks `(u, v, q, r)` into `(a3, s0, a5, s1)` with updated `(m, f0, g0)` in `(a0, a1, a2)`,
exact match to `SwarDivstepMath.divstepsSwarHalf 15`, 0 data memory accesses, preserving `ra`,
`sp`, `t0`, `t1`, `t2`, `x26`, `x27`. -/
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
        (∀ r : Reg, r = .ra ∨ r = .sp ∨ r = .t0 ∨ r = .t1 ∨ r = .t2 ∨ r = .x26 ∨ r = .x27 →
          st.ms.data.regs.get r = rf0.get r) ∧
        st.leak = tr0 ++ divstepsSwar15Leak base ra)
      ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt base 0⟩, tr0⟩ := by
  have hfit' : base.toNat + 4 * sharedDivstepsWords.length ≤ 2 ^ 32 := by
    rw [sharedDivstepsWords_length]; omega
  have hproChk := checkStraightLineBlock_of_halfStream (h0 :=
    0) hfit' hbaseEven divsteps_streams_ok.1
  have hs1Chk := checkStraightLineBlock_of_halfStream (h0 :=
    4) hfit' hbaseEven divsteps_streams_ok.2.1
  have hdecChk := checkStraightLineBlock_of_halfStream (h0 :=
    32) hfit' hbaseEven divsteps_streams_ok.2.2.1
  have hbeqFd := fetchDecode_of_halfStream_single (h0 :=
    34) hfit' hbaseEven divsteps_streams_ok.2.2.2.1
  have hs2Chk := checkStraightLineBlock_of_halfStream (h0 :=
    36) hfit' hbaseEven divsteps_streams_ok.2.2.2.2.1
  have hjalFd := fetchDecode_of_halfStream_single (h0 :=
    64) hfit' hbaseEven divsteps_streams_ok.2.2.2.2.2.1
  have hunpChk := checkStraightLineBlock_of_halfStream (h0 :=
    65) hfit' hbaseEven divsteps_streams_ok.2.2.2.2.2.2.1
  have hretFd := fetchDecode_of_halfStream_single (h0 :=
    83) hfit' hbaseEven divsteps_streams_ok.2.2.2.2.2.2.2.1
  let st0 : SwarRegState := ⟨m, f0, g0, 0x00000001#32, 0x00010000#32⟩
  let st15 : SwarRegState := divstep2SwarN n15 st0
  -- Step 1: 4-insn prologue (`+0x00 -> +0x08`)
  refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hproChk
    (Q := fun st =>
      st.ms.pc = pcAt base 8 ∧ st.ms.data.dmem = dm0 ∧ st.ms.data.csrs = csrs0 ∧
      st.ms.data.regs.get .a0 = m ∧ st.ms.data.regs.get .a1 = f0 ∧ st.ms.data.regs.get .a2 = g0 ∧
      st.ms.data.regs.get .s0 = 0x00000001#32 ∧ st.ms.data.regs.get .gp = 0x00010000#32 ∧
      st.ms.data.regs.get .tp = 8#32 ∧
      (∀ r : Reg, r = .ra ∨ r = .sp ∨ r = .t0 ∨ r = .t1 ∨ r = .t2 ∨ r = .x26 ∨ r = .x27 →
        st.ms.data.regs.get r = rf0.get r) ∧
      st.leak = tr0 ++ [.fetch base 2, .fetch (base + 2#32) 2, .fetch (base + 4#32) 2,
        .fetch (base + 6#32) 2]) ?_) ?_
  · unfold divstepsPrologueInsns
    refine sl_addi (v := 1#32) (by rw [RegFile.get_x0, BitVec.zero_add]; rfl) fun r1 hr1 => ?_
    refine sl_lui (v := 0x00010000#32) rfl fun r2 hr2 => ?_
    refine sl_addi (v := 8#32) (by rw [RegFile.get_x0, BitVec.zero_add]; rfl) fun r3 hr3 => ?_
    refine sl_addi (v := 0#32) (by rw [RegFile.get_x0, BitVec.zero_add]; rfl) fun r4 hr4 => ?_
    have hr4o : ∀ r, r ≠ .s0 → r ≠ .gp → r ≠ .tp → r4.get r = rf0.get r := fun r hs0 hgp htp => by
      by_cases hx0 : r = .x0
      · subst hx0; rw [RegFile.get_x0, RegFile.get_x0]
      · rw [hr4, RegFile.get_set_of_ne _ (Ne.symm hx0), hr3, RegFile.get_set_of_ne _ htp.symm,
          hr2, RegFile.get_set_of_ne _ hgp.symm, hr1, RegFile.get_set_of_ne _ hs0.symm]
    refine execStraightLineCT_nil ⟨rfl, rfl, rfl,
      (hr4o .a0 (by decide) (by decide) (by decide)).trans ha0,
      (hr4o .a1 (by decide) (by decide) (by decide)).trans ha1,
      (hr4o .a2 (by decide) (by decide) (by decide)).trans ha2,
      by rw [hr4, RegFile.get_set_of_ne _ (by decide), hr3, RegFile.get_set_of_ne _ (by decide),
        hr2, RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_same _ (by decide)],
      by rw [hr4, RegFile.get_set_of_ne _ (by decide), hr3, RegFile.get_set_of_ne _ (by decide),
        hr2, RegFile.get_set_same _ (by decide)],
      by rw [hr4, RegFile.get_set_of_ne _ (by decide), hr3, RegFile.get_set_same _ (by decide)],
      fun r hr => by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact hr4o _ (by decide) (by decide) (by decide),
      by simp only [BitVec.add_zero, List.append_assoc, List.cons_append, List.nil_append]⟩
  · -- Step 2: 8-iteration mid-exit loop via `Kraken.tailrec_loop`!
    rintro ⟨⟨⟨rfL, dmL, csrsL⟩, pcL⟩, trL⟩
      ⟨rfl, rfl, rfl, hLa0, hLa1, hLa2, hLs0, hLgp, hLtp, hLoth, hLtr⟩
    dsimp only at hLa0 hLa1 hLa2 hLs0 hLgp hLtp hLoth hLtr
    let loopInv : Nat × LeakTrace 32 → MachineStateCT 32 → Prop := fun g s =>
      1 ≤ g.1 ∧ g.1 ≤ 8 ∧
      let st := divstep2SwarN (2 * (8 - g.1)) st0
      s.ms.pc = pcAt base 8 ∧ s.ms.data.dmem = dmL ∧ s.ms.data.csrs = csrsL ∧
      s.ms.data.regs.get .a0 = st.m ∧ s.ms.data.regs.get .a1 = st.f0 ∧
      s.ms.data.regs.get .a2 = st.g0 ∧ s.ms.data.regs.get .s0 = st.uv ∧
      s.ms.data.regs.get .gp = st.qr ∧ s.ms.data.regs.get .tp = BitVec.ofNat 32 g.1 ∧
      (∀ r : Reg, r = .ra ∨ r = .sp ∨ r = .t0 ∨ r = .t1 ∨ r = .t2 ∨ r = .x26 ∨ r = .x27 →
        s.ms.data.regs.get r = rf0.get r) ∧
      s.leak = g.2
    let onExit : Nat × LeakTrace 32 → MachineStateCT 32 → Prop := fun g s =>
      s.ms.pc = pcAt base 130 ∧ s.ms.data.dmem = dmL ∧ s.ms.data.csrs = csrsL ∧
      s.ms.data.regs.get .a0 = st15.m ∧ s.ms.data.regs.get .a1 = st15.f0 ∧
      s.ms.data.regs.get .a2 = st15.g0 ∧ s.ms.data.regs.get .s0 = st15.uv ∧
      s.ms.data.regs.get .gp = st15.qr ∧
      (∀ r : Reg, r = .ra ∨ r = .sp ∨ r = .t0 ∨ r = .t1 ∨ r = .t2 ∨ r = .x26 ∨ r = .x27 →
        s.ms.data.regs.get r = rf0.get r) ∧
      s.leak = g.2 ++ divstepsLoopLeak base g.1
    have hLoopStep : ∀ g st, loopInv g st →
        Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedDivstepsImg base)
          (LoopPost loopInv onExit (InvImage (· < ·) Prod.fst) g) st := by
      rintro ⟨rem, trG⟩ ⟨⟨⟨rf, dm, csrs⟩, pc⟩, tr⟩
        ⟨hge1, hle8, hpc, hdm, hcs, ha0i, ha1i, ha2i, hs0i, hgpi, htpi, hothi, htri⟩
      dsimp only at hpc hdm hcs ha0i ha1i ha2i hs0i hgpi htpi hothi htri
      subst hpc; subst hdm; subst hcs; subst htri
      let stA := divstep2SwarN (2 * (8 - rem)) st0
      let stB := divstep2SwarStep stA
      -- Step A (`+0x08 -> +0x40`)
      refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hs1Chk
        (Q := fun s1 =>
          s1.ms.pc = pcAt base 64 ∧ s1.ms.data.dmem = dm ∧ s1.ms.data.csrs = csrs ∧
          s1.ms.data.regs.get .a0 = stB.m ∧ s1.ms.data.regs.get .a1 = stB.f0 ∧
          s1.ms.data.regs.get .a2 = stB.g0 ∧ s1.ms.data.regs.get .s0 = stB.uv ∧
          s1.ms.data.regs.get .gp = stB.qr ∧ s1.ms.data.regs.get .tp = BitVec.ofNat 32 rem ∧
          (∀ r, r = .ra ∨ r = .sp ∨ r = .t0 ∨ r = .t1 ∨ r = .t2 ∨ r = .x26 ∨ r = .x27 →
            s1.ms.data.regs.get r = rf0.get r) ∧
          s1.leak = tr ++ divstepSwarStepLeak base 8) ?_) ?_
      · exact sl_divstepSwarStep ha0i ha1i ha2i hs0i hgpi fun rf1 h0 h1 h2 hs0' hgp' ho1 =>
          ⟨rfl, rfl, rfl, h0, h1, h2, hs0', hgp',
            (ho1 .tp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)).trans htpi,
            fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact (ho1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide)).trans (hothi _ (by simp)), rfl⟩
      · rintro ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩
          ⟨rfl, rfl, rfl, h1a0, h1a1, h1a2, h1s0, h1gp, h1tp, h1o, h1tr⟩
        dsimp only at h1a0 h1a1 h1a2 h1s0 h1gp h1tp h1o h1tr
        have hremSub : BitVec.ofNat 32 rem + (-1 : Int64).toBitVec.setWidth 32 =
          BitVec.ofNat 32 (rem - 1) := by
          have h8 : rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 ∨ rem = 5 ∨ rem = 6 ∨ rem = 7 ∨ rem =
            8 := by omega
          rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hdecChk
          (Q := fun s2 =>
            s2.ms.pc = pcAt base 68 ∧ s2.ms.data.dmem = dm1 ∧ s2.ms.data.csrs = csrs1 ∧
            s2.ms.data.regs.get .a0 = stB.m ∧ s2.ms.data.regs.get .a1 = stB.f0 ∧
            s2.ms.data.regs.get .a2 = stB.g0 ∧ s2.ms.data.regs.get .s0 = stB.uv ∧
            s2.ms.data.regs.get .gp = stB.qr ∧ s2.ms.data.regs.get .tp = BitVec.ofNat 32 (rem - 1) ∧
            (∀ r, r = .ra ∨ r = .sp ∨ r = .t0 ∨ r = .t1 ∨ r = .t2 ∨ r = .x26 ∨ r = .x27 →
              s2.ms.data.regs.get r = rf0.get r) ∧
            s2.leak = tr1 ++ [.fetch (base + 64#32) 4]) ?_) ?_
        · refine sl_addi (v := BitVec.ofNat 32 (rem - 1)) (by rw [h1tp, hremSub]) fun rf2 hrf2 => ?_
          refine execStraightLineCT_nil ⟨rfl, rfl, rfl,
            by rw [hrf2, RegFile.get_set_of_ne _ (by decide), h1a0],
            by rw [hrf2, RegFile.get_set_of_ne _ (by decide), h1a1],
            by rw [hrf2, RegFile.get_set_of_ne _ (by decide), h1a2],
            by rw [hrf2, RegFile.get_set_of_ne _ (by decide), h1s0],
            by rw [hrf2, RegFile.get_set_of_ne _ (by decide), h1gp],
            by rw [hrf2, RegFile.get_set_same _ (by decide)],
            fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              (rw [hrf2, RegFile.get_set_of_ne _ (by decide)]; exact h1o _ (by simp)), rfl⟩
        · rintro ⟨⟨⟨rf2, dm2, csrs2⟩, pc2⟩, tr2⟩
            ⟨rfl, rfl, rfl, h2a0, h2a1, h2a2, h2s0, h2gp, h2tp, h2o, h2tr⟩
          dsimp only at h2a0 h2a1 h2a2 h2s0 h2gp h2tp h2o h2tr
          have hbaseEv130 : (base + BitVec.ofNat 32 130).toNat % 2 = 0 := by
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have hbaseEv8 : (base + BitVec.ofNat 32 8).toNat % 2 = 0 := by
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          refine byteStepCT_beq_step hbeqFd (tgtOff := 130) (by
            rw [BitVec.add_assoc]; rfl) hbaseEv130
            (fun heq => .done _ (.break ?_)) (fun hne => ?_)
          · have hrem1 : rem = 1 := by
              rw [h2tp, RegFile.get_x0] at heq
              have hn := congrArg BitVec.toNat heq
              simp only [BitVec.toNat_ofNat] at hn
              rw [Nat.mod_eq_of_lt (by omega : rem - 1 < 2 ^ 32)] at hn
              omega
            have h15 : stB = st15 := by
              change divstep2SwarStep (divstep2SwarN (2 * (8 - rem)) st0) = divstep2SwarN n15 st0
              rw [divstep2SwarN_step_comm (2 * (8 - rem)) st0]
              exact congrArg (fun k => divstep2SwarN k st0) (by omega)
            rw [h15] at h2a0 h2a1 h2a2 h2s0 h2gp
            refine ⟨rfl, rfl, rfl, h2a0, h2a1, h2a2, h2s0, h2gp, h2o, ?_⟩
            dsimp only
            rw [hrem1, h2tr, h1tr]
            simp only [divstepsLoopLeak, List.append_assoc, List.cons_append, List.nil_append]
          · have hrem2 : rem ≥ 2 := by
              by_cases h1 : rem = 1
              · rw [h1, Nat.sub_self] at h2tp; rw [h2tp,
                  RegFile.get_x0] at hne; exact absurd rfl hne
              · omega
            let stC := divstep2SwarStep stB
            refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hs2Chk
              (Q := fun s3 =>
                s3.ms.pc = pcAt base 128 ∧ s3.ms.data.dmem = dm2 ∧ s3.ms.data.csrs = csrs2 ∧
                s3.ms.data.regs.get .a0 = stC.m ∧ s3.ms.data.regs.get .a1 = stC.f0 ∧
                s3.ms.data.regs.get .a2 = stC.g0 ∧ s3.ms.data.regs.get .s0 = stC.uv ∧
                s3.ms.data.regs.get .gp = stC.qr ∧ s3.ms.data.regs.get .tp =
                  BitVec.ofNat 32 (rem - 1) ∧
                (∀ r, r = .ra ∨ r = .sp ∨ r = .t0 ∨ r = .t1 ∨ r = .t2 ∨ r = .x26 ∨ r = .x27 →
                  s3.ms.data.regs.get r = rf0.get r) ∧
                s3.leak = tr2 ++ [.fetch (base + 68#32) 4,
                  .branch false] ++ divstepSwarStepLeak base 72) ?_) ?_
            · exact sl_divstepSwarStep h2a0 h2a1 h2a2 h2s0 h2gp fun rf3 h0 h1 h2 hs0' hgp' ho3 =>
                ⟨rfl, rfl, rfl, h0, h1, h2, hs0', hgp',
                  (ho3 .tp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide)).trans h2tp,
                  fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                    exact (ho3 _ (by
                      decide) (by decide) (by decide) (by decide) (by decide) (by
                      decide)
                      (by decide) (by decide) (by decide)).trans (h2o _ (by simp)), rfl⟩
            · rintro ⟨⟨⟨rf3, dm3, csrs3⟩, pc3⟩, tr3⟩
                ⟨rfl, rfl, rfl, h3a0, h3a1, h3a2, h3s0, h3gp, h3tp, h3o, h3tr⟩
              dsimp only at h3a0 h3a1 h3a2 h3s0 h3gp h3tp h3o h3tr
              refine byteStepCT_jal_step hjalFd (tgtOff := 8) (by
                rw [BitVec.add_assoc]; rfl) hbaseEv8 ?_
              have hstCeq : stC = divstep2SwarN (2 * (8 - (rem - 1))) st0 := by
                have hidx : 2 * (8 - (rem - 1)) = 2 * (8 - rem) + 1 + 1 := by omega
                rw [hidx, ← divstep2SwarN_step_comm, ← divstep2SwarN_step_comm]
              rw [hstCeq] at h3a0 h3a1 h3a2 h3s0 h3gp
              refine .done _ (.loop (rem - 1, tr3 ++ [.fetch (base + 128#32) 2, .jump])
                ⟨by omega, by omega, rfl, rfl, rfl,
                  by rw [RegFile.get_set_of_ne _ (by decide), h3a0],
                  by rw [RegFile.get_set_of_ne _ (by decide), h3a1],
                  by rw [RegFile.get_set_of_ne _ (by decide), h3a2],
                  by rw [RegFile.get_set_of_ne _ (by decide), h3s0],
                  by rw [RegFile.get_set_of_ne _ (by decide), h3gp],
                  by rw [RegFile.get_set_of_ne _ (by decide), h3tp],
                  fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                    (rw [RegFile.get_set_of_ne _ (by decide)]; exact h3o _ (by simp)), rfl⟩
                (by change rem - 1 < rem; omega) ?_)
              rintro s ⟨hs0', hs1', hs2', ha0', ha1', ha2', hs0v', hgp', ho', htr'⟩
              refine ⟨hs0', hs1', hs2', ha0', ha1', ha2', hs0v', hgp', ho', ?_⟩
              dsimp only at htr' ⊢; rw [htr', h3tr, h2tr, h1tr]
              obtain ⟨k, rfl⟩ : ∃ k, rem = k + 2 := ⟨rem - 2, by omega⟩
              rw [show k + 2 - 1 = k + 1 from rfl]
              simp only [divstepsLoopLeak, List.append_assoc, List.cons_append, List.nil_append]
    have hLoopAll := tailrec_loop
      (initial := (⟨⟨⟨rfL, dmL, csrsL⟩, pcAt base 8⟩, trL⟩ : MachineStateCT 32))
      (Ghost := Nat × LeakTrace 32) loopInv onExit
      (InvImage (· < ·) Prod.fst) (InvImage.wf Prod.fst Nat.lt_wfRel.wf) (8, trL)
      ⟨by simp, by simp, rfl, rfl, rfl, hLa0, hLa1, hLa2, hLs0, hLgp, hLtp, hLoth, rfl⟩
      hLoopStep (fun _ h => h)
    -- Step 3: 15-insn unpack (`+0x82 -> +0xa6`) + `ret` (`+0xa6`)!
    refine eventually_trans _ _ _ _ hLoopAll ?_
    rintro ⟨⟨⟨rfE, dmE, csrsE⟩, pcE⟩, trE⟩ ⟨rfl, rfl, rfl, hEa0, hEa1, hEa2, hEs0, hEgp, hEoth,
      hEtr⟩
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
        (∀ r, r = .ra ∨ r = .sp ∨ r = .t0 ∨ r = .t1 ∨ r = .t2 ∨ r = .x26 ∨ r = .x27 →
          sU.ms.data.regs.get r = rf0.get r) ∧
        sU.leak = trE ++
          [ .fetch (base + 130#32) 4, .fetch (base + 134#32) 2, .fetch (base + 136#32) 4
          , .fetch (base + 140#32) 2, .fetch (base + 142#32) 2, .fetch (base + 144#32) 2
          , .fetch (base + 146#32) 2, .fetch (base + 148#32) 2, .fetch (base + 150#32) 2
          , .fetch (base + 152#32) 2, .fetch (base + 154#32) 2, .fetch (base + 156#32) 2
          , .fetch (base + 158#32) 2, .fetch (base + 160#32) 4, .fetch (base + 164#32) 2 ]) ?_) ?_
    · unfold divstepsUnpackInsns
      refine sl_lui (v := 0x60000000#32) rfl fun u1 hu1 => ?_
      refine sl_lui (v := 0x00006000#32) rfl fun u2 hu2 => ?_
      refine sl_add (v := st15.uv + 0x00006000#32) (by
        rw [hu2, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
          hu1, RegFile.get_set_of_ne _ (by decide), hEs0]) fun u3 hu3 => ?_
      refine sl_slli (by decide) (v := (st15.uv + 0x00006000#32) <<< 16) (by rw [hu3,
        RegFile.get_set_same _ (by decide)]) fun u4 hu4 => ?_
      refine sl_srli (by decide) (v := ((st15.uv + 0x00006000#32) <<< 16) >>> 16) (by rw [hu4,
        RegFile.get_set_same _ (by decide)]) fun u5 hu5 => ?_
      refine sl_sub (v := uvU.1) (by
        rw [hu5, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
          hu4, RegFile.get_set_of_ne _ (by decide), hu3, RegFile.get_set_of_ne _ (by decide),
          hu2, RegFile.get_set_same _ (by decide)]; rfl) fun u6 hu6 => ?_
      refine sl_sub (v := st15.uv - uvU.1) (by
        rw [hu6, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
          hu5, RegFile.get_set_of_ne _ (by decide), hu4, RegFile.get_set_of_ne _ (by decide),
          hu3, RegFile.get_set_of_ne _ (by decide), hu2, RegFile.get_set_of_ne _ (by decide),
          hu1, RegFile.get_set_of_ne _ (by decide), hEs0]) fun u7 hu7 => ?_
      refine sl_add (v := (st15.uv - uvU.1) + 0x60000000#32) (by
        rw [hu7, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
          hu6, RegFile.get_set_of_ne _ (by decide), hu5, RegFile.get_set_of_ne _ (by decide),
          hu4, RegFile.get_set_of_ne _ (by decide), hu3, RegFile.get_set_of_ne _ (by decide),
          hu2, RegFile.get_set_of_ne _ (by decide), hu1,
            RegFile.get_set_same _ (by decide)]) fun u8 hu8 => ?_
      refine sl_srli (by decide) (v := ((st15.uv - uvU.1) + 0x60000000#32) >>> 16)
        (by rw [hu8, RegFile.get_set_same _ (by decide)]) fun u9 hu9 => ?_
      refine sl_sub (v := uvU.2) (by
        rw [hu9, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
          hu8, RegFile.get_set_of_ne _ (by decide), hu7, RegFile.get_set_of_ne _ (by decide),
          hu6, RegFile.get_set_of_ne _ (by decide), hu5, RegFile.get_set_of_ne _ (by decide),
          hu4, RegFile.get_set_of_ne _ (by decide), hu3, RegFile.get_set_of_ne _ (by decide),
          hu2, RegFile.get_set_same _ (by decide)]; rfl) fun u10 hu10 => ?_
      have hu10o : ∀ r, r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .s0 → u10.get r = rfE.get r :=
        fun r h3 h4 h5 hs0 => by
        rw [hu10, RegFile.get_set_of_ne _ hs0.symm, hu9, RegFile.get_set_of_ne _ hs0.symm,
          hu8, RegFile.get_set_of_ne _ hs0.symm, hu7, RegFile.get_set_of_ne _ hs0.symm,
          hu6, RegFile.get_set_of_ne _ h3.symm, hu5, RegFile.get_set_of_ne _ h3.symm,
          hu4, RegFile.get_set_of_ne _ h3.symm, hu3, RegFile.get_set_of_ne _ h3.symm,
          hu2, RegFile.get_set_of_ne _ h4.symm, hu1, RegFile.get_set_of_ne _ h5.symm]
      have hu10a3 : u10.get .a3 = uvU.1 := by
        rw [hu10, RegFile.get_set_of_ne _ (by decide), hu9, RegFile.get_set_of_ne _ (by decide),
          hu8, RegFile.get_set_of_ne _ (by decide), hu7, RegFile.get_set_of_ne _ (by decide),
          hu6, RegFile.get_set_same _ (by decide)]
      have hu10s0 : u10.get .s0 = uvU.2 := by rw [hu10, RegFile.get_set_same _ (by decide)]
      clear hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10
      refine sl_add (v := st15.qr) (by
        rw [RegFile.get_x0, BitVec.zero_add,
          hu10o .gp (by decide) (by decide) (by decide) (by decide), hEgp]) fun u11 hu11 => ?_
      refine sl_slli (by decide) (v := st15.qr <<< 16)
        (by rw [hu11, RegFile.get_set_same _ (by decide)]) fun u12 hu12 => ?_
      refine sl_srai (by decide) (v := qrU.1)
        (by rw [hu12, RegFile.get_set_same _ (by decide)]; rfl) fun u13 hu13 => ?_
      refine sl_sub (v := st15.qr - qrU.1) (by
        rw [hu13, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
          hu12, RegFile.get_set_of_ne _ (by decide), hu11, RegFile.get_set_of_ne _ (by decide),
          hu10o .gp (by decide) (by decide) (by decide) (by decide), hEgp]) fun u14 hu14 => ?_
      refine sl_srai (by decide) (v := qrU.2)
        (by rw [hu14, RegFile.get_set_same _ (by decide)]; rfl) fun u15 hu15 => ?_
      have hu15o : ∀ r, r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .s0 → r ≠ .s1 → u15.get r = rfE.get r :=
        fun r h3 h4 h5 hs0 hs1 => by
          rw [hu15, RegFile.get_set_of_ne _ hs1.symm, hu14, RegFile.get_set_of_ne _ hs1.symm,
            hu13, RegFile.get_set_of_ne _ h5.symm, hu12, RegFile.get_set_of_ne _ h5.symm,
            hu11, RegFile.get_set_of_ne _ h5.symm, hu10o r h3 h4 h5 hs0]
      refine execStraightLineCT_nil ⟨rfl, rfl, rfl,
        (hu15o .a0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hEa0,
        (hu15o .a1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hEa1,
        (hu15o .a2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hEa2,
        by rw [hu15, RegFile.get_set_of_ne _ (by decide), hu14, RegFile.get_set_of_ne _ (by decide),
          hu13, RegFile.get_set_of_ne _ (by decide), hu12, RegFile.get_set_of_ne _ (by decide),
          hu11, RegFile.get_set_of_ne _ (by decide), hu10a3],
        by rw [hu15, RegFile.get_set_of_ne _ (by decide), hu14, RegFile.get_set_of_ne _ (by decide),
          hu13, RegFile.get_set_of_ne _ (by decide), hu12, RegFile.get_set_of_ne _ (by decide),
          hu11, RegFile.get_set_of_ne _ (by decide), hu10s0],
        by rw [hu15, RegFile.get_set_of_ne _ (by decide), hu14, RegFile.get_set_of_ne _ (by decide),
          hu13, RegFile.get_set_same _ (by decide)],
        by rw [hu15, RegFile.get_set_same _ (by decide)],
        fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact (hu15o _ (by
            decide) (by decide) (by decide) (by decide) (by
            decide)).trans (hEoth _ (by simp)),
        by simp only [List.append_assoc, List.cons_append, List.nil_append]⟩
    · rintro ⟨⟨⟨rfU, dmU, csrsU⟩, pcU⟩, trU⟩
        ⟨rfl, rfl, rfl, hUa0, hUa1, hUa2, hUa3, hUs0, hUa5, hUs1, hUo, hUtr⟩
      dsimp only at hUa0 hUa1 hUa2 hUa3 hUs0 hUa5 hUs1 hUo hUtr
      refine byteStepCT_jr_done hretFd (hUo .ra (Or.inl rfl) |>.trans hra) hraEven ?_
      refine ⟨rfl, rfl, rfl, hUa0, hUa1, hUa2, hUa3, hUs0, hUa5, hUs1, hUo, ?_⟩
      rw [hUtr, hEtr, hLtr]
      simp only [divstepsSwar15Leak, List.append_assoc, List.cons_append, List.nil_append]

/-- **Shared `divsteps_swar_15` (`+0x00`) CT Theorem (Verified ONCE for Cores 1 & 3!):**
Runs 15 SWAR `divstep2` iterations (8 mid-exit 2x-unrolled iterations via `Kraken.tailrec_loop`)
and unpacks `(u, v, q, r)` into `(a3, s0, a5, s1)` with updated `(m, f0, g0)` in `(a0, a1, a2)`,
exact match to `SwarDivstepMath.divstepsSwarHalf 15`, 0 data memory accesses, preserving `ra`,
`sp`, `t0`, `t1`, `t2`, `x26`, `x27`. -/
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

/-- Exact 30-step composed `BitVec 32` output of `divsteps_n` (`m', u, v, q, r`). -/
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
    have hmlo' : -(2 ^ 31 : Int) + 2 ≤ s.m := by clear hf0 hg0; omega
    have hmhi' : s.m < (2 ^ 31 : Int) - 2 := by clear hf0 hg0; omega
    let st0 : SwarRegState :=
      ⟨BitVec.ofInt 32 s.m, f0, g0, packUV s.mat.u s.mat.v, packQR s.mat.q s.mat.r⟩
    have hstep := divstep2SwarStep_preserves_pack s (k + 1 + r)
      (by omega) (by omega) hmlo' hmhi' f0 g0 hf0 hg0
    rcases hst : divstep2SwarStep st0 with ⟨m1, f1, g1, uv1, qr1⟩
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

/-- Pure mathematical soundness of `divstepsN30Out`: matches `SwarDivstepMath.mDivstep2N 30`
for ANY integer `(m, f, g)` with `-(2^30) + 30 ≤ m ≤ 2^30 - 30` and 30-bit congruent `(f0, g0)`. -/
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
  have hf15 : (f0.toNat : Int) % (2 ^ 15 : Int) = f % (2 ^ 15 : Int) := by
    rw [← Int.emod_emod_of_dvd _ hdvd, hf0, Int.emod_emod_of_dvd _ hdvd]
  have hg15 : (g0.toNat : Int) % (2 ^ 15 : Int) = g % (2 ^ 15 : Int) := by
    rw [← Int.emod_emod_of_dvd _ hdvd, hg0, Int.emod_emod_of_dvd _ hdvd]
  have hS1 := divstepsSwarHalf_15_sound m f g (by omega) (by omega) f0 g0 hf15 hg15
  have hFG1 := divstep2SwarN_fg_mod 15 15 (by omega) ⟨m, f, g, SwarMat.id⟩
    (by omega) (by omega) f0 g0 hf0 hg0
  have hid1 : packUV SwarMat.id.u SwarMat.id.v = 0x00000001#32 := rfl
  have hid2 : packQR SwarMat.id.q SwarMat.id.r = 0x00010000#32 := rfl
  rw [hid1, hid2] at hFG1
  have hcomp := divsteps_15_15_compose_30 m f g
  dsimp only at hcomp
  generalize hs1 : mDivstep2N 15 ⟨m, f, g, SwarMat.id⟩ = s1 at hS1 hFG1 hcomp
  have hf1 : ((divstepsSwarHalf 15 (BitVec.ofInt 32 m) f0 g0).f0.toNat : Int) % (2 ^ 15 : Int) =
      s1.f % (2 ^ 15 : Int) := hFG1.2.2.1
  have hg1 : ((divstepsSwarHalf 15 (BitVec.ofInt 32 m) f0 g0).g0.toNat : Int) % (2 ^ 15 : Int) =
      s1.g % (2 ^ 15 : Int) := hFG1.2.2.2
  have hS2 := divstepsSwarHalf_15_sound s1.m s1.f s1.g hFG1.1 hFG1.2.1
    (divstepsSwarHalf 15 (BitVec.ofInt 32 m) f0 g0).f0
    (divstepsSwarHalf 15 (BitVec.ofInt 32 m) f0 g0).g0 hf1 hg1
  generalize hs2 : mDivstep2N 15 ⟨s1.m, s1.f, s1.g, SwarMat.id⟩ = s2 at hS2 hcomp
  have hmul := swarMatMul_bv32_exact s2.mat s1.mat
  dsimp only [divstepsN30Out, divstepsN30OutK]
  rw [hS1.1, hS1.2.1, hS1.2.2.1, hS1.2.2.2.1, hS1.2.2.2.2,
    hS2.1, hS2.2.1, hS2.2.2.1, hS2.2.2.2.1, hS2.2.2.2.2,
    hmul.1, hmul.2.1, hmul.2.2.1, hmul.2.2.2, hcomp]

private theorem sl_divstepsNMatMul {base sp ra m2 u1 v1 q1 r1 u2 v2 q2 r2 t2v : BitVec 32}
    {R : Mem 32 → Prop} {rf4 : RegFile 32} {dm4 : Mem 32} {csrs4 : CsrFile 32}
    {tr4 : LeakTrace 32} {Q : MachineStateCT 32 → Prop}
    (halSp16 : isAligned .W32 (sp + (-16#32)) = true)
    (hdm : dm4 =⋆ Eq ((UInt32.ofBitVec ra).At (sp + (-16#32))) ⋆ R)
    (ha0 : rf4.get .a0 = m2) (ha3 : rf4.get .a3 = u2) (hs0 : rf4.get .s0 = v2)
    (ha5 : rf4.get .a5 = q2) (hs1 : rf4.get .s1 = r2)
    (hx26 : rf4.get .x26 = u1) (hx27 : rf4.get .x27 = v1)
    (ht0 : rf4.get .t0 = q1) (ht1 : rf4.get .t1 = r1)
    (hsp : rf4.get .sp = sp + (-16#32)) (ht2 : rf4.get .t2 = t2v)
    (hcont : ∀ rf5 : RegFile 32,
      rf5.get .a0 = m2 → rf5.get .s0 = u2 * u1 + v2 * q1 →
      rf5.get .s1 = u2 * v1 + v2 * r1 → rf5.get .t0 = q2 * u1 + r2 * q1 →
      rf5.get .t1 = q2 * v1 + r2 * r1 → rf5.get .sp = sp →
      rf5.get .ra = ra → rf5.get .t2 = t2v →
      Q ⟨⟨⟨rf5, dm4, csrs4⟩, pcAt base 232⟩, tr4 ++
        [ .fetch (base + 184#32) 4, .fetch (base + 188#32) 4, .fetch (base + 192#32) 4
        , .fetch (base + 196#32) 4, .fetch (base + 200#32) 2, .fetch (base + 202#32) 2
        , .fetch (base + 204#32) 4, .fetch (base + 208#32) 4, .fetch (base + 212#32) 4
        , .fetch (base + 216#32) 4, .fetch (base + 220#32) 2, .fetch (base + 222#32) 2
        , .fetch (base + 224#32) 2, .fetch (base + 226#32) 2
        , .fetch (base + 228#32) 2, .load (sp + (-16#32)) .W32, .fetch (base + 230#32) 2 ]⟩) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf4, dm4, csrs4⟩, pcAt base 184⟩, tr4⟩ divstepsNMatMulInsns Q := by
  let uOut := u2 * u1 + v2 * q1
  let vOut := u2 * v1 + v2 * r1
  let qOut := q2 * u1 + r2 * q1
  let rOut := q2 * v1 + r2 * r1
  unfold divstepsNMatMulInsns
  refine sl_mul (v := u2 * u1) (by rw [ha3, hx26]) fun m1 hm1 => ?_
  refine sl_mul (v := v2 * q1) (by
    rw [hm1, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hs0,
      ht0]) fun m2' hm2 => ?_
  refine sl_mul (v := u2 * v1) (by
    rw [hm2, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hm1, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ha3,
        hx27]) fun m3 hm3 => ?_
  refine sl_mul (v := v2 * r1) (by
    rw [hm3, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hm2, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hm1, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hs0,
        ht1]) fun m4 hm4 => ?_
  refine sl_add (v := uOut) (by
    rw [hm4, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hm3, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hm2, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hm1, RegFile.get_set_same _ (by decide)]) fun m5 hm5 => ?_
  refine sl_add (v := vOut) (by
    rw [hm5, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hm4, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hm3, RegFile.get_set_same _ (by decide)]) fun m6 hm6 => ?_
  have hm6o : ∀ r, r ≠ .a4 → r ≠ .gp → r ≠ .tp → r ≠ .a1 → m6.get r = rf4.get r :=
    fun r h4 hgp htp h1' => by
    rw [hm6, RegFile.get_set_of_ne _ htp.symm, hm5, RegFile.get_set_of_ne _ h4.symm,
      hm4, RegFile.get_set_of_ne _ h1'.symm, hm3, RegFile.get_set_of_ne _ htp.symm,
      hm2, RegFile.get_set_of_ne _ hgp.symm, hm1, RegFile.get_set_of_ne _ h4.symm]
  have hm6a4 : m6.get .a4 = uOut := by
    rw [hm6, RegFile.get_set_of_ne _ (by decide), hm5, RegFile.get_set_same _ (by decide)]
  have hm6tp : m6.get .tp = vOut := by rw [hm6, RegFile.get_set_same _ (by decide)]
  clear hm1 hm2 hm3 hm4 hm5 hm6
  refine sl_mul (v := q2 * v1) (by
    rw [hm6o .a5 (by decide) (by decide) (by decide) (by decide), ha5,
      hm6o .x27 (by decide) (by decide) (by decide) (by decide), hx27]) fun m7 hm7 => ?_
  refine sl_mul (v := r2 * r1) (by
    rw [hm7, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hm6o .s1 (by decide) (by decide) (by decide) (by decide), hs1,
      hm6o .t1 (by decide) (by decide) (by decide) (by decide), ht1]) fun m8 hm8 => ?_
  refine sl_mul (v := q2 * u1) (by
    rw [hm8, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hm7, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hm6o .a5 (by decide) (by decide) (by decide) (by decide), ha5,
      hm6o .x26 (by decide) (by decide) (by decide) (by decide), hx26]) fun m9 hm9 => ?_
  refine sl_mul (v := r2 * q1) (by
    rw [hm9, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hm8, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hm7, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hm6o .s1 (by decide) (by decide) (by decide) (by decide), hs1,
      hm6o .t0 (by decide) (by decide) (by decide) (by decide), ht0]) fun m10 hm10 => ?_
  refine sl_add (v := rOut) (by
    rw [hm10, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hm9, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hm8, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hm7, RegFile.get_set_same _ (by decide), BitVec.add_comm]) fun m11 hm11 => ?_
  refine sl_add (v := qOut) (by
    rw [hm11, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hm10, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hm9, RegFile.get_set_same _ (by decide), BitVec.add_comm]) fun m12 hm12 => ?_
  have hm12o : ∀ r, r ≠ .gp → r ≠ .t1 → r ≠ .a1 → r ≠ .t0 → m12.get r = m6.get r :=
    fun r hgp ht1' h1' ht0' => by
    rw [hm12, RegFile.get_set_of_ne _ ht0'.symm, hm11, RegFile.get_set_of_ne _ ht1'.symm,
      hm10, RegFile.get_set_of_ne _ ht0'.symm, hm9, RegFile.get_set_of_ne _ h1'.symm,
      hm8, RegFile.get_set_of_ne _ ht1'.symm, hm7, RegFile.get_set_of_ne _ hgp.symm]
  have hm12t0 : m12.get .t0 = qOut := by rw [hm12, RegFile.get_set_same _ (by decide)]
  have hm12t1 : m12.get .t1 = rOut := by
    rw [hm12, RegFile.get_set_of_ne _ (by decide), hm11, RegFile.get_set_same _ (by decide)]
  clear hm7 hm8 hm9 hm10 hm11 hm12
  refine sl_add (v := uOut) (by
    rw [RegFile.get_x0, BitVec.zero_add, hm12o .a4 (by decide) (by decide) (by decide) (by decide),
      hm6a4]) fun m13 hm13 => ?_
  refine sl_add (v := vOut) (by
    rw [RegFile.get_x0, BitVec.zero_add, hm13, RegFile.get_set_of_ne _ (by decide),
      hm12o .tp (by decide) (by decide) (by decide) (by decide), hm6tp]) fun m14 hm14 => ?_
  refine sl_lw (a := sp + (-16#32)) (v := ra) (R := R)
    (by
      rw [hm14, RegFile.get_set_of_ne _ (by decide), hm13, RegFile.get_set_of_ne _ (by decide),
        hm12o .sp (by decide) (by decide) (by decide) (by decide),
        hm6o .sp (by decide) (by decide) (by decide) (by decide),
        hsp, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero])
    hdm halSp16 fun m15 hm15 => ?_
  refine sl_addi (v := sp) (by
    rw [hm15, RegFile.get_set_of_ne _ (by decide), hm14, RegFile.get_set_of_ne _ (by decide),
      hm13, RegFile.get_set_of_ne _ (by decide),
        hm12o .sp (by decide) (by decide) (by decide) (by decide),
      hm6o .sp (by decide) (by decide) (by decide) (by decide), hsp,
      show (16 : Int64).toBitVec.setWidth 32 = 16#32 from rfl, BitVec.add_assoc,
      show (-16#32 : BitVec 32) + 16#32 = 0#32 from rfl, BitVec.add_zero]) fun m16 hm16 => ?_
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine execStraightLineCT_nil ?_
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using hcont m16
    (by
      rw [hm16, RegFile.get_set_of_ne _ (by decide), hm15, RegFile.get_set_of_ne _ (by decide),
        hm14, RegFile.get_set_of_ne _ (by decide), hm13, RegFile.get_set_of_ne _ (by decide),
        hm12o .a0 (by decide) (by decide) (by decide) (by decide),
        hm6o .a0 (by decide) (by decide) (by decide) (by decide), ha0])
    (by
      rw [hm16, RegFile.get_set_of_ne _ (by decide), hm15, RegFile.get_set_of_ne _ (by decide),
        hm14, RegFile.get_set_of_ne _ (by decide), hm13, RegFile.get_set_same _ (by decide)])
    (by
      rw [hm16, RegFile.get_set_of_ne _ (by decide), hm15, RegFile.get_set_of_ne _ (by decide),
        hm14, RegFile.get_set_same _ (by decide)])
    (by
      rw [hm16, RegFile.get_set_of_ne _ (by decide), hm15, RegFile.get_set_of_ne _ (by decide),
        hm14, RegFile.get_set_of_ne _ (by decide), hm13, RegFile.get_set_of_ne _ (by decide),
          hm12t0])
    (by
      rw [hm16, RegFile.get_set_of_ne _ (by decide), hm15, RegFile.get_set_of_ne _ (by decide),
        hm14, RegFile.get_set_of_ne _ (by decide), hm13, RegFile.get_set_of_ne _ (by decide),
          hm12t1])
    (by rw [hm16, RegFile.get_set_same _ (by decide)])
    (by rw [hm16, RegFile.get_set_of_ne _ (by decide), hm15, RegFile.get_set_same _ (by decide)])
    (by
      rw [hm16, RegFile.get_set_of_ne _ (by decide), hm15, RegFile.get_set_of_ne _ (by decide),
        hm14, RegFile.get_set_of_ne _ (by decide), hm13, RegFile.get_set_of_ne _ (by decide),
        hm12o .t2 (by decide) (by decide) (by decide) (by decide),
        hm6o .t2 (by decide) (by decide) (by decide) (by decide), ht2])

private theorem isAligned_w32_sub16 {a : BitVec 32} (ha : isAligned .W32 a = true) :
    isAligned .W32 (a + (-16#32)) = true :=
  isAligned_w32_add ha 4294967280 (by decide)

private theorem add_even_getLsbD0 {a : BitVec 32} (ha : a.toNat % 2 = 0) {k : Nat}
    (hk : k % 2 = 0) : (a + BitVec.ofNat 32 k).getLsbD 0 = false := by
  simp only [BitVec.getLsbD, Nat.testBit_zero, BitVec.toNat_add, BitVec.toNat_ofNat,
    decide_eq_false_iff_not]
  omega

private theorem add_even_mod2 {a : BitVec 32} (ha : a.toNat % 2 = 0) {k : Nat}
    (hk : k % 2 = 0) : (a + BitVec.ofNat 32 k).toNat % 2 = 0 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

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
    rw [sharedDivstepsWords_length]; omega
  have hproChk := checkStraightLineBlock_of_halfStream (h0 :=
    84) hfit' hbaseEven divsteps_streams_ok.2.2.2.2.2.2.2.2.1
  have hjal1Fd := fetchDecode_of_halfStream_single (h0 :=
    86) hfit' hbaseEven divsteps_streams_ok.2.2.2.2.2.2.2.2.2.1
  have hsv1Chk := checkStraightLineBlock_of_halfStream (h0 :=
    87) hfit' hbaseEven divsteps_streams_ok.2.2.2.2.2.2.2.2.2.2.1
  have hjal2Fd := fetchDecode_of_halfStream_single (h0 :=
    91) hfit' hbaseEven divsteps_streams_ok.2.2.2.2.2.2.2.2.2.2.2.1
  have hmulChk := checkStraightLineBlock_of_halfStream (h0 :=
    92) hfit' hbaseEven divsteps_streams_ok.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hretFd := fetchDecode_of_halfStream_single (h0 :=
    116) hfit' hbaseEven divsteps_streams_ok.2.2.2.2.2.2.2.2.2.2.2.2.2
  have halSp16 : isAligned .W32 (sp + (-16#32)) = true := isAligned_w32_sub16 halSp
  have hbaseEv174 : (base + 174#32).getLsbD 0 = false :=
    add_even_getLsbD0 hbaseEven (k := 174) (by decide)
  have hbaseEv184 : (base + 184#32).getLsbD 0 = false :=
    add_even_getLsbD0 hbaseEven (k := 184) (by decide)
  let h1 := divstepsSwarHalf n15 m f0 g0
  let h2 := divstepsSwarHalf n15 h1.m h1.f0 h1.g0
  -- Step 1: `addi sp, sp, -16; sw ra, 0(sp)` (`+0xa8 -> +0xac`)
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
      (by rw [hr1, RegFile.get_set_of_ne _ (by decide), hra]) hmem halSp16 fun dm1 hdm1 => ?_
    refine execStraightLineCT_nil ⟨rfl, rfl, hdm1,
      by rw [hr1, RegFile.get_set_of_ne _ (by decide), ha0],
      by rw [hr1, RegFile.get_set_of_ne _ (by decide), ha1],
      by rw [hr1, RegFile.get_set_of_ne _ (by decide), ha2],
      by rw [hr1, RegFile.get_set_same _ (by decide)],
      by rw [hr1, RegFile.get_set_of_ne _ (by decide)],
      by simp only [List.append_assoc, List.cons_append, List.nil_append]⟩
  · -- Step 2: `jal ra, divsteps_swar_15` (`+0xac -> +0x00 -> +0xae`)
    rintro ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩ ⟨rfl, rfl, hdm1, h1a0, h1a1, h1a2, h1sp, h1t2, h1tr⟩
    dsimp only at hdm1 h1a0 h1a1 h1a2 h1sp h1t2 h1tr
    have hbaseEv0 : (base + BitVec.ofNat 32 0).toNat % 2 = 0 :=
      add_even_mod2 hbaseEven (k := 0) (by decide)
    refine byteStepCT_jal_step hjal1Fd (tgtOff := 0) (by rw [BitVec.add_assoc]; rfl) hbaseEv0 ?_
    refine eventually_trans _ _ _ _
      (divsteps_swar_15_ct_aux n15 hn15 (base := base) (ra := base + 174#32) hfit hbaseEven
        (by rw [RegFile.get_set_of_ne _ (by decide), h1a0])
        (by rw [RegFile.get_set_of_ne _ (by decide), h1a1])
        (by rw [RegFile.get_set_of_ne _ (by decide), h1a2])
        (by rw [RegFile.get_set_same _ (by decide)]) hbaseEv174) ?_
    rintro ⟨⟨⟨rf2, dm2, csrs2⟩, pc2⟩, tr2⟩
      ⟨h2pc, rfl, rfl, h2a0, h2a1, h2a2, h2a3, h2s0, h2a5, h2s1, h2o, h2tr⟩
    dsimp only at h2pc h2a0 h2a1 h2a2 h2a3 h2s0 h2a5 h2s1 h2o h2tr
    have h2pc' : pc2 = pcAt base 174 := h2pc
    subst h2pc'
    have h2sp : rf2.get .sp = sp + (-16#32) := by
      rw [h2o .sp (by simp), RegFile.get_set_of_ne _ (by decide), h1sp]
    have h2t2 : rf2.get .t2 = rf0.get .t2 := by
      rw [h2o .t2 (by simp), RegFile.get_set_of_ne _ (by decide), h1t2]
    -- Step 3: Save `(u1, v1, q1, r1)` in `(x26, x27, t0, t1)` (`+0xae -> +0xb6`)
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
      refine sl_add (v := h1.u) (by rw [RegFile.get_x0, BitVec.zero_add, h2a3]) fun q1 hq1 => ?_
      refine sl_add (v := h1.v) (by rw [RegFile.get_x0, BitVec.zero_add, hq1,
        RegFile.get_set_of_ne _ (by decide), h2s0]) fun q2 hq2 => ?_
      refine sl_add (v := h1.q) (by rw [RegFile.get_x0, BitVec.zero_add, hq2,
        RegFile.get_set_of_ne _ (by decide), hq1, RegFile.get_set_of_ne _ (by decide),
          h2a5]) fun q3 hq3 => ?_
      refine sl_add (v := h1.r) (by rw [RegFile.get_x0, BitVec.zero_add, hq3,
        RegFile.get_set_of_ne _ (by decide), hq2, RegFile.get_set_of_ne _ (by decide), hq1,
          RegFile.get_set_of_ne _ (by decide), h2s1]) fun q4 hq4 => ?_
      have hq4o : ∀ r, r ≠ .x26 → r ≠ .x27 → r ≠ .t0 → r ≠ .t1 → q4.get r = rf2.get r :=
        fun r h26 h27 ht0 ht1 => by
        rw [hq4, RegFile.get_set_of_ne _ ht1.symm, hq3, RegFile.get_set_of_ne _ ht0.symm,
          hq2, RegFile.get_set_of_ne _ h27.symm, hq1, RegFile.get_set_of_ne _ h26.symm]
      refine execStraightLineCT_nil ⟨rfl, rfl, rfl,
        (hq4o .a0 (by decide) (by decide) (by decide) (by decide)).trans h2a0,
        (hq4o .a1 (by decide) (by decide) (by decide) (by decide)).trans h2a1,
        (hq4o .a2 (by decide) (by decide) (by decide) (by decide)).trans h2a2,
        by rw [hq4, RegFile.get_set_of_ne _ (by decide), hq3, RegFile.get_set_of_ne _ (by decide),
          hq2, RegFile.get_set_of_ne _ (by decide), hq1, RegFile.get_set_same _ (by decide)],
        by rw [hq4, RegFile.get_set_of_ne _ (by decide), hq3, RegFile.get_set_of_ne _ (by decide),
          hq2, RegFile.get_set_same _ (by decide)],
        by rw [hq4, RegFile.get_set_of_ne _ (by decide), hq3, RegFile.get_set_same _ (by decide)],
        by rw [hq4, RegFile.get_set_same _ (by decide)],
        (hq4o .sp (by decide) (by decide) (by decide) (by decide)).trans h2sp,
        (hq4o .t2 (by decide) (by decide) (by decide) (by decide)).trans h2t2,
        by simp only [List.append_assoc, List.cons_append, List.nil_append]⟩
    · -- Step 4: Second `jal ra, divsteps_swar_15` (`+0xb6 -> +0x00 -> +0xb8`)
      rintro ⟨⟨⟨rf3, dm3, csrs3⟩, pc3⟩, tr3⟩
        ⟨rfl, rfl, rfl, h3a0, h3a1, h3a2, h3x26, h3x27, h3t0, h3t1, h3sp, h3t2, h3tr⟩
      dsimp only at h3a0 h3a1 h3a2 h3x26 h3x27 h3t0 h3t1 h3sp h3t2 h3tr
      refine byteStepCT_jal_step hjal2Fd (tgtOff := 0) (by rw [BitVec.add_assoc]; rfl) hbaseEv0 ?_
      refine eventually_trans _ _ _ _
        (divsteps_swar_15_ct_aux n15 hn15 (base := base) (ra := base + 184#32) hfit hbaseEven
          (by rw [RegFile.get_set_of_ne _ (by decide), h3a0])
          (by rw [RegFile.get_set_of_ne _ (by decide), h3a1])
          (by rw [RegFile.get_set_of_ne _ (by decide), h3a2])
          (by rw [RegFile.get_set_same _ (by decide)]) hbaseEv184) ?_
      rintro ⟨⟨⟨rf4, dm4, csrs4⟩, pc4⟩, tr4⟩
        ⟨h4pc, rfl, rfl, h4a0, _, _, h4a3, h4s0, h4a5, h4s1, h4o, h4tr⟩
      dsimp only at h4pc h4a0 h4a3 h4s0 h4a5 h4s1 h4o h4tr
      have h4pc' : pc4 = pcAt base 184 := h4pc
      subst h4pc'
      have h4x26 : rf4.get .x26 = h1.u := by rw [h4o .x26 (by simp),
        RegFile.get_set_of_ne _ (by decide), h3x26]
      have h4x27 : rf4.get .x27 = h1.v := by rw [h4o .x27 (by simp),
        RegFile.get_set_of_ne _ (by decide), h3x27]
      have h4t0 : rf4.get .t0 = h1.q := by rw [h4o .t0 (by simp),
        RegFile.get_set_of_ne _ (by decide), h3t0]
      have h4t1 : rf4.get .t1 = h1.r := by rw [h4o .t1 (by simp),
        RegFile.get_set_of_ne _ (by decide), h3t1]
      have h4sp : rf4.get .sp = sp + (-16#32) := by rw [h4o .sp (by simp),
        RegFile.get_set_of_ne _ (by decide), h3sp]
      have h4t2 : rf4.get .t2 = rf0.get .t2 := by rw [h4o .t2 (by simp),
        RegFile.get_set_of_ne _ (by decide), h3t2]
      -- Step 5: 16-insn 2x2 matrix multiply + restore `ra`/`sp` (`+0xb8 -> +0xe8`) + `ret`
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
      · exact sl_divstepsNMatMul halSp16 hdm1 h4a0 h4a3 h4s0 h4a5 h4s1 h4x26 h4x27 h4t0 h4t1 h4sp
          h4t2
          fun rf5 ha0' hs0' hs1' ht0' ht1' hsp' hra' ht2' =>
            ⟨rfl, rfl, rfl, ha0', hs0', hs1', ht0', ht1', hsp', hra', ht2', rfl⟩
      · rintro ⟨⟨⟨rf5, dm5, csrs5⟩, pc5⟩, tr5⟩
          ⟨rfl, rfl, rfl, h5a0, h5s0, h5s1, h5t0, h5t1, h5sp, h5ra, h5t2, h5tr⟩
        dsimp only at h5a0 h5s0 h5s1 h5t0 h5t1 h5sp h5ra h5t2 h5tr
        refine byteStepCT_jr_done hretFd h5ra hraEven ?_
        refine ⟨rfl, hdm1, rfl, h5a0, h5s0, h5s1, h5t0, h5t1, h5sp, h5ra, h5t2, ?_⟩
        rw [h5tr, h4tr, h3tr, h2tr, h1tr]
        simp only [divstepsNLeak, List.append_assoc, List.cons_append, List.nil_append]

/-- **Shared `divsteps_n` (`+0xa8`) CT Theorem (Verified ONCE for Cores 1 & 3!):**
Runs two consecutive `divsteps_swar_15` calls + 2×2 matrix multiply, returning `(m', u, v, q, r)`
in `(a0, s0, s1, t0, t1)` matching `divstepsN30Out m f0 g0` (and hence `mDivstep2N 30`), using 1
stack word at `sp - 16`, restoring `sp` and `ra`, with pure CT trace `divstepsNLeak base sp ra`. -/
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
