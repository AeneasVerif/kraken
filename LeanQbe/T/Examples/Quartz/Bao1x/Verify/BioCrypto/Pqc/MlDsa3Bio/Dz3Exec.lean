/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio.BarrierExec

/-!
# Concrete `w5_dz3_{4487,65}_c{0,1,2}` Kahn Broadcast & Halt Execution (`Pqc.MlDsa3Bio.Dz3Exec`)

Complete concrete from-reset `CoreIoExec` proofs across all 6 `w5_dz3_{4487,65}_c{0,1,2}`
3-core oblivious danger-zone evaluator binaries for arbitrary secret 24-bit `arg`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio

open Kraken
open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa

@[expose] public section

/-! ## 1. Certified 68-Byte `_start..0x0044` Sub-Images & Layout Helpers (ALL 6 Binaries) -/

/-- Exact 68-byte `_start..0x0044` sub-image for all 6 `w5_dz3_{4487,65}_c{0,1,2}` binaries. -/
def dz3StartSubr : Dz3Variant → Lane3 → ByteArray
  | .v4487, ⟨0, _⟩ => ByteArray.mk #[
      0x37, 0x11, 0x00, 0x00, 0x13, 0x01, 0x01, 0x80, 0x13, 0x01, 0x01, 0xee,
      0xc2, 0x82, 0x0d, 0x22, 0x96, 0x88, 0x01, 0x00, 0x13, 0xf3, 0xf2, 0x0f,
      0x93, 0xd2, 0x82, 0x00, 0x1a, 0xc0, 0x16, 0xc2, 0x01, 0x2a, 0x02, 0x43,
      0x63, 0x00, 0x03, 0x02, 0x85, 0x43, 0x01, 0x00, 0x63, 0x06, 0x73, 0x02,
      0x89, 0x43, 0x01, 0x00, 0x63, 0x06, 0x73, 0x04, 0x8d, 0x43, 0x01, 0x00,
      0x63, 0x00, 0x73, 0x06, 0x00, 0x00, 0x00, 0x00 ]
  | .v4487, ⟨1, _⟩ => ByteArray.mk #[
      0x37, 0x11, 0x00, 0x00, 0x13, 0x01, 0x01, 0x80, 0x13, 0x01, 0x01, 0xee,
      0x11, 0x2a, 0x01, 0x00, 0xc6, 0x82, 0x16, 0x89, 0x13, 0xf3, 0xf2, 0x0f,
      0x93, 0xd2, 0x82, 0x00, 0x1a, 0xc0, 0x16, 0xc2, 0x01, 0x22, 0x02, 0x43,
      0x63, 0x00, 0x03, 0x02, 0x85, 0x43, 0x01, 0x00, 0x63, 0x06, 0x73, 0x02,
      0x89, 0x43, 0x01, 0x00, 0x63, 0x06, 0x73, 0x04, 0x8d, 0x43, 0x01, 0x00,
      0x63, 0x00, 0x73, 0x06, 0x00, 0x00, 0x00, 0x00 ]
  | .v4487, ⟨2, _⟩ => ByteArray.mk #[
      0x37, 0x11, 0x00, 0x00, 0x13, 0x01, 0x01, 0x80, 0x13, 0x01, 0x01, 0xee,
      0x01, 0x2a, 0x01, 0x00, 0xca, 0x82, 0x01, 0x00, 0x13, 0xf3, 0xf2, 0x0f,
      0x93, 0xd2, 0x82, 0x00, 0x1a, 0xc0, 0x16, 0xc2, 0xf5, 0x28, 0x02, 0x43,
      0x63, 0x00, 0x03, 0x02, 0x85, 0x43, 0x01, 0x00, 0x63, 0x06, 0x73, 0x02,
      0x89, 0x43, 0x01, 0x00, 0x63, 0x06, 0x73, 0x04, 0x8d, 0x43, 0x01, 0x00,
      0x63, 0x00, 0x73, 0x06, 0x00, 0x00, 0x00, 0x00 ]
  | .v65, ⟨0, _⟩ => ByteArray.mk #[
      0x37, 0x11, 0x00, 0x00, 0x13, 0x01, 0x01, 0x80, 0x13, 0x01, 0x01, 0xb2,
      0xc2, 0x82, 0x09, 0x22, 0x96, 0x88, 0x01, 0x00, 0x13, 0xf3, 0xf2, 0x0f,
      0x93, 0xd2, 0x82, 0x00, 0x1a, 0xc0, 0x16, 0xc2, 0xc5, 0x28, 0x02, 0x43,
      0x63, 0x00, 0x03, 0x02, 0x85, 0x43, 0x01, 0x00, 0x63, 0x04, 0x73, 0x02,
      0x89, 0x43, 0x01, 0x00, 0x63, 0x04, 0x73, 0x04, 0x8d, 0x43, 0x01, 0x00,
      0x63, 0x0e, 0x73, 0x04, 0x00, 0x00, 0x00, 0x00 ]
  | .v65, ⟨1, _⟩ => ByteArray.mk #[
      0x37, 0x11, 0x00, 0x00, 0x13, 0x01, 0x01, 0x80, 0x13, 0x01, 0x01, 0xb2,
      0xd5, 0x28, 0x01, 0x00, 0xc6, 0x82, 0x16, 0x89, 0x13, 0xf3, 0xf2, 0x0f,
      0x93, 0xd2, 0x82, 0x00, 0x1a, 0xc0, 0x16, 0xc2, 0xc5, 0x20, 0x02, 0x43,
      0x63, 0x00, 0x03, 0x02, 0x85, 0x43, 0x01, 0x00, 0x63, 0x04, 0x73, 0x02,
      0x89, 0x43, 0x01, 0x00, 0x63, 0x04, 0x73, 0x04, 0x8d, 0x43, 0x01, 0x00,
      0x63, 0x0e, 0x73, 0x04, 0x00, 0x00, 0x00, 0x00 ]
  | .v65, ⟨2, _⟩ => ByteArray.mk #[
      0x37, 0x11, 0x00, 0x00, 0x13, 0x01, 0x01, 0x80, 0x13, 0x01, 0x01, 0xb2,
      0xc5, 0x28, 0x01, 0x00, 0xca, 0x82, 0x01, 0x00, 0x13, 0xf3, 0xf2, 0x0f,
      0x93, 0xd2, 0x82, 0x00, 0x1a, 0xc0, 0x16, 0xc2, 0xf1, 0x28, 0x02, 0x43,
      0x63, 0x00, 0x03, 0x02, 0x85, 0x43, 0x01, 0x00, 0x63, 0x04, 0x73, 0x02,
      0x89, 0x43, 0x01, 0x00, 0x63, 0x04, 0x73, 0x04, 0x8d, 0x43, 0x01, 0x00,
      0x63, 0x0e, 0x73, 0x04, 0x00, 0x00, 0x00, 0x00 ]

theorem dz3_start_subimage (v : Dz3Variant) (c : Lane3) :
    SubImageAt (bioImageTextBytes (dz3Img v c)) (dz3StartSubr v c) 0#32 0#32 := by
  cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;>
    exact subImageAt_of_checkBio (by decide +kernel)

private theorem dz3_start_code {v : Dz3Variant} {c : Lane3} {sh : BioSharedState}
    (him : ImemMatchesImage (sh.imems.get (laneCoreId c)) (dz3Img v c)) :
    bioCodeMatchesImage (laneCoreId c) sh (dz3StartSubr v c) 0#32 :=
  bioCodeMatchesImage_of_subImageAt
    (mldsa3Bio_codeMatchesImage
      (by cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide) him)
    (dz3_start_subimage v c)

def dz3SpImm : Dz3Variant → Int64 | .v4487 => -288 | .v65 => -1248
def dz3SpWord0 : Dz3Variant → BitVec 10 | .v4487 => 440#10 | .v65 => 200#10
def dz3SpWord1 : Dz3Variant → BitVec 10 | .v4487 => 441#10 | .v65 => 201#10
def dz3SpBaseV : Dz3Variant → BitVec 32 | .v4487 => 0x06e0#32 | .v65 => 0x0320#32
def dz3Jal1Imm : Dz3Variant → Lane3 → Int64
  | .v4487, ⟨0, _⟩ => 0x122 | .v4487, ⟨1, _⟩ => 0x114 | .v4487, ⟨2, _⟩ => 0x110
  | .v65,   ⟨0, _⟩ => 0x102 | .v65,   ⟨1, _⟩ => 0x0f4 | .v65,   ⟨2, _⟩ => 0x0f0
def dz3Jal2Imm : Dz3Variant → Lane3 → Int64
  | .v4487, ⟨0, _⟩ => 0x110 | .v4487, ⟨1, _⟩ => 0x100 | .v4487, ⟨2, _⟩ => 0x0fc
  | .v65,   ⟨0, _⟩ => 0x0f0 | .v65,   ⟨1, _⟩ => 0x0e0 | .v65,   ⟨2, _⟩ => 0x0dc
def dz3Beq1Imm : Dz3Variant → Int64 | .v4487 => 44 | .v65 => 40
def dz3Beq2Imm : Dz3Variant → Int64 | .v4487 => 76 | .v65 => 72
def dz3Beq3Imm : Dz3Variant → Int64 | .v4487 => 96 | .v65 => 92

private theorem dz3_sz (v : Dz3Variant) (c : Lane3) :
    (0#32 : BitVec 32).toNat + (dz3StartSubr v c).size ≤ 0x1000 := by
  cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide

private theorem dz3_size (v : Dz3Variant) (c : Lane3) : (dz3StartSubr v c).size = 68 := by
  cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide

local macro "dz_dec " hcm:term:max off:term:max op:term:max sz:term:max hchk:term:max : term =>
  `(decode_of_checkSubInstr3 $hcm (off := $off) (op := $op) (sz := $sz)
    (by decide) (by rw [dz3_size]; decide) (dz3_sz _ _) $hchk)

/-! ## 2. Exact From-Reset `_start` → `barrier_3core` #1 Execution (ALL 6 Binaries) -/

/-- Shared 3-step `sp` setup (`0x0000..0x000c`) across all 6 `w5_dz3` binaries. -/
private theorem dz3_sp_setup_exec (v : Dz3Variant) (c : Lane3) (core : BioCoreState)
    (sh : BioSharedState) (k0 k1 k2 : BitVec 30)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none) (hpc : core.pc = 0#32)
    (him : ImemMatchesImage (sh.imems.get (laneCoreId c)) (dz3Img v c)) :
    CoreIoExec (laneCoreId c) core sh [k0, k1, k2]
      { core with pc := 0x000c#32, regs := core.regs.set .sp (dz3SpBaseV v) } sh []
      [0x0000#32, 0x0004#32, 0x0008#32] := by
  have hcm := dz3_start_code him
  obtain ⟨_, hd0, hop0, hsz0, hwf0, hng0⟩ := dz_dec hcm 0 (.LUI .sp (.int64 1)) 4
    (by cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide)
  obtain ⟨_, hd1, hop1, hsz1, hwf1, hng1⟩ := dz_dec hcm 4 (.ADDI .sp .sp (.int64 (-2048))) 4
    (by cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide)
  obtain ⟨_, hd2, hop2, hsz2, hwf2, hng2⟩ := dz_dec hcm 8 (.ADDI .sp .sp (.int64 (dz3SpImm v))) 4
    (by cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide)
  have hs0 := coreIoExec_lui (cid := laneCoreId c) (c := core) (sh := sh) k0 hnt hnp (hpc ▸ hd0)
    hwf0 hng0 hop0 (by decide) (by decide)
  have hs1 := coreIoExec_addi (cid := laneCoreId c)
    (c := { core with pc := 0x0004#32, regs := core.regs.set .sp 0x1000#32 }) (sh := sh) k1 hnt
    hnp hd1 hwf1 hng1 hop1 (by decide) (by decide)
  have hs2 := coreIoExec_addi (cid := laneCoreId c)
    (c := { core with pc := 0x0008#32, regs := core.regs.set .sp 0x0800#32 }) (sh := sh) k2 hnt
    hnp hd2 hwf2 hng2 hop2 (by decide) (by decide)
  have h1 : (if Reg.sp = Reg.x0 then core.regs.set .sp 0x1000#32
      else (core.regs.set .sp 0x1000#32).set .sp
        ((core.regs.set .sp 0x1000#32).get .sp + BitVec.setWidth 32 (-2048 : Int64).toBitVec)) =
      core.regs.set .sp 0x0800#32 := by
    cases core.regs
    simp only [show ¬(Reg.sp = Reg.x0) by decide, ↓reduceIte, BioRegs.set,
      BioRegs.get, show (0x1000#32 : BitVec 32) + BitVec.setWidth 32 (-2048 : Int64).toBitVec =
      0x0800#32 by decide]
  have h2 : (if Reg.sp = Reg.x0 then core.regs.set .sp 0x0800#32
      else (core.regs.set .sp 0x0800#32).set .sp
        ((core.regs.set .sp 0x0800#32).get .sp + BitVec.setWidth 32 (dz3SpImm v).toBitVec)) =
      core.regs.set .sp (dz3SpBaseV v) := by
    cases core.regs
    simp only [show ¬(Reg.sp = Reg.x0) by decide, ↓reduceIte, BioRegs.set,
      BioRegs.get, show (0x0800#32 : BitVec 32) + BitVec.setWidth 32 (dz3SpImm v).toBitVec =
      dz3SpBaseV v by cases v <;> decide]
  dsimp only at hs0 hs1 hs2
  rw [hpc, hsz0, show BitVec.signExtend 32 (BitVec.setWidth 32 (Int64.toBitVec 1) <<< 12) =
    0x1000#32 by decide] at hs0
  rw [hsz1, h1] at hs1
  rw [hsz2, h2] at hs2
  exact (hs0.trans hs1).trans hs2

/-- Exact 5-step from-reset start on `w5_dz3_{4487,65}_c0`: sets `sp`, pops `dz3HaltWord arg`
from FIFO `0` into `x5`, and calls `barrier_3core` #1 (`ra = 0x0010#32`). -/
theorem dz3_start_c0_exec (v : Dz3Variant) (arg : BitVec 24) (rest : List (BitVec 32))
    (core : BioCoreState) (sh : BioSharedState) (k0 k1 k2 k3 k4 : BitVec 30)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none) (hpc : core.pc = 0#32)
    (him : ImemMatchesImage (sh.imems.get 0) (dz3Img v 0))
    (hf : (sh.fifos.get 0).entries = dz3HaltWord arg :: rest) :
    let sh' := { sh with fifos := sh.fifos.set 0 (sh.fifos.get 0).pop.2 }
    ∃ c' : BioCoreState,
      CoreIoExec 0 core sh [k0, k1, k2, k3, k4] c' sh' [.fifoPop 0 (dz3HaltWord arg)]
        [0x0000#32, 0x0004#32, 0x0008#32, 0x000c#32, 0x000e#32] ∧
      c'.pc = (dz3Layout v 0).barrierPc ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.regs.get .sp = dz3SpBaseV v ∧ c'.regs.get .x5 = dz3HaltWord arg ∧
      c'.regs.get .ra = 0x0010#32 := by
  have hsp := dz3_sp_setup_exec v 0 core sh k0 k1 k2 hnt hnp hpc him
  have hcm := dz3_start_code (v := v) (c := 0) him
  obtain ⟨_, hd3, hop3, hsz3, hwf3, hng3⟩ := dz_dec hcm 12 (.ADD .x5 .x0 .x16) 2
    (by cases v <;> decide)
  let r0 := core.regs.set .sp (dz3SpBaseV v)
  have hs3 := coreIoExec_cmv_fifoPop (cid := 0) (c := { core with pc := 0x000c#32, regs := r0 })
    (sh := sh) (fid := 0) (rd := .x5) (v := dz3HaltWord arg) (rest := rest) k3 hnt hnp hd3 hwf3
    hng3 hop3 (by decide) (by decide) hf
  let sh' := { sh with fifos := sh.fifos.set 0 (sh.fifos.get 0).pop.2 }
  have hcm1 := bioCodeMatchesImage_of_imem_eq hcm (dz3_sz v 0) (sh₂ := sh') rfl
  obtain ⟨_, hd4, hop4, hsz4, hwf4, hng4⟩ := dz_dec hcm1 14 (.JAL .ra (.int64 (dz3Jal1Imm v 0))) 2
    (by cases v <;> decide)
  let r1 := r0.set .x5 (dz3HaltWord arg)
  have hs4 := coreIoExec_jal (cid := 0) (c := { core with pc := 0x000e#32, regs := r1 })
    (sh := sh') k4 hnt hnp hd4 hwf4 hng4 hop4 (by decide)
  dsimp only at hs3 hs4
  rw [hsz3] at hs3
  rw [hsz4] at hs4
  simp only [show ¬(Reg.ra = Reg.x0) by decide, ↓reduceIte,
    show ((0x000e#32 &&& ~~~1#32) + BitVec.setWidth 32 (dz3Jal1Imm v 0).toBitVec &&& ~~~1#32) =
      (dz3Layout v 0).barrierPc by cases v <;> decide] at hs4
  exact ⟨_, (hsp.trans hs3).trans hs4, rfl, hnt, hnp,
    by cases core.regs; rfl, by cases core.regs; rfl, by cases core.regs; rfl⟩

/-- Exact 4-step from-reset start on `w5_dz3_{4487,65}_c{1,2}`: sets `sp` and calls
`barrier_3core` #1 (`ra = 0x000e#32`). -/
theorem dz3_start_c12_exec (v : Dz3Variant) (c : Lane3) (hc : c ≠ 0) (core : BioCoreState)
    (sh : BioSharedState) (k0 k1 k2 k3 : BitVec 30)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none) (hpc : core.pc = 0#32)
    (him : ImemMatchesImage (sh.imems.get (laneCoreId c)) (dz3Img v c)) :
    ∃ c' : BioCoreState,
      CoreIoExec (laneCoreId c) core sh [k0, k1, k2, k3] c' sh []
        [0x0000#32, 0x0004#32, 0x0008#32, 0x000c#32] ∧
      c'.pc = (dz3Layout v c).barrierPc ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.regs.get .sp = dz3SpBaseV v ∧ c'.regs.get .ra = 0x000e#32 := by
  have hsp := dz3_sp_setup_exec v c core sh k0 k1 k2 hnt hnp hpc him
  have hcm := dz3_start_code (v := v) (c := c) him
  obtain ⟨_, hd3, hop3, hsz3, hwf3, hng3⟩ := dz_dec hcm 12 (.JAL .ra (.int64 (dz3Jal1Imm v c))) 2
    (by cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;>
      first | exact absurd rfl hc | decide)
  have hs3 := coreIoExec_jal (cid := laneCoreId c)
    (c := { core with pc := 0x000c#32, regs := core.regs.set .sp (dz3SpBaseV v) }) (sh := sh)
    k3 hnt hnp hd3 hwf3 hng3 hop3 (by decide)
  dsimp only at hs3
  rw [hsz3] at hs3
  simp only [show ¬(Reg.ra = Reg.x0) by decide, ↓reduceIte,
    show ((0x000c#32 &&& ~~~1#32) + BitVec.setWidth 32 (dz3Jal1Imm v c).toBitVec &&& ~~~1#32) =
      (dz3Layout v c).barrierPc by
      cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;>
        first | exact absurd rfl hc | decide] at hs3
  exact ⟨_, hsp.trans hs3, rfl, hnt, hnp, by cases core.regs; rfl, by cases core.regs; rfl⟩

/-! ## 3. Shared Unpack + Stack Store + `barrier_3core` #2 (`0x0014..0x0022`) & Broadcast Prefix -/

/-- Shared 5-step unpack (`op = 4`, `arg`), private stack store (`sp[0] = 4`, `sp[4] = arg`),
and `barrier_3core` #2 call (`ra = 0x0022#32`) across ALL 6 `w5_dz3` binaries. -/
theorem dz3_unpack_store_exec (v : Dz3Variant) (c : Lane3) (arg : BitVec 24)
    (core : BioCoreState) (sh : BioSharedState) (k0 k1 k2 k3 k4 : BitVec 30)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none) (hpc : core.pc = 0x0014#32)
    (hsp : core.regs.get .sp = dz3SpBaseV v) (hx5 : core.regs.get .x5 = dz3HaltWord arg)
    (him : ImemMatchesImage (sh.imems.get (laneCoreId c)) (dz3Img v c)) :
    let cid := laneCoreId c
    let im' := ((sh.imems.get cid).writeWord (dz3SpWord0 v) 4#32).writeWord (dz3SpWord1 v)
      (arg.zeroExtend 32)
    let sh' := { sh with imems := sh.imems.set cid im' }
    ∃ c' : BioCoreState,
      CoreIoExec cid core sh [k0, k1, k2, k3, k4] c' sh' []
        [0x0014#32, 0x0018#32, 0x001c#32, 0x001e#32, 0x0020#32] ∧
      c'.pc = (dz3Layout v c).barrierPc ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.regs.get .sp = dz3SpBaseV v ∧ c'.regs.get .ra = 0x0022#32 ∧
      ImemMatchesImage (sh'.imems.get cid) (dz3Img v c) := by
  have hcm := dz3_start_code (v := v) (c := c) him
  obtain ⟨_, hd0, hop0, hsz0, hwf0, hng0⟩ := dz_dec hcm 20 (.ANDI .x6 .x5 (.int64 255)) 4
    (by cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide)
  obtain ⟨_, hd1, hop1, hsz1, hwf1, hng1⟩ := dz_dec hcm 24 (.SRLI .x5 .x5 8) 4
    (by cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide)
  obtain ⟨_, hd2, hop2, hsz2, hwf2, hng2⟩ := dz_dec hcm 28 (.SW .x6 ⟨.sp, 0⟩) 2
    (by cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide)
  have hs0 := coreIoExec_andi (cid := laneCoreId c) (c := core) (sh := sh) k0 hnt hnp (hpc ▸ hd0)
    hwf0 hng0 hop0 (by decide) (by decide) (by decide)
  let r0 := core.regs.set .x6 4#32
  have hs1 := coreIoExec_srli (cid := laneCoreId c) (c := { core with pc := 0x0018#32, regs := r0 })
    (sh := sh) k1 hnt hnp hd1 hwf1 hng1 hop1 (by decide) (by decide) (by decide) (by decide)
  let r1 := r0.set .x5 (arg.zeroExtend 32)
  have hr1_sp : r1.get .sp = dz3SpBaseV v := by
    rw [BioRegs.get_set_of_ne _ (by decide) _, BioRegs.get_set_of_ne _ (by decide) _, hsp]
  have hr1_6 : r1.get .x6 = 4#32 := by
    cases core.regs
    rfl
  have hr1_5 : r1.get .x5 = arg.zeroExtend 32 := by
    cases core.regs
    rfl
  have hs2 := coreIoExec_sw_local (cid := laneCoreId c)
    (c := { core with pc := 0x001c#32, regs := r1 }) (sh := sh) k2 hnt hnp hd2 hwf2 hng2 hop2
    (by decide) (by decide) (by rw [hr1_sp]; cases v <;> decide)
  let im1 := (sh.imems.get (laneCoreId c)).writeWord (dz3SpWord0 v) 4#32
  let sh1 := { sh with imems := sh.imems.set (laneCoreId c) im1 }
  have hcm1 := bioCodeMatchesImage_writeWord_disjoint (widx := (dz3SpWord0 v).toNat) hcm
    (by cases v <;> decide) (dz3_sz v c)
    (.inr (by cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide)) 4#32
  rw [BitVec.ofNat_toNat] at hcm1
  obtain ⟨_, hd3, hop3, hsz3, hwf3, hng3⟩ := dz_dec hcm1 30 (.SW .x5 ⟨.sp, 4⟩) 2
    (by cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide)
  have hs3 := coreIoExec_sw_local (cid := laneCoreId c)
    (c := { core with pc := 0x001e#32, regs := r1 }) (sh := sh1) k3 hnt hnp hd3 hwf3 hng3 hop3
    (by decide) (by decide) (by rw [hr1_sp]; cases v <;> decide)
  let im2 := (sh1.imems.get (laneCoreId c)).writeWord (dz3SpWord1 v) (arg.zeroExtend 32)
  let sh2 := { sh1 with imems := sh1.imems.set (laneCoreId c) im2 }
  have hcm2 := bioCodeMatchesImage_writeWord_disjoint (widx := (dz3SpWord1 v).toNat) hcm1
    (by cases v <;> decide) (dz3_sz v c)
    (.inr (by cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide))
    (arg.zeroExtend 32)
  rw [BitVec.ofNat_toNat] at hcm2
  obtain ⟨_, hd4, hop4, hsz4, hwf4, hng4⟩ := dz_dec hcm2 32 (.JAL .ra (.int64 (dz3Jal2Imm v c))) 2
    (by cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide)
  have hs4 := coreIoExec_jal (cid := laneCoreId c) (c := { core with pc := 0x0020#32, regs := r1 })
    (sh := sh2) k4 hnt hnp hd4 hwf4 hng4 hop4 (by decide)
  have hr0_5 : r0.get .x5 = dz3HaltWord arg := by
    rw [BioRegs.get_set_of_ne _ (by decide) _, hx5]
  dsimp only at hs0 hs1 hs2 hs3 hs4
  rw [hpc, hsz0, hx5, show dz3HaltWord arg &&& BitVec.setWidth 32 (255 : Int64).toBitVec = 4#32 from
    packCmdWord_low8 4#8 arg] at hs0
  rw [hsz1, hr0_5, show dz3HaltWord arg >>> 8 = arg.zeroExtend 32 from
    packCmdWord_srli8 4#8 arg] at hs1
  rw [hsz2, hr1_sp, hr1_6, show BitVec.ofNat 10
    ((dz3SpBaseV v + BitVec.setWidth 32 (0 : Int64).toBitVec).toNat / 4) = dz3SpWord0 v by
    cases v <;> decide] at hs2
  rw [hsz3, hr1_sp, hr1_5, show BitVec.ofNat 10
    ((dz3SpBaseV v + BitVec.setWidth 32 (4 : Int64).toBitVec).toNat / 4) = dz3SpWord1 v by
    cases v <;> decide] at hs3
  rw [hsz4] at hs4
  simp only [show ¬(Reg.ra = Reg.x0) by decide, ↓reduceIte,
    show ((0x0020#32 &&& ~~~1#32) + BitVec.setWidth 32 (dz3Jal2Imm v c).toBitVec &&& ~~~1#32) =
      (dz3Layout v c).barrierPc by
      cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide] at hs4
  let imF := im1.writeWord (dz3SpWord1 v) (arg.zeroExtend 32)
  have hshEq : sh2 = { sh with imems := sh.imems.set (laneCoreId c) imF } := by
    rcases sh with ⟨fs, gp, eb, fe, ⟨m0, m1, m2, m3⟩, ex, fl, iq⟩
    rcases lane3_three_cases c with rfl | rfl | rfl <;> rfl
  have him' : ImemMatchesImage imF (dz3Img v c) := by
    have h := imemMatchesImage_writeWord_ge (widx := (dz3SpWord1 v).toNat)
      (imemMatchesImage_writeWord_ge (widx := (dz3SpWord0 v).toNat) him
        (by cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide +kernel)
        (by cases v <;> decide) 4#32)
      (by cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide +kernel)
      (by cases v <;> decide) (arg.zeroExtend 32)
    simpa [imF, im1, BitVec.ofNat_toNat] using h
  have hc := (((hs0.trans hs1).trans hs2).trans hs3).trans hs4
  rw [hshEq] at hc
  exact ⟨_, hc, rfl, hnt, hnp, (BioRegs.get_set_of_ne _ (by decide) _).trans hr1_sp,
    by cases core.regs; rfl, by simpa [vec4_get_set_eq] using him'⟩

/-- Core 0 broadcast + unpack (`0x0010..0x0022`): pushes `dz3HaltWord arg` to FIFO `1`, `c.nop`,
unpacks + stores to stack, calls `barrier_3core` #2. -/
theorem dz3_bcast_unpack_c0_exec (v : Dz3Variant) (arg : BitVec 24)
    (core : BioCoreState) (sh : BioSharedState) (clks : List (BitVec 30)) (hclks : clks.length = 7)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none) (hpc : core.pc = 0x0010#32)
    (hsp : core.regs.get .sp = dz3SpBaseV v) (hx5 : core.regs.get .x5 = dz3HaltWord arg)
    (him : ImemMatchesImage (sh.imems.get 0) (dz3Img v 0))
    (hwr1 : (sh.fifos.get 1).writable = true) :
    let im' := ((sh.imems.get 0).writeWord (dz3SpWord0 v) 4#32).writeWord (dz3SpWord1 v)
      (arg.zeroExtend 32)
    let sh' := { sh with
      fifos := sh.fifos.set 1 ((sh.fifos.get 1).push (dz3HaltWord arg))
      imems := sh.imems.set 0 im' }
    ∃ c' : BioCoreState,
      CoreIoExec 0 core sh clks c' sh' [.fifoPush 1 (dz3HaltWord arg)]
        [0x0010#32, 0x0012#32, 0x0014#32, 0x0018#32, 0x001c#32, 0x001e#32, 0x0020#32] ∧
      c'.pc = (dz3Layout v 0).barrierPc ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.regs.get .sp = dz3SpBaseV v ∧ c'.regs.get .ra = 0x0022#32 ∧
      ImemMatchesImage (sh'.imems.get 0) (dz3Img v 0) := by
  match clks, hclks with
  | [k0, k1, k2, k3, k4, k5, k6], _ =>
    have hcm := dz3_start_code (v := v) (c := 0) him
    obtain ⟨_, hd0, hop0, hsz0, hwf0, hng0⟩ := dz_dec hcm 16 (.ADD .x17 .x0 .x5) 2
      (by cases v <;> decide)
    have hs0 := coreIoExec_cmv_fifoPush (cid := 0) (c := core) (sh := sh) (fid := 1) (rs := .x5) k0
      hnt hnp (hpc ▸ hd0) hwf0 hng0 hop0 (by decide) hwr1
    rw [hpc, hsz0, hx5] at hs0
    let sh1 := { sh with fifos := sh.fifos.set 1 ((sh.fifos.get 1).push (dz3HaltWord arg)) }
    have hs1 := coreIoExec_nop1 (off := 18) k1 hnt hnp rfl
      (bioCodeMatchesImage_of_imem_eq hcm (dz3_sz v 0) (sh₂ := sh1) rfl) (by decide)
      (by rw [dz3_size]; decide) (dz3_sz v 0) (by cases v <;> decide)
      (c := { core with pc := 0x0012#32 })
    obtain ⟨c', h2, rest⟩ := dz3_unpack_store_exec v 0 arg { core with pc := 0x0014#32 } sh1
      k2 k3 k4 k5 k6 hnt hnp rfl hsp hx5 him
    exact ⟨c', (hs0.trans hs1).trans h2, rest⟩

/-- Core 1 broadcast + unpack (`0x000e..0x0022`): `c.nop`, pops FIFO `1`, pushes FIFO `2`,
unpacks + stores to stack, calls `barrier_3core` #2. -/
theorem dz3_bcast_unpack_c1_exec (v : Dz3Variant) (arg : BitVec 24) (rest : List (BitVec 32))
    (core : BioCoreState) (sh : BioSharedState) (clks : List (BitVec 30)) (hclks : clks.length = 8)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none) (hpc : core.pc = 0x000e#32)
    (hsp : core.regs.get .sp = dz3SpBaseV v)
    (him : ImemMatchesImage (sh.imems.get 1) (dz3Img v 1))
    (hf1 : (sh.fifos.get 1).entries = dz3HaltWord arg :: rest)
    (hwr2 : (sh.fifos.get 2).writable = true) :
    let fs1 := sh.fifos.set 1 (sh.fifos.get 1).pop.2
    let im' := ((sh.imems.get 1).writeWord (dz3SpWord0 v) 4#32).writeWord (dz3SpWord1 v)
      (arg.zeroExtend 32)
    let sh' := { sh with
      fifos := fs1.set 2 ((fs1.get 2).push (dz3HaltWord arg))
      imems := sh.imems.set 1 im' }
    ∃ c' : BioCoreState,
      CoreIoExec 1 core sh clks c' sh' [.fifoPop 1 (dz3HaltWord arg), .fifoPush 2 (dz3HaltWord arg)]
        [0x000e#32, 0x0010#32, 0x0012#32, 0x0014#32, 0x0018#32, 0x001c#32, 0x001e#32, 0x0020#32] ∧
      c'.pc = (dz3Layout v 1).barrierPc ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.regs.get .sp = dz3SpBaseV v ∧ c'.regs.get .ra = 0x0022#32 ∧
      ImemMatchesImage (sh'.imems.get 1) (dz3Img v 1) := by
  match clks, hclks with
  | [k0, k1, k2, k3, k4, k5, k6, k7], _ =>
    have hcm := dz3_start_code (v := v) (c := 1) him
    have hs0 := coreIoExec_nop1 (off := 14) k0 hnt hnp (hpc.trans (by decide)) hcm (by decide)
      (by rw [dz3_size]; decide) (dz3_sz v 1) (by cases v <;> decide)
    obtain ⟨_, hd1, hop1, hsz1, hwf1, hng1⟩ := dz_dec hcm 16 (.ADD .x5 .x0 .x17) 2
      (by cases v <;> decide)
    have hs1 := coreIoExec_cmv_fifoPop (cid := 1) (c := { core with pc := 0x0010#32 }) (sh := sh)
      (fid := 1) (rd := .x5) (v := dz3HaltWord arg) (rest := rest) k1 hnt hnp hd1 hwf1 hng1 hop1
      (by decide) (by decide) hf1
    let sh1 := { sh with fifos := sh.fifos.set 1 (sh.fifos.get 1).pop.2 }
    have hcm1 := bioCodeMatchesImage_of_imem_eq hcm (dz3_sz v 1) (sh₂ := sh1) rfl
    obtain ⟨_, hd2, hop2, hsz2, hwf2, hng2⟩ := dz_dec hcm1 18 (.ADD .x18 .x0 .x5) 2
      (by cases v <;> decide)
    let r1 := core.regs.set .x5 (dz3HaltWord arg)
    have hr1_5 : r1.get .x5 = dz3HaltWord arg := by
      cases core.regs
      rfl
    have hs2 := coreIoExec_cmv_fifoPush (cid := 1) (c := { core with pc := 0x0012#32, regs := r1 })
      (sh := sh1) (fid := 2) (rs := .x5) k2 hnt hnp hd2 hwf2 hng2 hop2 (by decide)
      (by simpa [sh1, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 2)] using hwr2)
    rw [hsz1] at hs1
    rw [hsz2, hr1_5] at hs2
    let sh2 := { sh1 with fifos := sh1.fifos.set 2 ((sh1.fifos.get 2).push (dz3HaltWord arg)) }
    obtain ⟨c', h3, rest'⟩ :=
      dz3_unpack_store_exec v 1 arg { core with pc := 0x0014#32, regs := r1 }
      sh2 k3 k4 k5 k6 k7 hnt hnp rfl ((BioRegs.get_set_of_ne _ (by decide) _).trans hsp) hr1_5 him
    dsimp only at hs0 hs1 hs2
    have hc := ((hs0.trans hs1).trans hs2).trans h3
    simp only [List.cons_append, List.nil_append] at hc
    exact ⟨c', hc, rest'⟩

/-- Core 2 receive + unpack (`0x000e..0x0022`): `c.nop`, pops FIFO `2`, `c.nop`, unpacks +
stores to stack, calls `barrier_3core` #2. -/
theorem dz3_bcast_unpack_c2_exec (v : Dz3Variant) (arg : BitVec 24) (rest : List (BitVec 32))
    (core : BioCoreState) (sh : BioSharedState) (clks : List (BitVec 30)) (hclks : clks.length = 8)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none) (hpc : core.pc = 0x000e#32)
    (hsp : core.regs.get .sp = dz3SpBaseV v)
    (him : ImemMatchesImage (sh.imems.get 2) (dz3Img v 2))
    (hf2 : (sh.fifos.get 2).entries = dz3HaltWord arg :: rest) :
    let im' := ((sh.imems.get 2).writeWord (dz3SpWord0 v) 4#32).writeWord (dz3SpWord1 v)
      (arg.zeroExtend 32)
    let sh' := { sh with
      fifos := sh.fifos.set 2 (sh.fifos.get 2).pop.2
      imems := sh.imems.set 2 im' }
    ∃ c' : BioCoreState,
      CoreIoExec 2 core sh clks c' sh' [.fifoPop 2 (dz3HaltWord arg)]
        [0x000e#32, 0x0010#32, 0x0012#32, 0x0014#32, 0x0018#32, 0x001c#32, 0x001e#32, 0x0020#32] ∧
      c'.pc = (dz3Layout v 2).barrierPc ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.regs.get .sp = dz3SpBaseV v ∧ c'.regs.get .ra = 0x0022#32 ∧
      ImemMatchesImage (sh'.imems.get 2) (dz3Img v 2) := by
  match clks, hclks with
  | [k0, k1, k2, k3, k4, k5, k6, k7], _ =>
    have hcm := dz3_start_code (v := v) (c := 2) him
    have hs0 := coreIoExec_nop1 (off := 14) k0 hnt hnp (hpc.trans (by decide)) hcm (by decide)
      (by rw [dz3_size]; decide) (dz3_sz v 2) (by cases v <;> decide)
    obtain ⟨_, hd1, hop1, hsz1, hwf1, hng1⟩ := dz_dec hcm 16 (.ADD .x5 .x0 .x18) 2
      (by cases v <;> decide)
    have hs1 := coreIoExec_cmv_fifoPop (cid := 2) (c := { core with pc := 0x0010#32 }) (sh := sh)
      (fid := 2) (rd := .x5) (v := dz3HaltWord arg) (rest := rest) k1 hnt hnp hd1 hwf1 hng1 hop1
      (by decide) (by decide) hf2
    rw [hsz1] at hs1
    let sh1 := { sh with fifos := sh.fifos.set 2 (sh.fifos.get 2).pop.2 }
    let r1 := core.regs.set .x5 (dz3HaltWord arg)
    have hs2 := coreIoExec_nop1 (off := 18) k2 hnt hnp rfl
      (bioCodeMatchesImage_of_imem_eq hcm (dz3_sz v 2) (sh₂ := sh1) rfl) (by decide)
      (by rw [dz3_size]; decide) (dz3_sz v 2) (by cases v <;> decide)
      (c := { core with pc := 0x0012#32, regs := r1 })
    obtain ⟨c', h3, rest'⟩ :=
      dz3_unpack_store_exec v 2 arg { core with pc := 0x0014#32, regs := r1 }
      sh1 k3 k4 k5 k6 k7 hnt hnp rfl ((BioRegs.get_set_of_ne _ (by decide) _).trans hsp)
      (by cases core.regs; rfl) him
    dsimp only at hs0 hs1 hs2
    have hc := ((hs0.trans hs1).trans hs2).trans h3
    simp only [List.cons_append, List.nil_append] at hc
    exact ⟨c', hc, rest'⟩

/-! ## 4. Exact 12-Step Halt Tail (`0x0022 → 0x0040`, ALL 6 `w5_dz3` Binaries) -/

/-- Exact 12-step halt-tail PC trace across ALL 6 `w5_dz3_{4487,65}_c{0,1,2}` binaries. -/
def dz3HaltTailPcs : List (BitVec 32) :=
  [ 0x0022#32, 0x0024#32, 0x0028#32, 0x002a#32, 0x002c#32, 0x0030#32,
    0x0032#32, 0x0034#32, 0x0038#32, 0x003a#32, 0x003c#32, 0x0040#32 ]

/-- Shared 3-step opcode-check block (`c.li x7, val; c.nop; beq x6, x7, brOff` not taken). -/
private theorem dz3_chk_not_eq {v : Dz3Variant} {c : Lane3} {core : BioCoreState}
    {sh : BioSharedState} {off : Nat} {val brOff : Int64} (k0 k1 k2 : BitVec 30)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none)
    (hpc : core.pc = BitVec.ofNat 32 off) (hx6 : core.regs.get .x6 = 4#32)
    (hcm : bioCodeMatchesImage (laneCoreId c) sh (dz3StartSubr v c) 0#32)
    (he : off % 2 = 0) (hb : off + 8 ≤ 68) (hne : BitVec.setWidth 32 val.toBitVec ≠ 4#32)
    (hpc1 : ((BitVec.ofNat 32 off &&& ~~~1#32) + BitVec.ofNat 32 2 &&& ~~~1#32) =
      BitVec.ofNat 32 (off + 2))
    (hpc2 : ((BitVec.ofNat 32 (off + 4) &&& ~~~1#32) + BitVec.ofNat 32 4 &&& ~~~1#32) =
      BitVec.ofNat 32 (off + 8))
    (hc0 : checkSubInstr3 (dz3StartSubr v c) off (.ADDI .x7 .x0 (.int64 val)) 2 = true)
    (hc1 : checkSubInstr3 (dz3StartSubr v c) (off + 2) (.ADDI .x0 .x0 (.int64 0)) 2 = true)
    (hc2 : checkSubInstr3 (dz3StartSubr v c) (off + 4) (.BEQ .x6 .x7 (.int64 brOff)) 4 = true) :
    CoreIoExec (laneCoreId c) core sh [k0, k1, k2]
      { core with pc := BitVec.ofNat 32 (off + 8),
                  regs := core.regs.set .x7 (BitVec.setWidth 32 val.toBitVec) } sh []
      [BitVec.ofNat 32 off, BitVec.ofNat 32 (off + 2), BitVec.ofNat 32 (off + 4)] := by
  have h00 : ∀ n : Nat, (0#32 : BitVec 32) + BitVec.ofNat 32 n = BitVec.ofNat 32 n := fun _ =>
    BitVec.zero_add _
  have hs68 := dz3_size v c
  obtain ⟨_, hd0, hop0, hsz0, hwf0, hng0⟩ := decode_of_checkSubInstr3 hcm (by simp [he])
    (by omega) (dz3_sz v c) hc0
  obtain ⟨_, hd2, hop2, hsz2, hwf2, hng2⟩ := decode_of_checkSubInstr3 hcm (by simp; omega)
    (by omega) (dz3_sz v c) hc2
  have hs0 := coreIoExec_addi (cid := laneCoreId c) (c := core) (sh := sh) k0 hnt hnp
    ((hpc.trans (h00 off).symm) ▸ hd0) hwf0 hng0 hop0 (by decide) (by decide)
  have hx0 : core.regs.get .x0 = 0#32 := by
    cases core.regs
    rfl
  dsimp only at hs0
  rw [hpc, hsz0, hpc1, hx0, BitVec.zero_add] at hs0
  simp only [show ¬(Reg.x7 = Reg.x0) by decide, ↓reduceIte] at hs0
  let r1 := core.regs.set .x7 (BitVec.setWidth 32 val.toBitVec)
  have hs1 := coreIoExec_nop1 (off := off + 2) k1 hnt hnp (h00 (off + 2)).symm hcm
    (by simp; omega) (by omega) (dz3_sz v c) hc1
    (c := { core with pc := BitVec.ofNat 32 (off + 2), regs := r1 })
  rw [h00 (off + 2), show off + 2 + 2 = off + 4 by omega, h00 (off + 4)] at hs1
  have hs2 := coreIoExec_branch (cid := laneCoreId c)
    (c := { core with pc := BitVec.ofNat 32 (off + 4), regs := r1 }) (sh := sh) false k2 hnt hnp
    ((h00 (off + 4)).symm ▸ hd2) hwf2 hng2 hop2 (by decide) (by decide)
  have hr1_6 : r1.get .x6 = 4#32 := (BioRegs.get_set_of_ne _ (by decide) _).trans hx6
  have hr1_7 : r1.get .x7 = BitVec.setWidth 32 val.toBitVec := by
    cases core.regs
    rfl
  dsimp only at hs2
  rw [hsz2, hr1_6, hr1_7, beq_eq_false_iff_ne.mpr hne.symm] at hs2
  simp only [Bool.false_eq_true, ↓reduceIte, hpc2] at hs2
  exact (hs0.trans hs1).trans hs2

/-- Exact 12-step halt tail (`op = 4 ≠ 0,1,2,3 → .word 0` trap at `0x0040#32`) across ALL 6
`w5_dz3_{4487,65}_c{0,1,2}` binaries! -/
theorem dz3_halt_tail_exec (v : Dz3Variant) (c : Lane3) (core : BioCoreState)
    (sh : BioSharedState) (clks : List (BitVec 30)) (hclks : clks.length = 12)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none) (hpc : core.pc = 0x0022#32)
    (hsp : core.regs.get .sp = dz3SpBaseV v)
    (hop : (sh.imems.get (laneCoreId c)).readWord (dz3SpWord0 v) = 4#32)
    (him : ImemMatchesImage (sh.imems.get (laneCoreId c)) (dz3Img v c)) :
    ∃ c' : BioCoreState,
      CoreIoExec (laneCoreId c) core sh clks c' sh [] dz3HaltTailPcs ∧
      c'.pc = 0x0040#32 ∧ c'.trapped = true := by
  match clks, hclks with
  | [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11], _ =>
    have hcm := dz3_start_code (v := v) (c := c) him
    obtain ⟨_, hd0, hop0, hsz0, hwf0, hng0⟩ := dz_dec hcm 34 (.LW .x6 ⟨.sp, 0⟩) 2
      (by cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide)
    obtain ⟨_, hd1, hop1, hsz1, hwf1, hng1⟩ := dz_dec hcm 36 (.BEQ .x6 .x0 (.int64 32)) 4
      (by cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide)
    have hs0 := coreIoExec_lw_local (cid := laneCoreId c) (c := core) (sh := sh) k0 hnt hnp
      (hpc ▸ hd0) hwf0 hng0 hop0 (by decide) (by decide) (by decide)
      (by rw [hsp]; cases v <;> decide)
    dsimp only at hs0
    rw [hpc, hsz0, hsp, show BitVec.ofNat 10
      ((dz3SpBaseV v + BitVec.setWidth 32 (0 : Int64).toBitVec).toNat / 4) = dz3SpWord0 v by
      cases v <;> decide, hop] at hs0
    let r0 := core.regs.set .x6 4#32
    have h0x6 : r0.get .x6 = 4#32 := by
      cases core.regs
      rfl
    have h0x0 : r0.get .x0 = 0#32 := by
      cases core.regs
      rfl
    have hs1 := coreIoExec_branch (cid := laneCoreId c)
      (c := { core with pc := 0x0024#32, regs := r0 }) (sh := sh) false k1 hnt hnp hd1 hwf1 hng1
      hop1 (by decide) (by decide)
    dsimp only at hs1
    rw [hsz1, h0x6, h0x0] at hs1
    have h24 := dz3_chk_not_eq (c := c) (core := { core with pc := 0x0028#32, regs := r0 })
      (off := 40) (val := 1) (brOff := dz3Beq1Imm v) k2 k3 k4 hnt hnp rfl h0x6 hcm (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide)
      (by cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide)
      (by cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide)
    let r1 := r0.set .x7 1#32
    have h57 := dz3_chk_not_eq (c := c) (core := { core with pc := 0x0030#32, regs := r1 })
      (off := 48) (val := 2) (brOff := dz3Beq2Imm v) k5 k6 k7 hnt hnp rfl
      (by cases core.regs; rfl) hcm (by decide) (by decide) (by decide) (by decide) (by decide)
      (by cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide)
      (by cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide)
      (by cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide)
    let r2 := r1.set .x7 2#32
    have h810 := dz3_chk_not_eq (c := c) (core := { core with pc := 0x0038#32, regs := r2 })
      (off := 56) (val := 3) (brOff := dz3Beq3Imm v) k8 k9 k10 hnt hnp rfl
      (by cases core.regs; rfl) hcm (by decide) (by decide) (by decide) (by decide) (by decide)
      (by cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide)
      (by cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide)
      (by cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide)
    have hd11 : bioDecode (bioFetchHalf (laneCoreId c) sh (0x0040#32 &&& ~~~1#32))
        (bioFetchWord32 (laneCoreId c) sh (0x0040#32 &&& ~~~1#32)) = none := by
      rw [show (0x0040#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 64 by decide,
        bioDecode_of_code hcm 64 (by decide) (by rw [dz3_size]; decide) (dz3_sz v c)]
      cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
    have hs11 := coreIoExec_trap (cid := laneCoreId c)
      (c := { core with pc := 0x0040#32, regs := r2.set .x7 3#32 }) (sh := sh) k11 hnt hnp hd11
    exact ⟨_, ((((hs0.trans hs1).trans h24).trans h57).trans h810).trans hs11, rfl, rfl⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio
