/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio.BarrierExec

/-!
# Concrete `w5_dz3_{4487,65}_c{0,1,2}` Kahn Broadcast & Halt Execution (`Pqc.MlDsa3Bio.Dz3Exec`)

Complete concrete from-reset `CoreIoExec` proofs across ALL **6** `w5_dz3_{4487,65}_c{0,1,2}`
3-core oblivious danger-zone evaluator binaries for ANY arbitrary secret 24-bit `arg : BitVec 24`:
1. `dz3_start_c0_exec` (5 steps): initializes `sp = (dz3Layout v 0).spBase`, pops
   `dz3HaltWord arg` from FIFO `0` into `x5`, and calls `barrier_3core` #1 (`ra = 0x0010`).
2. `dz3_start_c12_exec` (4 steps): initializes `sp = (dz3Layout v c).spBase` on Cores `1, 2` and
   calls `barrier_3core` #1 (`ra = 0x000e`).
3. `dz3_bcast_unpack_c0_exec` / `dz3_bcast_unpack_c1_exec` / `dz3_bcast_unpack_c2_exec`:
   executes the Kahn FIFO broadcast chain (`C0 → FIFO 1 → C1 → FIFO 2 → C2`), unpacks
   `op = 4` (`x6`) and `arg` (`x5`), stores `sp[0] = 4`, `sp[4] = arg` in private stack SRAM
   (`IMEM[440..441]` for `4487`, `IMEM[200..201]` for `65`), preserves `ImemMatchesImage`, and
   calls `barrier_3core` #2 (`ra = 0x0022`).
4. `dz3_halt_tail_exec` (12 steps): reloads `x6 = sp[0] = 4`, executes all 4 branch checks
   (`0, 1, 2, 3`, all not taken), and cleanly traps on `.word 0` at `0x0040#32`.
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
    bioCodeMatchesImage (laneCoreId c) sh (dz3StartSubr v c) 0#32 := by
  have hmem : dz3Img v c ∈ allMlDsa3BioImages := by
    cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
  exact bioCodeMatchesImage_of_subImageAt (mldsa3Bio_codeMatchesImage hmem him)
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

private theorem regs_get_set_same' (r : BioRegs) (reg : Reg) (h0 : reg ≠ .x0) (hr : reg.toNat < 16)
    (v : BitVec 32) : (r.set reg v).get reg = v := by
  cases r
  cases reg with
  | x0 => exact absurd rfl h0
  | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 => rfl
  | _ => exact absurd hr (by decide)

private theorem regs_get_set_ne' (r : BioRegs) {r1 r2 : Reg} (hne : r1 ≠ r2) (v : BitVec 32) :
    (r.set r1 v).get r2 = r.get r2 := by
  cases r
  cases r1 <;> cases r2 <;> first | exact absurd rfl hne | rfl

private theorem regs_set_same' (r : BioRegs) (reg : Reg) (a b : BitVec 32) :
    (r.set reg a).set reg b = r.set reg b := by
  cases r
  cases reg <;> rfl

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
  have hchk0 : checkSubInstr3 (dz3StartSubr v c) 0 (.LUI .sp (.int64 1)) 4 = true := by
    cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
  have hchk1 : checkSubInstr3 (dz3StartSubr v c) 4 (.ADDI .sp .sp (.int64 (-2048))) 4 = true := by
    cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
  have hchk2 : checkSubInstr3 (dz3StartSubr v c) 8 (.ADDI .sp .sp (.int64 (dz3SpImm v))) 4 =
      true := by cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
  have hsz : (0#32 : BitVec 32).toNat + (dz3StartSubr v c).size ≤ 0x1000 := by
    cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
  have hb0 : 0 + 4 ≤ (dz3StartSubr v c).size := by
    cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
  have hb1 : 4 + 4 ≤ (dz3StartSubr v c).size := by
    cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
  have hb2 : 8 + 4 ≤ (dz3StartSubr v c).size := by
    cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
  obtain ⟨d0, hd0, hop0, hsz0, hwf0, hng0⟩ := decode_of_checkSubInstr3 hcm (by decide) hb0 hsz hchk0
  obtain ⟨d1, hd1, hop1, hsz1, hwf1, hng1⟩ := decode_of_checkSubInstr3 hcm (by decide) hb1 hsz hchk1
  obtain ⟨d2, hd2, hop2, hsz2, hwf2, hng2⟩ := decode_of_checkSubInstr3 hcm (by decide) hb2 hsz hchk2
  have hs0 := coreIoExec_lui (cid := laneCoreId c) (c := core) (sh := sh) k0 hnt hnp (hpc ▸ hd0)
    hwf0 hng0 hop0 (by decide) (by decide)
  rw [hpc, hsz0] at hs0
  have hs1 := coreIoExec_addi (cid := laneCoreId c)
    (c := { core with pc := 0x0004#32, regs := core.regs.set .sp 0x1000#32 }) (sh := sh) k1 hnt
    hnp hd1 hwf1 hng1 hop1 (by decide) (by decide)
  rw [hsz1] at hs1
  have hs2 := coreIoExec_addi (cid := laneCoreId c)
    (c := { core with pc := 0x0008#32, regs := core.regs.set .sp 0x0800#32 }) (sh := sh) k2 hnt
    hnp hd2 hwf2 hng2 hop2 (by decide) (by decide)
  rw [hsz2] at hs2
  have hspF : (0x0800#32 : BitVec 32) + BitVec.setWidth 32 (dz3SpImm v).toBitVec =
      dz3SpBaseV v := by
    cases v <;> decide
  dsimp only at hs0 hs1 hs2
  rw [show BitVec.signExtend 32 (BitVec.setWidth 32 (Int64.toBitVec 1) <<< 12) = 0x1000#32 by
      decide] at hs0
  simp only [show ¬(Reg.sp = Reg.x0) by decide, ↓reduceIte,
    regs_get_set_same' _ .sp (by decide) (by decide), regs_set_same', hspF] at hs1 hs2
  have hc := (hs0.trans hs1).trans hs2
  simp only [List.cons_append, List.nil_append] at hc
  exact hc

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
  have hsz : (0#32 : BitVec 32).toNat + (dz3StartSubr v 0).size ≤ 0x1000 := by cases v <;> decide
  have hb3 : 12 + 4 ≤ (dz3StartSubr v 0).size := by cases v <;> decide
  have hb4 : 14 + 4 ≤ (dz3StartSubr v 0).size := by cases v <;> decide
  have hchk3 : checkSubInstr3 (dz3StartSubr v 0) 12 (.ADD .x5 .x0 .x16) 2 = true := by
    cases v <;> decide
  have hchk4 : checkSubInstr3 (dz3StartSubr v 0) 14 (.JAL .ra (.int64 (dz3Jal1Imm v 0))) 2 =
      true := by cases v <;> decide
  obtain ⟨d3, hd3, hop3, hsz3, hwf3, hng3⟩ := decode_of_checkSubInstr3 hcm (by decide) hb3 hsz hchk3
  let r0 := core.regs.set .sp (dz3SpBaseV v)
  have hs3 := coreIoExec_cmv_fifoPop (cid := 0) (c := { core with pc := 0x000c#32, regs := r0 })
    (sh := sh) (fid := 0) (rd := .x5) (v := dz3HaltWord arg) (rest := rest) k3 hnt hnp hd3 hwf3
    hng3 hop3 (by decide) (by decide) hf
  rw [hsz3] at hs3
  let sh' := { sh with fifos := sh.fifos.set 0 (sh.fifos.get 0).pop.2 }
  have hcm1 := bioCodeMatchesImage_of_imem_eq hcm hsz (sh₂ := sh') rfl
  obtain ⟨d4, hd4, hop4, hsz4, hwf4, hng4⟩ :=
    decode_of_checkSubInstr3 hcm1 (by decide) hb4 hsz hchk4
  let r1 := r0.set .x5 (dz3HaltWord arg)
  have hs4 := coreIoExec_jal (cid := 0) (c := { core with pc := 0x000e#32, regs := r1 })
    (sh := sh') k4 hnt hnp hd4 hwf4 hng4 hop4 (by decide)
  rw [hsz4] at hs4
  have hpc4 : ((0x000e#32 &&& ~~~1#32) + BitVec.setWidth 32 (dz3Jal1Imm v 0).toBitVec &&& ~~~1#32) =
      (dz3Layout v 0).barrierPc := by cases v <;> decide
  dsimp only at hs3 hs4
  simp only [show ¬(Reg.ra = Reg.x0) by decide, ↓reduceIte, hpc4] at hs4
  have hc := (hsp.trans hs3).trans hs4
  simp only [List.cons_append, List.nil_append] at hc
  exact ⟨_, hc, rfl, hnt, hnp,
    (regs_get_set_ne' _ (by decide) _).trans ((regs_get_set_ne' _ (by decide) _).trans
      (regs_get_set_same' _ .sp (by decide) (by decide) _)),
    (regs_get_set_ne' _ (by decide) _).trans (regs_get_set_same' _ .x5 (by decide) (by decide) _),
    regs_get_set_same' _ .ra (by decide) (by decide) _⟩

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
  have hsz : (0#32 : BitVec 32).toNat + (dz3StartSubr v c).size ≤ 0x1000 := by
    cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
  have hb3 : 12 + 4 ≤ (dz3StartSubr v c).size := by
    cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
  have hchk3 : checkSubInstr3 (dz3StartSubr v c) 12 (.JAL .ra (.int64 (dz3Jal1Imm v c))) 2 =
      true := by
    cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;>
      first | exact absurd rfl hc | decide
  obtain ⟨d3, hd3, hop3, hsz3, hwf3, hng3⟩ := decode_of_checkSubInstr3 hcm (by decide) hb3 hsz hchk3
  let r0 := core.regs.set .sp (dz3SpBaseV v)
  have hs3 := coreIoExec_jal (cid := laneCoreId c) (c := { core with pc := 0x000c#32, regs := r0 })
    (sh := sh) k3 hnt hnp hd3 hwf3 hng3 hop3 (by decide)
  rw [hsz3] at hs3
  have hpc3 : ((0x000c#32 &&& ~~~1#32) + BitVec.setWidth 32 (dz3Jal1Imm v c).toBitVec &&& ~~~1#32) =
      (dz3Layout v c).barrierPc := by
    cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;>
      first | exact absurd rfl hc | decide
  dsimp only at hs3
  simp only [show ¬(Reg.ra = Reg.x0) by decide, ↓reduceIte, hpc3] at hs3
  have hc' := hsp.trans hs3
  simp only [List.cons_append, List.nil_append] at hc'
  exact ⟨_, hc', rfl, hnt, hnp,
    (regs_get_set_ne' _ (by decide) _).trans (regs_get_set_same' _ .sp (by decide) (by decide) _),
    regs_get_set_same' _ .ra (by decide) (by decide) _⟩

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
  have hsz : (0#32 : BitVec 32).toNat + (dz3StartSubr v c).size ≤ 0x1000 := by
    cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
  have hchk0 : checkSubInstr3 (dz3StartSubr v c) 20 (.ANDI .x6 .x5 (.int64 255)) 4 = true := by
    cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
  have hchk1 : checkSubInstr3 (dz3StartSubr v c) 24 (.SRLI .x5 .x5 8) 4 = true := by
    cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
  have hchk2 : checkSubInstr3 (dz3StartSubr v c) 28 (.SW .x6 ⟨.sp, 0⟩) 2 = true := by
    cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
  have hchk3 : checkSubInstr3 (dz3StartSubr v c) 30 (.SW .x5 ⟨.sp, 4⟩) 2 = true := by
    cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
  have hchk4 : checkSubInstr3 (dz3StartSubr v c) 32 (.JAL .ra (.int64 (dz3Jal2Imm v c))) 2 =
      true := by cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
  have hb0 : 20 + 4 ≤ (dz3StartSubr v c).size := by
    cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
  have hb1 : 24 + 4 ≤ (dz3StartSubr v c).size := by
    cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
  have hb2 : 28 + 4 ≤ (dz3StartSubr v c).size := by
    cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
  have hb3 : 30 + 4 ≤ (dz3StartSubr v c).size := by
    cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
  have hb4 : 32 + 4 ≤ (dz3StartSubr v c).size := by
    cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
  obtain ⟨d0, hd0, hop0, hsz0, hwf0, hng0⟩ := decode_of_checkSubInstr3 hcm (by decide) hb0 hsz hchk0
  obtain ⟨d1, hd1, hop1, hsz1, hwf1, hng1⟩ := decode_of_checkSubInstr3 hcm (by decide) hb1 hsz hchk1
  obtain ⟨d2, hd2, hop2, hsz2, hwf2, hng2⟩ := decode_of_checkSubInstr3 hcm (by decide) hb2 hsz hchk2
  have hs0 := coreIoExec_andi (cid := laneCoreId c) (c := core) (sh := sh) k0 hnt hnp (hpc ▸ hd0)
    hwf0 hng0 hop0 (by decide) (by decide) (by decide)
  rw [hpc, hsz0] at hs0
  let r0 := core.regs.set .x6 4#32
  have hs1 := coreIoExec_srli (cid := laneCoreId c) (c := { core with pc := 0x0018#32, regs := r0 })
    (sh := sh) k1 hnt hnp hd1 hwf1 hng1 hop1 (by decide) (by decide) (by decide) (by decide)
  rw [hsz1] at hs1
  let r1 := r0.set .x5 (arg.zeroExtend 32)
  have hr1_sp : r1.get .sp = dz3SpBaseV v :=
    (regs_get_set_ne' _ (by decide) _).trans ((regs_get_set_ne' _ (by decide) _).trans hsp)
  have hr1_6 : r1.get .x6 = 4#32 :=
    (regs_get_set_ne' _ (by decide) _).trans (regs_get_set_same' _ .x6 (by decide) (by decide) _)
  have hr1_5 : r1.get .x5 = arg.zeroExtend 32 := regs_get_set_same' _ .x5 (by decide) (by decide) _
  have hspLoc0 : (r1.get .sp + (0 : Int64).toBitVec.setWidth 32).toNat % 4 = 0 ∧
      (r1.get .sp + (0 : Int64).toBitVec.setWidth 32).toNat < 0x1000 := by
    rw [hr1_sp]
    cases v <;> decide
  have hs2 := coreIoExec_sw_local (cid := laneCoreId c)
    (c := { core with pc := 0x001c#32, regs := r1 }) (sh := sh) k2 hnt hnp hd2 hwf2 hng2 hop2
    (by decide) (by decide) hspLoc0
  rw [hsz2] at hs2
  let im1 := (sh.imems.get (laneCoreId c)).writeWord (dz3SpWord0 v) 4#32
  let sh1 := { sh with imems := sh.imems.set (laneCoreId c) im1 }
  have hdisj0 : (0#32 : BitVec 32).toNat + (dz3StartSubr v c).size ≤ 4 * (dz3SpWord0 v).toNat := by
    cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
  have hcm1 := bioCodeMatchesImage_writeWord_disjoint (widx := (dz3SpWord0 v).toNat) hcm
    (by cases v <;> decide) hsz (.inr hdisj0) 4#32
  rw [BitVec.ofNat_toNat] at hcm1
  obtain ⟨d3, hd3, hop3, hsz3, hwf3, hng3⟩ :=
    decode_of_checkSubInstr3 hcm1 (by decide) hb3 hsz hchk3
  have hspLoc1 : (r1.get .sp + (4 : Int64).toBitVec.setWidth 32).toNat % 4 = 0 ∧
      (r1.get .sp + (4 : Int64).toBitVec.setWidth 32).toNat < 0x1000 := by
    rw [hr1_sp]
    cases v <;> decide
  have hs3 := coreIoExec_sw_local (cid := laneCoreId c)
    (c := { core with pc := 0x001e#32, regs := r1 }) (sh := sh1) k3 hnt hnp hd3 hwf3 hng3 hop3
    (by decide) (by decide) hspLoc1
  rw [hsz3] at hs3
  let im2 := (sh1.imems.get (laneCoreId c)).writeWord (dz3SpWord1 v) (arg.zeroExtend 32)
  let sh2 := { sh1 with imems := sh1.imems.set (laneCoreId c) im2 }
  have hdisj1 : (0#32 : BitVec 32).toNat + (dz3StartSubr v c).size ≤ 4 * (dz3SpWord1 v).toNat := by
    cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
  have hcm2 := bioCodeMatchesImage_writeWord_disjoint (widx := (dz3SpWord1 v).toNat) hcm1
    (by cases v <;> decide) hsz (.inr hdisj1) (arg.zeroExtend 32)
  rw [BitVec.ofNat_toNat] at hcm2
  obtain ⟨d4, hd4, hop4, hsz4, hwf4, hng4⟩ :=
    decode_of_checkSubInstr3 hcm2 (by decide) hb4 hsz hchk4
  have hs4 := coreIoExec_jal (cid := laneCoreId c) (c := { core with pc := 0x0020#32, regs := r1 })
    (sh := sh2) k4 hnt hnp hd4 hwf4 hng4 hop4 (by decide)
  rw [hsz4] at hs4
  have hlow : (core.regs.get .x5 &&& BitVec.setWidth 32 (255 : Int64).toBitVec) = 4#32 := by
    rw [hx5]
    exact packCmdWord_low8 4#8 arg
  have hsrli : r0.get .x5 >>> 8 = arg.zeroExtend 32 := by
    rw [regs_get_set_ne' _ (by decide), hx5]
    exact packCmdWord_srli8 4#8 arg
  have hw0 : BitVec.ofNat 10 ((dz3SpBaseV v + BitVec.setWidth 32 (0 : Int64).toBitVec).toNat / 4) =
      dz3SpWord0 v := by cases v <;> decide
  have hw1 : BitVec.ofNat 10 ((dz3SpBaseV v + BitVec.setWidth 32 (4 : Int64).toBitVec).toNat / 4) =
      dz3SpWord1 v := by cases v <;> decide
  have hpc4 : ((0x0020#32 &&& ~~~1#32) + BitVec.setWidth 32 (dz3Jal2Imm v c).toBitVec &&& ~~~1#32) =
      (dz3Layout v c).barrierPc := by
    cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
  dsimp only at hs0 hs1 hs2 hs3 hs4
  rw [hlow] at hs0
  rw [hsrli] at hs1
  rw [hr1_sp, hr1_6, hw0] at hs2
  rw [hr1_sp, hr1_5, hw1] at hs3
  simp only [show ¬(Reg.ra = Reg.x0) by decide, ↓reduceIte, hpc4] at hs4
  let imF := im1.writeWord (dz3SpWord1 v) (arg.zeroExtend 32)
  have hshEq : sh2 = { sh with imems := sh.imems.set (laneCoreId c) imF } := by
    rcases sh with ⟨fs, gp, eb, fe, ⟨m0, m1, m2, m3⟩, ex, fl, iq⟩
    rcases lane3_three_cases c with rfl | rfl | rfl <;> rfl
  have hlen0 : (imemWordsOfImage (dz3Img v c)).length ≤ (dz3SpWord0 v).toNat := by
    cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide +kernel
  have hlen1 : (imemWordsOfImage (dz3Img v c)).length ≤ (dz3SpWord1 v).toNat := by
    cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide +kernel
  have him' : ImemMatchesImage imF (dz3Img v c) := by
    have h := imemMatchesImage_writeWord_ge
      (imemMatchesImage_writeWord_ge him hlen0 (by cases v <;> decide) 4#32)
      hlen1 (by cases v <;> decide) (arg.zeroExtend 32)
    simpa [imF, im1, BitVec.ofNat_toNat] using h
  have hc := (((hs0.trans hs1).trans hs2).trans hs3).trans hs4
  rw [hshEq] at hc
  simp only [List.cons_append, List.nil_append] at hc
  exact ⟨_, hc, rfl, hnt, hnp, (regs_get_set_ne' _ (by decide) _).trans hr1_sp,
    regs_get_set_same' _ .ra (by decide) (by decide) _, by simpa [vec4_get_set_eq] using him'⟩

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
    have hsz : (0#32 : BitVec 32).toNat + (dz3StartSubr v 0).size ≤ 0x1000 := by cases v <;> decide
    have hb0 : 16 + 4 ≤ (dz3StartSubr v 0).size := by cases v <;> decide
    have hb1 : 18 + 4 ≤ (dz3StartSubr v 0).size := by cases v <;> decide
    have hchk0 : checkSubInstr3 (dz3StartSubr v 0) 16 (.ADD .x17 .x0 .x5) 2 = true := by
      cases v <;> decide
    have hchk1 : checkSubInstr3 (dz3StartSubr v 0) 18 (.ADDI .x0 .x0 (.int64 0)) 2 = true := by
      cases v <;> decide
    obtain ⟨d0, hd0, hop0, hsz0, hwf0, hng0⟩ :=
      decode_of_checkSubInstr3 hcm (by decide) hb0 hsz hchk0
    have hs0 := coreIoExec_cmv_fifoPush (cid := 0) (c := core) (sh := sh) (fid := 1) (rs := .x5) k0
      hnt hnp (hpc ▸ hd0) hwf0 hng0 hop0 (by decide) hwr1
    rw [hpc, hsz0, hx5] at hs0
    let sh1 := { sh with fifos := sh.fifos.set 1 ((sh.fifos.get 1).push (dz3HaltWord arg)) }
    have hcm1 := bioCodeMatchesImage_of_imem_eq hcm hsz (sh₂ := sh1) rfl
    have hs1 := coreIoExec_nop1 (off := 18) k1 hnt hnp rfl hcm1 (by decide) hb1 hsz hchk1
      (c := { core with pc := 0x0012#32 })
    obtain ⟨c', h2, hpc', hnt', hnp', hsp', hra', him'⟩ :=
      dz3_unpack_store_exec v 0 arg { core with pc := 0x0014#32 } sh1 k2 k3 k4 k5 k6 hnt hnp rfl
        hsp hx5 him
    have hc := (hs0.trans hs1).trans h2
    simp only [List.cons_append, List.nil_append] at hc
    exact ⟨c', hc, hpc', hnt', hnp', hsp', hra', him'⟩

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
    have hsz : (0#32 : BitVec 32).toNat + (dz3StartSubr v 1).size ≤ 0x1000 := by cases v <;> decide
    have hb0 : 14 + 4 ≤ (dz3StartSubr v 1).size := by cases v <;> decide
    have hb1 : 16 + 4 ≤ (dz3StartSubr v 1).size := by cases v <;> decide
    have hb2 : 18 + 4 ≤ (dz3StartSubr v 1).size := by cases v <;> decide
    have hchk0 : checkSubInstr3 (dz3StartSubr v 1) 14 (.ADDI .x0 .x0 (.int64 0)) 2 = true := by
      cases v <;> decide
    have hchk1 : checkSubInstr3 (dz3StartSubr v 1) 16 (.ADD .x5 .x0 .x17) 2 = true := by
      cases v <;> decide
    have hchk2 : checkSubInstr3 (dz3StartSubr v 1) 18 (.ADD .x18 .x0 .x5) 2 = true := by
      cases v <;> decide
    have hs0 := coreIoExec_nop1 (off := 14) k0 hnt hnp (hpc.trans (by decide)) hcm (by decide) hb0
      hsz hchk0
    obtain ⟨d1, hd1, hop1, hsz1, hwf1, hng1⟩ :=
      decode_of_checkSubInstr3 hcm (by decide) hb1 hsz hchk1
    have hs1 := coreIoExec_cmv_fifoPop (cid := 1) (c := { core with pc := 0x0010#32 }) (sh := sh)
      (fid := 1) (rd := .x5) (v := dz3HaltWord arg) (rest := rest) k1 hnt hnp hd1 hwf1 hng1 hop1
      (by decide) (by decide) hf1
    rw [hsz1] at hs1
    let sh1 := { sh with fifos := sh.fifos.set 1 (sh.fifos.get 1).pop.2 }
    have hcm1 := bioCodeMatchesImage_of_imem_eq hcm hsz (sh₂ := sh1) rfl
    obtain ⟨d2, hd2, hop2, hsz2, hwf2, hng2⟩ :=
      decode_of_checkSubInstr3 hcm1 (by decide) hb2 hsz hchk2
    let r1 := core.regs.set .x5 (dz3HaltWord arg)
    have hwr2' : (sh1.fifos.get 2).writable = true := by
      simpa [sh1, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 2)] using hwr2
    have hs2 := coreIoExec_cmv_fifoPush (cid := 1) (c := { core with pc := 0x0012#32, regs := r1 })
      (sh := sh1) (fid := 2) (rs := .x5) k2 hnt hnp hd2 hwf2 hng2 hop2 (by decide) hwr2'
    rw [hsz2, regs_get_set_same' _ .x5 (by decide) (by decide)] at hs2
    let sh2 := { sh1 with fifos := sh1.fifos.set 2 ((sh1.fifos.get 2).push (dz3HaltWord arg)) }
    obtain ⟨c', h3, hpc', hnt', hnp', hsp', hra', him'⟩ :=
      dz3_unpack_store_exec v 1 arg { core with pc := 0x0014#32, regs := r1 } sh2 k3 k4 k5 k6 k7
        hnt hnp rfl ((regs_get_set_ne' _ (by decide) _).trans hsp)
        (regs_get_set_same' _ .x5 (by decide) (by decide) _) him
    dsimp only at hs0 hs1 hs2
    have hc := ((hs0.trans hs1).trans hs2).trans h3
    simp only [List.cons_append, List.nil_append] at hc
    exact ⟨c', hc, hpc', hnt', hnp', hsp', hra', him'⟩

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
    have hsz : (0#32 : BitVec 32).toNat + (dz3StartSubr v 2).size ≤ 0x1000 := by cases v <;> decide
    have hb0 : 14 + 4 ≤ (dz3StartSubr v 2).size := by cases v <;> decide
    have hb1 : 16 + 4 ≤ (dz3StartSubr v 2).size := by cases v <;> decide
    have hb2 : 18 + 4 ≤ (dz3StartSubr v 2).size := by cases v <;> decide
    have hchk0 : checkSubInstr3 (dz3StartSubr v 2) 14 (.ADDI .x0 .x0 (.int64 0)) 2 = true := by
      cases v <;> decide
    have hchk1 : checkSubInstr3 (dz3StartSubr v 2) 16 (.ADD .x5 .x0 .x18) 2 = true := by
      cases v <;> decide
    have hchk2 : checkSubInstr3 (dz3StartSubr v 2) 18 (.ADDI .x0 .x0 (.int64 0)) 2 = true := by
      cases v <;> decide
    have hs0 := coreIoExec_nop1 (off := 14) k0 hnt hnp (hpc.trans (by decide)) hcm (by decide) hb0
      hsz hchk0
    obtain ⟨d1, hd1, hop1, hsz1, hwf1, hng1⟩ :=
      decode_of_checkSubInstr3 hcm (by decide) hb1 hsz hchk1
    have hs1 := coreIoExec_cmv_fifoPop (cid := 2) (c := { core with pc := 0x0010#32 }) (sh := sh)
      (fid := 2) (rd := .x5) (v := dz3HaltWord arg) (rest := rest) k1 hnt hnp hd1 hwf1 hng1 hop1
      (by decide) (by decide) hf2
    rw [hsz1] at hs1
    let sh1 := { sh with fifos := sh.fifos.set 2 (sh.fifos.get 2).pop.2 }
    have hcm1 := bioCodeMatchesImage_of_imem_eq hcm hsz (sh₂ := sh1) rfl
    let r1 := core.regs.set .x5 (dz3HaltWord arg)
    have hs2 := coreIoExec_nop1 (off := 18) k2 hnt hnp rfl hcm1 (by decide) hb2 hsz hchk2
      (c := { core with pc := 0x0012#32, regs := r1 })
    obtain ⟨c', h3, hpc', hnt', hnp', hsp', hra', him'⟩ :=
      dz3_unpack_store_exec v 2 arg { core with pc := 0x0014#32, regs := r1 } sh1 k3 k4 k5 k6 k7
        hnt hnp rfl ((regs_get_set_ne' _ (by decide) _).trans hsp)
        (regs_get_set_same' _ .x5 (by decide) (by decide) _) him
    dsimp only at hs0 hs1 hs2
    have hc := ((hs0.trans hs1).trans hs2).trans h3
    simp only [List.cons_append, List.nil_append] at hc
    exact ⟨c', hc, hpc', hnt', hnp', hsp', hra', him'⟩

/-! ## 4. Exact 12-Step Halt Tail (`0x0022 → 0x0040`, ALL 6 `w5_dz3` Binaries) -/

/-- Exact 12-step halt-tail PC trace across ALL 6 `w5_dz3_{4487,65}_c{0,1,2}` binaries. -/
def dz3HaltTailPcs : List (BitVec 32) :=
  [ 0x0022#32, 0x0024#32, 0x0028#32, 0x002a#32, 0x002c#32, 0x0030#32,
    0x0032#32, 0x0034#32, 0x0038#32, 0x003a#32, 0x003c#32, 0x0040#32 ]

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
    have hsz : (0#32 : BitVec 32).toNat + (dz3StartSubr v c).size ≤ 0x1000 := by
      cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
    have hchk0 : checkSubInstr3 (dz3StartSubr v c) 34 (.LW .x6 ⟨.sp, 0⟩) 2 = true := by
      cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
    have hchk1 : checkSubInstr3 (dz3StartSubr v c) 36 (.BEQ .x6 .x0 (.int64 32)) 4 = true := by
      cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
    have hchk2 : checkSubInstr3 (dz3StartSubr v c) 40 (.ADDI .x7 .x0 (.int64 1)) 2 = true := by
      cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
    have hchk3 : checkSubInstr3 (dz3StartSubr v c) 42 (.ADDI .x0 .x0 (.int64 0)) 2 = true := by
      cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
    have hchk4 : checkSubInstr3 (dz3StartSubr v c) 44 (.BEQ .x6 .x7 (.int64 (dz3Beq1Imm v))) 4 =
        true := by cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
    have hchk5 : checkSubInstr3 (dz3StartSubr v c) 48 (.ADDI .x7 .x0 (.int64 2)) 2 = true := by
      cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
    have hchk6 : checkSubInstr3 (dz3StartSubr v c) 50 (.ADDI .x0 .x0 (.int64 0)) 2 = true := by
      cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
    have hchk7 : checkSubInstr3 (dz3StartSubr v c) 52 (.BEQ .x6 .x7 (.int64 (dz3Beq2Imm v))) 4 =
        true := by cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
    have hchk8 : checkSubInstr3 (dz3StartSubr v c) 56 (.ADDI .x7 .x0 (.int64 3)) 2 = true := by
      cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
    have hchk9 : checkSubInstr3 (dz3StartSubr v c) 58 (.ADDI .x0 .x0 (.int64 0)) 2 = true := by
      cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
    have hchk10 : checkSubInstr3 (dz3StartSubr v c) 60 (.BEQ .x6 .x7 (.int64 (dz3Beq3Imm v))) 4 =
        true := by cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
    have hsz68 : (dz3StartSubr v c).size = 68 := by
      cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
    obtain ⟨d0, hd0, hop0, hsz0, hwf0, hng0⟩ :=
      decode_of_checkSubInstr3 hcm (by decide) (by omega) hsz hchk0
    obtain ⟨d1, hd1, hop1, hsz1, hwf1, hng1⟩ :=
      decode_of_checkSubInstr3 hcm (by decide) (by omega) hsz hchk1
    obtain ⟨d2, hd2, hop2, hsz2, hwf2, hng2⟩ :=
      decode_of_checkSubInstr3 hcm (by decide) (by omega) hsz hchk2
    obtain ⟨d4, hd4, hop4, hsz4, hwf4, hng4⟩ :=
      decode_of_checkSubInstr3 hcm (by decide) (by omega) hsz hchk4
    obtain ⟨d5, hd5, hop5, hsz5, hwf5, hng5⟩ :=
      decode_of_checkSubInstr3 hcm (by decide) (by omega) hsz hchk5
    obtain ⟨d7, hd7, hop7, hsz7, hwf7, hng7⟩ :=
      decode_of_checkSubInstr3 hcm (by decide) (by omega) hsz hchk7
    obtain ⟨d8, hd8, hop8, hsz8, hwf8, hng8⟩ :=
      decode_of_checkSubInstr3 hcm (by decide) (by omega) hsz hchk8
    obtain ⟨d10, hd10, hop10, hsz10, hwf10, hng10⟩ :=
      decode_of_checkSubInstr3 hcm (by decide) (by omega) hsz hchk10
    have hspLoc : (core.regs.get .sp + (0 : Int64).toBitVec.setWidth 32).toNat % 4 = 0 ∧
        (core.regs.get .sp + (0 : Int64).toBitVec.setWidth 32).toNat < 0x1000 := by
      rw [hsp]
      cases v <;> decide
    have hw0 : BitVec.ofNat 10
        ((dz3SpBaseV v + BitVec.setWidth 32 (0 : Int64).toBitVec).toNat / 4) = dz3SpWord0 v := by
      cases v <;> decide
    have hs0 := coreIoExec_lw_local (cid := laneCoreId c) (c := core) (sh := sh) k0 hnt hnp
      (hpc ▸ hd0) hwf0 hng0 hop0 (by decide) (by decide) (by decide) hspLoc
    rw [hpc, hsz0] at hs0
    dsimp only at hs0
    rw [hsp, hw0, hop] at hs0
    let r0 := core.regs.set .x6 4#32
    have h0x0 : r0.get .x0 = 0#32 := by cases r0 <;> rfl
    have h0x6 : r0.get .x6 = 4#32 := regs_get_set_same' _ .x6 (by decide) (by decide) _
    have hs1 := coreIoExec_branch (cid := laneCoreId c)
      (c := { core with pc := 0x0024#32, regs := r0 }) (sh := sh) false k1 hnt hnp hd1 hwf1 hng1
      hop1 (by decide) (by decide)
    rw [hsz1] at hs1
    dsimp only at hs1
    rw [h0x6, h0x0] at hs1
    have hs2 := coreIoExec_addi (cid := laneCoreId c)
      (c := { core with pc := 0x0028#32, regs := r0 }) (sh := sh) k2 hnt hnp hd2 hwf2 hng2 hop2
      (by decide) (by decide)
    rw [hsz2] at hs2
    dsimp only at hs2
    simp only [show ¬(Reg.x7 = Reg.x0) by decide, ↓reduceIte, h0x0] at hs2
    let r1 := r0.set .x7 1#32
    have hs3 := coreIoExec_nop1 (off := 42) k3 hnt hnp rfl hcm (by decide) (by omega) hsz hchk3
      (c := { core with pc := 0x002a#32, regs := r1 })
    have h1x6 : r1.get .x6 = 4#32 := (regs_get_set_ne' _ (by decide) _).trans h0x6
    have h1x7 : r1.get .x7 = 1#32 := regs_get_set_same' _ .x7 (by decide) (by decide) _
    have hs4 := coreIoExec_branch (cid := laneCoreId c)
      (c := { core with pc := 0x002c#32, regs := r1 }) (sh := sh) false k4 hnt hnp hd4 hwf4 hng4
      hop4 (by decide) (by decide)
    rw [hsz4] at hs4
    dsimp only at hs4
    rw [h1x6, h1x7] at hs4
    have h1x0 : r1.get .x0 = 0#32 := by cases r1 <;> rfl
    have hs5 := coreIoExec_addi (cid := laneCoreId c)
      (c := { core with pc := 0x0030#32, regs := r1 }) (sh := sh) k5 hnt hnp hd5 hwf5 hng5 hop5
      (by decide) (by decide)
    rw [hsz5] at hs5
    dsimp only at hs5
    simp only [show ¬(Reg.x7 = Reg.x0) by decide, ↓reduceIte, h1x0] at hs5
    rw [regs_set_same'] at hs5
    let r2 := r0.set .x7 2#32
    have hs6 := coreIoExec_nop1 (off := 50) k6 hnt hnp rfl hcm (by decide) (by omega) hsz hchk6
      (c := { core with pc := 0x0032#32, regs := r2 })
    have h2x6 : r2.get .x6 = 4#32 := (regs_get_set_ne' _ (by decide) _).trans h0x6
    have h2x7 : r2.get .x7 = 2#32 := regs_get_set_same' _ .x7 (by decide) (by decide) _
    have hs7 := coreIoExec_branch (cid := laneCoreId c)
      (c := { core with pc := 0x0034#32, regs := r2 }) (sh := sh) false k7 hnt hnp hd7 hwf7 hng7
      hop7 (by decide) (by decide)
    rw [hsz7] at hs7
    dsimp only at hs7
    rw [h2x6, h2x7] at hs7
    have h2x0 : r2.get .x0 = 0#32 := by cases r2 <;> rfl
    have hs8 := coreIoExec_addi (cid := laneCoreId c)
      (c := { core with pc := 0x0038#32, regs := r2 }) (sh := sh) k8 hnt hnp hd8 hwf8 hng8 hop8
      (by decide) (by decide)
    rw [hsz8] at hs8
    dsimp only at hs8
    simp only [show ¬(Reg.x7 = Reg.x0) by decide, ↓reduceIte, h2x0] at hs8
    rw [regs_set_same'] at hs8
    let r3 := r0.set .x7 3#32
    have hs9 := coreIoExec_nop1 (off := 58) k9 hnt hnp rfl hcm (by decide) (by omega) hsz hchk9
      (c := { core with pc := 0x003a#32, regs := r3 })
    have h3x6 : r3.get .x6 = 4#32 := (regs_get_set_ne' _ (by decide) _).trans h0x6
    have h3x7 : r3.get .x7 = 3#32 := regs_get_set_same' _ .x7 (by decide) (by decide) _
    have hs10 := coreIoExec_branch (cid := laneCoreId c)
      (c := { core with pc := 0x003c#32, regs := r3 }) (sh := sh) false k10 hnt hnp hd10 hwf10
      hng10 hop10 (by decide) (by decide)
    rw [hsz10] at hs10
    dsimp only at hs10
    rw [h3x6, h3x7] at hs10
    have hd11 : bioDecode (bioFetchHalf (laneCoreId c) sh (0x0040#32 &&& ~~~1#32))
        (bioFetchWord32 (laneCoreId c) sh (0x0040#32 &&& ~~~1#32)) = none := by
      rw [show (0x0040#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 64 by decide,
        bioDecode_of_code hcm 64 (by decide) (by omega) hsz]
      cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
    have hs11 := coreIoExec_trap (cid := laneCoreId c)
      (c := { core with pc := 0x0040#32, regs := r3 }) (sh := sh) k11 hnt hnp hd11
    have hc := ((((((((((hs0.trans hs1).trans hs2).trans hs3).trans hs4).trans hs5).trans
      hs6).trans hs7).trans hs8).trans hs9).trans hs10).trans hs11
    simp only [List.cons_append, List.nil_append] at hc
    exact ⟨_, hc, rfl, rfl⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio
