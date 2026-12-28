/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio.StepKit
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Concrete `w5_ovl3_c{0,1,2}` & `w5_ovl3_probe` Self-DMA Execution (`Pqc.MlDsa3Bio.Ovl3Exec`)

Complete concrete from-reset `CoreIoExec` proofs for ALL **4** self-DMA overlay binaries in
`mldsa_w5_3bio_converged`:
1. `w5_ovl3_probe_exec` (4 steps): executes `w5_ovl3_probe` from `pc = 0#32`, stores `x10` into
   `IMEM[512]` (`0x0800`), preserves `ImemMatchesImage _ w5_ovl3_probe`, and traps at `0x000c#32`.
2. `w5_ovl3_c0_load_exec` (23 steps) & `w5_ovl3_c0_probe_exec` (27 steps): FIFO 0 → FIFO 1,
   self-DMA overwrite of `IMEM0[0..3]`, elapsed `x31` cycle capture into `x10`, jump to `0x0000`,
   dynamic execution of `w5_ovl3_probe`, and clean trap at `0x000c#32`.
3. `w5_ovl3_c1_load_exec` (21 steps) & `w5_ovl3_c1_probe_exec` (25 steps): FIFO 1 → FIFO 2.
4. `w5_ovl3_c2_load_exec` (15 steps) & `w5_ovl3_c2_probe_exec` (19 steps): FIFO 2 consumer.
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

/-! ## 1. Certified `w5_ovl3` Sub-Images & `w5_ovl3_probe` Execution (4 Steps) -/

/-- Exact 4-byte entry jump `j 0x0fc0` at `0x0000` in ALL 3 `w5_ovl3_c{0,1,2}` binaries. -/
def ovl3EntryJump4 : ByteArray := ByteArray.mk #[0x6f, 0x00, 0x10, 0x7c]

/-- Exact loader sub-images at `0x0fc0` for `w5_ovl3_c{0,1,2}` (including `.word 0` halt). -/
def ovl3LoaderSubr : Lane3 → ByteArray
  | ⟨0, _⟩ => ByteArray.mk #[
    0xc2, 0x85, 0x7e, 0x84, 0xae, 0x88, 0x01, 0x45, 0x63, 0x86, 0x05, 0x02, 0x42, 0x86, 0xb2, 0x88,
    0x10, 0xc1, 0x42, 0x86, 0xb2, 0x88, 0x50, 0xc1, 0x42, 0x86, 0xb2, 0x88, 0x10, 0xc5, 0x42, 0x86,
    0xb2, 0x88, 0x50, 0xc5, 0x13, 0x05, 0x05, 0x01, 0xe3, 0x12, 0xb5, 0xfe, 0x7e, 0x85, 0x01, 0x8d,
    0x67, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
  | ⟨1, _⟩ => ByteArray.mk #[
    0xc6, 0x85, 0x2e, 0x89, 0x01, 0x45, 0x01, 0x00, 0x63, 0x84, 0x05, 0x02, 0x46, 0x86, 0x32, 0x89,
    0x10, 0xc1, 0x46, 0x86, 0x32, 0x89, 0x50, 0xc1, 0x46, 0x86, 0x32, 0x89, 0x10, 0xc5, 0x46, 0x86,
    0x32, 0x89, 0x50, 0xc5, 0x13, 0x05, 0x05, 0x01, 0xe3, 0x12, 0xb5, 0xfe, 0x67, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00]
  | ⟨2, _⟩ => ByteArray.mk #[
    0xca, 0x85, 0x01, 0x45, 0x63, 0x80, 0x05, 0x02, 0x4a, 0x86, 0x10, 0xc1, 0x4a, 0x86, 0x50, 0xc1,
    0x4a, 0x86, 0x10, 0xc5, 0x4a, 0x86, 0x50, 0xc5, 0x13, 0x05, 0x05, 0x01, 0xe3, 0x16, 0xb5, 0xfe,
    0x67, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

theorem ovl3_subimages (c : Lane3) :
    SubImageAt (bioImageTextBytes (ovl3Img c)) ovl3EntryJump4 0#32 0#32 ∧
    SubImageAt (bioImageTextBytes (ovl3Img c)) (ovl3LoaderSubr c) 0#32 0x0fc0#32 := by
  rcases lane3_three_cases c with rfl | rfl | rfl <;>
    exact ⟨subImageAt_of_checkBio (by decide +kernel),
      subImageAt_of_checkBio (by decide +kernel)⟩

/-- Exact 4-word self-DMA IMEM write helper: writing `[w0, w1, w2, w3]` into words `0..3`. -/
def write4Words (im : Imem) (w0 w1 w2 w3 : BitVec 32) : Imem :=
  (((im.writeWord 0#10 w0).writeWord 1#10 w1).writeWord 2#10 w2).writeWord 3#10 w3

theorem imemMatchesImage_write4Words_probe (im : Imem) :
    ImemMatchesImage (write4Words im 0x000015b7#32 0x80058593#32 0x00a5a023#32 0x00000000#32)
      w5_ovl3_probe := by
  intro i hi
  have hlen : (imemWordsOfImage w5_ovl3_probe).length = 4 := by decide
  rw [hlen] at hi
  have hsame : ∀ (m : Imem) (idx : BitVec 10) (v : BitVec 32),
      (m.writeWord idx v).readWord idx = v := fun m idx v => by
    unfold WordMem.readWord WordMem.writeWord
    simp
  match i, hi with
  | 0, _ =>
    rw [write4Words, WordMem.readWord_writeWord_ne _ (by decide),
      WordMem.readWord_writeWord_ne _ (by decide), WordMem.readWord_writeWord_ne _ (by decide),
      hsame]
    rfl
  | 1, _ =>
    rw [write4Words, WordMem.readWord_writeWord_ne _ (by decide),
      WordMem.readWord_writeWord_ne _ (by decide), hsame]
    rfl
  | 2, _ =>
    rw [write4Words, WordMem.readWord_writeWord_ne _ (by decide), hsame]
    rfl
  | 3, _ =>
    rw [write4Words, hsame]
    rfl

/-- Exact 4-step PC trace of `w5_ovl3_probe`. -/
def ovl3ProbePcs : List (BitVec 32) := [0x0000#32, 0x0004#32, 0x0008#32, 0x000c#32]

/-- Exact 23-step PC trace of `w5_ovl3_c0` loading a 16-byte payload to `0x0000`. -/
def ovl3C0LoadPcs : List (BitVec 32) :=
  [ 0x0000#32, 0x0fc0#32, 0x0fc2#32, 0x0fc4#32, 0x0fc6#32, 0x0fc8#32, 0x0fcc#32, 0x0fce#32,
    0x0fd0#32, 0x0fd2#32, 0x0fd4#32, 0x0fd6#32, 0x0fd8#32, 0x0fda#32, 0x0fdc#32, 0x0fde#32,
    0x0fe0#32, 0x0fe2#32, 0x0fe4#32, 0x0fe8#32, 0x0fec#32, 0x0fee#32, 0x0ff0#32 ]

/-- Exact 21-step PC trace of `w5_ovl3_c1` loading a 16-byte payload to `0x0000`. -/
def ovl3C1LoadPcs : List (BitVec 32) :=
  [ 0x0000#32, 0x0fc0#32, 0x0fc2#32, 0x0fc4#32, 0x0fc6#32, 0x0fc8#32, 0x0fcc#32, 0x0fce#32,
    0x0fd0#32, 0x0fd2#32, 0x0fd4#32, 0x0fd6#32, 0x0fd8#32, 0x0fda#32, 0x0fdc#32, 0x0fde#32,
    0x0fe0#32, 0x0fe2#32, 0x0fe4#32, 0x0fe8#32, 0x0fec#32 ]

/-- Exact 15-step PC trace of `w5_ovl3_c2` loading a 16-byte payload to `0x0000`. -/
def ovl3C2LoadPcs : List (BitVec 32) :=
  [ 0x0000#32, 0x0fc0#32, 0x0fc2#32, 0x0fc4#32, 0x0fc8#32, 0x0fca#32, 0x0fcc#32, 0x0fce#32,
    0x0fd0#32, 0x0fd2#32, 0x0fd4#32, 0x0fd6#32, 0x0fd8#32, 0x0fdc#32, 0x0fe0#32 ]

private theorem bioRegs_get_set_same (r : BioRegs) (reg : Reg) (h0 : reg ≠ .x0)
    (hr : reg.toNat < 16) (v : BitVec 32) : (r.set reg v).get reg = v := by
  cases r
  cases reg with
  | x0 => exact absurd rfl h0
  | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 => rfl
  | _ => exact absurd hr (by decide)

private theorem bioRegs_get_set_ne (r : BioRegs) {r1 r2 : Reg} (hne : r1 ≠ r2) (v : BitVec 32) :
    (r.set r1 v).get r2 = r.get r2 := by
  cases r
  cases r1 <;> cases r2 <;> first | exact absurd rfl hne | rfl

private theorem bioRegs_set_same (r : BioRegs) (reg : Reg) (a b : BitVec 32) :
    (r.set reg a).set reg b = r.set reg b := by
  cases r
  cases reg <;> rfl

/-- **Exact 4-Step `CoreIoExec` Execution of `w5_ovl3_probe`:** -/
theorem w5_ovl3_probe_exec (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (k0 k1 k2 k3 : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32)
    (him : ImemMatchesImage (sh.imems.get cid) w5_ovl3_probe) :
    let im' := (sh.imems.get cid).writeWord (BitVec.ofNat 10 512) (c.regs.get .x10)
    let sh' := { sh with imems := sh.imems.set cid im' }
    let c' : BioCoreState :=
      { c with pc := 0x000c#32, regs := c.regs.set .x11 0x0800#32, trapped := true }
    CoreIoExec cid c sh [k0, k1, k2, k3] c' sh' [] ovl3ProbePcs ∧
    ImemMatchesImage (sh'.imems.get cid) w5_ovl3_probe := by
  intro im' sh' c'
  have hcm0 : bioCodeMatchesImage cid sh w5Ovl3ProbeSubr 0#32 :=
    bioCodeMatchesImage_of_subImageAt
      (mldsa3Bio_codeMatchesImage (by decide : w5_ovl3_probe ∈ allMlDsa3BioImages) him)
      w5_ovl3_templates.2.2.2
  obtain ⟨d0, hd0, hop0, hsz0, hwf0, hng0⟩ := decode_of_checkSubInstr3 hcm0 (off := 0)
    (op := .LUI .x11 (.int64 1)) (sz := 4) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨d1, hd1, hop1, hsz1, hwf1, hng1⟩ := decode_of_checkSubInstr3 hcm0 (off := 4)
    (op := .ADDI .x11 .x11 (.int64 (-2048))) (sz := 4) (by decide) (by decide) (by decide)
    (by decide)
  obtain ⟨d2, hd2, hop2, hsz2, hwf2, hng2⟩ := decode_of_checkSubInstr3 hcm0 (off := 8)
    (op := .SW .x10 ⟨.x11, 0⟩) (sz := 4) (by decide) (by decide) (by decide) (by decide)
  have hs0 := coreIoExec_lui (cid := cid) (c := c) (sh := sh) k0 hnt hnp (hpc ▸ hd0) hwf0 hng0
    hop0 (by decide) (by decide)
  rw [hpc, hsz0] at hs0
  have hs1 := coreIoExec_addi (cid := cid)
    (c := { c with pc := 0x0004#32, regs := c.regs.set .x11 0x1000#32 }) (sh := sh)
    k1 hnt hnp hd1 hwf1 hng1 hop1 (by decide) (by decide)
  rw [hsz1] at hs1
  have hget11 := bioRegs_get_set_same c.regs .x11 (by decide) (by decide) 0x1000#32
  have hget11' := bioRegs_get_set_same c.regs .x11 (by decide) (by decide) 0x0800#32
  have hget10' := bioRegs_get_set_ne c.regs (r1 := .x11) (r2 := .x10) (by decide) 0x0800#32
  have hs2 := coreIoExec_sw_local (cid := cid)
    (c := { c with pc := 0x0008#32, regs := c.regs.set .x11 0x0800#32 }) (sh := sh)
    k2 hnt hnp hd2 hwf2 hng2 hop2 (by decide) (by decide) (by
      rw [hget11']
      decide)
  rw [hsz2] at hs2
  have him' : ImemMatchesImage (sh'.imems.get cid) w5_ovl3_probe := by
    simp only [sh', vec4_get_set_eq]
    exact imemMatchesImage_writeWord_ge him (by decide) (by decide) _
  have hcm3 : bioCodeMatchesImage cid sh' w5Ovl3ProbeSubr 0#32 :=
    bioCodeMatchesImage_of_subImageAt
      (mldsa3Bio_codeMatchesImage (by decide : w5_ovl3_probe ∈ allMlDsa3BioImages) him')
      w5_ovl3_templates.2.2.2
  have hd3 : bioDecode (bioFetchHalf cid sh' (0x000c#32 &&& ~~~1#32))
      (bioFetchWord32 cid sh' (0x000c#32 &&& ~~~1#32)) = none := by
    rw [show (0x000c#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 12 by decide,
      bioDecode_of_code hcm3 12 (by decide) (by decide) (by decide)]
    decide
  have hs3 := coreIoExec_trap (cid := cid)
    (c := { c with pc := 0x000c#32, regs := c.regs.set .x11 0x0800#32 }) (sh := sh') k3
    hnt hnp hd3
  dsimp only at hs0 hs1 hs2
  rw [show ((0#32 &&& ~~~1#32) + BitVec.ofNat 32 4 &&& ~~~1#32) = 0x0004#32 by decide,
      show BitVec.signExtend 32 (BitVec.setWidth 32 (Int64.toBitVec 1) <<< 12) = 0x1000#32 by
        decide] at hs0
  rw [show ((0x0004#32 &&& ~~~1#32) + BitVec.ofNat 32 4 &&& ~~~1#32) = 0x0008#32 by decide,
      show (if Reg.x11 = Reg.x0 then c.regs.set .x11 0x1000#32
            else (c.regs.set .x11 0x1000#32).set .x11
              ((c.regs.set .x11 0x1000#32).get .x11 +
                BitVec.setWidth 32 (-2048 : Int64).toBitVec)) =
        c.regs.set .x11 0x0800#32 by
        simp only [show ¬(Reg.x11 = Reg.x0) by decide, ↓reduceIte, hget11,
          show (0x1000#32 : BitVec 32) + (-2048 : Int64).toBitVec.setWidth 32 = 0x0800#32 by decide,
          bioRegs_set_same]] at hs1
  rw [show ((0x0008#32 &&& ~~~1#32) + BitVec.ofNat 32 4 &&& ~~~1#32) = 0x000c#32 by decide,
      hget11', hget10',
      show (0x0800#32 : BitVec 32) + (0 : Int64).toBitVec.setWidth 32 = 0x0800#32 by decide] at hs2
  have hchain := ((hs0.trans hs1).trans hs2).trans hs3
  simp only [List.cons_append, List.nil_append] at hchain
  exact ⟨hchain, him'⟩

/-! ## 2. Factored 4-Word Self-DMA Relay Helper & `w5_ovl3_c{0,1,2}` Executions -/

private theorem fifo_writable_lt8 (f : BioFifo) (h : f.entries.length < 8) :
    f.writable = true := by
  unfold BioFifo.writable bioFifoDepth
  exact decide_eq_true (by omega)

private theorem fifo_push_len (f : BioFifo) (v : BitVec 32) (h : f.entries.length < 8) :
    (f.push v).entries.length = f.entries.length + 1 := by
  simp [BioFifo.push, fifo_writable_lt8 f h]

private theorem fifo_pop_entries (s : BioSharedState) (fid : FifoId) (a : BitVec 32)
    (rs : List (BitVec 32)) (h : (s.fifos.get fid).entries = a :: rs) :
    ((s.fifos.set fid (s.fifos.get fid).pop.2).get fid).entries = rs := by
  rw [vec4_get_set_eq]
  cases hf : s.fifos.get fid with
  | mk es lr =>
    simp only [hf] at h
    simp [BioFifo.pop, h]

private def relayWordSh (cid srcFid dstFid : CoreId) (widx : Nat) (w : BitVec 32)
    (sh : BioSharedState) : BioSharedState :=
  let sh1 := { sh with fifos := sh.fifos.set srcFid (sh.fifos.get srcFid).pop.2 }
  let sh2 := { sh1 with fifos := sh1.fifos.set dstFid ((sh1.fifos.get dstFid).push w) }
  { sh2 with imems := sh2.imems.set cid ((sh2.imems.get cid).writeWord (BitVec.ofNat 10 widx) w) }

private theorem ovl3_relay_word_exec {cid srcFid dstFid : CoreId}
    {c : BioCoreState} {sh : BioSharedState} {subr : ByteArray}
    {off widx : Nat} {w : BitVec 32} {rest : List (BitVec 32)}
    (k0 k1 k2 : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0fc0#32 + BitVec.ofNat 32 off) (hx10 : c.regs.get .x10 = 0#32)
    (hcm : bioCodeMatchesImage cid sh subr 0x0fc0#32)
    (hsz : 0x0fc0 + subr.size ≤ 0x1000) (hoff : off + 8 ≤ subr.size) (hev : off % 2 = 0)
    (hpop : checkSubInstr3 subr off (.ADD .x12 .x0 (fifoReg srcFid)) 2 = true)
    (hpush : checkSubInstr3 subr (off + 2) (.ADD (fifoReg dstFid) .x0 .x12) 2 = true)
    (hsw : checkSubInstr3 subr (off + 4) (.SW .x12 ⟨.x10, Int64.ofNat (4 * widx)⟩) 2 = true)
    (hw4 : widx < 4)
    (hsrc : (sh.fifos.get srcFid).entries = w :: rest)
    (hne : srcFid ≠ dstFid)
    (hdst : (sh.fifos.get dstFid).entries.length < 8) :
    CoreIoExec cid c sh [k0, k1, k2]
      { c with pc := 0x0fc0#32 + BitVec.ofNat 32 (off + 6), regs := c.regs.set .x12 w }
      (relayWordSh cid srcFid dstFid widx w sh)
      [.fifoPop srcFid w, .fifoPush dstFid w]
      [0x0fc0#32 + BitVec.ofNat 32 off, 0x0fc0#32 + BitVec.ofNat 32 (off + 2),
       0x0fc0#32 + BitVec.ofNat 32 (off + 4)] ∧
    bioCodeMatchesImage cid (relayWordSh cid srcFid dstFid widx w sh) subr 0x0fc0#32 := by
  let sh1 := { sh with fifos := sh.fifos.set srcFid (sh.fifos.get srcFid).pop.2 }
  let sh2 := { sh1 with fifos := sh1.fifos.set dstFid ((sh1.fifos.get dstFid).push w) }
  have h4032 : (0x0fc0#32 : BitVec 32).toNat = 4032 := by decide
  have hev0 : ((0x0fc0#32 : BitVec 32).toNat + off) % 2 = 0 := by omega
  obtain ⟨d0, hd0, hop0, hsz0, hwf0, hng0⟩ :=
    decode_of_checkSubInstr3 hcm hev0 (by omega) hsz hpop
  have hs0 := coreIoExec_cmv_fifoPop (cid := cid) (c := c) (sh := sh)
    (fid := srcFid) (rd := .x12) (v := w) (rest := rest) k0 hnt hnp (hpc ▸ hd0)
    hwf0 hng0 hop0 (by decide) (by decide) hsrc
  have hcm1 := bioCodeMatchesImage_of_imem_eq hcm hsz (sh₂ := sh1) rfl
  obtain ⟨d1, hd1, hop1, hsz1, hwf1, hng1⟩ :=
    decode_of_checkSubInstr3 hcm1 (by omega) (by omega) hsz hpush
  have hwr1 : (sh1.fifos.get dstFid).writable = true := by
    simp only [sh1, Vec4.get_set_of_ne _ hne]
    exact fifo_writable_lt8 _ hdst
  have hs1 := coreIoExec_cmv_fifoPush (cid := cid)
    (c := { c with pc := 0x0fc0#32 + BitVec.ofNat 32 (off + 2), regs := c.regs.set .x12 w })
    (sh := sh1) (fid := dstFid) (rs := .x12) k1 hnt hnp hd1 hwf1 hng1 hop1 (by decide) hwr1
  have hcm2 := bioCodeMatchesImage_of_imem_eq hcm1 hsz (sh₂ := sh2) rfl
  obtain ⟨d2, hd2, hop2, hsz2, hwf2, hng2⟩ :=
    decode_of_checkSubInstr3 hcm2 (by omega) (by omega) hsz hsw
  have hget12 : (c.regs.set .x12 w).get .x12 = w :=
    bioRegs_get_set_same _ .x12 (by decide) (by decide) w
  have hget10 : (c.regs.set .x12 w).get .x10 = 0#32 :=
    (bioRegs_get_set_ne _ (by decide) w).trans hx10
  have haddr : ((c.regs.set .x12 w).get .x10 + (Int64.ofNat (4 * widx)).toBitVec.setWidth 32) =
      BitVec.ofNat 32 (4 * widx) := by
    rw [hget10, BitVec.zero_add]
    match widx, hw4 with | 0, _ | 1, _ | 2, _ | 3, _ => decide
  have hs2 := coreIoExec_sw_local (cid := cid)
    (c := { c with pc := 0x0fc0#32 + BitVec.ofNat 32 (off + 4), regs := c.regs.set .x12 w })
    (sh := sh2) k2 hnt hnp hd2 hwf2 hng2 hop2 (by decide) (by decide) (by
      rw [haddr]
      match widx, hw4 with | 0, _ | 1, _ | 2, _ | 3, _ => decide)
  have hcm3 := bioCodeMatchesImage_writeWord_disjoint (widx := widx) hcm2 (by omega) hsz
    (.inl (by omega)) w
  have hlt64 : off < 64 := by omega
  have hpc1 : ((0x0fc0#32 + BitVec.ofNat 32 off) &&& ~~~1#32) + BitVec.ofNat 32 2 &&& ~~~1#32 =
      0x0fc0#32 + BitVec.ofNat 32 (off + 2) := by wnf_omega
  have hpc2 : ((0x0fc0#32 + BitVec.ofNat 32 (off + 2)) &&& ~~~1#32) + BitVec.ofNat 32 2 &&&
      ~~~1#32 = 0x0fc0#32 + BitVec.ofNat 32 (off + 4) := by wnf_omega
  have hpc3 : ((0x0fc0#32 + BitVec.ofNat 32 (off + 4)) &&& ~~~1#32) + BitVec.ofNat 32 2 &&&
      ~~~1#32 = 0x0fc0#32 + BitVec.ofNat 32 (off + 6) := by wnf_omega
  dsimp only at hs0 hs1 hs2
  rw [hpc, hsz0, hpc1] at hs0
  rw [hget12, hsz1, hpc2] at hs1
  rw [haddr, hget12, hsz2, hpc3, show (BitVec.ofNat 32 (4 * widx)).toNat / 4 = widx by
    match widx, hw4 with | 0, _ | 1, _ | 2, _ | 3, _ => decide] at hs2
  exact ⟨(hs0.trans hs1).trans hs2, hcm3⟩

/-- Factored 12-step 4-word self-DMA relay loop shared by `w5_ovl3_c0` and `w5_ovl3_c1`. -/
private theorem ovl3_relay_4words {cid srcFid dstFid : CoreId} {subr : ByteArray}
    {c : BioCoreState} {sh : BioSharedState}
    {w0 w1 w2 w3 : BitVec 32} {rest : List (BitVec 32)}
    (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0fcc#32) (hx10 : c.regs.get .x10 = 0#32)
    (hcm : bioCodeMatchesImage cid sh subr 0x0fc0#32)
    (hsz : 0x0fc0 + subr.size ≤ 0x1000) (hlen : 38 ≤ subr.size)
    (hchk0 : checkSubInstr3 subr 12 (.ADD .x12 .x0 (fifoReg srcFid)) 2 = true ∧
             checkSubInstr3 subr 14 (.ADD (fifoReg dstFid) .x0 .x12) 2 = true ∧
             checkSubInstr3 subr 16 (.SW .x12 ⟨.x10, 0⟩) 2 = true)
    (hchk1 : checkSubInstr3 subr 18 (.ADD .x12 .x0 (fifoReg srcFid)) 2 = true ∧
             checkSubInstr3 subr 20 (.ADD (fifoReg dstFid) .x0 .x12) 2 = true ∧
             checkSubInstr3 subr 22 (.SW .x12 ⟨.x10, 4⟩) 2 = true)
    (hchk2 : checkSubInstr3 subr 24 (.ADD .x12 .x0 (fifoReg srcFid)) 2 = true ∧
             checkSubInstr3 subr 26 (.ADD (fifoReg dstFid) .x0 .x12) 2 = true ∧
             checkSubInstr3 subr 28 (.SW .x12 ⟨.x10, 8⟩) 2 = true)
    (hchk3 : checkSubInstr3 subr 30 (.ADD .x12 .x0 (fifoReg srcFid)) 2 = true ∧
             checkSubInstr3 subr 32 (.ADD (fifoReg dstFid) .x0 .x12) 2 = true ∧
             checkSubInstr3 subr 34 (.SW .x12 ⟨.x10, 12⟩) 2 = true)
    (hsrc : (sh.fifos.get srcFid).entries = w0 :: w1 :: w2 :: w3 :: rest)
    (hne : srcFid ≠ dstFid)
    (hdst : (sh.fifos.get dstFid).entries.length + 4 ≤ 8) :
    let shW := relayWordSh cid srcFid dstFid 3 w3
      (relayWordSh cid srcFid dstFid 2 w2
        (relayWordSh cid srcFid dstFid 1 w1
          (relayWordSh cid srcFid dstFid 0 w0 sh)))
    CoreIoExec cid c sh [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11]
      { c with pc := 0x0fe4#32, regs := c.regs.set .x12 w3 } shW
      [.fifoPop srcFid w0, .fifoPush dstFid w0, .fifoPop srcFid w1, .fifoPush dstFid w1,
       .fifoPop srcFid w2, .fifoPush dstFid w2, .fifoPop srcFid w3, .fifoPush dstFid w3]
      [0x0fcc#32, 0x0fce#32, 0x0fd0#32, 0x0fd2#32, 0x0fd4#32, 0x0fd6#32,
       0x0fd8#32, 0x0fda#32, 0x0fdc#32, 0x0fde#32, 0x0fe0#32, 0x0fe2#32] ∧
    bioCodeMatchesImage cid shW subr 0x0fc0#32 := by
  have hpopW : ∀ (s : BioSharedState) (i : Nat) (a : BitVec 32) (rs : List (BitVec 32)),
      (s.fifos.get srcFid).entries = a :: rs →
      ((relayWordSh cid srcFid dstFid i a s).fifos.get srcFid).entries = rs := fun s i a rs h => by
    simp only [relayWordSh, Vec4.get_set_of_ne _ hne.symm]
    exact fifo_pop_entries s srcFid a rs h
  have hlenW : ∀ (s : BioSharedState) (i : Nat) (a : BitVec 32),
      (s.fifos.get dstFid).entries.length < 8 →
      ((relayWordSh cid srcFid dstFid i a s).fifos.get dstFid).entries.length =
        (s.fifos.get dstFid).entries.length + 1 := fun s i a hl => by
    simp only [relayWordSh, vec4_get_set_eq, Vec4.get_set_of_ne _ hne]
    exact fifo_push_len _ a hl
  have hx10s : ∀ v, (c.regs.set .x12 v).get .x10 = 0#32 := fun v => by
    rw [← hx10]
    cases c.regs
    rfl
  obtain ⟨hw0, hcm0⟩ := ovl3_relay_word_exec (off := 12) (widx := 0) (w := w0)
    (rest := w1 :: w2 :: w3 :: rest) k0 k1 k2 hnt hnp hpc hx10 hcm hsz (by omega) (by decide)
    hchk0.1 hchk0.2.1 hchk0.2.2 (by decide) hsrc hne (by omega)
  let s0 := relayWordSh cid srcFid dstFid 0 w0 sh
  have hs0_src : (s0.fifos.get srcFid).entries = w1 :: w2 :: w3 :: rest := hpopW sh 0 w0 _ hsrc
  have hs0_len : (s0.fifos.get dstFid).entries.length = (sh.fifos.get dstFid).entries.length + 1 :=
    hlenW sh 0 w0 (by omega)
  obtain ⟨hw1, hcm1⟩ := ovl3_relay_word_exec
    (c := { c with pc := 0x0fd2#32, regs := c.regs.set .x12 w0 }) (sh := s0) (off := 18)
    (widx := 1) (w := w1) (rest := w2 :: w3 :: rest) k3 k4 k5 hnt hnp rfl (hx10s w0) hcm0 hsz
    (by omega) (by decide) hchk1.1 hchk1.2.1 hchk1.2.2 (by decide) hs0_src hne (by omega)
  rw [bioRegs_set_same] at hw1
  let s1 := relayWordSh cid srcFid dstFid 1 w1 s0
  have hs1_src : (s1.fifos.get srcFid).entries = w2 :: w3 :: rest := hpopW s0 1 w1 _ hs0_src
  have hs1_len : (s1.fifos.get dstFid).entries.length = (s0.fifos.get dstFid).entries.length + 1 :=
    hlenW s0 1 w1 (by omega)
  obtain ⟨hw2, hcm2⟩ := ovl3_relay_word_exec
    (c := { c with pc := 0x0fd8#32, regs := c.regs.set .x12 w1 }) (sh := s1) (off := 24)
    (widx := 2) (w := w2) (rest := w3 :: rest) k6 k7 k8 hnt hnp rfl (hx10s w1) hcm1 hsz (by omega)
    (by decide) hchk2.1 hchk2.2.1 hchk2.2.2 (by decide) hs1_src hne (by omega)
  rw [bioRegs_set_same] at hw2
  let s2 := relayWordSh cid srcFid dstFid 2 w2 s1
  have hs2_src : (s2.fifos.get srcFid).entries = w3 :: rest := hpopW s1 2 w2 _ hs1_src
  have hs2_len : (s2.fifos.get dstFid).entries.length = (s1.fifos.get dstFid).entries.length + 1 :=
    hlenW s1 2 w2 (by omega)
  obtain ⟨hw3, hcm3⟩ := ovl3_relay_word_exec
    (c := { c with pc := 0x0fde#32, regs := c.regs.set .x12 w2 }) (sh := s2) (off := 30)
    (widx := 3) (w := w3) (rest := rest) k9 k10 k11 hnt hnp rfl (hx10s w2) hcm2 hsz (by omega)
    (by decide) hchk3.1 hchk3.2.1 hchk3.2.2 (by decide) hs2_src hne (by omega)
  rw [bioRegs_set_same] at hw3
  have hchain := ((hw0.trans hw1).trans hw2).trans hw3
  simp only [List.cons_append, List.nil_append] at hchain
  exact ⟨hchain, hcm3⟩

/-- **Exact 23-Step Self-DMA Load Execution of `w5_ovl3_c0` (Core 0, FIFO 0 → FIFO 1):** -/
theorem w5_ovl3_c0_load_exec (c0 : BioCoreState) (sh0 : BioSharedState)
    (w0 w1 w2 w3 : BitVec 32) (rest0 : List (BitVec 32)) (clks : List (BitVec 30))
    (hclks : clks.length = 23) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0#32) (him : ImemMatchesImage (sh0.imems.get 0) w5_ovl3_c0)
    (hf0 : (sh0.fifos.get 0).entries = 16#32 :: w0 :: w1 :: w2 :: w3 :: rest0)
    (hf1 : (sh0.fifos.get 1).entries.length + 5 ≤ 8) :
    let clkStart := (0#2 : BitVec 2) ++ clks.getD 2 0#30
    let clkEnd := (0#2 : BitVec 2) ++ clks.getD 20 0#30
    let sh' := { sh0 with
      fifos := (sh0.fifos.set 0 { entries := rest0, lastRead := w3 }).set 1
        (pushFifoList (sh0.fifos.get 1) [16#32, w0, w1, w2, w3])
      imems := sh0.imems.set 0 (write4Words (sh0.imems.get 0) w0 w1 w2 w3) }
    ∃ c' : BioCoreState,
      CoreIoExec 0 c0 sh0 clks c' sh'
        [.fifoPop 0 16#32, .clkRead clkStart, .fifoPush 1 16#32, .fifoPop 0 w0, .fifoPush 1 w0,
         .fifoPop 0 w1, .fifoPush 1 w1, .fifoPop 0 w2, .fifoPush 1 w2, .fifoPop 0 w3,
         .fifoPush 1 w3, .clkRead clkEnd] ovl3C0LoadPcs ∧
      c'.pc = 0#32 ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.regs.get .x10 = clkEnd - clkStart := by
  match clks, hclks with
  | [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18,
     k19, k20, k21, k22], _ =>
    have hcmFull := mldsa3Bio_codeMatchesImage (by decide : w5_ovl3_c0 ∈ allMlDsa3BioImages) him
    have hcmJ := bioCodeMatchesImage_of_subImageAt hcmFull (ovl3_subimages 0).1
    have hcmL := bioCodeMatchesImage_of_subImageAt hcmFull (ovl3_subimages 0).2
    have hsz : 0x0fc0 + (ovl3LoaderSubr 0).size ≤ 0x1000 := by decide
    obtain ⟨d0, hd0, hop0, _, hwf0, hng0⟩ := decode_of_checkSubInstr3 hcmJ (off := 0)
      (op := .JAL .x0 (.int64 0x0fc0)) (sz := 4) (by decide) (by decide) (by decide) (by decide)
    have hs0 := coreIoExec_jal (cid := 0) (c := c0) (sh := sh0) k0 hnt hnp (hpc ▸ hd0) hwf0 hng0
      hop0 (by decide)
    rw [hpc] at hs0
    obtain ⟨d1, hd1, hop1, hsz1, hwf1, hng1⟩ := decode_of_checkSubInstr3 hcmL (off := 0)
      (op := .ADD .x11 .x0 (fifoReg 0)) (sz := 2) (by decide) (by decide) hsz (by decide)
    have hs1 := coreIoExec_cmv_fifoPop (cid := 0) (c := { c0 with pc := 0x0fc0#32 }) (sh := sh0)
      (fid := 0) (rd := .x11) (v := 16#32) (rest := w0 :: w1 :: w2 :: w3 :: rest0) k1 hnt hnp
      hd1 hwf1 hng1 hop1 (by decide) (by decide) hf0
    rw [hsz1] at hs1
    let sh1 := { sh0 with fifos := sh0.fifos.set 0 (sh0.fifos.get 0).pop.2 }
    have hcmL1 := bioCodeMatchesImage_of_imem_eq hcmL hsz (sh₂ := sh1) rfl
    obtain ⟨d2, hd2, hop2, hsz2, hwf2, hng2⟩ := decode_of_checkSubInstr3 hcmL1 (off := 2)
      (op := .ADD .x8 .x0 .x31) (sz := 2) (by decide) (by decide) hsz (by decide)
    have hs2 := coreIoExec_cmv_clkRead (cid := 0)
      (c := { c0 with pc := 0x0fc2#32, regs := c0.regs.set .x11 16#32 }) (sh := sh1) k2 hnt hnp
      hd2 hwf2 hng2 hop2 (by decide) (by decide)
    rw [hsz2] at hs2
    obtain ⟨d3, hd3, hop3, hsz3, hwf3, hng3⟩ := decode_of_checkSubInstr3 hcmL1 (off := 4)
      (op := .ADD (fifoReg 1) .x0 .x11) (sz := 2) (by decide) (by decide) hsz (by decide)
    have hwr1 : (sh1.fifos.get 1).writable = true := by
      simp only [sh1, Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 1)]
      exact fifo_writable_lt8 _ (by omega)
    let r2 := (c0.regs.set .x11 16#32).set .x8 ((0#2 : BitVec 2) ++ k2)
    have hr2_11 : r2.get .x11 = 16#32 := by
      cases c0.regs
      rfl
    have hs3 := coreIoExec_cmv_fifoPush (cid := 0) (c := { c0 with pc := 0x0fc4#32, regs := r2 })
      (sh := sh1) k3 hnt hnp hd3 hwf3 hng3 hop3 (by decide) hwr1
    rw [hsz3, hr2_11] at hs3
    let sh3 := { sh1 with fifos := sh1.fifos.set 1 ((sh1.fifos.get 1).push 16#32) }
    have hcmL3 := bioCodeMatchesImage_of_imem_eq hcmL1 hsz (sh₂ := sh3) rfl
    obtain ⟨d4, hd4, hop4, hsz4, hwf4, hng4⟩ := decode_of_checkSubInstr3 hcmL3 (off := 6)
      (op := .ADDI .x10 .x0 (.int64 0)) (sz := 2) (by decide) (by decide) hsz (by decide)
    have hs4 := coreIoExec_addi (cid := 0) (c := { c0 with pc := 0x0fc6#32, regs := r2 })
      (sh := sh3) k4 hnt hnp hd4 hwf4 hng4 hop4 (by decide) (by decide)
    rw [hsz4] at hs4
    let r4 := r2.set .x10 0#32
    obtain ⟨d5, hd5, hop5, hsz5, hwf5, hng5⟩ := decode_of_checkSubInstr3 hcmL3 (off := 8)
      (op := .BEQ .x11 .x0 (.int64 44)) (sz := 4) (by decide) (by decide) hsz (by decide)
    have hs5 := coreIoExec_branch (cid := 0) (c := { c0 with pc := 0x0fc8#32, regs := r4 })
      (sh := sh3) false k5 hnt hnp hd5 hwf5 hng5 hop5 (by decide) (by decide)
    rw [hsz5] at hs5
    have hf0_3 : (sh3.fifos.get 0).entries = w0 :: w1 :: w2 :: w3 :: rest0 := by
      simp only [sh3, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 0)]
      exact fifo_pop_entries sh0 0 16#32 _ hf0
    have hf1_3 : (sh3.fifos.get 1).entries.length + 4 ≤ 8 := by
      simp only [sh3, sh1, vec4_get_set_eq, Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 1)]
      rw [fifo_push_len _ 16#32 (by omega)]
      omega
    obtain ⟨h4w, hcmW3⟩ := ovl3_relay_4words (cid := 0) (srcFid := 0) (dstFid := 1)
      (subr := ovl3LoaderSubr 0) (c := { c0 with pc := 0x0fcc#32, regs := r4 }) (sh := sh3)
      (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (rest := rest0)
      k6 k7 k8 k9 k10 k11 k12 k13 k14 k15 k16 k17 hnt hnp rfl
      (bioRegs_get_set_same _ .x10 (by decide) (by decide) _) hcmL3 hsz
      (by decide) ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
      ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ hf0_3 (by decide) hf1_3
    let shW3 := relayWordSh 0 0 1 3 w3 (relayWordSh 0 0 1 2 w2
      (relayWordSh 0 0 1 1 w1 (relayWordSh 0 0 1 0 w0 sh3)))
    have hshEq : shW3 = { sh0 with
        fifos := (sh0.fifos.set 0 { entries := rest0, lastRead := w3 }).set 1
          (pushFifoList (sh0.fifos.get 1) [16#32, w0, w1, w2, w3])
        imems := sh0.imems.set 0 (write4Words (sh0.imems.get 0) w0 w1 w2 w3) } := by
      rcases sh0 with ⟨⟨f0, f1, f2, f3⟩, gp, eb, fe, ⟨im0, im1, im2, im3⟩, ex, fl, iq⟩
      rcases f0 with ⟨es0, lr0⟩
      simp only [Vec4.get] at hf0
      subst hf0
      rfl
    let rW3 := r4.set .x12 w3
    obtain ⟨d18, hd18, hop18, hsz18, hwf18, hng18⟩ := decode_of_checkSubInstr3 hcmW3 (off := 36)
      (op := .ADDI .x10 .x10 (.int64 16)) (sz := 4) (by decide) (by decide) hsz (by decide)
    have hs18 := coreIoExec_addi (cid := 0) (c := { c0 with pc := 0x0fe4#32, regs := rW3 })
      (sh := shW3) k18 hnt hnp hd18 hwf18 hng18 hop18 (by decide) (by decide)
    rw [hsz18] at hs18
    let r18 := rW3.set .x10 16#32
    obtain ⟨d19, hd19, hop19, hsz19, hwf19, hng19⟩ := decode_of_checkSubInstr3 hcmW3 (off := 40)
      (op := .BNE .x10 .x11 (.int64 (-28))) (sz := 4) (by decide) (by decide) hsz (by decide)
    have hs19 := coreIoExec_branch (cid := 0) (c := { c0 with pc := 0x0fe8#32, regs := r18 })
      (sh := shW3) true k19 hnt hnp hd19 hwf19 hng19 hop19 (by decide) (by decide)
    rw [hsz19] at hs19
    obtain ⟨d20, hd20, hop20, hsz20, hwf20, hng20⟩ := decode_of_checkSubInstr3 hcmW3 (off := 44)
      (op := .ADD .x10 .x0 .x31) (sz := 2) (by decide) (by decide) hsz (by decide)
    have hs20 := coreIoExec_cmv_clkRead (cid := 0) (c := { c0 with pc := 0x0fec#32, regs := r18 })
      (sh := shW3) k20 hnt hnp hd20 hwf20 hng20 hop20 (by decide) (by decide)
    rw [hsz20] at hs20
    let r20 := r18.set .x10 ((0#2 : BitVec 2) ++ k20)
    obtain ⟨d21, hd21, hop21, hsz21, hwf21, hng21⟩ := decode_of_checkSubInstr3 hcmW3 (off := 46)
      (op := .SUB .x10 .x10 .x8) (sz := 2) (by decide) (by decide) hsz (by decide)
    have hs21 := coreIoExec_sub (cid := 0) (c := { c0 with pc := 0x0fee#32, regs := r20 })
      (sh := shW3) k21 hnt hnp hd21 hwf21 hng21 hop21 (by decide) (by decide) (by decide)
      (by decide)
    rw [hsz21] at hs21
    let r21 := r20.set .x10 (((0#2 : BitVec 2) ++ k20) - ((0#2 : BitVec 2) ++ k2))
    obtain ⟨d22, hd22, hop22, _, hwf22, hng22⟩ := decode_of_checkSubInstr3 hcmW3 (off := 48)
      (op := .JALR .x0 .x0 (.int64 0)) (sz := 4) (by decide) (by decide) hsz (by decide)
    have hs22 := coreIoExec_jalr_x0 (cid := 0) (c := { c0 with pc := 0x0ff0#32, regs := r21 })
      (sh := shW3) k22 hnt hnp hd22 hwf22 hng22 hop22 (by decide)
    dsimp only at hs0 hs1 hs2 hs3 hs4 hs5 hs18 hs19 hs20 hs21 hs22
    have h4_11 : r4.get .x11 = 16#32 :=
      (bioRegs_get_set_ne _ (by decide) _).trans
        ((bioRegs_get_set_ne _ (by decide) _).trans
          (bioRegs_get_set_same _ .x11 (by decide) (by decide) _))
    have h18get : rW3.get .x10 = 0#32 :=
      (bioRegs_get_set_ne _ (by decide) _).trans
        (bioRegs_get_set_same _ .x10 (by decide) (by decide) _)
    have h19get10 : r18.get .x10 = 16#32 := bioRegs_get_set_same _ .x10 (by decide) (by decide) _
    have h19get11 : r18.get .x11 = 16#32 :=
      (bioRegs_get_set_ne _ (by decide) _).trans ((bioRegs_get_set_ne _ (by decide) _).trans h4_11)
    have h21get10 : r20.get .x10 = (0#2 : BitVec 2) ++ k20 :=
      bioRegs_get_set_same _ .x10 (by decide) (by decide) _
    have h21get8 : r20.get .x8 = (0#2 : BitVec 2) ++ k2 :=
      (bioRegs_get_set_ne _ (by decide) _).trans ((bioRegs_get_set_ne _ (by decide) _).trans
        ((bioRegs_get_set_ne _ (by decide) _).trans ((bioRegs_get_set_ne _ (by decide) _).trans
          (bioRegs_get_set_same _ .x8 (by decide) (by decide) _))))
    have h22x0 : r21.get .x0 = 0#32 := rfl
    simp only [↓reduceIte] at hs0
    simp only [show ¬(Reg.x10 = Reg.x0) by decide, ↓reduceIte] at hs4 hs18
    rw [h4_11] at hs5
    rw [h18get] at hs18
    rw [h19get10, h19get11] at hs19
    rw [h21get10, h21get8] at hs21
    rw [h22x0] at hs22
    have hchain := (((((((((hs0.trans hs1).trans hs2).trans hs3).trans hs4).trans hs5).trans
      h4w).trans hs18).trans hs19).trans hs20).trans hs21 |>.trans hs22
    rw [hshEq] at hchain
    simp only [List.cons_append, List.nil_append,
      show (0#32 + BitVec.setWidth 32 (Int64.toBitVec 0) &&& ~~~1#32) = 0#32 by decide] at hchain
    exact ⟨{ c0 with pc := 0#32, regs := r21 }, hchain, rfl, hnt, hnp,
      bioRegs_get_set_same _ .x10 (by decide) (by decide) _⟩

/-- **Exact 21-Step Self-DMA Load Execution of `w5_ovl3_c1` (Core 1, FIFO 1 → FIFO 2):** -/
theorem w5_ovl3_c1_load_exec (c0 : BioCoreState) (sh0 : BioSharedState)
    (w0 w1 w2 w3 : BitVec 32) (rest1 : List (BitVec 32)) (clks : List (BitVec 30))
    (hclks : clks.length = 21) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0#32) (him : ImemMatchesImage (sh0.imems.get 1) w5_ovl3_c1)
    (hf1 : (sh0.fifos.get 1).entries = 16#32 :: w0 :: w1 :: w2 :: w3 :: rest1)
    (hf2 : (sh0.fifos.get 2).entries.length + 5 ≤ 8) :
    let sh' := { sh0 with
      fifos := (sh0.fifos.set 1 { entries := rest1, lastRead := w3 }).set 2
        (pushFifoList (sh0.fifos.get 2) [16#32, w0, w1, w2, w3])
      imems := sh0.imems.set 1 (write4Words (sh0.imems.get 1) w0 w1 w2 w3) }
    ∃ c' : BioCoreState,
      CoreIoExec 1 c0 sh0 clks c' sh'
        [.fifoPop 1 16#32, .fifoPush 2 16#32,
         .fifoPop 1 w0, .fifoPush 2 w0, .fifoPop 1 w1, .fifoPush 2 w1,
         .fifoPop 1 w2, .fifoPush 2 w2, .fifoPop 1 w3, .fifoPush 2 w3] ovl3C1LoadPcs ∧
      c'.pc = 0#32 ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.regs.get .x10 = 16#32 := by
  match clks, hclks with
  | [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18,
     k19, k20], _ =>
    have hcmFull := mldsa3Bio_codeMatchesImage (by decide : w5_ovl3_c1 ∈ allMlDsa3BioImages) him
    have hcmJ := bioCodeMatchesImage_of_subImageAt hcmFull (ovl3_subimages 1).1
    have hcmL := bioCodeMatchesImage_of_subImageAt hcmFull (ovl3_subimages 1).2
    have hsz : 0x0fc0 + (ovl3LoaderSubr 1).size ≤ 0x1000 := by decide
    obtain ⟨d0, hd0, hop0, _, hwf0, hng0⟩ := decode_of_checkSubInstr3 hcmJ (off := 0)
      (op := .JAL .x0 (.int64 0x0fc0)) (sz := 4) (by decide) (by decide) (by decide) (by decide)
    have hs0 := coreIoExec_jal (cid := 1) (c := c0) (sh := sh0) k0 hnt hnp (hpc ▸ hd0) hwf0 hng0
      hop0 (by decide)
    rw [hpc] at hs0
    obtain ⟨d1, hd1, hop1, hsz1, hwf1, hng1⟩ := decode_of_checkSubInstr3 hcmL (off := 0)
      (op := .ADD .x11 .x0 (fifoReg 1)) (sz := 2) (by decide) (by decide) hsz (by decide)
    have hs1 := coreIoExec_cmv_fifoPop (cid := 1) (c := { c0 with pc := 0x0fc0#32 }) (sh := sh0)
      (fid := 1) (rd := .x11) (v := 16#32) (rest := w0 :: w1 :: w2 :: w3 :: rest1) k1 hnt hnp
      hd1 hwf1 hng1 hop1 (by decide) (by decide) hf1
    rw [hsz1] at hs1
    let sh1 := { sh0 with fifos := sh0.fifos.set 1 (sh0.fifos.get 1).pop.2 }
    have hcmL1 := bioCodeMatchesImage_of_imem_eq hcmL hsz (sh₂ := sh1) rfl
    obtain ⟨d2, hd2, hop2, hsz2, hwf2, hng2⟩ := decode_of_checkSubInstr3 hcmL1 (off := 2)
      (op := .ADD (fifoReg 2) .x0 .x11) (sz := 2) (by decide) (by decide) hsz (by decide)
    have hwr2 : (sh1.fifos.get 2).writable = true := by
      simp only [sh1, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 2)]
      exact fifo_writable_lt8 _ (by omega)
    let r1 := c0.regs.set .x11 16#32
    have hr1_11 : r1.get .x11 = 16#32 := by
      cases c0.regs
      rfl
    have hs2 := coreIoExec_cmv_fifoPush (cid := 1) (c := { c0 with pc := 0x0fc2#32, regs := r1 })
      (sh := sh1) k2 hnt hnp hd2 hwf2 hng2 hop2 (by decide) hwr2
    rw [hsz2, hr1_11] at hs2
    let sh2 := { sh1 with fifos := sh1.fifos.set 2 ((sh1.fifos.get 2).push 16#32) }
    have hcmL2 := bioCodeMatchesImage_of_imem_eq hcmL1 hsz (sh₂ := sh2) rfl
    obtain ⟨d3, hd3, hop3, hsz3, hwf3, hng3⟩ := decode_of_checkSubInstr3 hcmL2 (off := 4)
      (op := .ADDI .x10 .x0 (.int64 0)) (sz := 2) (by decide) (by decide) hsz (by decide)
    have hs3 := coreIoExec_addi (cid := 1) (c := { c0 with pc := 0x0fc4#32, regs := r1 })
      (sh := sh2) k3 hnt hnp hd3 hwf3 hng3 hop3 (by decide) (by decide)
    rw [hsz3] at hs3
    let r3 := r1.set .x10 0#32
    obtain ⟨d4, hd4, hop4, hsz4, hwf4, hng4⟩ := decode_of_checkSubInstr3 hcmL2 (off := 6)
      (op := .ADDI .x0 .x0 (.int64 0)) (sz := 2) (by decide) (by decide) hsz (by decide)
    have hs4 := coreIoExec_addi (cid := 1) (c := { c0 with pc := 0x0fc6#32, regs := r3 })
      (sh := sh2) k4 hnt hnp hd4 hwf4 hng4 hop4 (by decide) (by decide)
    rw [hsz4] at hs4
    obtain ⟨d5, hd5, hop5, hsz5, hwf5, hng5⟩ := decode_of_checkSubInstr3 hcmL2 (off := 8)
      (op := .BEQ .x11 .x0 (.int64 40)) (sz := 4) (by decide) (by decide) hsz (by decide)
    have hs5 := coreIoExec_branch (cid := 1) (c := { c0 with pc := 0x0fc8#32, regs := r3 })
      (sh := sh2) false k5 hnt hnp hd5 hwf5 hng5 hop5 (by decide) (by decide)
    rw [hsz5] at hs5
    have hf1_2 : (sh2.fifos.get 1).entries = w0 :: w1 :: w2 :: w3 :: rest1 := by
      simp only [sh2, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 1)]
      exact fifo_pop_entries sh0 1 16#32 _ hf1
    have hf2_2 : (sh2.fifos.get 2).entries.length + 4 ≤ 8 := by
      simp only [sh2, sh1, vec4_get_set_eq, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 2)]
      rw [fifo_push_len _ 16#32 (by omega)]
      omega
    obtain ⟨h4w, hcmW3⟩ := ovl3_relay_4words (cid := 1) (srcFid := 1) (dstFid := 2)
      (subr := ovl3LoaderSubr 1) (c := { c0 with pc := 0x0fcc#32, regs := r3 }) (sh := sh2)
      (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (rest := rest1)
      k6 k7 k8 k9 k10 k11 k12 k13 k14 k15 k16 k17 hnt hnp rfl
      (bioRegs_get_set_same _ .x10 (by decide) (by decide) _) hcmL2 hsz
      (by decide) ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
      ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ hf1_2 (by decide) hf2_2
    let shW3 := relayWordSh 1 1 2 3 w3 (relayWordSh 1 1 2 2 w2
      (relayWordSh 1 1 2 1 w1 (relayWordSh 1 1 2 0 w0 sh2)))
    have hshEq : shW3 = { sh0 with
        fifos := (sh0.fifos.set 1 { entries := rest1, lastRead := w3 }).set 2
          (pushFifoList (sh0.fifos.get 2) [16#32, w0, w1, w2, w3])
        imems := sh0.imems.set 1 (write4Words (sh0.imems.get 1) w0 w1 w2 w3) } := by
      rcases sh0 with ⟨⟨f0, f1, f2, f3⟩, gp, eb, fe, ⟨im0, im1, im2, im3⟩, ex, fl, iq⟩
      rcases f1 with ⟨es1, lr1⟩
      simp only [Vec4.get] at hf1
      subst hf1
      rfl
    let rW3 := r3.set .x12 w3
    obtain ⟨d18, hd18, hop18, hsz18, hwf18, hng18⟩ := decode_of_checkSubInstr3 hcmW3 (off := 36)
      (op := .ADDI .x10 .x10 (.int64 16)) (sz := 4) (by decide) (by decide) hsz (by decide)
    have hs18 := coreIoExec_addi (cid := 1) (c := { c0 with pc := 0x0fe4#32, regs := rW3 })
      (sh := shW3) k18 hnt hnp hd18 hwf18 hng18 hop18 (by decide) (by decide)
    rw [hsz18] at hs18
    let r18 := rW3.set .x10 16#32
    obtain ⟨d19, hd19, hop19, hsz19, hwf19, hng19⟩ := decode_of_checkSubInstr3 hcmW3 (off := 40)
      (op := .BNE .x10 .x11 (.int64 (-28))) (sz := 4) (by decide) (by decide) hsz (by decide)
    have hs19 := coreIoExec_branch (cid := 1) (c := { c0 with pc := 0x0fe8#32, regs := r18 })
      (sh := shW3) true k19 hnt hnp hd19 hwf19 hng19 hop19 (by decide) (by decide)
    rw [hsz19] at hs19
    obtain ⟨d20, hd20, hop20, _, hwf20, hng20⟩ := decode_of_checkSubInstr3 hcmW3 (off := 44)
      (op := .JALR .x0 .x0 (.int64 0)) (sz := 4) (by decide) (by decide) hsz (by decide)
    have hs20 := coreIoExec_jalr_x0 (cid := 1) (c := { c0 with pc := 0x0fec#32, regs := r18 })
      (sh := shW3) k20 hnt hnp hd20 hwf20 hng20 hop20 (by decide)
    dsimp only at hs0 hs1 hs2 hs3 hs4 hs5 hs18 hs19 hs20
    have hr3_11 : r3.get .x11 = 16#32 :=
      (bioRegs_get_set_ne _ (by decide) _).trans
        (bioRegs_get_set_same _ .x11 (by decide) (by decide) _)
    have h18get : rW3.get .x10 = 0#32 :=
      (bioRegs_get_set_ne _ (by decide) _).trans
        (bioRegs_get_set_same _ .x10 (by decide) (by decide) _)
    have h19get10 : r18.get .x10 = 16#32 :=
      bioRegs_get_set_same _ .x10 (by decide) (by decide) _
    have h19get11 : r18.get .x11 = 16#32 :=
      (bioRegs_get_set_ne _ (by decide) _).trans
        ((bioRegs_get_set_ne _ (by decide) _).trans hr3_11)
    have h20x0 : r18.get .x0 = 0#32 := rfl
    simp only [↓reduceIte] at hs0 hs4
    simp only [show ¬(Reg.x10 = Reg.x0) by decide, ↓reduceIte] at hs3 hs18
    rw [hr3_11] at hs5
    rw [h18get] at hs18
    rw [h19get10, h19get11] at hs19
    rw [h20x0] at hs20
    have hchain := (((((((hs0.trans hs1).trans hs2).trans hs3).trans hs4).trans hs5).trans
      h4w).trans hs18).trans hs19 |>.trans hs20
    rw [hshEq] at hchain
    simp only [List.cons_append, List.nil_append,
      show (0#32 + BitVec.setWidth 32 (Int64.toBitVec 0) &&& ~~~1#32) = 0#32 by decide] at hchain
    exact ⟨{ c0 with pc := 0#32, regs := r18 }, hchain, rfl, hnt, hnp, h19get10⟩

private def c2WordSh (widx : Nat) (w : BitVec 32) (sh : BioSharedState) : BioSharedState :=
  let sh1 := { sh with fifos := sh.fifos.set 2 (sh.fifos.get 2).pop.2 }
  { sh1 with imems := sh1.imems.set 2 ((sh1.imems.get 2).writeWord (BitVec.ofNat 10 widx) w) }

private theorem ovl3_c2_word_exec {c : BioCoreState} {sh : BioSharedState}
    {off widx : Nat} {w : BitVec 32} {rest : List (BitVec 32)}
    (k0 k1 : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0fc0#32 + BitVec.ofNat 32 off) (hx10 : c.regs.get .x10 = 0#32)
    (hcm : bioCodeMatchesImage 2 sh (ovl3LoaderSubr 2) 0x0fc0#32)
    (hoff : off + 6 ≤ (ovl3LoaderSubr 2).size) (hev : off % 2 = 0)
    (hpop : checkSubInstr3 (ovl3LoaderSubr 2) off (.ADD .x12 .x0 (fifoReg 2)) 2 = true)
    (hsw : checkSubInstr3 (ovl3LoaderSubr 2) (off + 2)
      (.SW .x12 ⟨.x10, Int64.ofNat (4 * widx)⟩) 2 = true)
    (hw4 : widx < 4) (hsrc : (sh.fifos.get 2).entries = w :: rest) :
    CoreIoExec 2 c sh [k0, k1]
      { c with pc := 0x0fc0#32 + BitVec.ofNat 32 (off + 4), regs := c.regs.set .x12 w }
      (c2WordSh widx w sh) [.fifoPop 2 w]
      [0x0fc0#32 + BitVec.ofNat 32 off, 0x0fc0#32 + BitVec.ofNat 32 (off + 2)] ∧
    bioCodeMatchesImage 2 (c2WordSh widx w sh) (ovl3LoaderSubr 2) 0x0fc0#32 := by
  let sh1 := { sh with fifos := sh.fifos.set 2 (sh.fifos.get 2).pop.2 }
  have hsz : 0x0fc0 + (ovl3LoaderSubr 2).size ≤ 0x1000 := by decide
  have h4032 : (0x0fc0#32 : BitVec 32).toNat = 4032 := by decide
  have hev0 : ((0x0fc0#32 : BitVec 32).toNat + off) % 2 = 0 := by omega
  obtain ⟨d0, hd0, hop0, hsz0, hwf0, hng0⟩ :=
    decode_of_checkSubInstr3 hcm hev0 (by omega) hsz hpop
  have hs0 := coreIoExec_cmv_fifoPop (cid := 2) (c := c) (sh := sh)
    (fid := 2) (rd := .x12) (v := w) (rest := rest) k0 hnt hnp (hpc ▸ hd0)
    hwf0 hng0 hop0 (by decide) (by decide) hsrc
  have hcm1 := bioCodeMatchesImage_of_imem_eq hcm hsz (sh₂ := sh1) rfl
  obtain ⟨d1, hd1, hop1, hsz1, hwf1, hng1⟩ :=
    decode_of_checkSubInstr3 hcm1 (by omega) (by omega) hsz hsw
  have hget12 : (c.regs.set .x12 w).get .x12 = w :=
    bioRegs_get_set_same _ .x12 (by decide) (by decide) w
  have hget10 : (c.regs.set .x12 w).get .x10 = 0#32 :=
    (bioRegs_get_set_ne _ (by decide) w).trans hx10
  have haddr : ((c.regs.set .x12 w).get .x10 + (Int64.ofNat (4 * widx)).toBitVec.setWidth 32) =
      BitVec.ofNat 32 (4 * widx) := by
    rw [hget10, BitVec.zero_add]
    match widx, hw4 with | 0, _ | 1, _ | 2, _ | 3, _ => decide
  have hs1 := coreIoExec_sw_local (cid := 2)
    (c := { c with pc := 0x0fc0#32 + BitVec.ofNat 32 (off + 2), regs := c.regs.set .x12 w })
    (sh := sh1) k1 hnt hnp hd1 hwf1 hng1 hop1 (by decide) (by decide) (by
      rw [haddr]
      match widx, hw4 with | 0, _ | 1, _ | 2, _ | 3, _ => decide)
  have hcm2 := bioCodeMatchesImage_writeWord_disjoint (widx := widx) hcm1 (by omega) hsz
    (.inl (by omega)) w
  have hlt64 : off < 64 := by omega
  have hpc1 : ((0x0fc0#32 + BitVec.ofNat 32 off) &&& ~~~1#32) + BitVec.ofNat 32 2 &&& ~~~1#32 =
      0x0fc0#32 + BitVec.ofNat 32 (off + 2) := by wnf_omega
  have hpc2 : ((0x0fc0#32 + BitVec.ofNat 32 (off + 2)) &&& ~~~1#32) + BitVec.ofNat 32 2 &&&
      ~~~1#32 = 0x0fc0#32 + BitVec.ofNat 32 (off + 4) := by wnf_omega
  dsimp only at hs0 hs1
  rw [hpc, hsz0, hpc1] at hs0
  rw [haddr, hget12, hsz1, hpc2, show (BitVec.ofNat 32 (4 * widx)).toNat / 4 = widx by
    match widx, hw4 with | 0, _ | 1, _ | 2, _ | 3, _ => decide] at hs1
  exact ⟨hs0.trans hs1, hcm2⟩

/-- **Exact 15-Step Self-DMA Load Execution of `w5_ovl3_c2` (Core 2, FIFO 2 consumer):** -/
theorem w5_ovl3_c2_load_exec (c0 : BioCoreState) (sh0 : BioSharedState)
    (w0 w1 w2 w3 : BitVec 32) (rest2 : List (BitVec 32)) (clks : List (BitVec 30))
    (hclks : clks.length = 15)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hpc : c0.pc = 0#32)
    (him : ImemMatchesImage (sh0.imems.get 2) w5_ovl3_c2)
    (hf2 : (sh0.fifos.get 2).entries = 16#32 :: w0 :: w1 :: w2 :: w3 :: rest2) :
    let f2' : BioFifo := { entries := rest2, lastRead := w3 }
    let sh' := { sh0 with
      fifos := sh0.fifos.set 2 f2'
      imems := sh0.imems.set 2 (write4Words (sh0.imems.get 2) w0 w1 w2 w3) }
    ∃ c' : BioCoreState,
      CoreIoExec 2 c0 sh0 clks c' sh'
        [.fifoPop 2 16#32, .fifoPop 2 w0, .fifoPop 2 w1, .fifoPop 2 w2, .fifoPop 2 w3]
        ovl3C2LoadPcs ∧
      c'.pc = 0#32 ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.regs.get .x10 = 16#32 := by
  match clks, hclks with
  | [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14], _ =>
    have hcmFull := mldsa3Bio_codeMatchesImage (by decide : w5_ovl3_c2 ∈ allMlDsa3BioImages) him
    have hcmJ := bioCodeMatchesImage_of_subImageAt hcmFull (ovl3_subimages 2).1
    have hcmL := bioCodeMatchesImage_of_subImageAt hcmFull (ovl3_subimages 2).2
    have hsz : 0x0fc0 + (ovl3LoaderSubr 2).size ≤ 0x1000 := by decide
    obtain ⟨d0, hd0, hop0, _, hwf0, hng0⟩ := decode_of_checkSubInstr3 hcmJ (off := 0)
      (op := .JAL .x0 (.int64 0x0fc0)) (sz := 4) (by decide) (by decide) (by decide) (by decide)
    have hs0 := coreIoExec_jal (cid := 2) (c := c0) (sh := sh0) k0 hnt hnp (hpc ▸ hd0) hwf0 hng0
      hop0 (by decide)
    rw [hpc] at hs0
    obtain ⟨d1, hd1, hop1, hsz1, hwf1, hng1⟩ := decode_of_checkSubInstr3 hcmL (off := 0)
      (op := .ADD .x11 .x0 (fifoReg 2)) (sz := 2) (by decide) (by decide) hsz (by decide)
    have hs1 := coreIoExec_cmv_fifoPop (cid := 2) (c := { c0 with pc := 0x0fc0#32 }) (sh := sh0)
      (fid := 2) (rd := .x11) (v := 16#32) (rest := w0 :: w1 :: w2 :: w3 :: rest2) k1 hnt hnp
      hd1 hwf1 hng1 hop1 (by decide) (by decide) hf2
    rw [hsz1] at hs1
    let sh1 := { sh0 with fifos := sh0.fifos.set 2 (sh0.fifos.get 2).pop.2 }
    have hcmL1 := bioCodeMatchesImage_of_imem_eq hcmL hsz (sh₂ := sh1) rfl
    let r1 := c0.regs.set .x11 16#32
    obtain ⟨d2, hd2, hop2, hsz2, hwf2, hng2⟩ := decode_of_checkSubInstr3 hcmL1 (off := 2)
      (op := .ADDI .x10 .x0 (.int64 0)) (sz := 2) (by decide) (by decide) hsz (by decide)
    have hs2 := coreIoExec_addi (cid := 2) (c := { c0 with pc := 0x0fc2#32, regs := r1 })
      (sh := sh1) k2 hnt hnp hd2 hwf2 hng2 hop2 (by decide) (by decide)
    rw [hsz2] at hs2
    let r2 := r1.set .x10 0#32
    obtain ⟨d3, hd3, hop3, hsz3, hwf3, hng3⟩ := decode_of_checkSubInstr3 hcmL1 (off := 4)
      (op := .BEQ .x11 .x0 (.int64 32)) (sz := 4) (by decide) (by decide) hsz (by decide)
    have hs3 := coreIoExec_branch (cid := 2) (c := { c0 with pc := 0x0fc4#32, regs := r2 })
      (sh := sh1) false k3 hnt hnp hd3 hwf3 hng3 hop3 (by decide) (by decide)
    rw [hsz3] at hs3
    have hf2_1 : (sh1.fifos.get 2).entries = w0 :: w1 :: w2 :: w3 :: rest2 :=
      fifo_pop_entries sh0 2 16#32 _ hf2
    obtain ⟨hw0, hcmW0⟩ := ovl3_c2_word_exec (c := { c0 with pc := 0x0fc8#32, regs := r2 })
      (sh := sh1) (off := 8) (widx := 0) (w := w0) (rest := w1 :: w2 :: w3 :: rest2) k4 k5
      hnt hnp rfl (bioRegs_get_set_same _ .x10 (by decide) (by decide) _) hcmL1 (by decide)
      (by decide) (by decide) (by decide) (by decide) hf2_1
    let shW0 := c2WordSh 0 w0 sh1
    have hf2_W0 : (shW0.fifos.get 2).entries = w1 :: w2 :: w3 :: rest2 :=
      fifo_pop_entries sh1 2 w0 _ hf2_1
    have hx10w : ∀ v, (r2.set .x12 v).get .x10 = 0#32 := fun v =>
      (bioRegs_get_set_ne _ (by decide) v).trans
        (bioRegs_get_set_same _ .x10 (by decide) (by decide) _)
    obtain ⟨hw1, hcmW1⟩ := ovl3_c2_word_exec
      (c := { c0 with pc := 0x0fcc#32, regs := r2.set .x12 w0 }) (sh := shW0) (off := 12)
      (widx := 1) (w := w1) (rest := w2 :: w3 :: rest2) k6 k7 hnt hnp rfl (hx10w w0) hcmW0
      (by decide) (by decide) (by decide) (by decide) (by decide) hf2_W0
    rw [bioRegs_set_same] at hw1
    let shW1 := c2WordSh 1 w1 shW0
    have hf2_W1 : (shW1.fifos.get 2).entries = w2 :: w3 :: rest2 :=
      fifo_pop_entries shW0 2 w1 _ hf2_W0
    obtain ⟨hw2, hcmW2⟩ := ovl3_c2_word_exec
      (c := { c0 with pc := 0x0fd0#32, regs := r2.set .x12 w1 }) (sh := shW1) (off := 16)
      (widx := 2) (w := w2) (rest := w3 :: rest2) k8 k9 hnt hnp rfl (hx10w w1) hcmW1
      (by decide) (by decide) (by decide) (by decide) (by decide) hf2_W1
    rw [bioRegs_set_same] at hw2
    let shW2 := c2WordSh 2 w2 shW1
    have hf2_W2 : (shW2.fifos.get 2).entries = w3 :: rest2 :=
      fifo_pop_entries shW1 2 w2 _ hf2_W1
    obtain ⟨hw3, hcmW3⟩ := ovl3_c2_word_exec
      (c := { c0 with pc := 0x0fd4#32, regs := r2.set .x12 w2 }) (sh := shW2) (off := 20)
      (widx := 3) (w := w3) (rest := rest2) k10 k11 hnt hnp rfl (hx10w w2) hcmW2
      (by decide) (by decide) (by decide) (by decide) (by decide) hf2_W2
    rw [bioRegs_set_same] at hw3
    let shW3 := c2WordSh 3 w3 shW2
    have hshEq : shW3 = { sh0 with
        fifos := sh0.fifos.set 2 { entries := rest2, lastRead := w3 }
        imems := sh0.imems.set 2 (write4Words (sh0.imems.get 2) w0 w1 w2 w3) } := by
      rcases sh0 with ⟨⟨f0, f1, f2, f3⟩, gp, eb, fe, ⟨im0, im1, im2, im3⟩, ex, fl, iq⟩
      rcases f2 with ⟨es2, lr2⟩
      simp only [Vec4.get] at hf2
      subst hf2
      rfl
    let rW3 := r2.set .x12 w3
    obtain ⟨d12, hd12, hop12, hsz12, hwf12, hng12⟩ := decode_of_checkSubInstr3 hcmW3 (off := 24)
      (op := .ADDI .x10 .x10 (.int64 16)) (sz := 4) (by decide) (by decide) hsz (by decide)
    have hs12 := coreIoExec_addi (cid := 2) (c := { c0 with pc := 0x0fd8#32, regs := rW3 })
      (sh := shW3) k12 hnt hnp hd12 hwf12 hng12 hop12 (by decide) (by decide)
    rw [hsz12] at hs12
    let r12 := rW3.set .x10 16#32
    obtain ⟨d13, hd13, hop13, hsz13, hwf13, hng13⟩ := decode_of_checkSubInstr3 hcmW3 (off := 28)
      (op := .BNE .x10 .x11 (.int64 (-20))) (sz := 4) (by decide) (by decide) hsz (by decide)
    have hs13 := coreIoExec_branch (cid := 2) (c := { c0 with pc := 0x0fdc#32, regs := r12 })
      (sh := shW3) true k13 hnt hnp hd13 hwf13 hng13 hop13 (by decide) (by decide)
    rw [hsz13] at hs13
    obtain ⟨d14, hd14, hop14, _, hwf14, hng14⟩ := decode_of_checkSubInstr3 hcmW3 (off := 32)
      (op := .JALR .x0 .x0 (.int64 0)) (sz := 4) (by decide) (by decide) hsz (by decide)
    have hs14 := coreIoExec_jalr_x0 (cid := 2) (c := { c0 with pc := 0x0fe0#32, regs := r12 })
      (sh := shW3) k14 hnt hnp hd14 hwf14 hng14 hop14 (by decide)
    dsimp only at hs0 hs1 hs2 hs3 hs12 hs13 hs14
    have hr2_11 : r2.get .x11 = 16#32 :=
      (bioRegs_get_set_ne _ (by decide) _).trans
        (bioRegs_get_set_same _ .x11 (by decide) (by decide) _)
    have h12get : rW3.get .x10 = 0#32 :=
      (bioRegs_get_set_ne _ (by decide) _).trans
        (bioRegs_get_set_same _ .x10 (by decide) (by decide) _)
    have h13get10 : r12.get .x10 = 16#32 :=
      bioRegs_get_set_same _ .x10 (by decide) (by decide) _
    have h13get11 : r12.get .x11 = 16#32 :=
      (bioRegs_get_set_ne _ (by decide) _).trans
        ((bioRegs_get_set_ne _ (by decide) _).trans hr2_11)
    have h14x0 : r12.get .x0 = 0#32 := rfl
    simp only [↓reduceIte] at hs0
    simp only [show ¬(Reg.x10 = Reg.x0) by decide, ↓reduceIte] at hs2 hs12
    rw [hr2_11] at hs3
    rw [h12get] at hs12
    rw [h13get10, h13get11] at hs13
    rw [h14x0] at hs14
    have hchain := ((((((((hs0.trans hs1).trans hs2).trans hs3).trans hw0).trans hw1).trans
      hw2).trans hw3).trans hs12).trans hs13 |>.trans hs14
    rw [hshEq] at hchain
    simp only [List.cons_append, List.nil_append,
      show (0#32 + BitVec.setWidth 32 (Int64.toBitVec 0) &&& ~~~1#32) = 0#32 by decide] at hchain
    exact ⟨{ c0 with pc := 0#32, regs := r12 }, hchain, rfl, hnt, hnp, h13get10⟩

private theorem clks_split_tail4 {n : Nat} {clks : List (BitVec 30)} (h : clks.length = n + 4) :
    clks = clks.take n ++ [clks.getD n 0#30, clks.getD (n + 1) 0#30,
      clks.getD (n + 2) 0#30, clks.getD (n + 3) 0#30] := by
  have h1 := List.take_append_drop n clks
  match hd : clks.drop n, (by simp [h] : (clks.drop n).length = 4) with
  | [a, b, c, d], _ =>
    have hget : ∀ k, k < 4 → clks.getD (n + k) 0#30 = ([a, b, c, d]).getD k 0#30 := fun k hk => by
      rw [List.getD_eq_getElem?_getD, ← h1, List.getElem?_append_right (by simp [h]),
        show (clks.take n).length = n by simp [h], show n + k - n = k by omega, hd,
        ← List.getD_eq_getElem?_getD]
    rw [show clks.getD n 0#30 = a from by simpa using hget 0 (by decide),
      show clks.getD (n + 1) 0#30 = b from hget 1 (by decide),
      show clks.getD (n + 2) 0#30 = c from hget 2 (by decide),
      show clks.getD (n + 3) 0#30 = d from hget 3 (by decide), ← hd, h1]

private theorem ovl3_append_probe {cid : CoreId} {c0 cMid : BioCoreState}
    {sh0 shMid : BioSharedState} {n : Nat} {clks : List (BitVec 30)} {ops : List BioIoOp}
    {pcs : List (BitVec 32)} {x10v : BitVec 32} (hclks : clks.length = n + 4)
    (hLoad : CoreIoExec cid c0 sh0 (clks.take n) cMid shMid ops pcs) (hpcM : cMid.pc = 0#32)
    (hntM : cMid.trapped = false) (hnpM : cMid.pendingWb = none) (hx10M : cMid.regs.get .x10 = x10v)
    (himM : ImemMatchesImage (shMid.imems.get cid) w5_ovl3_probe) :
    let sh' := { shMid with
      imems := shMid.imems.set cid ((shMid.imems.get cid).writeWord 512#10 x10v) }
    ∃ c' : BioCoreState,
      CoreIoExec cid c0 sh0 clks c' sh' ops (pcs ++ ovl3ProbePcs) ∧
      c'.pc = 0x000c#32 ∧ c'.trapped = true ∧
      ImemMatchesImage (sh'.imems.get cid) w5_ovl3_probe := by
  obtain ⟨hProbe, himF⟩ := w5_ovl3_probe_exec cid cMid shMid
    (clks.getD n 0#30) (clks.getD (n + 1) 0#30) (clks.getD (n + 2) 0#30) (clks.getD (n + 3) 0#30)
    hntM hnpM hpcM himM
  rw [hx10M] at hProbe himF
  have hfull := hLoad.trans hProbe
  rw [← clks_split_tail4 (n := n) hclks, List.append_nil] at hfull
  exact ⟨_, hfull, rfl, rfl, himF⟩

/-- **Complete 27-Step Self-DMA + Dynamic `w5_ovl3_probe` Execution on Core 0:** -/
theorem w5_ovl3_c0_probe_exec (c0 : BioCoreState) (sh0 : BioSharedState)
    (rest0 : List (BitVec 32)) (clks : List (BitVec 30)) (hclks : clks.length = 27)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hpc : c0.pc = 0#32)
    (him : ImemMatchesImage (sh0.imems.get 0) w5_ovl3_c0)
    (hf0 : (sh0.fifos.get 0).entries = ovl3ProbePacket ++ rest0)
    (hf1 : (sh0.fifos.get 1).entries.length + 5 ≤ 8) :
    let clkStart := (0#2 : BitVec 2) ++ clks.getD 2 0#30
    let clkEnd := (0#2 : BitVec 2) ++ clks.getD 20 0#30
    let im1 := write4Words (sh0.imems.get 0) 0x000015b7#32 0x80058593#32 0x00a5a023#32 0#32
    let sh' := { sh0 with
      fifos := (sh0.fifos.set 0 { entries := rest0, lastRead := 0#32 }).set 1
        (pushFifoList (sh0.fifos.get 1) ovl3ProbePacket)
      imems := sh0.imems.set 0 (im1.writeWord 512#10 (clkEnd - clkStart)) }
    ∃ c' : BioCoreState,
      CoreIoExec 0 c0 sh0 clks c' sh'
        [.fifoPop 0 16#32, .clkRead clkStart, .fifoPush 1 16#32, .fifoPop 0 0x000015b7#32,
         .fifoPush 1 0x000015b7#32, .fifoPop 0 0x80058593#32, .fifoPush 1 0x80058593#32,
         .fifoPop 0 0x00a5a023#32, .fifoPush 1 0x00a5a023#32, .fifoPop 0 0#32, .fifoPush 1 0#32,
         .clkRead clkEnd] (ovl3C0LoadPcs ++ ovl3ProbePcs) ∧
      c'.pc = 0x000c#32 ∧ c'.trapped = true ∧
      ImemMatchesImage (sh'.imems.get 0) w5_ovl3_probe := by
  have hg2 : (clks.take 23).getD 2 0#30 = clks.getD 2 0#30 := by simp [List.getD_eq_getElem?_getD]
  have hg20 : (clks.take 23).getD 20 0#30 = clks.getD 20 0#30 := by
    simp [List.getD_eq_getElem?_getD]
  obtain ⟨cMid, hLoad, hpcM, hntM, hnpM, hx10M⟩ :=
    w5_ovl3_c0_load_exec c0 sh0 0x000015b7#32 0x80058593#32 0x00a5a023#32 0#32 rest0
      (clks.take 23) (by simp [hclks]) hnt hnp hpc him hf0 hf1
  rw [hg2, hg20] at hLoad hx10M
  obtain ⟨c', hfull, hpc', htr', him'⟩ := ovl3_append_probe (n := 23) hclks hLoad hpcM hntM hnpM
    hx10M (by simpa only [vec4_get_set_eq] using imemMatchesImage_write4Words_probe _)
  simp only [vec4_get_set_eq] at hfull him'
  exact ⟨c', hfull, hpc', htr', him'⟩

/-- **Complete 25-Step Self-DMA + Dynamic `w5_ovl3_probe` Execution on Core 1:** -/
theorem w5_ovl3_c1_probe_exec (c0 : BioCoreState) (sh0 : BioSharedState)
    (rest1 : List (BitVec 32)) (clks : List (BitVec 30)) (hclks : clks.length = 25)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hpc : c0.pc = 0#32)
    (him : ImemMatchesImage (sh0.imems.get 1) w5_ovl3_c1)
    (hf1 : (sh0.fifos.get 1).entries = ovl3ProbePacket ++ rest1)
    (hf2 : (sh0.fifos.get 2).entries.length + 5 ≤ 8) :
    let im1 := write4Words (sh0.imems.get 1) 0x000015b7#32 0x80058593#32 0x00a5a023#32 0#32
    let sh' := { sh0 with
      fifos := (sh0.fifos.set 1 { entries := rest1, lastRead := 0#32 }).set 2
        (pushFifoList (sh0.fifos.get 2) ovl3ProbePacket)
      imems := sh0.imems.set 1 (im1.writeWord 512#10 16#32) }
    ∃ c' : BioCoreState,
      CoreIoExec 1 c0 sh0 clks c' sh'
        [.fifoPop 1 16#32, .fifoPush 2 16#32, .fifoPop 1 0x000015b7#32, .fifoPush 2 0x000015b7#32,
         .fifoPop 1 0x80058593#32, .fifoPush 2 0x80058593#32, .fifoPop 1 0x00a5a023#32,
         .fifoPush 2 0x00a5a023#32, .fifoPop 1 0#32, .fifoPush 2 0#32]
        (ovl3C1LoadPcs ++ ovl3ProbePcs) ∧
      c'.pc = 0x000c#32 ∧ c'.trapped = true ∧
      ImemMatchesImage (sh'.imems.get 1) w5_ovl3_probe := by
  obtain ⟨cMid, hLoad, hpcM, hntM, hnpM, hx10M⟩ :=
    w5_ovl3_c1_load_exec c0 sh0 0x000015b7#32 0x80058593#32 0x00a5a023#32 0#32 rest1
      (clks.take 21) (by simp [hclks]) hnt hnp hpc him hf1 hf2
  obtain ⟨c', hfull, hpc', htr', him'⟩ := ovl3_append_probe (n := 21) hclks hLoad hpcM hntM hnpM
    hx10M (by simpa only [vec4_get_set_eq] using imemMatchesImage_write4Words_probe _)
  simp only [vec4_get_set_eq] at hfull him'
  exact ⟨c', hfull, hpc', htr', him'⟩

/-- **Complete 19-Step Self-DMA + Dynamic `w5_ovl3_probe` Execution on Core 2:** -/
theorem w5_ovl3_c2_probe_exec (c0 : BioCoreState) (sh0 : BioSharedState)
    (rest2 : List (BitVec 32)) (clks : List (BitVec 30)) (hclks : clks.length = 19)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hpc : c0.pc = 0#32)
    (him : ImemMatchesImage (sh0.imems.get 2) w5_ovl3_c2)
    (hf2 : (sh0.fifos.get 2).entries = ovl3ProbePacket ++ rest2) :
    let im2 := write4Words (sh0.imems.get 2) 0x000015b7#32 0x80058593#32 0x00a5a023#32 0#32
    let sh' := { sh0 with
      fifos := sh0.fifos.set 2 { entries := rest2, lastRead := 0#32 }
      imems := sh0.imems.set 2 (im2.writeWord 512#10 16#32) }
    ∃ c' : BioCoreState,
      CoreIoExec 2 c0 sh0 clks c' sh'
        [.fifoPop 2 16#32, .fifoPop 2 0x000015b7#32, .fifoPop 2 0x80058593#32,
         .fifoPop 2 0x00a5a023#32, .fifoPop 2 0#32] (ovl3C2LoadPcs ++ ovl3ProbePcs) ∧
      c'.pc = 0x000c#32 ∧ c'.trapped = true ∧
      ImemMatchesImage (sh'.imems.get 2) w5_ovl3_probe := by
  obtain ⟨cMid, hLoad, hpcM, hntM, hnpM, hx10M⟩ :=
    w5_ovl3_c2_load_exec c0 sh0 0x000015b7#32 0x80058593#32 0x00a5a023#32 0#32 rest2
      (clks.take 15) (by simp [hclks]) hnt hnp hpc him hf2
  obtain ⟨c', hfull, hpc', htr', him'⟩ := ovl3_append_probe (n := 15) hclks hLoad hpcM hntM hnpM
    hx10M (by simpa only [vec4_get_set_eq] using imemMatchesImage_write4Words_probe _)
  simp only [vec4_get_set_eq] at hfull him'
  exact ⟨c', hfull, hpc', htr', him'⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio
