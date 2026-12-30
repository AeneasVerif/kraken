/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core1Dbl
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core1Wnaf

/-!
# Core 1 Phase-1 Helpers & Command Bodies (`P256.Verify4Bio.Core1Phase1`)

Exact `CoreIoExec 1` verification of every Phase-1 command body and epilogue in
`p256_verify_mega_c1.S`:
1. `.Lc1_done` (`0x798..0x7a0`) and `.Lc1_sh_end` (`0x792..0x7a0`).
2. `.Lc1_tail_lp` (`0x776..0x792`) draining `curPos` doublings to bit 0.
3. `.Lc1_dbl_until` (`0x6bc..0x6fe`) doubling `curPos` down to `tgtBit`.
4. `.Lc1_do_load` (`0x6da..0x652`) loading initial point `x2` into `accX` and pushing to F0.
5. `.Lc1_do_madd` (`0x6fe..0x652`) executing waves 1..6 + status dispatch (`cont`/`dbl`/`inf`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_length readWords_append readWords_getElem imemAgreeOutside
   readWords_eq_of_agreeOutside)
open Kraken.RISCV

@[expose] public section

/-! ## 1. Data Bundles, Pure Communication Specs & Frame Invariants -/

structure C1DblData where
  w1aHi : L32
  w1b : L32
  z2 : L32
  xPlusZ2 : L32
  y1 : L32
  w3Res : L32
  x3 : L32
  y0 : L32
  x3New : L32

def C1DblData.valid (d : C1DblData) : Prop :=
  d.w1aHi.length = 5 ∧ d.w1b.length = 8 ∧
  d.z2.length = 8 ∧ words32Nat d.z2 < p256 ∧
  d.xPlusZ2.length = 8 ∧ d.y1.length = 8 ∧
  d.w3Res.length = 8 ∧ words32Nat d.w3Res < p256 ∧
  d.x3.length = 8 ∧ words32Nat d.x3 < p256 ∧
  d.y0.length = 8 ∧ words32Nat d.y0 < p256 ∧
  d.x3New.length = 8 ∧ words32Nat d.x3New < p256

noncomputable def c1DblStepComm (accX : L32) (d : C1DblData) : List BioIoOp :=
  [.fifoPush 0 1#32] ++ c1WaitComm ++
  c1DblBodyComm accX d.w1aHi d.w1b d.z2 d.xPlusZ2 d.y1 d.w3Res d.x3 d.y0 d.x3New

noncomputable def c1DblSeqComm (accX : L32) : List C1DblData → List BioIoOp × L32
  | [] => ([], accX)
  | d :: ds =>
    let (rest, accEnd) := c1DblSeqComm d.x3New ds
    (c1DblStepComm accX d ++ rest, accEnd)

inductive C1MaddResp where
  | cont (w4aHi w4b w5aHi w5b w5F3 w6aHi w6b w6F3 x3New : L32)
  | dbl (d : C1DblData)
  | inf

def C1MaddResp.valid : C1MaddResp → Prop
  | .cont w4aHi w4b w5aHi w5b w5F3 w6aHi w6b w6F3 x3New =>
    w4aHi.length = 5 ∧ w4b.length = 8 ∧
    w5aHi.length = 5 ∧ w5b.length = 8 ∧ w5F3.length = 8 ∧
    w6aHi.length = 5 ∧ w6b.length = 8 ∧ w6F3.length = 8 ∧
    x3New.length = 8 ∧ words32Nat x3New < p256
  | .dbl d => d.valid
  | .inf => True

structure C1MaddData where
  w1aHi : L32
  w1b : L32
  z1z1 : L32
  w3aHi : L32
  w3b : L32
  resp : C1MaddResp

def C1MaddData.valid (m : C1MaddData) : Prop :=
  m.w1aHi.length = 5 ∧ m.w1b.length = 8 ∧ m.z1z1.length = 8 ∧
  m.w3aHi.length = 5 ∧ m.w3b.length = 8 ∧ m.resp.valid

noncomputable def c1MaddRespSpec (accX : L32) : C1MaddResp → List BioIoOp × L32 × Bool
  | .cont w4aHi w4b w5aHi w5b w5F3 w6aHi w6b w6F3 x3New =>
    let ops :=
      [.fifoPop 0 0#32] ++
      c1SlaveMulComm w4aHi w4b ++ c1WaitComm ++
      c1SlaveMulComm w5aHi w5b ++
      w5F3.map (.fifoPop 3) ++ w5F3.map (.fifoPush 0) ++ c1WaitComm ++
      c1SlaveMulComm w6aHi w6b ++
      w6F3.map (.fifoPop 3) ++ w6F3.map (.fifoPush 0) ++
      c1WaitPopAckComm x3New
    (ops, x3New, false)
  | .dbl d =>
    let ops :=
      [.fifoPop 0 1#32] ++
      c1DblBodyComm accX d.w1aHi d.w1b d.z2 d.xPlusZ2 d.y1 d.w3Res d.x3 d.y0 d.x3New
    (ops, d.x3New, false)
  | .inf =>
    ([.fifoPop 0 2#32, .evSet 0x80#24], accX, true)

noncomputable def c1MaddBodySpec (entry : W32) (x2 accX : L32) (m : C1MaddData) :
    List BioIoOp × L32 × Bool :=
  let cmd : W32 := ((entry &&& 0x3f#32) <<< 2) ||| 2#32
  let pre :=
    [.fifoPush 0 cmd] ++ c1WaitComm ++
    c1SlaveMulComm m.w1aHi m.w1b ++
    c1WaitPopAckComm m.z1z1 ++
    (x2.take 3).map (.fifoPush 0) ++
    (slaveProdWords (x2.drop 3) m.z1z1).map (.fifoPush 0) ++
    c1WaitComm ++ c1SlaveMulComm m.w3aHi m.w3b ++ c1WaitComm
  let (tail, acc1, isInf1) := c1MaddRespSpec accX m.resp
  (pre ++ tail, acc1, isInf1)

noncomputable def c1LoadBodyComm (entry : W32) (x2 : L32) : List BioIoOp :=
  let cmd : W32 := ((entry &&& 0x3f#32) <<< 2) ||| 3#32
  [.fifoPush 0 cmd] ++ x2.map (.fifoPush 0)

noncomputable def c1XTableWord (tblXQ : Fin 4 → L32) (idx : Nat) (hidx : idx < 20) : L32 :=
  if h : idx < 16 then tblXGWords ⟨idx, h⟩ else tblXQ ⟨idx - 16, by lia⟩

/-- Preserves `tblXQ` (920..951), `wNAF1` (952..973), `wNAF2` (974..1015),
`i1` (1018), `i2` (1019), and `entry` (1023). -/
def c1P1TablePreserves (im0 im1 : Imem) : Prop :=
  ∀ w : BitVec 10, (920 ≤ w.toNat ∧ w.toNat < 1016) ∨
    w.toNat = 1018 ∨ w.toNat = 1019 ∨ w.toNat = 1023 → im1.readWord w = im0.readWord w

theorem c1P1TablePreserves_refl (im : Imem) : c1P1TablePreserves im im := fun _ _ => rfl

theorem c1P1TablePreserves_trans {im0 im1 im2 : Imem}
    (h1 : c1P1TablePreserves im0 im1) (h2 : c1P1TablePreserves im1 im2) :
    c1P1TablePreserves im0 im2 :=
  fun w hw => (h2 w hw).trans (h1 w hw)

theorem c1P1TablePreserves_of_dbl {im0 im1 : Imem} (h : c1DblPreserves im0 im1) :
    c1P1TablePreserves im0 im1 :=
  fun w hw => h w (by lia) (by lia)

theorem c1P1TablePreserves_of_agree_lo {im0 im1 : Imem} {lo hi : Nat}
    (hag : imemAgreeOutside im0 im1 lo hi) (hhi : hi ≤ 920) :
    c1P1TablePreserves im0 im1 :=
  fun w hw => hag w (Or.inr (by lia))

theorem c1P1TablePreserves_of_word {im0 im1 : Imem} {idx : Nat}
    (hag : imemAgreeOutside im0 im1 idx (idx + 1))
    (hnot : ¬ ((920 ≤ idx ∧ idx < 1016) ∨ idx = 1018 ∨ idx = 1019 ∨ idx = 1023)) :
    c1P1TablePreserves im0 im1 :=
  fun w hw => hag w (by lia)

@[irreducible] private noncomputable def stepC (c : CSt) (rd : Reg) (v : W32) (sz : Nat) : CSt :=
  { setSReg c rd v with pc := c.pc + w32 sz }
@[irreducible] private noncomputable def stepPc (c : CSt) (sz : Nat) : CSt :=
  { c with pc := c.pc + w32 sz }
private theorem gr_x0 (c : CSt) : getSReg c .x0 = 0#32 := rfl
private theorem gr_same (c : CSt) {r : Reg} (hw : isWritableSReg r = true) (v : W32) (sz : Nat) :
    getSReg (stepC c r v sz) r = v := by
  unfold stepC
  rw [getSReg_with_pc, getSReg_setSReg_same c hw v]
private theorem gr_ne (c : CSt) {r1 r2 : Reg} (hne : (r1 != r2) = true) (v : W32) (sz : Nat) :
    getSReg (stepC c r2 v sz) r1 = getSReg c r1 := by
  unfold stepC
  rw [getSReg_with_pc, getSReg_setSReg_ne c (Ne.symm (reg_bne_ne hne)) v]
private theorem gr_pc (c : CSt) (r : Reg) (sz : Nat) : getSReg (stepPc c sz) r = getSReg c r := by
  unfold stepPc
  exact getSReg_with_pc c _ r
private theorem eval_cons {pc sz op rest c c1 im im1 pops pops1 io cF imF popsF trF}
    (he : execMegaMini op sz c im pops = (c1, im1, pops1, io))
    (h : evalMegaBlock rest c1 im1 pops1 = (cF, imF, popsF, trF)) :
    evalMegaBlock ((pc, op, sz) :: rest) c im pops = (cF, imF, popsF, (w32 pc, io) :: trF) := by
  unfold evalMegaBlock
  rw [he]
  dsimp only
  rw [h]
private theorem pre_lw {pc sz rd base ofs ofs32 rest c im pops bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hloc : isLocalWordAddr (bv + ofs32))
    (hrest : ∀ v, MegaBlockPre 1 rest (stepC c rd v sz) im pops) :
    MegaBlockPre 1 ((pc, .lw rd base ofs, sz) :: rest) c im pops := by
  subst hb hofs
  have h := hrest (im.readWord ((getSReg c base + ofs.toBitVec.setWidth 32).extractLsb' 2 10))
  unfold stepC at h
  exact ⟨hloc, h⟩
private theorem pre_lw_val {pc sz rd base ofs ofs32 rest c im pops bv v}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hloc : isLocalWordAddr (bv + ofs32))
    (hv : im.readWord ((bv + ofs32).extractLsb' 2 10) = v)
    (hrest : MegaBlockPre 1 rest (stepC c rd v sz) im pops) :
    MegaBlockPre 1 ((pc, .lw rd base ofs, sz) :: rest) c im pops := by
  subst hb hofs hv
  unfold stepC at hrest
  exact ⟨hloc, hrest⟩
private theorem pre_sw {pc sz rs2 base ofs ofs32 rest c im pops bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hstk : isMegaStackWordAddr 1 (bv + ofs32))
    (hrest : ∀ im', MegaBlockPre 1 rest (stepPc c sz) im' pops) :
    MegaBlockPre 1 ((pc, .sw rs2 base ofs, sz) :: rest) c im pops := by
  subst hb hofs
  have h := hrest (im.writeWord ((getSReg c base + ofs.toBitVec.setWidth 32).extractLsb' 2 10)
    (getSReg c rs2))
  unfold stepPc at h
  exact ⟨hstk, h⟩
private theorem pre_addi {pc sz rd rs1 imm rest c im pops v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 + imm.toBitVec.setWidth 32 = v)
    (hrest : MegaBlockPre 1 rest (stepC c rd v sz) im pops) :
    MegaBlockPre 1 ((pc, .imm .addi rd rs1 imm, sz) :: rest) c im pops := by
  subst h1 hv
  unfold stepC at hrest
  exact ⟨trivial, hrest⟩
private theorem pre_lwFifo {pc sz fid base ofs ofs32 rest c im bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hloc : isLocalWordAddr (bv + ofs32))
    (hrest : MegaBlockPre 1 rest (stepPc c sz) im []) :
    MegaBlockPre 1 ((pc, .lwFifo fid base ofs, sz) :: rest) c im [] := by
  subst hb hofs
  unfold stepPc at hrest
  exact ⟨hloc, hrest⟩
private abbrev EvBlk (ops : List (Nat × MegaMiniOp × Nat)) (c : CSt) (im imF : Imem) (pops : L32)
    (cm : List BioIoOp) (P : CSt → Prop) : Prop :=
  ∃ cF trF, evalMegaBlock ops c im pops = (cF, imF, [], trF) ∧ commProj trF = cm ∧ P cF
private theorem ev_done {c : CSt} {im : Imem} {P : CSt → Prop} (hp : P c) :
    EvBlk [] c im im [] [] P := ⟨c, [], rfl, rfl, hp⟩
private theorem ev_addi {pc sz rd rs1 imm rest c im imF pops cm P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 + imm.toBitVec.setWidth 32 = v := by rfl)
    (hr : EvBlk rest (stepC c rd v sz) im imF pops cm P) :
    EvBlk ((pc, .imm .addi rd rs1 imm, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst h1 hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_andi {pc sz rd rs1 imm rest c im imF pops cm P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 &&& imm.toBitVec.setWidth 32 = v := by rfl)
    (hr : EvBlk rest (stepC c rd v sz) im imF pops cm P) :
    EvBlk ((pc, .imm .andi rd rs1 imm, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst h1 hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_ori {pc sz rd rs1 imm rest c im imF pops cm P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 ||| imm.toBitVec.setWidth 32 = v := by rfl)
    (hr : EvBlk rest (stepC c rd v sz) im imF pops cm P) :
    EvBlk ((pc, .imm .ori rd rs1 imm, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst h1 hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_slli {pc sz rd rs1 imm rest c im imF pops cm P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 <<< imm.toBitVec.toNat = v := by rfl)
    (hr : EvBlk rest (stepC c rd v sz) im imF pops cm P) :
    EvBlk ((pc, .imm .slli rd rs1 imm, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst h1 hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_srli {pc sz rd rs1 imm rest c im imF pops cm P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1.ushiftRight imm.toBitVec.toNat = v := by rfl)
    (hr : EvBlk rest (stepC c rd v sz) im imF pops cm P) :
    EvBlk ((pc, .imm .srli rd rs1 imm, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst h1 hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_add {pc sz rd rs1 rs2 rest c im imF pops cm P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : v1 + v2 = v := by rfl)
    (hr : EvBlk rest (stepC c rd v sz) im imF pops cm P) :
    EvBlk ((pc, .bin .add rd rs1 rs2, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst h1 h2 hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_lw {pc sz rd base ofs ofs32 rest c im imF pops cm P bv v}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hv : im.readWord ((bv + ofs32).extractLsb' 2 10) = v)
    (hr : EvBlk rest (stepC c rd v sz) im imF pops cm P) :
    EvBlk ((pc, .lw rd base ofs, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst hb hofs hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_sw {pc sz rs2 base ofs ofs32 rest c im imF pops cm P bv v}
    (hb : getSReg c base = bv) (hv : getSReg c rs2 = v)
    (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hr : EvBlk rest (stepPc c sz) (im.writeWord ((bv + ofs32).extractLsb' 2 10) v) imF pops cm P) :
    EvBlk ((pc, .sw rs2 base ofs, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst hb hv hofs
  unfold stepPc at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_push {pc sz fid rs rest c im imF pops cm P v}
    (h1 : getSReg c rs = v) (hr : EvBlk rest (stepPc c sz) im imF pops cm P) :
    EvBlk ((pc, .fifoPush fid rs, sz) :: rest) c im imF pops (.fifoPush fid v :: cm) P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst h1
  unfold stepPc at h
  exact ⟨cF, _, eval_cons rfl h, by rw [← hcm]; rfl, hp⟩
private theorem ev_pushZero {pc sz fid rest c im imF pops cm P}
    (hr : EvBlk rest (stepPc c sz) im imF pops cm P) :
    EvBlk ((pc, .fifoPushZero fid, sz) :: rest) c im imF pops (.fifoPush fid 0#32 :: cm) P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  unfold stepPc at h
  exact ⟨cF, _, eval_cons rfl h, by rw [← hcm]; rfl, hp⟩
private theorem ev_lwFifo {pc sz fid base ofs ofs32 rest c im imF cm P bv v}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hv : im.readWord ((bv + ofs32).extractLsb' 2 10) = v)
    (hr : EvBlk rest (stepPc c sz) im imF [] cm P) :
    EvBlk ((pc, .lwFifo fid base ofs, sz) :: rest) c im imF [] (.fifoPush fid v :: cm) P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst hb hofs hv
  unfold stepPc at h
  exact ⟨cF, _, eval_cons rfl h, by rw [← hcm]; rfl, hp⟩
private theorem ev_evSet {pc sz rs rest c im imF pops cm P v m}
    (h1 : getSReg c rs = v) (hm : v.extractLsb' 0 24 = m)
    (hr : EvBlk rest (stepPc c sz) im imF pops cm P) :
    EvBlk ((pc, .evSet rs, sz) :: rest) c im imF pops (.evSet m :: cm) P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst h1 hm
  unfold stepPc at h
  exact ⟨cF, _, eval_cons rfl h, by rw [← hcm]; rfl, hp⟩
private theorem run_blk {n pc ops c im pops imF cm P}
    (hcert : decodeMegaBlock 1 pc n = some ops) (hpc : c.pc = w32 pc)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hld : MegaImemLoaded 1 im)
    (hpre : MegaBlockPre 1 ops c im pops) (hev : EvBlk ops c im imF pops cm P) :
    ∃ cF trF, commProj trF = cm ∧
      CoreIoExec 1 trF (fun c' im' => c' = c ∧ im' = im)
        (fun c' im' => c' = cF ∧ im' = imF ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          MegaImemLoaded 1 im') ∧
      cF.pc = w32 pc + w32 (blockBytes ops) ∧ cF.trapped = false ∧ cF.pendingWb = none ∧ P cF := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hev
  have hblk := coreIoExec_of_megaBlock 1 n pc ops hcert c im pops hpc hnt hnp hld hpre
  have hpcF := evalMegaBlock_pc ops c im pops
  have htrF := (evalMegaBlock_trapped ops c im pops).trans hnt
  have hnpF := (evalMegaBlock_pendingWb ops c im pops).trans hnp
  rw [hr] at hblk hpcF htrF hnpF
  rw [hpc] at hpcF
  exact ⟨cF, trF, hcm, hblk, hpcF, htrF, hnpF, hp⟩
private theorem ct {tr1 tr2 P Q'} {cM : CSt} {imM : Imem} {R : CSt → Imem → Prop}
    (h1 : CoreIoExec 1 tr1 P (fun c im => c = cM ∧ im = imM ∧ R c im))
    (h2 : CoreIoExec 1 tr2 (fun c im => c = cM ∧ im = imM) Q') :
    CoreIoExec 1 (tr1 ++ tr2) P Q' :=
  h1.trans (h2.conseq (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))

local macro "sreg" : tactic =>
  `(tactic| repeat first
    | exact gr_x0 _
    | apply (gr_pc _ _ _).trans
    | apply (gr_ne _ rfl _ _).trans
    | exact gr_same _ rfl _ _)

private theorem c1_getSReg_x0 (c : CSt) : getSReg c .x0 = 0#32 := rfl

private theorem c1_w32_add_neg1 (n : Nat) :
    w32 (n + 1) + (-1 : Int64).toBitVec.setWidth 32 = w32 n := by
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  rw [hm1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  lia

private theorem c1_setSReg_x13_overwrite (c : CSt) (v1 v2 : W32) :
    setSReg (setSReg c .x13 v1) .x13 v2 = setSReg c .x13 v2 := by
  cases c
  rfl

private theorem c1_setSReg_x13_comm (c : CSt) (r : Reg) (v1 v2 : W32) (hr : r ≠ .x13) :
    setSReg (setSReg c .x13 v1) r v2 = setSReg (setSReg c r v2) .x13 v1 := by
  cases c; cases r <;> try exact absurd rfl hr
  all_goals rfl

private theorem c1_cmd_idx (entry low : W32) (hlow : low = 2#32 ∨ low = 3#32) :
    ((((entry &&& 0x3f#32) <<< 2) ||| low).ushiftRight 2) &&& 31#32 = entry &&& 31#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [show (((entry &&& 0x3f#32) <<< 2) ||| low).ushiftRight 2 =
      (((entry &&& 0x3f#32) <<< 2) ||| low) >>> 2 from rfl]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft]
  by_cases h5 : i < 5
  · have h63 : (0x3f#32 : W32).getLsbD i = true := by
      rw [BitVec.getLsbD_ofNat]
      have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by lia
      rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl
    have hlow0 : low.getLsbD (2 + i) = false := by
      have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by lia
      rcases hlow with rfl | rfl <;> rw [BitVec.getLsbD_ofNat] <;>
        rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl
    have h2i : decide (2 + i < 32) = true := decide_eq_true (by lia)
    have hlt2 : decide (2 + i < 2) = false := decide_eq_false (by lia)
    have hsub : 2 + i - 2 = i := by lia
    rw [h2i, hlt2, hsub, h63, hlow0]
    simp only [Bool.not_false, Bool.true_and, Bool.and_true, Bool.or_false]
  · have h31 : (31#32 : W32).getLsbD i = false := by
      rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and, Nat.testBit,
        Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 31 < 2 ^ 5)
          (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by lia : 5 ≤ i)))]
      rfl
    rw [h31, Bool.and_false, Bool.and_false]

private theorem c1_tblXQ_read_of_pres {im0 im1 : Imem} {tblXQ : Fin 4 → L32}
    (hpres : c1P1TablePreserves im0 im1)
    (htbl : ∀ j : Fin 4, readWords im0 (c1Slot (5 + j.val)) 8 = tblXQ j)
    (j : Fin 4) : readWords im1 (c1Slot (5 + j.val)) 8 = tblXQ j := by
  rw [← htbl j]
  have hS := c1Slot_toNat (k := 5 + j.val) (by lia)
  apply List.ext_getElem (by simp [readWords_length])
  intro i hi _
  rw [readWords_length] at hi
  rw [readWords_getElem im1 _ 8 i hi (by lia), readWords_getElem im0 _ 8 i hi (by lia)]
  apply hpres
  left
  have hadd : ((c1Slot (5 + j.val) + w32 (4 * i)).extractLsb' 2 10).toNat =
      (c1Slot (5 + j.val)).toNat / 4 + i := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add,
      Nat.shiftRight_eq_div_pow]
    lia
  lia

private theorem c1_xPtr_read {im : Imem} {tblXQ : Fin 4 → L32}
    (hld : MegaImemLoaded 1 im)
    (htbl : ∀ j : Fin 4, readWords im (c1Slot (5 + j.val)) 8 = tblXQ j)
    (idx : Nat) (hidx : idx < 20) :
    let xPtr : W32 := if idx < 16 then w32 (0x08c4 + 32 * idx) else c1Slot (5 + (idx - 16))
    readWords im xPtr 8 = c1XTableWord tblXQ idx hidx ∧
    xPtr.toNat % 4 = 0 ∧ xPtr.toNat + 32 ≤ 0x1000 := by
  dsimp only [c1XTableWord]
  by_cases hlt : idx < 16
  · rw [ite_eq_left hlt, dite_eq_left hlt]
    have haddr : (w32 (0x08c4 + 32 * idx)).toNat = 0x08c4 + 32 * idx := by
      simp only [BitVec.toNat_ofNat]
      lia
    exact ⟨c1_rodata_tbl_x_G hld ⟨idx, hlt⟩, by lia, by lia⟩
  · rw [ite_eq_right hlt, dite_eq_right hlt]
    have hS := c1Slot_toNat (k := 5 + (idx - 16)) (by lia)
    exact ⟨htbl ⟨idx - 16, by lia⟩, by lia, by lia⟩

private theorem c1_xPtr_disj0 (idx : Nat) (hidx : idx < 20) :
    let xPtr : W32 := if idx < 16 then w32 (0x08c4 + 32 * idx) else c1Slot (5 + (idx - 16))
    c1Slot 0 = xPtr ∨ (c1Slot 0).toNat + 32 ≤ xPtr.toNat ∨ xPtr.toNat + 32 ≤ (c1Slot 0).toNat := by
  dsimp only
  by_cases hlt : idx < 16
  · rw [ite_eq_left hlt]
    have haddr : (w32 (0x08c4 + 32 * idx)).toNat = 0x08c4 + 32 * idx := by
      simp only [BitVec.toNat_ofNat]
      lia
    have h0 : (c1Slot 0).toNat = 0x0dc0 := by decide
    exact Or.inr (Or.inr (by lia))
  · rw [ite_eq_right hlt]
    have hS := c1Slot_toNat (k := 5 + (idx - 16)) (by lia)
    have h0 : (c1Slot 0).toNat = 0x0dc0 := by decide
    exact Or.inr (Or.inl (by lia))

private theorem c1_setup_addi_ok (pc slot : Nat) (off : Int64)
    (hoff : c1Sp + off.toBitVec.setWidth 32 = c1Slot slot)
    (hpc2 : w32 pc + 2#32 = w32 (pc + 2)) :
    ∀ c : CSt, c.pc = w32 pc → getSReg c .x2 = c1Sp → ∀ im : Imem,
      MegaBlockPre 1 [(pc, .imm .addi .x10 .x2 off, 2)] c im [] ∧
      (evalMegaBlock [(pc, .imm .addi .x10 .x2 off, 2)] c im []).1 =
        { setSReg c .x10 (c1Slot slot) with pc := w32 (pc + 2) } ∧
      (evalMegaBlock [(pc, .imm .addi .x10 .x2 off, 2)] c im []).2.1 = im ∧
      (evalMegaBlock [(pc, .imm .addi .x10 .x2 off, 2)] c im []).2.2.2 = [(w32 pc, .pure)] := by
  intro c hpc hsp im
  have he : evalMegaBlock [(pc, .imm .addi .x10 .x2 off, 2)] c im [] =
      (stepC c .x10 (c1Slot slot) 2, im, [], [(w32 pc, .pure)]) := by
    rw [← hsp] at hoff
    unfold stepC
    exact eval_cons (by rw [← hoff]; rfl) rfl
  rw [he]; exact ⟨⟨trivial, trivial⟩, by unfold stepC; rw [hpc, hpc2], rfl, rfl⟩

private theorem c1_setup_mvsp_ok (pc : Nat) (hpc2 : w32 pc + 2#32 = w32 (pc + 2)) :
    ∀ c : CSt, c.pc = w32 pc → getSReg c .x2 = c1Sp → ∀ im : Imem,
      MegaBlockPre 1 [(pc, .bin .add .x10 .x0 .x2, 2)] c im [] ∧
      (evalMegaBlock [(pc, .bin .add .x10 .x0 .x2, 2)] c im []).1 =
        { setSReg c .x10 (c1Slot 0) with pc := w32 (pc + 2) } ∧
      (evalMegaBlock [(pc, .bin .add .x10 .x0 .x2, 2)] c im []).2.1 = im ∧
      (evalMegaBlock [(pc, .bin .add .x10 .x0 .x2, 2)] c im []).2.2.2 = [(w32 pc, .pure)] := by
  intro c hpc hsp im
  have he : evalMegaBlock [(pc, .bin .add .x10 .x0 .x2, 2)] c im [] =
      (stepC c .x10 (c1Slot 0) 2, im, [], [(w32 pc, .pure)]) := by
    have h0 : (0#32 : W32) + c1Sp = c1Slot 0 := by decide
    rw [← hsp] at h0
    unfold stepC
    exact eval_cons (by rw [← h0]; rfl) rfl
  rw [he]; exact ⟨⟨trivial, trivial⟩, by unfold stepC; rw [hpc, hpc2], rfl, rfl⟩

/-! ## 2. `.Lc1_done` (`0x798..0x7a0`) & `.Lc1_sh_end` (`0x792..0x7a0`) -/

private noncomputable def c1DoneOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x798, .imm .addi .x13 .x0 8, 2), (0x79a, .evSet .x13, 2),
   (0x79c, .imm .addi .x2 .x2 576, 4)]
private theorem cert_c1Done : decodeMegaBlock 1 0x798 3 = some c1DoneOps := by decide
private theorem cert_c1Halt : checkHaltAt 1 0x7a0 = true := by decide

theorem c1_done_exec (c0 : CSt) (im0 : Imem)
    (hpc : c0.pc = 0x798#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) :
    ∃ tr c1,
      commProj tr = [.evSet 8#24, .halt] ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.pc = megaHaltPc 1 ∧ c.trapped = true ∧
          c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
  obtain ⟨cA, tr0, hcm0, hblk, hpc0, hnt0, hnp0, _⟩ :=
    run_blk cert_c1Done hpc hnt hnp hld (P := fun _ => True) ⟨trivial, trivial, trivial, trivial⟩
      (ev_addi (v := 8#32) (gr_x0 _) (by decide) <|
        ev_evSet (v := 8#32) (m := 8#24) (by sreg) (by decide) <|
        ev_addi (v1 := getSReg c0 .x2) (by sreg; rfl) rfl <| ev_done trivial)
  have hhalt := coreIoExec_halt 1 0x7a0 cert_c1Halt cA im0 (hpc0.trans (by decide)) hnt0 hnp0 hld
  refine ⟨_, { cA with trapped := true }, by rw [commProj_append, hcm0]; rfl,
    ct hblk (hhalt.conseq (fun _ _ h => h) (fun _ _ h =>
      ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.1, by rw [h.1]; exact hnp0, h.2.2.2.2⟩))⟩

private theorem cert_c1ShEndPush :
    decodeMegaBlock 1 0x792 1 = some [(0x792, .fifoPushZero 0, 2)] := by decide
private theorem cert_c1ShEndWait : checkJalAt 1 0x794 .x1 (relI64 0x438 0x794) 2 = true := by decide
private theorem cert_c1ShEndHelp : checkJalAt 1 0x796 .x1 (relI64 0x4f0 0x796) 2 = true := by decide

theorem c1_sh_end_exec (c0 : CSt) (im0 : Imem) (st0 : C1HelperState) (p2Ops : List C1HelperOp)
    (hp2 : ∀ op ∈ p2Ops, op.valid) (hmem0 : C1HelperMem im0 st0)
    (hpc : c0.pc = 0x792#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp) :
    ∃ tr c1 im1,
      commProj tr = [.fifoPush 0 0#32] ++ c1WaitComm ++ (c1HelperLoopSpec st0 p2Ops).1 ++
        [.evSet 8#24, .halt] ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.pc = megaHaltPc 1 ∧ c.trapped = true ∧
          c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
  obtain ⟨cA, tr0, hcm0, hblk0, hpc0, hnt0, hnp0, hsp0⟩ :=
    run_blk cert_c1ShEndPush hpc hnt hnp hld (P := fun c => getSReg c .x2 = c1Sp)
      ⟨trivial, trivial⟩ (ev_pushZero <| ev_done (by sreg; exact hsp))
  obtain ⟨trW, cW, hcmW, hexW, hpcW, hntW, hnpW, hspW, _⟩ :=
    c1_call_wait_exec 0x794 cert_c1ShEndWait (by decide) (by decide) cA im0
      (hpc0.trans (by decide)) hnt0 hnp0 hld hsp0
  let cJH := { setSReg cW .x1 0x798#32 with pc := 0x4f0#32 }
  have hjH : CoreIoExec 1 [(0x796#32, .pure)]
      (fun c im => (∃ v, c = setSReg cW .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg cJH .x13 v) ∧ im = im0) := by
    apply CoreIoExec.elim_x13
    intro v
    have h1 := coreIoExec_jal_tgt 1 0x796 .x1 (relI64 0x4f0 0x796) 2 0x4f0#32 0x798#32
      cert_c1ShEndHelp (by decide) (by decide) (by decide) (setSReg cW .x13 v) im0
      ((setSReg_pc ..).trans hpcW) ((setSReg_trapped ..).trans hntW)
      ((setSReg_pendingWb ..).trans hnpW) hld
    exact h1.conseq (fun _ _ h => h) (fun _ _ h => ⟨⟨v, by
      rw [h.1, c1_setSReg_x13_comm _ _ _ _ (by decide), setSReg_with_pc]⟩, h.2.1⟩)
  rcases hspec : c1HelperLoopSpec st0 p2Ops with ⟨hComm, stEnd⟩
  obtain ⟨trH, cH, imH, hcmH, hexH, hpcH, hntH, hnpH, hldH, _, _⟩ := by
    have h := c1_helper_lp_x13_exec cJH im0 st0 0x798#32 p2Ops hp2 hmem0 rfl
      ((setSReg_trapped ..).trans hntW) ((setSReg_pendingWb ..).trans hnpW) hld
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans hspW)
      ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
    rw [hspec] at h
    exact h
  obtain ⟨trD, cD, hcmD, hexD⟩ := c1_done_exec cH imH hpcH hntH hnpH hldH
  refine ⟨_, cD, imH, ?_, ct (((ct hblk0 hexW).trans hjH).trans hexH) hexD⟩
  simp only [commProj_append, hcm0, hcmW, hcmH, hcmD, commProj, BioIoOp.isComm,
    Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_assoc]

/-! ## 3. `.Lc1_tail_lp` (`0x776..0x792`) -/

private theorem cert_c1TailInfL :
    decodeMegaBlock 1 0x776 1 = some [(0x776, .lw .x14 .x2 568, 4)] := by decide
private theorem cert_c1TailInfBr : checkBranchAt 1 0x77a 1 .x14 .x0 24 2 = true := by decide
private theorem cert_c1TailPosL :
    decodeMegaBlock 1 0x77c 1 = some [(0x77c, .lw .x14 .x2 560, 4)] := by decide
private theorem cert_c1TailPosBr : checkBranchAt 1 0x780 0 .x14 .x0 18 2 = true := by decide
private noncomputable def c1TailStepOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x782, .imm .addi .x14 .x14 (-1), 2), (0x784, .sw .x14 .x2 560, 4),
   (0x788, .imm .addi .x13 .x0 1, 2), (0x78a, .fifoPush 0 .x13, 2)]
private theorem cert_c1TailStep : decodeMegaBlock 1 0x782 4 = some c1TailStepOps := by decide
private theorem cert_c1TailWait : checkJalAt 1 0x78c .x1 (relI64 0x438 0x78c) 2 = true := by decide
private theorem cert_c1TailDbl : checkJalAt 1 0x78e .x1 (relI64 0x7a4 0x78e) 2 = true := by decide
private theorem cert_c1TailBack : checkJalAt 1 0x790 .x0 (relI64 0x77c 0x790) 2 = true := by decide

private theorem c1_tail_loop_exec (k : Nat) (hk : k ≤ 256) :
    ∀ (c0 : CSt) (im0 : Imem) (accX : L32) (dbls : List C1DblData),
      accX.length = 8 → words32Nat accX < p256 →
      dbls.length = k → (∀ d ∈ dbls, d.valid) →
      readWords im0 (c1Slot 0) 8 = accX →
      im0.readWord ((c1Sp + 560#32).extractLsb' 2 10) = w32 k →
      c0.pc = 0x77c#32 → c0.trapped = false → c0.pendingWb = none →
      MegaImemLoaded 1 im0 → getSReg c0 .x2 = c1Sp →
      ∃ tr c1 im1,
        commProj tr = (c1DblSeqComm accX dbls).1 ∧
        CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 1 im) ∧
        c1.pc = 0x792#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
        getSReg c1 .x2 = c1Sp ∧ readWords im1 (c1Slot 0) 8 = (c1DblSeqComm accX dbls).2 ∧
        c1P1TablePreserves im0 im1 := by
  have h560S : isMegaStackWordAddr 1 (c1Sp + 560#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have h560L : isLocalWordAddr (c1Sp + 560#32) := isMegaStackWordAddr_local h560S
  induction k with
  | zero =>
    intro c0 im0 accX dbls _ _ hdL _ haccRd hpos hpc hnt hnp hld hsp
    cases dbls with
    | cons _ _ => simp at hdL
    | nil =>
      obtain ⟨cL, trL, hcmL, hblkL, hpcL, hntL, hnpL, h14L, hspL⟩ :=
        run_blk cert_c1TailPosL hpc hnt hnp hld
          (P := fun c => getSReg c .x14 = 0#32 ∧ getSReg c .x2 = c1Sp)
          (pre_lw hsp (i64w 560 560#32) h560L fun _ => trivial)
          (ev_lw hsp (i64w 560 560#32) hpos <| ev_done ⟨by sreg, by sreg; exact hsp⟩)
      have hbr := coreIoExec_branch_tgt 1 0x780 0 .x14 .x0 18 2 0x792#32 0x782#32 cert_c1TailPosBr
        (by decide) (by decide) (by decide) cL im0 (hpcL.trans (by decide)) hntL hnpL hld
      have hcT : branchCond 0 (getSReg cL .x14) (getSReg cL .x0) = true := by
        rw [h14L, gr_x0]
        rfl
      have hbr' : CoreIoExec 1 [(0x780#32, .pure)] (fun c im => c = cL ∧ im = im0)
          (fun c im => c = { cL with pc := 0x792#32 } ∧ im = im0 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 1 im) := by simpa [hcT] using hbr
      exact ⟨_, { cL with pc := 0x792#32 }, im0, by rw [commProj_append, hcmL]; rfl,
        ct hblkL hbr', rfl, hntL, hnpL, hld, (getSReg_with_pc ..).trans hspL, haccRd,
        c1P1TablePreserves_refl _⟩
  | succ m ih =>
    intro c0 im0 accX dbls haccL haccLt hdL hdv haccRd hpos hpc hnt hnp hld hsp
    cases dbls with
    | nil => simp at hdL
    | cons d tl =>
      have hdVal : d.valid := hdv d List.mem_cons_self
      obtain ⟨cL, trL, hcmL, hblkL, hpcL, hntL, hnpL, h14L, hspL⟩ :=
        run_blk cert_c1TailPosL hpc hnt hnp hld
          (P := fun c => getSReg c .x14 = w32 (m + 1) ∧ getSReg c .x2 = c1Sp)
          (pre_lw hsp (i64w 560 560#32) h560L fun _ => trivial)
          (ev_lw hsp (i64w 560 560#32) hpos <| ev_done ⟨by sreg, by sreg; exact hsp⟩)
      have hbr := coreIoExec_branch_tgt 1 0x780 0 .x14 .x0 18 2 0x792#32 0x782#32 cert_c1TailPosBr
        (by decide) (by decide) (by decide) cL im0 (hpcL.trans (by decide)) hntL hnpL hld
      have hne0 : w32 (m + 1) ≠ 0#32 := fun h => by
        have hN := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at hN
        lia
      have hcF : branchCond 0 (getSReg cL .x14) (getSReg cL .x0) = false := by
        rw [h14L, gr_x0]
        exact beq_false_of_ne hne0
      let cS0 := { cL with pc := 0x782#32 }
      have hbr' : CoreIoExec 1 [(0x780#32, .pure)] (fun c im => c = cL ∧ im = im0)
          (fun c im => c = cS0 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 1 im) := by simpa [hcF, cS0] using hbr
      let imS := im0.writeWord ((c1Sp + 560#32).extractLsb' 2 10) (w32 m)
      have h14S0 : getSReg cS0 .x14 = w32 (m + 1) := (getSReg_with_pc ..).trans h14L
      have hspS0 : getSReg cS0 .x2 = c1Sp := (getSReg_with_pc ..).trans hspL
      obtain ⟨cS, trS, hcmS, hblkS, hpcS, hntS, hnpS, hspS⟩ :=
        run_blk cert_c1TailStep (c := cS0) rfl hntL hnpL hld (imF := imS)
          (P := fun c => getSReg c .x2 = c1Sp)
          (pre_addi h14S0 (c1_w32_add_neg1 m) <|
            pre_sw (by sreg; exact hspS0) (i64w 560 560#32) h560S fun _ =>
              ⟨trivial, trivial, trivial⟩)
          (ev_addi h14S0 (c1_w32_add_neg1 m) <|
            ev_sw (by sreg; exact hspS0) (by sreg) (i64w 560 560#32) <|
            ev_addi (v := 1#32) (gr_x0 _) (by decide) <| ev_push (v := 1#32) (by sreg) <|
            ev_done (by sreg; exact hspS0))
      have hldS : MegaImemLoaded 1 imS := megaImemLoaded_writeWord_stack hld h560S
      have hagS : imemAgreeOutside im0 imS 1020 1021 :=
        imemAgreeOutside_writeWord_addr (a := c1Sp + 560#32) (by decide) (by decide) (by decide)
      obtain ⟨trW, cW, hcmW, hexW, hpcW, hntW, hnpW, hspW, _⟩ :=
        c1_call_wait_exec 0x78c cert_c1TailWait (by decide) (by decide) cS imS
          (hpcS.trans (by decide)) hntS hnpS hldS hspS
      let cJD := { setSReg cW .x1 0x790#32 with pc := 0x7a4#32 }
      have hjD : CoreIoExec 1 [(0x78e#32, .pure)]
          (fun c im => (∃ v, c = setSReg cW .x13 v) ∧ im = imS)
          (fun c im => (∃ v, c = setSReg cJD .x13 v) ∧ im = imS) := by
        apply CoreIoExec.elim_x13
        intro v
        have h1 := coreIoExec_jal_tgt 1 0x78e .x1 (relI64 0x7a4 0x78e) 2 0x7a4#32 0x790#32
          cert_c1TailDbl (by decide) (by decide) (by decide) (setSReg cW .x13 v) imS
          ((setSReg_pc ..).trans hpcW) ((setSReg_trapped ..).trans hntW)
          ((setSReg_pendingWb ..).trans hnpW) hldS
        exact h1.conseq (fun _ _ h => h) (fun _ _ h => ⟨⟨v, by
          rw [h.1, c1_setSReg_x13_comm _ _ _ _ (by decide), setSReg_with_pc]⟩, h.2.1⟩)
      have haccRdS : readWords imS (c1Slot 0) 8 = accX := by
        rw [readWords_eq_of_agreeOutside hagS (by decide) (by decide) (Or.inl (by decide)), haccRd]
      obtain ⟨trD, cD, imD, hcmD, hexD, hpcD, hntD, hnpD, hldD, hspD, haccRdD, hpresD⟩ :=
        c1_dbl_body_exec cJD imS 0x790#32 accX d.w1aHi d.w1b d.z2 d.xPlusZ2 d.y1 d.w3Res d.x3
          d.y0 d.x3New haccL haccLt hdVal.1 hdVal.2.1 hdVal.2.2.1 hdVal.2.2.2.1 hdVal.2.2.2.2.1
          hdVal.2.2.2.2.2.1 hdVal.2.2.2.2.2.2.1 hdVal.2.2.2.2.2.2.2.1 hdVal.2.2.2.2.2.2.2.2.1
          hdVal.2.2.2.2.2.2.2.2.2.1 hdVal.2.2.2.2.2.2.2.2.2.2.1 hdVal.2.2.2.2.2.2.2.2.2.2.2.1
          hdVal.2.2.2.2.2.2.2.2.2.2.2.2.1 haccRdS rfl
          ((setSReg_trapped ..).trans hntW) ((setSReg_pendingWb ..).trans hnpW) hldS
          ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans hspW)
          ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
      have hjB := coreIoExec_jal_tgt 1 0x790 .x0 (relI64 0x77c 0x790) 2 0x77c#32 0x792#32
        cert_c1TailBack (by decide) (by decide) (by decide) cD imD hpcD hntD hnpD hldD
      have hposD : imD.readWord ((c1Sp + 560#32).extractLsb' 2 10) = w32 m := by
        rw [hpresD _ (by decide) (by decide)]
        exact WordMem.readWord_writeWord_same ..
      obtain ⟨trR, cEnd, imEnd, hcmR, hexR, hpcE, hntE, hnpE, hldE, hspE, haccE, hpresR⟩ :=
        ih (by lia) { setSReg cD .x0 0x792#32 with pc := 0x77c#32 } imD d.x3New tl
          hdVal.2.2.2.2.2.2.2.2.2.2.2.2.1 hdVal.2.2.2.2.2.2.2.2.2.2.2.2.2
          (by simp at hdL; exact hdL) (fun x hx => hdv x (List.mem_cons_of_mem _ hx))
          haccRdD hposD rfl ((setSReg_trapped ..).trans hntD)
          ((setSReg_pendingWb ..).trans hnpD) hldD ((getSReg_with_pc ..).trans hspD)
      refine ⟨_, cEnd, imEnd, ?_,
        ct (ct (((ct (ct (ct hblkL hbr') hblkS) hexW).trans hjD).trans hexD) hjB) hexR,
        hpcE, hntE, hnpE, hldE, hspE, haccE,
        c1P1TablePreserves_trans (c1P1TablePreserves_of_word hagS (by decide))
          (c1P1TablePreserves_trans (c1P1TablePreserves_of_dbl hpresD) hpresR)⟩
      simp only [commProj_append, hcmL, hcmS, hcmW, hcmD, hcmR, commProj, BioIoOp.isComm,
        Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_assoc, c1DblSeqComm,
        c1DblStepComm]

theorem c1_tail_exec (c0 : CSt) (im0 : Imem) (isInf : Bool) (curPos : Nat) (hcur : curPos ≤ 256)
    (accX : L32) (dbls : List C1DblData)
    (haccL : isInf = false → accX.length = 8 ∧ words32Nat accX < p256)
    (hdL : dbls.length = if isInf then 0 else curPos)
    (hdv : ∀ d ∈ dbls, d.valid)
    (haccRd : isInf = false → readWords im0 (c1Slot 0) 8 = accX)
    (hinfRd : im0.readWord ((c1Sp + 568#32).extractLsb' 2 10) = if isInf then 1#32 else 0#32)
    (hposRd : im0.readWord ((c1Sp + 560#32).extractLsb' 2 10) = w32 curPos)
    (hpc : c0.pc = 0x776#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp) :
    ∃ tr c1 im1,
      commProj tr = (if isInf then [] else (c1DblSeqComm accX dbls).1) ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = 0x792#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
      getSReg c1 .x2 = c1Sp ∧ c1P1TablePreserves im0 im1 := by
  have h568L : isLocalWordAddr (c1Sp + 568#32) := by refine ⟨?_, ?_⟩ <;> decide
  obtain ⟨cI, trI, hcmI, hblkI, hpcI, hntI, hnpI, h14I, hspI⟩ :=
    run_blk cert_c1TailInfL hpc hnt hnp hld
      (P := fun c => getSReg c .x14 = (if isInf then 1#32 else 0#32) ∧ getSReg c .x2 = c1Sp)
      (pre_lw hsp (i64w 568 568#32) h568L fun _ => trivial)
      (ev_lw hsp (i64w 568 568#32) hinfRd <| ev_done ⟨by sreg, by sreg; exact hsp⟩)
  have hbr := coreIoExec_branch_tgt 1 0x77a 1 .x14 .x0 24 2 0x792#32 0x77c#32 cert_c1TailInfBr
    (by decide) (by decide) (by decide) cI im0 (hpcI.trans (by decide)) hntI hnpI hld
  cases isInf with
  | true =>
    have hcT : branchCond 1 (getSReg cI .x14) (getSReg cI .x0) = true := by
      rw [h14I, gr_x0]
      rfl
    have hbr' : CoreIoExec 1 [(0x77a#32, .pure)] (fun c im => c = cI ∧ im = im0)
        (fun c im => c = { cI with pc := 0x792#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 1 im) := by simpa [hcT] using hbr
    exact ⟨_, { cI with pc := 0x792#32 }, im0, by rw [commProj_append, hcmI]; rfl,
      ct hblkI hbr', rfl, hntI, hnpI, hld, (getSReg_with_pc ..).trans hspI,
      c1P1TablePreserves_refl _⟩
  | false =>
    have hcF : branchCond 1 (getSReg cI .x14) (getSReg cI .x0) = false := by
      rw [h14I, gr_x0]
      rfl
    have hbr' : CoreIoExec 1 [(0x77a#32, .pure)] (fun c im => c = cI ∧ im = im0)
        (fun c im => c = { cI with pc := 0x77c#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 1 im) := by simpa [hcF] using hbr
    have ⟨hl, hlt⟩ := haccL rfl
    obtain ⟨trL, cL, imL, hcmL, hexL, hpcL, hntL, hnpL, hldL, hspL, _, hpresL⟩ :=
      c1_tail_loop_exec curPos hcur { cI with pc := 0x77c#32 } im0 accX dbls hl hlt
        (by simpa using hdL) hdv (haccRd rfl) hposRd rfl hntI hnpI hld
        ((getSReg_with_pc ..).trans hspI)
    refine ⟨_, cL, imL, ?_, ct (ct hblkI hbr') hexL, hpcL, hntL, hnpL, hldL, hspL, hpresL⟩
    simp only [commProj_append, hcmI, hcmL, commProj, BioIoOp.isComm,
      Bool.false_eq_true, ↓reduceIte, List.nil_append]

/-! ## 4. `.Lc1_dbl_until` (`0x6bc..0x6fe`) -/

private noncomputable def c1DblUntilCmpOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x6bc, .lw .x14 .x2 560, 4), (0x6c0, .lw .x13 .x2 572, 4),
   (0x6c4, .imm .srli .x13 .x13 7, 2)]
private theorem cert_c1DblUCmp : decodeMegaBlock 1 0x6bc 3 = some c1DblUntilCmpOps := by decide
private theorem cert_c1DblUBr : checkBranchAt 1 0x6c6 3 .x13 .x14 56 4 = true := by decide
private noncomputable def c1DblUntilStepOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x6ca, .imm .addi .x14 .x14 (-1), 2), (0x6cc, .sw .x14 .x2 560, 4),
   (0x6d0, .imm .addi .x13 .x0 1, 2), (0x6d2, .fifoPush 0 .x13, 2)]
private theorem cert_c1DblUStep : decodeMegaBlock 1 0x6ca 4 = some c1DblUntilStepOps := by decide
private theorem cert_c1DblUWait : checkJalAt 1 0x6d4 .x1 (relI64 0x438 0x6d4) 2 = true := by decide
private theorem cert_c1DblUDbl : checkJalAt 1 0x6d6 .x1 (relI64 0x7a4 0x6d6) 2 = true := by decide
private theorem cert_c1DblUBack : checkJalAt 1 0x6d8 .x0 (relI64 0x6bc 0x6d8) 2 = true := by decide

private theorem bge_w32_small {a b : Nat} (ha : a ≤ 256) (hb : b ≤ 256) :
    branchCond 3 (w32 a) (w32 b) = decide (b ≤ a) := by
  have hia : (w32 a).toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat]
    lia
  have hib : (w32 b).toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat]
    lia
  simp only [branchCond, BitVec.slt, hia, hib]
  by_cases h : b ≤ a
  · simp [h, show ¬ ((a : Int) < (b : Int)) by lia]
  · simp [h, show (a : Int) < (b : Int) by lia]

theorem c1_dbl_until_exec (k : Nat) :
    ∀ (tgtBit : Nat) (_htgt : tgtBit ≤ 256) (_hk : tgtBit + k ≤ 256)
      (c0 : CSt) (im0 : Imem) (entry : W32) (accX : L32) (dbls : List C1DblData),
      entry.ushiftRight 7 = w32 tgtBit →
      accX.length = 8 → words32Nat accX < p256 →
      dbls.length = k → (∀ d ∈ dbls, d.valid) →
      readWords im0 (c1Slot 0) 8 = accX →
      im0.readWord ((c1Sp + 560#32).extractLsb' 2 10) = w32 (tgtBit + k) →
      im0.readWord ((c1Sp + 572#32).extractLsb' 2 10) = entry →
      c0.pc = 0x6bc#32 → c0.trapped = false → c0.pendingWb = none →
      MegaImemLoaded 1 im0 → getSReg c0 .x2 = c1Sp →
      ∃ tr c1 im1,
        commProj tr = (c1DblSeqComm accX dbls).1 ∧
        CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 1 im) ∧
        c1.pc = 0x6fe#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
        getSReg c1 .x2 = c1Sp ∧ readWords im1 (c1Slot 0) 8 = (c1DblSeqComm accX dbls).2 ∧
        im1.readWord ((c1Sp + 560#32).extractLsb' 2 10) = w32 tgtBit ∧
        im1.readWord ((c1Sp + 568#32).extractLsb' 2 10) =
          im0.readWord ((c1Sp + 568#32).extractLsb' 2 10) ∧
        c1P1TablePreserves im0 im1 := by
  have h560S : isMegaStackWordAddr 1 (c1Sp + 560#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have h560L : isLocalWordAddr (c1Sp + 560#32) := isMegaStackWordAddr_local h560S
  have h572L : isLocalWordAddr (c1Sp + 572#32) := by refine ⟨?_, ?_⟩ <;> decide
  induction k with
  | zero =>
    intro tgtBit htgt _ c0 im0 entry accX dbls hent _ _ hdL _ haccRd hpos hentRd hpc hnt hnp hld hsp
    cases dbls with
    | cons _ _ => simp at hdL
    | nil =>
      obtain ⟨cC, trC, hcmC, hblkC, hpcC, hntC, hnpC, h13C, h14C, h2C⟩ :=
        run_blk cert_c1DblUCmp hpc hnt hnp hld
          (P := fun c => getSReg c .x13 = w32 tgtBit ∧ getSReg c .x14 = w32 tgtBit ∧
            getSReg c .x2 = c1Sp)
          (pre_lw hsp (i64w 560 560#32) h560L fun _ =>
            pre_lw (by sreg; exact hsp) (i64w 572 572#32) h572L fun _ => ⟨trivial, trivial⟩)
          (ev_lw hsp (i64w 560 560#32) (by simpa using hpos) <|
            ev_lw (by sreg; exact hsp) (i64w 572 572#32) hentRd <|
            ev_srli (v := w32 tgtBit) (by sreg) (by rw [i64n 7 7]; exact hent) <|
            ev_done ⟨by sreg, by sreg, by sreg; exact hsp⟩)
      have hbr := coreIoExec_branch_tgt 1 0x6c6 3 .x13 .x14 56 4 0x6fe#32 0x6ca#32 cert_c1DblUBr
        (by decide) (by decide) (by decide) cC im0 (hpcC.trans (by decide)) hntC hnpC hld
      have hcT : branchCond 3 (getSReg cC .x13) (getSReg cC .x14) = true := by
        rw [h13C, h14C, bge_w32_small htgt htgt]
        exact decide_eq_true (Nat.le_refl _)
      have hbr' : CoreIoExec 1 [(0x6c6#32, .pure)] (fun c im => c = cC ∧ im = im0)
          (fun c im => c = { cC with pc := 0x6fe#32 } ∧ im = im0 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 1 im) := by simpa [hcT] using hbr
      exact ⟨_, { cC with pc := 0x6fe#32 }, im0, by rw [commProj_append, hcmC]; rfl,
        ct hblkC hbr', rfl, hntC, hnpC, hld, (getSReg_with_pc ..).trans h2C, haccRd,
        by simpa using hpos, rfl, c1P1TablePreserves_refl _⟩
  | succ m ih =>
    intro tgtBit htgt hk c0 im0 entry accX dbls hent haccL haccLt hdL hdv haccRd hpos hentRd
      hpc hnt hnp hld hsp
    cases dbls with
    | nil => simp at hdL
    | cons d tl =>
      have hdVal : d.valid := hdv d List.mem_cons_self
      obtain ⟨cC, trC, hcmC, hblkC, hpcC, hntC, hnpC, h13C, h14C, h2C⟩ :=
        run_blk cert_c1DblUCmp hpc hnt hnp hld
          (P := fun c => getSReg c .x13 = w32 tgtBit ∧
            getSReg c .x14 = w32 (tgtBit + m + 1) ∧ getSReg c .x2 = c1Sp)
          (pre_lw hsp (i64w 560 560#32) h560L fun _ =>
            pre_lw (by sreg; exact hsp) (i64w 572 572#32) h572L fun _ => ⟨trivial, trivial⟩)
          (ev_lw hsp (i64w 560 560#32) (by simpa [Nat.add_assoc] using hpos) <|
            ev_lw (by sreg; exact hsp) (i64w 572 572#32) hentRd <|
            ev_srli (v := w32 tgtBit) (by sreg) (by rw [i64n 7 7]; exact hent) <|
            ev_done ⟨by sreg, by sreg, by sreg; exact hsp⟩)
      have hbr := coreIoExec_branch_tgt 1 0x6c6 3 .x13 .x14 56 4 0x6fe#32 0x6ca#32 cert_c1DblUBr
        (by decide) (by decide) (by decide) cC im0 (hpcC.trans (by decide)) hntC hnpC hld
      have hcF : branchCond 3 (getSReg cC .x13) (getSReg cC .x14) = false := by
        rw [h13C, h14C, bge_w32_small htgt (by lia)]
        exact decide_eq_false (by lia)
      let cS0 := { cC with pc := 0x6ca#32 }
      have hbr' : CoreIoExec 1 [(0x6c6#32, .pure)] (fun c im => c = cC ∧ im = im0)
          (fun c im => c = cS0 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 1 im) := by simpa [hcF, cS0] using hbr
      let imS := im0.writeWord ((c1Sp + 560#32).extractLsb' 2 10) (w32 (tgtBit + m))
      have h14S0 : getSReg cS0 .x14 = w32 (tgtBit + m + 1) := (getSReg_with_pc ..).trans h14C
      have h2S0 : getSReg cS0 .x2 = c1Sp := (getSReg_with_pc ..).trans h2C
      obtain ⟨cS, trS, hcmS, hblkS, hpcS, hntS, hnpS, hspS⟩ :=
        run_blk cert_c1DblUStep (c := cS0) rfl hntC hnpC hld (imF := imS)
          (P := fun c => getSReg c .x2 = c1Sp)
          (pre_addi h14S0 (c1_w32_add_neg1 (tgtBit + m)) <|
            pre_sw (by sreg; exact h2S0) (i64w 560 560#32) h560S fun _ =>
              ⟨trivial, trivial, trivial⟩)
          (ev_addi h14S0 (c1_w32_add_neg1 (tgtBit + m)) <|
            ev_sw (by sreg; exact h2S0) (by sreg) (i64w 560 560#32) <|
            ev_addi (v := 1#32) (gr_x0 _) (by decide) <| ev_push (v := 1#32) (by sreg) <|
            ev_done (by sreg; exact h2S0))
      have hldS : MegaImemLoaded 1 imS := megaImemLoaded_writeWord_stack hld h560S
      have hagS : imemAgreeOutside im0 imS 1020 1021 :=
        imemAgreeOutside_writeWord_addr (a := c1Sp + 560#32) (by decide) (by decide) (by decide)
      obtain ⟨trW, cW, hcmW, hexW, hpcW, hntW, hnpW, hspW, _⟩ :=
        c1_call_wait_exec 0x6d4 cert_c1DblUWait (by decide) (by decide) cS imS
          (hpcS.trans (by decide)) hntS hnpS hldS hspS
      let cJD := { setSReg cW .x1 0x6d8#32 with pc := 0x7a4#32 }
      have hjD : CoreIoExec 1 [(0x6d6#32, .pure)]
          (fun c im => (∃ v, c = setSReg cW .x13 v) ∧ im = imS)
          (fun c im => (∃ v, c = setSReg cJD .x13 v) ∧ im = imS) := by
        apply CoreIoExec.elim_x13
        intro v
        have h1 := coreIoExec_jal_tgt 1 0x6d6 .x1 (relI64 0x7a4 0x6d6) 2 0x7a4#32 0x6d8#32
          cert_c1DblUDbl (by decide) (by decide) (by decide) (setSReg cW .x13 v) imS
          ((setSReg_pc ..).trans hpcW) ((setSReg_trapped ..).trans hntW)
          ((setSReg_pendingWb ..).trans hnpW) hldS
        exact h1.conseq (fun _ _ h => h) (fun _ _ h => ⟨⟨v, by
          rw [h.1, c1_setSReg_x13_comm _ _ _ _ (by decide), setSReg_with_pc]⟩, h.2.1⟩)
      have haccRdS : readWords imS (c1Slot 0) 8 = accX := by
        rw [readWords_eq_of_agreeOutside hagS (by decide) (by decide) (Or.inl (by decide)), haccRd]
      obtain ⟨trD, cD, imD, hcmD, hexD, hpcD, hntD, hnpD, hldD, hspD, haccRdD, hpresD⟩ :=
        c1_dbl_body_exec cJD imS 0x6d8#32 accX d.w1aHi d.w1b d.z2 d.xPlusZ2 d.y1 d.w3Res d.x3
          d.y0 d.x3New haccL haccLt hdVal.1 hdVal.2.1 hdVal.2.2.1 hdVal.2.2.2.1 hdVal.2.2.2.2.1
          hdVal.2.2.2.2.2.1 hdVal.2.2.2.2.2.2.1 hdVal.2.2.2.2.2.2.2.1 hdVal.2.2.2.2.2.2.2.2.1
          hdVal.2.2.2.2.2.2.2.2.2.1 hdVal.2.2.2.2.2.2.2.2.2.2.1 hdVal.2.2.2.2.2.2.2.2.2.2.2.1
          hdVal.2.2.2.2.2.2.2.2.2.2.2.2.1 haccRdS rfl
          ((setSReg_trapped ..).trans hntW) ((setSReg_pendingWb ..).trans hnpW) hldS
          ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans hspW)
          ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
      have hjB := coreIoExec_jal_tgt 1 0x6d8 .x0 (relI64 0x6bc 0x6d8) 2 0x6bc#32 0x6da#32
        cert_c1DblUBack (by decide) (by decide) (by decide) cD imD hpcD hntD hnpD hldD
      have hposD : imD.readWord ((c1Sp + 560#32).extractLsb' 2 10) = w32 (tgtBit + m) := by
        rw [hpresD _ (by decide) (by decide)]
        exact WordMem.readWord_writeWord_same ..
      have hentD : imD.readWord ((c1Sp + 572#32).extractLsb' 2 10) = entry := by
        rw [hpresD _ (by decide) (by decide), hagS _ (Or.inr (by decide)), hentRd]
      have hinfD : imD.readWord ((c1Sp + 568#32).extractLsb' 2 10) =
          im0.readWord ((c1Sp + 568#32).extractLsb' 2 10) := by
        rw [hpresD _ (by decide) (by decide), hagS _ (Or.inr (by decide))]
      obtain ⟨trR, cEnd, imEnd, hcmR, hexR, hpcE, hntE, hnpE, hldE, hspE, haccE, hposE, hinfE,
          hpresR⟩ :=
        ih tgtBit htgt (by lia) { setSReg cD .x0 0x6da#32 with pc := 0x6bc#32 } imD entry
          d.x3New tl hent hdVal.2.2.2.2.2.2.2.2.2.2.2.2.1 hdVal.2.2.2.2.2.2.2.2.2.2.2.2.2
          (by simp at hdL; exact hdL) (fun x hx => hdv x (List.mem_cons_of_mem _ hx))
          haccRdD hposD hentD rfl ((setSReg_trapped ..).trans hntD)
          ((setSReg_pendingWb ..).trans hnpD) hldD ((getSReg_with_pc ..).trans hspD)
      refine ⟨_, cEnd, imEnd, ?_,
        ct (ct (((ct (ct (ct hblkC hbr') hblkS) hexW).trans hjD).trans hexD) hjB) hexR,
        hpcE, hntE, hnpE, hldE, hspE, haccE, hposE, hinfE.trans hinfD,
        c1P1TablePreserves_trans (c1P1TablePreserves_of_word hagS (by decide))
          (c1P1TablePreserves_trans (c1P1TablePreserves_of_dbl hpresD) hpresR)⟩
      simp only [commProj_append, hcmC, hcmS, hcmW, hcmD, hcmR, commProj, BioIoOp.isComm,
        Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_assoc, c1DblSeqComm,
        c1DblStepComm]

/-! ## 5. `.Lc1_do_load` (`0x6da..0x652`) -/

private noncomputable def c1LoadPreOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x6da, .sw .x13 .x2 560, 4), (0x6de, .sw .x0 .x2 568, 4),
   (0x6e2, .lw .x11 .x2 572, 4), (0x6e6, .imm .andi .x11 .x11 63, 4),
   (0x6ea, .imm .slli .x11 .x11 2, 2), (0x6ec, .imm .ori .x11 .x11 3, 4),
   (0x6f0, .fifoPush 0 .x11, 2)]
private theorem cert_c1LoadPre : decodeMegaBlock 1 0x6da 7 = some c1LoadPreOps := by decide
private theorem cert_c1LoadGetX : checkJalAt 1 0x6f2 .x1 (relI64 0x4c8 0x6f2) 2 = true := by decide
private theorem cert_c1LoadCpA :
    decodeMegaBlock 1 0x6f4 1 = some [(0x6f4, .bin .add .x10 .x0 .x2, 2)] := by decide
private theorem cert_c1LoadCpJ : checkJalAt 1 0x6f6 .x1 (relI64 0x4b8 0x6f6) 2 = true := by decide
private theorem cert_c1LoadPsA :
    decodeMegaBlock 1 0x6f8 1 = some [(0x6f8, .bin .add .x10 .x0 .x2, 2)] := by decide
private theorem cert_c1LoadPsJ : checkJalAt 1 0x6fa .x1 (relI64 0x494 0x6fa) 2 = true := by decide
private theorem cert_c1LoadBack : checkJalAt 1 0x6fc .x0 (relI64 0x652 0x6fc) 2 = true := by decide

theorem c1_do_load_exec (c0 : CSt) (im0 : Imem) (tblXQ : Fin 4 → L32)
    (entry : W32) (tgtBit : Nat)
    (htbl : ∀ j : Fin 4, readWords im0 (c1Slot (5 + j.val)) 8 = tblXQ j)
    (hidx : (entry &&& 31#32).toNat < 20)
    (hentRd : im0.readWord ((c1Sp + 572#32).extractLsb' 2 10) = entry)
    (hpc : c0.pc = 0x6da#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp)
    (h13 : getSReg c0 .x13 = w32 tgtBit) :
    let x2 := c1XTableWord tblXQ (entry &&& 31#32).toNat hidx
    ∃ tr c1 im1,
      commProj tr = c1LoadBodyComm entry x2 ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = 0x652#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
      getSReg c1 .x2 = c1Sp ∧ readWords im1 (c1Slot 0) 8 = x2 ∧
      im1.readWord ((c1Sp + 560#32).extractLsb' 2 10) = w32 tgtBit ∧
      im1.readWord ((c1Sp + 568#32).extractLsb' 2 10) = 0#32 ∧
      c1P1TablePreserves im0 im1 := by
  dsimp only
  have h560S : isMegaStackWordAddr 1 (c1Sp + 560#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have h568S : isMegaStackWordAddr 1 (c1Sp + 568#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have h572L : isLocalWordAddr (c1Sp + 572#32) := by refine ⟨?_, ?_⟩ <;> decide
  let im0a := im0.writeWord ((c1Sp + 560#32).extractLsb' 2 10) (w32 tgtBit)
  let im1 := im0a.writeWord ((c1Sp + 568#32).extractLsb' 2 10) 0#32
  have hld1 : MegaImemLoaded 1 im1 :=
    megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack hld h560S) h568S
  have hag0a : imemAgreeOutside im0 im0a 1020 1021 :=
    imemAgreeOutside_writeWord_addr (a := c1Sp + 560#32) (by decide) (by decide) (by decide)
  have hag1 : imemAgreeOutside im0a im1 1022 1023 :=
    imemAgreeOutside_writeWord_addr (a := c1Sp + 568#32) (by decide) (by decide) (by decide)
  have hpres1 : c1P1TablePreserves im0 im1 :=
    c1P1TablePreserves_trans (c1P1TablePreserves_of_word hag0a (by decide))
      (c1P1TablePreserves_of_word hag1 (by decide))
  let cmd : W32 := ((entry &&& 0x3f#32) <<< 2) ||| 3#32
  have hent1 : im1.readWord ((c1Sp + 572#32).extractLsb' 2 10) = entry :=
    (hpres1 _ (Or.inr (Or.inr (Or.inr (by decide))))).trans hentRd
  obtain ⟨c0A, tr0, hcm0, hblk0, hpc0, hnt0, hnp0, h11_0, hsp0⟩ :=
    run_blk cert_c1LoadPre hpc hnt hnp hld (imF := im1)
      (P := fun c => getSReg c .x11 = cmd ∧ getSReg c .x2 = c1Sp)
      (pre_sw hsp (i64w 560 560#32) h560S fun _ =>
        pre_sw (by sreg; exact hsp) (i64w 568 568#32) h568S fun _ =>
        pre_lw (by sreg; exact hsp) (i64w 572 572#32) h572L fun _ =>
          ⟨trivial, trivial, trivial, trivial, trivial⟩)
      (ev_sw hsp h13 (i64w 560 560#32) <|
        ev_sw (by sreg; exact hsp) (gr_x0 _) (i64w 568 568#32) <|
        ev_lw (by sreg; exact hsp) (i64w 572 572#32) hent1 <|
        ev_andi (by sreg) (by rw [i64w 63 63#32]) <|
        ev_slli (by sreg) (by rw [i64n 2 2]) <|
        ev_ori (v := cmd) (by sreg) (by rw [i64w 3 3#32]) <|
        ev_push (v := cmd) (by sreg) <|
        ev_done ⟨by sreg, by sreg; exact hsp⟩)
  have hcmdIdx : (cmd.ushiftRight 2) &&& 31#32 = entry &&& 31#32 :=
    c1_cmd_idx entry 3#32 (Or.inr rfl)
  have hjG := coreIoExec_jal_tgt 1 0x6f2 .x1 (relI64 0x4c8 0x6f2) 2 0x4c8#32 0x6f4#32
    cert_c1LoadGetX (by decide) (by decide) (by decide) c0A im1 (hpc0.trans (by decide)) hnt0 hnp0
      hld1
  let cJG := { setSReg c0A .x1 0x6f4#32 with pc := 0x4c8#32 }
  obtain ⟨trG, cG, hcmG, hexG, hpcG, hntG, hnpG, h11G, hspG, _⟩ :=
    c1_get_x_ptr_exec cJG im1 cmd 0x6f4#32 (by rw [hcmdIdx]; exact hidx) rfl
      ((setSReg_trapped ..).trans hnt0) ((setSReg_pendingWb ..).trans hnp0) hld1
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans hsp0)
      ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h11_0)
  rw [hcmdIdx] at h11G
  let idx := (entry &&& 31#32).toNat
  let xPtr : W32 := if idx < 16 then w32 (0x08c4 + 32 * idx) else c1Slot (5 + (idx - 16))
  let x2 := c1XTableWord tblXQ idx hidx
  have htbl1 : ∀ j : Fin 4, readWords im1 (c1Slot (5 + j.val)) 8 = tblXQ j :=
    c1_tblXQ_read_of_pres hpres1 htbl
  obtain ⟨hxRd1, hx4, hxHi⟩ := c1_xPtr_read hld1 htbl1 idx hidx
  have hx2L : x2.length = 8 := by
    dsimp only [x2]
    rw [← hxRd1, readWords_length]
  obtain ⟨cCpA, trCpA, hcmCpA, hblkCpA, hpcCpA, hntCpA, hnpCpA, h10CpA, h11CpA, h2CpA⟩ :=
    run_blk cert_c1LoadCpA hpcG hntG hnpG hld1
      (P := fun c => getSReg c .x10 = c1Slot 0 ∧ getSReg c .x11 = xPtr ∧ getSReg c .x2 = c1Sp)
      ⟨trivial, trivial⟩
      (ev_add (v := c1Slot 0) (gr_x0 _) hspG (by decide) <|
        ev_done ⟨by sreg, by sreg; exact h11G, by sreg; exact hspG⟩)
  have hjCp := coreIoExec_jal_tgt 1 0x6f6 .x1 (relI64 0x4b8 0x6f6) 2 0x4b8#32 0x6f8#32
    cert_c1LoadCpJ (by decide) (by decide) (by decide) cCpA im1 (hpcCpA.trans (by decide)) hntCpA
      hnpCpA hld1
  let cJCp := { setSReg cCpA .x1 0x6f8#32 with pc := 0x4b8#32 }
  obtain ⟨trCp, cCp, im2, hcmCp, hexCp, hpcCp, hntCp, hnpCp, hld2, hag2, hxRd2, hfrCp⟩ :=
    c1_copy8_exec cJCp im1 (c1Slot 0) xPtr 0x6f8#32 x2 hx2L rfl
      ((setSReg_trapped ..).trans hntCpA) ((setSReg_pendingWb ..).trans hnpCpA) hld1
      ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h10CpA)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h11CpA)
      hx4 hxHi hxRd1 (by decide) (by decide) (by decide) (c1_xPtr_disj0 idx hidx)
  have hspCp : getSReg cCp .x2 = c1Sp :=
    (hfrCp .x2 (by decide) (by decide) (by decide) (by decide)).trans <|
      (getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h2CpA
  obtain ⟨cPsA, trPsA, hcmPsA, hblkPsA, hpcPsA, hntPsA, hnpPsA, h10PsA, h2PsA⟩ :=
    run_blk cert_c1LoadPsA hpcCp hntCp hnpCp hld2
      (P := fun c => getSReg c .x10 = c1Slot 0 ∧ getSReg c .x2 = c1Sp)
      ⟨trivial, trivial⟩
      (ev_add (v := c1Slot 0) (gr_x0 _) hspCp (by decide) <|
        ev_done ⟨by sreg, by sreg; exact hspCp⟩)
  have hjPs := coreIoExec_jal_tgt 1 0x6fa .x1 (relI64 0x494 0x6fa) 2 0x494#32 0x6fc#32
    cert_c1LoadPsJ (by decide) (by decide) (by decide) cPsA im2 (hpcPsA.trans (by decide)) hntPsA
      hnpPsA hld2
  let cJPs := { setSReg cPsA .x1 0x6fc#32 with pc := 0x494#32 }
  obtain ⟨trPs, cPs, hcmPs, hexPs, hpcPs, hntPs, hnpPs, hfrPs⟩ :=
    c1_push8_x16_exec cJPs im2 (c1Slot 0) 0x6fc#32 x2 hx2L rfl
      ((setSReg_trapped ..).trans hntPsA) ((setSReg_pendingWb ..).trans hnpPsA) hld2
      ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h10PsA)
      (by decide) (by decide) hxRd2
  have hspPs : getSReg cPs .x2 = c1Sp :=
    (hfrPs .x2 (by decide)).trans <| (getSReg_with_pc ..).trans <|
      (getSReg_setSReg_ne _ (by decide) _).trans h2PsA
  have hjBk := coreIoExec_jal_tgt 1 0x6fc .x0 (relI64 0x652 0x6fc) 2 0x652#32 0x6fe#32
    cert_c1LoadBack (by decide) (by decide) (by decide) cPs im2 hpcPs hntPs hnpPs hld2
  have hrun := ct (ct (ct (ct (ct (ct (ct (ct hblk0 hjG) hexG) hblkCpA) hjCp) hexCp) hblkPsA)
    hjPs) hexPs |> fun h => ct h hjBk
  refine ⟨_, { setSReg cPs .x0 0x6fe#32 with pc := 0x652#32 }, im2, ?_, hrun, rfl,
    (setSReg_trapped ..).trans hntPs, (setSReg_pendingWb ..).trans hnpPs, hld2,
    (getSReg_with_pc ..).trans hspPs, hxRd2,
    by
      rw [hag2 _ (Or.inr (by decide)), hag1 _ (Or.inl (by decide))]
      exact WordMem.readWord_writeWord_same ..,
    by
      rw [hag2 _ (Or.inr (by decide))]
      exact WordMem.readWord_writeWord_same ..,
    c1P1TablePreserves_trans hpres1 (c1P1TablePreserves_of_agree_lo hag2 (by decide))⟩
  simp only [commProj_append, hcm0, hcmG, hcmCpA, hcmCp, hcmPsA, hcmPs, commProj, BioIoOp.isComm,
    Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil, List.append_assoc,
    c1LoadBodyComm, cmd, x2]
  rfl

/-! ## 6. `.Lc1_do_madd` (`0x6fe..0x652`) -/

private noncomputable def c1MaddPreOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x6fe, .lw .x11 .x2 572, 4), (0x702, .imm .andi .x11 .x11 63, 4),
   (0x706, .imm .slli .x11 .x11 2, 2), (0x708, .imm .ori .x11 .x11 2, 4),
   (0x70c, .fifoPush 0 .x11, 2)]
private noncomputable def c1MaddW2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x720, .lw .x11 .x2 544, 4), (0x724, .lwFifo 0 .x11 0, 4),
   (0x728, .lwFifo 0 .x11 4, 4), (0x72c, .lwFifo 0 .x11 8, 4),
   (0x730, .imm .addi .x12 .x2 32, 2)]
private noncomputable def c1MaddStatOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x73a, .fifoPop .x13 0, 2), (0x73c, .imm .addi .x14 .x0 1, 2)]
private noncomputable def c1MaddInfOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x76c, .imm .addi .x13 .x0 1, 2), (0x76e, .sw .x13 .x2 568, 4)]
private theorem cert_c1MP : decodeMegaBlock 1 0x6fe 5 = some c1MaddPreOps := by decide
private theorem cert_c1MGX : checkJalAt 1 0x70e .x1 (relI64 0x4c8 0x70e) 2 = true := by decide
private theorem cert_c1MSv :
    decodeMegaBlock 1 0x710 1 = some [(0x710, .sw .x11 .x2 544, 4)] := by decide
private theorem cert_c1MW1W : checkJalAt 1 0x714 .x1 (relI64 0x438 0x714) 2 = true := by decide
private theorem cert_c1MW1M : checkJalAt 1 0x716 .x1 (relI64 0x218 0x716) 2 = true := by decide
private theorem cert_c1MW2W : checkJalAt 1 0x718 .x1 (relI64 0x438 0x718) 2 = true := by decide
private theorem cert_c1MW2S :
    decodeMegaBlock 1 0x71a 1 = some [(0x71a, .imm .addi .x10 .x2 32, 2)] := by decide
private theorem cert_c1MW2P : checkJalAt 1 0x71c .x1 (relI64 0x470 0x71c) 2 = true := by decide
private theorem cert_c1MW2A : checkJalAt 1 0x71e .x1 (relI64 0x444 0x71e) 2 = true := by decide
private theorem cert_c1MW2B : decodeMegaBlock 1 0x720 5 = some c1MaddW2Ops := by decide
private theorem cert_c1MW2ND : checkJalAt 1 0x732 .x1 (relI64 0x254 0x732) 2 = true := by decide
private theorem cert_c1MW3W : checkJalAt 1 0x734 .x1 (relI64 0x438 0x734) 2 = true := by decide
private theorem cert_c1MW3M : checkJalAt 1 0x736 .x1 (relI64 0x218 0x736) 2 = true := by decide
private theorem cert_c1MStW : checkJalAt 1 0x738 .x1 (relI64 0x438 0x738) 2 = true := by decide
private theorem cert_c1MStPop : decodeMegaBlock 1 0x73a 2 = some c1MaddStatOps := by decide
private theorem cert_c1MBrDbl : checkBranchAt 1 0x73e 0 .x13 .x14 42 4 = true := by decide
private theorem cert_c1MBrInf : checkBranchAt 1 0x742 1 .x13 .x0 42 2 = true := by decide
private theorem cert_c1MW4M : checkJalAt 1 0x744 .x1 (relI64 0x218 0x744) 2 = true := by decide
private theorem cert_c1MW5W : checkJalAt 1 0x746 .x1 (relI64 0x438 0x746) 2 = true := by decide
private theorem cert_c1MW5M : checkJalAt 1 0x748 .x1 (relI64 0x218 0x748) 2 = true := by decide
private theorem cert_c1MW5P19S :
    decodeMegaBlock 1 0x74a 1 = some [(0x74a, .imm .addi .x10 .x2 32, 2)] := by decide
private theorem cert_c1MW5P19J : checkJalAt 1 0x74c .x1 (relI64 0x44c 0x74c) 2 = true := by decide
private theorem cert_c1MW5PsS :
    decodeMegaBlock 1 0x74e 1 = some [(0x74e, .imm .addi .x10 .x2 32, 2)] := by decide
private theorem cert_c1MW5PsJ : checkJalAt 1 0x750 .x1 (relI64 0x494 0x750) 2 = true := by decide
private theorem cert_c1MW6W : checkJalAt 1 0x752 .x1 (relI64 0x438 0x752) 2 = true := by decide
private theorem cert_c1MW6M : checkJalAt 1 0x754 .x1 (relI64 0x218 0x754) 2 = true := by decide
private theorem cert_c1MW6P19S :
    decodeMegaBlock 1 0x756 1 = some [(0x756, .imm .addi .x10 .x2 32, 2)] := by decide
private theorem cert_c1MW6P19J : checkJalAt 1 0x758 .x1 (relI64 0x44c 0x758) 2 = true := by decide
private theorem cert_c1MW6PsS :
    decodeMegaBlock 1 0x75a 1 = some [(0x75a, .imm .addi .x10 .x2 32, 2)] := by decide
private theorem cert_c1MW6PsJ : checkJalAt 1 0x75c .x1 (relI64 0x494 0x75c) 2 = true := by decide
private theorem cert_c1MFinW : checkJalAt 1 0x75e .x1 (relI64 0x438 0x75e) 2 = true := by decide
private theorem cert_c1MFinS :
    decodeMegaBlock 1 0x760 1 = some [(0x760, .bin .add .x10 .x0 .x2, 2)] := by decide
private theorem cert_c1MFinP : checkJalAt 1 0x762 .x1 (relI64 0x470 0x762) 2 = true := by decide
private theorem cert_c1MFinA : checkJalAt 1 0x764 .x1 (relI64 0x444 0x764) 2 = true := by decide
private theorem cert_c1MCBk : checkJalAt 1 0x766 .x0 (relI64 0x652 0x766) 2 = true := by decide
private theorem cert_c1MDblJ : checkJalAt 1 0x768 .x1 (relI64 0x7a4 0x768) 2 = true := by decide
private theorem cert_c1MDblBk : checkJalAt 1 0x76a .x0 (relI64 0x652 0x76a) 2 = true := by decide
private theorem cert_c1MInfB : decodeMegaBlock 1 0x76c 2 = some c1MaddInfOps := by decide
private theorem cert_c1MInfA : checkJalAt 1 0x772 .x1 (relI64 0x444 0x772) 2 = true := by decide
private theorem cert_c1MInfBk : checkJalAt 1 0x774 .x0 (relI64 0x652 0x774) 2 = true := by decide

private theorem c1_madd_status_exec (c0 : CSt) (im0 : Imem) (accX : L32) (resp : C1MaddResp)
    (haccL : accX.length = 8) (haccLt : words32Nat accX < p256) (hrv : resp.valid)
    (haccRd : readWords im0 (c1Slot 0) 8 = accX)
    (hinf0 : im0.readWord ((c1Sp + 568#32).extractLsb' 2 10) = 0#32)
    (hpc : c0.pc = 0x73a#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp) :
    let (comm, acc1, isInf1) := c1MaddRespSpec accX resp
    ∃ tr c1 im1,
      commProj tr = comm ∧
      CoreIoExec 1 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = 0x652#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
      getSReg c1 .x2 = c1Sp ∧ readWords im1 (c1Slot 0) 8 = acc1 ∧
      im1.readWord ((c1Sp + 560#32).extractLsb' 2 10) =
        im0.readWord ((c1Sp + 560#32).extractLsb' 2 10) ∧
      im1.readWord ((c1Sp + 568#32).extractLsb' 2 10) = (if isInf1 then 1#32 else 0#32) ∧
      c1P1TablePreserves im0 im1 := by
  have h568S : isMegaStackWordAddr 1 (c1Sp + 568#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  let cSt (stW : W32) : CSt := stepC (stepC c0 .x13 stW 2) .x14 1#32 2
  have hpop : ∀ (stW : W32),
      CoreIoExec 1 [(0x73a#32, .fifoPop 0 stW), (0x73c#32, .pure)]
        (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = cSt stW ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      (cSt stW).pc = 0x73e#32 ∧ (cSt stW).trapped = false ∧ (cSt stW).pendingWb = none ∧
      getSReg (cSt stW) .x13 = stW ∧ getSReg (cSt stW) .x14 = 1#32 ∧
      getSReg (cSt stW) .x2 = c1Sp := by
    intro stW
    have hevV : ∀ v, evalMegaBlock c1MaddStatOps (setSReg c0 .x13 v) im0 [stW] =
        (cSt stW, im0, [], [(0x73a#32, .fifoPop 0 stW), (0x73c#32, .pure)]) := fun v => by
      have h1 : { setSReg (setSReg c0 .x13 v) .x13 stW with
          pc := (setSReg c0 .x13 v).pc + 2#32 } = stepC c0 .x13 stW 2 := by
        unfold stepC
        rw [c1_setSReg_x13_overwrite, setSReg_pc]
      have h2 : evalMegaBlock [(0x73c, .imm .addi .x14 .x0 1, 2)] (stepC c0 .x13 stW 2) im0 [] =
          (cSt stW, im0, [], [(0x73c#32, .pure)]) :=
        eval_cons (by unfold cSt stepC; rfl) rfl
      rw [← h1] at h2
      exact eval_cons rfl h2
    have hex : CoreIoExec 1 [(0x73a#32, .fifoPop 0 stW), (0x73c#32, .pure)]
        (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = cSt stW ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) := by
      apply CoreIoExec.elim_x13
      intro v
      have h1 := coreIoExec_of_megaBlock 1 2 0x73a c1MaddStatOps cert_c1MStPop
        (setSReg c0 .x13 v) im0 [stW] ((setSReg_pc ..).trans hpc)
        ((setSReg_trapped ..).trans hnt) ((setSReg_pendingWb ..).trans hnp) hld
        ⟨List.cons_ne_nil _ _, trivial, trivial⟩
      rw [hevV v] at h1
      exact h1
    have hpcSt : (cSt stW).pc = 0x73e#32 := by
      have h := evalMegaBlock_pc c1MaddStatOps (setSReg c0 .x13 0#32) im0 [stW]
      rw [hevV 0#32, setSReg_pc, hpc] at h
      exact h.trans (by decide)
    exact ⟨hex, hpcSt, by unfold cSt stepC; exact hnt, by unfold cSt stepC; exact hnp,
      by dsimp only [cSt]; sreg, by dsimp only [cSt]; sreg, by dsimp only [cSt]; sreg; exact hsp⟩
  cases resp with
  | dbl d =>
    dsimp only [c1MaddRespSpec]
    obtain ⟨hexP, hpcP, hntP, hnpP, h13P, h14P, hspP⟩ := hpop 1#32
    have hbr := coreIoExec_branch_tgt 1 0x73e 0 .x13 .x14 42 4 0x768#32 0x742#32 cert_c1MBrDbl
      (by decide) (by decide) (by decide) (cSt 1#32) im0 hpcP hntP hnpP hld
    have hcT : branchCond 0 (getSReg (cSt 1#32) .x13) (getSReg (cSt 1#32) .x14) = true := by
      rw [h13P, h14P]
      rfl
    let cD0 := { cSt 1#32 with pc := 0x768#32 }
    have hbr' : CoreIoExec 1 [(0x73e#32, .pure)] (fun c im => c = cSt 1#32 ∧ im = im0)
        (fun c im => c = cD0 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) := by simpa [hcT, cD0] using hbr
    have hjD := coreIoExec_jal_tgt 1 0x768 .x1 (relI64 0x7a4 0x768) 2 0x7a4#32 0x76a#32
      cert_c1MDblJ (by decide) (by decide) (by decide) cD0 im0 rfl hntP hnpP hld
    let cJD := { setSReg cD0 .x1 0x76a#32 with pc := 0x7a4#32 }
    obtain ⟨trD, cD, imD, hcmD, hexD, hpcD, hntD, hnpD, hldD, hspD, haccD, hpresD⟩ :=
      c1_dbl_body_exec cJD im0 0x76a#32 accX d.w1aHi d.w1b d.z2 d.xPlusZ2 d.y1 d.w3Res d.x3
        d.y0 d.x3New haccL haccLt hrv.1 hrv.2.1 hrv.2.2.1 hrv.2.2.2.1 hrv.2.2.2.2.1
        hrv.2.2.2.2.2.1 hrv.2.2.2.2.2.2.1 hrv.2.2.2.2.2.2.2.1 hrv.2.2.2.2.2.2.2.2.1
        hrv.2.2.2.2.2.2.2.2.2.1 hrv.2.2.2.2.2.2.2.2.2.2.1 hrv.2.2.2.2.2.2.2.2.2.2.2.1
        hrv.2.2.2.2.2.2.2.2.2.2.2.2.1 haccRd rfl
        ((setSReg_trapped ..).trans hntP) ((setSReg_pendingWb ..).trans hnpP) hld
        ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans <|
          (getSReg_with_pc ..).trans hspP)
        ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
    have hjB := coreIoExec_jal_tgt 1 0x76a .x0 (relI64 0x652 0x76a) 2 0x652#32 0x76c#32
      cert_c1MDblBk (by decide) (by decide) (by decide) cD imD hpcD hntD hnpD hldD
    have hrun := ct ((ct (ct hexP hbr') hjD).trans
      (hexD.conseq (fun c im h => ⟨⟨_, h.1.trans (c1_setSReg_x13_self _).symm⟩, h.2.1⟩)
        (fun _ _ h => h))) hjB
    refine ⟨_, { setSReg cD .x0 0x76c#32 with pc := 0x652#32 }, imD, ?_, hrun, rfl,
      (setSReg_trapped ..).trans hntD, (setSReg_pendingWb ..).trans hnpD, hldD,
      (getSReg_with_pc ..).trans hspD, haccD, hpresD _ (by decide) (by decide),
      by
        rw [hpresD _ (by decide) (by decide), hinf0]
        rfl, c1P1TablePreserves_of_dbl hpresD⟩
    simp only [commProj_append, hcmD, commProj, BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte,
      List.append_nil]
  | inf =>
    dsimp only [c1MaddRespSpec]
    obtain ⟨hexP, hpcP, hntP, hnpP, h13P, h14P, hspP⟩ := hpop 2#32
    have hbr1 := coreIoExec_branch_tgt 1 0x73e 0 .x13 .x14 42 4 0x768#32 0x742#32 cert_c1MBrDbl
      (by decide) (by decide) (by decide) (cSt 2#32) im0 hpcP hntP hnpP hld
    have hc1F : branchCond 0 (getSReg (cSt 2#32) .x13) (getSReg (cSt 2#32) .x14) = false := by
      rw [h13P, h14P]
      rfl
    let cB2 := { cSt 2#32 with pc := 0x742#32 }
    have hbr1' : CoreIoExec 1 [(0x73e#32, .pure)] (fun c im => c = cSt 2#32 ∧ im = im0)
        (fun c im => c = cB2 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) := by simpa [hc1F, cB2] using hbr1
    have hbr2 := coreIoExec_branch_tgt 1 0x742 1 .x13 .x0 42 2 0x76c#32 0x744#32 cert_c1MBrInf
      (by decide) (by decide) (by decide) cB2 im0 rfl hntP hnpP hld
    have hc2T : branchCond 1 (getSReg cB2 .x13) (getSReg cB2 .x0) = true := by
      rw [getSReg_with_pc, h13P, gr_x0]
      rfl
    let cI0 := { cB2 with pc := 0x76c#32 }
    have hbr2' : CoreIoExec 1 [(0x742#32, .pure)] (fun c im => c = cB2 ∧ im = im0)
        (fun c im => c = cI0 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) := by simpa [hc2T, cI0] using hbr2
    let imI := im0.writeWord ((c1Sp + 568#32).extractLsb' 2 10) 1#32
    have hspI0 : getSReg cI0 .x2 = c1Sp := (getSReg_with_pc ..).trans
      ((getSReg_with_pc ..).trans hspP)
    obtain ⟨cI, trI, hcmI, hblkI, hpcI, hntI, hnpI, hspI⟩ :=
      run_blk cert_c1MInfB (c := cI0) rfl hntP hnpP hld (imF := imI)
        (P := fun c => getSReg c .x2 = c1Sp)
        (pre_addi (v := 1#32) (gr_x0 _) (by decide) <|
          pre_sw (by sreg; exact hspI0) (i64w 568 568#32) h568S fun _ => trivial)
        (ev_addi (v := 1#32) (gr_x0 _) (by decide) <|
          ev_sw (by sreg; exact hspI0) (by sreg) (i64w 568 568#32) <|
          ev_done (by sreg; exact hspI0))
    have hldI : MegaImemLoaded 1 imI := megaImemLoaded_writeWord_stack hld h568S
    have hagI : imemAgreeOutside im0 imI 1022 1023 :=
      imemAgreeOutside_writeWord_addr (a := c1Sp + 568#32) (by decide) (by decide) (by decide)
    obtain ⟨trA, cA, hcmA, hexA, hpcA, hntA, hnpA, hspA, _⟩ :=
      c1_call_ack_exec 0x772 cert_c1MInfA (by decide) (by decide) cI imI
        (hpcI.trans (by decide)) hntI hnpI hldI hspI
    have hjB := coreIoExec_jal_tgt 1 0x774 .x0 (relI64 0x652 0x774) 2 0x652#32 0x776#32
      cert_c1MInfBk (by decide) (by decide) (by decide) cA imI hpcA hntA hnpA hldI
    have hrun := ct ((ct (ct (ct hexP hbr1') hbr2') hblkI).trans
      (hexA.conseq (fun c im h => ⟨⟨_, h.1.trans (c1_setSReg_x13_self _).symm⟩, h.2.1⟩)
        (fun _ _ h => h))) hjB
    refine ⟨_, { setSReg cA .x0 0x776#32 with pc := 0x652#32 }, imI, ?_, hrun, rfl,
      (setSReg_trapped ..).trans hntA, (setSReg_pendingWb ..).trans hnpA, hldI,
      (getSReg_with_pc ..).trans hspA,
      by rw [readWords_eq_of_agreeOutside hagI (by decide) (by decide) (Or.inl (by decide)),
        haccRd],
      hagI _ (Or.inl (by decide)), by rw [WordMem.readWord_writeWord_same]; rfl,
      c1P1TablePreserves_of_word hagI (by decide)⟩
    simp only [commProj_append, hcmI, hcmA, commProj, BioIoOp.isComm, Bool.false_eq_true,
      ↓reduceIte, List.append_nil]
    rfl
  | cont w4aHi w4b w5aHi w5b w5F3 w6aHi w6b w6F3 x3New =>
    dsimp only [c1MaddRespSpec]
    rcases hrv with ⟨hw4a, hw4b, hw5a, hw5b, hw5f, hw6a, hw6b, hw6f, hx3n, _⟩
    obtain ⟨hexP, hpcP, hntP, hnpP, h13P, h14P, hspP⟩ := hpop 0#32
    have hbr1 := coreIoExec_branch_tgt 1 0x73e 0 .x13 .x14 42 4 0x768#32 0x742#32 cert_c1MBrDbl
      (by decide) (by decide) (by decide) (cSt 0#32) im0 hpcP hntP hnpP hld
    have hc1F : branchCond 0 (getSReg (cSt 0#32) .x13) (getSReg (cSt 0#32) .x14) = false := by
      rw [h13P, h14P]
      rfl
    let cB2 := { cSt 0#32 with pc := 0x742#32 }
    have hbr1' : CoreIoExec 1 [(0x73e#32, .pure)] (fun c im => c = cSt 0#32 ∧ im = im0)
        (fun c im => c = cB2 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) := by simpa [hc1F, cB2] using hbr1
    have hbr2 := coreIoExec_branch_tgt 1 0x742 1 .x13 .x0 42 2 0x76c#32 0x744#32 cert_c1MBrInf
      (by decide) (by decide) (by decide) cB2 im0 rfl hntP hnpP hld
    have hc2F : branchCond 1 (getSReg cB2 .x13) (getSReg cB2 .x0) = false := by
      rw [getSReg_with_pc, h13P, c1_getSReg_x0]
      rfl
    let c4 := { cB2 with pc := 0x744#32 }
    have hbr2' : CoreIoExec 1 [(0x742#32, .pure)] (fun c im => c = cB2 ∧ im = im0)
        (fun c im => c = c4 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) := by simpa [hc2F, c4] using hbr2
    -- Wave 4: mul
    obtain ⟨trM4, cM4, im4, hcmM4, hexM4, hpcM4, hntM4, hnpM4, hld4, hspM4, hag4⟩ :=
      c1_call_slave_mul_x13_exec 0x744 cert_c1MW4M (by decide) (by decide) c4 im0 w4aHi w4b
        hw4a hw4b rfl hntP hnpP hld (by simp only [c4, cB2, getSReg_with_pc, hspP])
    -- Wave 5: wait + mul + pop19 slot1 + push16 slot1
    obtain ⟨trW5, cW5, hcmW5, hexW5, hpcW5, hntW5, hnpW5, hspW5, _⟩ :=
      c1_call_wait_exec 0x746 cert_c1MW5W (by decide) (by decide) cM4 im4 hpcM4 hntM4 hnpM4 hld4
        hspM4
    obtain ⟨trM5, cM5, im5, hcmM5, hexM5, hpcM5, hntM5, hnpM5, hld5, hspM5, hag5⟩ :=
      c1_call_slave_mul_x13_exec 0x748 cert_c1MW5M (by decide) (by decide) cW5 im4 w5aHi w5b
        hw5a hw5b hpcW5 hntW5 hnpW5 hld4 hspW5
    obtain ⟨trP5, cP5, im5b, hcmP5, hexP5, hpcP5, hntP5, hnpP5, hld5b, hspP5, hag5b, hrd5b⟩ :=
      c1_call_pop19_slot_exec 0x74a 1 (by decide) 32 (by decide) cert_c1MW5P19S cert_c1MW5P19J
        (by decide) (by decide) cM5 im5 w5F3 hw5f hpcM5 hntM5 hnpM5 hld5 hspM5
    obtain ⟨trPs5, cPs5, hcmPs5, hexPs5, hpcPs5, hntPs5, hnpPs5, hspPs5⟩ :=
      c1_call_push16_slot_exec 0x74e 1 (by decide) 32 (by decide) cert_c1MW5PsS cert_c1MW5PsJ
        (by decide) (by decide) cP5 im5b w5F3 hw5f hrd5b hpcP5 hntP5 hnpP5 hld5b hspP5
    -- Wave 6: wait + mul + pop19 slot1 + push16 slot1 + wait_pop16_ack slot0 + j 0x652
    obtain ⟨trW6, cW6, hcmW6, hexW6, hpcW6, hntW6, hnpW6, hspW6, _⟩ :=
      c1_call_wait_exec 0x752 cert_c1MW6W (by decide) (by decide) cPs5 im5b hpcPs5 hntPs5 hnpPs5
        hld5b hspPs5
    obtain ⟨trM6, cM6, im6, hcmM6, hexM6, hpcM6, hntM6, hnpM6, hld6, hspM6, hag6⟩ :=
      c1_call_slave_mul_x13_exec 0x754 cert_c1MW6M (by decide) (by decide) cW6 im5b w6aHi w6b
        hw6a hw6b hpcW6 hntW6 hnpW6 hld5b hspW6
    obtain ⟨trP6, cP6, im6b, hcmP6, hexP6, hpcP6, hntP6, hnpP6, hld6b, hspP6, hag6b, hrd6b⟩ :=
      c1_call_pop19_slot_exec 0x756 1 (by decide) 32 (by decide) cert_c1MW6P19S cert_c1MW6P19J
        (by decide) (by decide) cM6 im6 w6F3 hw6f hpcM6 hntM6 hnpM6 hld6 hspM6
    obtain ⟨trPs6, cPs6, hcmPs6, hexPs6, hpcPs6, hntPs6, hnpPs6, hspPs6⟩ :=
      c1_call_push16_slot_exec 0x75a 1 (by decide) 32 (by decide) cert_c1MW6PsS cert_c1MW6PsJ
        (by decide) (by decide) cP6 im6b w6F3 hw6f hrd6b hpcP6 hntP6 hnpP6 hld6b hspP6
    obtain ⟨trFin, cFin, im7, hcmFin, hexFin, hpcFin, hntFin, hnpFin, hld7, hspFin, hag7, hx3Rd⟩ :=
      c1_call_wait_pop16_ack_exec 0x75e 0 (by decide) (.bin .add .x10 .x0 .x2)
        cert_c1MFinW (by decide) (by decide) cert_c1MFinS cert_c1MFinP (by decide) (by decide)
        cert_c1MFinA (by decide) (by decide) (c1_setup_mvsp_ok 0x760 (by decide))
        cPs6 im6b x3New hx3n hpcPs6 hntPs6 hnpPs6 hld6b hspPs6
    have hjB := coreIoExec_jal_tgt 1 0x766 .x0 (relI64 0x652 0x766) 2 0x652#32 0x768#32
      cert_c1MCBk (by decide) (by decide) (by decide) cFin im7 hpcFin hntFin hnpFin hld7
    have hhi920 : ∀ w : BitVec 10, 920 ≤ w.toNat → im7.readWord w = im0.readWord w := fun w hw => by
      have h0 : (c1Slot 0).toNat / 4 + 8 = 888 := by decide
      have h1 : (c1Slot 1).toNat / 4 + 8 = 896 := by decide
      have hs : c1Sp.toNat / 4 = 880 := by decide
      rw [hag7 w (Or.inr (by lia)), hag6b w (Or.inr (by lia)), hag6 w (Or.inr (by lia)),
        hag5b w (Or.inr (by lia)), hag5 w (Or.inr (by lia)), hag4 w (Or.inr (by lia))]
    have hs1 := ((((hexP.trans (hbr1'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hbr2'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexM4.conseq (fun c im h => ⟨⟨_, h.1.trans (c1_setSReg_x13_self _).symm⟩, h.2.1⟩)
        (fun _ _ h => h))).trans
      (hexW5.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans hexM5
    have hs2 := ((((hs1.trans (hexP5.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexPs5.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexW6.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans hexM6).trans
      (hexP6.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
    have hrun := ((hs2.trans (hexPs6.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexFin.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hjB.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
    refine ⟨_, { setSReg cFin .x0 0x768#32 with pc := 0x652#32 }, im7, ?_, hrun, rfl,
      by simp only [setSReg_trapped, hntFin], by simp only [setSReg_pendingWb, hnpFin], hld7,
      by
        rw [getSReg_with_pc]
        exact hspFin, hx3Rd, hhi920 _ (by decide),
      by rw [hhi920 _ (by decide), hinf0]; rfl, fun w hw => hhi920 w (by lia)⟩
    simp only [commProj_append, hcmM4, hcmW5, hcmM5, hcmP5, hcmPs5, hcmW6, hcmM6, hcmP6, hcmPs6,
      hcmFin, show commProj [(0x73a#32, .fifoPop 0 0#32), (0x73c#32, .pure)] =
        [.fifoPop 0 0#32] from rfl,
      show commProj [(0x73e#32, .pure)] = [] from rfl,
      show commProj [(0x742#32, .pure)] = [] from rfl,
      show commProj [(0x766#32, .pure)] = [] from rfl,
      List.nil_append, List.append_nil, List.append_assoc]

theorem c1_do_madd_exec (c0 : CSt) (im0 : Imem) (tblXQ : Fin 4 → L32)
    (entry : W32) (accX : L32) (m : C1MaddData)
    (htbl : ∀ j : Fin 4, readWords im0 (c1Slot (5 + j.val)) 8 = tblXQ j)
    (hidx : (entry &&& 31#32).toNat < 20)
    (haccL : accX.length = 8) (haccLt : words32Nat accX < p256) (hmv : m.valid)
    (haccRd : readWords im0 (c1Slot 0) 8 = accX)
    (hinf0 : im0.readWord ((c1Sp + 568#32).extractLsb' 2 10) = 0#32)
    (hentRd : im0.readWord ((c1Sp + 572#32).extractLsb' 2 10) = entry)
    (hpc : c0.pc = 0x6fe#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp) :
    let x2 := c1XTableWord tblXQ (entry &&& 31#32).toNat hidx
    let (comm, acc1, isInf1) := c1MaddBodySpec entry x2 accX m
    ∃ tr c1 im1,
      commProj tr = comm ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = 0x652#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
      getSReg c1 .x2 = c1Sp ∧ readWords im1 (c1Slot 0) 8 = acc1 ∧
      im1.readWord ((c1Sp + 560#32).extractLsb' 2 10) =
        im0.readWord ((c1Sp + 560#32).extractLsb' 2 10) ∧
      im1.readWord ((c1Sp + 568#32).extractLsb' 2 10) = (if isInf1 then 1#32 else 0#32) ∧
      c1P1TablePreserves im0 im1 := by
  dsimp only [c1MaddBodySpec]
  have h544S : isMegaStackWordAddr 1 (c1Sp + 544#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have h544L : isLocalWordAddr (c1Sp + 544#32) := isMegaStackWordAddr_local h544S
  have h572L : isLocalWordAddr (c1Sp + 572#32) := by refine ⟨?_, ?_⟩ <;> decide
  let cmd : W32 := ((entry &&& 0x3f#32) <<< 2) ||| 2#32
  obtain ⟨c0A, tr0, hcm0, hblk0, hpc0, hnt0, hnp0, h11_0, hsp0⟩ :=
    run_blk cert_c1MP hpc hnt hnp hld
      (P := fun c => getSReg c .x11 = cmd ∧ getSReg c .x2 = c1Sp)
      (pre_lw hsp (i64w 572 572#32) h572L fun _ => ⟨trivial, trivial, trivial, trivial, trivial⟩)
      (ev_lw hsp (i64w 572 572#32) hentRd <|
        ev_andi (by sreg) (by rw [i64w 63 63#32]) <|
        ev_slli (by sreg) (by rw [i64n 2 2]) <|
        ev_ori (v := cmd) (by sreg) (by rw [i64w 2 2#32]) <|
        ev_push (v := cmd) (by sreg) <| ev_done ⟨by sreg, by sreg; exact hsp⟩)
  have hcmdIdx : (cmd.ushiftRight 2) &&& 31#32 = entry &&& 31#32 :=
    c1_cmd_idx entry 2#32 (Or.inl rfl)
  have hjG := coreIoExec_jal_tgt 1 0x70e .x1 (relI64 0x4c8 0x70e) 2 0x4c8#32 0x710#32 cert_c1MGX
    (by decide) (by decide) (by decide) c0A im0 (hpc0.trans (by decide)) hnt0 hnp0 hld
  let cJG := { setSReg c0A .x1 0x710#32 with pc := 0x4c8#32 }
  obtain ⟨trG, cG, hcmG, hexG, hpcG, hntG, hnpG, h11G, hspG, _⟩ :=
    c1_get_x_ptr_exec cJG im0 cmd 0x710#32 (by rw [hcmdIdx]; exact hidx) rfl
      ((setSReg_trapped ..).trans hnt0) ((setSReg_pendingWb ..).trans hnp0) hld
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans hsp0)
      ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h11_0)
  rw [hcmdIdx] at h11G
  let idx := (entry &&& 31#32).toNat
  let xPtr : W32 := if idx < 16 then w32 (0x08c4 + 32 * idx) else c1Slot (5 + (idx - 16))
  let x2 := c1XTableWord tblXQ idx hidx
  let imSv := im0.writeWord ((c1Sp + 544#32).extractLsb' 2 10) xPtr
  obtain ⟨cSv, trSv, hcmSv, hblkSv, hpcSv, hntSv, hnpSv, hspSv⟩ :=
    run_blk cert_c1MSv hpcG hntG hnpG hld (imF := imSv) (P := fun c => getSReg c .x2 = c1Sp)
      (pre_sw hspG (i64w 544 544#32) h544S fun _ => trivial)
      (ev_sw hspG h11G (i64w 544 544#32) <| ev_done (by sreg; exact hspG))
  have hldSv : MegaImemLoaded 1 imSv := megaImemLoaded_writeWord_stack hld h544S
  have hagSv : imemAgreeOutside im0 imSv 1016 1017 :=
    imemAgreeOutside_writeWord_addr (a := c1Sp + 544#32) (by decide) (by decide) (by decide)
  obtain ⟨trW1, cW1, hcmW1, hexW1, hpcW1, hntW1, hnpW1, hspW1, _⟩ :=
    c1_call_wait_exec 0x714 cert_c1MW1W (by decide) (by decide) cSv imSv
      (hpcSv.trans (by decide)) hntSv hnpSv hldSv hspSv
  obtain ⟨trM1, cM1, im1, hcmM1, hexM1, hpcM1, hntM1, hnpM1, hld1, hspM1, hag1⟩ :=
    c1_call_slave_mul_x13_exec 0x716 cert_c1MW1M (by decide) (by decide) cW1 imSv m.w1aHi m.w1b
      hmv.1 hmv.2.1 hpcW1 hntW1 hnpW1 hldSv hspW1
  obtain ⟨trP2, cP2, im2, hcmP2, hexP2, hpcP2, hntP2, hnpP2, hld2, hspP2, hag2, hz1Rd2⟩ :=
    c1_call_wait_pop16_ack_exec 0x718 1 (by decide) (.imm .addi .x10 .x2 32)
      cert_c1MW2W (by decide) (by decide) cert_c1MW2S cert_c1MW2P (by decide) (by decide)
      cert_c1MW2A (by decide) (by decide) (c1_setup_addi_ok 0x71a 1 32 (by decide) (by decide))
      cM1 im1 m.z1z1 hmv.2.2.1 hpcM1 hntM1 hnpM1 hld1 hspM1
  have hxPtr2 : im2.readWord ((c1Sp + 544#32).extractLsb' 2 10) = xPtr := by
    rw [hag2 _ (Or.inr (by decide)), hag1 _ (Or.inr (by decide))]
    exact WordMem.readWord_writeWord_same ..
  have hpres2 : c1P1TablePreserves im0 im2 :=
    c1P1TablePreserves_trans (c1P1TablePreserves_of_word hagSv (by decide))
      (c1P1TablePreserves_trans (c1P1TablePreserves_of_agree_lo hag1 (by decide))
        (c1P1TablePreserves_of_agree_lo hag2 (by decide)))
  obtain ⟨hxRd2, hx4, hxHi⟩ := c1_xPtr_read hld2 (c1_tblXQ_read_of_pres hpres2 htbl) idx hidx
  have hxRd2' : readWords im2 xPtr 8 = x2 := hxRd2
  have hx4' : xPtr.toNat % 4 = 0 := hx4
  have hxHi' : xPtr.toNat + 32 ≤ 0x1000 := hxHi
  have hx2L : x2.length = 8 := by rw [← hxRd2', readWords_length]
  have hxLoc : ∀ k, k < 3 → isLocalWordAddr (xPtr + w32 (4 * k)) := fun k hk =>
    addr_off_local xPtr (4 * k) (by lia) hx4' (by lia)
  have htk : readWords im2 xPtr 3 = x2.take 3 := by
    have hsp8 := readWords_append im2 xPtr 3 5 (by lia)
    rw [hxRd2'] at hsp8
    simpa [List.take_append_of_le_length, readWords_length] using (congrArg (List.take 3) hsp8).symm
  rcases hxEq : x2.take 3 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩
  all_goals try (have := congrArg List.length hxEq; simp [hx2L] at this)
  have h0' : im2.readWord ((xPtr + 0#32).extractLsb' 2 10) = a0 := by
    have h0 := readWords_getElem im2 xPtr 3 0 (by decide) (by lia)
    have hv : (readWords im2 xPtr 3)[0]'(by rw [readWords_length]; decide) = a0 := by
      simp [htk, hxEq]
    exact h0.symm.trans hv
  have h1' : im2.readWord ((xPtr + 4#32).extractLsb' 2 10) = a1 := by
    have h1 := readWords_getElem im2 xPtr 3 1 (by decide) (by lia)
    have hv : (readWords im2 xPtr 3)[1]'(by rw [readWords_length]; decide) = a1 := by
      simp [htk, hxEq]
    exact h1.symm.trans hv
  have h2' : im2.readWord ((xPtr + 8#32).extractLsb' 2 10) = a2 := by
    have h2 := readWords_getElem im2 xPtr 3 2 (by decide) (by lia)
    have hv : (readWords im2 xPtr 3)[2]'(by rw [readWords_length]; decide) = a2 := by
      simp [htk, hxEq]
    exact h2.symm.trans hv
  obtain ⟨cW2, trW2, hcmW2, hblkW2, hpcW2, hntW2, hnpW2, h2W2, h11W2, h12W2⟩ :=
    run_blk cert_c1MW2B hpcP2 hntP2 hnpP2 hld2
      (P := fun c => getSReg c .x2 = c1Sp ∧ getSReg c .x11 = xPtr ∧ getSReg c .x12 = c1Slot 1)
      (pre_lw_val hspP2 (i64w 544 544#32) h544L hxPtr2 <|
        pre_lwFifo (by sreg) (i64w 0 0#32) (hxLoc 0 (by decide)) <|
        pre_lwFifo (by sreg) (i64w 4 4#32) (hxLoc 1 (by decide)) <|
        pre_lwFifo (by sreg) (i64w 8 8#32) (hxLoc 2 (by decide)) ⟨trivial, trivial⟩)
      (ev_lw hspP2 (i64w 544 544#32) hxPtr2 <|
        ev_lwFifo (by sreg) (i64w 0 0#32) h0' <|
        ev_lwFifo (by sreg) (i64w 4 4#32) h1' <|
        ev_lwFifo (by sreg) (i64w 8 8#32) h2' <|
        ev_addi (v := c1Slot 1) (by sreg; exact hspP2) (by decide) <|
        ev_done ⟨by sreg; exact hspP2, by sreg, by sreg⟩)
  have hjND := coreIoExec_jal_tgt 1 0x732 .x1 (relI64 0x254 0x732) 2 0x254#32 0x734#32
    cert_c1MW2ND (by decide) (by decide) (by decide) cW2 im2 (hpcW2.trans (by decide)) hntW2 hnpW2
      hld2
  let cJND := { setSReg cW2 .x1 0x734#32 with pc := 0x254#32 }
  have hxDrop : readWords im2 (xPtr + 12#32) 5 = x2.drop 3 := by
    have hsp8 := readWords_append im2 xPtr 3 5 (by lia)
    rw [hxRd2'] at hsp8
    simpa [List.drop_append_of_le_length, readWords_length] using (congrArg (List.drop 3) hsp8).symm
  have hxDisjSp : xPtr.toNat + 32 ≤ c1Sp.toNat - 64 ∨ c1Sp.toNat ≤ xPtr.toNat := by
    dsimp only [xPtr]
    by_cases hlt : idx < 16
    · rw [ite_eq_left hlt]
      have haddr : (w32 (0x08c4 + 32 * idx)).toNat = 0x08c4 + 32 * idx := by
        simp only [BitVec.toNat_ofNat]
        lia
      have hspN : c1Sp.toNat = 0x0dc0 := by decide
      exact Or.inl (by lia)
    · rw [ite_eq_right hlt]
      have hS := c1Slot_toNat (k := 5 + (idx - 16)) (by lia)
      have hspN : c1Sp.toNat = 0x0dc0 := by decide
      exact Or.inr (by lia)
  obtain ⟨trND, cND, im3, hcmND, hexND, hpcND, hntND, hnpND, hld3, hag3, _, hspND⟩ :=
    fe_mul_2c_nodisp_slave_exec true cJND im2 (x2.drop 3) m.z1z1 xPtr (c1Slot 1) c1Sp 0x734#32
      (by simp [hx2L]) hmv.2.2.1 rfl
      ((setSReg_trapped ..).trans hntW2) ((setSReg_pendingWb ..).trans hnpW2) hld2
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h2W2)
      ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _))
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h11W2)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h12W2)
      (by decide) (by decide) (by decide) (by decide)
      hx4' hxHi' hxDrop hxDisjSp (by decide) (by decide) hz1Rd2 (Or.inr (by decide))
  obtain ⟨trW3, cW3, hcmW3, hexW3, hpcW3, hntW3, hnpW3, hspW3, _⟩ :=
    c1_call_wait_exec 0x734 cert_c1MW3W (by decide) (by decide) cND im3 hpcND hntND hnpND hld3 hspND
  obtain ⟨trM3, cM3, im4, hcmM3, hexM3, hpcM3, hntM3, hnpM3, hld4, hspM3, hag4⟩ :=
    c1_call_slave_mul_x13_exec 0x736 cert_c1MW3M (by decide) (by decide) cW3 im3 m.w3aHi m.w3b
      hmv.2.2.2.1 hmv.2.2.2.2.1 hpcW3 hntW3 hnpW3 hld3 hspW3
  obtain ⟨trWS, cWS, hcmWS, hexWS, hpcWS, hntWS, hnpWS, hspWS, _⟩ :=
    c1_call_wait_exec 0x738 cert_c1MStW (by decide) (by decide) cM3 im4 hpcM3 hntM3 hnpM3 hld4 hspM3
  have hacc4 : readWords im4 (c1Slot 0) 8 = accX := by
    rw [readWords_eq_of_agreeOutside hag4 (by decide) (by decide) (Or.inr (by decide)),
      readWords_eq_of_agreeOutside hag3 (by decide) (by decide) (Or.inr (by decide)),
      readWords_eq_of_agreeOutside hag2 (by decide) (by decide) (Or.inl (by decide)),
      readWords_eq_of_agreeOutside hag1 (by decide) (by decide) (Or.inr (by decide)),
      readWords_eq_of_agreeOutside hagSv (by decide) (by decide) (Or.inl (by decide)), haccRd]
  have hinf4 : im4.readWord ((c1Sp + 568#32).extractLsb' 2 10) = 0#32 := by
    rw [hag4 _ (Or.inr (by decide)), hag3 _ (Or.inr (by decide)), hag2 _ (Or.inr (by decide)),
      hag1 _ (Or.inr (by decide)), hagSv _ (Or.inr (by decide)), hinf0]
  have hpos4 : im4.readWord ((c1Sp + 560#32).extractLsb' 2 10) =
      im0.readWord ((c1Sp + 560#32).extractLsb' 2 10) := by
    rw [hag4 _ (Or.inr (by decide)), hag3 _ (Or.inr (by decide)), hag2 _ (Or.inr (by decide)),
      hag1 _ (Or.inr (by decide)), hagSv _ (Or.inr (by decide))]
  have hpres4 : c1P1TablePreserves im0 im4 :=
    c1P1TablePreserves_trans hpres2
      (c1P1TablePreserves_trans (c1P1TablePreserves_of_agree_lo hag3 (by decide))
        (c1P1TablePreserves_of_agree_lo hag4 (by decide)))
  rcases hrSpec : c1MaddRespSpec accX m.resp with ⟨rComm, acc1, isInf1⟩
  obtain ⟨trR, cEnd, imEnd, hcmR, hexR, hpcE, hntE, hnpE, hldE, hspE, haccE, hposE, hinfE,
      hpresR⟩ := by
    have h := c1_madd_status_exec cWS im4 accX m.resp haccL haccLt hmv.2.2.2.2.2 hacc4 hinf4
      hpcWS hntWS hnpWS hld4 hspWS
    rw [hrSpec] at h
    exact h
  have hrun := (ct ((ct (ct (ct (ct (ct ((ct (ct (ct (ct hblk0 hjG) hexG) hblkSv) hexW1).trans
    hexM1) hexP2) hblkW2) hjND) hexND) hexW3).trans hexM3) hexWS).trans hexR
  refine ⟨_, cEnd, imEnd, ?_, hrun, hpcE, hntE, hnpE, hldE, hspE, haccE, hposE.trans hpos4, hinfE,
    c1P1TablePreserves_trans hpres4 hpresR⟩
  simp only [commProj_append, hcm0, hcmG, hcmSv, hcmW1, hcmM1, hcmP2, hcmW2, hcmND, hcmW3, hcmM3,
    hcmWS, hcmR, commProj, BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte,
    slaveFid, List.nil_append, List.append_assoc, List.map, cmd, x2]
  rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
