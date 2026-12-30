/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core0Phase1Loop

/-!
# Core 0 Phase-0C Co-Z Table Construction (`P256.Verify4Bio.Core0Phase0C`)

Exact `CoreIoExec 0` verification of Core 0's Phase-0C Co-Z table construction (`0xbba..0xcc0`):
- Send `1Q` (`3, 0, x1Q, y1Q`) to C1/C2, fetch `RP`, run `bc_dblu`, `copy8`,
- 3× forward `bc_zaddu` + overlay store loop (`i = 0, 1, 2`),
- Send `Z_final` to C2, receive `dP` from C2, multiply by `constInv2PR3Words`,
- 3× backward `bc_bwd_norm` + send normalized `7Q, 5Q, 3Q` + update `invZ` (`j = 3, 2, 1`),
- Receive `u1, u2` from C2, send `0, 1, u1, u2` to C1, `wait_c1`, set `isInf := 1`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_length readWords_getElem imemAgreeOutside readWords_eq_of_agreeOutside)
open Kraken.RISCV

@[expose] public section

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
    (hrest : ∀ v, MegaBlockPre 0 rest (stepC c rd v sz) im pops) :
    MegaBlockPre 0 ((pc, .lw rd base ofs, sz) :: rest) c im pops := by
  subst hb hofs
  have h := hrest (im.readWord ((getSReg c base + ofs.toBitVec.setWidth 32).extractLsb' 2 10))
  unfold stepC at h
  exact ⟨hloc, h⟩
private theorem pre_sw {pc sz rs2 base ofs ofs32 rest c im pops bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hstk : isMegaStackWordAddr 0 (bv + ofs32))
    (hrest : ∀ im', MegaBlockPre 0 rest (stepPc c sz) im' pops) :
    MegaBlockPre 0 ((pc, .sw rs2 base ofs, sz) :: rest) c im pops := by
  subst hb hofs
  have h := hrest (im.writeWord ((getSReg c base + ofs.toBitVec.setWidth 32).extractLsb' 2 10)
    (getSReg c rs2))
  unfold stepPc at h
  exact ⟨hstk, h⟩
private theorem pre_addi {pc sz rd rs1 imm rest c im pops v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 + imm.toBitVec.setWidth 32 = v)
    (hrest : MegaBlockPre 0 rest (stepC c rd v sz) im pops) :
    MegaBlockPre 0 ((pc, .imm .addi rd rs1 imm, sz) :: rest) c im pops := by
  subst h1 hv
  unfold stepC at hrest
  exact ⟨trivial, hrest⟩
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
private theorem ev_slli {pc sz rd rs1 imm rest c im imF pops cm P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 <<< imm.toBitVec.toNat = v := by rfl)
    (hr : EvBlk rest (stepC c rd v sz) im imF pops cm P) :
    EvBlk ((pc, .imm .slli rd rs1 imm, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst h1 hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_auipc {pc sz rd rs1} {imm : Int64} {rest} {c : CSt} {im imF pops cm P} {v : W32}
    (hv : c.pc + ((imm.toBitVec.setWidth 32) <<< (12 : Nat)) = v)
    (hr : EvBlk rest (stepC c rd v sz) im imF pops cm P) :
    EvBlk ((pc, .imm .auipc rd rs1 imm, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst hv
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
private theorem run_blk {n pc ops c im pops imF cm P}
    (hcert : decodeMegaBlock 0 pc n = some ops) (hpc : c.pc = w32 pc)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hld : MegaImemLoaded 0 im)
    (hpre : MegaBlockPre 0 ops c im pops) (hev : EvBlk ops c im imF pops cm P) :
    ∃ cF trF, commProj trF = cm ∧
      CoreIoExec 0 trF (fun c' im' => c' = c ∧ im' = im)
        (fun c' im' => c' = cF ∧ im' = imF ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          MegaImemLoaded 0 im') ∧
      cF.pc = w32 pc + w32 (blockBytes ops) ∧ cF.trapped = false ∧ cF.pendingWb = none ∧ P cF := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hev
  have hblk := coreIoExec_of_megaBlock 0 n pc ops hcert c im pops hpc hnt hnp hld hpre
  have hpcF := evalMegaBlock_pc ops c im pops
  have htrF := (evalMegaBlock_trapped ops c im pops).trans hnt
  have hnpF := (evalMegaBlock_pendingWb ops c im pops).trans hnp
  rw [hr] at hblk hpcF htrF hnpF
  rw [hpc] at hpcF
  exact ⟨cF, trF, hcm, hblk, hpcF, htrF, hnpF, hp⟩
private theorem ct {tr1 tr2 P Q'} {cM : CSt} {imM : Imem} {R : CSt → Imem → Prop}
    (h1 : CoreIoExec 0 tr1 P (fun c im => c = cM ∧ im = imM ∧ R c im))
    (h2 : CoreIoExec 0 tr2 (fun c im => c = cM ∧ im = imM) Q') :
    CoreIoExec 0 (tr1 ++ tr2) P Q' :=
  h1.trans (h2.conseq (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))

local macro "sreg" : tactic =>
  `(tactic| repeat first
    | exact gr_x0 _
    | apply (gr_pc _ _ _).trans
    | apply (gr_ne _ rfl _ _).trans
    | exact gr_same _ rfl _ _)

private theorem mk_setup1_add0 (pc : Nat) (hpc2 : w32 pc + 2#32 = w32 (pc + 2)) :
    ∀ c im, c.pc = w32 pc → getSReg c .x2 = c0Sp →
      MegaBlockPre 0 [(pc, .bin .add .x10 .x0 .x2, 2)] c im [] ∧
      (evalMegaBlock [(pc, .bin .add .x10 .x0 .x2, 2)] c im []).1 =
        { setSReg c .x10 (c0Slot 0) with pc := w32 (pc + 2) } ∧
      (evalMegaBlock [(pc, .bin .add .x10 .x0 .x2, 2)] c im []).2.1 = im := fun c im hpc hsp => by
  have he : evalMegaBlock [(pc, .bin .add .x10 .x0 .x2, 2)] c im [] =
      (stepC c .x10 (c0Slot 0) 2, im, [], [(w32 pc, .pure)]) := by
    have h0 : (0#32 : W32) + c0Sp = c0Slot 0 := by
      rw [BitVec.zero_add]
      rfl
    rw [← hsp] at h0
    unfold stepC
    exact eval_cons (by rw [← h0]; rfl) rfl
  rw [he]; exact ⟨⟨trivial, trivial⟩, by unfold stepC; rw [hpc, hpc2], rfl⟩

private theorem mk_setup1_addi (pc slot : Nat) (ofs : Int64)
    (hofs : c0Sp + ofs.toBitVec.setWidth 32 = c0Slot slot)
    (hpc2 : w32 pc + 2#32 = w32 (pc + 2)) :
    ∀ c im, c.pc = w32 pc → getSReg c .x2 = c0Sp →
      MegaBlockPre 0 [(pc, .imm .addi .x10 .x2 ofs, 2)] c im [] ∧
      (evalMegaBlock [(pc, .imm .addi .x10 .x2 ofs, 2)] c im []).1 =
        { setSReg c .x10 (c0Slot slot) with pc := w32 (pc + 2) } ∧
      (evalMegaBlock [(pc, .imm .addi .x10 .x2 ofs, 2)] c im []).2.1 = im := fun c im hpc hsp => by
  have he : evalMegaBlock [(pc, .imm .addi .x10 .x2 ofs, 2)] c im [] =
      (stepC c .x10 (c0Slot slot) 2, im, [], [(w32 pc, .pure)]) := by
    rw [← hsp] at hofs
    unfold stepC
    exact eval_cons (by rw [← hofs]; rfl) rfl
  rw [he]; exact ⟨⟨trivial, trivial⟩, by unfold stepC; rw [hpc, hpc2], rfl⟩

private theorem mk_setup3_ev (ops : List (Nat × MegaMiniOp × Nat)) (pc jalPc d s1 s2 : Nat)
    (hpcJ : w32 pc + w32 (blockBytes ops) = w32 jalPc)
    (hpre : ∀ c im, getSReg c .x2 = c0Sp → MegaBlockPre 0 ops c im [])
    (hev : ∀ c im, getSReg c .x2 = c0Sp →
      EvBlk ops c im im [] [] fun cF =>
        getSReg cF .x2 = c0Sp ∧ getSReg cF .x10 = c0Slot d ∧
        getSReg cF .x11 = c0Slot s1 ∧ getSReg cF .x12 = c0Slot s2) :
    ∀ c im, c.pc = w32 pc → getSReg c .x2 = c0Sp →
      MegaBlockPre 0 ops c im [] ∧ commProj (evalMegaBlock ops c im []).2.2.2 = [] ∧
      (evalMegaBlock ops c im []).1.pc = w32 jalPc ∧ (evalMegaBlock ops c im []).2.1 = im ∧
      getSReg (evalMegaBlock ops c im []).1 .x2 = c0Sp ∧
      getSReg (evalMegaBlock ops c im []).1 .x10 = c0Slot d ∧
      getSReg (evalMegaBlock ops c im []).1 .x11 = c0Slot s1 ∧
      getSReg (evalMegaBlock ops c im []).1 .x12 = c0Slot s2 := fun c im hpc hsp => by
  obtain ⟨cF, trF, hr, hcm, h2, h10, h11, h12⟩ := hev c im hsp
  have hpcF := evalMegaBlock_pc ops c im []
  rw [hr, hpc] at hpcF
  rw [hr]
  exact ⟨hpre c im hsp, hcm, hpcF.trans hpcJ, rfl, h2, h10, h11, h12⟩

private theorem c0p0c_slots_write_hi {im0 im1 : Imem} {s : C0Slots} (hsm : s.inMem im0)
    (hag : imemAgreeOutside im0 im1 1016 1024) : s.inMem im1 := fun j => by
  have hjN := c0Slot_toNat (k := j.val) (by lia)
  exact (readWords_eq_of_agreeOutside hag (by lia) (by lia) (Or.inl (by lia))).trans (hsm j)

private theorem c0p0c_slots_set_agree {im0 im1 : Imem} {s : C0Slots} {d : Fin 8} {ws : L32}
    (hsm : s.inMem im0) (hag : imemAgreeOutside im0 im1 ((c0Slot d.val).toNat / 4)
      ((c0Slot d.val).toNat / 4 + 8)) (hrd : readWords im1 (c0Slot d.val) 8 = ws) :
    (setC0Slot s d ws).inMem im1 := fun j => by
  dsimp only [setC0Slot]
  by_cases hj : j = d
  · subst hj
    simp only [↓reduceIte]
    exact hrd
  · rw [ite_eq_right hj]
    exact (c0Slot_agree_ne (by lia) (by lia) (fun h => hj (Fin.ext h)) hag).trans (hsm j)

private theorem c0p0c_slots_set_mul {im0 im1 : Imem} {s : C0Slots} {d : Fin 8} {ws : L32}
    (hd : d.val ≤ 6) (hsm : s.inMem im0)
    (hag : ∀ idx : BitVec 10,
      (idx.toNat < (c0Sp.toNat - 64) / 4 ∨ c0Sp.toNat / 4 ≤ idx.toNat) →
      (idx.toNat < (c0Slot d.val).toNat / 4 ∨ (c0Slot d.val).toNat / 4 + 8 ≤ idx.toNat) →
      im1.readWord idx = im0.readWord idx)
    (hrd : readWords im1 (c0Slot d.val) 8 = ws) :
    (setC0Slot s d ws).inMem im1 := fun j => by
  dsimp only [setC0Slot]
  by_cases hj : j = d
  · subst hj
    simp only [↓reduceIte]
    exact hrd
  · rw [ite_eq_right hj]
    exact (c0Slot_read_of_agree_mul hd (by lia) (fun h => hj (Fin.ext h)) hag).trans (hsm j)

private theorem c0p0c_slots_set_fetch {im0 im1 : Imem} {s : C0Slots} {d : Fin 8} {ws : L32}
    (hsm : s.inMem im0)
    (hag : ∀ idx : BitVec 10, idx.toNat ≠ 1016 →
      (idx.toNat < (c0Slot d.val).toNat / 4 ∨ (c0Slot d.val).toNat / 4 + 8 ≤ idx.toNat) →
      im1.readWord idx = im0.readWord idx)
    (hrd : readWords im1 (c0Slot d.val) 8 = ws) :
    (setC0Slot s d ws).inMem im1 := fun j => by
  dsimp only [setC0Slot]
  by_cases hj : j = d
  · subst hj
    simp only [↓reduceIte]
    exact hrd
  · rw [ite_eq_right hj]
    have hjN := c0Slot_toNat (k := j.val) (by lia)
    have hdN := c0Slot_toNat (k := d.val) (by lia)
    have hne : j.val ≠ d.val := fun h => hj (Fin.ext h)
    refine (List.ext_getElem (by simp [readWords_length]) fun i hi _ => ?_).trans (hsm j)
    rw [readWords_length] at hi
    rw [readWords_getElem im1 _ 8 i hi (by lia), readWords_getElem im0 _ 8 i hi (by lia)]
    have hidx : ((c0Slot j.val + w32 (4 * i)).extractLsb' 2 10).toNat =
      (c0Slot j.val).toNat / 4 + i := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add,
        Nat.shiftRight_eq_div_pow]
      lia
    exact hag _ (by lia) (by lia)

private theorem c0p0c_valid_set {s : C0Slots} (hv : s.valid) (d : Fin 8) {ws : L32}
    (hL : ws.length = 8) (hLt : words32Nat ws < p256) : (setC0Slot s d ws).valid := fun j => by
  dsimp only [setC0Slot]
  by_cases hj : j = d
  · subst hj
    simp only [↓reduceIte]
    exact ⟨hL, hLt⟩
  · rw [ite_eq_right hj]
    exact hv j

/-! ## 1. Certified Phase-0C Blocks -/

private noncomputable def p0cSend1QOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xbba, .imm .addi .x13 .x0 3, 2), (0xbbc, .fifoPush 0 .x13, 2), (0xbbe, .fifoPushZero 0, 2)]
private noncomputable def p0cFetchRPOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xbc8, .imm .addi .x10 .x2 0x40, 2), (0xbca, .imm .addi .x11 .x0 1, 2)]
private noncomputable def p0cDbluPtrOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xbce, .imm .auipc .x10 .x0 0, 4), (0xbd2, .imm .addi .x10 .x10 450, 4)]
private noncomputable def p0cCopyOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xbd8, .imm .addi .x10 .x2 0x40, 2), (0xbda, .imm .addi .x11 .x2 0xc0, 2)]
private noncomputable def p0cInitIOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xbde, .sw .x0 .x2 0x12c, 4)]
private noncomputable def p0cZadduPtrOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xbe2, .imm .auipc .x10 .x0 0, 4), (0xbe6, .imm .addi .x10 .x10 462, 4)]
private noncomputable def p0cSt1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xbec, .lw .x14 .x2 0x12c, 4), (0xbf0, .imm .slli .x11 .x14 1, 4),
   (0xbf4, .imm .addi .x10 .x2 0x40, 2)]
private noncomputable def p0cSt2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xbf8, .lw .x14 .x2 0x12c, 4), (0xbfc, .imm .slli .x11 .x14 1, 4),
   (0xc00, .imm .addi .x11 .x11 1, 2), (0xc02, .imm .addi .x10 .x2 0x60, 2)]
private noncomputable def p0cLwIOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xc06, .lw .x14 .x2 0x12c, 4)]
private noncomputable def p0cStHOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xc0c, .imm .addi .x11 .x14 5, 4), (0xc10, .imm .addi .x10 .x2 0xa0, 2)]
private noncomputable def p0cIncIOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xc14, .lw .x14 .x2 0x12c, 4), (0xc18, .imm .addi .x14 .x14 1, 2),
   (0xc1a, .sw .x14 .x2 0x12c, 4), (0xc1e, .imm .addi .x13 .x0 3, 2)]
private noncomputable def p0cFetchInvOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xc2c, .imm .addi .x10 .x2 0xa0, 2), (0xc2e, .imm .addi .x11 .x0 4, 2)]
private noncomputable def p0cMulInvOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xc32, .imm .addi .x10 .x2 0x80, 2), (0xc34, .imm .addi .x11 .x2 0x80, 2),
   (0xc36, .imm .addi .x12 .x2 0xa0, 2)]
private noncomputable def p0cInitJOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xc3a, .imm .addi .x14 .x0 3, 2), (0xc3c, .sw .x14 .x2 0x12c, 4)]
private noncomputable def p0cBwdLw1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xc40, .lw .x14 .x2 0x12c, 4)]
private noncomputable def p0cBwdSub1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xc44, .imm .addi .x11 .x14 (-1), 4)]
private noncomputable def p0cBwdSh1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xc48, .imm .slli .x11 .x11 1, 2), (0xc4a, .bin .add .x10 .x0 .x2, 2)]
private noncomputable def p0cBwdLw2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xc4e, .lw .x14 .x2 0x12c, 4)]
private noncomputable def p0cBwdSub2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xc52, .imm .addi .x11 .x14 (-1), 4)]
private noncomputable def p0cBwdSh2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xc56, .imm .slli .x11 .x11 1, 2), (0xc58, .imm .addi .x11 .x11 1, 2),
   (0xc5a, .imm .addi .x10 .x2 0x20, 2)]
private noncomputable def p0cBwdPtrOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xc5e, .imm .auipc .x10 .x0 0, 4), (0xc62, .imm .addi .x10 .x10 368, 4)]
private noncomputable def p0cBwdHdrOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xc68, .lw .x14 .x2 0x12c, 4), (0xc6c, .imm .addi .x13 .x0 3, 2),
   (0xc6e, .fifoPush 0 .x13, 2), (0xc70, .fifoPush 0 .x14, 2)]
private noncomputable def p0cBwdChkOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xc7a, .lw .x14 .x2 0x12c, 4), (0xc7e, .imm .addi .x13 .x0 1, 2)]
private noncomputable def p0cBwdLdHOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xc84, .imm .addi .x11 .x14 4, 4), (0xc88, .imm .addi .x10 .x2 0xa0, 2)]
private noncomputable def p0cBwdMulHOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xc8c, .imm .addi .x10 .x2 0x80, 2), (0xc8e, .imm .addi .x11 .x2 0x80, 2),
   (0xc90, .imm .addi .x12 .x2 0xa0, 2)]
private noncomputable def p0cBwdLw3Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xc94, .lw .x14 .x2 0x12c, 4)]
private noncomputable def p0cBwdDecOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xc98, .imm .addi .x14 .x14 (-1), 2)]
private noncomputable def p0cBwdSwOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xc9a, .sw .x14 .x2 0x12c, 4)]
private noncomputable def p0cEndPushOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xca8, .fifoPushZero 0, 2), (0xcaa, .imm .addi .x13 .x0 1, 2),
   (0xcac, .fifoPush 0 .x13, 2)]
private noncomputable def p0cSetInfOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xcb8, .imm .addi .x13 .x0 1, 2), (0xcba, .sw .x13 .x2 0x130, 4), (0xcbe, .nop, 2)]
private theorem cert_p0cSend1Q : decodeMegaBlock 0 0xbba 3 = some p0cSend1QOps := by decide
private theorem cert_p0cP16X1 :
    decodeMegaBlock 0 0xbc0 1 = some [(0xbc0, .bin .add .x10 .x0 .x2, 2)] := by decide
private theorem cert_p0cP16X1J : checkJalAt 0 0xbc2 .x1 (c0RelI64 0x8d4 0xbc2) 2 = true := by decide
private theorem cert_p0cP18Y1 :
    decodeMegaBlock 0 0xbc4 1 = some [(0xbc4, .imm .addi .x10 .x2 0x20, 2)] := by decide
private theorem cert_p0cP18Y1J : checkJalAt 0 0xbc6 .x1 (c0RelI64 0x8f8 0xbc6) 2 = true := by decide
private theorem cert_p0cFetchRP : decodeMegaBlock 0 0xbc8 2 = some p0cFetchRPOps := by decide
private theorem cert_p0cFetchRPJ : checkJalAt 0 0xbcc .x1 (c0RelI64 0x94c 0xbcc) 2 = true :=
    by decide
private theorem cert_p0cDbluPtr : decodeMegaBlock 0 0xbce 2 = some p0cDbluPtrOps := by decide
private theorem cert_p0cDbluJ : checkJalAt 0 0xbd6 .x1 (c0RelI64 0x984 0xbd6) 2 = true := by decide
private theorem cert_p0cCopy : decodeMegaBlock 0 0xbd8 2 = some p0cCopyOps := by decide
private theorem cert_p0cCopyJ : checkJalAt 0 0xbdc .x1 (c0RelI64 0x7b0 0xbdc) 2 = true := by decide
private theorem cert_p0cInitI : decodeMegaBlock 0 0xbde 1 = some p0cInitIOps := by decide
private theorem cert_p0cZadduPtr : decodeMegaBlock 0 0xbe2 2 = some p0cZadduPtrOps := by decide
private theorem cert_p0cZadduJ : checkJalAt 0 0xbea .x1 (c0RelI64 0x984 0xbea) 2 = true := by decide
private theorem cert_p0cSt1 : decodeMegaBlock 0 0xbec 3 = some p0cSt1Ops := by decide
private theorem cert_p0cSt1J : checkJalAt 0 0xbf6 .x1 (c0RelI64 0x964 0xbf6) 2 = true := by decide
private theorem cert_p0cSt2 : decodeMegaBlock 0 0xbf8 4 = some p0cSt2Ops := by decide
private theorem cert_p0cSt2J : checkJalAt 0 0xc04 .x1 (c0RelI64 0x964 0xc04) 2 = true := by decide
private theorem cert_p0cLwI : decodeMegaBlock 0 0xc06 1 = some p0cLwIOps := by decide
private theorem cert_p0cBrI0 : checkBranchAt 0 0xc0a 0 .x14 .x0 10 2 = true := by decide
private theorem cert_p0cStH : decodeMegaBlock 0 0xc0c 2 = some p0cStHOps := by decide
private theorem cert_p0cStHJ : checkJalAt 0 0xc12 .x1 (c0RelI64 0x964 0xc12) 2 = true := by decide
private theorem cert_p0cIncI : decodeMegaBlock 0 0xc14 4 = some p0cIncIOps := by decide
private theorem cert_p0cBrFwd : checkBranchAt 0 0xc20 2 .x14 .x13 (-62) 4 = true := by decide
private theorem cert_p0cPushZ :
    decodeMegaBlock 0 0xc24 1 = some [(0xc24, .imm .addi .x10 .x2 0x80, 2)] := by decide
private theorem cert_p0cPushZJ : checkJalAt 0 0xc26 .x1 (c0RelI64 0x8f8 0xc26) 2 = true := by decide
private theorem cert_p0cPopDP :
    decodeMegaBlock 0 0xc28 1 = some [(0xc28, .imm .addi .x10 .x2 0x80, 2)] := by decide
private theorem cert_p0cPopDPJ : checkJalAt 0 0xc2a .x1 (c0RelI64 0x91c 0xc2a) 2 = true := by decide
private theorem cert_p0cFetchInv : decodeMegaBlock 0 0xc2c 2 = some p0cFetchInvOps := by decide
private theorem cert_p0cFetchInvJ : checkJalAt 0 0xc30 .x1 (c0RelI64 0x94c 0xc30) 2 = true :=
    by decide
private theorem cert_p0cMulInv : decodeMegaBlock 0 0xc32 3 = some p0cMulInvOps := by decide
private theorem cert_p0cMulInvJ : checkJalAt 0 0xc38 .x1 (c0RelI64 0x942 0xc38) 2 = true :=
    by decide
private theorem cert_p0cInitJ : decodeMegaBlock 0 0xc3a 2 = some p0cInitJOps := by decide
private theorem cert_p0cBwdLw1 : decodeMegaBlock 0 0xc40 1 = some p0cBwdLw1Ops := by decide
private theorem cert_p0cBwdSub1 : decodeMegaBlock 0 0xc44 1 = some p0cBwdSub1Ops := by decide
private theorem cert_p0cBwdSh1 : decodeMegaBlock 0 0xc48 2 = some p0cBwdSh1Ops := by decide
private theorem cert_p0cBwdLd1J : checkJalAt 0 0xc4c .x1 (c0RelI64 0x96c 0xc4c) 2 = true :=
    by decide
private theorem cert_p0cBwdLw2 : decodeMegaBlock 0 0xc4e 1 = some p0cBwdLw2Ops := by decide
private theorem cert_p0cBwdSub2 : decodeMegaBlock 0 0xc52 1 = some p0cBwdSub2Ops := by decide
private theorem cert_p0cBwdSh2 : decodeMegaBlock 0 0xc56 3 = some p0cBwdSh2Ops := by decide
private theorem cert_p0cBwdLd2J : checkJalAt 0 0xc5c .x1 (c0RelI64 0x96c 0xc5c) 2 = true :=
    by decide
private theorem cert_p0cBwdPtr : decodeMegaBlock 0 0xc5e 2 = some p0cBwdPtrOps := by decide
private theorem cert_p0cBwdBcJ : checkJalAt 0 0xc66 .x1 (c0RelI64 0x984 0xc66) 2 = true := by decide
private theorem cert_p0cBwdHdr : decodeMegaBlock 0 0xc68 4 = some p0cBwdHdrOps := by decide
private theorem cert_p0cBwdPX :
    decodeMegaBlock 0 0xc72 1 = some [(0xc72, .imm .addi .x10 .x2 0x40, 2)] := by decide
private theorem cert_p0cBwdPXJ : checkJalAt 0 0xc74 .x1 (c0RelI64 0x8d4 0xc74) 2 = true := by decide
private theorem cert_p0cBwdPY :
    decodeMegaBlock 0 0xc76 1 = some [(0xc76, .imm .addi .x10 .x2 0x60, 2)] := by decide
private theorem cert_p0cBwdPYJ : checkJalAt 0 0xc78 .x1 (c0RelI64 0x8f8 0xc78) 2 = true := by decide
private theorem cert_p0cBwdChk : decodeMegaBlock 0 0xc7a 2 = some p0cBwdChkOps := by decide
private theorem cert_p0cBwdBr : checkBranchAt 0 0xc80 0 .x14 .x13 32 4 = true := by decide
private theorem cert_p0cBwdLdH : decodeMegaBlock 0 0xc84 2 = some p0cBwdLdHOps := by decide
private theorem cert_p0cBwdLdHJ : checkJalAt 0 0xc8a .x1 (c0RelI64 0x96c 0xc8a) 2 = true :=
    by decide
private theorem cert_p0cBwdMulH : decodeMegaBlock 0 0xc8c 3 = some p0cBwdMulHOps := by decide
private theorem cert_p0cBwdMulHJ : checkJalAt 0 0xc92 .x1 (c0RelI64 0x942 0xc92) 2 = true :=
    by decide
private theorem cert_p0cBwdLw3 : decodeMegaBlock 0 0xc94 1 = some p0cBwdLw3Ops := by decide
private theorem cert_p0cBwdDec : decodeMegaBlock 0 0xc98 1 = some p0cBwdDecOps := by decide
private theorem cert_p0cBwdSw : decodeMegaBlock 0 0xc9a 1 = some p0cBwdSwOps := by decide
private theorem cert_p0cBwdJmp : checkJalAt 0 0xc9e .x0 (c0RelI64 0xc40 0xc9e) 2 = true := by decide
private theorem cert_p0cPopU1 :
    decodeMegaBlock 0 0xca0 1 = some [(0xca0, .bin .add .x10 .x0 .x2, 2)] := by decide
private theorem cert_p0cPopU1J : checkJalAt 0 0xca2 .x1 (c0RelI64 0x91c 0xca2) 2 = true := by decide
private theorem cert_p0cPopU2 :
    decodeMegaBlock 0 0xca4 1 = some [(0xca4, .imm .addi .x10 .x2 0x20, 2)] := by decide
private theorem cert_p0cPopU2J : checkJalAt 0 0xca6 .x1 (c0RelI64 0x91c 0xca6) 2 = true := by decide
private theorem cert_p0cEndPush : decodeMegaBlock 0 0xca8 3 = some p0cEndPushOps := by decide
private theorem cert_p0cPushU1 :
    decodeMegaBlock 0 0xcae 1 = some [(0xcae, .bin .add .x10 .x0 .x2, 2)] := by decide
private theorem cert_p0cPushU1J : checkJalAt 0 0xcb0 .x1 (c0RelI64 0x8d4 0xcb0) 2 = true :=
    by decide
private theorem cert_p0cPushU2 :
    decodeMegaBlock 0 0xcb2 1 = some [(0xcb2, .imm .addi .x10 .x2 0x20, 2)] := by decide
private theorem cert_p0cPushU2J : checkJalAt 0 0xcb4 .x1 (c0RelI64 0x8d4 0xcb4) 2 = true :=
    by decide
private theorem cert_p0cEndWait : checkJalAt 0 0xcb6 .x1 (c0RelI64 0x89c 0xcb6) 2 = true :=
    by decide
private theorem cert_p0cSetInf : decodeMegaBlock 0 0xcb8 3 = some p0cSetInfOps := by decide

private theorem c0_bc_read_helper {prog : List (BitVec 16)} {addr : Nat}
    (heq : (List.range prog.length).map (fun i => rodataHalfAt 0 (addr + 2 * i)) = prog) :
    ∀ i (hi : i < prog.length), rodataHalfAt 0 (addr + 2 * i) = prog[i]'hi := by
  intro i hi
  have h := congrArg (fun l : List (BitVec 16) => l.getD i 0#16) heq
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some] at h
  exact h

private theorem c0_zaddu_opM : ∀ hw ∈ c0BcZaddu,
    (hw.toNat / 4096) % 16 ∈ ([0, 1, 2, 3, 15] : List Nat) := by
  intro hw h
  have h1 : c0BcZaddu.all (fun x => decide ((x.toNat / 4096) % 16 ∈ ([0, 1, 2, 3,
    15] : List Nat))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h1 hw h)
private theorem c0_zaddu_term : ∃ hw ∈ c0BcZaddu, (hw.toNat / 4096) % 16 = 15 :=
  ⟨0xf000#16, by decide, by decide⟩
private theorem c0_dblu_opM : ∀ hw ∈ c0BcDblu,
    (hw.toNat / 4096) % 16 ∈ ([0, 1, 2, 3, 15] : List Nat) := by
  intro hw h
  have h1 : c0BcDblu.all (fun x => decide ((x.toNat / 4096) % 16 ∈ ([0, 1, 2, 3, 15] : List Nat))) =
    true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h1 hw h)
private theorem c0_dblu_term : ∃ hw ∈ c0BcDblu, (hw.toNat / 4096) % 16 = 15 :=
  ⟨0xf000#16, by decide, by decide⟩
private theorem c0_bwd_opM : ∀ hw ∈ c0BcBwdNorm,
    (hw.toNat / 4096) % 16 ∈ ([0, 1, 2, 3, 15] : List Nat) := by
  intro hw h
  have h1 : c0BcBwdNorm.all (fun x => decide ((x.toNat / 4096) % 16 ∈ ([0, 1, 2, 3,
    15] : List Nat))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h1 hw h)
private theorem c0_bwd_term : ∃ hw ∈ c0BcBwdNorm, (hw.toNat / 4096) % 16 = 15 :=
  ⟨0xf000#16, by decide, by decide⟩

/-! ## 2. Forward `bc_zaddu` Iteration (`0xbe2..0xc24`) & Backward `bc_bwd_norm` Iteration
(`0xc40..0xca0`) -/

private theorem c0_p0c_fwd_iter_exec (idx : Nat) (hidx : idx < 3) (c0 : CSt) (im0 : Imem)
    (s : C0Slots) (hsv : s.validMask (fun i => decide (i.val ≠ 7))) (hsm : s.inMem im0)
    (hiM : im0.readWord ((c0Sp + 0x12c#32).extractLsb' 2 10) = w32 idx)
    (hpc : c0.pc = 0xbe2#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) :
    let rZ := c0BcProgSpec c0BcZaddu s
    let ovlOps :=
      c0StOvlComm (w32 (2 * idx)) (rZ.2 ⟨2, by decide⟩) ++
      c0StOvlComm (w32 (2 * idx + 1)) (rZ.2 ⟨3, by decide⟩) ++
      (if idx = 0 then [] else c0StOvlComm (w32 (idx + 5)) (rZ.2 ⟨5, by decide⟩))
    ∃ tr c1 im1,
      commProj tr = rZ.1 ++ ovlOps ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = (if idx + 1 < 3 then 0xbe2#32 else 0xc24#32) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      getSReg c1 .x2 = c0Sp ∧ rZ.2.valid ∧ rZ.2.inMem im1 ∧
      im1.readWord ((c0Sp + 0x12c#32).extractLsb' 2 10) = w32 (idx + 1) ∧
      (∀ w : BitVec 10, 1008 ≤ w.toNat ∧ w.toNat < 1016 → im1.readWord w = im0.readWord w) := by
  have h12cL : isLocalWordAddr (c0Sp + 0x12c#32) := by refine ⟨?_, ?_⟩ <;> decide
  have h12cS : isMegaStackWordAddr 0 (c0Sp + 0x12c#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  obtain ⟨cP, trP, hcmP, hblkP, hpcP, hntP, hnpP, h2P, h10P⟩ :=
    run_blk cert_p0cZadduPtr hpc hnt hnp hld
      (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x10 = w32 0x0db0)
      ⟨trivial, trivial, trivial⟩
      (ev_auipc (v := 0xbe2#32) (by rw [hpc]; decide) <|
        ev_addi (v := w32 0x0db0) (by sreg) (by decide) <|
        ev_done ⟨by sreg; exact hsp, by sreg⟩)
  have hjBc := coreIoExec_jal_tgt 0 0xbea .x1 (c0RelI64 0x984 0xbea) 2 0x984#32 0xbec#32
    cert_p0cZadduJ (by decide) (by decide) (by decide) cP im0 (hpcP.trans (by decide)) hntP hnpP hld
  let cJB := { setSReg cP .x1 0xbec#32 with pc := 0x984#32 }
  have hBcRes := c0_run_bc_masked_exec c0BcZaddu 0x0db0 cJB im0 0xbec#32 s
    (fun i => decide (i.val ≠ 7))
    (by decide) (by decide) (by decide) (c0_bc_read_helper c0_bc_zaddu_eq) c0_zaddu_opM
      c0_zaddu_term
    (by decide) hsv hsm rfl ((setSReg_trapped ..).trans hntP) ((setSReg_pendingWb ..).trans hnpP)
    hld ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h2P)
    ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h10P)
    ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
  rcases hZeq : c0BcProgSpec c0BcZaddu s with ⟨cmZ, sZ⟩
  rw [hZeq] at hBcRes
  obtain ⟨trBc, cBc, imBc, hcmBc, hexBc, hpcBc, hntBc, hnpBc, hldBc, _, hspBc, hsZmV, hsmZ,
    hpresBc⟩ := hBcRes
  have hsZv : sZ.valid := fun i => hsZmV i (by
    have h : ∀ j : Fin 8, c0BcMaskOut c0BcZaddu (fun k => decide (k.val ≠ 7)) j = true := by decide
    exact h i)
  have hiBc : imBc.readWord ((c0Sp + 0x12c#32).extractLsb' 2 10) = w32 idx :=
    (hpresBc _ (Or.inr (by decide))).trans hiM
  have h2idx : w32 idx <<< (1 : Int64).toBitVec.toNat = w32 (2 * idx) := by
    match idx, hidx with | 0, _ | 1, _ | 2, _ => decide
  obtain ⟨cS1a, trS1a, hcmS1a, hblkS1, hpcS1, hntS1, hnpS1, h2S1, h10S1, h11S1⟩ :=
    run_blk cert_p0cSt1 hpcBc hntBc hnpBc hldBc
      (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x10 = c0Slot 2 ∧
        getSReg c .x11 = w32 (2 * idx))
      (pre_lw hspBc (i64w 0x12c 0x12c#32) h12cL fun _ => ⟨trivial, trivial, trivial⟩)
      (ev_lw hspBc (i64w 0x12c 0x12c#32) hiBc <| ev_slli (by sreg) h2idx <|
        ev_addi (v := c0Slot 2) (by sreg; exact hspBc) (by decide) <|
        ev_done ⟨by sreg; exact hspBc, by sreg, by sreg⟩)
  have hjS1 := coreIoExec_jal_tgt 0 0xbf6 .x1 (c0RelI64 0x964 0xbf6) 2 0x964#32 0xbf8#32
    cert_p0cSt1J (by decide) (by decide) (by decide) cS1a imBc (hpcS1.trans (by decide)) hntS1 hnpS1
      hldBc
  let cJS1 := { setSReg cS1a .x1 0xbf8#32 with pc := 0x964#32 }
  obtain ⟨trS1, cS1, hcmS1, hexS1, hpcS1', hntS1', hnpS1', _, hspS1⟩ :=
    c0_st_ovl_exec cJS1 imBc (c0Slot 2) (w32 (2 * idx)) 0xbf8#32 (sZ ⟨2, by decide⟩)
      (hsZv ⟨2, by decide⟩).1 (by decide) (by decide) (hsmZ ⟨2, by decide⟩) rfl
      ((setSReg_trapped ..).trans hntS1) ((setSReg_pendingWb ..).trans hnpS1) hldBc
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h2S1)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h10S1)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h11S1)
      ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
  have h2idx1 : w32 (2 * idx) + (1 : Int64).toBitVec.setWidth 32 = w32 (2 * idx + 1) := by
    match idx, hidx with | 0, _ | 1, _ | 2, _ => decide
  obtain ⟨cS2a, trS2a, hcmS2a, hblkS2, hpcS2, hntS2, hnpS2, h2S2, h10S2, h11S2⟩ :=
    run_blk cert_p0cSt2 hpcS1' hntS1' hnpS1' hldBc
      (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x10 = c0Slot 3 ∧
        getSReg c .x11 = w32 (2 * idx + 1))
      (pre_lw hspS1 (i64w 0x12c 0x12c#32) h12cL fun _ => ⟨trivial, trivial, trivial, trivial⟩)
      (ev_lw hspS1 (i64w 0x12c 0x12c#32) hiBc <| ev_slli (by sreg) h2idx <|
        ev_addi (by sreg) h2idx1 <|
        ev_addi (v := c0Slot 3) (by sreg; exact hspS1) (by decide) <|
        ev_done ⟨by sreg; exact hspS1, by sreg, by sreg⟩)
  have hjS2 := coreIoExec_jal_tgt 0 0xc04 .x1 (c0RelI64 0x964 0xc04) 2 0x964#32 0xc06#32
    cert_p0cSt2J (by decide) (by decide) (by decide) cS2a imBc (hpcS2.trans (by decide)) hntS2 hnpS2
      hldBc
  let cJS2 := { setSReg cS2a .x1 0xc06#32 with pc := 0x964#32 }
  obtain ⟨trS2, cS2, hcmS2, hexS2, hpcS2', hntS2', hnpS2', _, hspS2⟩ :=
    c0_st_ovl_exec cJS2 imBc (c0Slot 3) (w32 (2 * idx + 1)) 0xc06#32 (sZ ⟨3, by decide⟩)
      (hsZv ⟨3, by decide⟩).1 (by decide) (by decide) (hsmZ ⟨3, by decide⟩) rfl
      ((setSReg_trapped ..).trans hntS2) ((setSReg_pendingWb ..).trans hnpS2) hldBc
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h2S2)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h10S2)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h11S2)
      ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
  obtain ⟨cLw, trLw, hcmLw, hblkLw, hpcLw, hntLw, hnpLw, h14Lw, h2Lw⟩ :=
    run_blk cert_p0cLwI hpcS2' hntS2' hnpS2' hldBc
      (P := fun c => getSReg c .x14 = w32 idx ∧ getSReg c .x2 = c0Sp)
      (pre_lw hspS2 (i64w 0x12c 0x12c#32) h12cL fun _ => trivial)
      (ev_lw hspS2 (i64w 0x12c 0x12c#32) hiBc <| ev_done ⟨by sreg, by sreg; exact hspS2⟩)
  have hbrI0 := coreIoExec_branch_tgt 0 0xc0a 0 .x14 .x0 10 2 0xc14#32 0xc0c#32 cert_p0cBrI0
    (by decide) (by decide) (by decide) cLw imBc (hpcLw.trans (by decide)) hntLw hnpLw hldBc
  obtain ⟨trH, cH, hcmH, hexH, hpcH, hntH, hnpH, hspH⟩ :
      ∃ trH cH,
        commProj trH = (if idx = 0 then [] else c0StOvlComm (w32 (idx + 5)) (sZ ⟨5, by decide⟩)) ∧
        CoreIoExec 0 trH (fun c im => c = cLw ∧ im = imBc) (fun c im => c = cH ∧ im = imBc) ∧
        cH.pc = 0xc14#32 ∧ cH.trapped = false ∧ cH.pendingWb = none ∧ getSReg cH .x2 = c0Sp := by
    by_cases h0 : idx = 0
    · subst h0
      have hcT : branchCond 0 (getSReg cLw .x14) (getSReg cLw .x0) = true := by
        rw [h14Lw, gr_x0]
        rfl
      have hbr' : CoreIoExec 0 [(0xc0a#32, .pure)] (fun c im => c = cLw ∧ im = imBc)
          (fun c im => c = { cLw with pc := 0xc14#32 } ∧ im = imBc ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcT] using hbrI0
      exact ⟨_, { cLw with pc := 0xc14#32 }, rfl,
        hbr'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩), rfl, hntLw, hnpLw,
        (getSReg_with_pc ..).trans h2Lw⟩
    · have hcF : branchCond 0 (getSReg cLw .x14) (getSReg cLw .x0) = false := by
        rw [h14Lw, gr_x0]; rcases (by lia : idx = 1 ∨ idx = 2) with rfl | rfl <;> decide
      have hbr' : CoreIoExec 0 [(0xc0a#32, .pure)] (fun c im => c = cLw ∧ im = imBc)
          (fun c im => c = { cLw with pc := 0xc0c#32 } ∧ im = imBc ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcF] using hbrI0
      have hidx5 : w32 idx + (5 : Int64).toBitVec.setWidth 32 = w32 (idx + 5) := by
        match idx, hidx with | 0, _ | 1, _ | 2, _ => decide
      let cLw' := { cLw with pc := 0xc0c#32 }
      have h2Lw' : getSReg cLw' .x2 = c0Sp := (getSReg_with_pc ..).trans h2Lw
      have h14Lw' : getSReg cLw' .x14 = w32 idx := (getSReg_with_pc ..).trans h14Lw
      obtain ⟨cSHa, trSHa, hcmSHa, hblkSH, hpcSH, hntSH, hnpSH, h2SH, h10SH, h11SH⟩ :=
        run_blk cert_p0cStH (c := cLw') rfl hntLw hnpLw hldBc
          (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x10 = c0Slot 5 ∧
            getSReg c .x11 = w32 (idx + 5))
          ⟨trivial, trivial, trivial⟩
          (ev_addi h14Lw' hidx5 <| ev_addi (v := c0Slot 5) (by sreg; exact h2Lw') (by decide) <|
            ev_done ⟨by sreg; exact h2Lw', by sreg, by sreg⟩)
      have hjSH := coreIoExec_jal_tgt 0 0xc12 .x1 (c0RelI64 0x964 0xc12) 2 0x964#32 0xc14#32
        cert_p0cStHJ (by decide) (by decide) (by decide) cSHa imBc (hpcSH.trans (by decide)) hntSH
          hnpSH hldBc
      let cJSH := { setSReg cSHa .x1 0xc14#32 with pc := 0x964#32 }
      obtain ⟨trSH, cSH, hcmSH, hexSH, hpcSH', hntSH', hnpSH', _, hspSH⟩ :=
        c0_st_ovl_exec cJSH imBc (c0Slot 5) (w32 (idx + 5)) 0xc14#32 (sZ ⟨5, by decide⟩)
          (hsZv ⟨5, by decide⟩).1 (by decide) (by decide) (hsmZ ⟨5, by decide⟩) rfl
          ((setSReg_trapped ..).trans hntSH) ((setSReg_pendingWb ..).trans hnpSH) hldBc
          ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h2SH)
          ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h10SH)
          ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h11SH)
          ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
      refine ⟨_, cSH, ?_,
        (ct (ct (ct hbr' hblkSH) hjSH) hexSH).conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩),
        hpcSH', hntSH', hnpSH', hspSH⟩
      rw [ite_eq_right h0]
      simp only [commProj_append, hcmSHa, hcmSH, commProj, BioIoOp.isComm,
        Bool.false_eq_true, ↓reduceIte, List.nil_append]
  have hidx1 : w32 idx + (1 : Int64).toBitVec.setWidth 32 = w32 (idx + 1) := by
    match idx, hidx with | 0, _ | 1, _ | 2, _ => decide
  let imEnd := imBc.writeWord ((c0Sp + 0x12c#32).extractLsb' 2 10) (w32 (idx + 1))
  obtain ⟨cInc, trInc, hcmInc, hblkInc, hpcInc, hntInc, hnpInc, h14Inc, h13Inc, h2Inc⟩ :=
    run_blk cert_p0cIncI hpcH hntH hnpH hldBc (imF := imEnd)
      (P := fun c => getSReg c .x14 = w32 (idx + 1) ∧ getSReg c .x13 = 3#32 ∧
        getSReg c .x2 = c0Sp)
      (pre_lw hspH (i64w 0x12c 0x12c#32) h12cL fun _ =>
        pre_addi (by sreg) rfl <|
        pre_sw (by sreg; exact hspH) (i64w 0x12c 0x12c#32) h12cS fun _ => ⟨trivial, trivial⟩)
      (ev_lw hspH (i64w 0x12c 0x12c#32) hiBc <| ev_addi (by sreg) hidx1 <|
        ev_sw (by sreg; exact hspH) (by sreg) (i64w 0x12c 0x12c#32) <|
        ev_addi (v := 3#32) (gr_x0 _) (by decide) <|
        ev_done ⟨by sreg, by sreg, by sreg; exact hspH⟩)
  have hagEnd : imemAgreeOutside imBc imEnd 1019 1020 :=
    imemAgreeOutside_writeWord_addr (a := c0Sp + 0x12c#32) (by decide) (by decide) (by decide)
  have hldEnd : MegaImemLoaded 0 imEnd := megaImemLoaded_writeWord_stack hldBc h12cS
  have hbrF := coreIoExec_branch_tgt 0 0xc20 2 .x14 .x13 (-62) 4 0xbe2#32 0xc24#32 cert_p0cBrFwd
    (by decide) (by decide) (by decide) cInc imEnd (hpcInc.trans (by decide)) hntInc hnpInc hldEnd
  have hbcEq : branchCond 2 (getSReg cInc .x14) (getSReg cInc .x13) = decide (idx + 1 < 3) := by
    rw [h14Inc, h13Inc]
    rcases (by lia : idx = 0 ∨ idx = 1 ∨ idx = 2) with rfl | rfl | rfl <;> decide
  let cNext := { cInc with pc := if idx + 1 < 3 then 0xbe2#32 else 0xc24#32 }
  have hbrF' : CoreIoExec 0 [(0xc20#32, .pure)] (fun c im => c = cInc ∧ im = imEnd)
      (fun c im => c = cNext ∧ im = imEnd ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 0 im) := by
    have h1 := hbrF
    rw [hbcEq] at h1
    by_cases hlt : idx + 1 < 3 <;> simpa [hlt, cNext] using h1
  have hexAll := ct ((ct (ct (ct (ct (ct (ct (ct (ct (ct (ct hblkP hjBc) hexBc) hblkS1) hjS1) hexS1)
    hblkS2) hjS2) hexS2) hblkLw) hexH).trans hblkInc) hbrF'
  refine ⟨_, cNext, imEnd, ?_, hexAll, rfl, hntInc, hnpInc, hldEnd,
    (getSReg_with_pc ..).trans h2Inc, hsZv,
    c0p0c_slots_write_hi hsmZ (imemAgreeOutside_mono hagEnd (by decide) (by decide)),
    WordMem.readWord_writeWord_same ..,
    fun w hw => by rw [hagEnd w (Or.inl (by lia)), hpresBc w (Or.inl hw)]⟩
  simp only [commProj_append, hcmP, hcmBc, hcmS1a, hcmS1, hcmS2a, hcmS2, hcmLw, hcmH, hcmInc,
    commProj, BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil,
    List.append_assoc]

private theorem c0_p0c_bwd_iter_pre_exec (j : Nat) (hj1 : 1 ≤ j) (hj3 : j ≤ 3)
    (c0 : CSt) (im0 : Imem) (s : C0Slots) (xOvl yOvl : L32)
    (hsv : s.valid) (hsm : s.inMem im0)
    (hxL : xOvl.length = 8) (hxLt : words32Nat xOvl < p256)
    (hyL : yOvl.length = 8) (hyLt : words32Nat yOvl < p256)
    (hjM : im0.readWord ((c0Sp + 0x12c#32).extractLsb' 2 10) = w32 j)
    (hpc : c0.pc = 0xc40#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) :
    let sIn := setC0Slot (setC0Slot s ⟨0, by decide⟩ xOvl) ⟨1, by decide⟩ yOvl
    let rN := c0BcProgSpec c0BcBwdNorm sIn
    ∃ tr cChk imBc,
      commProj tr =
        c0FetchComm 6#32 (w32 (2 * (j - 1))) xOvl ++
        c0FetchComm 6#32 (w32 (2 * (j - 1) + 1)) yOvl ++
        rN.1 ++ [.fifoPush 0 3#32, .fifoPush 0 (w32 j)] ++
        (rN.2 ⟨2, by decide⟩).map (.fifoPush 0) ++ (rN.2 ⟨3, by decide⟩).map (.fifoPush 2) ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0) (fun c im => c = cChk ∧ im = imBc) ∧
      cChk.pc = 0xc80#32 ∧ cChk.trapped = false ∧ cChk.pendingWb = none ∧
      MegaImemLoaded 0 imBc ∧ getSReg cChk .x2 = c0Sp ∧
      getSReg cChk .x14 = w32 j ∧ getSReg cChk .x13 = 1#32 ∧
      rN.2.valid ∧ rN.2.inMem imBc ∧
      imBc.readWord ((c0Sp + 0x12c#32).extractLsb' 2 10) = w32 j ∧
      (∀ w : BitVec 10, 1008 ≤ w.toNat ∧ w.toNat < 1016 → imBc.readWord w = im0.readWord w) := by
  have h12cL : isLocalWordAddr (c0Sp + 0x12c#32) := by refine ⟨?_, ?_⟩ <;> decide
  have hjm1 : w32 j + (-1 : Int64).toBitVec.setWidth 32 = w32 (j - 1) := by
    rcases (by lia : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl <;> decide
  have h2jm1 : w32 (j - 1) <<< (1 : Int64).toBitVec.toNat = w32 (2 * (j - 1)) := by
    rcases (by lia : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl <;> decide
  have h2jm1p1 : w32 (2 * (j - 1)) + (1 : Int64).toBitVec.setWidth 32 = w32 (2 * (j - 1) + 1) := by
    rcases (by lia : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl <;> decide
  obtain ⟨cL1, trL1, hcmL1, hblkL1, hpcL1, hntL1, hnpL1, h14L1, h2L1⟩ :=
    run_blk cert_p0cBwdLw1 hpc hnt hnp hld
      (P := fun c => getSReg c .x14 = w32 j ∧ getSReg c .x2 = c0Sp)
      (pre_lw hsp (i64w 0x12c 0x12c#32) h12cL fun _ => trivial)
      (ev_lw hsp (i64w 0x12c 0x12c#32) hjM <| ev_done ⟨by sreg, by sreg; exact hsp⟩)
  obtain ⟨cSub1, trSub1, hcmSub1, hblkSub1, hpcSub1, hntSub1, hnpSub1, h11Sub1, h2Sub1⟩ :=
    run_blk cert_p0cBwdSub1 (hpcL1.trans (by decide)) hntL1 hnpL1 hld
      (P := fun c => getSReg c .x11 = w32 (j - 1) ∧ getSReg c .x2 = c0Sp)
      ⟨trivial, trivial⟩
      (ev_addi h14L1 hjm1 <| ev_done ⟨by sreg, by sreg; exact h2L1⟩)
  obtain ⟨cSh1, trSh1, hcmSh1, hblkSh1, hpcSh1, hntSh1, hnpSh1, h2Sh1, h10Sh1, h11Sh1⟩ :=
    run_blk cert_p0cBwdSh1 (hpcSub1.trans (by decide)) hntSub1 hnpSub1 hld
      (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x10 = c0Slot 0 ∧
        getSReg c .x11 = w32 (2 * (j - 1)))
      ⟨trivial, trivial, trivial⟩
      (ev_slli h11Sub1 h2jm1 <|
        ev_add (v := c0Slot 0) (gr_x0 _) (by sreg; exact h2Sub1) (by rw [BitVec.zero_add]; rfl) <|
        ev_done ⟨by sreg; exact h2Sub1, by sreg, by sreg⟩)
  have hjLd1 := coreIoExec_jal_tgt 0 0xc4c .x1 (c0RelI64 0x96c 0xc4c) 2 0x96c#32 0xc4e#32
    cert_p0cBwdLd1J (by decide) (by decide) (by decide) cSh1 im0 (hpcSh1.trans (by decide)) hntSh1
      hnpSh1 hld
  let cJL1 := { setSReg cSh1 .x1 0xc4e#32 with pc := 0x96c#32 }
  obtain ⟨trLd1, cLd1, im1, hcmLd1, hexLd1, hpcLd1, hntLd1, hnpLd1, hld1, hag1, hrdX1, _, hspLd1⟩ :=
    c0_ld_ovl_exec cJL1 im0 (c0Slot 0) (w32 (2 * (j - 1))) 0xc4e#32 xOvl hxL
      (by decide) (by decide) (by decide) rfl
      ((setSReg_trapped ..).trans hntSh1) ((setSReg_pendingWb ..).trans hnpSh1) hld
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h2Sh1)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h10Sh1)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h11Sh1)
      ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
  have hjM1 : im1.readWord ((c0Sp + 0x12c#32).extractLsb' 2 10) = w32 j := by
    rw [hag1 _ (by decide) (Or.inr (by decide))]
    exact hjM
  obtain ⟨cL2, trL2, hcmL2, hblkL2, hpcL2, hntL2, hnpL2, h14L2, h2L2⟩ :=
    run_blk cert_p0cBwdLw2 hpcLd1 hntLd1 hnpLd1 hld1
      (P := fun c => getSReg c .x14 = w32 j ∧ getSReg c .x2 = c0Sp)
      (pre_lw hspLd1 (i64w 0x12c 0x12c#32) h12cL fun _ => trivial)
      (ev_lw hspLd1 (i64w 0x12c 0x12c#32) hjM1 <| ev_done ⟨by sreg, by sreg; exact hspLd1⟩)
  obtain ⟨cSub2, trSub2, hcmSub2, hblkSub2, hpcSub2, hntSub2, hnpSub2, h11Sub2, h2Sub2⟩ :=
    run_blk cert_p0cBwdSub2 (hpcL2.trans (by decide)) hntL2 hnpL2 hld1
      (P := fun c => getSReg c .x11 = w32 (j - 1) ∧ getSReg c .x2 = c0Sp)
      ⟨trivial, trivial⟩
      (ev_addi h14L2 hjm1 <| ev_done ⟨by sreg, by sreg; exact h2L2⟩)
  obtain ⟨cSh2, trSh2, hcmSh2, hblkSh2, hpcSh2, hntSh2, hnpSh2, h2Sh2, h10Sh2, h11Sh2⟩ :=
    run_blk cert_p0cBwdSh2 (hpcSub2.trans (by decide)) hntSub2 hnpSub2 hld1
      (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x10 = c0Slot 1 ∧
        getSReg c .x11 = w32 (2 * (j - 1) + 1))
      ⟨trivial, trivial, trivial, trivial⟩
      (ev_slli h11Sub2 h2jm1 <| ev_addi (by sreg) h2jm1p1 <|
        ev_addi (v := c0Slot 1) (by sreg; exact h2Sub2) (by decide) <|
        ev_done ⟨by sreg; exact h2Sub2, by sreg, by sreg⟩)
  have hjLd2 := coreIoExec_jal_tgt 0 0xc5c .x1 (c0RelI64 0x96c 0xc5c) 2 0x96c#32 0xc5e#32
    cert_p0cBwdLd2J (by decide) (by decide) (by decide) cSh2 im1 (hpcSh2.trans (by decide)) hntSh2
      hnpSh2 hld1
  let cJL2 := { setSReg cSh2 .x1 0xc5e#32 with pc := 0x96c#32 }
  obtain ⟨trLd2, cLd2, im2, hcmLd2, hexLd2, hpcLd2, hntLd2, hnpLd2, hld2, hag2, hrdY2, _, hspLd2⟩ :=
    c0_ld_ovl_exec cJL2 im1 (c0Slot 1) (w32 (2 * (j - 1) + 1)) 0xc5e#32 yOvl hyL
      (by decide) (by decide) (by decide) rfl
      ((setSReg_trapped ..).trans hntSh2) ((setSReg_pendingWb ..).trans hnpSh2) hld1
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h2Sh2)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h10Sh2)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h11Sh2)
      ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
  let sIn := setC0Slot (setC0Slot s ⟨0, by decide⟩ xOvl) ⟨1, by decide⟩ yOvl
  have hsInV : sIn.valid := c0p0c_valid_set (c0p0c_valid_set hsv ⟨0, by decide⟩ hxL hxLt)
    ⟨1, by decide⟩ hyL hyLt
  have hsInM : sIn.inMem im2 :=
    c0p0c_slots_set_fetch (c0p0c_slots_set_fetch hsm hag1 hrdX1) hag2 hrdY2
  have hjM2 : im2.readWord ((c0Sp + 0x12c#32).extractLsb' 2 10) = w32 j := by
    rw [hag2 _ (by decide) (Or.inr (by decide))]
    exact hjM1
  obtain ⟨cPtr, trPtr, hcmPtr, hblkPtr, hpcPtr, hntPtr, hnpPtr, h2Ptr, h10Ptr⟩ :=
    run_blk cert_p0cBwdPtr hpcLd2 hntLd2 hnpLd2 hld2
      (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x10 = w32 0x0dce)
      ⟨trivial, trivial, trivial⟩
      (ev_auipc (v := 0xc5e#32) (by rw [hpcLd2]; decide) <|
        ev_addi (v := w32 0x0dce) (by sreg) (by decide) <|
        ev_done ⟨by sreg; exact hspLd2, by sreg⟩)
  have hjBc := coreIoExec_jal_tgt 0 0xc66 .x1 (c0RelI64 0x984 0xc66) 2 0x984#32 0xc68#32
    cert_p0cBwdBcJ (by decide) (by decide) (by decide) cPtr im2 (hpcPtr.trans (by decide)) hntPtr
      hnpPtr hld2
  let cJB := { setSReg cPtr .x1 0xc68#32 with pc := 0x984#32 }
  have hBcRes := c0_run_bc_exec c0BcBwdNorm 0x0dce cJB im2 0xc68#32 sIn
    (by decide) (by decide) (by decide) (c0_bc_read_helper c0_bc_bwd_norm_eq) c0_bwd_opM c0_bwd_term
    hsInV hsInM rfl ((setSReg_trapped ..).trans hntPtr) ((setSReg_pendingWb ..).trans hnpPtr) hld2
    ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h2Ptr)
    ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h10Ptr)
    ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
  rcases hNeq : c0BcProgSpec c0BcBwdNorm sIn with ⟨cmN, sN⟩
  rw [hNeq] at hBcRes
  obtain ⟨trBc, cBc, imBc, hcmBc, hexBc, hpcBc, hntBc, hnpBc, hldBc, _, hspBc, hsmN, hpresBc⟩ :=
    hBcRes
  have hsNv : sN.valid := by
    have hv := (c0BcProgSpec_toFp c0BcBwdNorm sIn hsInV).1
    rw [hNeq] at hv
    exact hv
  have hjBcM : imBc.readWord ((c0Sp + 0x12c#32).extractLsb' 2 10) = w32 j :=
    (hpresBc _ (Or.inr (by decide))).trans hjM2
  obtain ⟨cHdr, trHdr, hcmHdr, hblkHdr, hpcHdr, hntHdr, hnpHdr, h2Hdr⟩ :=
    run_blk cert_p0cBwdHdr hpcBc hntBc hnpBc hldBc (P := fun c => getSReg c .x2 = c0Sp)
      (pre_lw hspBc (i64w 0x12c 0x12c#32) h12cL fun _ => ⟨trivial, trivial, trivial, trivial⟩)
      (ev_lw hspBc (i64w 0x12c 0x12c#32) hjBcM <|
        ev_addi (v := 3#32) (gr_x0 _) (by decide) <|
        ev_push (v := 3#32) (by sreg) <| ev_push (v := w32 j) (by sreg) <|
        ev_done (by sreg; exact hspBc))
  obtain ⟨trPX, cPX, hcmPX, hexPX, hpcPX, hntPX, hnpPX, hspPX⟩ :=
    c0_call_1arg_push_exec 0xc72 2 0 (by decide) (Or.inl ⟨rfl, by decide⟩)
      (.imm .addi .x10 .x2 0x40) cert_p0cBwdPX
      (mk_setup1_addi 0xc72 2 0x40 (by decide) (by decide))
      0x8d4 rfl cert_p0cBwdPXJ (by decide) (by decide) cHdr imBc (sN ⟨2, by decide⟩)
      (hsNv ⟨2, by decide⟩).1 (hsmN ⟨2, by decide⟩) (hpcHdr.trans (by decide)) hntHdr hnpHdr hldBc
        h2Hdr
  obtain ⟨trPY, cPY, hcmPY, hexPY, hpcPY, hntPY, hnpPY, hspPY⟩ :=
    c0_call_1arg_push_exec 0xc76 3 2 (by decide) (Or.inr ⟨rfl, by decide⟩)
      (.imm .addi .x10 .x2 0x60) cert_p0cBwdPY
      (mk_setup1_addi 0xc76 3 0x60 (by decide) (by decide))
      0x8f8 rfl cert_p0cBwdPYJ (by decide) (by decide) cPX imBc (sN ⟨3, by decide⟩)
      (hsNv ⟨3, by decide⟩).1 (hsmN ⟨3, by decide⟩) hpcPX hntPX hnpPX hldBc hspPX
  obtain ⟨cChk, trChk, hcmChk, hblkChk, hpcChk, hntChk, hnpChk, h14Chk, h13Chk, h2Chk⟩ :=
    run_blk cert_p0cBwdChk hpcPY hntPY hnpPY hldBc
      (P := fun c => getSReg c .x14 = w32 j ∧ getSReg c .x13 = 1#32 ∧ getSReg c .x2 = c0Sp)
      (pre_lw hspPY (i64w 0x12c 0x12c#32) h12cL fun _ => ⟨trivial, trivial⟩)
      (ev_lw hspPY (i64w 0x12c 0x12c#32) hjBcM <| ev_addi (v := 1#32) (gr_x0 _) (by decide) <|
        ev_done ⟨by sreg, by sreg, by sreg; exact hspPY⟩)
  have hPreEx : CoreIoExec 0 _ (fun c im => c = c0 ∧ im = im0) (fun c im => c = cChk ∧ im = imBc) :=
    (ct (ct (ct (ct (ct (ct (ct (ct (ct (ct (ct (ct (ct (ct (ct (ct hblkL1 hblkSub1) hblkSh1)
      hjLd1) hexLd1) hblkL2) hblkSub2) hblkSh2) hjLd2) hexLd2) hblkPtr) hjBc) hexBc) hblkHdr)
      hexPX) hexPY) hblkChk).conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)
  refine ⟨_, cChk, imBc, ?_, hPreEx, hpcChk.trans (by decide), hntChk, hnpChk, hldBc, h2Chk,
    h14Chk, h13Chk, by rw [hNeq]; exact hsNv, by rw [hNeq]; exact hsmN, hjBcM,
    fun w hw => by
      have h0N : (c0Slot 0).toNat / 4 = 944 := by decide
      have h1N : (c0Slot 1).toNat / 4 = 952 := by decide
      rw [hpresBc w (Or.inl hw), hag2 w (by lia) (Or.inr (by lia)),
        hag1 w (by lia) (Or.inr (by lia))]⟩
  rw [hNeq]
  simp only [commProj_append, hcmL1, hcmSub1, hcmSh1, hcmLd1, hcmL2, hcmSub2, hcmSh2, hcmLd2,
    hcmPtr, hcmBc, hcmHdr, hcmPX, hcmPY, hcmChk, commProj, BioIoOp.isComm,
    Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil, List.append_assoc,
    show (2 = 0) = False from by decide]

private theorem c0_p0c_bwd_iter_exec (j : Nat) (hj1 : 1 ≤ j) (hj3 : j ≤ 3)
    (c0 : CSt) (im0 : Imem) (s : C0Slots) (xOvl yOvl hOvl : L32)
    (hsv : s.valid) (hsm : s.inMem im0)
    (hxL : xOvl.length = 8) (hxLt : words32Nat xOvl < p256)
    (hyL : yOvl.length = 8) (hyLt : words32Nat yOvl < p256)
    (hhL : hOvl.length = 8) (hhLt : words32Nat hOvl < p256)
    (hjM : im0.readWord ((c0Sp + 0x12c#32).extractLsb' 2 10) = w32 j)
    (hpc : c0.pc = 0xc40#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) :
    let sIn := setC0Slot (setC0Slot s ⟨0, by decide⟩ xOvl) ⟨1, by decide⟩ yOvl
    let rN := c0BcProgSpec c0BcBwdNorm sIn
    let xOut := rN.2 ⟨2, by decide⟩
    let yOut := rN.2 ⟨3, by decide⟩
    let invZNext := natToWords32 8 (montMul (words32Nat (rN.2 ⟨4, by decide⟩)) (words32Nat hOvl))
    let sEnd := if j = 1 then rN.2
      else setC0Slot (setC0Slot rN.2 ⟨5, by decide⟩ hOvl) ⟨4, by decide⟩ invZNext
    let tailOps := if j = 1 then []
      else c0FetchComm 6#32 (w32 (j + 4)) hOvl ++ c0P0MulComm (rN.2 ⟨4, by decide⟩) hOvl
    ∃ tr c1 im1,
      commProj tr =
        c0FetchComm 6#32 (w32 (2 * (j - 1))) xOvl ++
        c0FetchComm 6#32 (w32 (2 * (j - 1) + 1)) yOvl ++
        rN.1 ++ [.fifoPush 0 3#32, .fifoPush 0 (w32 j)] ++
        xOut.map (.fifoPush 0) ++ yOut.map (.fifoPush 2) ++ tailOps ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = (if j = 1 then 0xca0#32 else 0xc40#32) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      getSReg c1 .x2 = c0Sp ∧ sEnd.valid ∧ sEnd.inMem im1 ∧
      (j ≠ 1 → im1.readWord ((c0Sp + 0x12c#32).extractLsb' 2 10) = w32 (j - 1)) ∧
      (∀ w : BitVec 10, 1008 ≤ w.toNat ∧ w.toNat < 1016 → im1.readWord w = im0.readWord w) := by
  have h12cL : isLocalWordAddr (c0Sp + 0x12c#32) := by refine ⟨?_, ?_⟩ <;> decide
  have h12cS : isMegaStackWordAddr 0 (c0Sp + 0x12c#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have hjm1 : w32 j + (-1 : Int64).toBitVec.setWidth 32 = w32 (j - 1) := by
    rcases (by lia : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl <;> decide
  let sIn := setC0Slot (setC0Slot s ⟨0, by decide⟩ xOvl) ⟨1, by decide⟩ yOvl
  obtain ⟨trPre, cChk, imBc, hcmPre, hPreEx, hpcChk, hntChk, hnpChk, hldBc, h2Chk, h14Chk, h13Chk,
    hsNv, hsmN, hjBcM, hpresPre⟩ :=
    c0_p0c_bwd_iter_pre_exec j hj1 hj3 c0 im0 s xOvl yOvl hsv hsm hxL hxLt hyL hyLt hjM
      hpc hnt hnp hld hsp
  rcases hNeq : c0BcProgSpec c0BcBwdNorm sIn with ⟨cmN, sN⟩
  rw [hNeq] at hcmPre hsNv hsmN
  dsimp only at hcmPre hsNv hsmN
  have hbr := coreIoExec_branch_tgt 0 0xc80 0 .x14 .x13 32 4 0xca0#32 0xc84#32 cert_p0cBwdBr
    (by decide) (by decide) (by decide) cChk imBc hpcChk hntChk hnpChk hldBc
  by_cases hjEq1 : j = 1
  · subst hjEq1
    have hcT : branchCond 0 (getSReg cChk .x14) (getSReg cChk .x13) = true := by
      rw [h14Chk, h13Chk]
      rfl
    have hbr' : CoreIoExec 0 [(0xc80#32, .pure)] (fun c im => c = cChk ∧ im = imBc)
        (fun c im => c = { cChk with pc := 0xca0#32 } ∧ im = imBc ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcT] using hbr
    refine ⟨_, { cChk with pc := 0xca0#32 }, imBc, ?_, hPreEx.trans hbr', rfl, hntChk, hnpChk,
      hldBc, (getSReg_with_pc ..).trans h2Chk, by rw [hNeq]; exact hsNv,
      by rw [hNeq]; exact hsmN, fun h => absurd rfl h, hpresPre⟩
    rw [hNeq]
    simp only [commProj_append, hcmPre, show commProj [(0xc80#32, .pure)] = [] from rfl,
      List.append_nil, List.append_assoc, ↓reduceIte]
  · have hcF : branchCond 0 (getSReg cChk .x14) (getSReg cChk .x13) = false := by
      rw [h14Chk, h13Chk]
      rcases (by lia : j = 2 ∨ j = 3) with rfl | rfl <;> decide
    have hbr' : CoreIoExec 0 [(0xc80#32, .pure)] (fun c im => c = cChk ∧ im = imBc)
        (fun c im => c = { cChk with pc := 0xc84#32 } ∧ im = imBc ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcF] using hbr
    have hj4 : w32 j + (4 : Int64).toBitVec.setWidth 32 = w32 (j + 4) := by
      rcases (by lia : j = 2 ∨ j = 3) with rfl | rfl <;> decide
    let cChk' := { cChk with pc := 0xc84#32 }
    have h2Chk' : getSReg cChk' .x2 = c0Sp := (getSReg_with_pc ..).trans h2Chk
    have h14Chk' : getSReg cChk' .x14 = w32 j := (getSReg_with_pc ..).trans h14Chk
    obtain ⟨cLHa, trLHa, hcmLHa, hblkLH, hpcLH, hntLH, hnpLH, h2LH, h10LH, h11LH⟩ :=
      run_blk cert_p0cBwdLdH (c := cChk') rfl hntChk hnpChk hldBc
        (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x10 = c0Slot 5 ∧
          getSReg c .x11 = w32 (j + 4))
        ⟨trivial, trivial, trivial⟩
        (ev_addi h14Chk' hj4 <| ev_addi (v := c0Slot 5) (by sreg; exact h2Chk') (by decide) <|
          ev_done ⟨by sreg; exact h2Chk', by sreg, by sreg⟩)
    have hjLH := coreIoExec_jal_tgt 0 0xc8a .x1 (c0RelI64 0x96c 0xc8a) 2 0x96c#32 0xc8c#32
      cert_p0cBwdLdHJ (by decide) (by decide) (by decide) cLHa imBc (hpcLH.trans (by decide)) hntLH
        hnpLH hldBc
    let cJLH := { setSReg cLHa .x1 0xc8c#32 with pc := 0x96c#32 }
    obtain ⟨trLH, cLH, imLH, hcmLH, hexLH, hpcLH', hntLH', hnpLH', hldLH, hagLH, hrdH, _, hspLH⟩ :=
      c0_ld_ovl_exec cJLH imBc (c0Slot 5) (w32 (j + 4)) 0xc8c#32 hOvl hhL
        (by decide) (by decide) (by decide) rfl
        ((setSReg_trapped ..).trans hntLH) ((setSReg_pendingWb ..).trans hnpLH) hldBc
        ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h2LH)
        ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h10LH)
        ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h11LH)
        ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
    have hsmLH : (setC0Slot sN ⟨5, by decide⟩ hOvl).inMem imLH :=
      c0p0c_slots_set_fetch hsmN hagLH hrdH
    obtain ⟨trMs, cMs, hcmMs, hexMs, hpcMs, hntMs, hnpMs, h1Ms, h2Ms, h10Ms, h11Ms, h12Ms⟩ :=
      c0_call_setup3_exec 0xc8c 0xc92 0x942 0xc94 4 4 5 3 2 p0cBwdMulHOps cert_p0cBwdMulH
        (mk_setup3_ev p0cBwdMulHOps 0xc8c 0xc92 4 4 5 (by decide)
          (fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩)
          (fun _ _ hsp' => ev_addi (v := c0Slot 4) hsp' (by decide) <|
            ev_addi (v := c0Slot 4) (by sreg; exact hsp') (by decide) <|
            ev_addi (v := c0Slot 5) (by sreg; exact hsp') (by decide) <|
            ev_done ⟨by sreg; exact hsp', by sreg, by sreg, by sreg⟩))
        cert_p0cBwdMulHJ (by decide) (by decide) (by decide) cLH imLH hpcLH' hntLH' hnpLH' hldLH
          hspLH
    obtain ⟨trM, cM, imM, hcmM, hexM, hpcM, hntM, hnpM, hldM, hagM, hrdInv, _, hspM⟩ :=
      c0_p0_mul_exec cMs imLH (c0Slot 4) (c0Slot 4) (c0Slot 5) 0xc94#32
        (sN ⟨4, by decide⟩) hOvl (hsNv ⟨4, by decide⟩).1 hhL (hsNv ⟨4, by decide⟩).2 hhLt
        hpcMs hntMs hnpMs hldLH h2Ms h1Ms (by decide) h10Ms h11Ms h12Ms
        (by decide) (by decide) (by decide) (by decide) (by decide) (hsmLH ⟨4,
          by decide⟩) (by decide)
        (by decide) (by decide) hrdH (by decide)
    let invZNext := natToWords32 8 (montMul (words32Nat (sN ⟨4, by decide⟩)) (words32Nat hOvl))
    have ⟨hinvL, hinvLt⟩ := c0_natToWords_lt (montMul_lt (words32Nat (sN ⟨4,
      by decide⟩)) (words32Nat hOvl))
    have hjMM : imM.readWord ((c0Sp + 0x12c#32).extractLsb' 2 10) = w32 j := by
      rw [c0Word_agree_mul (by decide) hagM _ (by decide), hagLH _ (by decide) (Or.inr (by decide))]
      exact hjBcM
    obtain ⟨cL3, trL3, hcmL3, hblkL3, hpcL3, hntL3, hnpL3, h14L3, h2L3⟩ :=
      run_blk cert_p0cBwdLw3 hpcM hntM hnpM hldM
        (P := fun c => getSReg c .x14 = w32 j ∧ getSReg c .x2 = c0Sp)
        (pre_lw hspM (i64w 0x12c 0x12c#32) h12cL fun _ => trivial)
        (ev_lw hspM (i64w 0x12c 0x12c#32) hjMM <| ev_done ⟨by sreg, by sreg; exact hspM⟩)
    obtain ⟨cDec, trDec, hcmDec, hblkDec, hpcDec, hntDec, hnpDec, h14Dec, h2Dec⟩ :=
      run_blk cert_p0cBwdDec (hpcL3.trans (by decide)) hntL3 hnpL3 hldM
        (P := fun c => getSReg c .x14 = w32 (j - 1) ∧ getSReg c .x2 = c0Sp)
        ⟨trivial, trivial⟩
        (ev_addi h14L3 hjm1 <| ev_done ⟨by sreg, by sreg; exact h2L3⟩)
    let imEnd := imM.writeWord ((c0Sp + 0x12c#32).extractLsb' 2 10) (w32 (j - 1))
    obtain ⟨cSw, trSw, hcmSw, hblkSw, hpcSw, hntSw, hnpSw, h2Sw⟩ :=
      run_blk cert_p0cBwdSw (hpcDec.trans (by decide)) hntDec hnpDec hldM (imF := imEnd)
        (P := fun c => getSReg c .x2 = c0Sp)
        (pre_sw h2Dec (i64w 0x12c 0x12c#32) h12cS fun _ => trivial)
        (ev_sw h2Dec h14Dec (i64w 0x12c 0x12c#32) <| ev_done (by sreg; exact h2Dec))
    have hagEnd : imemAgreeOutside imM imEnd 1019 1020 :=
      imemAgreeOutside_writeWord_addr (a := c0Sp + 0x12c#32) (by decide) (by decide) (by decide)
    have hldEnd : MegaImemLoaded 0 imEnd := megaImemLoaded_writeWord_stack hldM h12cS
    have hjBk := coreIoExec_jal_tgt 0 0xc9e .x0 (c0RelI64 0xc40 0xc9e) 2 0xc40#32 0xca0#32
      cert_p0cBwdJmp (by decide) (by decide) (by decide) cSw imEnd (hpcSw.trans (by decide)) hntSw
        hnpSw hldEnd
    have hexTail :=
      ct (ct (ct (ct ((ct (ct (ct (ct (hPreEx.trans hbr') hblkLH) hjLH) hexLH) hexMs).trans
        hexM) hblkL3) hblkDec) hblkSw) hjBk
    refine ⟨_, { cSw with pc := 0xc40#32 }, imEnd, ?_, hexTail, (by rw [ite_eq_right hjEq1]),
      hntSw, hnpSw, hldEnd, (getSReg_with_pc ..).trans h2Sw,
      (by rw [hNeq, ite_eq_right hjEq1]
          exact c0p0c_valid_set (c0p0c_valid_set hsNv ⟨5, by decide⟩ hhL hhLt) ⟨4,
            by decide⟩ hinvL hinvLt),
      (by rw [hNeq, ite_eq_right hjEq1]
          exact c0p0c_slots_write_hi (c0p0c_slots_set_mul (by decide) hsmLH hagM hrdInv)
            (imemAgreeOutside_mono hagEnd (by decide) (by decide))),
      fun _ => WordMem.readWord_writeWord_same ..,
      fun w hw => by
        have h5N : (c0Slot 5).toNat / 4 = 984 := by decide
        rw [hagEnd w (Or.inl (by lia)), c0Word_agree_mul (by decide) hagM w (by lia),
          hagLH w (by lia) (Or.inr (by lia)), hpresPre w hw]⟩
    rw [hNeq, ite_eq_right hjEq1]
    simp only [commProj_append, hcmPre, hcmLHa, hcmLH, hcmMs, hcmM, hcmL3, hcmDec, hcmSw,
      commProj, BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte,
      List.nil_append, List.append_nil, List.append_assoc]

/-! ## 3. Complete Phase-0C Co-Z Table Construction (`0xbba..0xcc0`) -/

noncomputable def c0Phase0CSpec (qxM qyM dP u1 u2 : L32) (sInit : C0Slots) :
    List BioIoOp × L32 × L32 × L32 × L32 × L32 × L32 × L32 :=
  let s0 := setC0Slot (setC0Slot (setC0Slot sInit ⟨0, by decide⟩ qxM) ⟨1, by decide⟩ qyM)
    ⟨2, by decide⟩ constRPWords
  let rDblu := c0BcProgSpec c0BcDblu s0
  let sD := setC0Slot rDblu.2 ⟨2, by decide⟩ (rDblu.2 ⟨6, by decide⟩)
  let rZ0 := c0BcProgSpec c0BcZaddu sD
  let rZ1 := c0BcProgSpec c0BcZaddu rZ0.2
  let rZ2 := c0BcProgSpec c0BcZaddu rZ1.2
  let zFinal := rZ2.2 ⟨4, by decide⟩
  let invZ3 := natToWords32 8 (montMul (words32Nat dP) (words32Nat constInv2PR3Words))
  let sM0 := setC0Slot (setC0Slot rZ2.2 ⟨5, by decide⟩ constInv2PR3Words) ⟨4, by decide⟩ invZ3
  let sB3 := setC0Slot (setC0Slot sM0 ⟨0, by decide⟩ (rZ2.2 ⟨2, by decide⟩))
    ⟨1, by decide⟩ (rZ2.2 ⟨3, by decide⟩)
  let rN3 := c0BcProgSpec c0BcBwdNorm sB3
  let x7Q := rN3.2 ⟨2, by decide⟩
  let y7Q := rN3.2 ⟨3, by decide⟩
  let h3 := rZ2.2 ⟨5, by decide⟩
  let invZ2 := natToWords32 8 (montMul (words32Nat (rN3.2 ⟨4, by decide⟩)) (words32Nat h3))
  let sM2 := setC0Slot (setC0Slot rN3.2 ⟨5, by decide⟩ h3) ⟨4, by decide⟩ invZ2
  let sB2 := setC0Slot (setC0Slot sM2 ⟨0, by decide⟩ (rZ1.2 ⟨2, by decide⟩))
    ⟨1, by decide⟩ (rZ1.2 ⟨3, by decide⟩)
  let rN2 := c0BcProgSpec c0BcBwdNorm sB2
  let x5Q := rN2.2 ⟨2, by decide⟩
  let y5Q := rN2.2 ⟨3, by decide⟩
  let h2 := rZ1.2 ⟨5, by decide⟩
  let invZ1 := natToWords32 8 (montMul (words32Nat (rN2.2 ⟨4, by decide⟩)) (words32Nat h2))
  let sM1 := setC0Slot (setC0Slot rN2.2 ⟨5, by decide⟩ h2) ⟨4, by decide⟩ invZ1
  let sB1 := setC0Slot (setC0Slot sM1 ⟨0, by decide⟩ (rZ0.2 ⟨2, by decide⟩))
    ⟨1, by decide⟩ (rZ0.2 ⟨3, by decide⟩)
  let rN1 := c0BcProgSpec c0BcBwdNorm sB1
  let x3Q := rN1.2 ⟨2, by decide⟩
  let y3Q := rN1.2 ⟨3, by decide⟩
  let ops :=
    [.fifoPush 0 3#32, .fifoPush 0 0#32] ++ qxM.map (.fifoPush 0) ++ qyM.map (.fifoPush 2) ++
    c0FetchComm 4#32 1#32 constRPWords ++ rDblu.1 ++
    rZ0.1 ++ c0StOvlComm 0#32 (rZ0.2 ⟨2, by decide⟩) ++ c0StOvlComm 1#32 (rZ0.2 ⟨3, by decide⟩) ++
    rZ1.1 ++ c0StOvlComm 2#32 (rZ1.2 ⟨2, by decide⟩) ++ c0StOvlComm 3#32 (rZ1.2 ⟨3, by decide⟩) ++
      c0StOvlComm 6#32 h2 ++
    rZ2.1 ++ c0StOvlComm 4#32 (rZ2.2 ⟨2, by decide⟩) ++ c0StOvlComm 5#32 (rZ2.2 ⟨3, by decide⟩) ++
      c0StOvlComm 7#32 h3 ++
    zFinal.map (.fifoPush 2) ++ dP.map (.fifoPop 3) ++
    c0FetchComm 4#32 4#32 constInv2PR3Words ++ c0P0MulComm dP constInv2PR3Words ++
    c0FetchComm 6#32 4#32 (rZ2.2 ⟨2, by decide⟩) ++ c0FetchComm 6#32 5#32 (rZ2.2 ⟨3, by decide⟩) ++
      rN3.1 ++ [.fifoPush 0 3#32, .fifoPush 0 3#32] ++ x7Q.map (.fifoPush 0) ++
        y7Q.map (.fifoPush 2) ++
      c0FetchComm 6#32 7#32 h3 ++ c0P0MulComm (rN3.2 ⟨4, by decide⟩) h3 ++
    c0FetchComm 6#32 2#32 (rZ1.2 ⟨2, by decide⟩) ++ c0FetchComm 6#32 3#32 (rZ1.2 ⟨3, by decide⟩) ++
      rN2.1 ++ [.fifoPush 0 3#32, .fifoPush 0 2#32] ++ x5Q.map (.fifoPush 0) ++
        y5Q.map (.fifoPush 2) ++
      c0FetchComm 6#32 6#32 h2 ++ c0P0MulComm (rN2.2 ⟨4, by decide⟩) h2 ++
    c0FetchComm 6#32 0#32 (rZ0.2 ⟨2, by decide⟩) ++ c0FetchComm 6#32 1#32 (rZ0.2 ⟨3, by decide⟩) ++
      rN1.1 ++ [.fifoPush 0 3#32, .fifoPush 0 1#32] ++ x3Q.map (.fifoPush 0) ++
        y3Q.map (.fifoPush 2) ++
    u1.map (.fifoPop 3) ++ u2.map (.fifoPop 3) ++
    [.fifoPush 0 0#32, .fifoPush 0 1#32] ++ u1.map (.fifoPush 0) ++ u2.map (.fifoPush 0) ++
    c0WaitComm
  (ops, zFinal, x7Q, y7Q, x5Q, y5Q, x3Q, y3Q)

private theorem c0_phase0c_fwd_all_exec (c0 : CSt) (im0 : Imem) (sInit : C0Slots)
    (qxM qyM : L32) (hsV : sInit.validMask (fun i => decide (i.val < 2))) (hsM : sInit.inMem im0)
    (hqx : sInit ⟨0, by decide⟩ = qxM) (hqy : sInit ⟨1, by decide⟩ = qyM)
    (hpc : c0.pc = 0xbba#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) :
    let s0 := setC0Slot (setC0Slot (setC0Slot sInit ⟨0, by decide⟩ qxM) ⟨1, by decide⟩ qyM)
      ⟨2, by decide⟩ constRPWords
    let rDblu := c0BcProgSpec c0BcDblu s0
    let sD := setC0Slot rDblu.2 ⟨2, by decide⟩ (rDblu.2 ⟨6, by decide⟩)
    let rZ0 := c0BcProgSpec c0BcZaddu sD
    let rZ1 := c0BcProgSpec c0BcZaddu rZ0.2
    let rZ2 := c0BcProgSpec c0BcZaddu rZ1.2
    ∃ tr c1 im1,
      commProj tr =
        [.fifoPush 0 3#32, .fifoPush 0 0#32] ++ qxM.map (.fifoPush 0) ++ qyM.map (.fifoPush 2) ++
        c0FetchComm 4#32 1#32 constRPWords ++ rDblu.1 ++
        rZ0.1 ++ c0StOvlComm 0#32 (rZ0.2 ⟨2, by decide⟩) ++
          c0StOvlComm 1#32 (rZ0.2 ⟨3, by decide⟩) ++
        rZ1.1 ++ c0StOvlComm 2#32 (rZ1.2 ⟨2, by decide⟩) ++
          c0StOvlComm 3#32 (rZ1.2 ⟨3, by decide⟩) ++
          c0StOvlComm 6#32 (rZ1.2 ⟨5, by decide⟩) ++
        rZ2.1 ++ c0StOvlComm 4#32 (rZ2.2 ⟨2, by decide⟩) ++
          c0StOvlComm 5#32 (rZ2.2 ⟨3, by decide⟩) ++
          c0StOvlComm 7#32 (rZ2.2 ⟨5, by decide⟩) ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = 0xc24#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      getSReg c1 .x2 = c0Sp ∧ rZ0.2.valid ∧ rZ1.2.valid ∧ rZ2.2.valid ∧ rZ2.2.inMem im1 ∧
      (∀ w : BitVec 10, 1008 ≤ w.toNat ∧ w.toNat < 1016 → im1.readWord w = im0.readWord w) := by
  have h12cS : isMegaStackWordAddr 0 (c0Sp + 0x12c#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have hqxL : qxM.length = 8 := hqx ▸ (hsV ⟨0, by decide⟩ (by decide)).1
  have hqyL : qyM.length = 8 := hqy ▸ (hsV ⟨1, by decide⟩ (by decide)).1
  have hRPL : constRPWords.length = 8 := by decide
  have hRPLt : words32Nat constRPWords < p256 := by decide
  obtain ⟨c0A, tr0, hcm0, hblk0, hpc0, hnt0, hnp0, h2_0⟩ :=
    run_blk cert_p0cSend1Q hpc hnt hnp hld (P := fun c => getSReg c .x2 = c0Sp)
      ⟨trivial, trivial, trivial, trivial⟩
      (ev_addi (v := 3#32) (gr_x0 _) (by decide) <| ev_push (v := 3#32) (by sreg) <|
        ev_pushZero <| ev_done (by sreg; exact hsp))
  obtain ⟨trPX, cPX, hcmPX, hexPX, hpcPX, hntPX, hnpPX, hspPX⟩ :=
    c0_call_1arg_push_exec 0xbc0 0 0 (by decide) (Or.inl ⟨rfl, by decide⟩) (.bin .add .x10 .x0 .x2)
      cert_p0cP16X1 (mk_setup1_add0 0xbc0 (by decide))
      0x8d4 rfl cert_p0cP16X1J (by decide) (by decide) c0A im0 qxM hqxL (hqx ▸ hsM ⟨0, by decide⟩)
      (hpc0.trans (by decide)) hnt0 hnp0 hld h2_0
  obtain ⟨trPY, cPY, hcmPY, hexPY, hpcPY, hntPY, hnpPY, hspPY⟩ :=
    c0_call_1arg_push_exec 0xbc4 1 2 (by decide) (Or.inr ⟨rfl, by decide⟩)
      (.imm .addi .x10 .x2 0x20) cert_p0cP18Y1
      (mk_setup1_addi 0xbc4 1 0x20 (by decide) (by decide))
      0x8f8 rfl cert_p0cP18Y1J (by decide) (by decide) cPX im0 qyM hqyL (hqy ▸ hsM ⟨1, by decide⟩)
      hpcPX hntPX hnpPX hld hspPX
  obtain ⟨cFRP, trFRP, hcmFRP, hblkFRP, hpcFRP, hntFRP, hnpFRP, h2FRP, h10FRP, h11FRP⟩ :=
    run_blk cert_p0cFetchRP hpcPY hntPY hnpPY hld
      (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x10 = c0Slot 2 ∧ getSReg c .x11 = 1#32)
      ⟨trivial, trivial, trivial⟩
      (ev_addi (v := c0Slot 2) hspPY (by decide) <| ev_addi (v := 1#32) (gr_x0 _) (by decide) <|
        ev_done ⟨by sreg; exact hspPY, by sreg, by sreg⟩)
  have hjFRP := coreIoExec_jal_tgt 0 0xbcc .x1 (c0RelI64 0x94c 0xbcc) 2 0x94c#32 0xbce#32
    cert_p0cFetchRPJ (by decide) (by decide) (by decide) cFRP im0 (hpcFRP.trans (by decide)) hntFRP
      hnpFRP hld
  let cJRP := { setSReg cFRP .x1 0xbce#32 with pc := 0x94c#32 }
  obtain ⟨trRP, cRP, imRP, hcmRP, hexRP, hpcRP, hntRP, hnpRP, hldRP, hagRP, hrdRP, _, hspRP⟩ :=
    c0_fetch_const_exec cJRP im0 (c0Slot 2) 1#32 0xbce#32 constRPWords hRPL
      (by decide) (by decide) (by decide) rfl
      ((setSReg_trapped ..).trans hntFRP) ((setSReg_pendingWb ..).trans hnpFRP) hld
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h2FRP)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h10FRP)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h11FRP)
      ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
  have hs0Eq : setC0Slot (setC0Slot sInit ⟨0, by decide⟩ qxM) ⟨1, by decide⟩ qyM = sInit := by
    funext i
    dsimp only [setC0Slot]
    by_cases h1 : i = ⟨1, by decide⟩
    · subst h1
      rw [ite_eq_left rfl, hqy]
    · rw [ite_eq_right h1]; by_cases h0 : i = ⟨0, by decide⟩
      · subst h0
        rw [ite_eq_left rfl, hqx]
      · rw [ite_eq_right h0]
  let s0 := setC0Slot (setC0Slot (setC0Slot sInit ⟨0, by decide⟩ qxM) ⟨1, by decide⟩ qyM)
    ⟨2, by decide⟩ constRPWords
  have hs0V : s0.validMask (fun i => decide (i.val < 3)) := fun i hi => by
    dsimp only [s0]
    rw [hs0Eq]
    dsimp only [setC0Slot]
    by_cases h2 : i = ⟨2, by decide⟩
    · rw [ite_eq_left h2]
      exact ⟨hRPL, hRPLt⟩
    · rw [ite_eq_right h2]
      have hlt2 : i.val < 2 := by
        have h3 := of_decide_eq_true hi
        have hne : i.val ≠ 2 := fun h => h2 (Fin.ext h)
        lia
      exact hsV i (decide_eq_true hlt2)
  have hs0M : s0.inMem imRP := by
    dsimp only [s0]
    rw [hs0Eq]
    exact c0p0c_slots_set_fetch hsM hagRP hrdRP
  obtain ⟨cDP, trDP, hcmDP, hblkDP, hpcDP, hntDP, hnpDP, h2DP, h10DP⟩ :=
    run_blk cert_p0cDbluPtr hpcRP hntRP hnpRP hldRP
      (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x10 = w32 0x0d90)
      ⟨trivial, trivial, trivial⟩
      (ev_auipc (v := 0xbce#32) (by rw [hpcRP]; decide) <|
        ev_addi (v := w32 0x0d90) (by sreg) (by decide) <|
        ev_done ⟨by sreg; exact hspRP, by sreg⟩)
  have hjDb := coreIoExec_jal_tgt 0 0xbd6 .x1 (c0RelI64 0x984 0xbd6) 2 0x984#32 0xbd8#32
    cert_p0cDbluJ (by decide) (by decide) (by decide) cDP imRP (hpcDP.trans (by decide)) hntDP hnpDP
      hldRP
  let cJDb := { setSReg cDP .x1 0xbd8#32 with pc := 0x984#32 }
  have hDbRes := c0_run_bc_masked_exec c0BcDblu 0x0d90 cJDb imRP 0xbd8#32 s0
    (fun i => decide (i.val < 3))
    (by decide) (by decide) (by decide) (c0_bc_read_helper c0_bc_dblu_eq) c0_dblu_opM c0_dblu_term
    (by decide) hs0V hs0M rfl ((setSReg_trapped ..).trans hntDP)
      ((setSReg_pendingWb ..).trans hnpDP)
    hldRP ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h2DP)
    ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h10DP)
    ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
  rcases hDbeq : c0BcProgSpec c0BcDblu s0 with ⟨cmDb, sDb⟩
  rw [hDbeq] at hDbRes
  obtain ⟨trDb, cDb, imDb, hcmDb, hexDb, hpcDb, hntDb, hnpDb, hldDb, _, hspDb, hsDbmV, hsmDb,
    hpresDb⟩ := hDbRes
  have hsDbV : sDb.validMask (fun i => decide (i.val ≠ 7)) := fun i hi => hsDbmV i (by
    have h : ∀ j : Fin 8, j.val ≠ 7 → c0BcMaskOut c0BcDblu (fun k => decide (k.val < 3)) j = true :=
      by decide
    exact h i (of_decide_eq_true hi))
  obtain ⟨cCpa, trCpa, hcmCpa, hblkCp, hpcCp, hntCp, hnpCp, h2Cp, h10Cp, h11Cp⟩ :=
    run_blk cert_p0cCopy hpcDb hntDb hnpDb hldDb
      (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x10 = c0Slot 2 ∧ getSReg c .x11 = c0Slot 6)
      ⟨trivial, trivial, trivial⟩
      (ev_addi (v := c0Slot 2) hspDb (by decide) <|
        ev_addi (v := c0Slot 6) (by sreg; exact hspDb) (by decide) <|
        ev_done ⟨by sreg; exact hspDb, by sreg, by sreg⟩)
  have hjCp := coreIoExec_jal_tgt 0 0xbdc .x1 (c0RelI64 0x7b0 0xbdc) 2 0x7b0#32 0xbde#32
    cert_p0cCopyJ (by decide) (by decide) (by decide) cCpa imDb (hpcCp.trans (by decide)) hntCp
      hnpCp hldDb
  let cJCp := { setSReg cCpa .x1 0xbde#32 with pc := 0x7b0#32 }
  obtain ⟨trCp, cCp, imCp, hcmCp, hexCp, hpcCp', hntCp', hnpCp', hldCp, hagCp, hrdCp, hfrCp⟩ :=
    c0_copy8_exec cJCp imDb (c0Slot 2) (c0Slot 6) 0xbde#32 (sDb ⟨6, by decide⟩)
      (hsDbV ⟨6, by decide⟩ (by decide)).1 rfl
      ((setSReg_trapped ..).trans hntCp) ((setSReg_pendingWb ..).trans hnpCp) hldDb
      ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h10Cp)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h11Cp)
      (by decide) (by decide) (hsmDb ⟨6, by decide⟩) (by decide) (by decide) (by decide) (by decide)
  have hspCp : getSReg cCp .x2 = c0Sp :=
    (hfrCp .x2 (by decide) (by decide) (by decide) (by decide)).trans <|
      (getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h2Cp
  let imI0 := imCp.writeWord ((c0Sp + 0x12c#32).extractLsb' 2 10) 0#32
  obtain ⟨cI0, trI0, hcmI0, hblkI0, hpcI0, hntI0, hnpI0, hspI0⟩ :=
    run_blk cert_p0cInitI hpcCp' hntCp' hnpCp' hldCp (imF := imI0)
      (P := fun c => getSReg c .x2 = c0Sp)
      (pre_sw hspCp (i64w 0x12c 0x12c#32) h12cS fun _ => trivial)
      (ev_sw hspCp (gr_x0 _) (i64w 0x12c 0x12c#32) <| ev_done (by sreg; exact hspCp))
  have hagI0 : imemAgreeOutside imCp imI0 1019 1020 :=
    imemAgreeOutside_writeWord_addr (a := c0Sp + 0x12c#32) (by decide) (by decide) (by decide)
  have hldI0 : MegaImemLoaded 0 imI0 := megaImemLoaded_writeWord_stack hldCp h12cS
  let sD := setC0Slot sDb ⟨2, by decide⟩ (sDb ⟨6, by decide⟩)
  have hsDV : sD.validMask (fun i => decide (i.val ≠ 7)) := fun i hi => by
    dsimp only [sD, setC0Slot]
    by_cases h2 : i = ⟨2, by decide⟩
    · rw [ite_eq_left h2]; exact hsDbV ⟨6, by decide⟩ (by decide)
    · rw [ite_eq_right h2]
      exact hsDbV i hi
  have hsDM : sD.inMem imI0 :=
    c0p0c_slots_write_hi (c0p0c_slots_set_agree hsmDb hagCp hrdCp)
      (imemAgreeOutside_mono hagI0 (by decide) (by decide))
  rcases hZ0 : c0BcProgSpec c0BcZaddu sD with ⟨cmZ0, sZ0⟩
  rcases hZ1 : c0BcProgSpec c0BcZaddu sZ0 with ⟨cmZ1, sZ1⟩
  rcases hZ2 : c0BcProgSpec c0BcZaddu sZ1 with ⟨cmZ2, sZ2⟩
  obtain ⟨trF0, cF0, imF0, hcmF0, hexF0, hpcF0, hntF0, hnpF0, hldF0, hspF0, hsZ0V, hsZ0M, hiF0,
    hprF0⟩ :=
    c0_p0c_fwd_iter_exec 0 (by decide) cI0 imI0 sD hsDV hsDM
      (WordMem.readWord_writeWord_same ..) (hpcI0.trans (by decide)) hntI0 hnpI0 hldI0 hspI0
  rw [hZ0] at hcmF0 hsZ0V hsZ0M
  dsimp only at hcmF0 hsZ0V hsZ0M
  obtain ⟨trF1, cF1, imF1, hcmF1, hexF1, hpcF1, hntF1, hnpF1, hldF1, hspF1, hsZ1V, hsZ1M, hiF1,
    hprF1⟩ :=
    c0_p0c_fwd_iter_exec 1 (by decide) cF0 imF0 sZ0 (fun i _ => hsZ0V i) hsZ0M hiF0
      (by simpa using hpcF0) hntF0 hnpF0 hldF0 hspF0
  rw [hZ1] at hcmF1 hsZ1V hsZ1M
  dsimp only at hcmF1 hsZ1V hsZ1M
  obtain ⟨trF2, cF2, imF2, hcmF2, hexF2, hpcF2, hntF2, hnpF2, hldF2, hspF2, hsZ2V, hsZ2M, _,
    hprF2⟩ :=
    c0_p0c_fwd_iter_exec 2 (by decide) cF1 imF1 sZ1 (fun i _ => hsZ1V i) hsZ1M hiF1
      (by simpa using hpcF1) hntF1 hnpF1 hldF1 hspF1
  rw [hZ2] at hcmF2 hsZ2V hsZ2M
  dsimp only at hcmF2 hsZ2V hsZ2M
  have hexAll := ct (ct (ct (ct (ct (ct (ct (ct (ct (ct (ct (ct (ct (ct (ct hblk0 hexPX) hexPY)
    hblkFRP) hjFRP) hexRP) hblkDP) hjDb) hexDb) hblkCp) hjCp) hexCp) hblkI0) hexF0) hexF1) hexF2
  refine ⟨_, cF2, imF2, ?_, hexAll, by simpa using hpcF2, hntF2, hnpF2, hldF2, hspF2,
    by
      rw [hDbeq]
      dsimp only
      rw [show setC0Slot sDb ⟨2, by decide⟩ (sDb ⟨6, by decide⟩) = sD from rfl, hZ0]
      exact hsZ0V,
    by
      rw [hDbeq]
      dsimp only
      rw [show setC0Slot sDb ⟨2, by decide⟩ (sDb ⟨6, by decide⟩) = sD from rfl, hZ0]
      dsimp only
      rw [hZ1]
      exact hsZ1V,
    by
      rw [hDbeq]
      dsimp only
      rw [show setC0Slot sDb ⟨2, by decide⟩ (sDb ⟨6, by decide⟩) = sD from rfl, hZ0]
      dsimp only
      rw [hZ1]
      dsimp only
      rw [hZ2]
      exact hsZ2V,
    by
      rw [hDbeq]
      dsimp only
      rw [show setC0Slot sDb ⟨2, by decide⟩ (sDb ⟨6, by decide⟩) = sD from rfl, hZ0]
      dsimp only
      rw [hZ1]
      dsimp only
      rw [hZ2]
      exact hsZ2M,
    fun w hw => by
      have h2N : (c0Slot 2).toNat / 4 = 960 := by decide
      rw [hprF2 w hw, hprF1 w hw, hprF0 w hw, hagI0 w (Or.inl (by lia)),
        hagCp w (Or.inr (by lia)), hpresDb w (Or.inl hw), hagRP w (by lia) (Or.inr (by lia))]⟩
  rw [hDbeq]
  dsimp only
  rw [show setC0Slot sDb ⟨2, by decide⟩ (sDb ⟨6, by decide⟩) = sD from rfl, hZ0]; dsimp only
  rw [hZ1]
  dsimp only
  rw [hZ2]
  dsimp only
  simp only [commProj_append, hcm0, hcmPX, hcmPY, hcmFRP, hcmRP, hcmDP, hcmDb, hcmCpa, hcmCp,
    hcmI0, hcmF0, hcmF1, hcmF2, commProj, BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte,
    List.nil_append, List.append_nil, List.append_assoc,
    show (2 = 0) = False from by decide, show (1 = 0) = False from by decide]

theorem c0_phase0c_exec (c0 : CSt) (im0 : Imem) (sInit : C0Slots)
    (qxM qyM dP u1 u2 : L32) (hsV : sInit.validMask (fun i =>
      decide (i.val < 2))) (hsM : sInit.inMem im0)
    (hqx : sInit ⟨0, by decide⟩ = qxM) (hqy : sInit ⟨1, by decide⟩ = qyM)
    (hdPL : dP.length = 8) (hdPLt : words32Nat dP < p256)
    (hu1L : u1.length = 8) (hu2L : u2.length = 8)
    (hpc : c0.pc = 0xbba#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) :
    let res := c0Phase0CSpec qxM qyM dP u1 u2 sInit
    ∃ tr c1 im1,
      commProj tr = res.1 ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = 0xcc0#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      getSReg c1 .x2 = c0Sp ∧
      readWords im1 (c0Slot 0) 8 = u1 ∧ readWords im1 (c0Slot 1) 8 = u2 ∧
      readWords im1 (c0Slot 2) 8 = res.2.2.2.2.2.2.1 ∧
      res.2.2.2.2.2.2.1.length = 8 ∧ words32Nat res.2.2.2.2.2.2.1 < p256 ∧
      im1.readWord ((c0Sp + 0x130#32).extractLsb' 2 10) = 1#32 ∧
      (∀ w : BitVec 10, 1008 ≤ w.toNat ∧ w.toNat < 1016 → im1.readWord w = im0.readWord w) := by
  have h12cS : isMegaStackWordAddr 0 (c0Sp + 0x12c#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have h130S : isMegaStackWordAddr 0 (c0Sp + 0x130#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  let s0 := setC0Slot (setC0Slot (setC0Slot sInit ⟨0, by decide⟩ qxM) ⟨1, by decide⟩ qyM)
    ⟨2, by decide⟩ constRPWords
  rcases hDb : c0BcProgSpec c0BcDblu s0 with ⟨cmDb, sDb⟩
  let sD := setC0Slot sDb ⟨2, by decide⟩ (sDb ⟨6, by decide⟩)
  rcases hZ0 : c0BcProgSpec c0BcZaddu sD with ⟨cmZ0, sZ0⟩
  rcases hZ1 : c0BcProgSpec c0BcZaddu sZ0 with ⟨cmZ1, sZ1⟩
  rcases hZ2 : c0BcProgSpec c0BcZaddu sZ1 with ⟨cmZ2, sZ2⟩
  obtain ⟨trFwd, cFwd, imFwd, hcmFwd, hexFwd, hpcFwd, hntFwd, hnpFwd, hldFwd, hspFwd,
    hsZ0V, hsZ1V, hsZ2V, hsZ2M, hprFwd⟩ :=
    c0_phase0c_fwd_all_exec c0 im0 sInit qxM qyM hsV hsM hqx hqy hpc hnt hnp hld hsp
  rw [show setC0Slot (setC0Slot (setC0Slot sInit ⟨0, by decide⟩ qxM) ⟨1, by decide⟩ qyM)
    ⟨2, by decide⟩ constRPWords = s0 from rfl, hDb] at hcmFwd hsZ0V hsZ1V hsZ2V hsZ2M
  dsimp only at hcmFwd hsZ0V hsZ1V hsZ2V hsZ2M
  rw [show setC0Slot sDb ⟨2, by decide⟩ (sDb ⟨6, by decide⟩) = sD from rfl,
    hZ0] at hcmFwd hsZ0V hsZ1V hsZ2V hsZ2M
  dsimp only at hcmFwd hsZ0V hsZ1V hsZ2V hsZ2M
  rw [hZ1] at hcmFwd hsZ1V hsZ2V hsZ2M
  dsimp only at hcmFwd hsZ1V hsZ2V hsZ2M
  rw [hZ2] at hcmFwd hsZ2V hsZ2M
  dsimp only at hcmFwd hsZ2V hsZ2M
  obtain ⟨trPZ, cPZ, hcmPZ, hexPZ, hpcPZ, hntPZ, hnpPZ, hspPZ⟩ :=
    c0_call_1arg_push_exec 0xc24 4 2 (by decide) (Or.inr ⟨rfl, by decide⟩)
      (.imm .addi .x10 .x2 0x80) cert_p0cPushZ
      (mk_setup1_addi 0xc24 4 0x80 (by decide) (by decide))
      0x8f8 rfl cert_p0cPushZJ (by decide) (by decide) cFwd imFwd (sZ2 ⟨4, by decide⟩)
      (hsZ2V ⟨4, by decide⟩).1 (hsZ2M ⟨4, by decide⟩) hpcFwd hntFwd hnpFwd hldFwd hspFwd
  obtain ⟨trDP, cDP, imDP, hcmDP, hexDP, hpcDP, hntDP, hnpDP, hldDP, hspDP, hagDP, hrdDP⟩ :=
    c0_call_1arg_pop19_exec 0xc28 4 (by decide) (by decide) (.imm .addi .x10 .x2 0x80)
      cert_p0cPopDP (mk_setup1_addi 0xc28 4 0x80 (by decide) (by decide))
      cert_p0cPopDPJ (by decide) (by decide) cPZ imFwd dP hdPL hpcPZ hntPZ hnpPZ hldFwd hspPZ
  obtain ⟨cFIa, trFIa, hcmFIa, hblkFI, hpcFI, hntFI, hnpFI, h2FI, h10FI, h11FI⟩ :=
    run_blk cert_p0cFetchInv hpcDP hntDP hnpDP hldDP
      (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x10 = c0Slot 5 ∧ getSReg c .x11 = 4#32)
      ⟨trivial, trivial, trivial⟩
      (ev_addi (v := c0Slot 5) hspDP (by decide) <| ev_addi (v := 4#32) (gr_x0 _) (by decide) <|
        ev_done ⟨by sreg; exact hspDP, by sreg, by sreg⟩)
  have hjFI := coreIoExec_jal_tgt 0 0xc30 .x1 (c0RelI64 0x94c 0xc30) 2 0x94c#32 0xc32#32
    cert_p0cFetchInvJ (by decide) (by decide) (by decide) cFIa imDP (hpcFI.trans (by decide)) hntFI
      hnpFI hldDP
  let cJFI := { setSReg cFIa .x1 0xc32#32 with pc := 0x94c#32 }
  obtain ⟨trFI, cFI, imFI, hcmFI, hexFI, hpcFI', hntFI', hnpFI', hldFI, hagFI, hrdInvC, _, hspFI⟩ :=
    c0_fetch_const_exec cJFI imDP (c0Slot 5) 4#32 0xc32#32 constInv2PR3Words (by decide)
      (by decide) (by decide) (by decide) rfl
      ((setSReg_trapped ..).trans hntFI) ((setSReg_pendingWb ..).trans hnpFI) hldDP
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h2FI)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h10FI)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h11FI)
      ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
  have hrdDPFI : readWords imFI (c0Slot 4) 8 = dP := by
    have h4N : (c0Slot 4).toNat / 4 = 976 := by decide
    have h5N : (c0Slot 5).toNat / 4 = 984 := by decide
    refine (List.ext_getElem (by simp [readWords_length]) fun i hi _ => ?_).trans hrdDP
    rw [readWords_length] at hi
    rw [readWords_getElem imFI _ 8 i hi (by decide), readWords_getElem imDP _ 8 i hi (by decide)]
    have hidx : ((c0Slot 4 + w32 (4 * i)).extractLsb' 2 10).toNat = 976 + i := by
      have h4B : (c0Slot 4).toNat = 3904 := by decide
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add,
        Nat.shiftRight_eq_div_pow]
      lia
    exact hagFI _ (by lia) (Or.inl (by lia))
  obtain ⟨trMs, cMs, hcmMs, hexMs, hpcMs, hntMs, hnpMs, h1Ms, h2Ms, h10Ms, h11Ms, h12Ms⟩ :=
    c0_call_setup3_exec 0xc32 0xc38 0x942 0xc3a 4 4 5 3 2 p0cMulInvOps cert_p0cMulInv
      (mk_setup3_ev p0cMulInvOps 0xc32 0xc38 4 4 5 (by decide)
        (fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩)
        (fun _ _ hsp' => ev_addi (v := c0Slot 4) hsp' (by decide) <|
          ev_addi (v := c0Slot 4) (by sreg; exact hsp') (by decide) <|
          ev_addi (v := c0Slot 5) (by sreg; exact hsp') (by decide) <|
          ev_done ⟨by sreg; exact hsp', by sreg, by sreg, by sreg⟩))
      cert_p0cMulInvJ (by decide) (by decide) (by decide) cFI imFI hpcFI' hntFI' hnpFI' hldFI hspFI
  obtain ⟨trM, cM, imM, hcmM, hexM, hpcM, hntM, hnpM, hldM, hagM, hrdInv3, _, hspM⟩ :=
    c0_p0_mul_exec cMs imFI (c0Slot 4) (c0Slot 4) (c0Slot 5) 0xc3a#32 dP constInv2PR3Words
      hdPL (by decide) hdPLt constInv2PR3_lt hpcMs hntMs hnpMs hldFI h2Ms h1Ms (by decide)
      h10Ms h11Ms h12Ms (by decide) (by decide) (by decide) (by decide) (by decide) hrdDPFI
      (by decide) (by decide) (by decide) hrdInvC (by decide)
  obtain ⟨invZ3, hinvZ3Eq⟩ : ∃ w, natToWords32 8
    (montMul (words32Nat dP) (words32Nat constInv2PR3Words)) = w := ⟨_, rfl⟩
  rw [hinvZ3Eq] at hrdInv3
  have ⟨hi3L, hi3Lt⟩ : invZ3.length = 8 ∧ words32Nat invZ3 < p256 :=
    hinvZ3Eq ▸ c0_natToWords_lt (montMul_lt (words32Nat dP) (words32Nat constInv2PR3Words))
  let imJ3 := imM.writeWord ((c0Sp + 0x12c#32).extractLsb' 2 10) 3#32
  obtain ⟨cJ3, trJ3, hcmJ3, hblkJ3, hpcJ3, hntJ3, hnpJ3, hspJ3⟩ :=
    run_blk cert_p0cInitJ hpcM hntM hnpM hldM (imF := imJ3) (P := fun c => getSReg c .x2 = c0Sp)
      (pre_addi (v := 3#32) (gr_x0 _) (by decide) <|
        pre_sw (by sreg; exact hspM) (i64w 0x12c 0x12c#32) h12cS fun _ => trivial)
      (ev_addi (v := 3#32) (gr_x0 _) (by decide) <|
        ev_sw (by sreg; exact hspM) (by sreg) (i64w 0x12c 0x12c#32) <|
        ev_done (by sreg; exact hspM))
  have hagJ3 : imemAgreeOutside imM imJ3 1019 1020 :=
    imemAgreeOutside_writeWord_addr (a := c0Sp + 0x12c#32) (by decide) (by decide) (by decide)
  have hldJ3 : MegaImemLoaded 0 imJ3 := megaImemLoaded_writeWord_stack hldM h12cS
  let sM0 := setC0Slot (setC0Slot sZ2 ⟨5, by decide⟩ constInv2PR3Words) ⟨4, by decide⟩ invZ3
  have hsM0V : sM0.valid := c0p0c_valid_set (c0p0c_valid_set hsZ2V ⟨5,
    by decide⟩ (by decide) constInv2PR3_lt)
    ⟨4, by decide⟩ hi3L hi3Lt
  have hsM0M : sM0.inMem imJ3 := by
    have h1 : (setC0Slot (setC0Slot sZ2 ⟨4, by decide⟩ dP) ⟨5,
      by
        decide⟩ constInv2PR3Words).inMem imFI :=
        c0p0c_slots_set_fetch (c0p0c_slots_set_agree hsZ2M hagDP hrdDP) hagFI hrdInvC
    have h2 : sM0.inMem imM := by
      have heq : sM0 = setC0Slot (setC0Slot (setC0Slot sZ2 ⟨4, by decide⟩ dP) ⟨5, by decide⟩
          constInv2PR3Words) ⟨4, by decide⟩ invZ3 := by
        funext i
        dsimp only [sM0, setC0Slot]
        rcases i with ⟨n, hn⟩
        match n, hn with | 4, _ | 5, _ => simp | 0, _ | 1, _ | 2, _ | 3, _ | 6, _ | 7, _ => simp
      rw [heq]
      exact c0p0c_slots_set_mul (by decide) h1 hagM hrdInv3
    exact c0p0c_slots_write_hi h2 (imemAgreeOutside_mono hagJ3 (by decide) (by decide))
  let sB3 := setC0Slot (setC0Slot sM0 ⟨0, by decide⟩ (sZ2 ⟨2, by decide⟩)) ⟨1, by decide⟩ (sZ2 ⟨3,
    by decide⟩)
  rcases hN3 : c0BcProgSpec c0BcBwdNorm sB3 with ⟨cmN3, sN3⟩
  obtain ⟨invZ2, hinvZ2Eq⟩ : ∃ w, natToWords32 8 (montMul (words32Nat (sN3 ⟨4,
    by decide⟩)) (words32Nat (sZ2 ⟨5, by decide⟩))) = w := ⟨_, rfl⟩
  let sM2 := setC0Slot (setC0Slot sN3 ⟨5, by decide⟩ (sZ2 ⟨5, by decide⟩)) ⟨4, by decide⟩ invZ2
  obtain ⟨trB3, cB3, imB3, hcmB3, hexB3, hpcB3, hntB3, hnpB3, hldB3, hspB3, hsB3V, hsB3M, hjB3,
    hprB3⟩ :=
    c0_p0c_bwd_iter_exec 3 (by decide) (by decide) cJ3 imJ3 sM0
      (sZ2 ⟨2, by decide⟩) (sZ2 ⟨3, by decide⟩) (sZ2 ⟨5, by decide⟩) hsM0V hsM0M
      (hsZ2V ⟨2, by decide⟩).1 (hsZ2V ⟨2, by decide⟩).2 (hsZ2V ⟨3, by decide⟩).1 (hsZ2V ⟨3,
        by decide⟩).2
      (hsZ2V ⟨5, by decide⟩).1 (hsZ2V ⟨5, by decide⟩).2 (WordMem.readWord_writeWord_same ..)
      (hpcJ3.trans (by decide)) hntJ3 hnpJ3 hldJ3 hspJ3
  rw [show setC0Slot (setC0Slot sM0 ⟨0, by decide⟩ (sZ2 ⟨2, by decide⟩)) ⟨1, by decide⟩ (sZ2 ⟨3,
    by decide⟩) = sB3 from rfl, hN3] at hcmB3 hsB3V hsB3M
  dsimp only at hcmB3 hsB3V hsB3M
  rw [hinvZ2Eq] at hsB3V hsB3M
  have hsB3V' : sM2.valid := by
    rw [ite_eq_right (by decide)] at hsB3V
    exact hsB3V
  have hsB3M' : sM2.inMem imB3 := by
    rw [ite_eq_right (by decide)] at hsB3M
    exact hsB3M
  let sB2 := setC0Slot (setC0Slot sM2 ⟨0, by decide⟩ (sZ1 ⟨2, by decide⟩)) ⟨1, by decide⟩ (sZ1 ⟨3,
    by decide⟩)
  rcases hN2 : c0BcProgSpec c0BcBwdNorm sB2 with ⟨cmN2, sN2⟩
  obtain ⟨invZ1, hinvZ1Eq⟩ : ∃ w, natToWords32 8 (montMul (words32Nat (sN2 ⟨4,
    by decide⟩)) (words32Nat (sZ1 ⟨5, by decide⟩))) = w := ⟨_, rfl⟩
  let sM1 := setC0Slot (setC0Slot sN2 ⟨5, by decide⟩ (sZ1 ⟨5, by decide⟩)) ⟨4, by decide⟩ invZ1
  obtain ⟨trB2, cB2, imB2, hcmB2, hexB2, hpcB2, hntB2, hnpB2, hldB2, hspB2, hsB2V, hsB2M, hjB2,
    hprB2⟩ :=
    c0_p0c_bwd_iter_exec 2 (by decide) (by decide) cB3 imB3 sM2
      (sZ1 ⟨2, by decide⟩) (sZ1 ⟨3, by decide⟩) (sZ1 ⟨5, by decide⟩) hsB3V' hsB3M'
      (hsZ1V ⟨2, by decide⟩).1 (hsZ1V ⟨2, by decide⟩).2 (hsZ1V ⟨3, by decide⟩).1 (hsZ1V ⟨3,
        by decide⟩).2
      (hsZ1V ⟨5, by decide⟩).1 (hsZ1V ⟨5, by decide⟩).2 (hjB3 (by decide))
      (by simpa using hpcB3) hntB3 hnpB3 hldB3 hspB3
  rw [show setC0Slot (setC0Slot sM2 ⟨0, by decide⟩ (sZ1 ⟨2, by decide⟩)) ⟨1, by decide⟩ (sZ1 ⟨3,
    by decide⟩) = sB2 from rfl, hN2] at hcmB2 hsB2V hsB2M
  dsimp only at hcmB2 hsB2V hsB2M
  rw [hinvZ1Eq] at hsB2V hsB2M
  have hsB2V' : sM1.valid := by
    rw [ite_eq_right (by decide)] at hsB2V
    exact hsB2V
  have hsB2M' : sM1.inMem imB2 := by
    rw [ite_eq_right (by decide)] at hsB2M
    exact hsB2M
  let sB1 := setC0Slot (setC0Slot sM1 ⟨0, by decide⟩ (sZ0 ⟨2, by decide⟩)) ⟨1, by decide⟩ (sZ0 ⟨3,
    by decide⟩)
  rcases hN1 : c0BcProgSpec c0BcBwdNorm sB1 with ⟨cmN1, sN1⟩
  obtain ⟨trB1, cB1, imB1, hcmB1, hexB1, hpcB1, hntB1, hnpB1, hldB1, hspB1, hsB1V, hsB1M, _,
    hprB1⟩ :=
    c0_p0c_bwd_iter_exec 1 (by decide) (by decide) cB2 imB2 sM1
      (sZ0 ⟨2, by decide⟩) (sZ0 ⟨3, by decide⟩) (sZ0 ⟨5, by decide⟩) hsB2V' hsB2M'
      (hsZ0V ⟨2, by decide⟩).1 (hsZ0V ⟨2, by decide⟩).2 (hsZ0V ⟨3, by decide⟩).1 (hsZ0V ⟨3,
        by decide⟩).2
      (hsZ0V ⟨5, by decide⟩).1 (hsZ0V ⟨5, by decide⟩).2 (hjB2 (by decide))
      (by simpa using hpcB2) hntB2 hnpB2 hldB2 hspB2
  rw [show setC0Slot (setC0Slot sM1 ⟨0, by decide⟩ (sZ0 ⟨2, by decide⟩)) ⟨1, by decide⟩ (sZ0 ⟨3,
    by decide⟩) = sB1 from rfl, hN1] at hcmB1 hsB1V hsB1M
  dsimp only at hcmB1 hsB1V hsB1M
  have hsN1V : sN1.valid := by
    simp only [↓reduceIte] at hsB1V
    exact hsB1V
  have hsN1M : sN1.inMem imB1 := by
    simp only [↓reduceIte] at hsB1M
    exact hsB1M
  obtain ⟨trPU1, cPU1, imU1, hcmPU1, hexPU1, hpcPU1, hntPU1, hnpPU1, hldU1, hspPU1, hagU1, hrdU1⟩ :=
    c0_call_1arg_pop19_exec 0xca0 0 (by decide) (by decide) (.bin .add .x10 .x0 .x2)
      cert_p0cPopU1 (mk_setup1_add0 0xca0 (by decide))
      cert_p0cPopU1J (by decide) (by decide) cB1 imB1 u1 hu1L (by simpa using hpcB1) hntB1 hnpB1
        hldB1 hspB1
  obtain ⟨trPU2, cPU2, imU2, hcmPU2, hexPU2, hpcPU2, hntPU2, hnpPU2, hldU2, hspPU2, hagU2, hrdU2⟩ :=
    c0_call_1arg_pop19_exec 0xca4 1 (by decide) (by decide) (.imm .addi .x10 .x2 0x20)
      cert_p0cPopU2 (mk_setup1_addi 0xca4 1 0x20 (by decide) (by decide))
      cert_p0cPopU2J (by decide) (by decide) cPU1 imU1 u2 hu2L hpcPU1 hntPU1 hnpPU1 hldU1 hspPU1
  have hrdU1_2 : readWords imU2 (c0Slot 0) 8 = u1 :=
    (c0Slot_agree_ne (by decide) (by decide) (by decide) hagU2).trans hrdU1
  obtain ⟨cEP, trEP, hcmEP, hblkEP, hpcEP, hntEP, hnpEP, hspEP⟩ :=
    run_blk cert_p0cEndPush hpcPU2 hntPU2 hnpPU2 hldU2 (P := fun c => getSReg c .x2 = c0Sp)
      ⟨trivial, trivial, trivial, trivial⟩
      (ev_pushZero <| ev_addi (v := 1#32) (gr_x0 _) (by decide) <|
        ev_push (v := 1#32) (by sreg) <| ev_done (by sreg; exact hspPU2))
  obtain ⟨trSU1, cSU1, hcmSU1, hexSU1, hpcSU1, hntSU1, hnpSU1, hspSU1⟩ :=
    c0_call_1arg_push_exec 0xcae 0 0 (by decide) (Or.inl ⟨rfl, by decide⟩) (.bin .add .x10 .x0 .x2)
      cert_p0cPushU1 (mk_setup1_add0 0xcae (by decide))
      0x8d4 rfl cert_p0cPushU1J (by decide) (by decide) cEP imU2 u1 hu1L hrdU1_2
      (hpcEP.trans (by decide)) hntEP hnpEP hldU2 hspEP
  obtain ⟨trSU2, cSU2, hcmSU2, hexSU2, hpcSU2, hntSU2, hnpSU2, hspSU2⟩ :=
    c0_call_1arg_push_exec 0xcb2 1 0 (by decide) (Or.inl ⟨rfl, by decide⟩)
      (.imm .addi .x10 .x2 0x20) cert_p0cPushU2
      (mk_setup1_addi 0xcb2 1 0x20 (by decide) (by decide))
      0x8d4 rfl cert_p0cPushU2J (by decide) (by decide) cSU1 imU2 u2 hu2L hrdU2 hpcSU1 hntSU1 hnpSU1
        hldU2 hspSU1
  obtain ⟨trW, cW, hcmW, hexW, hpcW, hntW, hnpW, hspW⟩ :=
    c0_call_wait_c1_exec 0xcb6 (by decide) cert_p0cEndWait (by decide) (by decide)
      cSU2 imU2 hpcSU2 hntSU2 hnpSU2 hldU2 hspSU2
  let imEnd := imU2.writeWord ((c0Sp + 0x130#32).extractLsb' 2 10) 1#32
  let cInf := stepPc (stepPc (stepC cW .x13 1#32 2) 4) 2
  let trInf : IoTr := [(0xcb8#32, .pure), (0xcba#32, .pure), (0xcbe#32, .pure)]
  have hevInf : ∀ v, evalMegaBlock p0cSetInfOps (setSReg cW .x13 v) imU2 [] =
      (cInf, imEnd, [], trInf) := fun v => by
    have hspV : getSReg (setSReg cW .x13 v) .x2 = c0Sp :=
      (getSReg_setSReg_ne cW (by decide) v).trans hspW
    have heq : { setSReg (setSReg cW .x13 v) .x13 (0#32 + (1 : Int64).toBitVec.setWidth 32)
        with pc := (setSReg cW .x13 v).pc + 2#32 } = stepC cW .x13 1#32 2 := by
      unfold stepC
      rw [setSReg_setSReg_same_x13, setSReg_pc]
      congr 2
    have h2 : evalMegaBlock [(0xcba, .sw .x13 .x2 0x130, 4), (0xcbe, .nop, 2)]
        (stepC cW .x13 1#32 2) imU2 [] =
        (cInf, imEnd, [], [(0xcba#32, .pure), (0xcbe#32, .pure)]) := by
      have hsp1 : getSReg (stepC cW .x13 1#32 2) .x2 = c0Sp := by
        sreg
        exact hspW
      have h13_1 : getSReg (stepC cW .x13 1#32 2) .x13 = 1#32 := by sreg
      have hsw : execMegaMini (.sw .x13 .x2 0x130) 4 (stepC cW .x13 1#32 2) imU2 [] =
          (stepPc (stepC cW .x13 1#32 2) 4, imEnd, [], .pure) := by
        unfold stepPc
        dsimp only [execMegaMini]
        rw [hsp1, h13_1, i64w 0x130 0x130#32]
      exact eval_cons hsw (eval_cons (by unfold cInf stepPc; rfl) rfl)
    rw [← heq] at h2
    exact eval_cons rfl h2
  have hblkInf : CoreIoExec 0 trInf
      (fun c im => (∃ v, c = setSReg cW .x13 v) ∧ im = imU2)
      (fun c im => c = cInf ∧ im = imEnd ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 0 im) := by
    apply CoreIoExec.elim_x13
    intro v
    have hspV : getSReg (setSReg cW .x13 v) .x2 = c0Sp :=
      (getSReg_setSReg_ne cW (by decide) v).trans hspW
    have hpreInf : MegaBlockPre 0 p0cSetInfOps (setSReg cW .x13 v) imU2 [] :=
      pre_addi (v := 1#32) (gr_x0 _) (by decide) <|
      pre_sw (by sreg; exact hspV) (i64w 0x130 0x130#32) h130S fun _ => ⟨trivial, trivial⟩
    have h1 := coreIoExec_of_megaBlock 0 3 0xcb8 p0cSetInfOps cert_p0cSetInf (setSReg cW .x13 v)
      imU2 [] ((setSReg_pc ..).trans hpcW) ((setSReg_trapped ..).trans hntW)
      ((setSReg_pendingWb ..).trans hnpW) hldU2 hpreInf
    rw [hevInf v] at h1
    exact h1
  have hpcInf : cInf.pc = 0xcc0#32 := by
    have h := evalMegaBlock_pc p0cSetInfOps (setSReg cW .x13 0#32) imU2 []
    rw [hevInf 0#32, setSReg_pc, hpcW] at h
    exact h.trans (by decide)
  have hagInf : imemAgreeOutside imU2 imEnd 1020 1021 :=
    imemAgreeOutside_writeWord_addr (a := c0Sp + 0x130#32) (by decide) (by decide) (by decide)
  have hldEnd : MegaImemLoaded 0 imEnd := megaImemLoaded_writeWord_stack hldU2 h130S
  have hspecEq : c0Phase0CSpec qxM qyM dP u1 u2 sInit =
      ([.fifoPush 0 3#32, .fifoPush 0 0#32] ++ qxM.map (.fifoPush 0) ++ qyM.map (.fifoPush 2) ++
       c0FetchComm 4#32 1#32 constRPWords ++ cmDb ++
       cmZ0 ++ c0StOvlComm 0#32 (sZ0 ⟨2, by decide⟩) ++ c0StOvlComm 1#32 (sZ0 ⟨3, by decide⟩) ++
       cmZ1 ++ c0StOvlComm 2#32 (sZ1 ⟨2, by decide⟩) ++ c0StOvlComm 3#32 (sZ1 ⟨3, by decide⟩) ++
         c0StOvlComm 6#32 (sZ1 ⟨5, by decide⟩) ++
       cmZ2 ++ c0StOvlComm 4#32 (sZ2 ⟨2, by decide⟩) ++ c0StOvlComm 5#32 (sZ2 ⟨3, by decide⟩) ++
         c0StOvlComm 7#32 (sZ2 ⟨5, by decide⟩) ++
       (sZ2 ⟨4, by decide⟩).map (.fifoPush 2) ++ dP.map (.fifoPop 3) ++
       c0FetchComm 4#32 4#32 constInv2PR3Words ++ c0P0MulComm dP constInv2PR3Words ++
       c0FetchComm 6#32 4#32 (sZ2 ⟨2, by decide⟩) ++ c0FetchComm 6#32 5#32 (sZ2 ⟨3, by decide⟩) ++
         cmN3 ++ [.fifoPush 0 3#32, .fifoPush 0 3#32] ++ (sN3 ⟨2, by decide⟩).map (.fifoPush 0) ++
         (sN3 ⟨3, by decide⟩).map (.fifoPush 2) ++
         c0FetchComm 6#32 7#32 (sZ2 ⟨5, by decide⟩) ++
           c0P0MulComm (sN3 ⟨4, by decide⟩) (sZ2 ⟨5, by decide⟩) ++
       c0FetchComm 6#32 2#32 (sZ1 ⟨2, by decide⟩) ++ c0FetchComm 6#32 3#32 (sZ1 ⟨3, by decide⟩) ++
         cmN2 ++ [.fifoPush 0 3#32, .fifoPush 0 2#32] ++ (sN2 ⟨2, by decide⟩).map (.fifoPush 0) ++
         (sN2 ⟨3, by decide⟩).map (.fifoPush 2) ++
         c0FetchComm 6#32 6#32 (sZ1 ⟨5, by decide⟩) ++
           c0P0MulComm (sN2 ⟨4, by decide⟩) (sZ1 ⟨5, by decide⟩) ++
       c0FetchComm 6#32 0#32 (sZ0 ⟨2, by decide⟩) ++ c0FetchComm 6#32 1#32 (sZ0 ⟨3, by decide⟩) ++
         cmN1 ++ [.fifoPush 0 3#32, .fifoPush 0 1#32] ++ (sN1 ⟨2, by decide⟩).map (.fifoPush 0) ++
         (sN1 ⟨3, by decide⟩).map (.fifoPush 2) ++
       u1.map (.fifoPop 3) ++ u2.map (.fifoPop 3) ++
       [.fifoPush 0 0#32, .fifoPush 0 1#32] ++ u1.map (.fifoPush 0) ++ u2.map (.fifoPush 0) ++
       c0WaitComm,
       sZ2 ⟨4, by decide⟩, sN3 ⟨2, by decide⟩, sN3 ⟨3, by decide⟩, sN2 ⟨2, by decide⟩,
       sN2 ⟨3, by decide⟩, sN1 ⟨2, by decide⟩, sN1 ⟨3, by decide⟩) := by
    unfold c0Phase0CSpec
    dsimp only
    rw [show setC0Slot (setC0Slot (setC0Slot sInit ⟨0, by decide⟩ qxM) ⟨1, by decide⟩ qyM)
      ⟨2, by decide⟩ constRPWords = s0 from rfl, hDb]; dsimp only
    rw [show setC0Slot sDb ⟨2, by decide⟩ (sDb ⟨6, by decide⟩) = sD from rfl, hZ0]; dsimp only
    rw [hZ1]
    dsimp only
    rw [hZ2]
    dsimp only
    rw [hinvZ3Eq]
    rw [show setC0Slot (setC0Slot (setC0Slot (setC0Slot sZ2 ⟨5, by decide⟩ constInv2PR3Words)
      ⟨4, by decide⟩ invZ3) ⟨0, by decide⟩ (sZ2 ⟨2, by decide⟩)) ⟨1, by decide⟩ (sZ2 ⟨3,
        by
          decide⟩) = sB3 from rfl, hN3]
    dsimp only
    rw [hinvZ2Eq]
    rw [show setC0Slot (setC0Slot (setC0Slot (setC0Slot sN3 ⟨5, by decide⟩ (sZ2 ⟨5, by decide⟩))
      ⟨4, by decide⟩ invZ2) ⟨0, by decide⟩ (sZ1 ⟨2, by decide⟩)) ⟨1, by decide⟩ (sZ1 ⟨3,
        by
          decide⟩) = sB2 from rfl, hN2]
    dsimp only
    rw [hinvZ1Eq]
    rw [show setC0Slot (setC0Slot (setC0Slot (setC0Slot sN2 ⟨5, by decide⟩ (sZ1 ⟨5, by decide⟩))
      ⟨4, by decide⟩ invZ1) ⟨0, by decide⟩ (sZ0 ⟨2, by decide⟩)) ⟨1, by decide⟩ (sZ0 ⟨3,
        by decide⟩) = sB1 from rfl, hN1]
  have hexAll :=
    (ct (ct (ct (ct (ct (ct (ct (ct (ct (ct ((ct (ct (ct (ct (ct (ct hexFwd hexPZ) hexDP)
      hblkFI) hjFI) hexFI) hexMs).trans hexM) hblkJ3) hexB3) hexB2) hexB1) hexPU1) hexPU2)
      hblkEP) hexSU1) hexSU2) hexW).trans hblkInf
  refine ⟨_, cInf, imEnd, ?_, hexAll, hpcInf, by unfold cInf stepPc stepC; exact hntW,
    by unfold cInf stepPc stepC; exact hnpW, hldEnd, by dsimp only [cInf]; sreg; exact hspW,
    (readWords_eq_of_agreeOutside hagInf (by decide) (by decide) (Or.inl (by decide))).trans
      hrdU1_2,
    (readWords_eq_of_agreeOutside hagInf (by decide) (by decide) (Or.inl (by decide))).trans hrdU2,
    (by
      rw [hspecEq]
      exact (readWords_eq_of_agreeOutside hagInf (by decide) (by decide) (Or.inl (by decide))).trans
        ((c0Slot_agree_ne (by decide) (by decide) (by decide) hagU2).trans
          ((c0Slot_agree_ne (by decide) (by decide) (by decide) hagU1).trans (hsN1M ⟨2,
            by decide⟩)))),
    (by rw [hspecEq]; exact (hsN1V ⟨2, by decide⟩).1),
    (by rw [hspecEq]; exact (hsN1V ⟨2, by decide⟩).2), WordMem.readWord_writeWord_same ..,
    fun w hw => by
      have h0N : (c0Slot 0).toNat / 4 = 944 := by decide
      have h1N : (c0Slot 1).toNat / 4 = 952 := by decide
      have h4N : (c0Slot 4).toNat / 4 = 976 := by decide
      have h5N : (c0Slot 5).toNat / 4 = 984 := by decide
      rw [hagInf w (Or.inl (by lia)), hagU2 w (Or.inr (by lia)), hagU1 w (Or.inr (by lia)),
        hprB1 w hw, hprB2 w hw, hprB3 w hw, hagJ3 w (Or.inl (by lia)),
        c0Word_agree_mul (by decide) hagM w (by lia), hagFI w (by lia) (Or.inr (by lia)),
        hagDP w (Or.inr (by lia)), hprFwd w hw]⟩
  rw [hspecEq]
  simp only [commProj_append, hcmFwd, hcmPZ, hcmDP, hcmFIa, hcmFI, hcmMs, hcmM, hcmJ3,
    hcmB3, hcmB2, hcmB1, hcmPU1, hcmPU2, hcmEP, hcmSU1, hcmSU2, hcmW, trInf,
    commProj, BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte,
    List.nil_append, List.append_nil, List.append_assoc,
    show (2 = 0) = False from by decide, show (3 = 1) = False from by decide,
    show (2 = 1) = False from by decide]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
