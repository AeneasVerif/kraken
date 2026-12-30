/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core0Phase2

/-!
# Core 0 Full End-to-End Driver (`P256.Verify4Bio.Core0Driver`)

Complete `CoreIoExec 0` proof of `p256_verify_mega_c0.S` from reset (`pc = 0x0000`) through
Phase 0A/0B/0C (on-curve check + Co-Z table construction), Phase 1 Pair-A Master loop,
and Phase 2 `cmp_x_coordinate` to clean halt (`pc = 0x0d7e`).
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
private theorem pre_push {pc sz fid rs rest c im pops}
    (hrest : MegaBlockPre 0 rest (stepPc c sz) im pops) :
    MegaBlockPre 0 ((pc, .fifoPush fid rs, sz) :: rest) c im pops := by
  unfold stepPc at hrest
  exact ⟨trivial, hrest⟩
private theorem pre_pop {pc sz rd fid rest c im v pops}
    (hrest : MegaBlockPre 0 rest (stepC c rd v sz) im pops) :
    MegaBlockPre 0 ((pc, .fifoPop rd fid, sz) :: rest) c im (v :: pops) := by
  unfold stepC at hrest
  exact ⟨List.cons_ne_nil _ _, hrest⟩
private abbrev EvBlk (ops : List (Nat × MegaMiniOp × Nat)) (c : CSt) (im imF : Imem) (pops : L32)
    (cm : List BioIoOp) (P : CSt → Prop) : Prop :=
  ∃ cF trF, evalMegaBlock ops c im pops = (cF, imF, [], trF) ∧ commProj trF = cm ∧ P cF
private theorem ev_done {c : CSt} {im : Imem} {P : CSt → Prop} (hp : P c) :
    EvBlk [] c im im [] [] P := ⟨c, [], rfl, rfl, hp⟩
private theorem ev_nop {pc sz rest c im imF pops cm P}
    (hr : EvBlk rest (stepPc c sz) im imF pops cm P) :
    EvBlk ((pc, .nop, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  unfold stepPc at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_addi {pc sz rd rs1 imm rest c im imF pops cm P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 + imm.toBitVec.setWidth 32 = v := by rfl)
    (hr : EvBlk rest (stepC c rd v sz) im imF pops cm P) :
    EvBlk ((pc, .imm .addi rd rs1 imm, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst h1 hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_lui {pc sz rd rs1} {imm : Int64} {rest c im imF pops cm P} {v : W32}
    (hv : (imm.toBitVec.setWidth 32) <<< (12 : Nat) = v)
    (hr : EvBlk rest (stepC c rd v sz) im imF pops cm P) :
    EvBlk ((pc, .imm .lui rd rs1 imm, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst hv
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
private theorem ev_and {pc sz rd rs1 rs2 rest c im imF pops cm P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : v1 &&& v2 = v := by rfl)
    (hr : EvBlk rest (stepC c rd v sz) im imF pops cm P) :
    EvBlk ((pc, .bin .and rd rs1 rs2, sz) :: rest) c im imF pops cm P := by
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
private theorem ev_pop {pc sz rd fid rest c im imF v pops cm P}
    (hr : EvBlk rest (stepC c rd v sz) im imF pops cm P) :
    EvBlk ((pc, .fifoPop rd fid, sz) :: rest) c im imF (v :: pops) (.fifoPop fid v :: cm) P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  unfold stepC at h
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

/-! ## 1. Pure Core 0 Run Data & Communication Specification -/
/-! ## 3. Phase 0B On-Curve Check (`0xb6c..0xbba`) -/

private noncomputable def p0bFetchR2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xb80, .imm .addi .x10 .x2 0x40, 2), (0xb82, .imm .addi .x11 .x0 2, 2)]
private noncomputable def p0bMulQxOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xb86, .bin .add .x10 .x0 .x2, 2), (0xb88, .bin .add .x11 .x0 .x2, 2),
   (0xb8a, .imm .addi .x12 .x2 0x40, 2)]
private noncomputable def p0bMulQyOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xb8e, .imm .addi .x10 .x2 0x20, 2), (0xb90, .imm .addi .x11 .x2 0x20, 2),
   (0xb92, .imm .addi .x12 .x2 0x40, 2)]
private noncomputable def p0bFetchBOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xb96, .imm .addi .x10 .x2 0x40, 2), (0xb98, .imm .addi .x11 .x0 3, 2)]
private noncomputable def p0bOncurvePtrOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xb9c, .nop, 2), (0xb9e, .nop, 2), (0xba0, .imm .auipc .x10 .x0 0, 4),
   (0xba4, .imm .addi .x10 .x10 480, 4)]
private noncomputable def p0bEqOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xbaa, .imm .addi .x10 .x2 0x60, 2), (0xbac, .imm .addi .x11 .x2 0x80, 2)]
private noncomputable def p0bPushOkOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xbb0, .fifoPush 2 .x10, 2)]
private noncomputable def p0bRejOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xbb4, .fifoPushZero 0, 2), (0xbb6, .fifoPushZero 0, 2)]
private theorem cert_p0bPushS :
    decodeMegaBlock 0 0xb6c 1 = some [(0xb6c, .bin .add .x10 .x0 .x2, 2)] := by decide
private theorem cert_p0bPushSJ : checkJalAt 0 0xb6e .x1 (c0RelI64 0x8f8 0xb6e) 2 = true := by decide
private theorem cert_p0bPushR :
    decodeMegaBlock 0 0xb70 1 = some [(0xb70, .imm .addi .x10 .x2 0x100, 2)] := by decide
private theorem cert_p0bPushRJ : checkJalAt 0 0xb72 .x1 (c0RelI64 0x8f8 0xb72) 2 = true := by decide
private theorem cert_p0bPushZ :
    decodeMegaBlock 0 0xb74 1 = some [(0xb74, .imm .addi .x10 .x2 0x20, 2)] := by decide
private theorem cert_p0bPushZJ : checkJalAt 0 0xb76 .x1 (c0RelI64 0x8f8 0xb76) 2 = true := by decide
private theorem cert_p0bPopQx :
    decodeMegaBlock 0 0xb78 1 = some [(0xb78, .bin .add .x10 .x0 .x2, 2)] := by decide
private theorem cert_p0bPopQxJ : checkJalAt 0 0xb7a .x1 (c0RelI64 0x91c 0xb7a) 2 = true := by decide
private theorem cert_p0bPopQy :
    decodeMegaBlock 0 0xb7c 1 = some [(0xb7c, .imm .addi .x10 .x2 0x20, 2)] := by decide
private theorem cert_p0bPopQyJ : checkJalAt 0 0xb7e .x1 (c0RelI64 0x91c 0xb7e) 2 = true := by decide
private theorem cert_p0bFetchR2 : decodeMegaBlock 0 0xb80 2 = some p0bFetchR2Ops := by decide
private theorem cert_p0bFetchR2J : checkJalAt 0 0xb84 .x1 (c0RelI64 0x94c 0xb84) 2 = true :=
    by decide
private theorem cert_p0bMulQx : decodeMegaBlock 0 0xb86 3 = some p0bMulQxOps := by decide
private theorem cert_p0bMulQxJ : checkJalAt 0 0xb8c .x1 (c0RelI64 0x942 0xb8c) 2 = true := by decide
private theorem cert_p0bMulQy : decodeMegaBlock 0 0xb8e 3 = some p0bMulQyOps := by decide
private theorem cert_p0bMulQyJ : checkJalAt 0 0xb94 .x1 (c0RelI64 0x942 0xb94) 2 = true := by decide
private theorem cert_p0bFetchB : decodeMegaBlock 0 0xb96 2 = some p0bFetchBOps := by decide
private theorem cert_p0bFetchBJ : checkJalAt 0 0xb9a .x1 (c0RelI64 0x94c 0xb9a) 2 = true :=
    by decide
private theorem cert_p0bOncurvePtr : decodeMegaBlock 0 0xb9c 4 = some p0bOncurvePtrOps := by decide
private theorem cert_p0bOncurveJ : checkJalAt 0 0xba8 .x1 (c0RelI64 0x984 0xba8) 2 = true :=
    by decide
private theorem cert_p0bEq : decodeMegaBlock 0 0xbaa 2 = some p0bEqOps := by decide
private theorem cert_p0bEqJ : checkJalAt 0 0xbae .x1 (c0RelI64 0x7d4 0xbae) 2 = true := by decide
private theorem cert_p0bPushOk : decodeMegaBlock 0 0xbb0 1 = some p0bPushOkOps := by decide
private theorem cert_p0bBrOk : checkBranchAt 0 0xbb2 1 .x10 .x0 8 2 = true := by decide
private theorem cert_p0bRej : decodeMegaBlock 0 0xbb4 2 = some p0bRejOps := by decide
private theorem cert_p0bRejJ : checkJalAt 0 0xbb8 .x0 (c0RelI64 0xd5a 0xbb8) 2 = true := by decide

private theorem c0_oncurve_opM :
    ∀ hw ∈ c0BcOncurve, (hw.toNat / 4096) % 16 ∈ ([0, 1, 2, 3, 15] : List Nat) := by
  intro hw h
  have h1 : c0BcOncurve.all
      (fun x => decide ((x.toNat / 4096) % 16 ∈ ([0, 1, 2, 3, 15] : List Nat))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h1 hw h)
private theorem c0_oncurve_term : ∃ hw ∈ c0BcOncurve, (hw.toNat / 4096) % 16 = 15 :=
  ⟨0xf000#16, by decide, by decide⟩

private theorem c0_bc_oncurve_read :
    ∀ i (hi : i < c0BcOncurve.length), rodataHalfAt 0 (0x0d80 + 2 * i) = c0BcOncurve[i]'hi := by
  intro i hi
  have hi8 : i < 8 := hi
  have h := congrArg (·[i]?) c0_bc_oncurve_eq
  rw [List.getElem?_map, List.getElem?_range hi8, Option.map_some, List.getElem?_eq_getElem hi] at h
  exact Option.some.inj h

private noncomputable def c0Phase0BSlots (im0 : Imem) (qxM qyM : L32) : C0Slots := fun i =>
  if i.val = 0 then qxM else if i.val = 1 then qyM else if i.val = 2 then constBMontWords
  else readWords im0 (c0Slot i.val) 8

private theorem c0_phase0b_exec (c0 : CSt) (im0 : Imem) (s r zMod qx qy qxM qyM : L32)
    (rOn : List BioIoOp × C0Slots)
    (hsL : s.length = 8) (hrL : r.length = 8) (hzL : zMod.length = 8)
    (hqxL : qx.length = 8) (hqxLt : words32Nat qx < p256)
    (hqyL : qy.length = 8) (hqyLt : words32Nat qy < p256)
    (hqxM : qxM = natToWords32 8 (montMul (words32Nat qx) (words32Nat constR2PWords)))
    (hqyM : qyM = natToWords32 8 (montMul (words32Nat qy) (words32Nat constR2PWords)))
    (hrOn : rOn = c0BcProgSpec c0BcOncurve (c0Phase0BSlots im0 qxM qyM))
    (hrdS : readWords im0 (c0Slot 0) 8 = s) (hrdZ : readWords im0 (c0Slot 1) 8 = zMod)
    (hrdR : readWords im0 (c0Slot 8) 8 = r)
    (hpc : c0.pc = 0xb6c#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) :
    let okCurve : W32 := if rOn.2 ⟨3, by decide⟩ = rOn.2 ⟨4, by decide⟩ then 1#32 else 0#32
    let p0b :=
      s.map (.fifoPush 2) ++ r.map (.fifoPush 2) ++ zMod.map (.fifoPush 2) ++
      qx.map (.fifoPop 3) ++ qy.map (.fifoPop 3) ++
      c0FetchComm 4#32 2#32 constR2PWords ++
      c0P0MulComm qx constR2PWords ++ c0P0MulComm qy constR2PWords ++
      c0FetchComm 4#32 3#32 constBMontWords ++ rOn.1 ++ [.fifoPush 2 okCurve]
    ∃ tr c1 im1,
      commProj tr = p0b ++ (if okCurve = 0#32 then [.fifoPush 0 0#32, .fifoPush 0 0#32] else []) ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = (if okCurve = 0#32 then 0xd5a#32 else 0xbba#32) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      getSReg c1 .x2 = c0Sp ∧ readWords im1 (c0Slot 8) 8 = r ∧
      rOn.2.validMask (fun i => decide (i.val < 2)) ∧ rOn.2.inMem im1 ∧
      rOn.2 ⟨0, by decide⟩ = qxM ∧ rOn.2 ⟨1, by decide⟩ = qyM := by
  have hR2L : constR2PWords.length = 8 := by decide
  have hR2Lt : words32Nat constR2PWords < p256 := by
    rw [words32Nat_constR2P]
    decide
  have hBL : constBMontWords.length = 8 := by decide
  have hBLt : words32Nat constBMontWords < p256 := by
    rw [words32Nat_constBMont]
    unfold toMont
    exact Nat.mod_lt _ p256_pos
  obtain ⟨trPS, cPS, hcmPS, hexPS, hpcPS, hntPS, hnpPS, hspPS⟩ :=
    c0_call_1arg_push_exec 0xb6c 0 2 (by decide) (Or.inr ⟨rfl, by decide⟩) (.bin .add .x10 .x0 .x2)
      cert_p0bPushS (mk_setup1_add0 0xb6c (by decide))
      0x8f8 rfl cert_p0bPushSJ (by decide) (by decide) c0 im0 s hsL hrdS hpc hnt hnp hld hsp
  obtain ⟨cPRa, trPRa, hcmPRa, hblkPR, hpcPR, hntPR, hnpPR, h2PR, h10PR⟩ :=
    run_blk cert_p0bPushR hpcPS hntPS hnpPS hld
      (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x10 = c0Slot 8)
      ⟨trivial, trivial⟩
      (ev_addi (v := c0Slot 8) hspPS (by decide) <| ev_done ⟨by sreg; exact hspPS, by sreg⟩)
  have hjPR := coreIoExec_jal_tgt 0 0xb72 .x1 (c0RelI64 0x8f8 0xb72) 2 0x8f8#32 0xb74#32
    cert_p0bPushRJ (by decide) (by decide) (by decide) cPRa im0 (hpcPR.trans (by decide)) hntPR
      hnpPR hld
  let cJPR := { setSReg cPRa .x1 0xb74#32 with pc := 0x8f8#32 }
  obtain ⟨trPR, cPR, hcmPR, hexPR, hpcPR', hntPR', hnpPR', hfrPR⟩ :=
    c0_push8_x18_exec cJPR im0 (c0Slot 8) 0xb74#32 r hrL rfl
      ((setSReg_trapped ..).trans hntPR) ((setSReg_pendingWb ..).trans hnpPR) hld
      ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h10PR)
      (by decide) (by decide) hrdR
  have hspPR : getSReg cPR .x2 = c0Sp :=
    (hfrPR .x2 (by decide)).trans <| (getSReg_with_pc ..).trans <|
      (getSReg_setSReg_ne _ (by decide) _).trans h2PR
  obtain ⟨trPZ, cPZ, hcmPZ, hexPZ, hpcPZ, hntPZ, hnpPZ, hspPZ⟩ :=
    c0_call_1arg_push_exec 0xb74 1 2 (by decide) (Or.inr ⟨rfl, by decide⟩)
      (.imm .addi .x10 .x2 0x20) cert_p0bPushZ
      (mk_setup1_addi 0xb74 1 0x20 (by decide) (by decide))
      0x8f8 rfl cert_p0bPushZJ (by decide) (by decide) cPR im0 zMod hzL hrdZ hpcPR' hntPR' hnpPR'
        hld hspPR
  obtain ⟨trQx, cQx, imQx, hcmQx, hexQx, hpcQx, hntQx, hnpQx, hldQx, hspQx, hagQx, hrdQx⟩ :=
    c0_call_1arg_pop19_exec 0xb78 0 (by decide) (by decide) (.bin .add .x10 .x0 .x2)
      cert_p0bPopQx (mk_setup1_add0 0xb78 (by decide))
      cert_p0bPopQxJ (by decide) (by decide) cPZ im0 qx hqxL hpcPZ hntPZ hnpPZ hld hspPZ
  obtain ⟨trQy, cQy, imQy, hcmQy, hexQy, hpcQy, hntQy, hnpQy, hldQy, hspQy, hagQy, hrdQy⟩ :=
    c0_call_1arg_pop19_exec 0xb7c 1 (by decide) (by decide) (.imm .addi .x10 .x2 0x20)
      cert_p0bPopQy (mk_setup1_addi 0xb7c 1 0x20 (by decide) (by decide))
      cert_p0bPopQyJ (by decide) (by decide) cQx imQx qy hqyL hpcQx hntQx hnpQx hldQx hspQx
  obtain ⟨cFR2, trFR2, hcmFR2, hblkFR2, hpcFR2, hntFR2, hnpFR2, h2FR2, h10FR2, h11FR2⟩ :=
    run_blk cert_p0bFetchR2 hpcQy hntQy hnpQy hldQy
      (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x10 = c0Slot 2 ∧ getSReg c .x11 = 2#32)
      ⟨trivial, trivial, trivial⟩
      (ev_addi (v := c0Slot 2) hspQy (by decide) <| ev_addi (v := 2#32) (gr_x0 _) (by decide) <|
        ev_done ⟨by sreg; exact hspQy, by sreg, by sreg⟩)
  have hjFR2 := coreIoExec_jal_tgt 0 0xb84 .x1 (c0RelI64 0x94c 0xb84) 2 0x94c#32 0xb86#32
    cert_p0bFetchR2J (by decide) (by decide) (by decide) cFR2 imQy (hpcFR2.trans (by decide)) hntFR2
      hnpFR2 hldQy
  let cJR2 := { setSReg cFR2 .x1 0xb86#32 with pc := 0x94c#32 }
  obtain ⟨trR2, cR2, imR2, hcmR2, hexR2, hpcR2, hntR2, hnpR2, hldR2, hagR2, hrdR2, _, hspR2⟩ :=
    c0_fetch_const_exec cJR2 imQy (c0Slot 2) 2#32 0xb86#32 constR2PWords hR2L
      (by decide) (by decide) (by decide) rfl
      ((setSReg_trapped ..).trans hntFR2) ((setSReg_pendingWb ..).trans hnpFR2) hldQy
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h2FR2)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h10FR2)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h11FR2)
      ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
  have hrdQxR2 : readWords imR2 (c0Slot 0) 8 = qx :=
    (c0Slot_agree_fetch (by decide) (by decide) (by decide) hagR2).trans
      ((c0Slot_agree_ne (by decide) (by decide) (by decide) hagQy).trans hrdQx)
  have hrdQyR2 : readWords imR2 (c0Slot 1) 8 = qy :=
    (c0Slot_agree_fetch (by decide) (by decide) (by decide) hagR2).trans hrdQy
  obtain ⟨trMxs, cMxs, hcmMxs, hexMxs, hpcMxs, hntMxs, hnpMxs, h1Mxs, h2Mxs, h10Mxs, h11Mxs,
    h12Mxs⟩ :=
    c0_call_setup3_exec 0xb86 0xb8c 0x942 0xb8e 0 0 2 3 2 p0bMulQxOps cert_p0bMulQx
      (mk_setup3_ev p0bMulQxOps 0xb86 0xb8c 0 0 2 (by decide)
        (fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩)
        (fun _ _ hsp' => ev_add (gr_x0 _) hsp' (BitVec.zero_add _) <|
          ev_add (gr_x0 _) (by sreg; exact hsp') (BitVec.zero_add _) <|
          ev_addi (v := c0Slot 2) (by sreg; exact hsp') (by decide) <|
          ev_done ⟨by sreg; exact hsp', by sreg, by sreg, by sreg⟩))
      cert_p0bMulQxJ (by decide) (by decide) (by decide) cR2 imR2 hpcR2 hntR2 hnpR2 hldR2 hspR2
  obtain ⟨trMx, cMx, imMx, hcmMx, hexMx, hpcMx, hntMx, hnpMx, hldMx, hagMx, hrdQxM, _, hspMx⟩ :=
    c0_p0_mul_exec cMxs imR2 (c0Slot 0) (c0Slot 0) (c0Slot 2) 0xb8e#32 qx constR2PWords
      hqxL hR2L hqxLt hR2Lt hpcMxs hntMxs hnpMxs hldR2 h2Mxs h1Mxs (by decide) h10Mxs h11Mxs h12Mxs
      (by decide) (by decide) (by decide) (by decide) (by decide) hrdQxR2 (by decide)
      (by decide) (by decide) hrdR2 (by decide)
  have hrdQyMx : readWords imMx (c0Slot 1) 8 = qy :=
    (c0Slot_read_of_agree_mul (by decide) (by decide) (by decide) hagMx).trans hrdQyR2
  have hrdR2Mx : readWords imMx (c0Slot 2) 8 = constR2PWords :=
    (c0Slot_read_of_agree_mul (by decide) (by decide) (by decide) hagMx).trans hrdR2
  obtain ⟨trMys, cMys, hcmMys, hexMys, hpcMys, hntMys, hnpMys, h1Mys, h2Mys, h10Mys, h11Mys,
    h12Mys⟩ :=
    c0_call_setup3_exec 0xb8e 0xb94 0x942 0xb96 1 1 2 3 2 p0bMulQyOps cert_p0bMulQy
      (mk_setup3_ev p0bMulQyOps 0xb8e 0xb94 1 1 2 (by decide)
        (fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩)
        (fun _ _ hsp' => ev_addi (v := c0Slot 1) hsp' (by decide) <|
          ev_addi (v := c0Slot 1) (by sreg; exact hsp') (by decide) <|
          ev_addi (v := c0Slot 2) (by sreg; exact hsp') (by decide) <|
          ev_done ⟨by sreg; exact hsp', by sreg, by sreg, by sreg⟩))
      cert_p0bMulQyJ (by decide) (by decide) (by decide) cMx imMx hpcMx hntMx hnpMx hldMx hspMx
  obtain ⟨trMy, cMy, imMy, hcmMy, hexMy, hpcMy, hntMy, hnpMy, hldMy, hagMy, hrdQyM, _, hspMy⟩ :=
    c0_p0_mul_exec cMys imMx (c0Slot 1) (c0Slot 1) (c0Slot 2) 0xb96#32 qy constR2PWords
      hqyL hR2L hqyLt hR2Lt hpcMys hntMys hnpMys hldMx h2Mys h1Mys (by decide) h10Mys h11Mys h12Mys
      (by decide) (by decide) (by decide) (by decide) (by decide) hrdQyMx (by decide)
      (by decide) (by decide) hrdR2Mx (by decide)
  obtain ⟨cFBa, trFBa, hcmFBa, hblkFB, hpcFB, hntFB, hnpFB, h2FB, h10FB, h11FB⟩ :=
    run_blk cert_p0bFetchB hpcMy hntMy hnpMy hldMy
      (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x10 = c0Slot 2 ∧ getSReg c .x11 = 3#32)
      ⟨trivial, trivial, trivial⟩
      (ev_addi (v := c0Slot 2) hspMy (by decide) <| ev_addi (v := 3#32) (gr_x0 _) (by decide) <|
        ev_done ⟨by sreg; exact hspMy, by sreg, by sreg⟩)
  have hjFB := coreIoExec_jal_tgt 0 0xb9a .x1 (c0RelI64 0x94c 0xb9a) 2 0x94c#32 0xb9c#32
    cert_p0bFetchBJ (by decide) (by decide) (by decide) cFBa imMy (hpcFB.trans (by decide)) hntFB
      hnpFB hldMy
  let cJFB := { setSReg cFBa .x1 0xb9c#32 with pc := 0x94c#32 }
  obtain ⟨trFB, cFB, imFB, hcmFB, hexFB, hpcFB', hntFB', hnpFB', hldFB, hagFB, hrdB, _, hspFB⟩ :=
    c0_fetch_const_exec cJFB imMy (c0Slot 2) 3#32 0xb9c#32 constBMontWords hBL
      (by decide) (by decide) (by decide) rfl
      ((setSReg_trapped ..).trans hntFB) ((setSReg_pendingWb ..).trans hnpFB) hldMy
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h2FB)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h10FB)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h11FB)
      ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
  have ⟨hqxML, hqxMLt⟩ : qxM.length = 8 ∧ words32Nat qxM < p256 := by
    rw [hqxM]
    exact c0d_natToWords_lt (montMul_lt (words32Nat qx) (words32Nat constR2PWords))
  have ⟨hqyML, hqyMLt⟩ : qyM.length = 8 ∧ words32Nat qyM < p256 := by
    rw [hqyM]
    exact c0d_natToWords_lt (montMul_lt (words32Nat qy) (words32Nat constR2PWords))
  have hsOn0V : (c0Phase0BSlots im0 qxM qyM).validMask (fun i => decide (i.val < 3)) := fun i hi =>
    by
    dsimp only [c0Phase0BSlots]
    by_cases h0 : i.val = 0
    · rw [ite_eq_left h0]
      exact ⟨hqxML, hqxMLt⟩
    · rw [ite_eq_right h0]
      by_cases h1 : i.val = 1
      · rw [ite_eq_left h1]
        exact ⟨hqyML, hqyMLt⟩
      · rw [ite_eq_right h1]; have h2 : i.val = 2 := by have := of_decide_eq_true hi; lia
        rw [ite_eq_left h2]
        exact ⟨hBL, hBLt⟩
  have hsOn0M : (c0Phase0BSlots im0 qxM qyM).inMem imFB := fun i => by
    dsimp only [c0Phase0BSlots]
    by_cases h0 : i.val = 0
    · rw [ite_eq_left h0, h0, hqxM]
      exact (c0Slot_agree_fetch (by decide) (by decide) (by decide) hagFB).trans
        ((c0Slot_read_of_agree_mul (by decide) (by decide) (by decide) hagMy).trans hrdQxM)
    · rw [ite_eq_right h0]
      by_cases h1 : i.val = 1
      · rw [ite_eq_left h1, h1, hqyM]
        exact (c0Slot_agree_fetch (by decide) (by decide) (by decide) hagFB).trans hrdQyM
      · rw [ite_eq_right h1]
        by_cases h2 : i.val = 2
        · rw [ite_eq_left h2, h2]
          exact hrdB
        · rw [ite_eq_right h2]
          have h3 : 3 ≤ i.val := by lia
          have h8 : i.val ≤ 8 := by lia
          exact (c0Slot_agree_fetch (by decide) h8 (by lia) hagFB).trans
            ((c0Slot_read_of_agree_mul (by decide) h8 (by lia) hagMy).trans
              ((c0Slot_read_of_agree_mul (by decide) h8 (by lia) hagMx).trans
                ((c0Slot_agree_fetch (by decide) h8 (by lia) hagR2).trans
                  ((c0Slot_agree_ne (by decide) h8 (by lia) hagQy).trans
                    (c0Slot_agree_ne (by decide) h8 (by lia) hagQx)))))
  have hrdRFB : readWords imFB (c0Slot 8) 8 = r :=
    (c0Slot_agree_fetch (by decide) (by decide) (by decide) hagFB).trans
      ((c0Slot_read_of_agree_mul (by decide) (by decide) (by decide) hagMy).trans
        ((c0Slot_read_of_agree_mul (by decide) (by decide) (by decide) hagMx).trans
          ((c0Slot_agree_fetch (by decide) (by decide) (by decide) hagR2).trans
            ((c0Slot_agree_ne (by decide) (by decide) (by decide) hagQy).trans
              ((c0Slot_agree_ne (by decide) (by decide) (by decide) hagQx).trans hrdR)))))
  obtain ⟨cOP, trOP, hcmOP, hblkOP, hpcOP, hntOP, hnpOP, h2OP, h10OP⟩ :=
    run_blk cert_p0bOncurvePtr hpcFB' hntFB' hnpFB' hldFB
      (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x10 = w32 0x0d80)
      ⟨trivial, trivial, trivial, trivial, trivial⟩
      (ev_nop <| ev_nop <|
        ev_auipc (v := 0xba0#32) (by unfold stepPc; dsimp only; rw [hpcFB']; decide) <|
        ev_addi (v := w32 0x0d80) (by sreg) (by decide) <|
        ev_done ⟨by sreg; exact hspFB, by sreg⟩)
  have hjOn := coreIoExec_jal_tgt 0 0xba8 .x1 (c0RelI64 0x984 0xba8) 2 0x984#32 0xbaa#32
    cert_p0bOncurveJ (by decide) (by decide) (by decide) cOP imFB (hpcOP.trans (by decide)) hntOP
      hnpOP hldFB
  let cJOn := { setSReg cOP .x1 0xbaa#32 with pc := 0x984#32 }
  have hOnRes := c0_run_bc_masked_exec c0BcOncurve 0x0d80 cJOn imFB 0xbaa#32
    (c0Phase0BSlots im0 qxM qyM) (fun i => decide (i.val < 3))
    (by decide) (by decide) (by decide) c0_bc_oncurve_read c0_oncurve_opM c0_oncurve_term
    (by decide) hsOn0V hsOn0M rfl ((setSReg_trapped ..).trans hntOP)
    ((setSReg_pendingWb ..).trans hnpOP) hldFB
    ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h2OP)
    ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h10OP)
    ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
  rcases rOn with ⟨cmOn, sOn⟩
  rw [← hrOn] at hOnRes
  obtain ⟨trOn, cOn, imOn, hcmOn, hexOn, hpcOn, hntOn, hnpOn, hldOn, _, hspOn, hsOnmV, hsmOn,
    hpresOn⟩ := hOnRes
  have hsOnV5 : sOn.validMask (fun i => decide (i.val < 5)) := fun i hi => hsOnmV i (by
    have h : ∀ j : Fin 8, j.val < 5 →
      c0BcMaskOut c0BcOncurve (fun k => decide (k.val < 3)) j = true := by decide
    exact h i (of_decide_eq_true hi))
  have hsOnV : sOn.validMask (fun i => decide (i.val < 2)) := fun i hi =>
    hsOnV5 i (decide_eq_true (by have := of_decide_eq_true hi; lia))
  have hrdROn : readWords imOn (c0Slot 8) 8 = r := by
    refine (List.ext_getElem (by simp [readWords_length]) fun i hi _ => ?_).trans hrdRFB
    rw [readWords_length] at hi
    rw [readWords_getElem imOn _ 8 i hi (by decide), readWords_getElem imFB _ 8 i hi (by decide)]
    have hidx : ((c0Slot 8 + w32 (4 * i)).extractLsb' 2 10).toNat = 1008 + i := by
      have h8N : (c0Slot 8).toNat = 4032 := by decide
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add,
        Nat.shiftRight_eq_div_pow]
      lia
    exact hpresOn _ (Or.inl (by lia))
  have hsOn01 : sOn ⟨0, by decide⟩ = qxM ∧ sOn ⟨1, by decide⟩ = qyM := by
    have h0 := c0BcProgSpec_unwritten (prog := c0BcOncurve) (s := c0Phase0BSlots im0 qxM qyM) (d :=
      ⟨0, by decide⟩) (by decide)
    have h1 := c0BcProgSpec_unwritten (prog := c0BcOncurve) (s := c0Phase0BSlots im0 qxM qyM) (d :=
      ⟨1, by decide⟩) (by decide)
    rw [← hrOn] at h0 h1
    exact ⟨h0, h1⟩
  obtain ⟨cEqa, trEqa, hcmEqa, hblkEq, hpcEq, hntEq, hnpEq, h2Eq, h10Eqa, h11Eqa⟩ :=
    run_blk cert_p0bEq hpcOn hntOn hnpOn hldOn
      (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x10 = c0Slot 3 ∧ getSReg c .x11 = c0Slot 4)
      ⟨trivial, trivial, trivial⟩
      (ev_addi (v := c0Slot 3) hspOn (by decide) <|
        ev_addi (v := c0Slot 4) (by sreg; exact hspOn) (by decide) <|
        ev_done ⟨by sreg; exact hspOn, by sreg, by sreg⟩)
  have hjEq := coreIoExec_jal_tgt 0 0xbae .x1 (c0RelI64 0x7d4 0xbae) 2 0x7d4#32 0xbb0#32
    cert_p0bEqJ (by decide) (by decide) (by decide) cEqa imOn (hpcEq.trans (by decide)) hntEq hnpEq
      hldOn
  let cJEq := { setSReg cEqa .x1 0xbb0#32 with pc := 0x7d4#32 }
  obtain ⟨trEq, cEq, hcmEq, hexEq, hpcEq', hntEq', hnpEq', h10Eq, hfrEq⟩ :=
    c0_eq8_exec cJEq imOn (c0Slot 3) (c0Slot 4) 0xbb0#32
      (sOn ⟨3, by decide⟩) (sOn ⟨4, by decide⟩) (hsOnV5 ⟨3, by decide⟩ (by decide)).1
      (hsOnV5 ⟨4, by decide⟩ (by decide)).1
      (by decide) (by decide) (hsmOn ⟨3, by decide⟩) (by decide) (by decide) (hsmOn ⟨4, by decide⟩)
      rfl ((setSReg_trapped ..).trans hntEq) ((setSReg_pendingWb ..).trans hnpEq) hldOn
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h10Eqa)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h11Eqa)
      ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
  have hspEq : getSReg cEq .x2 = c0Sp :=
    (hfrEq .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
      (getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h2Eq
  let okCurve : W32 := if sOn ⟨3, by decide⟩ = sOn ⟨4, by decide⟩ then 1#32 else 0#32
  obtain ⟨cOk, trOk, hcmOk, hblkOk, hpcOk, hntOk, hnpOk, h10Ok, h2Ok⟩ :=
    run_blk cert_p0bPushOk hpcEq' hntEq' hnpEq' hldOn
      (P := fun c => getSReg c .x10 = okCurve ∧ getSReg c .x2 = c0Sp)
      ⟨trivial, trivial⟩
      (ev_push (v := okCurve) h10Eq <| ev_done ⟨by sreg; exact h10Eq, by sreg; exact hspEq⟩)
  obtain ⟨trP1, hexP1, hcmP1⟩ : ∃ tr,
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0) (fun c im => c = cQy ∧ im = imQy) ∧
      commProj tr = s.map (.fifoPush 2) ++ r.map (.fifoPush 2) ++ zMod.map (.fifoPush 2) ++
        qx.map (.fifoPop 3) ++ qy.map (.fifoPop 3) := by
    refine ⟨_, (ct (ct (ct (ct (ct (ct hexPS hblkPR) hjPR) hexPR) hexPZ) hexQx) hexQy).conseq
      (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩), ?_⟩
    simp only [commProj_append, hcmPS, hcmPRa,
      show commProj [(0xb72#32, .pure)] = [] from rfl, hcmPR, hcmPZ, hcmQx, hcmQy,
      show (2 = 0) = False from by decide, ↓reduceIte, List.nil_append, List.append_assoc]
  obtain ⟨trP2, hexP2, hcmP2⟩ : ∃ tr,
      CoreIoExec 0 tr (fun c im => c = cQy ∧ im = imQy) (fun c im => c = cFB ∧ im = imFB) ∧
      commProj tr = c0FetchComm 4#32 2#32 constR2PWords ++
        c0P0MulComm qx constR2PWords ++ c0P0MulComm qy constR2PWords ++
        c0FetchComm 4#32 3#32 constBMontWords := by
    refine ⟨_, (ct (ct (ct ((ct ((ct (ct (ct hblkFR2 hjFR2) hexR2) hexMxs).trans hexMx)
      hexMys).trans hexMy) hblkFB) hjFB) hexFB).conseq
      (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩), ?_⟩
    rw [commProj_append, commProj_append, commProj_append, commProj_append,
      commProj_append, commProj_append, commProj_append, commProj_append, commProj_append]
    rw [hcmFR2, show commProj [(0xb84#32, .pure)] = [] from rfl, hcmR2, hcmMxs, hcmMx, hcmMys,
      hcmMy, hcmFBa, show commProj [(0xb9a#32, .pure)] = [] from rfl, hcmFB]
    simp only [List.nil_append, List.append_nil, List.append_assoc]
  obtain ⟨trP3, hexP3, hcmP3⟩ : ∃ tr,
      CoreIoExec 0 tr (fun c im => c = cFB ∧ im = imFB) (fun c im => c = cOk ∧ im = imOn) ∧
      commProj tr = cmOn ++ [.fifoPush 2 okCurve] := by
    refine ⟨_, (ct (ct (ct (ct (ct (ct hblkOP hjOn) hexOn) hblkEq) hjEq) hexEq) hblkOk).conseq
      (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩), ?_⟩
    rw [commProj_append, commProj_append, commProj_append, commProj_append,
      commProj_append, commProj_append]
    rw [hcmOP, show commProj [(0xba8#32, .pure)] = [] from rfl, hcmOn, hcmEqa,
      show commProj [(0xbae#32, .pure)] = [] from rfl, hcmEq, hcmOk]
    simp only [List.nil_append, List.append_nil]
  have hPreEx := (hexP1.trans hexP2).trans hexP3
  have hbr := coreIoExec_branch_tgt 0 0xbb2 1 .x10 .x0 8 2 0xbba#32 0xbb4#32 cert_p0bBrOk
    (by decide) (by decide) (by decide) cOk imOn (hpcOk.trans (by decide)) hntOk hnpOk hldOn
  by_cases hOk0 : okCurve = 0#32
  · have hcF : branchCond 1 (getSReg cOk .x10) (getSReg cOk .x0) = false := by
      rw [h10Ok, hOk0, gr_x0]
      rfl
    let cOk' := { cOk with pc := 0xbb4#32 }
    have hbr' : CoreIoExec 0 [(0xbb2#32, .pure)] (fun c im => c = cOk ∧ im = imOn)
        (fun c im => c = cOk' ∧ im = imOn ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcF, cOk'] using hbr
    obtain ⟨cRj, trRj, hcmRj, hblkRj, hpcRj, hntRj, hnpRj, h2Rj⟩ :=
      run_blk cert_p0bRej (c := cOk') rfl hntOk hnpOk hldOn (P := fun c => getSReg c .x2 = c0Sp)
        ⟨trivial, trivial, trivial⟩
        (ev_pushZero <| ev_pushZero <| ev_done (by sreg; exact (getSReg_with_pc ..).trans h2Ok))
    have hjRj := coreIoExec_jal_tgt 0 0xbb8 .x0 (c0RelI64 0xd5a 0xbb8) 2 0xd5a#32 0xbba#32
      cert_p0bRejJ (by decide) (by decide) (by decide) cRj imOn (hpcRj.trans (by decide)) hntRj
        hnpRj hldOn
    refine ⟨_, { cRj with pc := 0xd5a#32 }, imOn, ?_,
      ct (ct (hPreEx.trans hbr') hblkRj) hjRj,
      by
        dsimp only
        rw [ite_eq_left hOk0], hntRj, hnpRj, hldOn,
      (getSReg_with_pc ..).trans h2Rj, hrdROn, hsOnV, hsmOn, hsOn01.1, hsOn01.2⟩
    dsimp only
    rw [ite_eq_left hOk0]
    simp only [commProj_append, hcmP1, hcmP2, hcmP3,
      show commProj [(0xbb2#32, .pure)] = [] from rfl, hcmRj,
      show commProj [(0xbb8#32, .pure)] = [] from rfl,
      List.nil_append, List.append_nil, List.append_assoc, okCurve]
  · have hcT : branchCond 1 (getSReg cOk .x10) (getSReg cOk .x0) = true := by
      rw [h10Ok, gr_x0]
      simp only [branchCond, bne_iff_ne]
      exact hOk0
    have hbr' : CoreIoExec 0 [(0xbb2#32, .pure)] (fun c im => c = cOk ∧ im = imOn)
        (fun c im => c = { cOk with pc := 0xbba#32 } ∧ im = imOn ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcT] using hbr
    refine ⟨_, { cOk with pc := 0xbba#32 }, imOn, ?_, hPreEx.trans hbr',
      by
        dsimp only
        rw [ite_eq_right hOk0], hntOk, hnpOk, hldOn,
      (getSReg_with_pc ..).trans h2Ok, hrdROn, hsOnV, hsmOn, hsOn01.1, hsOn01.2⟩
    dsimp only
    rw [ite_eq_right hOk0]
    simp only [commProj_append, hcmP1, hcmP2, hcmP3,
      show commProj [(0xbb2#32, .pure)] = [] from rfl,
      List.append_nil, List.append_assoc, okCurve]

/-! ## 4. Startup (`0x000..0xb28`) & Phase 0A (`0xb28..0xb6c`) -/

private noncomputable def c0StartOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x0, .imm .lui .x2 .x0 1, 4)]
private noncomputable def c0ProSpOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xb20, .imm .addi .x2 .x2 (-0x140), 2)]
private noncomputable def c0PopSOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xb22, .bin .add .x10 .x0 .x2, 2)]
private noncomputable def c0SwClkOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xb28, .sw .x5 .x2 0x128, 4), (0xb2c, .imm .addi .x10 .x2 0x100, 2)]
private noncomputable def c0PopZOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xb30, .imm .addi .x10 .x2 0x20, 2)]
private noncomputable def c0Ev2ChkSOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xb34, .imm .addi .x13 .x0 2, 2), (0xb36, .evSet .x13, 2), (0xb38, .bin .add .x10 .x0 .x2, 2)]
private noncomputable def c0ChkROps : List (Nat × MegaMiniOp × Nat) :=
  [(0xb3c, .bin .add .x9 .x0 .x10, 2), (0xb3e, .imm .addi .x10 .x2 0x100, 2)]
private noncomputable def c0AndLtOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xb42, .bin .and .x9 .x9 .x10, 2), (0xb44, .imm .addi .x10 .x2 0x20, 2),
   (0xb46, .imm .auipc .x11 .x0 0, 4), (0xb4a, .imm .addi .x11 .x11 658, 4)]
private noncomputable def c0SubZOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xb52, .imm .addi .x10 .x2 0x20, 2), (0xb54, .imm .addi .x11 .x2 0x20, 2),
   (0xb56, .nop, 2), (0xb58, .imm .auipc .x12 .x0 0, 4), (0xb5c, .imm .addi .x12 .x12 640, 4)]
private noncomputable def c0OkBasicOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xb62, .fifoPush 2 .x9, 2), (0xb64, .fifoPop .x13 3, 2), (0xb66, .fifoPush 0 .x13, 2)]
private theorem cert_c0Start : decodeMegaBlock 0 0x0 1 = some c0StartOps := by decide
private theorem cert_c0StartJ : checkJalAt 0 0x4 .x0 (c0RelI64 0xb20 0x4) 4 = true := by decide
private theorem cert_c0ProSp : decodeMegaBlock 0 0xb20 1 = some c0ProSpOps := by decide
private theorem cert_c0PopS : decodeMegaBlock 0 0xb22 1 = some c0PopSOps := by decide
private theorem cert_c0PopSJ : checkJalAt 0 0xb24 .x1 (c0RelI64 0x8b0 0xb24) 2 = true := by decide
private theorem cert_c0ReadClk : checkReadClkAt 0 0xb26 .x5 2 = true := by decide
private theorem cert_c0SwClk : decodeMegaBlock 0 0xb28 2 = some c0SwClkOps := by decide
private theorem cert_c0PopRJ : checkJalAt 0 0xb2e .x1 (c0RelI64 0x8b0 0xb2e) 2 = true := by decide
private theorem cert_c0PopZ : decodeMegaBlock 0 0xb30 1 = some c0PopZOps := by decide
private theorem cert_c0PopZJ : checkJalAt 0 0xb32 .x1 (c0RelI64 0x8b0 0xb32) 2 = true := by decide
private theorem cert_c0Ev2ChkS : decodeMegaBlock 0 0xb34 3 = some c0Ev2ChkSOps := by decide
private theorem cert_c0ChkSJ : checkJalAt 0 0xb3a .x1 (c0RelI64 0x874 0xb3a) 2 = true := by decide
private theorem cert_c0ChkR : decodeMegaBlock 0 0xb3c 2 = some c0ChkROps := by decide
private theorem cert_c0ChkRJ : checkJalAt 0 0xb40 .x1 (c0RelI64 0x874 0xb40) 2 = true := by decide
private theorem cert_c0AndLt : decodeMegaBlock 0 0xb42 4 = some c0AndLtOps := by decide
private theorem cert_c0LtZJ : checkJalAt 0 0xb4e .x1 (c0RelI64 0x7f0 0xb4e) 2 = true := by decide
private theorem cert_c0BrZ : checkBranchAt 0 0xb50 1 .x10 .x0 18 2 = true := by decide
private theorem cert_c0SubZ : decodeMegaBlock 0 0xb52 5 = some c0SubZOps := by decide
private theorem cert_c0SubZJ : checkJalAt 0 0xb60 .x1 (c0RelI64 0x820 0xb60) 2 = true := by decide
private theorem cert_c0OkBasic : decodeMegaBlock 0 0xb62 3 = some c0OkBasicOps := by decide
private theorem cert_c0BrBasic : checkBranchAt 0 0xb68 0 .x13 .x0 498 4 = true := by decide

/-- Stage 0 pre-clock (`0x000..0xb28`): reset to `pc = 0xb28#32`, popping `s` and executing
`mv t0, t6` (`readClk`), producing existential start timestamp `tStart : W32` in `x5`. -/
theorem c0_stage0_pre_clk_exec (c0 : CSt) (im0 : Imem) (s : L32) (hsL : s.length = 8)
    (hpc : c0.pc = 0#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) :
    ∃ tr c1 im1,
      commProj tr = s.map (.fifoPop 0) ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => ∃ tStart : W32, c = { setSReg c1 .x5 tStart with pc := 0xb28#32 } ∧
          im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded 0 im) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      getSReg c1 .x2 = c0Sp ∧ readWords im1 (c0Slot 0) 8 = s ∧
      imemAgreeOutside im0 im1 944 952 := by
  obtain ⟨c0A, tr0, hcm0, hblk0, hpc0, hnt0, hnp0, h2_0⟩ :=
    run_blk cert_c0Start hpc hnt hnp hld (P := fun c => getSReg c .x2 = 0x1000#32)
      ⟨trivial, trivial⟩ (ev_lui (v := 0x1000#32) (by decide) <| ev_done (by sreg))
  have hj0 := coreIoExec_jal_tgt 0 0x4 .x0 (c0RelI64 0xb20 0x4) 4 0xb20#32 0x8#32
    cert_c0StartJ (by decide) (by decide) (by decide) c0A im0 (hpc0.trans (by decide)) hnt0 hnp0 hld
  let cM0 := { c0A with pc := 0xb20#32 }
  obtain ⟨cSp, trSp, hcmSp, hblkSp, hpcSp, hntSp, hnpSp, h2Sp⟩ :=
    run_blk cert_c0ProSp (c := cM0) rfl hnt0 hnp0 hld (P := fun c => getSReg c .x2 = c0Sp)
      ⟨trivial, trivial⟩
      (ev_addi (v := c0Sp) ((getSReg_with_pc ..).trans h2_0) (by decide) <| ev_done (by sreg))
  obtain ⟨cPSa, trPSa, hcmPSa, hblkPS, hpcPS, hntPS, hnpPS, h2PS, h10PS⟩ :=
    run_blk cert_c0PopS (hpcSp.trans (by decide)) hntSp hnpSp hld
      (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x10 = c0Slot 0)
      ⟨trivial, trivial⟩
      (ev_add (gr_x0 _) h2Sp (BitVec.zero_add _) <|
        ev_done ⟨by sreg; exact h2Sp, by sreg⟩)
  have hjPS := coreIoExec_jal_tgt 0 0xb24 .x1 (c0RelI64 0x8b0 0xb24) 2 0x8b0#32 0xb26#32
    cert_c0PopSJ (by decide) (by decide) (by decide) cPSa im0 (hpcPS.trans (by decide)) hntPS hnpPS
      hld
  let cJPS := { setSReg cPSa .x1 0xb26#32 with pc := 0x8b0#32 }
  obtain ⟨trPS, c1, im1, hcmPS, hexPS, hpc1, hnt1, hnp1, hld1, hag1, hrdS, hfr1⟩ :=
    c0_pop8_x16_exec cJPS im0 (c0Slot 0) 0xb26#32 s hsL rfl
      ((setSReg_trapped ..).trans hntPS) ((setSReg_pendingWb ..).trans hnpPS) hld
      ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h10PS)
      (by decide) (by decide) (by decide)
  have h2_1 : getSReg c1 .x2 = c0Sp :=
    (hfr1 .x2).trans <| (getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans
      h2PS
  have hclk := coreIoExec_readClk 0 0xb26 .x5 2 0xb28#32 cert_c0ReadClk (by decide) c1 im1
    hpc1 hnt1 hnp1 hld1
  have hexAll := ct (ct (ct (ct (ct (ct hblk0 hj0) hblkSp) hblkPS) hjPS) hexPS) hclk
  refine ⟨_, c1, im1, ?_, hexAll, hnt1, hnp1, hld1, h2_1, hrdS,
    by have h0N : (c0Slot 0).toNat / 4 = 944 := by decide
       rw [h0N] at hag1
       exact hag1⟩
  simp only [commProj_append, hcm0, hcmSp, hcmPSa, hcmPS, commProj, BioIoOp.isComm,
    Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil]

private noncomputable def c0ChkPreOpsD : List (Nat × MegaMiniOp × Nat) :=
  [(0x874, .sw .x1 .x2 288, 4), (0x878, .bin .add .x7 .x0 .x10, 2)]
private noncomputable def c0ChkMidOpsD : List (Nat × MegaMiniOp × Nat) :=
  [(0x87e, .bin .add .x10 .x0 .x7, 2), (0x880, .nop, 2),
   (0x882, .imm .auipc .x11 .x0 0, 4), (0x886, .imm .addi .x11 .x11 1366, 4)]
private noncomputable def c0ChkRetOpsD : List (Nat × MegaMiniOp × Nat) :=
  [(0x88c, .lw .x1 .x2 288, 4)]
private noncomputable def c0ChkZeroOpsD : List (Nat × MegaMiniOp × Nat) :=
  [(0x892, .imm .addi .x10 .x0 0, 2), (0x894, .lw .x1 .x2 288, 4)]

private theorem cert_c0ChkPreD : decodeMegaBlock 0 0x874 2 = some c0ChkPreOpsD := by decide
private theorem cert_c0ChkJZD : checkJalAt 0 0x87a .x1 (-186) 2 = true := by decide
private theorem cert_c0ChkBrD : checkBranchAt 0 0x87c 1 .x10 .x0 22 2 = true := by decide
private theorem cert_c0ChkMidD : decodeMegaBlock 0 0x87e 4 = some c0ChkMidOpsD := by decide
private theorem cert_c0ChkJLtD : checkJalAt 0 0x88a .x1 (-154) 2 = true := by decide
private theorem cert_c0ChkRetLD : decodeMegaBlock 0 0x88c 1 = some c0ChkRetOpsD := by decide
private theorem cert_c0ChkRet1D : checkJalrAt 0 0x890 .x1 = true := by decide
private theorem cert_c0ChkZeroD : decodeMegaBlock 0 0x892 2 = some c0ChkZeroOpsD := by decide
private theorem cert_c0ChkRet2D : checkJalrAt 0 0x898 .x1 = true := by decide

private theorem c0_chk_1_lt_n_exec_tight (c0 : CSt) (im0 : Imem) (ptr ra : W32) (ws : L32)
    (hwsL : ws.length = 8)
    (hp4 : ptr.toNat % 4 = 0) (hpHi : ptr.toNat + 32 ≤ 0x1000) (hpRd : readWords im0 ptr 8 = ws)
    (hpDisj7 : c0Slot 7 = ptr ∨ (c0Slot 7).toNat + 32 ≤ ptr.toNat ∨
      ptr.toNat + 32 ≤ (c0Slot 7).toNat)
    (hpDisjRa : ptr.toNat + 32 ≤ (c0Sp + 288#32).toNat ∨ (c0Sp + 288#32).toNat + 4 ≤ ptr.toNat)
    (hpc : c0.pc = 0x874#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp)
    (h10 : getSReg c0 .x10 = ptr) (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) :
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      (∀ w : BitVec 10, (w.toNat < 1000 ∨ 1008 ≤ w.toNat) → w.toNat ≠ 1016 →
        im1.readWord w = im0.readWord w) ∧
      getSReg c1 .x10 = (if 1 ≤ words32Nat ws ∧ words32Nat ws < n256 then 1#32 else 0#32) ∧
      getSReg c1 .x2 = c0Sp ∧ getSReg c1 .x9 = getSReg c0 .x9 := by
  have h288S : isMegaStackWordAddr 0 (c0Sp + 288#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  let imP := im0.writeWord ((c0Sp + 288#32).extractLsb' 2 10) ra
  obtain ⟨c0A, tr0, hcm0, hblk0, hpc0, hnt0, hnp0, h2_0, h7_0, h10_0, h9_0⟩ :=
    run_blk cert_c0ChkPreD hpc hnt hnp hld (imF := imP)
      (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x7 = ptr ∧ getSReg c .x10 = ptr ∧
        getSReg c .x9 = getSReg c0 .x9)
      (pre_sw hsp (i64w 288 288#32) h288S fun _ => ⟨trivial, trivial⟩)
      (ev_sw hsp hra (i64w 288 288#32) <|
        ev_add (gr_x0 _) (by sreg; exact h10) (BitVec.zero_add ptr) <|
        ev_done ⟨by sreg; exact hsp, by sreg, by sreg; exact h10, by sreg; rfl⟩)
  have hldP : MegaImemLoaded 0 imP := megaImemLoaded_writeWord_stack hld h288S
  have hagP : imemAgreeOutside im0 imP 1016 1017 :=
    imemAgreeOutside_writeWord_addr (a := c0Sp + 288#32) (by decide) (by decide) (by decide)
  have hjZ := coreIoExec_jal_tgt 0 0x87a .x1 (-186) 2 0x7c0#32 0x87c#32 cert_c0ChkJZD
    (by decide) (by decide) (by decide) c0A imP (hpc0.trans (by decide)) hnt0 hnp0 hldP
  let cJZ := { setSReg c0A .x1 0x87c#32 with pc := 0x7c0#32 }
  have hpRdP : readWords imP ptr 8 = ws := by
    rw [← hpRd]
    exact readWords_eq_of_agreeOutside hagP hpHi hp4
      (by rcases hpDisjRa with h1 | h2
          · exact Or.inl (by simp only [c0Sp, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; lia)
          · exact Or.inr (by simp only [c0Sp, BitVec.toNat_add, BitVec.toNat_ofNat] at h2; lia))
  obtain ⟨trZ, cZ, hcmZ, hexZ, hpcZ, hntZ, hnpZ, h10Z, hfrZ⟩ :=
    c0_is_zero8_exec cJZ imP ptr 0x87c#32 ws hwsL hp4 hpHi hpRdP rfl
      ((setSReg_trapped ..).trans hnt0) ((setSReg_pendingWb ..).trans hnp0) hldP
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h10_0)
      ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
  have h2Z : getSReg cZ .x2 = c0Sp :=
    (hfrZ .x2 (by decide) (by decide) (by decide) (by decide)).trans <|
      (getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h2_0
  have h7Z : getSReg cZ .x7 = ptr :=
    (hfrZ .x7 (by decide) (by decide) (by decide) (by decide)).trans <|
      (getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h7_0
  have h9Z : getSReg cZ .x9 = getSReg c0 .x9 :=
    (hfrZ .x9 (by decide) (by decide) (by decide) (by decide)).trans <|
      (getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h9_0
  have hbr := coreIoExec_branch_tgt 0 0x87c 1 .x10 .x0 22 2 0x892#32 0x87e#32 cert_c0ChkBrD
    (by decide) (by decide) (by decide) cZ imP hpcZ hntZ hnpZ hldP
  have hpreZ := ct (ct hblk0 hjZ) hexZ
  by_cases hz : words32Nat ws = 0
  · have hcT : branchCond 1 (getSReg cZ .x10) (getSReg cZ .x0) = true := by
      rw [h10Z, ite_eq_left hz, gr_x0]
      decide
    let cZ0 := { cZ with pc := 0x892#32 }
    have hbr' : CoreIoExec 0 [(0x87c#32, .pure)] (fun c im => c = cZ ∧ im = imP)
        (fun c im => c = cZ0 ∧ im = imP ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) := by simpa [hcT, cZ0] using hbr
    have h2Z0 : getSReg cZ0 .x2 = c0Sp := (getSReg_with_pc ..).trans h2Z
    have h9Z0 : getSReg cZ0 .x9 = getSReg c0 .x9 := (getSReg_with_pc ..).trans h9Z
    have hraP : imP.readWord ((c0Sp + 288#32).extractLsb' 2 10) = ra :=
      WordMem.readWord_writeWord_same ..
    obtain ⟨cE, trE, hcmE, hblkE, hpcE, hntE, hnpE, h1E, h10E, h2E, h9E⟩ :=
      run_blk cert_c0ChkZeroD (c := cZ0) rfl hntZ hnpZ hldP
        (P := fun c => getSReg c .x1 = ra ∧ getSReg c .x10 = 0#32 ∧ getSReg c .x2 = c0Sp ∧
          getSReg c .x9 = getSReg c0 .x9)
        (pre_addi (v := 0#32) (gr_x0 _) (by decide) <|
          pre_lw (by sreg; exact h2Z0) (i64w 288 288#32) (isMegaStackWordAddr_local h288S) fun _ =>
            trivial)
        (ev_addi (v := 0#32) (gr_x0 _) (by decide) <|
          ev_lw (by sreg; exact h2Z0) (i64w 288 288#32) hraP <|
          ev_done ⟨by sreg, by sreg, by sreg; exact h2Z0, by sreg; exact h9Z0⟩)
    have hret := coreIoExec_jalr 0 0x898 .x1 cert_c0ChkRet2D cE imP (hpcE.trans (by decide))
      hntE hnpE hldP (by rw [h1E]; exact hraEv)
    refine ⟨_, { cE with pc := getSReg cE .x1 }, imP, ?_, ct (ct (ct hpreZ hbr') hblkE) hret,
      h1E, hntE, hnpE, hldP, fun w _ hne => hagP w (by lia),
      by rw [getSReg_with_pc, h10E, ite_eq_right (fun h => by have := h.1; lia)],
      (getSReg_with_pc ..).trans h2E, (getSReg_with_pc ..).trans h9E⟩
    simp only [commProj_append, hcm0, hcmZ, hcmE, commProj, BioIoOp.isComm,
      Bool.false_eq_true, ↓reduceIte, List.nil_append]
  · have hcF : branchCond 1 (getSReg cZ .x10) (getSReg cZ .x0) = false := by
      rw [h10Z, ite_eq_right hz, gr_x0]
      rfl
    let cM0 := { cZ with pc := 0x87e#32 }
    have hbr' : CoreIoExec 0 [(0x87c#32, .pure)] (fun c im => c = cZ ∧ im = imP)
        (fun c im => c = cM0 ∧ im = imP ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) := by simpa [hcF, cM0] using hbr
    have h2M0 : getSReg cM0 .x2 = c0Sp := (getSReg_with_pc ..).trans h2Z
    have h7M0 : getSReg cM0 .x7 = ptr := (getSReg_with_pc ..).trans h7Z
    have h9M0 : getSReg cM0 .x9 = getSReg c0 .x9 := (getSReg_with_pc ..).trans h9Z
    obtain ⟨cM, trM, hcmM, hblkM, hpcM, hntM, hnpM, h2M, h10M, h11M, h9M⟩ :=
      run_blk cert_c0ChkMidD (c := cM0) rfl hntZ hnpZ hldP
        (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x10 = ptr ∧
          getSReg c .x11 = 0x0dd8#32 ∧ getSReg c .x9 = getSReg c0 .x9)
        ⟨trivial, trivial, trivial, trivial, trivial⟩
        (ev_add (gr_x0 _) h7M0 (BitVec.zero_add ptr) <| ev_nop <|
          ev_auipc (v := 0x882#32) (by unfold stepPc stepC; dsimp only [cM0]; decide) <|
          ev_addi (v := 0x0dd8#32) (by sreg) (by decide) <|
          ev_done ⟨by sreg; exact h2M0, by sreg, by sreg, by sreg; exact h9M0⟩)
    have hjLt := coreIoExec_jal_tgt 0 0x88a .x1 (-154) 2 0x7f0#32 0x88c#32 cert_c0ChkJLtD
      (by decide) (by decide) (by decide) cM imP (hpcM.trans (by decide)) hntM hnpM hldP
    let cJL := { setSReg cM .x1 0x88c#32 with pc := 0x7f0#32 }
    have hconstN : readWords imP 0x0dd8#32 8 = constNWords := c0_rodata_const_N hldP
    obtain ⟨trLt, cLt, im1, hcmLt, hexLt, hpcLt, hntLt, hnpLt, hld1, hagLt, h10Lt, hfrLt⟩ :=
      c0_lt8_exec cJL imP ptr 0x0dd8#32 0x88c#32 ws constNWords hwsL (by decide)
        hp4 hpHi hpRdP (by decide) (by decide) hconstN hpDisj7 (Or.inr (Or.inr (by decide)))
        rfl ((setSReg_trapped ..).trans hntM) ((setSReg_pendingWb ..).trans hnpM) hldP
        ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h2M)
        ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h10M)
        ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h11M)
        ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
    have h2Lt : getSReg cLt .x2 = c0Sp :=
      (hfrLt .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans <|
        (getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h2M
    have h9Lt : getSReg cLt .x9 = getSReg c0 .x9 :=
      (hfrLt .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans <|
        (getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h9M
    have hra1 : im1.readWord ((c0Sp + 288#32).extractLsb' 2 10) = ra := by
      rw [hagLt _ (Or.inr (by decide))]
      exact WordMem.readWord_writeWord_same ..
    rw [words32Nat_constN] at h10Lt
    have h10' : getSReg cLt .x10 =
        (if 1 ≤ words32Nat ws ∧ words32Nat ws < n256 then 1#32 else 0#32) := by
      rw [h10Lt]
      by_cases hlt : words32Nat ws < n256
      · rw [ite_eq_left hlt, ite_eq_left ⟨Nat.pos_of_ne_zero hz, hlt⟩]
      · rw [ite_eq_right hlt, ite_eq_right (fun h => hlt h.2)]
    obtain ⟨cE, trE, hcmE, hblkE, hpcE, hntE, hnpE, h1E, h10E, h2E, h9E⟩ :=
      run_blk cert_c0ChkRetLD hpcLt hntLt hnpLt hld1
        (P := fun c => getSReg c .x1 = ra ∧
          getSReg c .x10 = (if 1 ≤ words32Nat ws ∧ words32Nat ws < n256 then 1#32 else 0#32) ∧
          getSReg c .x2 = c0Sp ∧ getSReg c .x9 = getSReg c0 .x9)
        (pre_lw h2Lt (i64w 288 288#32) (isMegaStackWordAddr_local h288S) fun _ => trivial)
        (ev_lw h2Lt (i64w 288 288#32) hra1 <|
          ev_done ⟨by sreg, by sreg; exact h10', by sreg; exact h2Lt, by sreg; exact h9Lt⟩)
    have hret := coreIoExec_jalr 0 0x890 .x1 cert_c0ChkRet1D cE im1 (hpcE.trans (by decide))
      hntE hnpE hld1 (by rw [h1E]; exact hraEv)
    have hslot7N : (c0Slot 7).toNat / 4 = 1000 := by decide
    refine ⟨_, { cE with pc := getSReg cE .x1 }, im1, ?_,
      ct (ct (ct (ct (ct (ct hpreZ hbr') hblkM) hjLt) hexLt) hblkE) hret,
      h1E, hntE, hnpE, hld1,
      fun w hw hne => by rw [hagLt w (by rw [hslot7N]; lia), hagP w (by lia)],
      (getSReg_with_pc ..).trans h10E, (getSReg_with_pc ..).trans h2E,
      (getSReg_with_pc ..).trans h9E⟩
    simp only [commProj_append, hcm0, hcmZ, hcmM, hcmLt, hcmE, commProj, BioIoOp.isComm,
      Bool.false_eq_true, ↓reduceIte, List.nil_append]

private theorem c0_nat_sub_mod_eq {z n P : Nat} (hz : z < P) (_hn : n < P) (hge : ¬ z < n) :
    (P + z - n) % P = z - n := by
  have h1 : P + z - n = (z - n) + P := by lia
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by lia)]

private theorem c0_stage0a_from_b28_exec (c0 : CSt) (im0 : Imem) (s r z : L32) (okBasic : W32)
    (hsL : s.length = 8) (hrL : r.length = 8) (hzL : z.length = 8)
    (hrdS : readWords im0 (c0Slot 0) 8 = s)
    (hpc : c0.pc = 0xb28#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) :
    let okS : W32 := if 1 ≤ words32Nat s ∧ words32Nat s < n256 then 1#32 else 0#32
    let okR : W32 := if 1 ≤ words32Nat r ∧ words32Nat r < n256 then 1#32 else 0#32
    let okRs : W32 := okS &&& okR
    let zMod := if words32Nat z < n256 then z else natToWords32 8 (words32Nat z - n256)
    ∃ tr c1 im1,
      commProj tr =
        r.map (.fifoPop 0) ++ z.map (.fifoPop 0) ++
        [.evSet 2#24, .fifoPush 2 okRs, .fifoPop 3 okBasic, .fifoPush 0 okBasic] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = (if okBasic = 0#32 then 0xd5a#32 else 0xb6c#32) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      getSReg c1 .x2 = c0Sp ∧ readWords im1 (c0Slot 0) 8 = s ∧
      readWords im1 (c0Slot 1) 8 = zMod ∧ readWords im1 (c0Slot 8) 8 = r := by
  have h128S : isMegaStackWordAddr 0 (c0Sp + 0x128#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  let imSw := im0.writeWord ((c0Sp + 0x128#32).extractLsb' 2 10) (getSReg c0 .x5)
  obtain ⟨cSw, trSw, hcmSw, hblkSw, hpcSw, hntSw, hnpSw, h2Sw, h10Sw⟩ :=
    run_blk cert_c0SwClk hpc hnt hnp hld (imF := imSw)
      (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x10 = c0Slot 8)
      (pre_sw hsp (i64w 0x128 0x128#32) h128S fun _ => ⟨trivial, trivial⟩)
      (ev_sw hsp rfl (i64w 0x128 0x128#32) <|
        ev_addi (v := c0Slot 8) (by sreg; exact hsp) (by decide) <|
        ev_done ⟨by sreg; exact hsp, by sreg⟩)
  have hagSw : imemAgreeOutside im0 imSw 1018 1019 :=
    imemAgreeOutside_writeWord_addr (a := c0Sp + 0x128#32) (by decide) (by decide) (by decide)
  have hldSw : MegaImemLoaded 0 imSw := megaImemLoaded_writeWord_stack hld h128S
  have hjPR := coreIoExec_jal_tgt 0 0xb2e .x1 (c0RelI64 0x8b0 0xb2e) 2 0x8b0#32 0xb30#32
    cert_c0PopRJ (by decide) (by decide) (by decide) cSw imSw (hpcSw.trans (by decide)) hntSw hnpSw
      hldSw
  let cJPR := { setSReg cSw .x1 0xb30#32 with pc := 0x8b0#32 }
  obtain ⟨trPR, cPR, imPR, hcmPR, hexPR, hpcPR, hntPR, hnpPR, hldPR, hagPR, hrdR, hfrPR⟩ :=
    c0_pop8_x16_exec cJPR imSw (c0Slot 8) 0xb30#32 r hrL rfl
      ((setSReg_trapped ..).trans hntSw) ((setSReg_pendingWb ..).trans hnpSw) hldSw
      ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h10Sw)
      (by decide) (by decide) (by decide)
  have hspPR : getSReg cPR .x2 = c0Sp :=
    (hfrPR .x2).trans <| (getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans
      h2Sw
  obtain ⟨cPZa, trPZa, hcmPZa, hblkPZ, hpcPZ, hntPZ, hnpPZ, h2PZ, h10PZ⟩ :=
    run_blk cert_c0PopZ hpcPR hntPR hnpPR hldPR
      (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x10 = c0Slot 1)
      ⟨trivial, trivial⟩
      (ev_addi (v := c0Slot 1) hspPR (by decide) <| ev_done ⟨by sreg; exact hspPR, by sreg⟩)
  have hjPZ := coreIoExec_jal_tgt 0 0xb32 .x1 (c0RelI64 0x8b0 0xb32) 2 0x8b0#32 0xb34#32
    cert_c0PopZJ (by decide) (by decide) (by decide) cPZa imPR (hpcPZ.trans (by decide)) hntPZ hnpPZ
      hldPR
  let cJPZ := { setSReg cPZa .x1 0xb34#32 with pc := 0x8b0#32 }
  obtain ⟨trPZ, cPZ, imPZ, hcmPZ, hexPZ, hpcPZ', hntPZ', hnpPZ', hldPZ, hagPZ, hrdZ, hfrPZ⟩ :=
    c0_pop8_x16_exec cJPZ imPR (c0Slot 1) 0xb34#32 z hzL rfl
      ((setSReg_trapped ..).trans hntPZ) ((setSReg_pendingWb ..).trans hnpPZ) hldPR
      ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h10PZ)
      (by decide) (by decide) (by decide)
  have hspPZ : getSReg cPZ .x2 = c0Sp :=
    (hfrPZ .x2).trans <| (getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans
      h2PZ
  have hrdSPZ : readWords imPZ (c0Slot 0) 8 = s :=
    (c0Slot_agree_ne (by decide) (by decide) (by decide) hagPZ).trans
      ((c0Slot_agree_ne (by decide) (by decide) (by decide) hagPR).trans
        ((readWords_eq_of_agreeOutside hagSw (by decide) (by decide) (Or.inl (by decide))).trans
          hrdS))
  have hrdRPZ : readWords imPZ (c0Slot 8) 8 = r :=
    (c0Slot_agree_ne (by decide) (by decide) (by decide) hagPZ).trans hrdR
  obtain ⟨cE2, trE2, hcmE2, hblkE2, hpcE2, hntE2, hnpE2, h2E2, h10E2⟩ :=
    run_blk cert_c0Ev2ChkS hpcPZ' hntPZ' hnpPZ' hldPZ
      (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x10 = c0Slot 0)
      ⟨trivial, trivial, trivial, trivial⟩
      (ev_addi (v := 2#32) (gr_x0 _) (by decide) <|
        ev_evSet (v := 2#32) (m := 2#24) (by sreg) (by decide) <|
        ev_add (gr_x0 _) (by sreg; exact hspPZ) (BitVec.zero_add _) <|
        ev_done ⟨by sreg; exact hspPZ, by sreg⟩)
  have hjCS := coreIoExec_jal_tgt 0 0xb3a .x1 (c0RelI64 0x874 0xb3a) 2 0x874#32 0xb3c#32
    cert_c0ChkSJ (by decide) (by decide) (by decide) cE2 imPZ (hpcE2.trans (by decide)) hntE2 hnpE2
      hldPZ
  let cJCS := { setSReg cE2 .x1 0xb3c#32 with pc := 0x874#32 }
  obtain ⟨trCS, cCS, imCS, hcmCS, hexCS, hpcCS, hntCS, hnpCS, hldCS, hagCS, h10CS, hspCS, _⟩ :=
    c0_chk_1_lt_n_exec_tight cJCS imPZ (c0Slot 0) 0xb3c#32 s hsL (by decide) (by decide) hrdSPZ
      (by decide) (by decide) rfl ((setSReg_trapped ..).trans hntE2)
      ((setSReg_pendingWb ..).trans hnpE2) hldPZ
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h2E2)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h10E2)
      ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
  have hrdRCS : readWords imCS (c0Slot 8) 8 = r := by
    refine (List.ext_getElem (by simp [readWords_length]) fun i hi _ => ?_).trans hrdRPZ
    rw [readWords_length] at hi
    rw [readWords_getElem imCS _ 8 i hi (by decide), readWords_getElem imPZ _ 8 i hi (by decide)]
    have hidx : ((c0Slot 8 + w32 (4 * i)).extractLsb' 2 10).toNat = 1008 + i := by
      have h8N : (c0Slot 8).toNat = 4032 := by decide
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add,
        Nat.shiftRight_eq_div_pow]
      lia
    exact hagCS _ (Or.inr (by lia)) (by lia)
  let okS : W32 := if 1 ≤ words32Nat s ∧ words32Nat s < n256 then 1#32 else 0#32
  let okR : W32 := if 1 ≤ words32Nat r ∧ words32Nat r < n256 then 1#32 else 0#32
  let okRs : W32 := okS &&& okR
  obtain ⟨cCRa, trCRa, hcmCRa, hblkCR, hpcCR, hntCR, hnpCR, h2CR, h9CRa, h10CRa⟩ :=
    run_blk cert_c0ChkR hpcCS hntCS hnpCS hldCS
      (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x9 = okS ∧ getSReg c .x10 = c0Slot 8)
      ⟨trivial, trivial, trivial⟩
      (ev_add (gr_x0 _) h10CS (BitVec.zero_add okS) <|
        ev_addi (v := c0Slot 8) (by sreg; exact hspCS) (by decide) <|
        ev_done ⟨by sreg; exact hspCS, by sreg, by sreg⟩)
  have hjCR := coreIoExec_jal_tgt 0 0xb40 .x1 (c0RelI64 0x874 0xb40) 2 0x874#32 0xb42#32
    cert_c0ChkRJ (by decide) (by decide) (by decide) cCRa imCS (hpcCR.trans (by decide)) hntCR hnpCR
      hldCS
  let cJCR := { setSReg cCRa .x1 0xb42#32 with pc := 0x874#32 }
  obtain ⟨trCR, cCR, imCR, hcmCR, hexCR, hpcCR', hntCR', hnpCR', hldCR, hagCR, h10CR, hspCR,
    h9CR⟩ :=
    c0_chk_1_lt_n_exec_tight cJCR imCS (c0Slot 8) 0xb42#32 r hrL (by decide) (by decide) hrdRCS
      (by decide) (by decide) rfl ((setSReg_trapped ..).trans hntCR)
      ((setSReg_pendingWb ..).trans hnpCR) hldCS
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h2CR)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h10CRa)
      ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
  have h9CR' : getSReg cCR .x9 = okS :=
    h9CR.trans <| (getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h9CRa
  have hagCRSlot : ∀ k : Nat, k ≤ 8 → k ≠ 7 →
      readWords imCR (c0Slot k) 8 = readWords imPZ (c0Slot k) 8 := by
    intro k hk hne
    have hkN := c0Slot_toNat hk
    apply List.ext_getElem (by simp [readWords_length])
    intro i hi _
    rw [readWords_length] at hi
    rw [readWords_getElem imCR _ 8 i hi (by lia), readWords_getElem imPZ _ 8 i hi (by lia)]
    have hidx : ((c0Slot k + w32 (4 * i)).extractLsb' 2 10).toNat = (c0Slot k).toNat / 4 + i := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add,
        Nat.shiftRight_eq_div_pow]
      lia
    rw [hagCR _ (by lia) (by lia), hagCS _ (by lia) (by lia)]
  have hrdZCR : readWords imCR (c0Slot 1) 8 = z := (hagCRSlot 1 (by decide) (by decide)).trans hrdZ
  obtain ⟨cAL, trAL, hcmAL, hblkAL, hpcAL, hntAL, hnpAL, h2AL, h9AL, h10AL, h11AL⟩ :=
    run_blk cert_c0AndLt hpcCR' hntCR' hnpCR' hldCR
      (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x9 = okRs ∧
        getSReg c .x10 = c0Slot 1 ∧ getSReg c .x11 = 0x0dd8#32)
      ⟨trivial, trivial, trivial, trivial, trivial⟩
      (ev_and h9CR' h10CR rfl <|
        ev_addi (v := c0Slot 1) (by sreg; exact hspCR) (by decide) <|
        ev_auipc (v := 0xb46#32) (by unfold stepC; dsimp only; rw [hpcCR']; decide) <|
        ev_addi (v := 0x0dd8#32) (by sreg) (by decide) <|
        ev_done ⟨by sreg; exact hspCR, by sreg, by sreg, by sreg⟩)
  have hjLt := coreIoExec_jal_tgt 0 0xb4e .x1 (c0RelI64 0x7f0 0xb4e) 2 0x7f0#32 0xb50#32
    cert_c0LtZJ (by decide) (by decide) (by decide) cAL imCR (hpcAL.trans (by decide)) hntAL hnpAL
      hldCR
  let cJLt := { setSReg cAL .x1 0xb50#32 with pc := 0x7f0#32 }
  obtain ⟨trLt, cLt, imLt, hcmLt, hexLt, hpcLt, hntLt, hnpLt, hldLt, hagLt, h10Lt, hfrLt⟩ :=
    c0_lt8_exec cJLt imCR (c0Slot 1) 0x0dd8#32 0xb50#32 z constNWords hzL (by decide)
      (by decide) (by decide) hrdZCR (by decide) (by decide) (c0_rodata_const_N hldCR)
      (by decide) (by decide) rfl ((setSReg_trapped ..).trans hntAL)
      ((setSReg_pendingWb ..).trans hnpAL) hldCR
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h2AL)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h10AL)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h11AL)
      ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
  rw [words32Nat_constN] at h10Lt
  have h2Lt : getSReg cLt .x2 = c0Sp :=
    (hfrLt .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans <|
      (getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h2AL
  have h9Lt : getSReg cLt .x9 = okRs :=
    (hfrLt .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans <|
      (getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h9AL
  have hrdZLt : readWords imLt (c0Slot 1) 8 = z :=
    (readWords_eq_of_agreeOutside hagLt (by decide) (by decide) (Or.inl (by decide))).trans hrdZCR
  let zMod := if words32Nat z < n256 then z else natToWords32 8 (words32Nat z - n256)
  have hbrZ := coreIoExec_branch_tgt 0 0xb50 1 .x10 .x0 18 2 0xb62#32 0xb52#32 cert_c0BrZ
    (by decide) (by decide) (by decide) cLt imLt hpcLt hntLt hnpLt hldLt
  obtain ⟨trZM, cZM, imZM, hcmZM, hexZM, hpcZM, hntZM, hnpZM, hldZM, hspZM, h9ZM, hagZM, hrdZM⟩ :
      ∃ trZM cZM imZM,
        commProj trZM = [] ∧
        CoreIoExec 0 trZM (fun c im => c = cLt ∧ im = imLt) (fun c im => c = cZM ∧ im = imZM) ∧
        cZM.pc = 0xb62#32 ∧ cZM.trapped = false ∧ cZM.pendingWb = none ∧ MegaImemLoaded 0 imZM ∧
        getSReg cZM .x2 = c0Sp ∧ getSReg cZM .x9 = okRs ∧
        imemAgreeOutside imLt imZM 952 960 ∧ readWords imZM (c0Slot 1) 8 = zMod := by
    by_cases hZlt : words32Nat z < n256
    · have hcT : branchCond 1 (getSReg cLt .x10) (getSReg cLt .x0) = true := by
        rw [h10Lt, ite_eq_left hZlt, gr_x0]
        rfl
      have hbr' : CoreIoExec 0 [(0xb50#32, .pure)] (fun c im => c = cLt ∧ im = imLt)
          (fun c im => c = { cLt with pc := 0xb62#32 } ∧ im = imLt ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcT] using hbrZ
      exact ⟨_, { cLt with pc := 0xb62#32 }, imLt, rfl,
        hbr'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩), rfl, hntLt, hnpLt, hldLt,
        (getSReg_with_pc ..).trans h2Lt, (getSReg_with_pc ..).trans h9Lt,
        fun _ _ => rfl, by dsimp only [zMod]; rw [ite_eq_left hZlt]; exact hrdZLt⟩
    · have hcF : branchCond 1 (getSReg cLt .x10) (getSReg cLt .x0) = false := by
        rw [h10Lt, ite_eq_right hZlt, gr_x0]
        rfl
      let cLt' := { cLt with pc := 0xb52#32 }
      have hbr' : CoreIoExec 0 [(0xb50#32, .pure)] (fun c im => c = cLt ∧ im = imLt)
          (fun c im => c = cLt' ∧ im = imLt ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcF, cLt'] using hbrZ
      have h2Lt' : getSReg cLt' .x2 = c0Sp := (getSReg_with_pc ..).trans h2Lt
      have h9Lt' : getSReg cLt' .x9 = okRs := (getSReg_with_pc ..).trans h9Lt
      obtain ⟨cSba, trSba, hcmSba, hblkSb, hpcSb, hntSb, hnpSb, h2Sb, h9Sb, h10Sb, h11Sb, h12Sb⟩ :=
        run_blk cert_c0SubZ (c := cLt') rfl hntLt hnpLt hldLt
          (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x9 = okRs ∧
            getSReg c .x10 = c0Slot 1 ∧ getSReg c .x11 = c0Slot 1 ∧ getSReg c .x12 = 0x0dd8#32)
          ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
          (ev_addi (v := c0Slot 1) h2Lt' (by decide) <|
            ev_addi (v := c0Slot 1) (by sreg; exact h2Lt') (by decide) <|
            ev_nop <|
            ev_auipc (v := 0xb58#32) (by unfold stepPc stepC; dsimp only [cLt']; decide) <|
            ev_addi (v := 0x0dd8#32) (by sreg) (by decide) <|
            ev_done ⟨by sreg; exact h2Lt', by sreg; exact h9Lt', by sreg, by sreg, by sreg⟩)
      have hjSb := coreIoExec_jal_tgt 0 0xb60 .x1 (c0RelI64 0x820 0xb60) 2 0x820#32 0xb62#32
        cert_c0SubZJ (by decide) (by decide) (by decide) cSba imLt (hpcSb.trans (by decide)) hntSb
          hnpSb hldLt
      let cJSb := { setSReg cSba .x1 0xb62#32 with pc := 0x820#32 }
      obtain ⟨trSb, cSb, imSb, hcmSb, hexSb, hpcSb', hntSb', hnpSb', hldSb, hagSb, hrdSb, _,
        hfrSb⟩ :=
        c0_sub8_exec cJSb imLt (c0Slot 1) (c0Slot 1) 0x0dd8#32 0xb62#32 z constNWords hzL
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hrdZLt
          (by decide) (by decide) (c0_rodata_const_N hldLt) (Or.inl rfl) (by decide) rfl
          ((setSReg_trapped ..).trans hntSb) ((setSReg_pendingWb ..).trans hnpSb) hldLt
          ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h10Sb)
          ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h11Sb)
          ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h12Sb)
          ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
      rw [words32Nat_constN] at hrdSb
      have hsubEq : (2 ^ 256 + words32Nat z - n256) % 2 ^ 256 = words32Nat z - n256 :=
        c0_nat_sub_mod_eq (words32Nat_lt_pow256 hzL) (by decide) hZlt
      refine ⟨_, cSb, imSb, ?_,
        (ct (ct (ct hbr' hblkSb) hjSb) hexSb).conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩),
        hpcSb', hntSb', hnpSb', hldSb,
        (hfrSb .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans <|
          (getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h2Sb,
        (hfrSb .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans <|
          (getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h9Sb,
        by have h1N : (c0Slot 1).toNat / 4 = 952 := by decide
           rw [h1N] at hagSb
           exact hagSb,
        by
          dsimp only [zMod]
          rw [ite_eq_right hZlt, ← hsubEq]
          exact hrdSb⟩
      simp only [commProj_append, hcmSba, hcmSb, commProj, BioIoOp.isComm,
        Bool.false_eq_true, ↓reduceIte, List.nil_append]
  obtain ⟨cOk, trOk, hcmOk, hblkOk, hpcOk, hntOk, hnpOk, h13Ok, h2Ok⟩ :=
    run_blk cert_c0OkBasic hpcZM hntZM hnpZM hldZM (pops := [okBasic])
      (P := fun c => getSReg c .x13 = okBasic ∧ getSReg c .x2 = c0Sp)
      (pre_push <| pre_pop <| pre_push trivial)
      (ev_push (v := okRs) h9ZM <| ev_pop <| ev_push (v := okBasic) (by sreg) <|
        ev_done ⟨by sreg, by sreg; exact hspZM⟩)
  have hbr := coreIoExec_branch_tgt 0 0xb68 0 .x13 .x0 498 4 0xd5a#32 0xb6c#32 cert_c0BrBasic
    (by decide) (by decide) (by decide) cOk imZM (hpcOk.trans (by decide)) hntOk hnpOk hldZM
  let cEnd := { cOk with pc := if okBasic = 0#32 then 0xd5a#32 else 0xb6c#32 }
  have hbr' : CoreIoExec 0 [(0xb68#32, .pure)] (fun c im => c = cOk ∧ im = imZM)
      (fun c im => c = cEnd ∧ im = imZM ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 0 im) := by
    by_cases h0 : okBasic = 0#32
    · have hcT : branchCond 0 (getSReg cOk .x13) (getSReg cOk .x0) = true := by
        rw [h13Ok, h0, gr_x0]
        rfl
      simpa [hcT, h0, cEnd] using hbr
    · have hcF : branchCond 0 (getSReg cOk .x13) (getSReg cOk .x0) = false := by
        rw [h13Ok, gr_x0]
        simp only [branchCond, beq_eq_false_iff_ne]
        exact h0
      simpa [hcF, h0, cEnd] using hbr
  have hexAll :=
    ct ((ct (ct (ct (ct (ct (ct (ct (ct (ct (ct (ct (ct (ct (ct (ct hblkSw hjPR) hexPR) hblkPZ)
      hjPZ)
      hexPZ) hblkE2) hjCS) hexCS) hblkCR) hjCR) hexCR) hblkAL) hjLt) hexLt) hexZM).trans
      hblkOk) hbr'
  refine ⟨_, cEnd, imZM, ?_, hexAll, rfl, hntOk, hnpOk, hldZM,
    (getSReg_with_pc ..).trans h2Ok,
    (readWords_eq_of_agreeOutside hagZM (by decide) (by decide) (Or.inl (by decide))).trans
      ((readWords_eq_of_agreeOutside hagLt (by decide) (by decide) (Or.inl (by decide))).trans
        ((hagCRSlot 0 (by decide) (by decide)).trans hrdSPZ)),
    hrdZM,
    (readWords_eq_of_agreeOutside hagZM (by decide) (by decide) (Or.inr (by decide))).trans
      ((readWords_eq_of_agreeOutside hagLt (by decide) (by decide) (Or.inr (by decide))).trans
        ((hagCRSlot 8 (by decide) (by decide)).trans hrdRPZ))⟩
  simp only [commProj_append, hcmSw, hcmPR, hcmPZa, hcmPZ, hcmE2, hcmCS, hcmCRa, hcmCR, hcmAL,
    hcmLt, hcmZM, hcmOk, commProj, BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte,
    List.nil_append, List.append_nil, List.cons_append, List.append_assoc, okRs, okS, okR]

/-! ## 5. Complete Post-Clock Core 0 Driver (`0xb28..0xd7e`) -/

private theorem c0BcOncurve_indep {s1 s2 : C0Slots}
    (h0 : s1 ⟨0, by decide⟩ = s2 ⟨0, by decide⟩)
    (h1 : s1 ⟨1, by decide⟩ = s2 ⟨1, by decide⟩)
    (h2 : s1 ⟨2, by decide⟩ = s2 ⟨2, by decide⟩) :
    (c0BcProgSpec c0BcOncurve s1).1 = (c0BcProgSpec c0BcOncurve s2).1 ∧
    (c0BcProgSpec c0BcOncurve s1).2 ⟨3, by decide⟩ = (c0BcProgSpec c0BcOncurve s2).2 ⟨3,
      by decide⟩ ∧
    (c0BcProgSpec c0BcOncurve s1).2 ⟨4, by decide⟩ = (c0BcProgSpec c0BcOncurve s2).2 ⟨4,
      by decide⟩ := by
  have h := c0BcProgSpec_agree_mask (prog := c0BcOncurve) (s1 := s1) (s2 := s2)
    (m := fun i => decide (i.val < 3)) (by decide) (fun i hi => by
      have hlt := of_decide_eq_true hi
      by_cases hi0 : i.val = 0
      · have : i = ⟨0, by decide⟩ := Fin.ext hi0; rw [this]; exact h0
      by_cases hi1 : i.val = 1
      · have : i = ⟨1, by decide⟩ := Fin.ext hi1; rw [this]; exact h1
      have hi2 : i.val = 2 := by lia
      have : i = ⟨2, by decide⟩ := Fin.ext hi2; rw [this]; exact h2)
  exact ⟨h.1, h.2 ⟨3, by decide⟩ (by decide), h.2 ⟨4, by decide⟩ (by decide)⟩

private theorem c0Phase0CSpec_indep (qxM qyM dP u1 u2 : L32) (s1 s2 : C0Slots) :
    c0Phase0CSpec qxM qyM dP u1 u2 s1 = c0Phase0CSpec qxM qyM dP u1 u2 s2 := by
  unfold c0Phase0CSpec
  have hdblu : ∀ a b : C0Slots,
      a ⟨0, by decide⟩ = b ⟨0, by decide⟩ → a ⟨1, by decide⟩ = b ⟨1, by decide⟩ →
      a ⟨2, by decide⟩ = b ⟨2, by decide⟩ →
      (c0BcProgSpec c0BcDblu a).1 = (c0BcProgSpec c0BcDblu b).1 ∧
      ∀ i : Fin 8, i.val ≠ 7 → (c0BcProgSpec c0BcDblu a).2 i = (c0BcProgSpec c0BcDblu b).2 i := by
    intro a b ha0 ha1 ha2
    have h := c0BcProgSpec_agree_mask (prog := c0BcDblu) (s1 := a) (s2 := b)
      (m := fun i => decide (i.val < 3)) (by decide) (fun i hi => by
        have hlt := of_decide_eq_true hi
        by_cases hi0 : i.val = 0
        · have : i = ⟨0, by decide⟩ := Fin.ext hi0; rw [this]; exact ha0
        by_cases hi1 : i.val = 1
        · have : i = ⟨1, by decide⟩ := Fin.ext hi1; rw [this]; exact ha1
        have hi2 : i.val = 2 := by lia
        have : i = ⟨2, by decide⟩ := Fin.ext hi2; rw [this]; exact ha2)
    have hmOut : ∀ i : Fin 8, i.val ≠ 7 →
      c0BcProgMask c0BcDblu (fun j => decide (j.val < 3)) i = true := by
      decide
    exact ⟨h.1, fun i hi => h.2 i (hmOut i hi)⟩
  have hzaddu : ∀ a b : C0Slots,
      (∀ i : Fin 8, i.val ≠ 7 → a i = b i) →
      (c0BcProgSpec c0BcZaddu a).1 = (c0BcProgSpec c0BcZaddu b).1 ∧
      ∀ i : Fin 8, (c0BcProgSpec c0BcZaddu a).2 i = (c0BcProgSpec c0BcZaddu b).2 i := by
    intro a b hab
    have h := c0BcProgSpec_agree_mask (prog := c0BcZaddu) (s1 := a) (s2 := b)
      (m := fun i => decide (i.val ≠ 7)) (by decide) (fun i hi => hab i (of_decide_eq_true hi))
    have hmOut : ∀ i : Fin 8, c0BcProgMask c0BcZaddu (fun j => decide (j.val ≠ 7)) i = true :=
      by decide
    exact ⟨h.1, fun i => h.2 i (hmOut i)⟩
  have hs0 : setC0Slot (setC0Slot (setC0Slot s1 ⟨0, by decide⟩ qxM) ⟨1, by decide⟩ qyM) ⟨2,
    by decide⟩ constRPWords ⟨0, by decide⟩ =
      setC0Slot (setC0Slot (setC0Slot s2 ⟨0, by decide⟩ qxM) ⟨1, by decide⟩ qyM) ⟨2,
        by decide⟩ constRPWords ⟨0, by decide⟩ ∧
      setC0Slot (setC0Slot (setC0Slot s1 ⟨0, by decide⟩ qxM) ⟨1, by decide⟩ qyM) ⟨2,
        by decide⟩ constRPWords ⟨1, by decide⟩ =
      setC0Slot (setC0Slot (setC0Slot s2 ⟨0, by decide⟩ qxM) ⟨1, by decide⟩ qyM) ⟨2,
        by decide⟩ constRPWords ⟨1, by decide⟩ ∧
      setC0Slot (setC0Slot (setC0Slot s1 ⟨0, by decide⟩ qxM) ⟨1, by decide⟩ qyM) ⟨2,
        by decide⟩ constRPWords ⟨2, by decide⟩ =
      setC0Slot (setC0Slot (setC0Slot s2 ⟨0, by decide⟩ qxM) ⟨1, by decide⟩ qyM) ⟨2,
        by decide⟩ constRPWords ⟨2, by decide⟩ :=
    ⟨rfl, rfl, rfl⟩
  have hD := hdblu _ _ hs0.1 hs0.2.1 hs0.2.2
  have hSD : ∀ i : Fin 8, i.val ≠ 7 →
      setC0Slot (c0BcProgSpec c0BcDblu (setC0Slot (setC0Slot (setC0Slot s1 ⟨0, by decide⟩ qxM) ⟨1,
        by decide⟩ qyM) ⟨2, by decide⟩ constRPWords)).2 ⟨2, by decide⟩
        ((c0BcProgSpec c0BcDblu (setC0Slot (setC0Slot (setC0Slot s1 ⟨0, by decide⟩ qxM) ⟨1,
          by decide⟩ qyM) ⟨2, by decide⟩ constRPWords)).2 ⟨6, by decide⟩) i =
      setC0Slot (c0BcProgSpec c0BcDblu (setC0Slot (setC0Slot (setC0Slot s2 ⟨0, by decide⟩ qxM) ⟨1,
        by decide⟩ qyM) ⟨2, by decide⟩ constRPWords)).2 ⟨2, by decide⟩
        ((c0BcProgSpec c0BcDblu (setC0Slot (setC0Slot (setC0Slot s2 ⟨0, by decide⟩ qxM) ⟨1,
          by decide⟩ qyM) ⟨2, by decide⟩ constRPWords)).2 ⟨6, by decide⟩) i := by
    intro i hi
    dsimp only [setC0Slot]
    by_cases h2 : i = ⟨2, by decide⟩
    · simp only [h2, ↓reduceIte]; exact hD.2 ⟨6, by decide⟩ (by decide)
    · simp only [h2, ↓reduceIte]
      exact hD.2 i hi
  have hZ0 := hzaddu _ _ hSD
  have hZ0eq : (c0BcProgSpec c0BcZaddu _).2 = (c0BcProgSpec c0BcZaddu _).2 := funext hZ0.2
  simp only [hD.1, hZ0.1, hZ0eq]

private theorem c0P1LoopSpec_valid (cmds : List C0P1Cmd) (hcmds : ∀ c ∈ cmds, c.valid)
    (x1 y1 z1 : L32) (isInf : Bool)
    (hxL : x1.length = 8) (hxLt : words32Nat x1 < p256)
    (hyL : y1.length = 8) (hyLt : words32Nat y1 < p256)
    (hzL : z1.length = 8) (hzLt : words32Nat z1 < p256) :
    let res := c0P1LoopSpec x1 y1 z1 isInf cmds
    res.2.1.length = 8 ∧ words32Nat res.2.1 < p256 ∧
    res.2.2.1.length = 8 ∧ words32Nat res.2.2.1 < p256 ∧
    res.2.2.2.1.length = 8 ∧ words32Nat res.2.2.2.1 < p256 := by
  induction cmds generalizing x1 y1 z1 isInf with
  | nil => exact ⟨hxL, hxLt, hyL, hyLt, hzL, hzLt⟩
  | cons cmd rest ih =>
    have hc := hcmds cmd (List.Mem.head ..)
    have hr := fun c h => hcmds c (List.Mem.tail _ h)
    cases cmd with
    | load _ nx ny nz =>
      obtain ⟨_, _, hnxL, hnxLt, hnyL, hnyLt, hnzL, hnzLt⟩ := hc
      exact ih hr nx ny nz false hnxL hnxLt hnyL hnyLt hnzL hnzLt
    | dbl d =>
      have hx' := c0d_natToWords_lt (fpSub_lt (words32Nat (natToWords32 8
        (montMul (words32Nat (natToWords32 8 ((3 * montMul (words32Nat d.dFull)
          (words32Nat (natToWords32 8 (fpAdd (words32Nat x1) (words32Nat (natToWords32 8
            (montMul (words32Nat z1) (words32Nat z1)))))))) % p256)))
          (words32Nat (natToWords32 8 ((3 * montMul (words32Nat d.dFull)
          (words32Nat (natToWords32 8 (fpAdd (words32Nat x1) (words32Nat (natToWords32 8
            (montMul (words32Nat z1) (words32Nat z1)))))))) % p256)))))) (words32Nat d.d2))
      have hy' := c0d_natToWords_lt (fpSub_lt (montMul (words32Nat d.dxFull)
        (words32Nat (natToWords32 8 ((3 * montMul (words32Nat d.dFull)
          (words32Nat (natToWords32 8 (fpAdd (words32Nat x1) (words32Nat (natToWords32 8
            (montMul (words32Nat z1) (words32Nat z1)))))))) % p256)))) (words32Nat d.y0h))
      exact ih hr _ _ d.z3 isInf hx'.1 hx'.2 hy'.1 hy'.2
        hc.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2
    | madd _ m =>
      obtain ⟨_, _, hm⟩ := hc
      have hM : ((c0MaddBodySpec x1 y1 z1 isInf m).2.1.length = 8 ∧
          words32Nat (c0MaddBodySpec x1 y1 z1 isInf m).2.1 < p256) ∧
          ((c0MaddBodySpec x1 y1 z1 isInf m).2.2.1.length = 8 ∧
          words32Nat (c0MaddBodySpec x1 y1 z1 isInf m).2.2.1 < p256) ∧
          ((c0MaddBodySpec x1 y1 z1 isInf m).2.2.2.1.length = 8 ∧
          words32Nat (c0MaddBodySpec x1 y1 z1 isInf m).2.2.2.1 < p256) := by
        dsimp only [c0MaddBodySpec]
        by_cases hH : words32Nat (natToWords32 8 (fpSub (words32Nat (natToWords32 8
            (montMul (words32Nat m.x2Full) (words32Nat (natToWords32 8
              (montMul (words32Nat z1) (words32Nat z1))))))) (words32Nat x1))) = 0
        · rw [ite_eq_left hH]
          by_cases hR : words32Nat m.rW = 0
          · rw [ite_eq_left hR]
            dsimp only [c0DblBodySpec]
            exact ⟨c0d_natToWords_lt (fpSub_lt ..), c0d_natToWords_lt (fpSub_lt ..),
              ⟨hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩
          · rw [ite_eq_right hR]
            exact ⟨⟨hxL, hxLt⟩, ⟨hyL, hyLt⟩, ⟨hzL, hzLt⟩⟩
        · rw [ite_eq_right hH]
          exact ⟨c0d_natToWords_lt (fpSub_lt ..), c0d_natToWords_lt (fpSub_lt ..),
            ⟨hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1⟩⟩
      exact ih hr _ _ _ _ hM.1.1 hM.1.2 hM.2.1.1 hM.2.1.2 hM.2.2.1 hM.2.2.2

private theorem c0_epi_d5a_comm :
    commProj ((0xd5a#32, .pure) :: (0xd5c#32, .pure) ::
       [(0xd62#32, .pure), (0xd64#32, .evWait 0x8#32),
        (0xd66#32, .pure), (0xd68#32, .evWait 0x10#32),
        (0xd6a#32, .pure), (0xd6e#32, .evWait 0x20#32),
        (0xd70#32, .readClk), (0xd72#32, .pure), (0xd76#32, .pure),
        (0xd78#32, .fifoPush 2 0#32), (0xd7a#32, .fifoPushAny 3),
        (0xd7c#32, .pure), (0xd7e#32, .halt)]) = c0EpiComm 0#32 := rfl

/-- Complete post-clock Core 0 execution (`0xb28..0xd7e`) for ANY start timestamp `tStart` in `x5`.
Its communication projection `commProj tr` is completely independent of `tStart` and satisfies
`d.s.map (.fifoPop 0) ++ commProj tr = (c0MainSpec d).1`, with ZERO stack precondition! -/
theorem c0_from_b28_exec (c0 : CSt) (im0 : Imem) (d : C0RunData) (hv : d.valid)
    (hrdS : readWords im0 (c0Slot 0) 8 = d.s)
    (hOkR : d.okBasic ≠ 0#32 → 1 ≤ words32Nat d.r ∧ words32Nat d.r < n256)
    (hpc : c0.pc = 0xb28#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) :
    ∃ tr,
      d.s.map (.fifoPop 0) ++ commProj tr = (c0MainSpec d).1 ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c.trapped = true ∧ c.pc = megaHaltPc 0 ∧ MegaImemLoaded 0 im) := by
  obtain ⟨tr0a, c0a, im0a, hcm0a, hex0a, hpc0a, hnt0a, hnp0a, hld0a, hsp0a, hrdS0a, hrdZ0a,
    hrdR0a⟩ :=
    c0_stage0a_from_b28_exec c0 im0 d.s d.r d.z d.okBasic hv.1 hv.2.1 hv.2.2.1 hrdS hpc hnt hnp hld
      hsp
  by_cases hB0 : d.okBasic = 0#32
  · have hpc0a' : c0a.pc = 0xd5a#32 := by rw [hpc0a, ite_eq_left hB0]
    have hEpi := c0_epilogue_at_d5a_exec c0a im0a hpc0a' hnt0a hnp0a hld0a hsp0a
    refine ⟨_, ?_, (hex0a.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans hEpi⟩
    unfold c0MainSpec
    rw [ite_eq_left hB0]
    simp only [commProj_append, hcm0a, c0_epi_d5a_comm, List.append_assoc]
  · have hpc0a' : c0a.pc = 0xb6c#32 := by rw [hpc0a, ite_eq_right hB0]
    let zMod := if words32Nat d.z < n256 then d.z else natToWords32 8 (words32Nat d.z - n256)
    have hzModL : zMod.length = 8 := by
      dsimp only [zMod]
      by_cases h : words32Nat d.z < n256
      · rw [ite_eq_left h]
        exact hv.2.2.1
      · rw [ite_eq_right h]
        exact natToWords32_length ..
    obtain ⟨qxM, hqxM⟩ : ∃ x, x = natToWords32 8
      (montMul (words32Nat d.qx) (words32Nat constR2PWords)) := ⟨_, rfl⟩
    obtain ⟨qyM, hqyM⟩ : ∃ x, x = natToWords32 8
      (montMul (words32Nat d.qy) (words32Nat constR2PWords)) := ⟨_, rfl⟩
    obtain ⟨rOnA, hrOnA⟩ : ∃ x, x = c0BcProgSpec c0BcOncurve (c0Phase0BSlots im0a qxM qyM) :=
      ⟨_, rfl⟩
    obtain ⟨tr0b, c0b, im0b, hcm0b, hex0b, hpc0b, hnt0b, hnp0b, hld0b, hsp0b, hrdR0b,
      hsOnV, hsOnM, hqxOn, hqyOn⟩ :=
      c0_phase0b_exec c0a im0a d.s d.r zMod d.qx d.qy qxM qyM rOnA hv.1 hv.2.1 hzModL
        hv.2.2.2.2.1 hv.2.2.2.2.2.1 hv.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.1 hqxM hqyM hrOnA
        hrdS0a hrdZ0a hrdR0a hpc0a' hnt0a hnp0a hld0a hsp0a
    obtain ⟨rOnB, hrOnB⟩ : ∃ x, x = c0BcProgSpec c0BcOncurve (c0OnBSlots qxM qyM) := ⟨_, rfl⟩
    have hOnInd : rOnA.1 = rOnB.1 ∧ rOnA.2 ⟨3, by decide⟩ = rOnB.2 ⟨3, by decide⟩ ∧
        rOnA.2 ⟨4, by decide⟩ = rOnB.2 ⟨4, by decide⟩ := by
      rw [hrOnA, hrOnB]
      exact c0BcOncurve_indep (s1 := c0Phase0BSlots im0a qxM qyM) (s2 :=
        c0OnBSlots qxM qyM) rfl rfl rfl
    let okCurve : W32 := if rOnA.2 ⟨3, by decide⟩ = rOnA.2 ⟨4, by decide⟩ then 1#32 else 0#32
    have hOkEq : okCurve = (if rOnB.2 ⟨3, by decide⟩ = rOnB.2 ⟨4, by decide⟩ then 1#32 else 0#32) :=
      by
      dsimp only [okCurve]
      rw [hOnInd.2.1, hOnInd.2.2]
    by_cases hC0 : okCurve = 0#32
    · have hpc0b' : c0b.pc = 0xd5a#32 := by rw [hpc0b, ite_eq_left hC0]
      have hEpi := c0_epilogue_at_d5a_exec c0b im0b hpc0b' hnt0b hnp0b hld0b hsp0b
      refine ⟨_, ?_, ((hex0a.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
        (hex0b.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hEpi⟩
      rw [c0MainSpec_eq_ok d hB0 qxM qyM rOnB hqxM hqyM hrOnB]
      unfold c0MainSpecOk
      dsimp only
      rw [ite_eq_left (hOkEq ▸ hC0)]
      rw [commProj_append, commProj_append, hcm0a, hcm0b, ite_eq_left hC0, hOnInd.1,
        hOnInd.2.1, hOnInd.2.2, c0_epi_d5a_comm]
      simp only [List.append_assoc, zMod]
    · have hpc0b' : c0b.pc = 0xbba#32 := by rw [hpc0b, ite_eq_right hC0]
      obtain ⟨tr0c, c0c, im0c, hcm0c, hex0c, hpc0c, hnt0c, hnp0c, hld0c, hsp0c,
        hrdU1, hrdU2, hrdX3Q, hx3QL, hx3QLt, hinf0c, hpr0c⟩ :=
        c0_phase0c_exec c0b im0b rOnA.2 qxM qyM d.dP d.u1 d.u2
          hsOnV hsOnM hqxOn hqyOn hv.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.2.1
          hv.2.2.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.2.2.2.2.1 hpc0b' hnt0b hnp0b hld0b hsp0b
      have h0cInd := c0Phase0CSpec_indep qxM qyM d.dP d.u1 d.u2 rOnA.2 rOnB.2
      obtain ⟨trP1, cP1, imP1, hcmP1, hexP1, hpcP1, hntP1, hnpP1, hldP1, hspP1,
        hrdXP1, hrdYP1, hrdZP1, hinfP1, hprP1⟩ :=
        c0_p1_loop_exec d.cmds hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2 c0c im0c d.u1 d.u2
          (c0Phase0CSpec qxM qyM d.dP d.u1 d.u2 rOnA.2).2.2.2.2.2.2.1 true
          hv.2.2.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.2.2.2.1
          hv.2.2.2.2.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hx3QL hx3QLt hrdU1 hrdU2 hrdX3Q hinf0c hpc0c hnt0c hnp0c hld0c hsp0c
      have hrdRP1 : readWords imP1 (c0Slot 8) 8 = d.r := by
        refine (List.ext_getElem (by simp [readWords_length]) fun i hi _ => ?_).trans hrdR0b
        rw [readWords_length] at hi
        rw [readWords_getElem imP1 _ 8 i hi (by decide),
          readWords_getElem im0b _ 8 i hi (by decide)]
        have hidx : ((c0Slot 8 + w32 (4 * i)).extractLsb' 2 10).toNat = 1008 + i := by
          have h8N : (c0Slot 8).toNat = 4032 := by decide
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add,
            Nat.shiftRight_eq_div_pow]
          lia
        rw [hprP1 _ (Or.inl (by lia)), hpr0c _ (by lia)]
      let rP1 := c0P1LoopSpec d.u1 d.u2
        (c0Phase0CSpec qxM qyM d.dP d.u1 d.u2 rOnA.2).2.2.2.2.2.2.1 true d.cmds
      have hP1Val := c0P1LoopSpec_valid d.cmds hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2 d.u1 d.u2
        (c0Phase0CSpec qxM qyM d.dP d.u1 d.u2 rOnA.2).2.2.2.2.2.2.1 true
        hv.2.2.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.2.2.2.1
        hv.2.2.2.2.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hx3QL hx3QLt
      obtain ⟨trP2, hcmP2, hexP2⟩ :=
        c0_phase2_exec cP1 imP1 d.r rP1.2.1 rP1.2.2.2.1 rP1.2.2.2.2 hv.2.1 (hOkR hB0).2
          hP1Val.1 hP1Val.2.2.2.2.1 hP1Val.2.2.2.2.2 hrdXP1 hrdZP1 hrdRP1 hinfP1 hpcP1 hntP1 hnpP1
            hldP1 hspP1
      have hP1Cast : CoreIoExec 0 trP1 (fun c im => c = c0c ∧ im = im0c)
          (fun c im => c = cP1 ∧ im = imP1) :=
        hexP1.conseq (fun c im h => ⟨⟨getSReg c0c .x13, by
          rw [h.1]
          cases c0c with
          | mk pc regs gm em tr wb =>
            cases regs
            rfl⟩, h.2⟩)
          (fun _ _ h => ⟨h.1, h.2.1⟩)
      refine ⟨_, ?_,
        ((((hex0a.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
          (hex0b.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hex0c.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          hP1Cast).trans hexP2⟩
      rw [c0MainSpec_eq_ok d hB0 qxM qyM rOnB hqxM hqyM hrOnB]
      unfold c0MainSpecOk
      dsimp only
      rw [ite_eq_right (hOkEq ▸ hC0)]
      rw [commProj_append, commProj_append, commProj_append, commProj_append,
        hcm0a, hcm0b, ite_eq_right hC0, hOnInd.1, hOnInd.2.1, hOnInd.2.2,
        hcm0c, hcmP1, hcmP2]
      dsimp only [rP1]
      rw [h0cInd]
      simp only [List.append_nil, List.append_assoc, zMod]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
