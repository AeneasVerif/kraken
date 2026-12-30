/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.CommonSubrs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.SharedFieldSubrs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.SharedMulSlaveRun
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core1Halve

/-!
# Core 1 Subroutines, Phase-0/2 Helper Loop, & `c1_dbl_body` (`P256.Verify4Bio.Core1Subrs`)

Exact `CoreIoExec 1` specifications for Core 1's subroutines in `p256_verify_mega_c1.S`:
1. `c1_wait_c0` (`0x438`), `c1_ack_c0` (`0x444`), `c1_pop8_x19` (`0x44c`), `c1_pop8_x16` (`0x470`),
   `c1_push8_x16` (`0x494`), `c1_copy8` (`0x4b8`), `c1_get_x_ptr` (`0x4c8`).
2. `c1_helper_lp` (`0x4f0`): Pair-A slave dispatcher for Phase 0 & Phase 2.
3. `c1_dbl_body` (`0x7a4`): 4-wave Pair-A slave Jacobian doubling.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_length readWords_getElem imemAgreeOutside imemAgreeOutside_writeWord
   readWords_eq_of_agreeOutside)
open Kraken.RISCV

@[expose] public section

/-! ## 1. Core 1 Frame Constants, Compact Step Kit, & Basic Subroutines -/

def c1Sp : W32 := 0x0dc0#32

def c1Slot (k : Nat) : W32 := w32 (0x0dc0 + 32 * k)

theorem c1Slot_toNat {k : Nat} (hk : k ≤ 16) : (c1Slot k).toNat = 0x0dc0 + 32 * k := by
  unfold c1Slot
  simp only [BitVec.toNat_ofNat]
  lia

theorem c1Sp_add_slot {k : Nat} (hk : k ≤ 16) : c1Sp + w32 (32 * k) = c1Slot k := by
  apply BitVec.eq_of_toNat_eq
  rw [c1Slot_toNat hk]
  unfold c1Sp
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

theorem c1Slot_agree_ne {im0 im1 : Imem} {d k : Nat} (hd : d ≤ 16) (hk : k ≤ 16) (hne : k ≠ d)
    (hag : imemAgreeOutside im0 im1 ((c1Slot d).toNat / 4) ((c1Slot d).toNat / 4 + 8)) :
    readWords im1 (c1Slot k) 8 = readWords im0 (c1Slot k) 8 := by
  have hdN := c1Slot_toNat hd
  have hkN := c1Slot_toNat hk
  exact readWords_eq_of_agreeOutside hag (by lia) (by lia) (by lia)

theorem c1Slot_agree_below {im0 im1 : Imem} {k : Nat} (hk : k ≤ 16)
    (hag : imemAgreeOutside im0 im1 ((c1Sp.toNat - 64) / 4) (c1Sp.toNat / 4)) :
    readWords im1 (c1Slot k) 8 = readWords im0 (c1Slot k) 8 := by
  have hkN := c1Slot_toNat hk; have hspN : c1Sp.toNat = 0x0dc0 := by decide
  exact readWords_eq_of_agreeOutside hag (by lia) (by lia) (by lia)

private theorem c1_setSReg_with_pc (c : CSt) (r : Reg) (v npc : W32) :
    { setSReg c r v with pc := npc } = setSReg { c with pc := npc } r v := by
  cases r <;> rfl

theorem c1_setSReg_x13_self (c : CSt) : setSReg c .x13 (getSReg c .x13) = c := by
  cases c
  rfl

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
private theorem gr_ne_last {c : CSt} {r1 r2 : Reg} {v v' : W32} {sz : Nat}
    (hne : r1 ≠ r2) (h : getSReg c r1 = v') : getSReg (stepC c r2 v sz) r1 = v' := by
  unfold stepC
  rw [getSReg_with_pc, getSReg_setSReg_ne c (Ne.symm hne) v, h]
private theorem gr_pc (c : CSt) (r : Reg) (sz : Nat) : getSReg (stepPc c sz) r = getSReg c r := by
  unfold stepPc
  exact getSReg_with_pc c _ r
private theorem pc_stepC (c : CSt) (rd : Reg) (v : W32) (sz : Nat) :
    (stepC c rd v sz).pc = c.pc + w32 sz := by
      unfold stepC
      rfl
private theorem pc_stepPc (c : CSt) (sz : Nat) : (stepPc c sz).pc = c.pc + w32 sz := by
  unfold stepPc
  rfl
private theorem eval_cons {pc sz op rest c c1 im im1 pops pops1 io cF imF popsF trF}
    (he : execMegaMini op sz c im pops = (c1, im1, pops1, io))
    (h : evalMegaBlock rest c1 im1 pops1 = (cF, imF, popsF, trF)) :
    evalMegaBlock ((pc, op, sz) :: rest) c im pops = (cF, imF, popsF, (w32 pc, io) :: trF) := by
  unfold evalMegaBlock
  rw [he]
  dsimp only
  rw [h]
private abbrev EvBlk (ops : List (Nat × MegaMiniOp × Nat)) (c : CSt) (im : Imem) (pops : L32)
    (cm : List BioIoOp) (P : CSt → Prop) : Prop :=
  ∃ cF trF, evalMegaBlock ops c im pops = (cF, im, [], trF) ∧ commProj trF = cm ∧ P cF
private theorem ev_done {c : CSt} {im : Imem} {P : CSt → Prop} (hp : P c) :
    EvBlk [] c im [] [] P := ⟨c, [], rfl, rfl, hp⟩
private theorem ev_nop {pc sz rest c im pops cm P}
    (hr : EvBlk rest (stepPc c sz) im pops cm P) :
    EvBlk ((pc, .nop, sz) :: rest) c im pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  unfold stepPc at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_bin {pc sz bop rd rs1 rs2 rest c im pops cm P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2)
    (hv : evalMegaBinOp bop v1 v2 = v := by rfl)
    (hr : EvBlk rest (stepC c rd v sz) im pops cm P) :
    EvBlk ((pc, .bin bop rd rs1 rs2, sz) :: rest) c im pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst h1 h2 hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_imm {pc sz iop rd rs1 imm rest c im pops cm P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : evalMegaImmOp c.pc iop v1 imm = v := by rfl)
    (hr : EvBlk rest (stepC c rd v sz) im pops cm P) :
    EvBlk ((pc, .imm iop rd rs1 imm, sz) :: rest) c im pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst h1 hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_addi {pc sz rd rs1 imm rest c im pops cm P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 + imm.toBitVec.setWidth 32 = v := by rfl)
    (hr : EvBlk rest (stepC c rd v sz) im pops cm P) :
    EvBlk ((pc, .imm .addi rd rs1 imm, sz) :: rest) c im pops cm P := ev_imm h1 hv hr
private theorem ev_lw {pc sz rd base ofs ofs32 rest c im pops cm P bv v}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hv : im.readWord ((bv + ofs32).extractLsb' 2 10) = v)
    (hr : EvBlk rest (stepC c rd v sz) im pops cm P) :
    EvBlk ((pc, .lw rd base ofs, sz) :: rest) c im pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst hb hofs hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_pop {pc sz rd fid rest c im v pops cm P}
    (hr : EvBlk rest (stepC c rd v sz) im pops cm P) :
    EvBlk ((pc, .fifoPop rd fid, sz) :: rest) c im (v :: pops) (.fifoPop fid v :: cm) P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, by rw [← hcm]; rfl, hp⟩
private theorem run_blk {n pc ops c im pops cm P}
    (hcert : decodeMegaBlock 1 pc n = some ops) (hpc : c.pc = w32 pc)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hld : MegaImemLoaded 1 im)
    (hpre : MegaBlockPre 1 ops c im pops) (hev : EvBlk ops c im pops cm P) :
    ∃ cF trF, commProj trF = cm ∧
      CoreIoExec 1 trF (fun c' im' => c' = c ∧ im' = im)
        (fun c' im' => c' = cF ∧ im' = im ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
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
private theorem ct13 {tr1 tr2 P Q'} {cM : CSt} {imM : Imem} {R : CSt → Imem → Prop}
    (h1 : CoreIoExec 1 tr1 P (fun c im => c = cM ∧ im = imM ∧ R c im))
    (h2 : CoreIoExec 1 tr2 (fun c im => (∃ v, c = setSReg cM .x13 v) ∧ im = imM) Q') :
    CoreIoExec 1 (tr1 ++ tr2) P Q' :=
  h1.trans (h2.conseq (fun _ _ h => ⟨⟨_, h.1.trans (c1_setSReg_x13_self _).symm⟩, h.2.1⟩)
    (fun _ _ h => h))

local macro "sreg" : tactic =>
  `(tactic| repeat first
    | exact gr_x0 _
    | apply (gr_pc _ _ _).trans
    | apply (gr_ne _ rfl _ _).trans
    | (apply gr_ne_last; focus assumption)
    | exact gr_same _ rfl _ _
    | assumption
    | rfl)

theorem c1_wait_c0_exec (c0 : CSt) (im0 : Imem) (ra : W32)
    (hpc : c0.pc = 0x438#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) :
    ∃ tr c1,
      commProj tr = [.evWait 0x40#32, .evClr 0x40#24] ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => (∃ v, c = setSReg c1 .x13 v) ∧ im = im0) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      ∀ reg, reg ≠ .x27 → reg ≠ .x13 → getSReg c1 reg = getSReg c0 reg := by
  obtain ⟨c1, hex, hrest⟩ :=
    generic_waitEv_exec 1 0x438 0x40 0x40#24 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      c0 im0 ra hpc hnt hnp hld hra hraEv
  exact ⟨_, c1, rfl, hex, hrest⟩

theorem c1_ack_c0_exec (c0 : CSt) (im0 : Imem) (ra : W32)
    (hpc : c0.pc = 0x444#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) :
    ∃ tr c1,
      commProj tr = [.evSet 0x80#24] ∧
      CoreIoExec 1 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      ∀ reg, reg ≠ .x13 → getSReg c1 reg = getSReg c0 reg := by
  obtain ⟨c1, hex, hrest⟩ :=
    generic_ackEv_exec 1 0x444 0x80 0x80#24 (by decide) (by decide) (by decide) (by decide)
      c0 im0 ra hpc hnt hnp hld hra hraEv
  exact ⟨_, c1, rfl, hex, hrest⟩

theorem c1_pop8_x19_exec (c0 : CSt) (im0 : Imem) (dstPtr ra : W32) (ws : L32)
    (hwsLen : ws.length = 8) (hpc : c0.pc = 0x44c#32)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 1 im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) (h10 : getSReg c0 .x10 = dstPtr)
    (hdLo : megaImageBytes 1 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000) :
    ∃ tr c1 im1,
      commProj tr = ws.map (.fifoPop 3) ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = ws ∧
      ∀ reg, getSReg c1 reg = getSReg c0 reg :=
  generic_pop8_unrolled_exec 1 0x44c 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) c0 im0 dstPtr ra ws hwsLen hpc hnt hnp hld hra hraEv h10 hdLo hd4 hdHi

theorem c1_pop8_x16_exec (c0 : CSt) (im0 : Imem) (dstPtr ra : W32) (ws : L32)
    (hwsLen : ws.length = 8) (hpc : c0.pc = 0x470#32)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 1 im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) (h10 : getSReg c0 .x10 = dstPtr)
    (hdLo : megaImageBytes 1 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000) :
    ∃ tr c1 im1,
      commProj tr = ws.map (.fifoPop 0) ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = ws ∧
      ∀ reg, getSReg c1 reg = getSReg c0 reg :=
  generic_pop8_unrolled_exec 1 0x470 0 (by decide) (by decide) (by decide)
    (by decide) (by decide) c0 im0 dstPtr ra ws hwsLen hpc hnt hnp hld hra hraEv h10 hdLo hd4 hdHi

theorem c1_push8_x16_exec (c0 : CSt) (im0 : Imem) (srcPtr ra : W32) (ws : L32)
    (hwsLen : ws.length = 8) (hpc : c0.pc = 0x494#32)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 1 im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) (h10 : getSReg c0 .x10 = srcPtr)
    (hs4 : srcPtr.toNat % 4 = 0) (hsHi : srcPtr.toNat + 32 ≤ 0x1000)
    (hsRead : readWords im0 srcPtr 8 = ws) :
    ∃ tr c1,
      commProj tr = ws.map (.fifoPush 0) ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      ∀ reg, reg ≠ .x13 → getSReg c1 reg = getSReg c0 reg :=
  generic_push8_unrolled_exec 1 0x494 0 (by decide) (by decide) (by decide)
    (by decide) (by decide) c0 im0 srcPtr ra ws hwsLen hpc hnt hnp hld hra hraEv h10 hs4 hsHi hsRead

theorem c1_copy8_exec (c0 : CSt) (im0 : Imem) (dstPtr srcPtr ra : W32) (ws : L32)
    (hwsLen : ws.length = 8) (hpc : c0.pc = 0x4b8#32)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 1 im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = dstPtr) (h11 : getSReg c0 .x11 = srcPtr)
    (hs4 : srcPtr.toNat % 4 = 0) (hsHi : srcPtr.toNat + 32 ≤ 0x1000)
    (hsRead : readWords im0 srcPtr 8 = ws)
    (hdLo : megaImageBytes 1 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (hdisj : dstPtr = srcPtr ∨ dstPtr.toNat + 32 ≤ srcPtr.toNat ∨
      srcPtr.toNat + 32 ≤ dstPtr.toNat) :
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = ws ∧
      ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 →
        getSReg c1 reg = getSReg c0 reg := by
  obtain ⟨c1, im1, hex, hrest⟩ :=
    generic_copy8_exec 1 0x4b8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      c0 im0 dstPtr srcPtr ra ws hwsLen hpc hnt hnp hld hra hraEv h10 h11
      hs4 hsHi hsRead hdLo hd4 hdHi hdisj
  exact ⟨_, c1, im1, by rw [commProj_append, commProj_cons_ite, commProj_copyWLoopTr]; rfl, hex,
    hrest⟩

private noncomputable def c1GetXPreOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x4c8, .imm .srli .x13 .x11 2, 4), (0x4cc, .imm .andi .x13 .x13 31, 2),
   (0x4ce, .imm .addi .x14 .x0 16, 2)]
private noncomputable def c1GetXQOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x4d4, .imm .addi .x13 .x13 (-16), 2), (0x4d6, .imm .slli .x13 .x13 5, 2),
   (0x4d8, .imm .addi .x11 .x2 160, 2), (0x4da, .bin .add .x11 .x11 .x13, 2)]
private noncomputable def c1GetXGOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x4de, .imm .slli .x13 .x13 5, 2), (0x4e0, .nop, 2),
   (0x4e2, .imm .auipc .x11 .x0 0, 4), (0x4e6, .imm .addi .x11 .x11 994, 4),
   (0x4ea, .bin .add .x11 .x11 .x13, 2)]

theorem c1_get_x_ptr_exec (c0 : CSt) (im0 : Imem) (cmd ra : W32)
    (hidx : ((cmd.ushiftRight 2) &&& 31#32).toNat < 20)
    (hpc : c0.pc = 0x4c8#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (h11 : getSReg c0 .x11 = cmd) :
    let idx := ((cmd.ushiftRight 2) &&& 31#32).toNat
    let ptr := if idx < 16 then w32 (0x08c4 + 32 * idx) else c1Slot (5 + (idx - 16))
    ∃ tr c1,
      commProj tr = [] ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x11 = ptr ∧ getSReg c1 .x2 = c1Sp ∧
      ∀ reg, reg ≠ .x11 → reg ≠ .x13 → reg ≠ .x14 → getSReg c1 reg = getSReg c0 reg := by
  dsimp only
  let idxW : W32 := (cmd.ushiftRight 2) &&& 31#32
  obtain ⟨c0', tr0, hcm0, hblk0, hpc0, htr0, hnp0, h13_0, h14_0, hfr0⟩ :=
    run_blk (n := 3) (pc := 0x4c8) (ops := c1GetXPreOps)
      (P := fun c => getSReg c .x13 = idxW ∧ getSReg c .x14 = 16#32 ∧
        ∀ r, r ≠ .x13 → r ≠ .x14 → getSReg c r = getSReg c0 r)
      (by decide) hpc hnt hnp hld ⟨trivial, trivial, trivial, trivial⟩
      (ev_imm (v := cmd.ushiftRight 2) h11 (by change cmd.ushiftRight _ = _; rw [i64n 2 2]) <|
       ev_imm (v := idxW) (by sreg) (by change _ &&& _ = _; rw [i64w 31 31#32]) <|
       ev_addi (v := 16#32) (by sreg) (by decide) <|
       ev_done ⟨by sreg, by sreg, fun r h13n h14n => by sreg⟩)
  have hbr := coreIoExec_branch_tgt 1 0x4d0 2 .x13 .x14 14 4 0x4de#32 0x4d4#32 (by decide)
    (by decide) (by decide) (by decide) c0' im0 (hpc0.trans (by decide)) htr0 hnp0 hld
  have hbrCond : branchCond 2 idxW 16#32 = decide (idxW.toNat < 16) := by
    have hlt20 : idxW.toNat < 20 := hidx
    rw [show idxW = w32 idxW.toNat from BitVec.eq_of_toNat_eq (by simp)]
    generalize idxW.toNat = k at hlt20
    match k, hlt20 with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
    | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ => rfl
    | _ + 20, h => exact absurd h (by lia)
  by_cases hlt : idxW.toNat < 16
  · have hc : branchCond 2 (getSReg c0' .x13) (getSReg c0' .x14) = true := by
      rw [h13_0, h14_0, hbrCond]
      exact decide_eq_true hlt
    let cG := { c0' with pc := 0x4de#32 }
    have hbr' : CoreIoExec 1 [(0x4d0#32, .pure)] (fun c im => c = c0' ∧ im = im0)
        (fun c im => c = cG ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) := by simpa [hc, cG] using hbr
    have hGval : 0x08c4#32 + (idxW <<< 5) = w32 (0x08c4 + 32 * idxW.toNat) := by
      rw [show idxW = w32 idxW.toNat from BitVec.eq_of_toNat_eq (by simp)]
      generalize idxW.toNat = k at hlt
      match k, hlt with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
      | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
      | _ + 16, h => exact absurd h (by lia)
    have h13G : getSReg cG .x13 = idxW := by
      rw [getSReg_with_pc]
      exact h13_0
    obtain ⟨cG1, trG, hcmG, hblkG, hpcG, htrG, hnpG, h11G, hfrG⟩ :=
      run_blk (n := 5) (pc := 0x4de) (ops := c1GetXGOps)
        (P := fun c => getSReg c .x11 = w32 (0x08c4 + 32 * idxW.toNat) ∧
          ∀ r, r ≠ .x11 → r ≠ .x13 → getSReg c r = getSReg c0' r)
        (by decide) (c := cG) rfl htr0 hnp0 hld ⟨trivial, trivial, trivial, trivial, trivial,
          trivial⟩
        (ev_imm (v := idxW <<< 5) h13G (by change idxW <<< _ = _; rw [i64n 5 5]) <|
         ev_nop <|
         ev_imm (v := 0x4e2#32) (by sreg) (by
           change (stepPc (stepC cG .x13 (idxW <<< 5) 2) 2).pc + _ = _
           rw [pc_stepPc, pc_stepC]; change 0x4de#32 + 2#32 + 2#32 + _ = _; decide) <|
         ev_addi (v := 0x08c4#32) (by sreg) (by decide) <|
         ev_bin (v := w32 (0x08c4 + 32 * idxW.toNat)) (by sreg) (by sreg) hGval <|
         ev_done ⟨by sreg, fun r h11n h13n =>
           gr_ne_last h11n <| gr_ne_last h11n <| gr_ne_last h11n <| (gr_pc ..).trans <|
             gr_ne_last h13n (getSReg_with_pc ..)⟩)
    have h1G : getSReg cG1 .x1 = ra :=
      (hfrG .x1 (by decide) (by decide)).trans ((hfr0 .x1 (by decide) (by decide)).trans hra)
    have hret := coreIoExec_jalr 1 0x4ec .x1 (by decide) cG1 im0 (hpcG.trans (by decide))
      htrG hnpG hld (by rw [h1G]; exact hraEv)
    exact ⟨_, { cG1 with pc := getSReg cG1 .x1 },
      by
        rw [commProj_append, commProj_append, commProj_append, hcm0, hcmG]
        rfl,
      ct (ct (ct hblk0 hbr') hblkG) hret, h1G, htrG, hnpG,
      by rw [getSReg_with_pc, h11G, ite_eq_left hlt],
      by rw [getSReg_with_pc, hfrG .x2 (by decide) (by decide), hfr0 .x2 (by decide) (by decide),
        hsp],
      fun r h11n h13n h14n => by rw [getSReg_with_pc, hfrG r h11n h13n, hfr0 r h13n h14n]⟩
  · have hc : branchCond 2 (getSReg c0' .x13) (getSReg c0' .x14) = false := by
      rw [h13_0, h14_0, hbrCond]
      exact decide_eq_false hlt
    let cQ := { c0' with pc := 0x4d4#32 }
    have hbr' : CoreIoExec 1 [(0x4d0#32, .pure)] (fun c im => c = c0' ∧ im = im0)
        (fun c im => c = cQ ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) := by simpa [hc, cQ] using hbr
    have hQval : c1Slot 5 + ((idxW + (-16 : Int64).toBitVec.setWidth 32) <<< 5) =
        c1Slot (5 + (idxW.toNat - 16)) := by
      rw [show idxW = w32 idxW.toNat from BitVec.eq_of_toNat_eq (by simp)]
      have hcases : idxW.toNat = 16 ∨ idxW.toNat = 17 ∨ idxW.toNat = 18 ∨ idxW.toNat = 19 := by
        have : idxW.toNat < 20 := hidx
        lia
      rcases hcases with h | h | h | h <;> rw [h] <;> rfl
    have hspQ : getSReg cQ .x2 = c1Sp := by
      rw [getSReg_with_pc, hfr0 .x2 (by decide) (by decide), hsp]
    have h13Q : getSReg cQ .x13 = idxW := by
      rw [getSReg_with_pc]
      exact h13_0
    obtain ⟨cQ1, trQ, hcmQ, hblkQ, hpcQ, htrQ, hnpQ, h11Q, hfrQ⟩ :=
      run_blk (n := 4) (pc := 0x4d4) (ops := c1GetXQOps)
        (P := fun c => getSReg c .x11 = c1Slot (5 + (idxW.toNat - 16)) ∧
          ∀ r, r ≠ .x11 → r ≠ .x13 → getSReg c r = getSReg c0' r)
        (by decide) (c := cQ) rfl htr0 hnp0 hld ⟨trivial, trivial, trivial, trivial, trivial⟩
        (ev_addi (v := idxW + (-16 : Int64).toBitVec.setWidth 32) h13Q rfl <|
         ev_imm (v := (idxW + (-16 : Int64).toBitVec.setWidth 32) <<< 5) (by sreg)
           (by change _ <<< _ = _; rw [i64n 5 5]) <|
         ev_addi (v := c1Slot 5) (by sreg) (by decide) <|
         ev_bin (v := c1Slot (5 + (idxW.toNat - 16))) (by sreg) (by sreg) hQval <|
         ev_done ⟨by sreg, fun r h11n h13n =>
           gr_ne_last h11n <| gr_ne_last h11n <| gr_ne_last h13n <|
             gr_ne_last h13n (getSReg_with_pc ..)⟩)
    have h1Q : getSReg cQ1 .x1 = ra :=
      (hfrQ .x1 (by decide) (by decide)).trans ((hfr0 .x1 (by decide) (by decide)).trans hra)
    have hret := coreIoExec_jalr 1 0x4dc .x1 (by decide) cQ1 im0 (hpcQ.trans (by decide))
      htrQ hnpQ hld (by rw [h1Q]; exact hraEv)
    exact ⟨_, { cQ1 with pc := getSReg cQ1 .x1 },
      by
        rw [commProj_append, commProj_append, commProj_append, hcm0, hcmQ]
        rfl,
      ct (ct (ct hblk0 hbr') hblkQ) hret, h1Q, htrQ, hnpQ,
      by rw [getSReg_with_pc, h11Q, ite_eq_right hlt],
      by rw [getSReg_with_pc, hfrQ .x2 (by decide) (by decide), hfr0 .x2 (by decide) (by decide),
        hsp],
      fun r h11n h13n h14n => by rw [getSReg_with_pc, hfrQ r h11n h13n, hfr0 r h13n h14n]⟩

/-! ## 2. Phase-0 / Phase-2 Pair-A Slave Loop (`c1_helper_lp`, `0x4f0..0x548`) -/

inductive C1HelperOp where
  | mul (aHi b : L32)
  | stXq (idx : Fin 4) (ws : L32)
  | ldConst (cid : Fin 5)
  | stOvl (slot : Fin 8) (ws : L32)
  | ldOvl (slot : Fin 8)

def C1HelperOp.valid : C1HelperOp → Prop
  | .mul aHi b => aHi.length = 5 ∧ b.length = 8
  | .stXq _ ws => ws.length = 8
  | .ldConst _ => True
  | .stOvl _ ws => ws.length = 8
  | .ldOvl _ => True

structure C1HelperState where
  tblXQ : Fin 4 → L32
  ovl : Fin 8 → L32

noncomputable def c1HelperStepSpec (st : C1HelperState) :
    C1HelperOp → List BioIoOp × C1HelperState
  | .mul aHi b =>
    ([.fifoPop 0 1#32] ++ aHi.map (.fifoPop 0) ++ b.map (.fifoPop 0) ++
     [.evSet 0x80#24] ++ (slaveProdWords aHi b).map (.fifoPush 0) ++
     [.evWait 0x40#32, .evClr 0x40#24], st)
  | .stXq idx ws =>
    ([.fifoPop 0 3#32, .fifoPop 0 (w32 idx.val)] ++ ws.map (.fifoPop 0),
     { st with tblXQ := fun j => if j = idx then ws else st.tblXQ j })
  | .ldConst cid =>
    ([.fifoPop 0 4#32, .fifoPop 0 (w32 cid.val), .evSet 0x80#24] ++
     (c1P0ConstWords cid).map (.fifoPush 0) ++ [.evWait 0x40#32, .evClr 0x40#24], st)
  | .stOvl slot ws =>
    ([.fifoPop 0 5#32, .fifoPop 0 (w32 slot.val)] ++ ws.map (.fifoPop 0),
     { st with ovl := fun j => if j = slot then ws else st.ovl j })
  | .ldOvl slot =>
    ([.fifoPop 0 6#32, .fifoPop 0 (w32 slot.val), .evSet 0x80#24] ++
     (st.ovl slot).map (.fifoPush 0) ++ [.evWait 0x40#32, .evClr 0x40#24], st)

noncomputable def c1HelperLoopSpec (st : C1HelperState) :
    List C1HelperOp → List BioIoOp × C1HelperState
  | [] => ([.fifoPop 0 0#32], st)
  | op :: rest =>
    let (ops1, st1) := c1HelperStepSpec st op
    let (ops2, st2) := c1HelperLoopSpec st1 rest
    (ops1 ++ ops2, st2)

def C1HelperMem (im : Imem) (st : C1HelperState) : Prop :=
  (∀ j : Fin 4, readWords im (c1Slot (5 + j.val)) 8 = st.tblXQ j ∧ (st.tblXQ j).length = 8) ∧
  (∀ j : Fin 8, readWords im (c1Slot (9 + j.val)) 8 = st.ovl j ∧ (st.ovl j).length = 8)

private noncomputable def c1HAddrOvl6Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x508, .fifoPop .x13 0, 2), (0x50a, .imm .slli .x13 .x13 5, 2),
   (0x50c, .imm .addi .x10 .x2 288, 2), (0x50e, .bin .add .x10 .x10 .x13, 2)]
private noncomputable def c1HAddrOvl5Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x518, .fifoPop .x13 0, 2), (0x51a, .imm .slli .x13 .x13 5, 2),
   (0x51c, .imm .addi .x10 .x2 288, 2), (0x51e, .bin .add .x10 .x10 .x13, 2)]
private noncomputable def c1HAddrConstOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x524, .fifoPop .x13 0, 2), (0x526, .imm .slli .x13 .x13 5, 2),
   (0x528, .imm .auipc .x10 .x0 0, 4), (0x52c, .imm .addi .x10 .x10 764, 4),
   (0x530, .bin .add .x10 .x10 .x13, 2)]
private noncomputable def c1HAddrXqOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x534, .fifoPop .x13 0, 2), (0x536, .imm .slli .x13 .x13 5, 2),
   (0x538, .imm .addi .x10 .x2 160, 2), (0x53a, .bin .add .x10 .x10 .x13, 2)]

private theorem c1_helper_push_dr_exec (c0 : CSt) (im0 : Imem) (srcPtr : W32) (ws : L32)
    (hwsLen : ws.length = 8) (hs4 : srcPtr.toNat % 4 = 0) (hsHi : srcPtr.toNat + 32 ≤ 0x1000)
    (hsRd : readWords im0 srcPtr 8 = ws)
    (hpc : c0.pc = 0x510#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp) (h10 : getSReg c0 .x10 = srcPtr) :
    ∃ tr c1,
      commProj tr = [.evSet 0x80#24] ++ ws.map (.fifoPush 0) ++ [.evWait 0x40#32, .evClr 0x40#24] ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => (∃ v, c = setSReg c1 .x13 v) ∧ im = im0) ∧
      c1.pc = 0x4f4#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ getSReg c1 .x2 = c1Sp := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hj1 := coreIoExec_jal_tgt 1 0x510 .x1 (-204) 2 0x444#32 0x512#32 (by decide)
    (by decide) (by decide) (by decide) c0 im0 hpc hnt hnp hld
  let cJ1 := { setSReg c0 .x1 0x512#32 with pc := 0x444#32 }
  obtain ⟨trA, cA, hcmA, hexA, hpcA, hntA, hnpA, hfrA⟩ :=
    c1_ack_c0_exec cJ1 im0 0x512#32 rfl hnt hnp hld
      (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  have h10A : getSReg cA .x10 = srcPtr := by
    rw [hfrA .x10 (by decide), getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h10]
  have hspA : getSReg cA .x2 = c1Sp := by
    rw [hfrA .x2 (by decide), getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hsp]
  have hj2 := coreIoExec_jal_tgt 1 0x512 .x1 (-126) 2 0x494#32 0x514#32 (by decide)
    (by decide) (by decide) (by decide) cA im0 hpcA hntA hnpA hld
  let cJ2 := { setSReg cA .x1 0x514#32 with pc := 0x494#32 }
  obtain ⟨trP, cP, hcmP, hexP, hpcP, hntP, hnpP, hfrP⟩ :=
    c1_push8_x16_exec cJ2 im0 srcPtr 0x514#32 ws hwsLen rfl hntA hnpA hld
      (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h10A]) hs4 hsHi hsRd
  have hspP : getSReg cP .x2 = c1Sp := by
    rw [hfrP .x2 (by decide), getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hspA]
  have hj3 := coreIoExec_jal_tgt 1 0x514 .x1 (-220) 2 0x438#32 0x516#32 (by decide)
    (by decide) (by decide) (by decide) cP im0 hpcP hntP hnpP hld
  let cJ3 := { setSReg cP .x1 0x516#32 with pc := 0x438#32 }
  obtain ⟨trW, cW, hcmW, hexW, hpcW, hntW, hnpW, hfrW⟩ :=
    c1_wait_c0_exec cJ3 im0 0x516#32 rfl hntP hnpP hld
      (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  have hspW : getSReg cW .x2 = c1Sp := by
    rw [hfrW .x2 (by decide) (by decide), getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hspP]
  have hjBack : CoreIoExec 1 [(0x516#32, .pure)]
      (fun c im => (∃ v, c = setSReg cW .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg { cW with pc := 0x4f4#32 } .x13 v) ∧ im = im0) := by
    apply CoreIoExec.elim_x13
    intro v
    have hjb := coreIoExec_jal_tgt 1 0x516 .x0 (-34) 2 0x4f4#32 0x518#32 (by decide)
      (by decide) (by decide) (by decide) (setSReg cW .x13 v) im0 hpcW hntW hnpW hld
    exact hjb.conseq (fun _ _ h => h)
      (fun _ _ ⟨hc, him, _, _, _⟩ => ⟨⟨v, by rw [hc, c1_setSReg_with_pc]; rfl⟩, him⟩)
  refine ⟨_, { cW with pc := 0x4f4#32 }, ?_,
    (ct (ct (ct (ct (ct13 hj1 hexA) hj2) hexP) hj3) hexW).trans hjBack,
    rfl, hntW, hnpW, hspW⟩
  simp only [commProj_append, hcmA, hcmP, hcmW, commProj, BioIoOp.isComm,
    Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil, List.append_assoc]

private theorem c1_helper_pop_lp_exec (c0 : CSt) (im0 : Imem) (dstPtr : W32) (ws : L32)
    (hwsLen : ws.length = 8)
    (hdLo : megaImageBytes 1 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (hpc : c0.pc = 0x520#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp) (h10 : getSReg c0 .x10 = dstPtr) :
    ∃ tr c1 im1,
      commProj tr = ws.map (.fifoPop 0) ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => (∃ v, c = setSReg c1 .x13 v) ∧ im = im1) ∧
      c1.pc = 0x4f4#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = ws ∧ getSReg c1 .x2 = c1Sp := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hj1 := coreIoExec_jal_tgt 1 0x520 .x1 (-176) 2 0x470#32 0x522#32 (by decide)
    (by decide) (by decide) (by decide) c0 im0 hpc hnt hnp hld
  let cJ1 := { setSReg c0 .x1 0x522#32 with pc := 0x470#32 }
  obtain ⟨trP, cP, im1, hcmP, hexP, hpcP, hntP, hnpP, hld1, hag1, hrd1, hfrP⟩ :=
    c1_pop8_x16_exec cJ1 im0 dstPtr 0x522#32 ws hwsLen rfl hnt hnp hld
      (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h10]) hdLo hd4 hdHi
  have hspP : getSReg cP .x2 = c1Sp := by
    rw [hfrP .x2, getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hsp]
  have hj2 := coreIoExec_jal_tgt 1 0x522 .x0 (-46) 2 0x4f4#32 0x524#32 (by decide)
    (by decide) (by decide) (by decide) cP im1 hpcP hntP hnpP hld1
  exact ⟨_, { cP with pc := 0x4f4#32 }, im1,
    by rw [commProj_append, commProj_append, hcmP,
      show commProj [(0x520#32, .pure)] = [] from rfl,
      show commProj [(0x522#32, .pure)] = [] from rfl, List.nil_append, List.append_nil],
    (ct (ct hj1 hexP) hj2).conseq (fun _ _ h => h)
      (fun _ _ h => ⟨⟨_, h.1.trans (c1_setSReg_x13_self _).symm⟩, h.2.1⟩),
    rfl, hntP, hnpP, hld1, hag1, hrd1, hspP⟩

private theorem c1_helper_pop_x13 (c0 : CSt) (im0 : Imem) (opW : W32)
    (hpc : c0.pc = 0x4f4#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) :
    let c1 := { setSReg c0 .x13 opW with pc := 0x4f6#32 }
    CoreIoExec 1 [(0x4f4#32, .fifoPop 0 opW)]
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 1 im) ∧
    c1.pc = 0x4f6#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
    getSReg c1 .x13 = opW ∧ ∀ r, r ≠ .x13 → getSReg c1 r = getSReg c0 r := by
  have hw13 : isWritableSReg .x13 = true := by decide
  have hex : CoreIoExec 1 [(0x4f4#32, .fifoPop 0 opW)]
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => c = { setSReg c0 .x13 opW with pc := 0x4f6#32 } ∧ im = im0 ∧
        c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
    apply CoreIoExec.elim_x13
    intro v
    have hblk := coreIoExec_of_megaBlock 1 1 0x4f4 [(0x4f4, .fifoPop .x13 0, 2)] (by decide)
      (setSReg c0 .x13 v) im0 [opW] hpc hnt hnp hld ⟨List.cons_ne_nil _ _, trivial⟩
    have he := eval_cons (pc := 0x4f4) (sz := 2) (op := .fifoPop .x13 0) (rest := [])
      (c := setSReg c0 .x13 v) (im := im0) (pops := [opW]) rfl rfl
    rw [he] at hblk
    have hpc2 : (setSReg c0 .x13 v).pc + 2#32 = 0x4f6#32 := by
      rw [setSReg_pc, hpc]
      decide
    have hss : setSReg (setSReg c0 .x13 v) .x13 opW = setSReg c0 .x13 opW := by
      cases c0
      rfl
    exact hblk.conseq (fun _ _ h => h) (fun _ _ h =>
      ⟨by rw [h.1]; change { setSReg (setSReg c0 .x13 v) .x13 opW with
            pc := (setSReg c0 .x13 v).pc + 2#32 } = _
          rw [hpc2, hss], h.2⟩)
  exact ⟨hex, rfl, hnt, hnp, by rw [getSReg_with_pc, getSReg_setSReg_same _ hw13],
    fun r hr => by rw [getSReg_with_pc, getSReg_setSReg_ne _ hr.symm]⟩

private theorem c1_helper_dispatch (c0 : CSt) (im0 : Imem) (opW : W32)
    (hopW : opW = 1#32 ∨ opW = 3#32 ∨ opW = 4#32 ∨ opW = 5#32 ∨ opW = 6#32)
    (hpc : c0.pc = 0x4f4#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp) :
    let tgtPc : W32 :=
      if opW = 1#32 then 0x53e#32
      else if opW = 3#32 then 0x534#32
      else if opW = 4#32 then 0x524#32
      else if opW = 5#32 then 0x518#32
      else 0x508#32
    ∃ tr c1,
      commProj tr = [.fifoPop 0 opW] ∧
      CoreIoExec 1 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = tgtPc ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ getSReg c1 .x2 = c1Sp := by
  have hw13 : isWritableSReg .x13 = true := by decide
  have hBr : ∀ (pc : Nat) (ofs : Int64) (tgt fall : W32) (c : CSt) (v : W32),
      checkBranchAt 1 pc 0 .x13 .x0 ofs 2 = true →
      w32 pc + 2#32 = fall → w32 pc + ofs.toBitVec.setWidth 32 = tgt → tgt &&& ~~~1#32 = tgt →
      c.pc = w32 pc → c.trapped = false → c.pendingWb = none → getSReg c .x13 = v →
      CoreIoExec 1 [(w32 pc, .pure)] (fun c' im' => c' = c ∧ im' = im0)
        (fun c' im' => c' = { c with pc := if v = 0#32 then tgt else fall } ∧ im' = im0 ∧
          c'.trapped = false ∧ c'.pendingWb = none ∧ MegaImemLoaded 1 im') :=
            fun pc ofs tgt fall c v
      hchk hf ht hte hp hn hnp' h13 => by
    have hb := coreIoExec_branch_tgt 1 pc 0 .x13 .x0 ofs 2 tgt fall hchk hf ht hte c im0 hp hn hnp'
      hld
    have hc : branchCond 0 (getSReg c .x13) (getSReg c .x0) = decide (v = 0#32) := by
      rw [h13, gr_x0]
      rfl
    simpa [hc] using hb
  have hDec : ∀ (pc : Nat) (imm : Int64) (nextPc v v' : W32) (c : CSt),
      decodeMegaBlock 1 pc 1 = some [(pc, .imm .addi .x13 .x13 imm, 2)] →
      w32 pc + 2#32 = nextPc → v + imm.toBitVec.setWidth 32 = v' →
      c.pc = w32 pc → c.trapped = false → c.pendingWb = none → getSReg c .x13 = v →
      CoreIoExec 1 [(w32 pc, .pure)] (fun c' im' => c' = c ∧ im' = im0)
        (fun c' im' => c' = { setSReg c .x13 v' with pc := nextPc } ∧ im' = im0 ∧
          c'.trapped = false ∧ c'.pendingWb = none ∧ MegaImemLoaded 1 im') :=
            fun pc imm nextPc v v' c
      hcert hnp2 hval hp hn hnp' h13 => by
    have hb := coreIoExec_of_megaBlock 1 1 pc [(pc, .imm .addi .x13 .x13 imm, 2)] hcert c im0 []
      hp hn hnp' hld ⟨trivial, trivial⟩
    have he := eval_cons (pc := pc) (sz := 2) (op := .imm .addi .x13 .x13 imm) (rest := [])
      (c := c) (im := im0) (pops := []) rfl rfl
    rw [he] at hb
    exact hb.conseq (fun _ _ h => h) (fun _ _ h =>
      ⟨by rw [h.1]; change { setSReg c .x13 (getSReg c .x13 + _) with pc := c.pc + 2#32 } = _
          rw [hp, hnp2, h13, hval], h.2⟩)
  -- Factor one fall-through + decrement step: (pcBr, pcDec) with branch not taken
  have hFall : ∀ {tr c} (pcBr pcDec : Nat) {ofs imm : Int64} {tgt nextPc v v' : W32},
      checkBranchAt 1 pcBr 0 .x13 .x0 ofs 2 = true →
      w32 pcBr + 2#32 = w32 pcDec → w32 pcBr + ofs.toBitVec.setWidth 32 = tgt →
      tgt &&& ~~~1#32 = tgt → v ≠ 0#32 →
      decodeMegaBlock 1 pcDec 1 = some [(pcDec, .imm .addi .x13 .x13 imm, 2)] →
      w32 pcDec + 2#32 = nextPc → v + imm.toBitVec.setWidth 32 = v' →
      commProj tr = [.fifoPop 0 opW] →
      CoreIoExec 1 tr (fun c' im' => (∃ u, c' = setSReg c0 .x13 u) ∧ im' = im0)
        (fun c' im' => c' = c ∧ im' = im0 ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          MegaImemLoaded 1 im') →
      c.pc = w32 pcBr → c.trapped = false → c.pendingWb = none →
      getSReg c .x2 = c1Sp → getSReg c .x13 = v →
      ∃ tr' cNext, commProj tr' = [.fifoPop 0 opW] ∧
        CoreIoExec 1 tr' (fun c' im' => (∃ u, c' = setSReg c0 .x13 u) ∧ im' = im0)
          (fun c' im' => c' = cNext ∧ im' = im0 ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
            MegaImemLoaded 1 im') ∧
        cNext.pc = nextPc ∧ cNext.trapped = false ∧ cNext.pendingWb = none ∧
        getSReg cNext .x2 = c1Sp ∧ getSReg cNext .x13 = v' := by
    intro tr c pcBr pcDec ofs imm tgt nextPc v v' hchk hf ht hte hnz hcert hnp2 hval
      hcm hex hp hn hnp' h2 h13
    have hb : CoreIoExec 1 [(w32 pcBr, .pure)] (fun c' im' => c' = c ∧ im' = im0)
        (fun c' im' => c' = { c with pc := w32 pcDec } ∧ im' = im0 ∧ c'.trapped = false ∧
          c'.pendingWb = none ∧ MegaImemLoaded 1 im') := by
      simpa [hnz] using hBr pcBr ofs tgt (w32 pcDec) c v hchk hf ht hte hp hn hnp' h13
    have hd := hDec pcDec imm nextPc v v' { c with pc := w32 pcDec } hcert hnp2 hval rfl hn hnp'
      (by rw [getSReg_with_pc]; exact h13)
    exact ⟨_, { setSReg { c with pc := w32 pcDec } .x13 v' with pc := nextPc },
      by rw [commProj_append, commProj_append, hcm,
        show commProj [(w32 pcBr, .pure)] = [] from rfl,
        show commProj [(w32 pcDec, .pure)] = [] from rfl, List.append_nil, List.append_nil],
      ct (ct hex hb) hd, rfl, hn, hnp',
      by
        rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), getSReg_with_pc]
        exact h2,
      by rw [getSReg_with_pc, getSReg_setSReg_same _ hw13]⟩
  have hP := c1_helper_pop_x13 c0 im0 opW hpc hnt hnp hld
  have hsp1 : getSReg { setSReg c0 .x13 opW with pc := 0x4f6#32 } .x2 = c1Sp :=
    (hP.2.2.2.2.2 .x2 (by decide)).trans hsp
  have h13_1 := hP.2.2.2.2.1
  have hnz0 : opW ≠ 0#32 := by rcases hopW with rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨tr1, c1, hcm1, hex1, hpc1, hnt1, hnp1, h2_1, h13_1'⟩ :=
    hFall 0x4f6 0x4f8 (ofs := 78) (imm := -1) (tgt := 0x544#32)
      (nextPc := 0x4fa#32) (v' := opW + (-1 : Int64).toBitVec.setWidth 32)
      (by decide) (by decide) (by decide) (by decide) hnz0 (by decide) (by decide) rfl
      rfl hP.1 rfl hnt hnp hsp1 h13_1
  rcases hopW with rfl | rfl | rfl | rfl | rfl
  · have hb : CoreIoExec 1 [(0x4fa#32, .pure)] (fun c' im' => c' = c1 ∧ im' = im0)
        (fun c' im' => c' = { c1 with pc := 0x53e#32 } ∧ im' = im0 ∧ c'.trapped = false ∧
          c'.pendingWb = none ∧ MegaImemLoaded 1 im') := by
      simpa using hBr 0x4fa 68 0x53e#32 0x4fc#32 c1 0#32 (by decide) (by decide) (by decide)
        (by decide) hpc1 hnt1 hnp1 (h13_1'.trans (by decide))
    exact ⟨_, { c1 with pc := 0x53e#32 }, by rw [commProj_append, hcm1,
      show commProj [(0x4fa#32, .pure)] = [] from rfl, List.append_nil],
      ct hex1 hb, rfl, hnt1, hnp1, by rw [getSReg_with_pc]; exact h2_1⟩
  · obtain ⟨tr2, c2, hcm2, hex2, hpc2, hnt2, hnp2, h2_2, h13_2⟩ :=
      hFall 0x4fa 0x4fc (ofs := 68) (imm := -2) (tgt := 0x53e#32)
        (nextPc := 0x4fe#32) (v := 2#32) (v' := 0#32) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) hcm1 hex1 hpc1 hnt1 hnp1 h2_1
        (h13_1'.trans (by decide))
    have hb : CoreIoExec 1 [(0x4fe#32, .pure)] (fun c' im' => c' = c2 ∧ im' = im0)
        (fun c' im' => c' = { c2 with pc := 0x534#32 } ∧ im' = im0 ∧ c'.trapped = false ∧
          c'.pendingWb = none ∧ MegaImemLoaded 1 im') := by
      simpa using hBr 0x4fe 54 0x534#32 0x500#32 c2 0#32 (by decide) (by decide) (by decide)
        (by decide) hpc2 hnt2 hnp2 h13_2
    exact ⟨_, { c2 with pc := 0x534#32 }, by rw [commProj_append, hcm2,
      show commProj [(0x4fe#32, .pure)] = [] from rfl, List.append_nil],
      ct hex2 hb, rfl, hnt2, hnp2, by rw [getSReg_with_pc]; exact h2_2⟩
  · obtain ⟨tr2, c2, hcm2, hex2, hpc2, hnt2, hnp2, h2_2, h13_2⟩ :=
      hFall 0x4fa 0x4fc (ofs := 68) (imm := -2) (tgt := 0x53e#32)
        (nextPc := 0x4fe#32) (v := 3#32) (v' := 1#32) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) hcm1 hex1 hpc1 hnt1 hnp1 h2_1
        (h13_1'.trans (by decide))
    obtain ⟨tr3, c3, hcm3, hex3, hpc3, hnt3, hnp3, h2_3, h13_3⟩ :=
      hFall 0x4fe 0x500 (ofs := 54) (imm := -1) (tgt := 0x534#32)
        (nextPc := 0x502#32) (v' := 0#32) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) hcm2 hex2 hpc2 hnt2 hnp2 h2_2 h13_2
    have hb : CoreIoExec 1 [(0x502#32, .pure)] (fun c' im' => c' = c3 ∧ im' = im0)
        (fun c' im' => c' = { c3 with pc := 0x524#32 } ∧ im' = im0 ∧ c'.trapped = false ∧
          c'.pendingWb = none ∧ MegaImemLoaded 1 im') := by
      simpa using hBr 0x502 34 0x524#32 0x504#32 c3 0#32 (by decide) (by decide) (by decide)
        (by decide) hpc3 hnt3 hnp3 h13_3
    exact ⟨_, { c3 with pc := 0x524#32 }, by rw [commProj_append, hcm3,
      show commProj [(0x502#32, .pure)] = [] from rfl, List.append_nil],
      ct hex3 hb, rfl, hnt3, hnp3, by rw [getSReg_with_pc]; exact h2_3⟩
  · obtain ⟨tr2, c2, hcm2, hex2, hpc2, hnt2, hnp2, h2_2, h13_2⟩ :=
      hFall 0x4fa 0x4fc (ofs := 68) (imm := -2) (tgt := 0x53e#32)
        (nextPc := 0x4fe#32) (v := 4#32) (v' := 2#32) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) hcm1 hex1 hpc1 hnt1 hnp1 h2_1
        (h13_1'.trans (by decide))
    obtain ⟨tr3, c3, hcm3, hex3, hpc3, hnt3, hnp3, h2_3, h13_3⟩ :=
      hFall 0x4fe 0x500 (ofs := 54) (imm := -1) (tgt := 0x534#32)
        (nextPc := 0x502#32) (v' := 1#32) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) hcm2 hex2 hpc2 hnt2 hnp2 h2_2 h13_2
    obtain ⟨tr4, c4, hcm4, hex4, hpc4, hnt4, hnp4, h2_4, h13_4⟩ :=
      hFall 0x502 0x504 (ofs := 34) (imm := -1) (tgt := 0x524#32)
        (nextPc := 0x506#32) (v' := 0#32) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) hcm3 hex3 hpc3 hnt3 hnp3 h2_3 h13_3
    have hb : CoreIoExec 1 [(0x506#32, .pure)] (fun c' im' => c' = c4 ∧ im' = im0)
        (fun c' im' => c' = { c4 with pc := 0x518#32 } ∧ im' = im0 ∧ c'.trapped = false ∧
          c'.pendingWb = none ∧ MegaImemLoaded 1 im') := by
      simpa using hBr 0x506 18 0x518#32 0x508#32 c4 0#32 (by decide) (by decide) (by decide)
        (by decide) hpc4 hnt4 hnp4 h13_4
    exact ⟨_, { c4 with pc := 0x518#32 }, by rw [commProj_append, hcm4,
      show commProj [(0x506#32, .pure)] = [] from rfl, List.append_nil],
      ct hex4 hb, rfl, hnt4, hnp4, by rw [getSReg_with_pc]; exact h2_4⟩
  · obtain ⟨tr2, c2, hcm2, hex2, hpc2, hnt2, hnp2, h2_2, h13_2⟩ :=
      hFall 0x4fa 0x4fc (ofs := 68) (imm := -2) (tgt := 0x53e#32)
        (nextPc := 0x4fe#32) (v := 5#32) (v' := 3#32) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) hcm1 hex1 hpc1 hnt1 hnp1 h2_1
        (h13_1'.trans (by decide))
    obtain ⟨tr3, c3, hcm3, hex3, hpc3, hnt3, hnp3, h2_3, h13_3⟩ :=
      hFall 0x4fe 0x500 (ofs := 54) (imm := -1) (tgt := 0x534#32)
        (nextPc := 0x502#32) (v' := 2#32) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) hcm2 hex2 hpc2 hnt2 hnp2 h2_2 h13_2
    obtain ⟨tr4, c4, hcm4, hex4, hpc4, hnt4, hnp4, h2_4, h13_4⟩ :=
      hFall 0x502 0x504 (ofs := 34) (imm := -1) (tgt := 0x524#32)
        (nextPc := 0x506#32) (v' := 1#32) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) hcm3 hex3 hpc3 hnt3 hnp3 h2_3 h13_3
    have hb : CoreIoExec 1 [(0x506#32, .pure)] (fun c' im' => c' = c4 ∧ im' = im0)
        (fun c' im' => c' = { c4 with pc := 0x508#32 } ∧ im' = im0 ∧ c'.trapped = false ∧
          c'.pendingWb = none ∧ MegaImemLoaded 1 im') := by
      simpa using hBr 0x506 18 0x518#32 0x508#32 c4 1#32 (by decide) (by decide) (by decide)
        (by decide) hpc4 hnt4 hnp4 h13_4
    exact ⟨_, { c4 with pc := 0x508#32 }, by rw [commProj_append, hcm4,
      show commProj [(0x506#32, .pure)] = [] from rfl, List.append_nil],
      ct hex4 hb, rfl, hnt4, hnp4, by rw [getSReg_with_pc]; exact h2_4⟩

private theorem c1_helper_step_exec (c0 : CSt) (im0 : Imem) (st : C1HelperState)
    (op : C1HelperOp) (hop : op.valid) (hmem : C1HelperMem im0 st)
    (hpc : c0.pc = 0x4f4#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp) :
    let (ops, st1) := c1HelperStepSpec st op
    ∃ tr c1 im1,
      commProj tr = ops ∧
      CoreIoExec 1 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => (∃ v, c = setSReg c1 .x13 v) ∧ im = im1) ∧
      c1.pc = 0x4f4#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
      getSReg c1 .x2 = c1Sp ∧ C1HelperMem im1 st1 ∧
      im1.readWord ((c1Sp + 548#32).extractLsb' 2 10) =
        im0.readWord ((c1Sp + 548#32).extractLsb' 2 10) := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have h548 : ∀ (im' : Imem) (d : Nat), d ≤ 16 →
      imemAgreeOutside im0 im' ((c1Slot d).toNat / 4) ((c1Slot d).toNat / 4 + 8) →
      im'.readWord ((c1Sp + 548#32).extractLsb' 2 10) =
        im0.readWord ((c1Sp + 548#32).extractLsb' 2 10) := fun im' d hd hag => by
    have hdN := c1Slot_toNat hd
    have h1 : ((c1Sp + 548#32).extractLsb' 2 10).toNat = 1017 := by decide
    exact hag _ (Or.inr (by lia))
  cases op with
  | mul aHi b =>
    rcases hop with ⟨haL, hbL⟩
    dsimp only [c1HelperStepSpec]
    obtain ⟨trD, cM0, hcmD, hexD, hpcM0, hntM0, hnpM0, hspM0⟩ :=
      c1_helper_dispatch c0 im0 1#32 (Or.inl rfl) hpc hnt hnp hld hsp
    have hjM := coreIoExec_jal_tgt 1 0x53e .x1 (-806) 2 0x218#32 0x540#32 (by decide)
      (by decide) (by decide) (by decide) cM0 im0 hpcM0 hntM0 hnpM0 hld
    let cMJ := { setSReg cM0 .x1 0x540#32 with pc := 0x218#32 }
    obtain ⟨trM, cM, im1, hcmM, hexM, hpcM, hntM, hnpM, hld1, hag1, _, hspM⟩ :=
      fe_mul_2c_slave_exec true cMJ im0 aHi b c1Sp 0x540#32 haL hbL rfl hntM0 hnpM0 hld
        (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hspM0])
        (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1])
        (by decide) (by decide) (by decide) (by decide)
    have hjW := coreIoExec_jal_tgt 1 0x540 .x1 (-264) 2 0x438#32 0x542#32 (by decide)
      (by decide) (by decide) (by decide) cM im1 hpcM hntM hnpM hld1
    let cWJ := { setSReg cM .x1 0x542#32 with pc := 0x438#32 }
    obtain ⟨trW, cW, hcmW, hexW, hpcW, hntW, hnpW, hfrW⟩ :=
      c1_wait_c0_exec cWJ im1 0x542#32 rfl hntM hnpM hld1
        (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
    have hspW : getSReg cW .x2 = c1Sp := by
      rw [hfrW .x2 (by decide) (by decide), getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hspM]
    have hjB : CoreIoExec 1 [(0x542#32, .pure)]
        (fun c im => (∃ v, c = setSReg cW .x13 v) ∧ im = im1)
        (fun c im => (∃ v, c = setSReg { cW with pc := 0x4f4#32 } .x13 v) ∧ im = im1) := by
      apply CoreIoExec.elim_x13
      intro v
      have hjb := coreIoExec_jal_tgt 1 0x542 .x0 (-78) 2 0x4f4#32 0x544#32 (by decide)
        (by decide) (by decide) (by decide) (setSReg cW .x13 v) im1 hpcW hntW hnpW hld1
      exact hjb.conseq (fun _ _ h => h)
        (fun _ _ ⟨hc, him, _, _, _⟩ => ⟨⟨v, by rw [hc, c1_setSReg_with_pc]; rfl⟩, him⟩)
    refine ⟨_, { cW with pc := 0x4f4#32 }, im1, ?_,
      (ct (ct (ct (ct hexD hjM) hexM) hjW) hexW).trans hjB, rfl, hntW, hnpW, hld1, hspW,
      ⟨fun j => ⟨(c1Slot_agree_below (by lia) hag1).trans (hmem.1 j).1, (hmem.1 j).2⟩,
       fun j => ⟨(c1Slot_agree_below (by lia) hag1).trans (hmem.2 j).1, (hmem.2 j).2⟩⟩,
      hag1 _ (Or.inr (by decide))⟩
    simp only [commProj_append, hcmD, hcmM, hcmW, slaveFid, slaveAck, commProj, BioIoOp.isComm,
      Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil, List.append_assoc]
  | stXq idx ws =>
    dsimp only [c1HelperStepSpec]
    obtain ⟨trD, cA, hcmD, hexD, hpcA0, hntA0, hnpA0, hspA⟩ :=
      c1_helper_dispatch c0 im0 3#32 (Or.inr (Or.inl rfl)) hpc hnt hnp hld hsp
    have hSlotEq : c1Slot 5 + (w32 idx.val <<< 5) = c1Slot (5 + idx.val) := by
      rcases idx with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    obtain ⟨cA1, trA, hcmA, hblkA, hpcA, hntA, hnpA, h10A, h2A⟩ :=
      run_blk (n := 4) (pc := 0x534) (ops := c1HAddrXqOps)
        (P := fun c => getSReg c .x10 = c1Slot (5 + idx.val) ∧ getSReg c .x2 = c1Sp)
        (by decide) hpcA0 hntA0 hnpA0 hld ⟨List.cons_ne_nil _ _, trivial, trivial, trivial, trivial⟩
        (ev_pop (v := w32 idx.val) <|
         ev_imm (v := w32 idx.val <<< 5) (by sreg) (by change _ <<< _ = _; rw [i64n 5 5]) <|
         ev_addi (v := c1Slot 5) (by sreg) (by decide) <|
         ev_bin (v := c1Slot (5 + idx.val)) (by sreg) (by sreg) hSlotEq <|
         ev_done ⟨by sreg, by sreg⟩)
    have hjP := coreIoExec_jal_tgt 1 0x53c .x0 (-28) 2 0x520#32 0x53e#32 (by decide)
      (by decide) (by decide) (by decide) cA1 im0 (hpcA.trans (by decide)) hntA hnpA hld
    have hSlotN := c1Slot_toNat (k := 5 + idx.val) (by lia)
    obtain ⟨trP, cEnd, im1, hcmP, hexP, hpcE, hntE, hnpE, hld1, hag1, hrd1, hspE⟩ :=
      c1_helper_pop_lp_exec { cA1 with pc := 0x520#32 } im0 (c1Slot (5 + idx.val)) ws hop
        (by change 2756 ≤ _; lia) (by lia) (by lia) rfl hntA hnpA hld
        (by rw [getSReg_with_pc]; exact h2A) (by rw [getSReg_with_pc]; exact h10A)
    have hmem1 : C1HelperMem im1 { st with tblXQ := fun j => if j = idx then ws else st.tblXQ j } :=
      ⟨fun j => by
        dsimp only
        by_cases hj : j = idx
        · subst hj
          rw [ite_eq_left rfl]
          exact ⟨hrd1, hop⟩
        · rw [ite_eq_right hj]
          exact ⟨(c1Slot_agree_ne (by lia) (by lia) (fun h => hj (Fin.ext (by lia))) hag1).trans
            (hmem.1 j).1, (hmem.1 j).2⟩,
       fun j => ⟨(c1Slot_agree_ne (by lia) (by lia) (by lia) hag1).trans (hmem.2 j).1,
         (hmem.2 j).2⟩⟩
    exact ⟨_, cEnd, im1,
      by
        rw [commProj_append, commProj_append, commProj_append, hcmD, hcmA, hcmP]
        rfl,
      ct (ct (ct hexD hblkA) hjP) hexP, hpcE, hntE, hnpE, hld1, hspE, hmem1,
      h548 im1 (5 + idx.val) (by lia) hag1⟩
  | ldConst cid =>
    dsimp only [c1HelperStepSpec]
    obtain ⟨trD, cA, hcmD, hexD, hpcA0, hntA0, hnpA0, hspA⟩ :=
      c1_helper_dispatch c0 im0 4#32 (Or.inr (Or.inr (Or.inl rfl))) hpc hnt hnp hld hsp
    have hCEq : 0x0824#32 + (w32 cid.val <<< 5) = w32 (0x0824 + 32 * cid.val) := by
      rcases cid with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
    obtain ⟨cA1, trA, hcmA, hblkA, hpcA, hntA, hnpA, h10A, h2A⟩ :=
      run_blk (n := 5) (pc := 0x524) (ops := c1HAddrConstOps)
        (P := fun c => getSReg c .x10 = w32 (0x0824 + 32 * cid.val) ∧ getSReg c .x2 = c1Sp)
        (by decide) hpcA0 hntA0 hnpA0 hld
        ⟨List.cons_ne_nil _ _, trivial, trivial, trivial, trivial, trivial⟩
        (ev_pop (v := w32 cid.val) <|
         ev_imm (v := w32 cid.val <<< 5) (by sreg) (by change _ <<< _ = _; rw [i64n 5 5]) <|
         ev_imm (v := 0x528#32) (by sreg) (by
           change (stepC (stepC cA .x13 (w32 cid.val) 2) .x13 (w32 cid.val <<< 5) 2).pc + _ = _
           rw [pc_stepC, pc_stepC, hpcA0]
           decide) <|
         ev_addi (v := 0x0824#32) (by sreg) (by decide) <|
         ev_bin (v := w32 (0x0824 + 32 * cid.val)) (by sreg) (by sreg) hCEq <|
         ev_done ⟨by sreg, by sreg⟩)
    have hjP := coreIoExec_jal_tgt 1 0x532 .x0 (-34) 2 0x510#32 0x534#32 (by decide)
      (by decide) (by decide) (by decide) cA1 im0 (hpcA.trans (by decide)) hntA hnpA hld
    have hcLen : (c1P0ConstWords cid).length = 8 := by
      rw [← c1_rodata_p0_const hld cid, readWords_length]
    have hcAddr : (w32 (0x0824 + 32 * cid.val)).toNat = 0x0824 + 32 * cid.val := by
      simp only [BitVec.toNat_ofNat]
      have := cid.isLt
      lia
    obtain ⟨trP, cEnd, hcmP, hexP, hpcE, hntE, hnpE, hspE⟩ :=
      c1_helper_push_dr_exec { cA1 with pc := 0x510#32 } im0 (w32 (0x0824 + 32 * cid.val))
        (c1P0ConstWords cid) hcLen (by rw [hcAddr]; lia) (by rw [hcAddr]; have := cid.isLt; lia)
        (c1_rodata_p0_const hld cid) rfl hntA hnpA hld (by rw [getSReg_with_pc]; exact h2A)
        (by rw [getSReg_with_pc]; exact h10A)
    exact ⟨_, cEnd, im0,
      by
        rw [commProj_append, commProj_append, commProj_append, hcmD, hcmA, hcmP]
        rfl,
      ct (ct (ct hexD hblkA) hjP) hexP, hpcE, hntE, hnpE, hld, hspE, hmem, rfl⟩
  | stOvl slot ws =>
    dsimp only [c1HelperStepSpec]
    obtain ⟨trD, cA, hcmD, hexD, hpcA0, hntA0, hnpA0, hspA⟩ :=
      c1_helper_dispatch c0 im0 5#32 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hpc hnt hnp hld hsp
    have hSlotEq : c1Slot 9 + (w32 slot.val <<< 5) = c1Slot (9 + slot.val) := by
      rcases slot with ⟨n, hn⟩
      match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    obtain ⟨cA1, trA, hcmA, hblkA, hpcA, hntA, hnpA, h10A, h2A⟩ :=
      run_blk (n := 4) (pc := 0x518) (ops := c1HAddrOvl5Ops)
        (P := fun c => getSReg c .x10 = c1Slot (9 + slot.val) ∧ getSReg c .x2 = c1Sp)
        (by decide) hpcA0 hntA0 hnpA0 hld ⟨List.cons_ne_nil _ _, trivial, trivial, trivial, trivial⟩
        (ev_pop (v := w32 slot.val) <|
         ev_imm (v := w32 slot.val <<< 5) (by sreg) (by change _ <<< _ = _; rw [i64n 5 5]) <|
         ev_addi (v := c1Slot 9) (by sreg) (by decide) <|
         ev_bin (v := c1Slot (9 + slot.val)) (by sreg) (by sreg) hSlotEq <|
         ev_done ⟨by sreg, by sreg⟩)
    have hSlotN := c1Slot_toNat (k := 9 + slot.val) (by lia)
    obtain ⟨trP, cEnd, im1, hcmP, hexP, hpcE, hntE, hnpE, hld1, hag1, hrd1, hspE⟩ :=
      c1_helper_pop_lp_exec cA1 im0 (c1Slot (9 + slot.val)) ws hop
        (by change 2756 ≤ _; lia) (by lia) (by lia) (hpcA.trans (by decide)) hntA hnpA hld h2A h10A
    have hmem1 : C1HelperMem im1 { st with ovl := fun j => if j = slot then ws else st.ovl j } :=
      ⟨fun j => ⟨(c1Slot_agree_ne (by lia) (by lia) (by lia) hag1).trans (hmem.1 j).1,
        (hmem.1 j).2⟩,
       fun j => by
        dsimp only
        by_cases hj : j = slot
        · subst hj
          rw [ite_eq_left rfl]
          exact ⟨hrd1, hop⟩
        · rw [ite_eq_right hj]
          exact ⟨(c1Slot_agree_ne (by lia) (by lia) (fun h => hj (Fin.ext (by lia))) hag1).trans
            (hmem.2 j).1, (hmem.2 j).2⟩⟩
    exact ⟨_, cEnd, im1, by rw [commProj_append, commProj_append, hcmD, hcmA, hcmP]; rfl,
      ct (ct hexD hblkA) hexP, hpcE, hntE, hnpE, hld1, hspE, hmem1,
      h548 im1 (9 + slot.val) (by lia) hag1⟩
  | ldOvl slot =>
    dsimp only [c1HelperStepSpec]
    obtain ⟨trD, cA, hcmD, hexD, hpcA0, hntA0, hnpA0, hspA⟩ :=
      c1_helper_dispatch c0 im0 6#32 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hpc hnt hnp hld hsp
    have hSlotEq : c1Slot 9 + (w32 slot.val <<< 5) = c1Slot (9 + slot.val) := by
      rcases slot with ⟨n, hn⟩
      match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    obtain ⟨cA1, trA, hcmA, hblkA, hpcA, hntA, hnpA, h10A, h2A⟩ :=
      run_blk (n := 4) (pc := 0x508) (ops := c1HAddrOvl6Ops)
        (P := fun c => getSReg c .x10 = c1Slot (9 + slot.val) ∧ getSReg c .x2 = c1Sp)
        (by decide) hpcA0 hntA0 hnpA0 hld ⟨List.cons_ne_nil _ _, trivial, trivial, trivial, trivial⟩
        (ev_pop (v := w32 slot.val) <|
         ev_imm (v := w32 slot.val <<< 5) (by sreg) (by change _ <<< _ = _; rw [i64n 5 5]) <|
         ev_addi (v := c1Slot 9) (by sreg) (by decide) <|
         ev_bin (v := c1Slot (9 + slot.val)) (by sreg) (by sreg) hSlotEq <|
         ev_done ⟨by sreg, by sreg⟩)
    have hSlotN := c1Slot_toNat (k := 9 + slot.val) (by lia)
    obtain ⟨trP, cEnd, hcmP, hexP, hpcE, hntE, hnpE, hspE⟩ :=
      c1_helper_push_dr_exec cA1 im0 (c1Slot (9 + slot.val)) (st.ovl slot) (hmem.2 slot).2
        (by lia) (by lia) (hmem.2 slot).1 (hpcA.trans (by decide)) hntA hnpA hld h2A h10A
    exact ⟨_, cEnd, im0, by rw [commProj_append, commProj_append, hcmD, hcmA, hcmP]; rfl,
      ct (ct hexD hblkA) hexP, hpcE, hntE, hnpE, hld, hspE, hmem, rfl⟩

theorem c1_helper_lp_x13_exec (c0 : CSt) (im0 : Imem) (st0 : C1HelperState) (ra : W32)
    (ops : List C1HelperOp) (hops : ∀ op ∈ ops, op.valid) (hmem0 : C1HelperMem im0 st0)
    (hpc : c0.pc = 0x4f0#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) :
    let (comm, stEnd) := c1HelperLoopSpec st0 ops
    ∃ tr c1 im1,
      commProj tr = comm ∧
      CoreIoExec 1 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
      getSReg c1 .x2 = c1Sp ∧ C1HelperMem im1 stEnd := by
  have h548S : isMegaStackWordAddr 1 (c1Sp + 548#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  let imPro := im0.writeWord ((c1Sp + 548#32).extractLsb' 2 10) ra
  let cPro := { c0 with pc := 0x4f4#32 }
  have hblkPro : CoreIoExec 1 [(0x4f0#32, .pure)]
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg cPro .x13 v) ∧ im = imPro) := by
    apply CoreIoExec.elim_x13
    intro v
    have hspv : getSReg (setSReg c0 .x13 v) .x2 = c1Sp := by
      rw [getSReg_setSReg_ne _ (by decide), hsp]
    have hrav : getSReg (setSReg c0 .x13 v) .x1 = ra := by
      rw [getSReg_setSReg_ne _ (by decide), hra]
    have hpre : MegaBlockPre 1 [(0x4f0, .sw .x1 .x2 548, 4)] (setSReg c0 .x13 v) im0 [] := by
      change isMegaStackWordAddr 1 (getSReg (setSReg c0 .x13 v) .x2 +
        (548 : Int64).toBitVec.setWidth 32) ∧ True
      rw [hspv, i64w 548 548#32]
      exact ⟨h548S, trivial⟩
    have hblk := coreIoExec_of_megaBlock 1 1 0x4f0 [(0x4f0, .sw .x1 .x2 548, 4)] (by decide)
      (setSReg c0 .x13 v) im0 [] hpc hnt hnp hld hpre
    have he := eval_cons (pc := 0x4f0) (sz := 4) (op := .sw .x1 .x2 548) (rest := [])
      (c := setSReg c0 .x13 v) (im := im0) (pops := []) rfl rfl
    rw [he] at hblk
    have hpc4 : (setSReg c0 .x13 v).pc + 4#32 = 0x4f4#32 := by
      rw [setSReg_pc, hpc]
      decide
    exact hblk.conseq (fun _ _ h => h) (fun _ _ h =>
      ⟨⟨v, by rw [h.1]; change { setSReg c0 .x13 v with pc := (setSReg c0 .x13 v).pc + 4#32 } = _
              rw [hpc4, c1_setSReg_with_pc]⟩,
       by rw [h.2.1]; change im0.writeWord ((getSReg (setSReg c0 .x13 v) .x2 +
            (548 : Int64).toBitVec.setWidth 32).extractLsb' 2 10)
            (getSReg (setSReg c0 .x13 v) .x1) = imPro
          rw [hspv, hrav, i64w 548 548#32]⟩)
  have hldPro : MegaImemLoaded 1 imPro := megaImemLoaded_writeWord_stack hld h548S
  have hraPro : imPro.readWord ((c1Sp + 548#32).extractLsb' 2 10) = ra :=
    WordMem.readWord_writeWord_same ..
  have hmemPro : C1HelperMem imPro st0 := by
    have hag : imemAgreeOutside im0 imPro 1017 1018 :=
      imemAgreeOutside_writeWord_addr (a := c1Sp + 548#32) (by decide) (by decide) (by decide)
    have hslot : ∀ k, k ≤ 16 → readWords imPro (c1Slot k) 8 = readWords im0 (c1Slot k) 8 :=
      fun k hk => readWords_eq_of_agreeOutside hag (by rw [c1Slot_toNat hk]; lia)
        (by rw [c1Slot_toNat hk]; lia) (by rw [c1Slot_toNat hk]; lia)
    exact ⟨fun j => ⟨(hslot (5 + j.val) (by lia)).trans (hmem0.1 j).1, (hmem0.1 j).2⟩,
           fun j => ⟨(hslot (9 + j.val) (by lia)).trans (hmem0.2 j).1, (hmem0.2 j).2⟩⟩
  have hloop : ∀ (os : List C1HelperOp) (_ : ∀ o ∈ os, o.valid) (c : CSt) (im : Imem)
      (st : C1HelperState),
      C1HelperMem im st → im.readWord ((c1Sp + 548#32).extractLsb' 2 10) = ra →
      c.pc = 0x4f4#32 → c.trapped = false → c.pendingWb = none →
      MegaImemLoaded 1 im → getSReg c .x2 = c1Sp →
      let (comm, stEnd) := c1HelperLoopSpec st os
      ∃ tr c1 im1,
        commProj tr = comm ∧
        CoreIoExec 1 tr (fun c' im' => (∃ v, c' = setSReg c .x13 v) ∧ im' = im)
          (fun c' im' => c' = c1 ∧ im' = im1 ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
            MegaImemLoaded 1 im') ∧
        c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
        getSReg c1 .x2 = c1Sp ∧ C1HelperMem im1 stEnd := by
    intro os
    induction os with
    | nil =>
      intro _ c im st hm hraM hp hn hnp' hl hsp'
      dsimp only [c1HelperLoopSpec]
      have hP := c1_helper_pop_x13 c im 0#32 hp hn hnp' hl
      let c1 := { setSReg c .x13 0#32 with pc := 0x4f6#32 }
      have hbr := coreIoExec_branch_tgt 1 0x4f6 0 .x13 .x0 78 2 0x544#32 0x4f8#32 (by decide)
        (by decide) (by decide) (by decide) c1 im rfl hn hnp' hl
      have hc0 : branchCond 0 (getSReg c1 .x13) (getSReg c1 .x0) = true := by
        rw [hP.2.2.2.2.1, gr_x0]
        rfl
      let cE0 := { c1 with pc := 0x544#32 }
      have hspE0 : getSReg cE0 .x2 = c1Sp := by
        rw [getSReg_with_pc, hP.2.2.2.2.2 .x2 (by decide), hsp']
      have hbr' : CoreIoExec 1 [(0x4f6#32, .pure)] (fun c' im' => c' = c1 ∧ im' = im)
          (fun c' im' => c' = cE0 ∧ im' = im ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
            MegaImemLoaded 1 im') := by simpa [hc0, cE0] using hbr
      obtain ⟨cE, trE, hcmE, hblkE, hpcE, htrE, hnpE, h1E, h2E⟩ :=
        run_blk (n := 1) (pc := 0x544) (ops := [(0x544, .lw .x1 .x2 548, 4)])
          (P := fun c => getSReg c .x1 = ra ∧ getSReg c .x2 = c1Sp)
          (by decide) (c := cE0) rfl hn hnp' hl
          (by change isLocalWordAddr (getSReg cE0 .x2 + (548 : Int64).toBitVec.setWidth 32) ∧ True
              rw [hspE0, i64w 548 548#32]
              exact ⟨isMegaStackWordAddr_local h548S, trivial⟩)
          (ev_lw hspE0 (i64w 548 548#32) hraM <| ev_done ⟨by sreg, by sreg⟩)
      have hret := coreIoExec_jalr 1 0x548 .x1 (by decide) cE im (hpcE.trans (by decide))
        htrE hnpE hl (by rw [h1E]; exact hraEv)
      exact ⟨_, { cE with pc := getSReg cE .x1 }, im,
        by
          rw [commProj_append, commProj_append, commProj_append, hcmE]
          rfl,
        ct (ct (ct hP.1 hbr') hblkE) hret, h1E, htrE, hnpE, hl,
        by
          rw [getSReg_with_pc]
          exact h2E, hm⟩
    | cons hd tl ih =>
      intro hos c im st hm hraM hp hn hnp' hl hsp'
      rcases hst1 : c1HelperStepSpec st hd with ⟨ops1, st1⟩
      rcases hst2 : c1HelperLoopSpec st1 tl with ⟨ops2, st2⟩
      obtain ⟨tr1, c1, im1, hcm1, hex1, hpc1, hnt1, hnp1, hld1, hsp1, hm1, hra1⟩ := by
        have h := c1_helper_step_exec c im st hd (hos hd List.mem_cons_self) hm hp hn hnp' hl hsp'
        rw [hst1] at h
        exact h
      obtain ⟨tr2, c2, im2, hcm2, hex2, hpc2, hnt2, hnp2, hld2, hsp2, hm2⟩ := by
        have h := ih (fun o ho => hos o (List.mem_cons_of_mem _ ho)) c1 im1 st1 hm1
          (hra1.trans hraM) hpc1 hnt1 hnp1 hld1 hsp1
        rw [hst2] at h
        exact h
      dsimp only [c1HelperLoopSpec]
      rw [hst1]
      dsimp only
      rw [hst2]
      exact ⟨_, c2, im2, by rw [commProj_append, hcm1, hcm2], hex1.trans hex2,
        hpc2, hnt2, hnp2, hld2, hsp2, hm2⟩
  rcases hspec : c1HelperLoopSpec st0 ops with ⟨comm, stEnd⟩
  dsimp only
  obtain ⟨trL, cEnd, imEnd, hcmL, hexL, hrest⟩ := by
    have h := hloop ops hops cPro imPro st0 hmemPro hraPro rfl hnt hnp hldPro
      (by rw [getSReg_with_pc]; exact hsp)
    rw [hspec] at h
    exact h
  exact ⟨_, cEnd, imEnd, by rw [commProj_append, hcmL]; rfl, hblkPro.trans hexL, hrest⟩

theorem c1_helper_lp_exec (c0 : CSt) (im0 : Imem) (st0 : C1HelperState) (ra : W32)
    (ops : List C1HelperOp) (hops : ∀ op ∈ ops, op.valid) (hmem0 : C1HelperMem im0 st0)
    (hpc : c0.pc = 0x4f0#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) :
    let (comm, stEnd) := c1HelperLoopSpec st0 ops
    ∃ tr c1 im1,
      commProj tr = comm ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
      getSReg c1 .x2 = c1Sp ∧ C1HelperMem im1 stEnd := by
  rcases hspec : c1HelperLoopSpec st0 ops with ⟨comm, stEnd⟩
  dsimp only
  obtain ⟨tr, c1, im1, hcm, hex, hrest⟩ := by
    have h := c1_helper_lp_x13_exec c0 im0 st0 ra ops hops hmem0 hpc hnt hnp hld hsp hra hraEv
    rw [hspec] at h
    exact h
  exact ⟨tr, c1, im1, hcm,
    hex.conseq (fun c im h => ⟨⟨_, h.1.trans (c1_setSReg_x13_self _).symm⟩, h.2⟩) (fun _ _ h => h),
    hrest⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
