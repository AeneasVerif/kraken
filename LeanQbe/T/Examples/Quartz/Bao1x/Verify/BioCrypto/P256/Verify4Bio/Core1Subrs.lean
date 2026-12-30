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

/-! ## 1. Core 1 Frame Constants, Basic Subroutines, & `c1_get_x_ptr` -/

def c1Sp : W32 := 0x0dc0#32

def c1Slot (k : Nat) : W32 := w32 (0x0dc0 + 32 * k)

theorem c1Slot_toNat {k : Nat} (hk : k ≤ 16) : (c1Slot k).toNat = 0x0dc0 + 32 * k := by
  unfold c1Slot
  simp only [BitVec.toNat_ofNat]
  omega

theorem c1Sp_add_slot {k : Nat} (hk : k ≤ 16) : c1Sp + w32 (32 * k) = c1Slot k := by
  apply BitVec.eq_of_toNat_eq
  rw [c1Slot_toNat hk]
  unfold c1Sp
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem c1Slot_agree_ne {im0 im1 : Imem} {d k : Nat} (hd : d ≤ 16) (hk : k ≤ 16) (hne : k ≠ d)
    (hag : imemAgreeOutside im0 im1 ((c1Slot d).toNat / 4) ((c1Slot d).toNat / 4 + 8)) :
    readWords im1 (c1Slot k) 8 = readWords im0 (c1Slot k) 8 := by
  have hdN := c1Slot_toNat hd
  have hkN := c1Slot_toNat hk
  exact readWords_eq_of_agreeOutside hag (by omega) (by omega) (by omega)

theorem c1Slot_agree_below {im0 im1 : Imem} {k : Nat} (hk : k ≤ 16)
    (hag : imemAgreeOutside im0 im1 ((c1Sp.toNat - 64) / 4) (c1Sp.toNat / 4)) :
    readWords im1 (c1Slot k) 8 = readWords im0 (c1Slot k) 8 := by
  have hkN := c1Slot_toNat hk
  have hspN : c1Sp.toNat = 0x0dc0 := by decide
  exact readWords_eq_of_agreeOutside hag (by omega) (by omega) (by omega)

private theorem c1_setSReg_x13_comm (c : CSt) {r : Reg}
    (hr : r = .x1 ∨ r = .x10 ∨ r = .x11 ∨ r = .x12) (v1 v2 : W32) :
    setSReg (setSReg c .x13 v1) r v2 = setSReg (setSReg c r v2) .x13 v1 := by
  rcases hr with rfl | rfl | rfl | rfl <;> rfl

private theorem c1_setSReg_with_pc (c : CSt) (r : Reg) (v npc : W32) :
    { setSReg c r v with pc := npc } = setSReg { c with pc := npc } r v := by
  cases r <;> rfl

theorem c1_setSReg_x13_self (c : CSt) : setSReg c .x13 (getSReg c .x13) = c := by
  cases c; rfl

private theorem cert_c1WaitSet :
    decodeMegaBlock 1 0x438 1 = some [(0x438, .imm .addi .x27 .x0 0x40, 4)] := by decide
private theorem cert_c1WaitOp : checkEvWaitAt 1 0x43c .x13 2 = true := by decide
private theorem cert_c1WaitClr : checkEvClrAt 1 0x43e .x27 2 = true := by decide
private theorem cert_c1WaitRet : checkJalrAt 1 0x440 .x1 = true := by decide

private theorem cert_c1AckOps :
    decodeMegaBlock 1 0x444 2 = some [(0x444, .imm .addi .x13 .x0 0x80, 4), (0x448, .evSet .x13,
      2)] := by
  decide
private theorem cert_c1AckRet : checkJalrAt 1 0x44a .x1 = true := by decide

private theorem cert_c1Pop19A :
    decodeMegaBlock 1 0x44c 4 = some (pop8UnrollAOps 0x44c 3) := by decide
private theorem cert_c1Pop19B :
    decodeMegaBlock 1 0x45c 4 = some (pop8UnrollBOps 0x44c 3) := by decide
private theorem cert_c1Pop19Ret : checkJalrAt 1 0x46c .x1 = true := by decide

private theorem cert_c1Pop16A :
    decodeMegaBlock 1 0x470 4 = some (pop8UnrollAOps 0x470 0) := by decide
private theorem cert_c1Pop16B :
    decodeMegaBlock 1 0x480 4 = some (pop8UnrollBOps 0x470 0) := by decide
private theorem cert_c1Pop16Ret : checkJalrAt 1 0x490 .x1 = true := by decide

private theorem cert_c1Push16A :
    decodeMegaBlock 1 0x494 5 = some (push8UnrollAOps 0x494 0) := by decide
private theorem cert_c1Push16B :
    decodeMegaBlock 1 0x4a8 4 = some (push8UnrollBOps 0x494 0) := by decide
private theorem cert_c1Push16Ret : checkJalrAt 1 0x4b4 .x1 = true := by decide

private theorem cert_c1CopyInit :
    decodeMegaBlock 1 0x4b8 1 = some [(0x4b8, .imm .addi .x12 .x0 8, 2)] := by decide
private theorem cert_c1CopyBody :
    decodeMegaBlock 1 0x4ba 5 = some (copyWLoopOps 0x4ba) := by decide
private theorem cert_c1CopyBr : checkBranchAt 1 0x4c4 1 .x12 .x0 (-10) 2 = true := by decide
private theorem cert_c1CopyRet : checkJalrAt 1 0x4c6 .x1 = true := by decide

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
      cert_c1WaitSet cert_c1WaitOp cert_c1WaitClr cert_c1WaitRet (by decide) (by decide) (by decide)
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
    generic_ackEv_exec 1 0x444 0x80 0x80#24 (by decide) cert_c1AckOps cert_c1AckRet (by decide)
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
  generic_pop8_unrolled_exec 1 0x44c 3 cert_c1Pop19A cert_c1Pop19B cert_c1Pop19Ret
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
  generic_pop8_unrolled_exec 1 0x470 0 cert_c1Pop16A cert_c1Pop16B cert_c1Pop16Ret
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
  generic_push8_unrolled_exec 1 0x494 0 cert_c1Push16A cert_c1Push16B cert_c1Push16Ret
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
    generic_copy8_exec 1 0x4b8 cert_c1CopyInit cert_c1CopyBody cert_c1CopyBr cert_c1CopyRet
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

private theorem cert_c1GetXPre : decodeMegaBlock 1 0x4c8 3 = some c1GetXPreOps := by decide
private theorem cert_c1GetXBr : checkBranchAt 1 0x4d0 2 .x13 .x14 14 4 = true := by decide
private theorem cert_c1GetXQ : decodeMegaBlock 1 0x4d4 4 = some c1GetXQOps := by decide
private theorem cert_c1GetXQRet : checkJalrAt 1 0x4dc .x1 = true := by decide
private theorem cert_c1GetXG : decodeMegaBlock 1 0x4de 5 = some c1GetXGOps := by decide
private theorem cert_c1GetXGRet : checkJalrAt 1 0x4ec .x1 = true := by decide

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
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  let idxW : W32 := (cmd.ushiftRight 2) &&& 31#32
  let r0 := evalMegaBlock c1GetXPreOps c0 im0 []
  have hblk0 := coreIoExec_of_megaBlock 1 3 0x4c8 c1GetXPreOps cert_c1GetXPre c0 im0 []
    hpc hnt hnp hld (by simp [c1GetXPreOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblk0
  have hpc0 : r0.1.pc = 0x4d0#32 := by
    rw [show r0.1.pc = c0.pc + w32 (blockBytes c1GetXPreOps) from evalMegaBlock_pc .., hpc]; decide
  have htr0 : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnp0 : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hreg0 : getSReg r0.1 .x13 = idxW ∧ getSReg r0.1 .x14 = 16#32 := by
    simp only [r0, c1GetXPreOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
      h11, show getSReg c0 .x0 = 0#32 from rfl, BitVec.zero_add,
      i64w (31 : Int64) 31#32, i64w (16 : Int64) 16#32, i64n (2 : Int64) 2, idxW, and_self]
  have hfr0 : ∀ r, r ≠ .x13 → r ≠ .x14 → getSReg r0.1 r = getSReg c0 r := fun r h13n h14n => by
    simp only [r0, c1GetXPreOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
      ite_eq_right h13n, ite_eq_right h14n]
  have hbr := coreIoExec_branch_tgt 1 0x4d0 2 .x13 .x14 14 4 0x4de#32 0x4d4#32 cert_c1GetXBr
    (by decide) (by decide) (by decide) r0.1 im0 hpc0 htr0 hnp0 hld
  have hcm0 : commProj (evalMegaBlock c1GetXPreOps c0 im0 []).2.2.2 = [] := rfl
  have hbrCond : branchCond 2 idxW 16#32 = decide (idxW.toNat < 16) := by
    have hlt20 : idxW.toNat < 20 := hidx
    have hEq : idxW = w32 idxW.toNat := BitVec.eq_of_toNat_eq (by simp)
    have hcases : idxW.toNat = 0 ∨ idxW.toNat = 1 ∨ idxW.toNat = 2 ∨ idxW.toNat = 3 ∨
        idxW.toNat = 4 ∨ idxW.toNat = 5 ∨ idxW.toNat = 6 ∨ idxW.toNat = 7 ∨
        idxW.toNat = 8 ∨ idxW.toNat = 9 ∨ idxW.toNat = 10 ∨ idxW.toNat = 11 ∨
        idxW.toNat = 12 ∨ idxW.toNat = 13 ∨ idxW.toNat = 14 ∨ idxW.toNat = 15 ∨
        idxW.toNat = 16 ∨ idxW.toNat = 17 ∨ idxW.toNat = 18 ∨ idxW.toNat = 19 := by omega
    rw [hEq]
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      <;>
      rw [h] <;> rfl
  by_cases hlt : idxW.toNat < 16
  · have hc : branchCond 2 (getSReg r0.1 .x13) (getSReg r0.1 .x14) = true := by
      rw [hreg0.1, hreg0.2, hbrCond]; exact decide_eq_true hlt
    let cG := { r0.1 with pc := 0x4de#32 }
    have hbr' : CoreIoExec 1 [(0x4d0#32, .pure)] (fun c im => c = r0.1 ∧ im = im0)
        (fun c im => c = cG ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) := by simpa [hc, cG] using hbr
    let rG := evalMegaBlock c1GetXGOps cG im0 []
    have hblkG := coreIoExec_of_megaBlock 1 5 0x4de c1GetXGOps cert_c1GetXG cG im0 []
      rfl htr0 hnp0 hld (by simp [c1GetXGOps, MegaBlockPre, MegaMiniPre])
    dsimp only at hblkG
    have hpcG : rG.1.pc = 0x4ec#32 := by
      dsimp only [rG]; rw [evalMegaBlock_pc]; rfl
    have h11G : getSReg rG.1 .x11 = w32 (0x08c4 + 32 * idxW.toNat) := by
      simp only [rG, c1GetXGOps, evalMegaBlock, execMegaMini, evalMegaImmOp, evalMegaBinOp,
        getSReg_with_pc, cG, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw13,
        reduceCtorEq, ↓reduceIte, hreg0.1, i64n (5 : Int64) 5]
      have hbase : ((0x4de#32 + 2#32 + 2#32 : W32) + ((0 : Int64).toBitVec.setWidth 32 <<< 12) +
          (994 : Int64).toBitVec.setWidth 32) = 0x08c4#32 := rfl
      rw [hbase]
      have hEq : idxW = w32 idxW.toNat := BitVec.eq_of_toNat_eq (by simp)
      have hcases : idxW.toNat = 0 ∨ idxW.toNat = 1 ∨ idxW.toNat = 2 ∨ idxW.toNat = 3 ∨
          idxW.toNat = 4 ∨ idxW.toNat = 5 ∨ idxW.toNat = 6 ∨ idxW.toNat = 7 ∨
          idxW.toNat = 8 ∨ idxW.toNat = 9 ∨ idxW.toNat = 10 ∨ idxW.toNat = 11 ∨
          idxW.toNat = 12 ∨ idxW.toNat = 13 ∨ idxW.toNat = 14 ∨ idxW.toNat = 15 := by omega
      rw [hEq]
      rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        rw [h] <;> rfl
    have hfrG : ∀ r, r ≠ .x11 → r ≠ .x13 → getSReg rG.1 r = getSReg r0.1 r := fun r h11n h13n => by
      simp only [rG, c1GetXGOps, evalMegaBlock, execMegaMini, getSReg_with_pc, cG,
        getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw13,
        ite_eq_right h11n, ite_eq_right h13n]
    have hret := coreIoExec_jalr 1 0x4ec .x1 cert_c1GetXGRet rG.1 im0 hpcG
      ((evalMegaBlock_trapped ..).trans htr0) ((evalMegaBlock_pendingWb ..).trans hnp0) hld
      (by rw [hfrG .x1 (by decide) (by decide), hfr0 .x1 (by decide) (by decide), hra]; exact hraEv)
    have hcmG : commProj (evalMegaBlock c1GetXGOps cG im0 []).2.2.2 = [] := rfl
    refine ⟨_, { rG.1 with pc := getSReg rG.1 .x1 }, ?_,
      ((hblk0.trans (hbr'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hblkG.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hret.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
      by rw [hfrG .x1 (by decide) (by decide), hfr0 .x1 (by decide) (by decide), hra],
      (evalMegaBlock_trapped ..).trans htr0, (evalMegaBlock_pendingWb ..).trans hnp0,
      by rw [getSReg_with_pc, h11G, ite_eq_left hlt],
      by rw [getSReg_with_pc, hfrG .x2 (by decide) (by decide), hfr0 .x2 (by decide) (by decide),
        hsp],
      fun r h11n h13n h14n => by rw [getSReg_with_pc, hfrG r h11n h13n, hfr0 r h13n h14n]⟩
    simp only [commProj_append, hcm0, hcmG, commProj, BioIoOp.isComm, Bool.false_eq_true,
      ↓reduceIte, List.append_nil]
  · have hc : branchCond 2 (getSReg r0.1 .x13) (getSReg r0.1 .x14) = false := by
      rw [hreg0.1, hreg0.2, hbrCond]; exact decide_eq_false hlt
    let cQ := { r0.1 with pc := 0x4d4#32 }
    have hbr' : CoreIoExec 1 [(0x4d0#32, .pure)] (fun c im => c = r0.1 ∧ im = im0)
        (fun c im => c = cQ ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) := by simpa [hc, cQ] using hbr
    let rQ := evalMegaBlock c1GetXQOps cQ im0 []
    have hblkQ := coreIoExec_of_megaBlock 1 4 0x4d4 c1GetXQOps cert_c1GetXQ cQ im0 []
      rfl htr0 hnp0 hld (by simp [c1GetXQOps, MegaBlockPre, MegaMiniPre])
    dsimp only at hblkQ
    have hpcQ : rQ.1.pc = 0x4dc#32 := by
      dsimp only [rQ]; rw [evalMegaBlock_pc]; rfl
    have h11Q : getSReg rQ.1 .x11 = c1Slot (5 + (idxW.toNat - 16)) := by
      have hsp0 : getSReg r0.1 .x2 = c1Sp := (hfr0 .x2 (by decide) (by decide)).trans hsp
      simp only [rQ, c1GetXQOps, evalMegaBlock, execMegaMini, evalMegaImmOp, evalMegaBinOp,
        getSReg_with_pc, cQ, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw13,
        reduceCtorEq, ↓reduceIte, hreg0.1, hsp0, i64n (5 : Int64) 5]
      have hEq : idxW = w32 idxW.toNat := BitVec.eq_of_toNat_eq (by simp)
      have hcases : idxW.toNat = 16 ∨ idxW.toNat = 17 ∨ idxW.toNat = 18 ∨ idxW.toNat = 19 := by
        have : idxW.toNat < 20 := hidx; omega
      rw [hEq]
      rcases hcases with h | h | h | h <;> rw [h] <;> rfl
    have hfrQ : ∀ r, r ≠ .x11 → r ≠ .x13 → getSReg rQ.1 r = getSReg r0.1 r := fun r h11n h13n => by
      simp only [rQ, c1GetXQOps, evalMegaBlock, execMegaMini, getSReg_with_pc, cQ,
        getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw13,
        ite_eq_right h11n, ite_eq_right h13n]
    have hret := coreIoExec_jalr 1 0x4dc .x1 cert_c1GetXQRet rQ.1 im0 hpcQ
      ((evalMegaBlock_trapped ..).trans htr0) ((evalMegaBlock_pendingWb ..).trans hnp0) hld
      (by rw [hfrQ .x1 (by decide) (by decide), hfr0 .x1 (by decide) (by decide), hra]; exact hraEv)
    have hcmQ : commProj (evalMegaBlock c1GetXQOps cQ im0 []).2.2.2 = [] := rfl
    refine ⟨_, { rQ.1 with pc := getSReg rQ.1 .x1 }, ?_,
      ((hblk0.trans (hbr'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hblkQ.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hret.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
      by rw [hfrQ .x1 (by decide) (by decide), hfr0 .x1 (by decide) (by decide), hra],
      (evalMegaBlock_trapped ..).trans htr0, (evalMegaBlock_pendingWb ..).trans hnp0,
      by rw [getSReg_with_pc, h11Q, ite_eq_right hlt],
      by rw [getSReg_with_pc, hfrQ .x2 (by decide) (by decide), hfr0 .x2 (by decide) (by decide),
        hsp],
      fun r h11n h13n h14n => by rw [getSReg_with_pc, hfrQ r h11n h13n, hfr0 r h13n h14n]⟩
    simp only [commProj_append, hcm0, hcmQ, commProj, BioIoOp.isComm, Bool.false_eq_true,
      ↓reduceIte, List.append_nil]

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

private theorem cert_c1HPro :
    decodeMegaBlock 1 0x4f0 1 = some [(0x4f0, .sw .x1 .x2 548, 4)] := by decide
private theorem cert_c1HPop :
    decodeMegaBlock 1 0x4f4 1 = some [(0x4f4, .fifoPop .x13 0, 2)] := by decide
private theorem cert_c1HBr0 : checkBranchAt 1 0x4f6 0 .x13 .x0 78 2 = true := by decide
private theorem cert_c1HDec1 :
    decodeMegaBlock 1 0x4f8 1 = some [(0x4f8, .imm .addi .x13 .x13 (-1), 2)] := by decide
private theorem cert_c1HBr1 : checkBranchAt 1 0x4fa 0 .x13 .x0 68 2 = true := by decide
private theorem cert_c1HDec3 :
    decodeMegaBlock 1 0x4fc 1 = some [(0x4fc, .imm .addi .x13 .x13 (-2), 2)] := by decide
private theorem cert_c1HBr3 : checkBranchAt 1 0x4fe 0 .x13 .x0 54 2 = true := by decide
private theorem cert_c1HDec4 :
    decodeMegaBlock 1 0x500 1 = some [(0x500, .imm .addi .x13 .x13 (-1), 2)] := by decide
private theorem cert_c1HBr4 : checkBranchAt 1 0x502 0 .x13 .x0 34 2 = true := by decide
private theorem cert_c1HDec5 :
    decodeMegaBlock 1 0x504 1 = some [(0x504, .imm .addi .x13 .x13 (-1), 2)] := by decide
private theorem cert_c1HBr5 : checkBranchAt 1 0x506 0 .x13 .x0 18 2 = true := by decide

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

private theorem cert_c1HOvl6 : decodeMegaBlock 1 0x508 4 = some c1HAddrOvl6Ops := by decide
private theorem cert_c1HAckJ : checkJalAt 1 0x510 .x1 (-204) 2 = true := by decide
private theorem cert_c1HPushJ : checkJalAt 1 0x512 .x1 (-126) 2 = true := by decide
private theorem cert_c1HWaitJ : checkJalAt 1 0x514 .x1 (-220) 2 = true := by decide
private theorem cert_c1HBack1 : checkJalAt 1 0x516 .x0 (-34) 2 = true := by decide
private theorem cert_c1HOvl5 : decodeMegaBlock 1 0x518 4 = some c1HAddrOvl5Ops := by decide
private theorem cert_c1HPopJ : checkJalAt 1 0x520 .x1 (-176) 2 = true := by decide
private theorem cert_c1HBack2 : checkJalAt 1 0x522 .x0 (-46) 2 = true := by decide
private theorem cert_c1HConst : decodeMegaBlock 1 0x524 5 = some c1HAddrConstOps := by decide
private theorem cert_c1HConstJ : checkJalAt 1 0x532 .x0 (-34) 2 = true := by decide
private theorem cert_c1HXq : decodeMegaBlock 1 0x534 4 = some c1HAddrXqOps := by decide
private theorem cert_c1HXqJ : checkJalAt 1 0x53c .x0 (-28) 2 = true := by decide
private theorem cert_c1HMulJ : checkJalAt 1 0x53e .x1 (-806) 2 = true := by decide
private theorem cert_c1HMulWaitJ : checkJalAt 1 0x540 .x1 (-264) 2 = true := by decide
private theorem cert_c1HBack3 : checkJalAt 1 0x542 .x0 (-78) 2 = true := by decide
private theorem cert_c1HEpi :
    decodeMegaBlock 1 0x544 1 = some [(0x544, .lw .x1 .x2 548, 4)] := by decide
private theorem cert_c1HRet : checkJalrAt 1 0x548 .x1 = true := by decide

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
  have hj1 := coreIoExec_jal_tgt 1 0x510 .x1 (-204) 2 0x444#32 0x512#32 cert_c1HAckJ
    (by decide) (by decide) (by decide) c0 im0 hpc hnt hnp hld
  let cJ1 := { setSReg c0 .x1 0x512#32 with pc := 0x444#32 }
  obtain ⟨trA, cA, hcmA, hexA, hpcA, hntA, hnpA, hfrA⟩ :=
    c1_ack_c0_exec cJ1 im0 0x512#32 rfl hnt hnp hld
      (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  have h10A : getSReg cA .x10 = srcPtr := by
    rw [hfrA .x10 (by decide), getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h10]
  have hspA : getSReg cA .x2 = c1Sp := by
    rw [hfrA .x2 (by decide), getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hsp]
  have hj2 := coreIoExec_jal_tgt 1 0x512 .x1 (-126) 2 0x494#32 0x514#32 cert_c1HPushJ
    (by decide) (by decide) (by decide) cA im0 hpcA hntA hnpA hld
  let cJ2 := { setSReg cA .x1 0x514#32 with pc := 0x494#32 }
  obtain ⟨trP, cP, hcmP, hexP, hpcP, hntP, hnpP, hfrP⟩ :=
    c1_push8_x16_exec cJ2 im0 srcPtr 0x514#32 ws hwsLen rfl hntA hnpA hld
      (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h10A]) hs4 hsHi hsRd
  have hspP : getSReg cP .x2 = c1Sp := by
    rw [hfrP .x2 (by decide), getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hspA]
  have hj3 := coreIoExec_jal_tgt 1 0x514 .x1 (-220) 2 0x438#32 0x516#32 cert_c1HWaitJ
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
    refine (CoreIoExec.exists_elim (P := fun v c im => c = setSReg cW .x13 v ∧ im = im0) fun v =>
      ?_).conseq
      (fun c im ⟨⟨v, hv⟩, him⟩ => ⟨v, hv, him⟩) (fun _ _ h => h)
    have hjb := coreIoExec_jal_tgt 1 0x516 .x0 (-34) 2 0x4f4#32 0x518#32 cert_c1HBack1
      (by decide) (by decide) (by decide) (setSReg cW .x13 v) im0 hpcW hntW hnpW hld
    refine hjb.conseq (fun _ _ h => h) (fun c im ⟨hc, him, _, _, _⟩ => ⟨⟨v, ?_⟩, him⟩)
    rw [hc, c1_setSReg_with_pc]
    rfl
  refine ⟨_, { cW with pc := 0x4f4#32 }, ?_,
    ((((hj1.trans (hexA.conseq (fun c im h => ⟨⟨_, h.1.trans (c1_setSReg_x13_self _).symm⟩, h.2.1⟩)
      (fun _ _ h => h))).trans
      (hj2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexP.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hj3.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      ((hexW.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)).trans hjBack),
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
  have hj1 := coreIoExec_jal_tgt 1 0x520 .x1 (-176) 2 0x470#32 0x522#32 cert_c1HPopJ
    (by decide) (by decide) (by decide) c0 im0 hpc hnt hnp hld
  let cJ1 := { setSReg c0 .x1 0x522#32 with pc := 0x470#32 }
  obtain ⟨trP, cP, im1, hcmP, hexP, hpcP, hntP, hnpP, hld1, hag1, hrd1, hfrP⟩ :=
    c1_pop8_x16_exec cJ1 im0 dstPtr 0x522#32 ws hwsLen rfl hnt hnp hld
      (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h10]) hdLo hd4 hdHi
  have hspP : getSReg cP .x2 = c1Sp := by
    rw [hfrP .x2, getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hsp]
  have hj2 := coreIoExec_jal_tgt 1 0x522 .x0 (-46) 2 0x4f4#32 0x524#32 cert_c1HBack2
    (by decide) (by decide) (by decide) cP im1 hpcP hntP hnpP hld1
  refine ⟨_, { cP with pc := 0x4f4#32 }, im1, ?_,
    (hj1.trans (hexP.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hj2.conseq (fun c im h => ⟨h.1, h.2.1⟩)
        (fun c im h => ⟨⟨_, h.1.trans (c1_setSReg_x13_self _).symm⟩, h.2.1⟩)),
    rfl, hntP, hnpP, hld1, hag1, hrd1, hspP⟩
  simp only [commProj_append, hcmP, commProj, BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte,
    List.nil_append, List.append_nil]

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
  let popOps : List (Nat × MegaMiniOp × Nat) := [(0x4f4, .fifoPop .x13 0, 2)]
  have hex : CoreIoExec 1 [(0x4f4#32, .fifoPop 0 opW)]
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => c = { setSReg c0 .x13 opW with pc := 0x4f6#32 } ∧ im = im0 ∧
        c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
    refine (CoreIoExec.exists_elim (P := fun v c im => c = setSReg c0 .x13 v ∧ im = im0) fun v =>
      ?_).conseq
      (fun c im ⟨⟨v, hv⟩, him⟩ => ⟨v, hv, him⟩) (fun _ _ h => h)
    have hblk := coreIoExec_of_megaBlock 1 1 0x4f4 popOps cert_c1HPop (setSReg c0 .x13 v) im0 [opW]
      hpc hnt hnp hld (by simp [popOps, MegaBlockPre, MegaMiniPre])
    dsimp only [popOps, evalMegaBlock, execMegaMini, List.headD_cons] at hblk
    have hpc2 : (setSReg c0 .x13 v).pc + 2#32 = 0x4f6#32 :=
      by rw [show (setSReg c0 .x13 v).pc = 0x4f4#32 from hpc]; decide
    have hss : setSReg (setSReg c0 .x13 v) .x13 opW = setSReg c0 .x13 opW := by
      cases c0; rfl
    rw [hpc2, hss] at hblk
    exact hblk
  exact ⟨hex, rfl, hnt, hnp, by rw [getSReg_with_pc, getSReg_setSReg_same _ hw13],
    fun r hr => by rw [getSReg_with_pc, getSReg_setSReg_ne _ (Ne.symm hr)]⟩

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
  have hStepBr : ∀ (pc : Nat) (ofs : Int64) (tgt fall : W32) (c : CSt) (v : W32),
      checkBranchAt 1 pc 0 .x13 .x0 ofs 2 = true →
      w32 pc + 2#32 = fall → w32 pc + ofs.toBitVec.setWidth 32 = tgt →
      tgt &&& ~~~1#32 = tgt →
      c.pc = w32 pc → c.trapped = false → c.pendingWb = none → getSReg c .x13 = v →
      CoreIoExec 1 [(w32 pc, .pure)] (fun c' im' => c' = c ∧ im' = im0)
        (fun c' im' => c' = { c with pc := if v = 0#32 then tgt else fall } ∧ im' = im0 ∧
          c'.trapped = false ∧ c'.pendingWb = none ∧ MegaImemLoaded 1 im') := by
    intro pc ofs tgt fall c v hchk hf ht hte hp hn hnp' h13
    have hb := coreIoExec_branch_tgt 1 pc 0 .x13 .x0 ofs 2 tgt fall hchk hf ht hte c im0 hp hn hnp'
      hld
    have hc : branchCond 0 (getSReg c .x13) (getSReg c .x0) = decide (v = 0#32) := by
      rw [h13, show getSReg c .x0 = 0#32 from rfl]; rfl
    simpa [hc] using hb
  have hStepDec : ∀ (pc : Nat) (imm : Int64) (nextPc v v' : W32) (c : CSt),
      decodeMegaBlock 1 pc 1 = some [(pc, .imm .addi .x13 .x13 imm, 2)] →
      w32 pc + 2#32 = nextPc → v + imm.toBitVec.setWidth 32 = v' →
      c.pc = w32 pc → c.trapped = false → c.pendingWb = none → getSReg c .x13 = v →
      CoreIoExec 1 [(w32 pc, .pure)] (fun c' im' => c' = c ∧ im' = im0)
        (fun c' im' => c' = { setSReg c .x13 v' with pc := nextPc } ∧ im' = im0 ∧
          c'.trapped = false ∧ c'.pendingWb = none ∧ MegaImemLoaded 1 im') := by
    intro pc imm nextPc v v' c hcert hnp2 hval hp hn hnp' h13
    have hb := coreIoExec_of_megaBlock 1 1 pc [(pc, .imm .addi .x13 .x13 imm, 2)] hcert c im0 []
      hp hn hnp' hld (by simp [MegaBlockPre, MegaMiniPre])
    dsimp only [evalMegaBlock, execMegaMini, evalMegaImmOp] at hb
    rw [hp, hnp2, h13, hval] at hb
    exact hb
  have hP := c1_helper_pop_x13 c0 im0 opW hpc hnt hnp hld
  have hsp1 : getSReg { setSReg c0 .x13 opW with pc := 0x4f6#32 } .x2 = c1Sp :=
    (hP.2.2.2.2.2 .x2 (by decide)).trans hsp
  have h13_1 : getSReg { setSReg c0 .x13 opW with pc := 0x4f6#32 } .x13 = opW := hP.2.2.2.2.1
  rcases hopW with rfl | rfl | rfl | rfl | rfl
  · let c1 := { setSReg c0 .x13 1#32 with pc := 0x4f6#32 }
    have hb0 : CoreIoExec 1 [(0x4f6#32, .pure)] (fun c im => c = c1 ∧ im = im0)
        (fun c im => c = { c1 with pc := 0x4f8#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
      simpa using hStepBr 0x4f6 78 0x544#32 0x4f8#32 c1 1#32 cert_c1HBr0 (by decide) (by decide)
        (by decide) rfl hnt hnp h13_1
    have hd1 := hStepDec 0x4f8 (-1) 0x4fa#32 1#32 0#32 { c1 with pc := 0x4f8#32 } cert_c1HDec1
      (by decide) rfl rfl hnt hnp h13_1
    let c2 := { setSReg { c1 with pc := 0x4f8#32 } .x13 0#32 with pc := 0x4fa#32 }
    have hb1 : CoreIoExec 1 [(0x4fa#32, .pure)] (fun c im => c = c2 ∧ im = im0)
        (fun c im => c = { c2 with pc := 0x53e#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
      simpa using hStepBr 0x4fa 68 0x53e#32 0x4fc#32 c2 0#32 cert_c1HBr1 (by decide) (by decide)
        (by decide) rfl hnt hnp (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw13])
    refine ⟨_, { c2 with pc := 0x53e#32 }, rfl,
      ((hP.1.trans (hb0.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hd1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hb1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
      rfl, hnt, hnp, by rw [getSReg_with_pc, getSReg_with_pc,
        getSReg_setSReg_ne _ (by decide)]; exact hsp1⟩
  · let c1 := { setSReg c0 .x13 3#32 with pc := 0x4f6#32 }
    have hb0 : CoreIoExec 1 [(0x4f6#32, .pure)] (fun c im => c = c1 ∧ im = im0)
        (fun c im => c = { c1 with pc := 0x4f8#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
      simpa using hStepBr 0x4f6 78 0x544#32 0x4f8#32 c1 3#32 cert_c1HBr0 (by decide) (by decide)
        (by decide) rfl hnt hnp h13_1
    have hd1 := hStepDec 0x4f8 (-1) 0x4fa#32 3#32 2#32 { c1 with pc := 0x4f8#32 } cert_c1HDec1
      (by decide) rfl rfl hnt hnp h13_1
    let c2 := { setSReg { c1 with pc := 0x4f8#32 } .x13 2#32 with pc := 0x4fa#32 }
    have hb1 : CoreIoExec 1 [(0x4fa#32, .pure)] (fun c im => c = c2 ∧ im = im0)
        (fun c im => c = { c2 with pc := 0x4fc#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
      simpa using hStepBr 0x4fa 68 0x53e#32 0x4fc#32 c2 2#32 cert_c1HBr1 (by decide) (by decide)
        (by decide) rfl hnt hnp (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw13])
    have hd3 := hStepDec 0x4fc (-2) 0x4fe#32 2#32 0#32 { c2 with pc := 0x4fc#32 } cert_c1HDec3
      (by decide) rfl rfl hnt hnp (by rw [getSReg_with_pc, getSReg_with_pc,
        getSReg_setSReg_same _ hw13])
    let c3 := { setSReg { c2 with pc := 0x4fc#32 } .x13 0#32 with pc := 0x4fe#32 }
    have hb3 : CoreIoExec 1 [(0x4fe#32, .pure)] (fun c im => c = c3 ∧ im = im0)
        (fun c im => c = { c3 with pc := 0x534#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
      simpa using hStepBr 0x4fe 54 0x534#32 0x500#32 c3 0#32 cert_c1HBr3 (by decide) (by decide)
        (by decide) rfl hnt hnp (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw13])
    refine ⟨_, { c3 with pc := 0x534#32 }, rfl,
      ((((hP.1.trans (hb0.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hd1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hb1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hd3.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hb3.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
      rfl, hnt, hnp, by simp only [c3, c2, getSReg_with_pc,
        getSReg_setSReg_ne _ (by decide : Reg.x13 ≠ .x2)]; exact hsp1⟩
  · let c1 := { setSReg c0 .x13 4#32 with pc := 0x4f6#32 }
    have hb0 : CoreIoExec 1 [(0x4f6#32, .pure)] (fun c im => c = c1 ∧ im = im0)
        (fun c im => c = { c1 with pc := 0x4f8#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
      simpa using hStepBr 0x4f6 78 0x544#32 0x4f8#32 c1 4#32 cert_c1HBr0 (by decide) (by decide)
        (by decide) rfl hnt hnp h13_1
    have hd1 := hStepDec 0x4f8 (-1) 0x4fa#32 4#32 3#32 { c1 with pc := 0x4f8#32 } cert_c1HDec1
      (by decide) rfl rfl hnt hnp h13_1
    let c2 := { setSReg { c1 with pc := 0x4f8#32 } .x13 3#32 with pc := 0x4fa#32 }
    have hb1 : CoreIoExec 1 [(0x4fa#32, .pure)] (fun c im => c = c2 ∧ im = im0)
        (fun c im => c = { c2 with pc := 0x4fc#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
      simpa using hStepBr 0x4fa 68 0x53e#32 0x4fc#32 c2 3#32 cert_c1HBr1 (by decide) (by decide)
        (by decide) rfl hnt hnp (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw13])
    have hd3 := hStepDec 0x4fc (-2) 0x4fe#32 3#32 1#32 { c2 with pc := 0x4fc#32 } cert_c1HDec3
      (by decide) rfl rfl hnt hnp (by rw [getSReg_with_pc, getSReg_with_pc,
        getSReg_setSReg_same _ hw13])
    let c3 := { setSReg { c2 with pc := 0x4fc#32 } .x13 1#32 with pc := 0x4fe#32 }
    have hb3 : CoreIoExec 1 [(0x4fe#32, .pure)] (fun c im => c = c3 ∧ im = im0)
        (fun c im => c = { c3 with pc := 0x500#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
      simpa using hStepBr 0x4fe 54 0x534#32 0x500#32 c3 1#32 cert_c1HBr3 (by decide) (by decide)
        (by decide) rfl hnt hnp (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw13])
    have hd4 := hStepDec 0x500 (-1) 0x502#32 1#32 0#32 { c3 with pc := 0x500#32 } cert_c1HDec4
      (by decide) rfl rfl hnt hnp (by rw [getSReg_with_pc, getSReg_with_pc,
        getSReg_setSReg_same _ hw13])
    let c4 := { setSReg { c3 with pc := 0x500#32 } .x13 0#32 with pc := 0x502#32 }
    have hb4 : CoreIoExec 1 [(0x502#32, .pure)] (fun c im => c = c4 ∧ im = im0)
        (fun c im => c = { c4 with pc := 0x524#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
      simpa using hStepBr 0x502 34 0x524#32 0x504#32 c4 0#32 cert_c1HBr4 (by decide) (by decide)
        (by decide) rfl hnt hnp (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw13])
    refine ⟨_, { c4 with pc := 0x524#32 }, rfl,
      ((((((hP.1.trans (hb0.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hd1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hb1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hd3.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hb3.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hd4.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hb4.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
      rfl, hnt, hnp, by simp only [c4, c3, c2, getSReg_with_pc,
        getSReg_setSReg_ne _ (by decide : Reg.x13 ≠ .x2)]; exact hsp1⟩
  · let c1 := { setSReg c0 .x13 5#32 with pc := 0x4f6#32 }
    have hb0 : CoreIoExec 1 [(0x4f6#32, .pure)] (fun c im => c = c1 ∧ im = im0)
        (fun c im => c = { c1 with pc := 0x4f8#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
      simpa using hStepBr 0x4f6 78 0x544#32 0x4f8#32 c1 5#32 cert_c1HBr0 (by decide) (by decide)
        (by decide) rfl hnt hnp h13_1
    have hd1 := hStepDec 0x4f8 (-1) 0x4fa#32 5#32 4#32 { c1 with pc := 0x4f8#32 } cert_c1HDec1
      (by decide) rfl rfl hnt hnp h13_1
    let c2 := { setSReg { c1 with pc := 0x4f8#32 } .x13 4#32 with pc := 0x4fa#32 }
    have hb1 : CoreIoExec 1 [(0x4fa#32, .pure)] (fun c im => c = c2 ∧ im = im0)
        (fun c im => c = { c2 with pc := 0x4fc#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
      simpa using hStepBr 0x4fa 68 0x53e#32 0x4fc#32 c2 4#32 cert_c1HBr1 (by decide) (by decide)
        (by decide) rfl hnt hnp (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw13])
    have hd3 := hStepDec 0x4fc (-2) 0x4fe#32 4#32 2#32 { c2 with pc := 0x4fc#32 } cert_c1HDec3
      (by decide) rfl rfl hnt hnp (by rw [getSReg_with_pc, getSReg_with_pc,
        getSReg_setSReg_same _ hw13])
    let c3 := { setSReg { c2 with pc := 0x4fc#32 } .x13 2#32 with pc := 0x4fe#32 }
    have hb3 : CoreIoExec 1 [(0x4fe#32, .pure)] (fun c im => c = c3 ∧ im = im0)
        (fun c im => c = { c3 with pc := 0x500#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
      simpa using hStepBr 0x4fe 54 0x534#32 0x500#32 c3 2#32 cert_c1HBr3 (by decide) (by decide)
        (by decide) rfl hnt hnp (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw13])
    have hd4 := hStepDec 0x500 (-1) 0x502#32 2#32 1#32 { c3 with pc := 0x500#32 } cert_c1HDec4
      (by decide) rfl rfl hnt hnp (by rw [getSReg_with_pc, getSReg_with_pc,
        getSReg_setSReg_same _ hw13])
    let c4 := { setSReg { c3 with pc := 0x500#32 } .x13 1#32 with pc := 0x502#32 }
    have hb4 : CoreIoExec 1 [(0x502#32, .pure)] (fun c im => c = c4 ∧ im = im0)
        (fun c im => c = { c4 with pc := 0x504#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
      simpa using hStepBr 0x502 34 0x524#32 0x504#32 c4 1#32 cert_c1HBr4 (by decide) (by decide)
        (by decide) rfl hnt hnp (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw13])
    have hd5 := hStepDec 0x504 (-1) 0x506#32 1#32 0#32 { c4 with pc := 0x504#32 } cert_c1HDec5
      (by decide) rfl rfl hnt hnp (by rw [getSReg_with_pc, getSReg_with_pc,
        getSReg_setSReg_same _ hw13])
    let c5 := { setSReg { c4 with pc := 0x504#32 } .x13 0#32 with pc := 0x506#32 }
    have hb5 : CoreIoExec 1 [(0x506#32, .pure)] (fun c im => c = c5 ∧ im = im0)
        (fun c im => c = { c5 with pc := 0x518#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
      simpa using hStepBr 0x506 18 0x518#32 0x508#32 c5 0#32 cert_c1HBr5 (by decide) (by decide)
        (by decide) rfl hnt hnp (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw13])
    refine ⟨_, { c5 with pc := 0x518#32 }, rfl,
      ((((((((hP.1.trans (hb0.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hd1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hb1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hd3.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hb3.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hd4.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hb4.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hd5.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hb5.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
      rfl, hnt, hnp, by simp only [c5, c4, c3, c2, getSReg_with_pc,
        getSReg_setSReg_ne _ (by decide : Reg.x13 ≠ .x2)]; exact hsp1⟩
  · let c1 := { setSReg c0 .x13 6#32 with pc := 0x4f6#32 }
    have hb0 : CoreIoExec 1 [(0x4f6#32, .pure)] (fun c im => c = c1 ∧ im = im0)
        (fun c im => c = { c1 with pc := 0x4f8#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
      simpa using hStepBr 0x4f6 78 0x544#32 0x4f8#32 c1 6#32 cert_c1HBr0 (by decide) (by decide)
        (by decide) rfl hnt hnp h13_1
    have hd1 := hStepDec 0x4f8 (-1) 0x4fa#32 6#32 5#32 { c1 with pc := 0x4f8#32 } cert_c1HDec1
      (by decide) rfl rfl hnt hnp h13_1
    let c2 := { setSReg { c1 with pc := 0x4f8#32 } .x13 5#32 with pc := 0x4fa#32 }
    have hb1 : CoreIoExec 1 [(0x4fa#32, .pure)] (fun c im => c = c2 ∧ im = im0)
        (fun c im => c = { c2 with pc := 0x4fc#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
      simpa using hStepBr 0x4fa 68 0x53e#32 0x4fc#32 c2 5#32 cert_c1HBr1 (by decide) (by decide)
        (by decide) rfl hnt hnp (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw13])
    have hd3 := hStepDec 0x4fc (-2) 0x4fe#32 5#32 3#32 { c2 with pc := 0x4fc#32 } cert_c1HDec3
      (by decide) rfl rfl hnt hnp (by rw [getSReg_with_pc, getSReg_with_pc,
        getSReg_setSReg_same _ hw13])
    let c3 := { setSReg { c2 with pc := 0x4fc#32 } .x13 3#32 with pc := 0x4fe#32 }
    have hb3 : CoreIoExec 1 [(0x4fe#32, .pure)] (fun c im => c = c3 ∧ im = im0)
        (fun c im => c = { c3 with pc := 0x500#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
      simpa using hStepBr 0x4fe 54 0x534#32 0x500#32 c3 3#32 cert_c1HBr3 (by decide) (by decide)
        (by decide) rfl hnt hnp (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw13])
    have hd4 := hStepDec 0x500 (-1) 0x502#32 3#32 2#32 { c3 with pc := 0x500#32 } cert_c1HDec4
      (by decide) rfl rfl hnt hnp (by rw [getSReg_with_pc, getSReg_with_pc,
        getSReg_setSReg_same _ hw13])
    let c4 := { setSReg { c3 with pc := 0x500#32 } .x13 2#32 with pc := 0x502#32 }
    have hb4 : CoreIoExec 1 [(0x502#32, .pure)] (fun c im => c = c4 ∧ im = im0)
        (fun c im => c = { c4 with pc := 0x504#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
      simpa using hStepBr 0x502 34 0x524#32 0x504#32 c4 2#32 cert_c1HBr4 (by decide) (by decide)
        (by decide) rfl hnt hnp (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw13])
    have hd5 := hStepDec 0x504 (-1) 0x506#32 2#32 1#32 { c4 with pc := 0x504#32 } cert_c1HDec5
      (by decide) rfl rfl hnt hnp (by rw [getSReg_with_pc, getSReg_with_pc,
        getSReg_setSReg_same _ hw13])
    let c5 := { setSReg { c4 with pc := 0x504#32 } .x13 1#32 with pc := 0x506#32 }
    have hb5 : CoreIoExec 1 [(0x506#32, .pure)] (fun c im => c = c5 ∧ im = im0)
        (fun c im => c = { c5 with pc := 0x508#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
      simpa using hStepBr 0x506 18 0x518#32 0x508#32 c5 1#32 cert_c1HBr5 (by decide) (by decide)
        (by decide) rfl hnt hnp (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw13])
    refine ⟨_, { c5 with pc := 0x508#32 }, rfl,
      ((((((((hP.1.trans (hb0.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hd1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hb1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hd3.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hb3.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hd4.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hb4.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hd5.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hb5.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
      rfl, hnt, hnp, by simp only [c5, c4, c3, c2, getSReg_with_pc,
        getSReg_setSReg_ne _ (by decide : Reg.x13 ≠ .x2)]; exact hsp1⟩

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
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have h548 : ∀ (im' : Imem) (d : Nat), d ≤ 16 →
      imemAgreeOutside im0 im' ((c1Slot d).toNat / 4) ((c1Slot d).toNat / 4 + 8) →
      im'.readWord ((c1Sp + 548#32).extractLsb' 2 10) =
        im0.readWord ((c1Sp + 548#32).extractLsb' 2 10) := fun im' d hd hag => by
    have hdN := c1Slot_toNat hd
    apply hag
    right
    have h1 : ((c1Sp + 548#32).extractLsb' 2 10).toNat = 1017 := by decide
    omega
  cases op with
  | mul aHi b =>
    rcases hop with ⟨haL, hbL⟩
    dsimp only [c1HelperStepSpec]
    obtain ⟨trD, cM0, hcmD, hexD, hpcM0, hntM0, hnpM0, hspM0⟩ :=
      c1_helper_dispatch c0 im0 1#32 (Or.inl rfl) hpc hnt hnp hld hsp
    have hjM := coreIoExec_jal_tgt 1 0x53e .x1 (-806) 2 0x218#32 0x540#32 cert_c1HMulJ
      (by decide) (by decide) (by decide) cM0 im0 hpcM0 hntM0 hnpM0 hld
    let cMJ := { setSReg cM0 .x1 0x540#32 with pc := 0x218#32 }
    obtain ⟨trM, cM, im1, hcmM, hexM, hpcM, hntM, hnpM, hld1, hag1, _, hspM⟩ :=
      fe_mul_2c_slave_exec true cMJ im0 aHi b c1Sp 0x540#32 haL hbL rfl hntM0 hnpM0 hld
        (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hspM0])
        (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1])
        (by decide) (by decide) (by decide) (by decide)
    have hjW := coreIoExec_jal_tgt 1 0x540 .x1 (-264) 2 0x438#32 0x542#32 cert_c1HMulWaitJ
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
      refine (CoreIoExec.exists_elim (P := fun v c im => c = setSReg cW .x13 v ∧ im = im1) fun v =>
        ?_).conseq
        (fun c im ⟨⟨v, hv⟩, him⟩ => ⟨v, hv, him⟩) (fun _ _ h => h)
      have hjb := coreIoExec_jal_tgt 1 0x542 .x0 (-78) 2 0x4f4#32 0x544#32 cert_c1HBack3
        (by decide) (by decide) (by decide) (setSReg cW .x13 v) im1 hpcW hntW hnpW hld1
      refine hjb.conseq (fun _ _ h => h) (fun c im ⟨hc, him, _, _, _⟩ => ⟨⟨v, ?_⟩, him⟩)
      rw [hc, c1_setSReg_with_pc]; rfl
    have hmem1 : C1HelperMem im1 st :=
      ⟨fun j => ⟨(c1Slot_agree_below (by omega) hag1).trans (hmem.1 j).1, (hmem.1 j).2⟩,
       fun j => ⟨(c1Slot_agree_below (by omega) hag1).trans (hmem.2 j).1, (hmem.2 j).2⟩⟩
    have h548' : im1.readWord ((c1Sp + 548#32).extractLsb' 2 10) =
        im0.readWord ((c1Sp + 548#32).extractLsb' 2 10) :=
      hag1 _ (Or.inr (by decide))
    refine ⟨_, { cW with pc := 0x4f4#32 }, im1, ?_,
      (((hexD.trans (hjM.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hexM.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hjW.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        ((hexW.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)).trans hjB),
      rfl, hntW, hnpW, hld1, hspW, hmem1, h548'⟩
    simp only [commProj_append, hcmD, hcmM, hcmW, slaveFid, slaveAck, commProj, BioIoOp.isComm,
      Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil, List.append_assoc]
  | stXq idx ws =>
    dsimp only [c1HelperStepSpec]
    obtain ⟨trD, cA, hcmD, hexD, hpcA0, hntA0, hnpA0, hspA⟩ :=
      c1_helper_dispatch c0 im0 3#32 (Or.inr (Or.inl rfl)) hpc hnt hnp hld hsp
    let rA := evalMegaBlock c1HAddrXqOps cA im0 [w32 idx.val]
    have hblkA := coreIoExec_of_megaBlock 1 4 0x534 c1HAddrXqOps cert_c1HXq cA im0 [w32 idx.val]
      hpcA0 hntA0 hnpA0 hld (by simp [c1HAddrXqOps, MegaBlockPre, MegaMiniPre])
    dsimp only at hblkA
    have hpcA : rA.1.pc = 0x53c#32 := by
      rw [show rA.1.pc = cA.pc + w32 (blockBytes c1HAddrXqOps) from evalMegaBlock_pc ..,
        hpcA0]; decide
    have h10A : getSReg rA.1 .x10 = c1Slot (5 + idx.val) := by
      simp only [rA, c1HAddrXqOps, evalMegaBlock, execMegaMini, evalMegaImmOp, evalMegaBinOp,
        getSReg_with_pc, List.headD_cons, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw13,
        reduceCtorEq, ↓reduceIte, hspA, i64n (5 : Int64) 5,
        show (160 : Int64).toBitVec.setWidth 32 = 160#32 from rfl]
      rcases idx with ⟨n, hn⟩
      match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    have h2A : getSReg rA.1 .x2 = c1Sp := by
      simp only [rA, c1HAddrXqOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hspA]
    have hjP := coreIoExec_jal_tgt 1 0x53c .x0 (-28) 2 0x520#32 0x53e#32 cert_c1HXqJ
      (by decide) (by decide) (by decide) rA.1 im0 hpcA
      ((evalMegaBlock_trapped ..).trans hntA0) ((evalMegaBlock_pendingWb ..).trans hnpA0) hld
    have hSlotN := c1Slot_toNat (k := 5 + idx.val) (by omega)
    obtain ⟨trP, cEnd, im1, hcmP, hexP, hpcE, hntE, hnpE, hld1, hag1, hrd1, hspE⟩ :=
      c1_helper_pop_lp_exec { rA.1 with pc := 0x520#32 } im0 (c1Slot (5 + idx.val)) ws hop
        (by change 2756 ≤ _; omega) (by omega) (by omega) rfl
        ((evalMegaBlock_trapped ..).trans hntA0) ((evalMegaBlock_pendingWb ..).trans hnpA0) hld h2A
        (by rw [getSReg_with_pc]; exact h10A)
    have hmem1 : C1HelperMem im1 { st with tblXQ := fun j => if j = idx then ws else st.tblXQ j } :=
      by
      refine ⟨fun j => ?_, fun j => ?_⟩
      · dsimp only
        by_cases hj : j = idx
        · subst hj; rw [ite_eq_left rfl]; exact ⟨hrd1, hop⟩
        · rw [ite_eq_right hj]
          have hne : 5 + j.val ≠ 5 + idx.val := by intro h; exact hj (Fin.ext (by omega))
          exact ⟨(c1Slot_agree_ne (by omega) (by omega) hne hag1).trans (hmem.1 j).1, (hmem.1 j).2⟩
      · exact ⟨(c1Slot_agree_ne (by omega) (by omega) (by omega) hag1).trans (hmem.2 j).1,
          (hmem.2 j).2⟩
    have hcmA : commProj (evalMegaBlock c1HAddrXqOps cA im0 [w32 idx.val]).2.2.2 =
        [.fifoPop 0 (w32 idx.val)] := rfl
    refine ⟨_, cEnd, im1, ?_,
      ((hexD.trans (hblkA.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hjP.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hexP.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
      hpcE, hntE, hnpE, hld1, hspE, hmem1, h548 im1 (5 + idx.val) (by omega) hag1⟩
    simp only [commProj_append, hcmD, hcmA, hcmP, commProj, BioIoOp.isComm, Bool.false_eq_true,
      ↓reduceIte, List.nil_append, List.append_nil, List.cons_append]
  | ldConst cid =>
    dsimp only [c1HelperStepSpec]
    obtain ⟨trD, cA, hcmD, hexD, hpcA0, hntA0, hnpA0, hspA⟩ :=
      c1_helper_dispatch c0 im0 4#32 (Or.inr (Or.inr (Or.inl rfl))) hpc hnt hnp hld hsp
    let rA := evalMegaBlock c1HAddrConstOps cA im0 [w32 cid.val]
    have hblkA := coreIoExec_of_megaBlock 1 5 0x524 c1HAddrConstOps cert_c1HConst cA im0
      [w32 cid.val]
      hpcA0 hntA0 hnpA0 hld (by simp [c1HAddrConstOps, MegaBlockPre, MegaMiniPre])
    dsimp only at hblkA
    have hpcA : rA.1.pc = 0x532#32 := by
      rw [show rA.1.pc = cA.pc + w32 (blockBytes c1HAddrConstOps) from evalMegaBlock_pc ..,
        hpcA0]; decide
    have h10A : getSReg rA.1 .x10 = w32 (0x0824 + 32 * cid.val) := by
      simp only [rA, c1HAddrConstOps, evalMegaBlock, execMegaMini, evalMegaImmOp, evalMegaBinOp,
        getSReg_with_pc, hpcA0, List.headD_cons, getSReg_setSReg_ite _ hw10,
          getSReg_setSReg_ite _ hw13,
        reduceCtorEq, ↓reduceIte, i64n (5 : Int64) 5]
      rcases cid with ⟨n, hn⟩
      match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
    have h2A : getSReg rA.1 .x2 = c1Sp := by
      simp only [rA, c1HAddrConstOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hspA]
    have hjP := coreIoExec_jal_tgt 1 0x532 .x0 (-34) 2 0x510#32 0x534#32 cert_c1HConstJ
      (by decide) (by decide) (by decide) rA.1 im0 hpcA
      ((evalMegaBlock_trapped ..).trans hntA0) ((evalMegaBlock_pendingWb ..).trans hnpA0) hld
    have hcLen : (c1P0ConstWords cid).length = 8 := by
      rw [← c1_rodata_p0_const hld cid, readWords_length]
    have hcAddr : (w32 (0x0824 + 32 * cid.val)).toNat = 0x0824 + 32 * cid.val := by
      simp only [BitVec.toNat_ofNat]; have := cid.isLt; omega
    obtain ⟨trP, cEnd, hcmP, hexP, hpcE, hntE, hnpE, hspE⟩ :=
      c1_helper_push_dr_exec { rA.1 with pc := 0x510#32 } im0 (w32 (0x0824 + 32 * cid.val))
        (c1P0ConstWords cid) hcLen (by rw [hcAddr]; omega) (by rw [hcAddr]; have := cid.isLt; omega)
        (c1_rodata_p0_const hld cid) rfl ((evalMegaBlock_trapped ..).trans hntA0)
        ((evalMegaBlock_pendingWb ..).trans hnpA0) hld h2A (by rw [getSReg_with_pc]; exact h10A)
    have hcmA : commProj (evalMegaBlock c1HAddrConstOps cA im0 [w32 cid.val]).2.2.2 =
        [.fifoPop 0 (w32 cid.val)] := rfl
    refine ⟨_, cEnd, im0, ?_,
      ((hexD.trans (hblkA.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hjP.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hexP.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
      hpcE, hntE, hnpE, hld, hspE, hmem, rfl⟩
    simp only [commProj_append, hcmD, hcmA, hcmP, commProj, BioIoOp.isComm, Bool.false_eq_true,
      ↓reduceIte, List.nil_append, List.cons_append, List.append_assoc]
  | stOvl slot ws =>
    dsimp only [c1HelperStepSpec]
    obtain ⟨trD, cA, hcmD, hexD, hpcA0, hntA0, hnpA0, hspA⟩ :=
      c1_helper_dispatch c0 im0 5#32 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hpc hnt hnp hld hsp
    let rA := evalMegaBlock c1HAddrOvl5Ops cA im0 [w32 slot.val]
    have hblkA := coreIoExec_of_megaBlock 1 4 0x518 c1HAddrOvl5Ops cert_c1HOvl5 cA im0
      [w32 slot.val]
      hpcA0 hntA0 hnpA0 hld (by simp [c1HAddrOvl5Ops, MegaBlockPre, MegaMiniPre])
    dsimp only at hblkA
    have hpcA : rA.1.pc = 0x520#32 := by
      rw [show rA.1.pc = cA.pc + w32 (blockBytes c1HAddrOvl5Ops) from evalMegaBlock_pc ..,
        hpcA0]; decide
    have h10A : getSReg rA.1 .x10 = c1Slot (9 + slot.val) := by
      simp only [rA, c1HAddrOvl5Ops, evalMegaBlock, execMegaMini, evalMegaImmOp, evalMegaBinOp,
        getSReg_with_pc, List.headD_cons, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw13,
        reduceCtorEq, ↓reduceIte, hspA, i64n (5 : Int64) 5,
        show (288 : Int64).toBitVec.setWidth 32 = 288#32 from rfl]
      rcases slot with ⟨n, hn⟩
      match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    have h2A : getSReg rA.1 .x2 = c1Sp := by
      simp only [rA, c1HAddrOvl5Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hspA]
    have hSlotN := c1Slot_toNat (k := 9 + slot.val) (by omega)
    obtain ⟨trP, cEnd, im1, hcmP, hexP, hpcE, hntE, hnpE, hld1, hag1, hrd1, hspE⟩ :=
      c1_helper_pop_lp_exec rA.1 im0 (c1Slot (9 + slot.val)) ws hop
        (by change 2756 ≤ _; omega) (by omega) (by omega) hpcA
        ((evalMegaBlock_trapped ..).trans hntA0) ((evalMegaBlock_pendingWb ..).trans hnpA0) hld h2A
          h10A
    have hmem1 : C1HelperMem im1 { st with ovl := fun j => if j = slot then ws else st.ovl j } := by
      refine ⟨fun j => ?_, fun j => ?_⟩
      · exact ⟨(c1Slot_agree_ne (by omega) (by omega) (by omega) hag1).trans (hmem.1 j).1,
          (hmem.1 j).2⟩
      · dsimp only
        by_cases hj : j = slot
        · subst hj; rw [ite_eq_left rfl]; exact ⟨hrd1, hop⟩
        · rw [ite_eq_right hj]
          have hne : 9 + j.val ≠ 9 + slot.val := by intro h; exact hj (Fin.ext (by omega))
          exact ⟨(c1Slot_agree_ne (by omega) (by omega) hne hag1).trans (hmem.2 j).1, (hmem.2 j).2⟩
    have hcmA : commProj (evalMegaBlock c1HAddrOvl5Ops cA im0 [w32 slot.val]).2.2.2 =
        [.fifoPop 0 (w32 slot.val)] := rfl
    refine ⟨_, cEnd, im1, ?_,
      (hexD.trans (hblkA.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hexP.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
      hpcE, hntE, hnpE, hld1, hspE, hmem1, h548 im1 (9 + slot.val) (by omega) hag1⟩
    simp only [commProj_append, hcmD, hcmA, hcmP, List.cons_append, List.nil_append]
  | ldOvl slot =>
    dsimp only [c1HelperStepSpec]
    obtain ⟨trD, cA, hcmD, hexD, hpcA0, hntA0, hnpA0, hspA⟩ :=
      c1_helper_dispatch c0 im0 6#32 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hpc hnt hnp hld hsp
    let rA := evalMegaBlock c1HAddrOvl6Ops cA im0 [w32 slot.val]
    have hblkA := coreIoExec_of_megaBlock 1 4 0x508 c1HAddrOvl6Ops cert_c1HOvl6 cA im0
      [w32 slot.val]
      hpcA0 hntA0 hnpA0 hld (by simp [c1HAddrOvl6Ops, MegaBlockPre, MegaMiniPre])
    dsimp only at hblkA
    have hpcA : rA.1.pc = 0x510#32 := by
      rw [show rA.1.pc = cA.pc + w32 (blockBytes c1HAddrOvl6Ops) from evalMegaBlock_pc ..,
        hpcA0]; decide
    have h10A : getSReg rA.1 .x10 = c1Slot (9 + slot.val) := by
      simp only [rA, c1HAddrOvl6Ops, evalMegaBlock, execMegaMini, evalMegaImmOp, evalMegaBinOp,
        getSReg_with_pc, List.headD_cons, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw13,
        reduceCtorEq, ↓reduceIte, hspA, i64n (5 : Int64) 5,
        show (288 : Int64).toBitVec.setWidth 32 = 288#32 from rfl]
      rcases slot with ⟨n, hn⟩
      match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    have h2A : getSReg rA.1 .x2 = c1Sp := by
      simp only [rA, c1HAddrOvl6Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hspA]
    have hSlotN := c1Slot_toNat (k := 9 + slot.val) (by omega)
    obtain ⟨trP, cEnd, hcmP, hexP, hpcE, hntE, hnpE, hspE⟩ :=
      c1_helper_push_dr_exec rA.1 im0 (c1Slot (9 + slot.val)) (st.ovl slot) (hmem.2 slot).2
        (by omega) (by omega) (hmem.2 slot).1 hpcA
        ((evalMegaBlock_trapped ..).trans hntA0) ((evalMegaBlock_pendingWb ..).trans hnpA0) hld h2A
          h10A
    have hcmA : commProj (evalMegaBlock c1HAddrOvl6Ops cA im0 [w32 slot.val]).2.2.2 =
        [.fifoPop 0 (w32 slot.val)] := rfl
    refine ⟨_, cEnd, im0, ?_,
      (hexD.trans (hblkA.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hexP.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
      hpcE, hntE, hnpE, hld, hspE, hmem, rfl⟩
    simp only [commProj_append, hcmD, hcmA, hcmP, List.nil_append, List.cons_append,
      List.append_assoc]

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
  have hw1 : isWritableSReg .x1 = true := by decide
  have h548S : isMegaStackWordAddr 1 (c1Sp + 548#32) := by
    refine ⟨?_, ?_, ?_⟩ <;> decide
  let proOps : List (Nat × MegaMiniOp × Nat) := [(0x4f0, .sw .x1 .x2 548, 4)]
  let imPro := im0.writeWord ((c1Sp + 548#32).extractLsb' 2 10) ra
  let cPro := { c0 with pc := 0x4f4#32 }
  have hblkPro : CoreIoExec 1 [(0x4f0#32, .pure)]
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg cPro .x13 v) ∧ im = imPro) := by
    refine (CoreIoExec.exists_elim (P := fun v c im => c = setSReg c0 .x13 v ∧ im = im0)
      fun v => ?_).conseq (fun c im ⟨⟨v, hv⟩, him⟩ => ⟨v, hv, him⟩) (fun _ _ h => h)
    have hspv : getSReg (setSReg c0 .x13 v) .x2 = c1Sp := by
      rw [getSReg_setSReg_ne _ (by decide), hsp]
    have hrav : getSReg (setSReg c0 .x13 v) .x1 = ra := by
      rw [getSReg_setSReg_ne _ (by decide), hra]
    have hblk := coreIoExec_of_megaBlock 1 1 0x4f0 proOps cert_c1HPro (setSReg c0 .x13 v) im0 []
      hpc hnt hnp hld (by simp [proOps, MegaBlockPre, MegaMiniPre, hspv, h548S])
    dsimp only [proOps, evalMegaBlock, execMegaMini] at hblk
    have hpc4 : (setSReg c0 .x13 v).pc + 4#32 = 0x4f4#32 := by
      rw [show (setSReg c0 .x13 v).pc = 0x4f0#32 from hpc]; decide
    rw [hpc4, hspv, hrav] at hblk
    refine hblk.conseq (fun _ _ h => h) (fun c im ⟨hc, him, _, _, _⟩ => ⟨⟨v, ?_⟩, him⟩)
    rw [hc, c1_setSReg_with_pc]
  have hldPro : MegaImemLoaded 1 imPro := megaImemLoaded_writeWord_stack hld h548S
  have hraPro : imPro.readWord ((c1Sp + 548#32).extractLsb' 2 10) = ra :=
    WordMem.readWord_writeWord_same ..
  have hmemPro : C1HelperMem imPro st0 := by
    have hag : imemAgreeOutside im0 imPro 1017 1018 :=
      imemAgreeOutside_writeWord_addr (a := c1Sp + 548#32) (by decide) (by decide) (by decide)
    have hslot : ∀ k, k ≤ 16 → readWords imPro (c1Slot k) 8 = readWords im0 (c1Slot k) 8 :=
      fun k hk => readWords_eq_of_agreeOutside hag (by rw [c1Slot_toNat hk]; omega)
        (by rw [c1Slot_toNat hk]; omega) (by rw [c1Slot_toNat hk]; omega)
    exact ⟨fun j => ⟨(hslot (5 + j.val) (by omega)).trans (hmem0.1 j).1, (hmem0.1 j).2⟩,
           fun j => ⟨(hslot (9 + j.val) (by omega)).trans (hmem0.2 j).1, (hmem0.2 j).2⟩⟩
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
      have hbr := coreIoExec_branch_tgt 1 0x4f6 0 .x13 .x0 78 2 0x544#32 0x4f8#32 cert_c1HBr0
        (by decide) (by decide) (by decide) c1 im rfl hn hnp' hl
      have hc0 : branchCond 0 (getSReg c1 .x13) (getSReg c1 .x0) = true := by
        rw [hP.2.2.2.2.1, show getSReg c1 .x0 = 0#32 from rfl]; rfl
      let cE0 := { c1 with pc := 0x544#32 }
      have hspE0 : getSReg cE0 .x2 = c1Sp := by
        rw [getSReg_with_pc, hP.2.2.2.2.2 .x2 (by decide), hsp']
      have hbr' : CoreIoExec 1 [(0x4f6#32, .pure)] (fun c' im' => c' = c1 ∧ im' = im)
          (fun c' im' => c' = cE0 ∧ im' = im ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
            MegaImemLoaded 1 im') := by simpa [hc0, cE0] using hbr
      let epiOps : List (Nat × MegaMiniOp × Nat) := [(0x544, .lw .x1 .x2 548, 4)]
      let rE := evalMegaBlock epiOps cE0 im []
      have hblkE := coreIoExec_of_megaBlock 1 1 0x544 epiOps cert_c1HEpi cE0 im [] rfl hn hnp' hl
        (by simp [epiOps, MegaBlockPre, MegaMiniPre, hspE0, isMegaStackWordAddr_local h548S])
      dsimp only at hblkE
      have hpcE : rE.1.pc = 0x548#32 := by
        rw [show rE.1.pc = cE0.pc + w32 (blockBytes epiOps) from evalMegaBlock_pc ..]
        dsimp only [cE0]; decide
      have h1E : getSReg rE.1 .x1 = ra := by
        simp only [rE, epiOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_same _ hw1, hspE0, i64w (548 : Int64) 548#32, hraM]
      have h2E : getSReg rE.1 .x2 = c1Sp := by
        simp only [rE, epiOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte, hspE0]
      have hret := coreIoExec_jalr 1 0x548 .x1 cert_c1HRet rE.1 im hpcE
        ((evalMegaBlock_trapped ..).trans hn) ((evalMegaBlock_pendingWb ..).trans hnp') hl
        (by rw [h1E]; exact hraEv)
      have hcmE : commProj (evalMegaBlock epiOps cE0 im []).2.2.2 = [] := rfl
      refine ⟨_, { rE.1 with pc := getSReg rE.1 .x1 }, im, ?_,
        ((hP.1.trans (hbr'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
          (hblkE.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
          (hret.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
        h1E, (evalMegaBlock_trapped ..).trans hn, (evalMegaBlock_pendingWb ..).trans hnp', hl,
        by rw [getSReg_with_pc]; exact h2E, hm⟩
      simp only [commProj_append, hcmE, commProj, BioIoOp.isComm, Bool.false_eq_true,
        ↓reduceIte, List.append_nil]
    | cons hd tl ih =>
      intro hos c im st hm hraM hp hn hnp' hl hsp'
      rcases hst1 : c1HelperStepSpec st hd with ⟨ops1, st1⟩
      rcases hst2 : c1HelperLoopSpec st1 tl with ⟨ops2, st2⟩
      obtain ⟨tr1, c1, im1, hcm1, hex1, hpc1, hnt1, hnp1, hld1, hsp1, hm1, hra1⟩ := by
        have h := c1_helper_step_exec c im st hd (hos hd List.mem_cons_self) hm hp hn hnp' hl hsp'
        rw [hst1] at h; exact h
      obtain ⟨tr2, c2, im2, hcm2, hex2, hpc2, hnt2, hnp2, hld2, hsp2, hm2⟩ := by
        have h := ih (fun o ho => hos o (List.mem_cons_of_mem _ ho)) c1 im1 st1 hm1
          (hra1.trans hraM) hpc1 hnt1 hnp1 hld1 hsp1
        rw [hst2] at h; exact h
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
    rw [hspec] at h; exact h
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
    rw [hspec] at h; exact h
  exact ⟨tr, c1, im1, hcm,
    hex.conseq (fun c im h => ⟨⟨_, h.1.trans (c1_setSReg_x13_self _).symm⟩, h.2⟩) (fun _ _ h => h),
    hrest⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
