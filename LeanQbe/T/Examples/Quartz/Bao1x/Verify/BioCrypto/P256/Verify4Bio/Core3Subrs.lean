/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.CommonSubrs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.SharedMulSlaveRun

/-!
# Core 3 Helpers & CIOS Mod-`N` Multiplier (`P256.Verify4Bio.Core3ModN`)

Exact `CoreIoExec 3` proofs for Core 3 (`p256_verify_mega_c3`) utility, FIFO/event, and
mod-`n256` CIOS Montgomery multiplication routines:
1. `c3_wait_c2` (`0x970`), `c3_ack_c2` (`0x97c`), `c3_pop8_x17` (`0x990`), `c3_push8_x17` (`0x9a0`),
   `c3_mul_drain` (`0x984`).
2. `c3_copy_w` (`0x228`), `c3_sub8` (`0x238`), `c3_red_once` (`0x264`).
3. `fe_mul_mod_n` (`0x288..0x378`) proving exact equality with `ordMontMul` via `ciosModN_spec`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_length readWords_append readWords_getElem imemAgreeOutside
   readWords_eq_of_agreeOutside)
open Kraken.RISCV

@[expose] public section

private theorem mp0 {cid c im p} : MegaBlockPre cid [] c im p = True := rfl
private theorem mpC {cid pc op sz r c im p} :
    MegaBlockPre cid ((pc, op, sz) :: r) c im p =
      (MegaMiniPre cid op c p ∧
       let q := execMegaMini op sz c im p
       MegaBlockPre cid r q.1 q.2.1 q.2.2.1) := rfl
private theorem mpB {cid b d r1 r2 c p} : MegaMiniPre cid (.bin b d r1 r2) c p = True := rfl
private theorem mpI {cid i d r1 v c p} : MegaMiniPre cid (.imm i d r1 v) c p = True := rfl
private theorem mpL {cid d b o c p} :
    MegaMiniPre cid (.lw d b o) c p = isLocalWordAddr (getSReg c b + o.toBitVec.setWidth 32) :=
  rfl
private theorem mpS {cid s b o c p} :
    MegaMiniPre cid (.sw s b o) c p =
      isMegaStackWordAddr cid (getSReg c b + o.toBitVec.setWidth 32) := rfl
private theorem ev0 {c im p} : evalMegaBlock [] c im p = (c, im, p, []) := rfl
private theorem evC {pc op sz r c im p} :
    evalMegaBlock ((pc, op, sz) :: r) c im p =
      let q := execMegaMini op sz c im p
      let t := evalMegaBlock r q.1 q.2.1 q.2.2.1
      (t.1, t.2.1, t.2.2.1, (w32 pc, q.2.2.2) :: t.2.2.2) := rfl
private theorem exB {b d r1 r2 sz c im p} :
    execMegaMini (.bin b d r1 r2) sz c im p =
      ({ setSReg c d (evalMegaBinOp b (getSReg c r1) (getSReg c r2))
         with pc := c.pc + w32 sz }, im, p, .pure) := rfl
private theorem exI {i d r1 v sz c im p} :
    execMegaMini (.imm i d r1 v) sz c im p =
      ({ setSReg c d (evalMegaImmOp c.pc i (getSReg c r1) v)
         with pc := c.pc + w32 sz }, im, p, .pure) := rfl
private theorem exL {d b o sz c im p} :
    execMegaMini (.lw d b o) sz c im p =
      ({ setSReg c d (im.readWord ((getSReg c b + o.toBitVec.setWidth 32).extractLsb' 2 10))
         with pc := c.pc + w32 sz }, im, p, .pure) := rfl
private theorem exS {s b o sz c im p} :
    execMegaMini (.sw s b o) sz c im p =
      ({ c with pc := c.pc + w32 sz },
       im.writeWord ((getSReg c b + o.toBitVec.setWidth 32).extractLsb' 2 10) (getSReg c s),
       p, .pure) := rfl
private theorem ebA {a b} : evalMegaBinOp .add a b = a + b := rfl
private theorem ebS {a b} : evalMegaBinOp .sub a b = a - b := rfl
private theorem ebU {a b} : evalMegaBinOp .sltu a b = (if a.ult b then 1#32 else 0#32) := rfl
private theorem eiA {pc a v} : evalMegaImmOp pc .addi a v = a + v.toBitVec.setWidth 32 := rfl


def c3RelI64 (tgt pc : Nat) : Int64 := Int64.ofNat tgt - Int64.ofNat pc

private theorem c3_getSReg_x0 (c : CSt) : getSReg c .x0 = 0#32 := rfl

private theorem c3_w32_add_neg1 (n : Nat) :
    w32 (n + 1) + (-1 : Int64).toBitVec.setWidth 32 = w32 n := by
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  rw [hm1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  lia

private theorem c3_setSReg_x13_comm (c : CSt) (r : Reg) (v1 v2 : W32) (hr : r ≠ .x13) :
    setSReg (setSReg c .x13 v1) r v2 = setSReg (setSReg c r v2) .x13 v1 := by
  cases c; cases r <;> try exact absurd rfl hr
  all_goals rfl

/-! ## 1. CommonSubrs Instantiations (`0x970`, `0x97c`, `0x990`, `0x9a0`, `0x228`) & `c3_mul_drain`
-/

private theorem cert_c3WaitSet :
    decodeMegaBlock 3 0x970 1 = some [(0x970, .imm .addi .x27 .x0 0x100, 4)] := by decide
private theorem cert_c3WaitOp : checkEvWaitAt 3 0x974 .x13 2 = true := by decide
private theorem cert_c3WaitClr : checkEvClrAt 3 0x976 .x27 2 = true := by decide
private theorem cert_c3WaitRet : checkJalrAt 3 0x978 .x1 = true := by decide

private theorem cert_c3AckOps :
    decodeMegaBlock 3 0x97c 2 =
      some [(0x97c, .imm .addi .x13 .x0 0x200, 4), (0x980, .evSet .x13, 2)] := by decide
private theorem cert_c3AckRet : checkJalrAt 3 0x982 .x1 = true := by decide

private theorem cert_c3Pop17Init :
    decodeMegaBlock 3 0x990 1 = some [(0x990, .imm .addi .x11 .x0 8, 2)] := by decide
private theorem cert_c3Pop17Body :
    decodeMegaBlock 3 0x992 4 = some (pop8LoopOps 0x992 1) := by decide
private theorem cert_c3Pop17Br : checkBranchAt 3 0x99a 1 .x11 .x0 (-8) 2 = true := by decide
private theorem cert_c3Pop17Ret : checkJalrAt 3 0x99c .x1 = true := by decide

private theorem cert_c3Push17Init :
    decodeMegaBlock 3 0x9a0 1 = some [(0x9a0, .imm .addi .x11 .x0 8, 2)] := by decide
private theorem cert_c3Push17Body :
    decodeMegaBlock 3 0x9a2 4 = some (push8LoopOps 0x9a2 1) := by decide
private theorem cert_c3Push17Br : checkBranchAt 3 0x9aa 1 .x11 .x0 (-8) 2 = true := by decide
private theorem cert_c3Push17Ret : checkJalrAt 3 0x9ac .x1 = true := by decide

private theorem cert_c3CopyBody :
    decodeMegaBlock 3 0x228 5 = some (copyWLoopOps 0x228) := by decide
private theorem cert_c3CopyBr : checkBranchAt 3 0x232 1 .x12 .x0 (-10) 2 = true := by decide
private theorem cert_c3CopyRet : checkJalrAt 3 0x234 .x1 = true := by decide

theorem c3_wait_c2_exec (c0 : CSt) (im0 : Imem) (ra : W32)
    (hpc : c0.pc = 0x970#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0) (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) :
    ∃ tr c1,
      commProj tr = [.evWait 0x100#32, .evClr 0x100#24] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => (∃ v, c = setSReg c1 .x13 v) ∧ im = im0) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      ∀ reg, reg ≠ .x27 → reg ≠ .x13 → getSReg c1 reg = getSReg c0 reg := by
  obtain ⟨c1, hex, hrest⟩ :=
    generic_waitEv_exec 3 0x970 0x100 0x100#24 (by decide) (by decide) (by decide)
      cert_c3WaitSet cert_c3WaitOp cert_c3WaitClr cert_c3WaitRet (by decide) (by decide) (by decide)
      c0 im0 ra hpc hnt hnp hld hra hraEv
  exact ⟨_, c1, rfl, hex, hrest⟩

theorem c3_ack_c2_exec (c0 : CSt) (im0 : Imem) (ra : W32)
    (hpc : c0.pc = 0x97c#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0) (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) :
    ∃ tr c1,
      commProj tr = [.evSet 0x200#24] ∧
      CoreIoExec 3 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      ∀ reg, reg ≠ .x13 → getSReg c1 reg = getSReg c0 reg := by
  obtain ⟨c1, hex, hrest⟩ :=
    generic_ackEv_exec 3 0x97c 0x200 0x200#24 (by decide) cert_c3AckOps cert_c3AckRet
      (by decide) c0 im0 ra hpc hnt hnp hld hra hraEv
  exact ⟨_, c1, rfl, hex, hrest⟩

private theorem c3_setSReg_x13_self (c : CSt) : setSReg c .x13 (getSReg c .x13) = c := by
  cases c; rfl

theorem c3_pop8_x17_exec (c0 : CSt) (im0 : Imem) (dstPtr ra : W32) (ws : L32)
    (hwsLen : ws.length = 8) (hpc : c0.pc = 0x990#32)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 3 im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) (h10 : getSReg c0 .x10 = dstPtr)
    (hdLo : megaImageBytes 3 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000) :
    ∃ tr c1 im1,
      commProj tr = ws.map (.fifoPop 1) ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = ws ∧
      ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x13 → getSReg c1 reg = getSReg c0 reg := by
  obtain ⟨c1, im1, hex, hrest⟩ :=
    generic_pop8_loop_exec 3 0x990 1 cert_c3Pop17Init cert_c3Pop17Body cert_c3Pop17Br
      cert_c3Pop17Ret
      (by decide) (by decide) (by decide) (by decide) (by decide)
      c0 im0 dstPtr ra ws hwsLen hpc hnt hnp hld hra hraEv h10 hdLo hd4 hdHi
  refine ⟨_, c1, im1, ?_,
    hex.conseq (fun c im h => ⟨⟨getSReg c0 .x13, by rw [h.1, c3_setSReg_x13_self]⟩, h.2⟩)
      (fun _ _ h => h), hrest⟩
  rw [commProj_append, commProj_cons_ite, commProj_pop8LoopTr]
  simp only [BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte, commProj,
    List.nil_append, List.append_nil]

theorem c3_push8_x17_exec (c0 : CSt) (im0 : Imem) (srcPtr ra : W32) (ws : L32)
    (hwsLen : ws.length = 8) (hpc : c0.pc = 0x9a0#32)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 3 im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) (h10 : getSReg c0 .x10 = srcPtr)
    (hs4 : srcPtr.toNat % 4 = 0) (hsHi : srcPtr.toNat + 32 ≤ 0x1000)
    (hsRead : readWords im0 srcPtr 8 = ws) :
    ∃ tr c1,
      commProj tr = ws.map (.fifoPush 1) ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x13 → getSReg c1 reg = getSReg c0 reg := by
  obtain ⟨c1, hex, hrest⟩ :=
    generic_push8_loop_exec 3 0x9a0 1 cert_c3Push17Init cert_c3Push17Body cert_c3Push17Br
      cert_c3Push17Ret (by decide) (by decide) (by decide) (by decide) (by decide)
      c0 im0 srcPtr ra ws hwsLen hpc hnt hnp hld hra hraEv h10 hs4 hsHi hsRead
  refine ⟨_, c1, ?_,
    hex.conseq (fun c im h => ⟨⟨getSReg c0 .x13, by rw [h.1, c3_setSReg_x13_self]⟩, h.2⟩)
      (fun _ _ h => h), hrest⟩
  rw [commProj_append, commProj_cons_ite, commProj_push8LoopTr]
  simp only [BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte, commProj,
    List.nil_append, List.append_nil]

theorem c3_copy_w_exec (n : Nat) (hn : 1 ≤ n) (hn20 : n ≤ 20)
    (c0 : CSt) (im0 : Imem) (dstPtr srcPtr ra : W32) (ws : L32) (hwsL : ws.length = n)
    (hpc : c0.pc = 0x228#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0) (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = dstPtr) (h11 : getSReg c0 .x11 = srcPtr) (h12 : getSReg c0 .x12 =
      w32 n)
    (hs4 : srcPtr.toNat % 4 = 0) (hsHi : srcPtr.toNat + 4 * n ≤ 0x1000)
    (hsRead : readWords im0 srcPtr n = ws)
    (hdLo : megaImageBytes 3 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 4 * n ≤ 0x1000)
    (hdisj : dstPtr = srcPtr ∨ dstPtr.toNat + 4 * n ≤ srcPtr.toNat ∨
      srcPtr.toNat + 4 * n ≤ dstPtr.toNat) :
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + n) ∧
      readWords im1 dstPtr n = ws ∧
      ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 →
        getSReg c1 reg = getSReg c0 reg := by
  obtain ⟨c1, im1, hex, hrest⟩ :=
    generic_copyW_exec 3 0x228 cert_c3CopyBody cert_c3CopyBr cert_c3CopyRet
      (by decide) (by decide) (by decide) (by decide)
      c0 im0 dstPtr srcPtr ra ws (by lia) (by lia) hpc hnt hnp hld hra hraEv h10 h11
      (by rw [hwsL]; exact h12) hs4 (by rw [hwsL]; exact hsHi) (by rw [hwsL]; exact hsRead)
      hdLo hd4 (by rw [hwsL]; exact hdHi) (by rw [hwsL]; exact hdisj)
  rw [hwsL] at hrest
  exact ⟨_, c1, im1, by rw [commProj_append, commProj_copyWLoopTr]; rfl, hex, hrest⟩

private theorem cert_c3MDrPro :
    decodeMegaBlock 3 0x984 1 = some [(0x984, .sw .x1 .x2 88, 2)] := by decide
private theorem cert_c3MDrMul : checkJalAt 3 0x986 .x1 (c3RelI64 0x8 0x986) 4 = true := by decide
private theorem cert_c3MDrWt : checkJalAt 3 0x98a .x1 (c3RelI64 0x970 0x98a) 2 = true := by decide
private theorem cert_c3MDrEpi :
    decodeMegaBlock 3 0x98c 1 = some [(0x98c, .lw .x1 .x2 88, 2)] := by decide
private theorem cert_c3MDrRet : checkJalrAt 3 0x98e .x1 = true := by decide

noncomputable def c3MulDrainComm (aHi b : L32) : List BioIoOp :=
  aHi.map (.fifoPop 1) ++ b.map (.fifoPop 1) ++ [.evSet 0x200#24] ++
  (slaveProdWords aHi b).map (.fifoPush 1) ++ [.evWait 0x100#32, .evClr 0x100#24]

theorem c3_mul_drain_exec (c0 : CSt) (im0 : Imem) (sp0 ra : W32) (aHi b : L32)
    (haL : aHi.length = 5) (hbL : b.length = 8)
    (hspLo : megaImageBytes 3 + 64 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0)
    (hspHi : sp0.toNat + 92 ≤ 0x1000)
    (hpc : c0.pc = 0x984#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0) (hsp : getSReg c0 .x2 = sp0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) :
    ∃ tr c1 im1,
      commProj tr = c3MulDrainComm aHi b ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => (∃ v, c = setSReg c1 .x13 v) ∧ im = im1) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
      getSReg c1 .x2 = sp0 ∧
      (∀ w : BitVec 10, (w.toNat < (sp0.toNat - 64) / 4 ∨ sp0.toNat / 4 ≤ w.toNat) →
        w.toNat ≠ (sp0.toNat + 88) / 4 → im1.readWord w = im0.readWord w) := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have h88N : (sp0 + 88#32).toNat = sp0.toNat + 88 := w32_add_nat_eq sp0 88 (by lia)
  have h88S : isMegaStackWordAddr 3 (sp0 + 88#32) := by
    refine ⟨by lia, by lia, by lia⟩
  have h88L : isLocalWordAddr (sp0 + 88#32) := isMegaStackWordAddr_local h88S
  let proOps : List (Nat × MegaMiniOp × Nat) := [(0x984, .sw .x1 .x2 88, 2)]
  let r0 := evalMegaBlock proOps c0 im0 []
  have hblk0 := coreIoExec_of_megaBlock 3 1 0x984 proOps cert_c3MDrPro c0 im0 [] hpc hnt hnp hld
    (by simp only [proOps, mpC, mp0,
            mpS, hsp, i64w (88 : Int64) 88#32,
            h88S, and_self])
  dsimp only at hblk0
  let imP := im0.writeWord ((sp0 + 88#32).extractLsb' 2 10) ra
  have himP : r0.2.1 = imP := by
    simp only [r0, proOps, evC, ev0,
        exS, hsp, hra, i64w (88 : Int64) 88#32, imP]
  have hldP : MegaImemLoaded 3 imP := megaImemLoaded_writeWord_stack hld h88S
  have hagP : imemAgreeOutside im0 imP ((sp0.toNat + 88) / 4) ((sp0.toNat + 88) / 4 + 1) :=
    imemAgreeOutside_writeWord_addr (a := sp0 + 88#32) (by lia) (by lia) (by lia)
  have hpc0 : r0.1.pc = 0x986#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hnt0 : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnp0 : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hsp0 : getSReg r0.1 .x2 = sp0 := by
    simp only [r0, proOps, evC, ev0,
        exS, getSReg_with_pc, hsp]
  have hjM := coreIoExec_jal_tgt 3 0x986 .x1 (c3RelI64 0x8 0x986) 4 0x8#32 0x98a#32 cert_c3MDrMul
    (by decide) (by decide) (by decide) r0.1 imP hpc0 hnt0 hnp0 hldP
  let cJM := { setSReg r0.1 .x1 0x98a#32 with pc := 0x8#32 }
  obtain ⟨trM, cM, im1, hcmM, hexM, hpcM, hntM, hnpM, hld1, hag1, _, hspM⟩ :=
    fe_mul_2c_slave_exec false cJM imP aHi b sp0 0x98a#32 haL hbL rfl
      (by simp only [cJM, setSReg_trapped, hnt0]) (by simp only [cJM, setSReg_pendingWb, hnp0]) hldP
      (by simp only [cJM, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hsp0])
      (by simp only [cJM, getSReg_with_pc, getSReg_setSReg_same _ hw1])
      hspLo hsp4 (by lia) (by decide)
  have hjW := coreIoExec_jal_tgt 3 0x98a .x1 (c3RelI64 0x970 0x98a) 2 0x970#32 0x98c#32 cert_c3MDrWt
    (by decide) (by decide) (by decide) cM im1 hpcM hntM hnpM hld1
  let cJW := { setSReg cM .x1 0x98c#32 with pc := 0x970#32 }
  obtain ⟨trW, cW, hcmW, hexW, hpcW, hntW, hnpW, hfrW⟩ :=
    c3_wait_c2_exec cJW im1 0x98c#32 rfl (by simp only [cJW, setSReg_trapped, hntM])
      (by simp only [cJW, setSReg_pendingWb, hnpM]) hld1
      (by simp only [cJW, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  have hspW : getSReg cW .x2 = sp0 := by
    rw [hfrW .x2 (by decide) (by decide)]
    simp only [cJW, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte, hspM]
  have hra1 : im1.readWord ((sp0 + 88#32).extractLsb' 2 10) = ra := by
    have hidx : ((sp0 + 88#32).extractLsb' 2 10).toNat = (sp0.toNat + 88) / 4 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, h88N, Nat.shiftRight_eq_div_pow]; lia
    rw [hag1 _ (Or.inr (by lia))]
    exact WordMem.readWord_writeWord_same ..
  let cEnd := { setSReg cW .x1 ra with pc := ra }
  have hepiRet : CoreIoExec 3 [(0x98c#32, .pure), (0x98e#32, .pure)]
      (fun c im => (∃ v, c = setSReg cW .x13 v) ∧ im = im1)
      (fun c im => (∃ v, c = setSReg cEnd .x13 v) ∧ im = im1) := by
    apply CoreIoExec.elim_x13
    intro v
    let cv := setSReg cW .x13 v
    have hspv : getSReg cv .x2 = sp0 := by
      simp only [cv, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hspW]
    let epiOps : List (Nat × MegaMiniOp × Nat) := [(0x98c, .lw .x1 .x2 88, 2)]
    have h1 := coreIoExec_of_megaBlock 3 1 0x98c epiOps cert_c3MDrEpi cv im1 []
      (by simp only [cv, setSReg_pc, hpcW]) (by simp only [cv, setSReg_trapped, hntW])
      (by simp only [cv, setSReg_pendingWb, hnpW]) hld1
      (by simp only [epiOps, mpC, mp0,
              mpL, hspv,
              i64w (88 : Int64) 88#32, h88L, and_self])
    dsimp only [epiOps, evalMegaBlock, execMegaMini] at h1
    have hpc2 : cv.pc + 2#32 = 0x98e#32 := by simp only [cv, setSReg_pc, hpcW]; decide
    rw [hpc2, hspv, i64w (88 : Int64) 88#32, hra1] at h1
    let cv2 := { setSReg cv .x1 ra with pc := 0x98e#32 }
    have hrt := coreIoExec_jalr 3 0x98e .x1 cert_c3MDrRet cv2 im1 rfl
      (by simp only [cv2, cv, setSReg_trapped, hntW])
      (by simp only [cv2, cv, setSReg_pendingWb, hnpW]) hld1
      (by simp only [cv2, getSReg_with_pc, getSReg_setSReg_same _ hw1]; exact hraEv)
    exact (h1.trans (hrt.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).conseq
      (fun _ _ h => h) (fun c im h => ⟨⟨v, by
        rw [h.1]
        have h1x : getSReg cv2 .x1 = ra := by
          simp only [cv2, getSReg_with_pc, getSReg_setSReg_same _ hw1]
        rw [h1x]
        simp only [cv2, cv, c3_setSReg_x13_comm _ .x1 _ _ (by decide),
          setSReg_with_pc, cEnd]⟩, h.2.1⟩)
  have hblk0' : CoreIoExec 3 (evalMegaBlock proOps c0 im0 []).2.2.2
      (fun c im => c = c0 ∧ im = im0) (fun c im => c = r0.1 ∧ im = imP) :=
    hblk0.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himP ▸ h.2.1⟩)
  have hrun := ((((hblk0'.trans hjM).trans
    (hexM.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hjW.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hexW.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans hepiRet
  refine ⟨_, cEnd, im1, ?_, hrun, rfl, by simp only [cEnd, setSReg_trapped, hntW],
    by simp only [cEnd, setSReg_pendingWb, hnpW], hld1,
    by simp only [cEnd, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte, hspW],
    fun w hspOut hne88 => (hag1 w hspOut).trans (hagP w (by lia))⟩
  simp only [commProj_append, show commProj (evalMegaBlock proOps c0 im0 []).2.2.2 = [] from rfl,
    show commProj [(0x986#32, .pure)] = [] from rfl, hcmM,
    show commProj [(0x98a#32, .pure)] = [] from rfl, hcmW,
    show commProj [(0x98c#32, .pure), (0x98e#32, .pure)] = [] from rfl,
    slaveFid, slaveAck, List.nil_append, List.append_nil, List.append_assoc, c3MulDrainComm]
  rfl

/-! ## 2. `c3_sub8` (`0x238`) & `c3_red_once` (`0x264`) -/

private theorem bv32_sbb_c3 (a b c : W32) (hc : c = 0#32 ∨ c = 1#32) :
    let b1 : W32 := if a.ult c then 1#32 else 0#32
    let ac := a - c
    let b2 : W32 := if ac.ult b then 1#32 else 0#32
    let d := ac - b
    let bout := b2 + b1
    (bout = 0#32 ∨ bout = 1#32) ∧
    d.toNat + b.toNat + c.toNat = a.toNat + bout.toNat * 2 ^ 32 := by
  dsimp only
  have h1 := bv32_sub_borrow a c
  have h2 := bv32_sub_borrow (a - c) b
  have ha := a.isLt
  have hb := b.isLt
  have hcN : c.toNat ≤ 1 := by rcases hc with rfl | rfl <;> decide
  cases hu1 : a.ult c <;> cases hu2 : (a - c).ult b
  · simp only [hu1, hu2, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero] at h1 h2 ⊢
    exact ⟨Or.inl trivial, by simp only [show (0#32 : W32).toNat = 0 from rfl]; lia⟩
  · simp only [hu1, hu2, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero] at h1 h2 ⊢
    exact ⟨Or.inr trivial, by simp only [show (1#32 : W32).toNat = 1 from rfl]; lia⟩
  · simp only [hu1, hu2, Bool.false_eq_true, ↓reduceIte, BitVec.zero_add] at h1 h2 ⊢
    exact ⟨Or.inr trivial, by simp only [show (1#32 : W32).toNat = 1 from rfl]; lia⟩
  · simp only [hu1, hu2, ↓reduceIte] at h1 h2; lia

private noncomputable def c3SubInitOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x238, .imm .addi .x5 .x0 0, 2), (0x23a, .imm .addi .x6 .x0 8, 2)]
private noncomputable def c3SubBodyA : List (Nat × MegaMiniOp × Nat) :=
  [(0x23c, .lw .x13 .x11 0, 2), (0x23e, .lw .x14 .x12 0, 2),
   (0x240, .bin .sltu .x15 .x13 .x5, 4), (0x244, .bin .sub .x13 .x13 .x5, 4),
   (0x248, .bin .sltu .x5 .x13 .x14, 4), (0x24c, .bin .sub .x13 .x13 .x14, 2)]
private noncomputable def c3SubBodyB : List (Nat × MegaMiniOp × Nat) :=
  [(0x24e, .sw .x13 .x10 0, 2), (0x250, .bin .add .x5 .x5 .x15, 2),
   (0x252, .imm .addi .x10 .x10 4, 2), (0x254, .imm .addi .x11 .x11 4, 2),
   (0x256, .imm .addi .x12 .x12 4, 2), (0x258, .imm .addi .x6 .x6 (-1), 2)]

private theorem cert_c3SubInit : decodeMegaBlock 3 0x238 2 = some c3SubInitOps := by decide
private theorem cert_c3SubA : decodeMegaBlock 3 0x23c 6 = some c3SubBodyA := by decide
private theorem cert_c3SubB : decodeMegaBlock 3 0x24e 6 = some c3SubBodyB := by decide
private theorem cert_c3SubBr : checkBranchAt 3 0x25a 1 .x6 .x0 (-30) 4 = true := by decide
private theorem cert_c3SubEpi :
    decodeMegaBlock 3 0x25e 1 = some [(0x25e, .bin .add .x10 .x0 .x5, 2)] := by decide
private theorem cert_c3SubRet : checkJalrAt 3 0x260 .x1 = true := by decide

private theorem c3_sub8_loop_exec (k : Nat) (hk1 : 1 ≤ k) (hk8 : k ≤ 8) :
    ∀ (c0 : CSt) (im0 : Imem) (pD pA pB bor : W32) (xs ys : L32),
      xs.length = k → ys.length = k → (bor = 0#32 ∨ bor = 1#32) →
      megaImageBytes 3 ≤ pD.toNat → pD.toNat % 4 = 0 → pD.toNat + 4 * k ≤ 0x1000 →
      pA.toNat % 4 = 0 → pA.toNat + 4 * k ≤ 0x1000 → readWords im0 pA k = xs →
      pB.toNat % 4 = 0 → pB.toNat + 4 * k ≤ 0x1000 → readWords im0 pB k = ys →
      (pD = pA ∨ pD.toNat + 4 * k ≤ pA.toNat ∨ pA.toNat + 4 * k ≤ pD.toNat) →
      (pD = pB ∨ pD.toNat + 4 * k ≤ pB.toNat ∨ pB.toNat + 4 * k ≤ pD.toNat) →
      c0.pc = 0x23c#32 → c0.trapped = false → c0.pendingWb = none → MegaImemLoaded 3 im0 →
      getSReg c0 .x10 = pD → getSReg c0 .x11 = pA → getSReg c0 .x12 = pB →
      getSReg c0 .x5 = bor → getSReg c0 .x6 = w32 k →
      ∃ tr c1 im1 ds bout,
        commProj tr = [] ∧
        CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 3 im) ∧
        c1.pc = 0x25e#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
        imemAgreeOutside im0 im1 (pD.toNat / 4) (pD.toNat / 4 + k) ∧
        ds.length = k ∧ readWords im1 pD k = ds ∧ (bout = 0#32 ∨ bout = 1#32) ∧
        getSReg c1 .x5 = bout ∧
        words32Nat ds + words32Nat ys + bor.toNat =
          words32Nat xs + bout.toNat * 2 ^ (32 * k) ∧
        ∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 →
          reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → getSReg c1 reg = getSReg c0 reg := by
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  induction k with
  | zero => lia
  | succ m ih =>
    intro c0 im0 pD pA pB bor xs ys hxsL hysL hbor hdLo hd4 hdHi ha4 haHi haRd hb4 hbHi hbRd
      haDisj hbDisj hpc hnt hnp hld h10 h11 h12 h5 h6
    cases xs with | nil => simp at hxsL | cons x xtl =>
    cases ys with | nil => simp at hysL | cons y ytl =>
    have hstkD : isMegaStackWordAddr 3 (pD + 0#32) := by
      rw [BitVec.add_zero]; exact ⟨hdLo, by lia, hd4⟩
    have hlocA : isLocalWordAddr (pA + 0#32) := by rw [BitVec.add_zero]; exact ⟨by lia, ha4⟩
    have hlocB : isLocalWordAddr (pB + 0#32) := by rw [BitVec.add_zero]; exact ⟨by lia, hb4⟩
    have hxEq : im0.readWord (pA.extractLsb' 2 10) = x := by
      have h := readWords_getElem im0 pA (m + 1) 0 (by lia) haHi
      simpa [haRd, BitVec.add_zero] using h.symm
    have hyEq : im0.readWord (pB.extractLsb' 2 10) = y := by
      have h := readWords_getElem im0 pB (m + 1) 0 (by lia) hbHi
      simpa [hbRd, BitVec.add_zero] using h.symm
    let rA := evalMegaBlock c3SubBodyA c0 im0 []
    have hblkA := coreIoExec_of_megaBlock 3 6 0x23c c3SubBodyA cert_c3SubA c0 im0 []
      hpc hnt hnp hld (by simp only [c3SubBodyA, mpC, mp0, mpB, mpL, exB, exL,
                getSReg_with_pc, getSReg_setSReg_ite _ hw13, reduceCtorEq,
                ↓reduceIte, h11, h12, i64w (0 : Int64) 0#32, hlocA, hlocB,
                and_self])
    dsimp only at hblkA
    have hpcA : rA.1.pc = 0x24e#32 := by rw [evalMegaBlock_pc, hpc]; decide
    have hntA : rA.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
    have hnpA : rA.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
    let b1 : W32 := if x.ult bor then 1#32 else 0#32
    let xc := x - bor
    let b2 : W32 := if xc.ult y then 1#32 else 0#32
    let d := xc - y
    let b' := b2 + b1
    have hregA : getSReg rA.1 .x5 = b2 ∧ getSReg rA.1 .x13 = d ∧ getSReg rA.1 .x15 = b1 ∧
        getSReg rA.1 .x10 = pD ∧ getSReg rA.1 .x11 = pA ∧ getSReg rA.1 .x12 = pB ∧
        getSReg rA.1 .x6 = w32 (m + 1) := by
      simp only [rA, c3SubBodyA, evC, ev0, exB, exL, ebU, ebS,
          getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw13,
          getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15, reduceCtorEq,
          ↓reduceIte, h5, h6, h10, h11, h12, i64w (0 : Int64) 0#32, BitVec.add_zero,
          hxEq, hyEq, b1, xc, b2, d, and_self]
    have hfrA : ∀ reg, reg ≠ .x5 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
        getSReg rA.1 reg = getSReg c0 reg := fun reg h5n h13n h14n h15n => by
      simp only [rA, c3SubBodyA, evC, ev0, exB, exL, getSReg_with_pc,
          getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw13,
          getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15, ite_eq_right h5n,
          ite_eq_right h13n, ite_eq_right h14n, ite_eq_right h15n]
    let rB := evalMegaBlock c3SubBodyB rA.1 im0 []
    have hblkB := coreIoExec_of_megaBlock 3 6 0x24e c3SubBodyB cert_c3SubB rA.1 im0 []
      hpcA hntA hnpA hld (by simp only [c3SubBodyB, mpC, mp0, mpB, mpI, mpS, hregA.2.2.2.1,
                i64w (0 : Int64) 0#32, hstkD, and_self])
    dsimp only at hblkB
    let im1 := im0.writeWord (pD.extractLsb' 2 10) d
    have him1 : rB.2.1 = im1 := by
      simp only [rB, c3SubBodyB, evC, ev0, exB, exI, exS, hregA.2.1,
          hregA.2.2.2.1, i64w (0 : Int64) 0#32, BitVec.add_zero, im1]
    have hld1 : MegaImemLoaded 3 im1 := megaImemLoaded_writeWord_stack hld (by simpa using hstkD)
    have hag1 : imemAgreeOutside im0 im1 (pD.toNat / 4) (pD.toNat / 4 + 1) :=
      imemAgreeOutside_writeWord_addr (a := pD) (by lia) (by lia) (by lia)
    have hpcB : rB.1.pc = 0x25a#32 := by rw [evalMegaBlock_pc, hpcA]; decide
    have hntB : rB.1.trapped = false := (evalMegaBlock_trapped ..).trans hntA
    have hnpB : rB.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpA
    have hregB : getSReg rB.1 .x5 = b' ∧ getSReg rB.1 .x6 = w32 m ∧
        getSReg rB.1 .x10 = pD + 4#32 ∧ getSReg rB.1 .x11 = pA + 4#32 ∧
        getSReg rB.1 .x12 = pB + 4#32 := by
      simp only [rB, c3SubBodyB, evC, ev0, exB, exI, exS, eiA, ebA,
          getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6,
          getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
          getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, hregA.1, hregA.2.2.1,
          hregA.2.2.2.1, hregA.2.2.2.2.1, hregA.2.2.2.2.2.1, hregA.2.2.2.2.2.2,
          i64w (4 : Int64) 4#32, c3_w32_add_neg1, b', and_self]
    have hfrB : ∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 →
        reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → getSReg rB.1 reg = getSReg c0 reg :=
      fun reg h5n h6n h10n h11n h12n h13n h14n h15n => by
        have h : getSReg rB.1 reg = getSReg rA.1 reg := by
          simp only [rB, c3SubBodyB, evC, ev0, exB, exI, exS, getSReg_with_pc,
              getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6,
              getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
              getSReg_setSReg_ite _ hw12, ite_eq_right h5n, ite_eq_right h6n,
              ite_eq_right h10n, ite_eq_right h11n, ite_eq_right h12n]
        exact h.trans (hfrA reg h5n h13n h14n h15n)
    have hbr := coreIoExec_branch_tgt 3 0x25a 1 .x6 .x0 (-30) 4 0x23c#32 0x25e#32 cert_c3SubBr
      (by decide) (by decide) (by decide) rB.1 im1 hpcB hntB hnpB hld1
    have ⟨hb'01, hsbb⟩ := bv32_sbb_c3 x y bor hbor
    have hsbb' : d.toNat + y.toNat + bor.toNat = x.toNat + b'.toNat * 2 ^ 32 := hsbb
    have hblkB' : CoreIoExec 3 (evalMegaBlock c3SubBodyB rA.1 im0 []).2.2.2
        (fun c im => c = rA.1 ∧ im = im0) (fun c im => c = rB.1 ∧ im = im1) :=
      hblkB.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, him1 ▸ h.2.1⟩)
    cases m with
    | zero =>
      cases xtl with | cons _ _ => simp at hxsL | nil =>
      cases ytl with | cons _ _ => simp at hysL | nil =>
      have hcF : branchCond 1 (getSReg rB.1 .x6) (getSReg rB.1 .x0) = false := by
        rw [hregB.2.1, c3_getSReg_x0]; rfl
      have hbr' : CoreIoExec 3 [(0x25a#32, .pure)] (fun c im => c = rB.1 ∧ im = im1)
          (fun c im => c = { rB.1 with pc := 0x25e#32 } ∧ im = im1 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbr
      refine ⟨_, { rB.1 with pc := 0x25e#32 }, im1, [d], b', ?_,
        (hblkA.trans (hblkB'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans hbr',
        rfl, hntB, hnpB, hld1, hag1, rfl, ?_, hb'01, by rw [getSReg_with_pc]; exact hregB.1, ?_,
        fun reg h1 h2 h3 h4 h5' h6' h7 h8 =>
          by rw [getSReg_with_pc]; exact hfrB reg h1 h2 h3 h4 h5' h6' h7 h8⟩
      · simp only [commProj_append, show commProj (evalMegaBlock c3SubBodyA c0 im0 []).2.2.2 =
          [] from rfl, show commProj (evalMegaBlock c3SubBodyB rA.1 im0 []).2.2.2 = [] from rfl,
          show commProj [(0x25a#32, .pure)] = [] from rfl, List.nil_append]
      · rw [readWords_cons im1 pD 0 (by lia)]; exact congrArg (· :: [])
          (WordMem.readWord_writeWord_same ..)
      · simp only [words32Nat_cons, words32Nat_nil, Nat.mul_zero, Nat.add_zero]; lia
    | succ m' =>
      have hne0 : w32 (m' + 1) ≠ 0#32 := fun h => by
        have hN := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at hN; lia
      have hcT : branchCond 1 (getSReg rB.1 .x6) (getSReg rB.1 .x0) = true := by
        rw [hregB.2.1, c3_getSReg_x0]; exact bne_iff_ne.mpr hne0
      have hbr' : CoreIoExec 3 [(0x25a#32, .pure)] (fun c im => c = rB.1 ∧ im = im1)
          (fun c im => c = { rB.1 with pc := 0x23c#32 } ∧ im = im1 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbr
      have hpD4 : (pD + 4#32).toNat = pD.toNat + 4 := w32_add_nat_eq pD 4 (by lia)
      have hpA4 : (pA + 4#32).toNat = pA.toNat + 4 := w32_add_nat_eq pA 4 (by lia)
      have hpB4 : (pB + 4#32).toNat = pB.toNat + 4 := w32_add_nat_eq pB 4 (by lia)
      have hxtlRd : readWords im1 (pA + 4#32) (m' + 1) = xtl := by
        rw [readWords_cons im0 pA (m' + 1) haHi] at haRd
        have htl := List.cons.inj haRd |>.2
        rw [← htl]
        exact readWords_eq_of_agreeOutside hag1 (by lia) (by lia)
          (by rcases haDisj with rfl | h1 | h2
              · exact Or.inr (by lia)
              · exact Or.inr (by lia)
              · exact Or.inl (by lia))
      have hytlRd : readWords im1 (pB + 4#32) (m' + 1) = ytl := by
        rw [readWords_cons im0 pB (m' + 1) hbHi] at hbRd
        have htl := List.cons.inj hbRd |>.2
        rw [← htl]
        exact readWords_eq_of_agreeOutside hag1 (by lia) (by lia)
          (by rcases hbDisj with rfl | h1 | h2
              · exact Or.inr (by lia)
              · exact Or.inr (by lia)
              · exact Or.inl (by lia))
      obtain ⟨trR, c1, im2, dsTl, bout, hcmR, hexR, hpc1, hnt1, hnp1, hld2, hag2, hdsTlL, hdsTlRd,
          hbout01, h5_1, hsumR, hfrR⟩ :=
        ih (by lia) (by lia) { rB.1 with pc := 0x23c#32 } im1 (pD + 4#32) (pA + 4#32)
          (pB + 4#32) b' xtl ytl (by simp at hxsL; exact hxsL) (by simp at hysL; exact hysL) hb'01
          (by lia) (by lia) (by lia) (by lia) (by lia) hxtlRd (by lia) (by lia) hytlRd
          (by rcases haDisj with rfl | h1 | h2; exact Or.inl rfl; exact Or.inr (Or.inl (by lia));
              exact Or.inr (Or.inr (by lia)))
          (by rcases hbDisj with rfl | h1 | h2; exact Or.inl rfl; exact Or.inr (Or.inl (by lia));
              exact Or.inr (Or.inr (by lia)))
          rfl hntB hnpB hld1
          (by rw [getSReg_with_pc]; exact hregB.2.2.1)
            (by rw [getSReg_with_pc]; exact hregB.2.2.2.1)
          (by rw [getSReg_with_pc]; exact hregB.2.2.2.2) (by rw [getSReg_with_pc]; exact hregB.1)
          (by rw [getSReg_with_pc]; exact hregB.2.1)
      have hag12 : imemAgreeOutside im0 im2 (pD.toNat / 4) (pD.toNat / 4 + (m' + 2)) :=
        imemAgreeOutside_trans (imemAgreeOutside_mono hag1 (Nat.le_refl _) (by lia))
          (imemAgreeOutside_mono hag2 (by lia) (by lia))
      have hdRd2 : readWords im2 pD (m' + 2) = d :: dsTl := by
        rw [readWords_cons im2 pD (m' + 1) hdHi, hdsTlRd]
        refine congrArg (· :: dsTl) ?_
        have hidx : (pD.extractLsb' 2 10).toNat = pD.toNat / 4 := by
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; lia
        rw [hag2 _ (Or.inl (by lia))]
        exact WordMem.readWord_writeWord_same ..
      refine ⟨_, c1, im2, d :: dsTl, bout, ?_,
        ((hblkA.trans (hblkB'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h =>
          h))).trans hbr').trans
          (hexR.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
        hpc1, hnt1, hnp1, hld2, hag12, by simp [hdsTlL], hdRd2, hbout01, h5_1, ?_,
        fun reg h1 h2 h3 h4 h5' h6' h7 h8 =>
          (hfrR reg h1 h2 h3 h4 h5' h6' h7 h8).trans
            ((getSReg_with_pc ..).trans (hfrB reg h1 h2 h3 h4 h5' h6' h7 h8))⟩
      · simp only [commProj_append, show commProj (evalMegaBlock c3SubBodyA c0 im0 []).2.2.2 =
          [] from rfl, show commProj (evalMegaBlock c3SubBodyB rA.1 im0 []).2.2.2 = [] from rfl,
          show commProj [(0x25a#32, .pure)] = [] from rfl, hcmR, List.nil_append]
      · simp only [words32Nat_cons]
        have hpow : 2 ^ (32 * (m' + 2)) = 2 ^ 32 * 2 ^ (32 * (m' + 1)) := by
          rw [← Nat.pow_add, show 32 + 32 * (m' + 1) = 32 * (m' + 2) by lia]
        rw [hpow]
        have h1 := congrArg (2 ^ 32 * ·) hsumR
        have h2 : 2 ^ 32 * (words32Nat dsTl + words32Nat ytl + b'.toNat) =
            2 ^ 32 * words32Nat dsTl + 2 ^ 32 * words32Nat ytl + b'.toNat * 2 ^ 32 := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm (2 ^ 32) b'.toNat]
        have h3 : 2 ^ 32 * (words32Nat xtl + bout.toNat * 2 ^ (32 * (m' + 1))) =
            2 ^ 32 * words32Nat xtl + bout.toNat * (2 ^ 32 * 2 ^ (32 * (m' + 1))) := by
          rw [Nat.mul_add, Nat.mul_left_comm]
        rw [h2, h3] at h1
        lia

theorem c3_sub8_exec (c0 : CSt) (im0 : Imem) (pD pA pB ra : W32) (xs ys : L32)
    (hxsL : xs.length = 8) (hysL : ys.length = 8)
    (hdLo : megaImageBytes 3 ≤ pD.toNat) (hd4 : pD.toNat % 4 = 0) (hdHi : pD.toNat + 32 ≤ 0x1000)
    (ha4 : pA.toNat % 4 = 0) (haHi : pA.toNat + 32 ≤ 0x1000) (haRd : readWords im0 pA 8 = xs)
    (hb4 : pB.toNat % 4 = 0) (hbHi : pB.toNat + 32 ≤ 0x1000) (hbRd : readWords im0 pB 8 = ys)
    (haDisj : pD = pA ∨ pD.toNat + 32 ≤ pA.toNat ∨ pA.toNat + 32 ≤ pD.toNat)
    (hbDisj : pD = pB ∨ pD.toNat + 32 ≤ pB.toNat ∨ pB.toNat + 32 ≤ pD.toNat)
    (hpc : c0.pc = 0x238#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0) (h10 : getSReg c0 .x10 = pD) (h11 : getSReg c0 .x11 = pA)
    (h12 : getSReg c0 .x12 = pB) (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) :
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
      imemAgreeOutside im0 im1 (pD.toNat / 4) (pD.toNat / 4 + 8) ∧
      readWords im1 pD 8 = natToWords32 8 ((words32Nat xs + 2 ^ 256 - words32Nat ys) % 2 ^ 256) ∧
      getSReg c1 .x10 = (if words32Nat xs < words32Nat ys then 1#32 else 0#32) ∧
      ∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 →
        reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → getSReg c1 reg = getSReg c0 reg := by
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  let rI := evalMegaBlock c3SubInitOps c0 im0 []
  have hblkI := coreIoExec_of_megaBlock 3 2 0x238 c3SubInitOps cert_c3SubInit c0 im0 []
    hpc hnt hnp hld (by simp only [c3SubInitOps, mpC, mp0, mpI, and_self])
  dsimp only at hblkI
  have hpcI : rI.1.pc = 0x23c#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntI : rI.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpI : rI.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hregI : getSReg rI.1 .x5 = 0#32 ∧ getSReg rI.1 .x6 = w32 8 ∧ getSReg rI.1 .x10 = pD ∧
      getSReg rI.1 .x11 = pA ∧ getSReg rI.1 .x12 = pB := by
    simp only [rI, c3SubInitOps, evC, ev0, exI, eiA, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6, reduceCtorEq, ↓reduceIte,
        c3_getSReg_x0, BitVec.zero_add, h10, h11, h12, i64w (0 : Int64) 0#32,
        i64w (8 : Int64) 8#32, and_self]
  have hfrI : ∀ reg, reg ≠ .x5 → reg ≠ .x6 → getSReg rI.1 reg = getSReg c0 reg := fun reg h5n h6n =>
    by
    simp only [rI, c3SubInitOps, evC, ev0, exI, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6, ite_eq_right h5n,
        ite_eq_right h6n]
  obtain ⟨trL, cL, im1, ds, bout, hcmL, hexL, hpcL, hntL, hnpL, hld1, hag1, hdsL, hdsRd, hbout,
      h5L, hsum, hfrL⟩ :=
    c3_sub8_loop_exec 8 (by decide) (by decide) rI.1 im0 pD pA pB 0#32 xs ys hxsL hysL (Or.inl rfl)
      hdLo hd4 hdHi ha4 haHi haRd hb4 hbHi hbRd haDisj hbDisj hpcI hntI hnpI hld
      hregI.2.2.1 hregI.2.2.2.1 hregI.2.2.2.2 hregI.1 hregI.2.1
  let epiOps : List (Nat × MegaMiniOp × Nat) := [(0x25e, .bin .add .x10 .x0 .x5, 2)]
  let rE := evalMegaBlock epiOps cL im1 []
  have hblkE := coreIoExec_of_megaBlock 3 1 0x25e epiOps cert_c3SubEpi cL im1 []
    hpcL hntL hnpL hld1 (by simp only [epiOps, mpC, mp0, mpB,
                and_self])
  dsimp only at hblkE
  have hpcE : rE.1.pc = 0x260#32 := by rw [evalMegaBlock_pc, hpcL]; decide
  have hntE : rE.1.trapped = false := (evalMegaBlock_trapped ..).trans hntL
  have hnpE : rE.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpL
  have h1E : getSReg rE.1 .x1 = ra := by
    simp only [rE, epiOps, evC, ev0, exB,
        getSReg_with_pc,
        getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte]
    rw [hfrL .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hfrI .x1 (by decide) (by decide), hra]
  have hrt := coreIoExec_jalr 3 0x260 .x1 cert_c3SubRet rE.1 im1 hpcE hntE hnpE hld1
    (by rw [h1E]; exact hraEv)
  have hdsLt := words32Nat_lt_pow256 hdsL
  have hxsLt := words32Nat_lt_pow256 hxsL
  have hysLt := words32Nat_lt_pow256 hysL
  simp only [show (0#32 : W32).toNat = 0 from rfl, Nat.add_zero, show 32 * 8 = 256 from rfl] at hsum
  have hboutEq : bout = if words32Nat xs < words32Nat ys then 1#32 else 0#32 := by
    rcases hbout with rfl | rfl
    · simp only [show (0#32 : W32).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero] at hsum
      rw [ite_eq_right (by lia)]
    · simp only [show (1#32 : W32).toNat = 1 from rfl, Nat.one_mul] at hsum
      rw [ite_eq_left (by lia)]
  have hdsEq : ds = natToWords32 8 ((words32Nat xs + 2 ^ 256 - words32Nat ys) % 2 ^ 256) := by
    rw [← hdsL, ← natToWords32_words32Nat ds, hdsL]
    congr 1
    rcases hbout with rfl | rfl
    · simp only [show (0#32 : W32).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero] at hsum
      have h1 : words32Nat xs + 2 ^ 256 - words32Nat ys = words32Nat ds + 2 ^ 256 := by lia
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hdsLt]
    · simp only [show (1#32 : W32).toNat = 1 from rfl, Nat.one_mul] at hsum
      have h1 : words32Nat xs + 2 ^ 256 - words32Nat ys = words32Nat ds := by lia
      rw [h1, Nat.mod_eq_of_lt hdsLt]
  refine ⟨_, { rE.1 with pc := getSReg rE.1 .x1 }, im1, ?_,
    ((hblkI.trans (hexL.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblkE.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hrt.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    h1E, hntE, hnpE, hld1, hag1, hdsEq ▸ hdsRd, ?_, fun reg h1 h2 h3 h4 h5' h6' h7 h8 => ?_⟩
  · simp only [commProj_append, show commProj (evalMegaBlock c3SubInitOps c0 im0 []).2.2.2 =
      [] from rfl, hcmL, show commProj (evalMegaBlock epiOps cL im1 []).2.2.2 = [] from rfl,
      show commProj [(0x260#32, .pure)] = [] from rfl, List.nil_append]
  · simp only [rE, epiOps, evC, ev0, exB,
        ebA,
        getSReg_with_pc, getSReg_setSReg_same _ hw10, c3_getSReg_x0, BitVec.zero_add, h5L,
        hboutEq]
  · rw [getSReg_with_pc]
    have h : getSReg rE.1 reg = getSReg cL reg := by
      simp only [rE, epiOps, evC, ev0, exB,
          getSReg_with_pc,
          getSReg_setSReg_ite _ hw10, ite_eq_right h3]
    exact h.trans ((hfrL reg h1 h2 h3 h4 h5' h6' h7 h8).trans (hfrI reg h1 h2))

private noncomputable def c3RedCmpOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x266, .bin .add .x13 .x8 .x6, 4), (0x26a, .bin .add .x14 .x12 .x6, 4),
   (0x26e, .lw .x13 .x13 0, 2), (0x270, .lw .x14 .x14 0, 2)]
private noncomputable def c3RedSubPrepOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x280, .bin .add .x10 .x0 .x8, 2), (0x282, .bin .add .x11 .x0 .x8, 2)]

private theorem cert_c3RedInit :
    decodeMegaBlock 3 0x264 1 = some [(0x264, .imm .addi .x6 .x0 28, 2)] := by decide
private theorem cert_c3RedCmp : decodeMegaBlock 3 0x266 4 = some c3RedCmpOps := by decide
private theorem cert_c3RedBrLt : checkBranchAt 3 0x272 4 .x13 .x14 20 4 = true := by decide
private theorem cert_c3RedBrGt : checkBranchAt 3 0x276 4 .x14 .x13 10 4 = true := by decide
private theorem cert_c3RedDec :
    decodeMegaBlock 3 0x27a 1 = some [(0x27a, .imm .addi .x6 .x6 (-4), 2)] := by decide
private theorem cert_c3RedBrLp : checkBranchAt 3 0x27c 3 .x6 .x0 (-22) 4 = true := by decide
private theorem cert_c3RedSubPrep : decodeMegaBlock 3 0x280 2 = some c3RedSubPrepOps := by decide
private theorem cert_c3RedSubJ : checkJalAt 3 0x284 .x0 (c3RelI64 0x238 0x284) 2 = true := by decide
private theorem cert_c3RedRet : checkJalrAt 3 0x286 .x1 = true := by decide

private theorem words32Nat_cmp_top (xs ms : L32) (k : Nat) (hxsL : xs.length = k + 1)
    (hmsL : ms.length = k + 1) :
    let xh := xs[k]'(by lia)
    let mh := ms[k]'(by lia)
    (xh.toNat < mh.toNat → words32Nat xs < words32Nat ms) ∧
    (mh.toNat < xh.toNat → words32Nat ms < words32Nat xs) ∧
    (xh = mh → (words32Nat xs < words32Nat ms ↔
      words32Nat (xs.take k) < words32Nat (ms.take k))) := by
  have hsplit : ∀ (ls : L32) (hlen : ls.length = k + 1),
      words32Nat ls = words32Nat (ls.take k) + 2 ^ (32 * k) * (ls[k]'(by lia)).toNat := by
    intro ls hlen
    have heq : ls = ls.take k ++ [ls[k]'(by lia)] := by
      apply List.ext_getElem (by simp [hlen])
      intro i hi _
      by_cases hik : i < k
      · rw [List.getElem_append_left (by simp [hlen]; exact hik), List.getElem_take]
      · have hik' : i = k := by simp [hlen] at hi; lia
        subst hik'
        rw [List.getElem_append_right (by simp [hlen])]
        simp [hlen]
    have hw := congrArg words32Nat heq
    rw [words32Nat_append] at hw
    simp only [List.length_take, hlen, Nat.min_eq_left (by lia : k ≤ k + 1),
      words32Nat_cons, words32Nat_nil, Nat.mul_zero, Nat.add_zero] at hw
    exact hw
  have h1 := hsplit xs hxsL
  have h2 := hsplit ms hmsL
  have hlt1 : words32Nat (xs.take k) < 2 ^ (32 * k) := by
    have := words32Nat_lt (xs.take k); simp only [List.length_take, hxsL,
      Nat.min_eq_left (by lia : k ≤ k + 1)] at this; exact this
  have hlt2 : words32Nat (ms.take k) < 2 ^ (32 * k) := by
    have := words32Nat_lt (ms.take k); simp only [List.length_take, hmsL,
      Nat.min_eq_left (by lia : k ≤ k + 1)] at this; exact this
  have hpos : 0 < 2 ^ (32 * k) := Nat.pow_pos (by decide)
  refine ⟨fun hlt => ?_, fun hgt => ?_, fun heq => ?_⟩
  · rw [h1, h2]
    have hmul : (xs[k]'(by lia)).toNat * 2 ^ (32 * k) + 2 ^ (32 * k) ≤
        (ms[k]'(by lia)).toNat * 2 ^ (32 * k) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by lia)
    have hc1 := Nat.mul_comm (2 ^ (32 * k)) (xs[k]'(by lia)).toNat
    have hc2 := Nat.mul_comm (2 ^ (32 * k)) (ms[k]'(by lia)).toNat
    lia
  · rw [h1, h2]
    have hmul : (ms[k]'(by lia)).toNat * 2 ^ (32 * k) + 2 ^ (32 * k) ≤
        (xs[k]'(by lia)).toNat * 2 ^ (32 * k) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by lia)
    have hc1 := Nat.mul_comm (2 ^ (32 * k)) (xs[k]'(by lia)).toNat
    have hc2 := Nat.mul_comm (2 ^ (32 * k)) (ms[k]'(by lia)).toNat
    lia
  · rw [h1, h2, heq]; lia

theorem c3_red_once_exec (c0 : CSt) (im0 : Imem) (pX pM ra : W32) (xs ms : L32)
    (hxsL : xs.length = 8) (hmsL : ms.length = 8)
    (hxLo : megaImageBytes 3 ≤ pX.toNat) (hx4 : pX.toNat % 4 = 0) (hxHi : pX.toNat + 32 ≤ 0x1000)
    (hxRd : readWords im0 pX 8 = xs)
    (hm4 : pM.toNat % 4 = 0) (hmHi : pM.toNat + 32 ≤ 0x1000) (hmRd : readWords im0 pM 8 = ms)
    (hdisj : pX = pM ∨ pX.toNat + 32 ≤ pM.toNat ∨ pM.toNat + 32 ≤ pX.toNat)
    (hpc : c0.pc = 0x264#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0) (h8 : getSReg c0 .x8 = pX) (h12 : getSReg c0 .x12 = pM)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) :
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
      imemAgreeOutside im0 im1 (pX.toNat / 4) (pX.toNat / 4 + 8) ∧
      readWords im1 pX 8 =
        (if words32Nat xs < words32Nat ms then xs
         else natToWords32 8 (words32Nat xs - words32Nat ms)) ∧
      getSReg c1 .x2 = getSReg c0 .x2 ∧ getSReg c1 .x8 = pX := by
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  -- Helper: execute subtraction tail at 0x280 when ms ≤ xs
  have hSubTail : ∀ (cS : CSt), words32Nat ms ≤ words32Nat xs →
      cS.pc = 0x280#32 → cS.trapped = false → cS.pendingWb = none →
      getSReg cS .x8 = pX → getSReg cS .x12 = pM → getSReg cS .x1 = ra →
      getSReg cS .x2 = getSReg c0 .x2 →
      ∃ tr c1 im1,
        commProj tr = [] ∧
        CoreIoExec 3 tr (fun c im => c = cS ∧ im = im0)
          (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 3 im) ∧
        c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
        imemAgreeOutside im0 im1 (pX.toNat / 4) (pX.toNat / 4 + 8) ∧
        readWords im1 pX 8 = natToWords32 8 (words32Nat xs - words32Nat ms) ∧
        getSReg c1 .x2 = getSReg c0 .x2 ∧ getSReg c1 .x8 = pX := by
    intro cS hle hpcS hntS hnpS h8S h12S h1S h2S
    let rP := evalMegaBlock c3RedSubPrepOps cS im0 []
    have hblkP := coreIoExec_of_megaBlock 3 2 0x280 c3RedSubPrepOps cert_c3RedSubPrep cS im0 []
      hpcS hntS hnpS hld (by simp only [c3RedSubPrepOps, mpC, mp0, mpB, and_self])
    dsimp only at hblkP
    have hpcP : rP.1.pc = 0x284#32 := by rw [evalMegaBlock_pc, hpcS]; decide
    have hntP : rP.1.trapped = false := (evalMegaBlock_trapped ..).trans hntS
    have hnpP : rP.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpS
    have hregP : getSReg rP.1 .x10 = pX ∧ getSReg rP.1 .x11 = pX ∧ getSReg rP.1 .x12 = pM ∧
        getSReg rP.1 .x1 = ra ∧ getSReg rP.1 .x2 = getSReg c0 .x2 ∧ getSReg rP.1 .x8 = pX := by
      simp only [rP, c3RedSubPrepOps, evC, ev0, exB, ebA, getSReg_with_pc,
          getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11, reduceCtorEq,
          ↓reduceIte, c3_getSReg_x0, BitVec.zero_add, h8S, h12S, h1S, h2S, and_self]
    have hj := coreIoExec_jal_tgt 3 0x284 .x0 (c3RelI64 0x238 0x284) 2 0x238#32 0x286#32
      cert_c3RedSubJ (by decide) (by decide) (by decide) rP.1 im0 hpcP hntP hnpP hld
    let cJ := { setSReg rP.1 .x0 0x286#32 with pc := 0x238#32 }
    obtain ⟨trSb, c1, im1, hcmSb, hexSb, hpc1, hnt1, hnp1, hld1, hag1, hrd1, _, hfr1⟩ :=
      c3_sub8_exec cJ im0 pX pX pM ra xs ms hxsL hmsL hxLo hx4 hxHi hx4 hxHi hxRd
        hm4 hmHi hmRd (Or.inl rfl) hdisj rfl (by simp only [cJ, setSReg_trapped, hntP])
        (by simp only [cJ, setSReg_pendingWb, hnpP]) hld
        (by rw [getSReg_with_pc]; exact hregP.1) (by rw [getSReg_with_pc]; exact hregP.2.1)
        (by rw [getSReg_with_pc]; exact hregP.2.2.1) (by rw [getSReg_with_pc]; exact hregP.2.2.2.1)
        hraEv
    have hmodEq : (words32Nat xs + 2 ^ 256 - words32Nat ms) % 2 ^ 256 =
        words32Nat xs - words32Nat ms := by
      have hlt := words32Nat_lt_pow256 hxsL
      have heq : words32Nat xs + 2 ^ 256 - words32Nat ms =
        (words32Nat xs - words32Nat ms) + 2 ^ 256 := by lia
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by lia)]
    rw [hmodEq] at hrd1
    refine ⟨_, c1, im1, ?_,
      (hblkP.trans (hj.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hexSb.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
      hpc1, hnt1, hnp1, hld1, hag1, hrd1, ?_, ?_⟩
    · simp only [commProj_append, show commProj (evalMegaBlock c3RedSubPrepOps cS im0 []).2.2.2 =
        [] from rfl, show commProj [(0x284#32, .pure)] = [] from rfl, hcmSb, List.nil_append]
    · rw [hfr1 .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)]
      simp only [cJ, getSReg_with_pc, setSReg, hregP.2.2.2.2.1]
    · rw [hfr1 .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)]
      simp only [cJ, getSReg_with_pc, setSReg, hregP.2.2.2.2.2]
  -- Inductive comparison loop from limb k down to 0
  have hLoop : ∀ (k : Nat) (hk : k < 8) (cL : CSt),
      (words32Nat xs < words32Nat ms ↔
        words32Nat (xs.take (k + 1)) < words32Nat (ms.take (k + 1))) →
      cL.pc = 0x266#32 → cL.trapped = false → cL.pendingWb = none →
      getSReg cL .x6 = w32 (4 * k) → getSReg cL .x8 = pX → getSReg cL .x12 = pM →
      getSReg cL .x1 = ra → getSReg cL .x2 = getSReg c0 .x2 →
      ∃ tr c1 im1,
        commProj tr = [] ∧
        CoreIoExec 3 tr (fun c im => c = cL ∧ im = im0)
          (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 3 im) ∧
        c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
        imemAgreeOutside im0 im1 (pX.toNat / 4) (pX.toNat / 4 + 8) ∧
        readWords im1 pX 8 =
          (if words32Nat xs < words32Nat ms then xs
           else natToWords32 8 (words32Nat xs - words32Nat ms)) ∧
        getSReg c1 .x2 = getSReg c0 .x2 ∧ getSReg c1 .x8 = pX := by
    intro k
    induction k with
    | zero =>
      intro _ cL hiff hpcL hntL hnpL h6L h8L h12L h1L h2L
      have hlocX : isLocalWordAddr (pX + w32 0 + 0#32) := by
        rw [BitVec.add_zero, BitVec.add_zero]; exact ⟨by lia, hx4⟩
      have hlocM : isLocalWordAddr (pM + w32 0 + 0#32) := by
        rw [BitVec.add_zero, BitVec.add_zero]; exact ⟨by lia, hm4⟩
      have hx0 : im0.readWord ((pX + w32 0 + 0#32).extractLsb' 2 10) = xs[0]'(by lia) := by
        have h := readWords_getElem im0 pX 8 0 (by decide) hxHi
        simpa [hxRd, BitVec.add_zero] using h.symm
      have hm0 : im0.readWord ((pM + w32 0 + 0#32).extractLsb' 2 10) = ms[0]'(by lia) := by
        have h := readWords_getElem im0 pM 8 0 (by decide) hmHi
        simpa [hmRd, BitVec.add_zero] using h.symm
      let rC := evalMegaBlock c3RedCmpOps cL im0 []
      have hblkC := coreIoExec_of_megaBlock 3 4 0x266 c3RedCmpOps cert_c3RedCmp cL im0 []
        hpcL hntL hnpL hld (by simp only [c3RedCmpOps, mpC, mp0, mpB, mpL, exB, exL, ebA,
                getSReg_with_pc, getSReg_setSReg_ite _ hw13,
                getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, h6L, h8L,
                h12L, i64w (0 : Int64) 0#32, hlocX, hlocM, and_self])
      dsimp only at hblkC
      have hpcC : rC.1.pc = 0x272#32 := by rw [evalMegaBlock_pc, hpcL]; decide
      have hntC : rC.1.trapped = false := (evalMegaBlock_trapped ..).trans hntL
      have hnpC : rC.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpL
      have hregC : getSReg rC.1 .x13 = xs[0]'(by lia) ∧ getSReg rC.1 .x14 = ms[0]'(by lia) ∧
          getSReg rC.1 .x6 = 0#32 ∧ getSReg rC.1 .x8 = pX ∧ getSReg rC.1 .x12 = pM ∧
          getSReg rC.1 .x1 = ra ∧ getSReg rC.1 .x2 = getSReg c0 .x2 := by
        simp only [rC, c3RedCmpOps, evC, ev0, exB, exL, ebA, getSReg_with_pc,
            getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, reduceCtorEq,
            ↓reduceIte, h6L, h8L, h12L, h1L, h2L, i64w (0 : Int64) 0#32, hx0, hm0,
            and_self]
      have hbrLt := coreIoExec_branch_tgt 3 0x272 4 .x13 .x14 20 4 0x286#32 0x276#32 cert_c3RedBrLt
        (by decide) (by decide) (by decide) rC.1 im0 hpcC hntC hnpC hld
      have hiff0 : words32Nat xs < words32Nat ms ↔
        (xs[0]'(by lia)).toNat < (ms[0]'(by lia)).toNat := by
        rw [hiff]
        rcases xs with _ | ⟨x0, _⟩; · simp at hxsL
        rcases ms with _ | ⟨m0, _⟩; · simp at hmsL
        simp [words32Nat]
      by_cases hlt : (xs[0]'(by lia)).toNat < (ms[0]'(by lia)).toNat
      · have hcT : branchCond 4 (getSReg rC.1 .x13) (getSReg rC.1 .x14) = true := by
          rw [hregC.1, hregC.2.1]; simp [branchCond, BitVec.ult, hlt]
        have hbrLt' : CoreIoExec 3 [(0x272#32, .pure)] (fun c im => c = rC.1 ∧ im = im0)
            (fun c im => c = { rC.1 with pc := 0x286#32 } ∧ im = im0 ∧ c.trapped = false ∧
              c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbrLt
        have hrt := coreIoExec_jalr 3 0x286 .x1 cert_c3RedRet { rC.1 with pc := 0x286#32 } im0
          rfl hntC hnpC hld (by rw [getSReg_with_pc, hregC.2.2.2.2.2.1]; exact hraEv)
        refine ⟨_,
          { { rC.1 with pc := 0x286#32 } with pc := getSReg { rC.1 with pc := 0x286#32 } .x1 },
          im0, ?_, (hblkC.trans (hbrLt'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
            (hrt.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
          by rw [getSReg_with_pc]; exact hregC.2.2.2.2.2.1, hntC, hnpC, hld,
          imemAgreeOutside_refl im0 (pX.toNat / 4) (pX.toNat / 4 + 8),
          by rw [ite_eq_left (hiff0.mpr hlt)]; exact hxRd,
          by rw [getSReg_with_pc, getSReg_with_pc]; exact hregC.2.2.2.2.2.2,
          by rw [getSReg_with_pc, getSReg_with_pc]; exact hregC.2.2.2.1⟩
        simp only [commProj_append, show commProj (evalMegaBlock c3RedCmpOps cL im0 []).2.2.2 =
          [] from rfl, show commProj [(0x272#32, .pure)] = [] from rfl,
          show commProj [(0x286#32, .pure)] = [] from rfl, List.nil_append]
      · have hle : words32Nat ms ≤ words32Nat xs := by
          have := mt hiff0.mp hlt; lia
        have hcF : branchCond 4 (getSReg rC.1 .x13) (getSReg rC.1 .x14) = false := by
          rw [hregC.1, hregC.2.1]; simp [branchCond, BitVec.ult, hlt]
        let c76 := { rC.1 with pc := 0x276#32 }
        have hbrLt' : CoreIoExec 3 [(0x272#32, .pure)] (fun c im => c = rC.1 ∧ im = im0)
            (fun c im => c = c76 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
              MegaImemLoaded 3 im) := by simpa [hcF, c76] using hbrLt
        have hbrGt := coreIoExec_branch_tgt 3 0x276 4 .x14 .x13 10 4 0x280#32 0x27a#32
          cert_c3RedBrGt
          (by decide) (by decide) (by decide) c76 im0 rfl hntC hnpC hld
        by_cases hgt : (ms[0]'(by lia)).toNat < (xs[0]'(by lia)).toNat
        · have hcGT : branchCond 4 (getSReg c76 .x14) (getSReg c76 .x13) = true := by
            simp only [c76, getSReg_with_pc, hregC.1, hregC.2.1, branchCond, BitVec.ult, hgt,
              decide_true]
          have hbrGt' : CoreIoExec 3 [(0x276#32, .pure)] (fun c im => c = c76 ∧ im = im0)
              (fun c im => c = { c76 with pc := 0x280#32 } ∧ im = im0 ∧ c.trapped = false ∧
                c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcGT] using hbrGt
          obtain ⟨trS, c1, im1, hcmS, hexS, hpc1, hnt1, hnp1, hld1, hag1, hrd1, h2_1, h8_1⟩ :=
            hSubTail { c76 with pc := 0x280#32 } hle rfl hntC hnpC
              (by rw [getSReg_with_pc, getSReg_with_pc]; exact hregC.2.2.2.1)
              (by rw [getSReg_with_pc, getSReg_with_pc]; exact hregC.2.2.2.2.1)
              (by rw [getSReg_with_pc, getSReg_with_pc]; exact hregC.2.2.2.2.2.1)
              (by rw [getSReg_with_pc, getSReg_with_pc]; exact hregC.2.2.2.2.2.2)
          refine ⟨_, c1, im1, ?_,
            ((hblkC.trans (hbrLt'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
              (hbrGt'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
              (hexS.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
            hpc1, hnt1, hnp1, hld1, hag1, by rw [ite_eq_right (by lia)]; exact hrd1, h2_1, h8_1⟩
          simp only [commProj_append, show commProj (evalMegaBlock c3RedCmpOps cL im0 []).2.2.2 =
            [] from rfl, show commProj [(0x272#32, .pure)] = [] from rfl,
            show commProj [(0x276#32, .pure)] = [] from rfl, hcmS, List.nil_append]
        · have hcGF : branchCond 4 (getSReg c76 .x14) (getSReg c76 .x13) = false := by
            simp only [c76, getSReg_with_pc, hregC.1, hregC.2.1, branchCond, BitVec.ult, hgt,
              decide_false]
          let c7a := { c76 with pc := 0x27a#32 }
          have hbrGt' : CoreIoExec 3 [(0x276#32, .pure)] (fun c im => c = c76 ∧ im = im0)
              (fun c im => c = c7a ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
                MegaImemLoaded 3 im) := by simpa [hcGF, c7a] using hbrGt
          let decOps : List (Nat × MegaMiniOp × Nat) := [(0x27a, .imm .addi .x6 .x6 (-4), 2)]
          let rD := evalMegaBlock decOps c7a im0 []
          have hblkD := coreIoExec_of_megaBlock 3 1 0x27a decOps cert_c3RedDec c7a im0 []
            rfl hntC hnpC hld (by simp only [decOps, mpC, mp0,
                mpI, and_self])
          dsimp only at hblkD
          have hpcD : rD.1.pc = 0x27c#32 := by rw [evalMegaBlock_pc]; dsimp [c7a]; decide
          have hntD : rD.1.trapped = false := (evalMegaBlock_trapped ..).trans hntC
          have hnpD : rD.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpC
          have h6D : getSReg rD.1 .x6 = 0xfffffffc#32 := by
            simp only [rD, decOps, evC, ev0,
                exI, eiA,
                getSReg_with_pc, getSReg_setSReg_same _ hw6, c7a, c76, hregC.2.2.1]; decide
          have hbrLp := coreIoExec_branch_tgt 3 0x27c 3 .x6 .x0 (-22) 4 0x266#32 0x280#32
            cert_c3RedBrLp (by decide) (by decide) (by decide) rD.1 im0 hpcD hntD hnpD hld
          have hcLF : branchCond 3 (getSReg rD.1 .x6) (getSReg rD.1 .x0) = false := by
            rw [h6D, c3_getSReg_x0]; decide
          have hbrLp' : CoreIoExec 3 [(0x27c#32, .pure)] (fun c im => c = rD.1 ∧ im = im0)
              (fun c im => c = { rD.1 with pc := 0x280#32 } ∧ im = im0 ∧ c.trapped = false ∧
                c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcLF] using hbrLp
          have hfrD : ∀ r, r ≠ .x6 → getSReg rD.1 r = getSReg rC.1 r := fun r hr => by
            simp only [rD, decOps, evC, ev0,
                exI, getSReg_with_pc,
                getSReg_setSReg_ite _ hw6, ite_eq_right hr, c7a, c76]
          obtain ⟨trS, c1, im1, hcmS, hexS, hpc1, hnt1, hnp1, hld1, hag1, hrd1, h2_1, h8_1⟩ :=
            hSubTail { rD.1 with pc := 0x280#32 } hle rfl hntD hnpD
              (by rw [getSReg_with_pc, hfrD .x8 (by decide)]; exact hregC.2.2.2.1)
              (by rw [getSReg_with_pc, hfrD .x12 (by decide)]; exact hregC.2.2.2.2.1)
              (by rw [getSReg_with_pc, hfrD .x1 (by decide)]; exact hregC.2.2.2.2.2.1)
              (by rw [getSReg_with_pc, hfrD .x2 (by decide)]; exact hregC.2.2.2.2.2.2)
          refine ⟨_, c1, im1, ?_,
            ((((hblkC.trans (hbrLt'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
              (hbrGt'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
              (hblkD.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
              (hbrLp'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
              (hexS.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
            hpc1, hnt1, hnp1, hld1, hag1, by rw [ite_eq_right (by lia)]; exact hrd1, h2_1, h8_1⟩
          simp only [commProj_append, show commProj (evalMegaBlock c3RedCmpOps cL im0 []).2.2.2 =
            [] from rfl, show commProj [(0x272#32, .pure)] = [] from rfl,
            show commProj [(0x276#32, .pure)] = [] from rfl,
            show commProj (evalMegaBlock decOps c7a im0 []).2.2.2 = [] from rfl,
            show commProj [(0x27c#32, .pure)] = [] from rfl, hcmS, List.nil_append]
    | succ m ih =>
      intro hk cL hiff hpcL hntL hnpL h6L h8L h12L h1L h2L
      have hlocX : isLocalWordAddr (pX + w32 (4 * (m + 1)) + 0#32) := by
        rw [BitVec.add_zero]; exact addr_off_local pX (4 * (m + 1)) (by lia) hx4 (by lia)
      have hlocM : isLocalWordAddr (pM + w32 (4 * (m + 1)) + 0#32) := by
        rw [BitVec.add_zero]; exact addr_off_local pM (4 * (m + 1)) (by lia) hm4 (by lia)
      have hxk : im0.readWord ((pX + w32 (4 * (m + 1)) + 0#32).extractLsb' 2 10) =
          xs[m + 1]'(by lia) := by
        have h := readWords_getElem im0 pX 8 (m + 1) (by lia) hxHi
        simpa [hxRd, BitVec.add_zero] using h.symm
      have hmk : im0.readWord ((pM + w32 (4 * (m + 1)) + 0#32).extractLsb' 2 10) =
          ms[m + 1]'(by lia) := by
        have h := readWords_getElem im0 pM 8 (m + 1) (by lia) hmHi
        simpa [hmRd, BitVec.add_zero] using h.symm
      let rC := evalMegaBlock c3RedCmpOps cL im0 []
      have hblkC := coreIoExec_of_megaBlock 3 4 0x266 c3RedCmpOps cert_c3RedCmp cL im0 []
        hpcL hntL hnpL hld (by simp only [c3RedCmpOps, mpC, mp0, mpB, mpL, exB, exL, ebA,
                getSReg_with_pc, getSReg_setSReg_ite _ hw13,
                getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, h6L, h8L,
                h12L, i64w (0 : Int64) 0#32, hlocX, hlocM, and_self])
      dsimp only at hblkC
      have hpcC : rC.1.pc = 0x272#32 := by rw [evalMegaBlock_pc, hpcL]; decide
      have hntC : rC.1.trapped = false := (evalMegaBlock_trapped ..).trans hntL
      have hnpC : rC.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpL
      have hregC : getSReg rC.1 .x13 = xs[m + 1]'(by lia) ∧
          getSReg rC.1 .x14 = ms[m + 1]'(by lia) ∧ getSReg rC.1 .x6 = w32 (4 * (m + 1)) ∧
          getSReg rC.1 .x8 = pX ∧ getSReg rC.1 .x12 = pM ∧
          getSReg rC.1 .x1 = ra ∧ getSReg rC.1 .x2 = getSReg c0 .x2 := by
        simp only [rC, c3RedCmpOps, evC, ev0, exB, exL, ebA, getSReg_with_pc,
            getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, reduceCtorEq,
            ↓reduceIte, h6L, h8L, h12L, h1L, h2L, i64w (0 : Int64) 0#32, hxk, hmk,
            and_self]
      have hbrLt := coreIoExec_branch_tgt 3 0x272 4 .x13 .x14 20 4 0x286#32 0x276#32 cert_c3RedBrLt
        (by decide) (by decide) (by decide) rC.1 im0 hpcC hntC hnpC hld
      have htkX : (xs.take (m + 2)).length = (m + 1) + 1 := by simp [hxsL]; lia
      have htkM : (ms.take (m + 2)).length = (m + 1) + 1 := by simp [hmsL]; lia
      have hcmp := words32Nat_cmp_top (xs.take (m + 2)) (ms.take (m + 2)) (m + 1) htkX htkM
      simp only [List.getElem_take, List.take_take,
        Nat.min_eq_left (by lia : m + 1 ≤ m + 2)] at hcmp
      by_cases hlt : (xs[m + 1]'(by lia)).toNat < (ms[m + 1]'(by lia)).toNat
      · have hcT : branchCond 4 (getSReg rC.1 .x13) (getSReg rC.1 .x14) = true := by
          rw [hregC.1, hregC.2.1]; simp [branchCond, BitVec.ult, hlt]
        have hbrLt' : CoreIoExec 3 [(0x272#32, .pure)] (fun c im => c = rC.1 ∧ im = im0)
            (fun c im => c = { rC.1 with pc := 0x286#32 } ∧ im = im0 ∧ c.trapped = false ∧
              c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbrLt
        have hrt := coreIoExec_jalr 3 0x286 .x1 cert_c3RedRet { rC.1 with pc := 0x286#32 } im0
          rfl hntC hnpC hld (by rw [getSReg_with_pc, hregC.2.2.2.2.2.1]; exact hraEv)
        refine ⟨_,
          { { rC.1 with pc := 0x286#32 } with pc := getSReg { rC.1 with pc := 0x286#32 } .x1 },
          im0, ?_, (hblkC.trans (hbrLt'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
            (hrt.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
          by rw [getSReg_with_pc]; exact hregC.2.2.2.2.2.1, hntC, hnpC, hld,
          imemAgreeOutside_refl im0 (pX.toNat / 4) (pX.toNat / 4 + 8),
          by rw [ite_eq_left (hiff.mpr (hcmp.1 hlt))]; exact hxRd,
          by rw [getSReg_with_pc, getSReg_with_pc]; exact hregC.2.2.2.2.2.2,
          by rw [getSReg_with_pc, getSReg_with_pc]; exact hregC.2.2.2.1⟩
        simp only [commProj_append, show commProj (evalMegaBlock c3RedCmpOps cL im0 []).2.2.2 =
          [] from rfl, show commProj [(0x272#32, .pure)] = [] from rfl,
          show commProj [(0x286#32, .pure)] = [] from rfl, List.nil_append]
      · have hcF : branchCond 4 (getSReg rC.1 .x13) (getSReg rC.1 .x14) = false := by
          rw [hregC.1, hregC.2.1]; simp [branchCond, BitVec.ult, hlt]
        let c76 := { rC.1 with pc := 0x276#32 }
        have hbrLt' : CoreIoExec 3 [(0x272#32, .pure)] (fun c im => c = rC.1 ∧ im = im0)
            (fun c im => c = c76 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
              MegaImemLoaded 3 im) := by simpa [hcF, c76] using hbrLt
        have hbrGt := coreIoExec_branch_tgt 3 0x276 4 .x14 .x13 10 4 0x280#32 0x27a#32
          cert_c3RedBrGt
          (by decide) (by decide) (by decide) c76 im0 rfl hntC hnpC hld
        by_cases hgt : (ms[m + 1]'(by lia)).toNat < (xs[m + 1]'(by lia)).toNat
        · have hle : words32Nat ms ≤ words32Nat xs := by
            have h1 := hcmp.2.1 hgt
            have : ¬ (words32Nat xs < words32Nat ms) := fun h => by
              have h2 : words32Nat (xs.take (m + 2)) < words32Nat (ms.take (m + 2)) := hiff.mp h
              lia
            lia
          have hcGT : branchCond 4 (getSReg c76 .x14) (getSReg c76 .x13) = true := by
            simp only [c76, getSReg_with_pc, hregC.1, hregC.2.1, branchCond, BitVec.ult, hgt,
              decide_true]
          have hbrGt' : CoreIoExec 3 [(0x276#32, .pure)] (fun c im => c = c76 ∧ im = im0)
              (fun c im => c = { c76 with pc := 0x280#32 } ∧ im = im0 ∧ c.trapped = false ∧
                c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcGT] using hbrGt
          obtain ⟨trS, c1, im1, hcmS, hexS, hpc1, hnt1, hnp1, hld1, hag1, hrd1, h2_1, h8_1⟩ :=
            hSubTail { c76 with pc := 0x280#32 } hle rfl hntC hnpC
              (by simp only [c76, getSReg_with_pc]; exact hregC.2.2.2.1)
              (by simp only [c76, getSReg_with_pc]; exact hregC.2.2.2.2.1)
              (by simp only [c76, getSReg_with_pc]; exact hregC.2.2.2.2.2.1)
              (by simp only [c76, getSReg_with_pc]; exact hregC.2.2.2.2.2.2)
          refine ⟨_, c1, im1, ?_,
            ((hblkC.trans (hbrLt'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
              (hbrGt'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
              (hexS.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
            hpc1, hnt1, hnp1, hld1, hag1, by rw [ite_eq_right (by lia)]; exact hrd1, h2_1, h8_1⟩
          simp only [commProj_append, show commProj (evalMegaBlock c3RedCmpOps cL im0 []).2.2.2 =
            [] from rfl, show commProj [(0x272#32, .pure)] = [] from rfl,
            show commProj [(0x276#32, .pure)] = [] from rfl, hcmS, List.nil_append]
        · have heqTop : xs[m + 1]'(by lia) = ms[m + 1]'(by lia) :=
            BitVec.eq_of_toNat_eq (by lia)
          have hcGF : branchCond 4 (getSReg c76 .x14) (getSReg c76 .x13) = false := by
            simp only [c76, getSReg_with_pc, hregC.1, hregC.2.1, branchCond, BitVec.ult, hgt,
              decide_false]
          let c7a := { c76 with pc := 0x27a#32 }
          have hbrGt' : CoreIoExec 3 [(0x276#32, .pure)] (fun c im => c = c76 ∧ im = im0)
              (fun c im => c = c7a ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
                MegaImemLoaded 3 im) := by simpa [hcGF, c7a] using hbrGt
          let decOps : List (Nat × MegaMiniOp × Nat) := [(0x27a, .imm .addi .x6 .x6 (-4), 2)]
          let rD := evalMegaBlock decOps c7a im0 []
          have hblkD := coreIoExec_of_megaBlock 3 1 0x27a decOps cert_c3RedDec c7a im0 []
            rfl hntC hnpC hld (by simp only [decOps, mpC, mp0,
                mpI, and_self])
          dsimp only at hblkD
          have hpcD : rD.1.pc = 0x27c#32 := by rw [evalMegaBlock_pc]; dsimp [c7a]; decide
          have hntD : rD.1.trapped = false := (evalMegaBlock_trapped ..).trans hntC
          have hnpD : rD.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpC
          have h6D : getSReg rD.1 .x6 = w32 (4 * m) := by
            have hm4 : (-4 : Int64).toBitVec.setWidth 32 = 0xfffffffc#32 := by decide
            simp only [rD, decOps, evC, ev0,
                exI, eiA,
                getSReg_with_pc, getSReg_setSReg_same _ hw6, c7a, c76, hregC.2.2.1,
                hm4]
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
            lia
          have hbrLp := coreIoExec_branch_tgt 3 0x27c 3 .x6 .x0 (-22) 4 0x266#32 0x280#32
            cert_c3RedBrLp (by decide) (by decide) (by decide) rD.1 im0 hpcD hntD hnpD hld
          have hcLT : branchCond 3 (getSReg rD.1 .x6) (getSReg rD.1 .x0) = true := by
            rw [h6D, c3_getSReg_x0]
            have h6N : (w32 (4 * m)).toNat = 4 * m := by
              simp only [BitVec.toNat_ofNat]; lia
            have hi : (w32 (4 * m)).toInt = ((4 * m : Nat) : Int) := by
              rw [BitVec.toInt_eq_toNat_cond, h6N]
              have : 2 * (4 * m) < 2 ^ 32 := by lia
              simp only [this, ↓reduceIte]
            simp only [branchCond, BitVec.slt, hi, show (0#32 : W32).toInt = 0 from rfl,
              show ¬ (((4 * m : Nat) : Int) < 0) by lia, decide_false, Bool.not_false]
          have hbrLp' : CoreIoExec 3 [(0x27c#32, .pure)] (fun c im => c = rD.1 ∧ im = im0)
              (fun c im => c = { rD.1 with pc := 0x266#32 } ∧ im = im0 ∧ c.trapped = false ∧
                c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcLT] using hbrLp
          have hfrD : ∀ r, r ≠ .x6 → getSReg rD.1 r = getSReg rC.1 r := fun r hr => by
            simp only [rD, decOps, evC, ev0,
                exI, getSReg_with_pc,
                getSReg_setSReg_ite _ hw6, ite_eq_right hr, c7a, c76]
          obtain ⟨trR, c1, im1, hcmR, hexR, hrest⟩ :=
            ih (by lia) { rD.1 with pc := 0x266#32 } (hiff.trans (hcmp.2.2 heqTop)) rfl hntD hnpD
              (by rw [getSReg_with_pc]; exact h6D)
              (by rw [getSReg_with_pc, hfrD .x8 (by decide)]; exact hregC.2.2.2.1)
              (by rw [getSReg_with_pc, hfrD .x12 (by decide)]; exact hregC.2.2.2.2.1)
              (by rw [getSReg_with_pc, hfrD .x1 (by decide)]; exact hregC.2.2.2.2.2.1)
              (by rw [getSReg_with_pc, hfrD .x2 (by decide)]; exact hregC.2.2.2.2.2.2)
          refine ⟨_, c1, im1, ?_,
            ((((hblkC.trans (hbrLt'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
              (hbrGt'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
              (hblkD.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
              (hbrLp'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
              (hexR.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)), hrest⟩
          simp only [commProj_append, show commProj (evalMegaBlock c3RedCmpOps cL im0 []).2.2.2 =
            [] from rfl, show commProj [(0x272#32, .pure)] = [] from rfl,
            show commProj [(0x276#32, .pure)] = [] from rfl,
            show commProj (evalMegaBlock decOps c7a im0 []).2.2.2 = [] from rfl,
            show commProj [(0x27c#32, .pure)] = [] from rfl, hcmR, List.nil_append]
  -- Entry at 0x264
  let initOps : List (Nat × MegaMiniOp × Nat) := [(0x264, .imm .addi .x6 .x0 28, 2)]
  let rI := evalMegaBlock initOps c0 im0 []
  have hblkI := coreIoExec_of_megaBlock 3 1 0x264 initOps cert_c3RedInit c0 im0 [] hpc hnt hnp hld
    (by simp only [initOps, mpC, mp0,
            mpI, and_self])
  dsimp only at hblkI
  have hpcI : rI.1.pc = 0x266#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntI : rI.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpI : rI.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hregI : getSReg rI.1 .x6 = w32 (4 * 7) ∧ getSReg rI.1 .x8 = pX ∧ getSReg rI.1 .x12 = pM ∧
      getSReg rI.1 .x1 = ra ∧ getSReg rI.1 .x2 = getSReg c0 .x2 := by
    simp only [rI, initOps, evC, ev0,
        exI, eiA, getSReg_with_pc,
        getSReg_setSReg_ite _ hw6, reduceCtorEq, ↓reduceIte, c3_getSReg_x0,
        BitVec.zero_add, h8, h12, hra, i64w (28 : Int64) 28#32, and_self]
  obtain ⟨trL, c1, im1, hcmL, hexL, hrest⟩ :=
    hLoop 7 (by decide) rI.1 (by simp [List.take_of_length_le (by lia : xs.length ≤ 8),
      List.take_of_length_le (by lia : ms.length ≤ 8)]) hpcI hntI hnpI
      hregI.1 hregI.2.1 hregI.2.2.1 hregI.2.2.2.1 hregI.2.2.2.2
  refine ⟨_, c1, im1, ?_,
    hblkI.trans (hexL.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)), hrest⟩
  simp only [commProj_append, show commProj (evalMegaBlock initOps c0 im0 []).2.2.2 = [] from rfl,
    hcmL, List.nil_append]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
