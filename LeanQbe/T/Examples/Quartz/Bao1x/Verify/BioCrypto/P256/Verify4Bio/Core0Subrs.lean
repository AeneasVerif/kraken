/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.CommonSubrs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.SharedFieldSubrs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core0MulModes

/-!
# Core 0 Helper Subroutines (`P256.Verify4Bio.Core0Subrs`)

Exact `CoreIoExec 0` proofs for all Core 0 (`p256_verify_mega_c0`) utility & arithmetic helpers:
1. `c0_copy8` (`0x7b0`), `c0_wait_c1` (`0x89c`), `c0_ack_c1` (`0x8a8`), `c0_pop8_x16` (`0x8b0`),
   `c0_push8_x16` (`0x8d4`), `c0_push8_x18` (`0x8f8`), `c0_pop8_x19` (`0x91c`).
2. `c0_is_zero8` (`0x7c0`), `c0_eq8` (`0x7d4`), `c0_add8` (`0x7f8`), `c0_sub8` (`0x820`),
   `c0_lt8` (`0x7f0`), `c0_fe_add` (`0x848`), `c0_chk_1_lt_n` (`0x874`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_length readWords_append readWords_getElem
   imemAgreeOutside imemAgreeOutside_writeWord readWords_eq_of_agreeOutside)
open Kraken.RISCV

@[expose] public section

/-! ## 1. Core 0 Stack Frame & CommonSubrs Instantiations -/

def c0Sp : W32 := 0x0ec0#32

def c0Slot (k : Nat) : W32 := w32 (0x0ec0 + 32 * k)

theorem c0Slot_toNat {k : Nat} (hk : k ≤ 8) : (c0Slot k).toNat = 0x0ec0 + 32 * k := by
  simp only [c0Slot, BitVec.toNat_ofNat]
  lia

theorem c0Sp_add_slot {k : Nat} (hk : k ≤ 8) : c0Sp + w32 (32 * k) = c0Slot k := by
  apply BitVec.eq_of_toNat_eq
  rw [c0Slot_toNat hk, BitVec.toNat_add]
  simp only [c0Sp, BitVec.toNat_ofNat]
  lia

theorem c0Slot_agree_ne {im0 im1 : Imem} {d k : Nat} (hd : d ≤ 8) (hk : k ≤ 8) (hne : k ≠ d)
    (hag : imemAgreeOutside im0 im1 ((c0Slot d).toNat / 4) ((c0Slot d).toNat / 4 + 8)) :
    readWords im1 (c0Slot k) 8 = readWords im0 (c0Slot k) 8 := by
  have hdN := c0Slot_toNat hd
  have hkN := c0Slot_toNat hk
  exact readWords_eq_of_agreeOutside hag (by lia) (by lia) (by lia)

private theorem c0_w32_add_neg1 (m : Nat) :
    w32 (m + 1) + (-1 : Int64).toBitVec.setWidth 32 = w32 m := by
  have h : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  rw [h]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  lia

private theorem cert_c0CopyInit :
    decodeMegaBlock 0 0x7b0 1 = some [(0x7b0, .imm .addi .x12 .x0 8, 2)] := by decide
private theorem cert_c0CopyBody :
    decodeMegaBlock 0 0x7b2 5 = some (copyWLoopOps 0x7b2) := by decide
private theorem cert_c0CopyBr : checkBranchAt 0 0x7bc 1 .x12 .x0 (-10) 2 = true := by decide
private theorem cert_c0CopyRet : checkJalrAt 0 0x7be .x1 = true := by decide
private theorem cert_c0WaitSet :
    decodeMegaBlock 0 0x89c 1 = some [(0x89c, .imm .addi .x27 .x0 0x80, 4)] := by decide
private theorem cert_c0WaitOp : checkEvWaitAt 0 0x8a0 .x13 2 = true := by decide
private theorem cert_c0WaitClr : checkEvClrAt 0 0x8a2 .x27 2 = true := by decide
private theorem cert_c0WaitRet : checkJalrAt 0 0x8a4 .x1 = true := by decide
private theorem cert_c0AckOps :
    decodeMegaBlock 0 0x8a8 2 =
      some [(0x8a8, .imm .addi .x13 .x0 0x40, 4), (0x8ac, .evSet .x13, 2)] := by decide
private theorem cert_c0AckRet : checkJalrAt 0 0x8ae .x1 = true := by decide
private theorem cert_c0Pop16A :
    decodeMegaBlock 0 0x8b0 4 = some (pop8UnrollAOps 0x8b0 0) := by decide
private theorem cert_c0Pop16B :
    decodeMegaBlock 0 0x8c0 4 = some (pop8UnrollBOps 0x8b0 0) := by decide
private theorem cert_c0Pop16Ret : checkJalrAt 0 0x8d0 .x1 = true := by decide
private theorem cert_c0Push16A :
    decodeMegaBlock 0 0x8d4 5 = some (push8UnrollAOps 0x8d4 0) := by decide
private theorem cert_c0Push16B :
    decodeMegaBlock 0 0x8e8 4 = some (push8UnrollBOps 0x8d4 0) := by decide
private theorem cert_c0Push16Ret : checkJalrAt 0 0x8f4 .x1 = true := by decide
private theorem cert_c0Push18A :
    decodeMegaBlock 0 0x8f8 5 = some (push8UnrollAOps 0x8f8 2) := by decide
private theorem cert_c0Push18B :
    decodeMegaBlock 0 0x90c 4 = some (push8UnrollBOps 0x8f8 2) := by decide
private theorem cert_c0Push18Ret : checkJalrAt 0 0x918 .x1 = true := by decide
private theorem cert_c0Pop19A :
    decodeMegaBlock 0 0x91c 4 = some (pop8UnrollAOps 0x91c 3) := by decide
private theorem cert_c0Pop19B :
    decodeMegaBlock 0 0x92c 4 = some (pop8UnrollBOps 0x91c 3) := by decide
private theorem cert_c0Pop19Ret : checkJalrAt 0 0x93c .x1 = true := by decide

theorem c0_copy8_exec (c0 : CSt) (im0 : Imem) (dstPtr srcPtr ra : W32) (ws : L32)
    (hwsLen : ws.length = 8) (hpc : c0.pc = 0x7b0#32)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 0 im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = dstPtr) (h11 : getSReg c0 .x11 = srcPtr)
    (hs4 : srcPtr.toNat % 4 = 0) (hsHi : srcPtr.toNat + 32 ≤ 0x1000)
    (hsRead : readWords im0 srcPtr 8 = ws)
    (hdLo : megaImageBytes 0 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (hdisj : dstPtr = srcPtr ∨ dstPtr.toNat + 32 ≤ srcPtr.toNat ∨
      srcPtr.toNat + 32 ≤ dstPtr.toNat) :
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = ws ∧
      ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 →
        getSReg c1 reg = getSReg c0 reg := by
  obtain ⟨c1, im1, hex, hrest⟩ :=
    generic_copy8_exec 0 0x7b0 cert_c0CopyInit cert_c0CopyBody cert_c0CopyBr cert_c0CopyRet
      (by decide) (by decide) (by decide) (by decide) (by decide)
      c0 im0 dstPtr srcPtr ra ws hwsLen hpc hnt hnp hld hra hraEv h10 h11
      hs4 hsHi hsRead hdLo hd4 hdHi hdisj
  exact ⟨_, c1, im1,
    by
      rw [commProj_append, commProj_cons_ite, commProj_copyWLoopTr]
      rfl, hex, hrest⟩

theorem c0_wait_c1_exec (c0 : CSt) (im0 : Imem) (ra : W32)
    (hpc : c0.pc = 0x89c#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) :
    ∃ tr c1,
      commProj tr = [.evWait 0x80#32, .evClr 0x80#24] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => (∃ v, c = setSReg c1 .x13 v) ∧ im = im0) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      ∀ reg, reg ≠ .x27 → reg ≠ .x13 → getSReg c1 reg = getSReg c0 reg := by
  obtain ⟨c1, hex, hrest⟩ :=
    generic_waitEv_exec 0 0x89c 0x80 0x80#24 (by decide) (by decide) (by decide)
      cert_c0WaitSet cert_c0WaitOp cert_c0WaitClr cert_c0WaitRet (by decide) (by decide) (by decide)
      c0 im0 ra hpc hnt hnp hld hra hraEv
  exact ⟨_, c1, rfl, hex, hrest⟩

theorem c0_ack_c1_exec (c0 : CSt) (im0 : Imem) (ra : W32)
    (hpc : c0.pc = 0x8a8#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) :
    ∃ tr c1,
      commProj tr = [.evSet 0x40#24] ∧
      CoreIoExec 0 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      ∀ reg, reg ≠ .x13 → getSReg c1 reg = getSReg c0 reg := by
  obtain ⟨c1, hex, hrest⟩ :=
    generic_ackEv_exec 0 0x8a8 0x40 0x40#24 (by decide) cert_c0AckOps cert_c0AckRet
      (by decide) c0 im0 ra hpc hnt hnp hld hra hraEv
  exact ⟨_, c1, rfl, hex, hrest⟩

theorem c0_pop8_x16_exec (c0 : CSt) (im0 : Imem) (dstPtr ra : W32) (ws : L32)
    (hwsLen : ws.length = 8) (hpc : c0.pc = 0x8b0#32)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 0 im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = dstPtr)
    (hdLo : megaImageBytes 0 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000) :
    ∃ tr c1 im1,
      commProj tr = ws.map (.fifoPop 0) ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = ws ∧
      ∀ reg, getSReg c1 reg = getSReg c0 reg :=
  generic_pop8_unrolled_exec 0 0x8b0 0 cert_c0Pop16A cert_c0Pop16B cert_c0Pop16Ret
    (by decide) (by decide) c0 im0 dstPtr ra ws hwsLen hpc hnt hnp hld hra hraEv h10
    hdLo hd4 hdHi

theorem c0_push8_x16_exec (c0 : CSt) (im0 : Imem) (srcPtr ra : W32) (ws : L32)
    (hwsLen : ws.length = 8) (hpc : c0.pc = 0x8d4#32)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 0 im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = srcPtr)
    (hs4 : srcPtr.toNat % 4 = 0) (hsHi : srcPtr.toNat + 32 ≤ 0x1000)
    (hsRead : readWords im0 srcPtr 8 = ws) :
    ∃ tr c1,
      commProj tr = ws.map (.fifoPush 0) ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      ∀ reg, reg ≠ .x13 → getSReg c1 reg = getSReg c0 reg :=
  generic_push8_unrolled_exec 0 0x8d4 0 cert_c0Push16A cert_c0Push16B cert_c0Push16Ret
    (by decide) (by decide) c0 im0 srcPtr ra ws hwsLen hpc hnt hnp hld hra hraEv h10
    hs4 hsHi hsRead

theorem c0_push8_x18_exec (c0 : CSt) (im0 : Imem) (srcPtr ra : W32) (ws : L32)
    (hwsLen : ws.length = 8) (hpc : c0.pc = 0x8f8#32)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 0 im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = srcPtr)
    (hs4 : srcPtr.toNat % 4 = 0) (hsHi : srcPtr.toNat + 32 ≤ 0x1000)
    (hsRead : readWords im0 srcPtr 8 = ws) :
    ∃ tr c1,
      commProj tr = ws.map (.fifoPush 2) ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      ∀ reg, reg ≠ .x13 → getSReg c1 reg = getSReg c0 reg :=
  generic_push8_unrolled_exec 0 0x8f8 2 cert_c0Push18A cert_c0Push18B cert_c0Push18Ret
    (by decide) (by decide) c0 im0 srcPtr ra ws hwsLen hpc hnt hnp hld hra hraEv h10
    hs4 hsHi hsRead

theorem c0_pop8_x19_exec (c0 : CSt) (im0 : Imem) (dstPtr ra : W32) (ws : L32)
    (hwsLen : ws.length = 8) (hpc : c0.pc = 0x91c#32)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 0 im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = dstPtr)
    (hdLo : megaImageBytes 0 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000) :
    ∃ tr c1 im1,
      commProj tr = ws.map (.fifoPop 3) ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = ws ∧
      ∀ reg, getSReg c1 reg = getSReg c0 reg :=
  generic_pop8_unrolled_exec 0 0x91c 3 cert_c0Pop19A cert_c0Pop19B cert_c0Pop19Ret
    (by decide) (by decide) c0 im0 dstPtr ra ws hwsLen hpc hnt hnp hld hra hraEv h10
    hdLo hd4 hdHi

/-! ## 2. Compact Continuation Step Kit -/

@[irreducible] private noncomputable def stepC (c : CSt) (rd : Reg) (v : W32) (sz : Nat) : CSt :=
  { setSReg c rd v with pc := c.pc + w32 sz }
@[irreducible] private noncomputable def stepPc (c : CSt) (sz : Nat) : CSt :=
  { c with pc := c.pc + w32 sz }

private def regNotIn (r : Reg) (rs : List Reg) : Bool := rs.all (fun x => decide (x ≠ r))

private theorem gr_x0 (c : CSt) : getSReg c .x0 = 0#32 := rfl
private theorem gr_same (c : CSt) {r : Reg} (hw : isWritableSReg r = true) (v : W32) (sz : Nat) :
    getSReg (stepC c r v sz) r = v := by
  unfold stepC
  rw [getSReg_with_pc, getSReg_setSReg_same c hw v]
private theorem gr_ne' (c : CSt) {r1 r2 : Reg} (hne : (r1 != r2) = true) (v : W32) (sz : Nat) :
    getSReg (stepC c r2 v sz) r1 = getSReg c r1 := by
  unfold stepC
  rw [getSReg_with_pc, getSReg_setSReg_ne c (Ne.symm (reg_bne_ne hne)) v]
private theorem gr_ne_mem {c : CSt} {r r2 : Reg} {rs : List Reg} {v v' : W32} {sz : Nat}
    (hni : regNotIn r rs = true) (hm : rs.any (fun x => decide (x = r2)) = true)
    (h : getSReg c r = v') : getSReg (stepC c r2 v sz) r = v' := by
  unfold stepC
  have hne : r2 ≠ r := by
    intro heq
    subst heq
    induction rs with
    | nil => cases hm
    | cons a t ih =>
      simp only [List.any_cons, Bool.or_eq_true, decide_eq_true_eq] at hm
      simp only [regNotIn, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hni
      rcases hm with rfl | ht
      · exact hni.1 rfl
      · exact ih ht hni.2
  rw [getSReg_with_pc, getSReg_setSReg_ne c hne v, h]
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
private theorem pre_bin_skip {pc sz bop rd rs1 rs2 rest c im pops}
    (hrest : ∀ v, MegaBlockPre 0 rest (stepC c rd v sz) im pops) :
    MegaBlockPre 0 ((pc, .bin bop rd rs1 rs2, sz) :: rest) c im pops := by
  have h := hrest (evalMegaBinOp bop (getSReg c rs1) (getSReg c rs2))
  unfold stepC at h
  exact ⟨trivial, h⟩
private theorem pre_imm_skip {pc sz iop rd rs1 imm rest c im pops}
    (hrest : ∀ v, MegaBlockPre 0 rest (stepC c rd v sz) im pops) :
    MegaBlockPre 0 ((pc, .imm iop rd rs1 imm, sz) :: rest) c im pops := by
  have h := hrest (evalMegaImmOp c.pc iop (getSReg c rs1) imm)
  unfold stepC at h
  exact ⟨trivial, h⟩
private theorem pre_add_val {pc sz rd rs1 rs2 rest c im pops v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : v1 + v2 = v)
    (hrest : MegaBlockPre 0 rest (stepC c rd v sz) im pops) :
    MegaBlockPre 0 ((pc, .bin .add rd rs1 rs2, sz) :: rest) c im pops := by
  subst h1 h2 hv
  unfold stepC at hrest
  exact ⟨trivial, hrest⟩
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
private abbrev EvBlk (ops : List (Nat × MegaMiniOp × Nat)) (c : CSt) (im imF : Imem)
    (P : CSt → Prop) : Prop :=
  ∃ cF trF, evalMegaBlock ops c im [] = (cF, imF, [], trF) ∧ commProj trF = [] ∧ P cF
private theorem ev_done {c : CSt} {im : Imem} {P : CSt → Prop} (hp : P c) : EvBlk [] c im im P :=
  ⟨c, [], rfl, rfl, hp⟩
private theorem ev_bin {pc sz bop rd rs1 rs2 rest c im imF P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : evalMegaBinOp bop v1 v2 = v)
    (hrest : EvBlk rest (stepC c rd v sz) im imF P) :
    EvBlk ((pc, .bin bop rd rs1 rs2, sz) :: rest) c im imF P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst h1 h2 hv
  unfold stepC at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ im []
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem ev_add {pc sz rd rs1 rs2 rest c im imF P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : v1 + v2 = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im imF P) :
    EvBlk ((pc, .bin .add rd rs1 rs2, sz) :: rest) c im imF P := ev_bin h1 h2 hv hrest
private theorem ev_sub {pc sz rd rs1 rs2 rest c im imF P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : v1 - v2 = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im imF P) :
    EvBlk ((pc, .bin .sub rd rs1 rs2, sz) :: rest) c im imF P := ev_bin h1 h2 hv hrest
private theorem ev_sltu {pc sz rd rs1 rs2 rest c im imF P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2)
    (hv : (if v1.ult v2 then 1#32 else 0#32) = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im imF P) :
    EvBlk ((pc, .bin .sltu rd rs1 rs2, sz) :: rest) c im imF P := ev_bin h1 h2 hv hrest
private theorem ev_or {pc sz rd rs1 rs2 rest c im imF P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : (v1 ||| v2) = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im imF P) :
    EvBlk ((pc, .bin .or rd rs1 rs2, sz) :: rest) c im imF P := ev_bin h1 h2 hv hrest
private theorem ev_xor {pc sz rd rs1 rs2 rest c im imF P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : (v1 ^^^ v2) = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im imF P) :
    EvBlk ((pc, .bin .xor rd rs1 rs2, sz) :: rest) c im imF P := ev_bin h1 h2 hv hrest
private theorem ev_imm {pc sz iop rd rs1 imm rest c im imF P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : evalMegaImmOp c.pc iop v1 imm = v)
    (hrest : EvBlk rest (stepC c rd v sz) im imF P) :
    EvBlk ((pc, .imm iop rd rs1 imm, sz) :: rest) c im imF P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst h1 hv
  unfold stepC at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ im []
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem ev_addi {pc sz rd rs1 imm rest c im imF P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 + imm.toBitVec.setWidth 32 = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im imF P) :
    EvBlk ((pc, .imm .addi rd rs1 imm, sz) :: rest) c im imF P := ev_imm h1 hv hrest
private theorem ev_auipc {pc sz : Nat} {rd rs1 : Reg} {imm : Int64}
    {rest : List (Nat × MegaMiniOp × Nat)} {c : CSt} {im imF : Imem} {P : CSt → Prop}
    {pcW v : W32} (hpc : c.pc = pcW) (hv : pcW + (imm.toBitVec.setWidth 32 <<< 12) = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im imF P) :
    EvBlk ((pc, .imm .auipc rd rs1 imm, sz) :: rest) c im imF P :=
  ev_imm (v1 := getSReg c rs1) rfl (by change c.pc + _ = v; rw [hpc]; exact hv) hrest
private theorem ev_nop {pc sz rest c im imF P}
    (hrest : EvBlk rest (stepPc c sz) im imF P) :
    EvBlk ((pc, .nop, sz) :: rest) c im imF P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  unfold stepPc at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ im []
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem ev_lw {pc sz rd base ofs ofs32 rest c im imF P bv v}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hv : im.readWord ((bv + ofs32).extractLsb' 2 10) = v)
    (hrest : EvBlk rest (stepC c rd v sz) im imF P) :
    EvBlk ((pc, .lw rd base ofs, sz) :: rest) c im imF P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst hb hofs hv
  unfold stepC at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ im []
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem ev_sw {pc sz rs2 base ofs ofs32 rest c im imF P bv v}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32) (hv : getSReg c rs2 = v)
    (hrest : EvBlk rest (stepPc c sz)
      (im.writeWord ((bv + ofs32).extractLsb' 2 10) v) imF P) :
    EvBlk ((pc, .sw rs2 base ofs, sz) :: rest) c im imF P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst hb hofs hv
  unfold stepPc at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ _ []
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem run_blk {n pc : Nat} {pc' : W32} {ops : List (Nat × MegaMiniOp × Nat)}
    (hcert : decodeMegaBlock 0 pc n = some ops) {c0 : CSt} {im0 imF : Imem} {P : CSt → Prop}
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hpre : MegaBlockPre 0 ops c0 im0 [])
    (hpc' : w32 pc + w32 (blockBytes ops) = pc') (hev : EvBlk ops c0 im0 imF P) :
    ∃ cF trF, commProj trF = [] ∧
      CoreIoExec 0 trF (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cF ∧ im = imF ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      cF.pc = pc' ∧ cF.trapped = false ∧ cF.pendingWb = none ∧ P cF := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hev
  have hblk := coreIoExec_of_megaBlock 0 n pc ops hcert c0 im0 [] hpc hnt hnp hld hpre
  have hpcF := evalMegaBlock_pc ops c0 im0 []
  have htrF := (evalMegaBlock_trapped ops c0 im0 []).trans hnt
  have hnpF := (evalMegaBlock_pendingWb ops c0 im0 []).trans hnp
  rw [hr] at hblk hpcF htrF hnpF
  dsimp only at hblk hpcF htrF hnpF
  rw [hpc] at hpcF
  exact ⟨cF, trF, hcm, hblk, hpcF.trans hpc', htrF, hnpF, hp⟩
private theorem ct {tr1 tr2 : IoTr} {P : CSt → Imem → Prop} {c1 c2 : CSt} {im1 im2 : Imem}
    (h1 : CoreIoExec 0 tr1 P (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧
      c.pendingWb = none ∧ MegaImemLoaded 0 im))
    (h2 : CoreIoExec 0 tr2 (fun c im => c = c1 ∧ im = im1)
      (fun c im => c = c2 ∧ im = im2 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 0 im)) :
    CoreIoExec 0 (tr1 ++ tr2) P (fun c im => c = c2 ∧ im = im2 ∧ c.trapped = false ∧
      c.pendingWb = none ∧ MegaImemLoaded 0 im) :=
  h1.trans (h2.conseq (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))

local macro "sreg" : tactic =>
  `(tactic| repeat first
    | exact gr_x0 _
    | apply (gr_pc _ _ _).trans
    | apply (gr_ne' _ rfl _ _).trans
    | exact gr_same _ rfl _ _
    | assumption
    | rfl)

local macro "sframe" h:ident : tactic =>
  `(tactic| (repeat first
    | apply (gr_pc _ _ _).trans
    | apply gr_ne_mem $h rfl) <;> rfl)

/-! ## 3. `c0_is_zero8` (`0x7c0`) & `c0_eq8` (`0x7d4`) -/

private theorem bv32_or_eq_zero_iff (a b : W32) : a ||| b = 0#32 ↔ a = 0#32 ∧ b = 0#32 := by
  constructor
  · intro h
    constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i _
    · have hi := congrArg (fun x : W32 => x.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi
      simpa using hi.1
    · have hi := congrArg (fun x : W32 => x.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi
      simpa using hi.2
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem foldl_or_zero_iff (acc : W32) (ws : L32) :
    ws.foldl (· ||| ·) acc = 0#32 ↔ acc = 0#32 ∧ words32Nat ws = 0 := by
  induction ws generalizing acc with
  | nil => simp [words32Nat]
  | cons w tl ih =>
    simp only [List.foldl_cons, ih, bv32_or_eq_zero_iff, words32Nat_cons]
    constructor
    · rintro ⟨⟨rfl, rfl⟩, htl⟩
      simp [htl]
    · rintro ⟨rfl, hsum⟩
      exact ⟨⟨rfl, BitVec.eq_of_toNat_eq (by simp; lia)⟩, by lia⟩

private theorem foldl_xor_or_zero_iff (acc : W32) (xs ys : L32) (hlen : xs.length = ys.length) :
    (xs.zip ys).foldl (fun a p => a ||| (p.1 ^^^ p.2)) acc = 0#32 ↔ acc = 0#32 ∧ xs = ys := by
  induction xs generalizing acc ys with
  | nil => cases ys with | nil => simp | cons _ _ => simp at hlen
  | cons x xt ih =>
    cases ys with
    | nil => simp at hlen
    | cons y yt =>
      simp only [List.zip_cons_cons, List.foldl_cons, ih _ _ (by simpa using hlen),
        bv32_or_eq_zero_iff, BitVec.xor_eq_zero_iff]
      constructor
      · rintro ⟨⟨rfl, rfl⟩, rfl⟩
        exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, h⟩
        injection h with h1 h2
        exact ⟨⟨rfl, h1⟩, h2⟩

private theorem ult_one_eq_decide (x : W32) : x.ult 1#32 = decide (x = 0#32) := by
  simp only [BitVec.ult, show (1#32 : W32).toNat = 1 from rfl]
  by_cases h0 : x = 0#32
  · subst h0
    decide
  · have : x.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
    simp [h0, show ¬ (x.toNat < 1) by lia]

private noncomputable def c0IsZInitOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x7c0, .imm .addi .x13 .x0 0, 2), (0x7c2, .imm .addi .x12 .x0 8, 2)]
private noncomputable def c0IsZBodyOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x7c4, .lw .x14 .x10 0, 2), (0x7c6, .bin .or .x13 .x13 .x14, 2),
   (0x7c8, .imm .addi .x10 .x10 4, 2), (0x7ca, .imm .addi .x12 .x12 (-1), 2)]
private noncomputable def c0IsZEpiOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x7ce, .imm .sltiu .x10 .x13 1, 4)]
private theorem cert_c0IsZInit : decodeMegaBlock 0 0x7c0 2 = some c0IsZInitOps := by decide
private theorem cert_c0IsZBody : decodeMegaBlock 0 0x7c4 4 = some c0IsZBodyOps := by decide
private theorem cert_c0IsZBr : checkBranchAt 0 0x7cc 1 .x12 .x0 (-8) 2 = true := by decide
private theorem cert_c0IsZEpi : decodeMegaBlock 0 0x7ce 1 = some c0IsZEpiOps := by decide
private theorem cert_c0IsZRet : checkJalrAt 0 0x7d2 .x1 = true := by decide

private theorem c0_is_zero_loop_exec (k : Nat) (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    (c0 : CSt) (im0 : Imem) (ptr acc : W32) (ws : L32) (hwsL : ws.length = k)
    (hptr4 : ptr.toNat % 4 = 0) (hptrHi : ptr.toNat + 4 * k ≤ 0x1000)
    (hrd : readWords im0 ptr k = ws)
    (hpc : c0.pc = 0x7c4#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (h10 : getSReg c0 .x10 = ptr) (h12 : getSReg c0 .x12 = w32 k) (h13 : getSReg c0 .x13 = acc) :
    ∃ tr c1,
      commProj tr = [] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = 0x7ce#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x13 = ws.foldl (· ||| ·) acc ∧
      ∀ r, regNotIn r [.x10, .x12, .x13, .x14] = true → getSReg c1 r = getSReg c0 r := by
  induction k generalizing c0 ptr acc ws with
  | zero => lia
  | succ m ih =>
    rcases ws with _ | ⟨w, tl⟩
    · simp at hwsL
    have hsp := readWords_cons im0 ptr m (by lia)
    rw [hrd] at hsp
    injection hsp with hwEq htlRd
    obtain ⟨cB, trB, hcmB, hblkB, hpcB, hntB, hnpB, h10B, h12B, h13B, hfrB⟩ :=
      run_blk (P := fun s => getSReg s .x10 = ptr + 4#32 ∧ getSReg s .x12 = w32 m ∧
          getSReg s .x13 = acc ||| w ∧
          ∀ r, regNotIn r [.x10, .x12, .x13, .x14] = true → getSReg s r = getSReg c0 r)
        (imF := im0) (pc' := 0x7cc#32) cert_c0IsZBody hpc hnt hnp hld
        (pre_lw h10 (i64w 0 0#32) (by rw [BitVec.add_zero]; exact ⟨by lia, hptr4⟩) fun _ =>
          ⟨trivial, trivial, trivial, trivial⟩)
        (by decide) (by
          dsimp only [c0IsZBodyOps]
          apply ev_lw (v := w) h10 (i64w 0 0#32) (by rw [BitVec.add_zero]; exact hwEq.symm)
          apply ev_or (by sreg) (by sreg)
          apply ev_addi (by sreg) (by rw [i64w 4 4#32])
          apply ev_addi (by sreg) (c0_w32_add_neg1 m)
          apply ev_done
          exact ⟨by sreg, by sreg, by sreg, fun r hr => by sframe hr⟩)
    have hbr := coreIoExec_branch_tgt 0 0x7cc 1 .x12 .x0 (-8) 2 0x7c4#32 0x7ce#32
      cert_c0IsZBr (by decide) (by decide) (by decide) cB im0 hpcB hntB hnpB hld
    cases m with
    | zero =>
      cases tl with
      | cons _ _ => simp at hwsL
      | nil =>
        have hc0 : branchCond 1 (getSReg cB .x12) (getSReg cB .x0) = false := by
          rw [h12B, gr_x0]
          rfl
        have hbr' : CoreIoExec 0 [(0x7cc#32, .pure)] (fun c im => c = cB ∧ im = im0)
            (fun c im => c = { cB with pc := 0x7ce#32 } ∧ im = im0 ∧
              c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded 0 im) := by
          simpa [hc0] using hbr
        refine ⟨_, { cB with pc := 0x7ce#32 }, by rw [commProj_append, hcmB]; rfl, ct hblkB hbr',
          rfl, hntB, hnpB, by rw [getSReg_with_pc, h13B]; rfl,
          fun r hr => (getSReg_with_pc ..).trans (hfrB r hr)⟩
    | succ m' =>
      have hc1 : branchCond 1 (getSReg cB .x12) (getSReg cB .x0) = true := by
        rw [h12B, gr_x0]
        have hne : w32 (m' + 1) ≠ 0#32 := by
          intro heq
          have := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat] at this
          lia
        simpa [branchCond] using hne
      let cN := { cB with pc := 0x7c4#32 }
      have hbr' : CoreIoExec 0 [(0x7cc#32, .pure)] (fun c im => c = cB ∧ im = im0)
          (fun c im => c = cN ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 0 im) := by simpa [hc1, cN] using hbr
      have hp4N : (ptr + 4#32).toNat = ptr.toNat + 4 := w32_add_nat_eq ptr 4 (by lia)
      obtain ⟨trT, cEnd, hcmT, hexT, hpcE, hntE, hnpE, h13E, hfrE⟩ :=
        ih (by lia) (by lia) cN (ptr + 4#32) (acc ||| w) tl (by simpa using hwsL)
          (by lia) (by lia) htlRd.symm rfl hntB hnpB
          ((getSReg_with_pc ..).trans h10B) ((getSReg_with_pc ..).trans h12B)
          ((getSReg_with_pc ..).trans h13B)
      refine ⟨_, cEnd, by rw [commProj_append, commProj_append, hcmB, hcmT]; rfl,
        ct (ct hblkB hbr') hexT, hpcE, hntE, hnpE, h13E,
        fun r hr => (hfrE r hr).trans ((getSReg_with_pc ..).trans (hfrB r hr))⟩

theorem c0_is_zero8_exec (c0 : CSt) (im0 : Imem) (ptr ra : W32) (ws : L32)
    (hwsL : ws.length = 8) (hptr4 : ptr.toNat % 4 = 0) (hptrHi : ptr.toNat + 32 ≤ 0x1000)
    (hrd : readWords im0 ptr 8 = ws)
    (hpc : c0.pc = 0x7c0#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (h10 : getSReg c0 .x10 = ptr)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) :
    ∃ tr c1,
      commProj tr = [] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x10 = (if words32Nat ws = 0 then 1#32 else 0#32) ∧
      ∀ reg, reg ≠ .x10 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 →
        getSReg c1 reg = getSReg c0 reg := by
  obtain ⟨cI, trI, hcmI, hblkI, hpcI, hntI, hnpI, h12I, h13I, hfrI⟩ :=
    run_blk (P := fun s => getSReg s .x12 = w32 8 ∧ getSReg s .x13 = 0#32 ∧
        ∀ r, regNotIn r [.x12, .x13] = true → getSReg s r = getSReg c0 r)
      (imF := im0) (pc' := 0x7c4#32) cert_c0IsZInit hpc hnt hnp hld ⟨trivial, trivial, trivial⟩
      (by decide) (by
        dsimp only [c0IsZInitOps]
        apply ev_addi (v := 0#32) (gr_x0 _) (by decide)
        apply ev_addi (v := w32 8) (gr_x0 _) (by decide)
        apply ev_done
        exact ⟨by sreg, by sreg, fun r hr => by sframe hr⟩)
  obtain ⟨trL, cL, hcmL, hexL, hpcL, hntL, hnpL, h13L, hfrL⟩ :=
    c0_is_zero_loop_exec 8 (by decide) (by decide) cI im0 ptr 0#32 ws hwsL hptr4 hptrHi hrd
      hpcI hntI hnpI hld ((hfrI .x10 rfl).trans h10) h12I h13I
  have h10Eq : (if (ws.foldl (· ||| ·) 0#32).ult 1#32 then (1#32 : W32) else 0#32) =
      if words32Nat ws = 0 then 1#32 else 0#32 := by
    rw [ult_one_eq_decide]
    by_cases hz : words32Nat ws = 0
    · rw [(foldl_or_zero_iff 0#32 ws).2 ⟨rfl, hz⟩, ite_eq_left hz]
      rfl
    · have hfnz : ws.foldl (· ||| ·) 0#32 ≠ 0#32 := fun h => hz ((foldl_or_zero_iff 0#32 ws).1 h).2
      rw [ite_eq_right hz, decide_eq_false hfnz]
      rfl
  obtain ⟨cE, trE, hcmE, hblkE, hpcE, hntE, hnpE, h10E, hfrE⟩ :=
    run_blk (P := fun s => getSReg s .x10 = (if words32Nat ws = 0 then 1#32 else 0#32) ∧
        ∀ r, regNotIn r [.x10] = true → getSReg s r = getSReg cL r)
      (imF := im0) (pc' := 0x7d2#32) cert_c0IsZEpi hpcL hntL hnpL hld ⟨trivial, trivial⟩
      (by decide) (by
        dsimp only [c0IsZEpiOps]
        apply ev_imm h13L (show evalMegaImmOp _ .sltiu _ 1 = _ by
          change (if (ws.foldl (· ||| ·) 0#32).ult ((1 : Int64).toBitVec.setWidth 32)
            then 1#32 else 0#32) = _
          rw [i64w 1 1#32, h10Eq])
        apply ev_done
        exact ⟨by sreg, fun r hr => by sframe hr⟩)
  have h1E : getSReg cE .x1 = ra := (hfrE .x1 rfl).trans ((hfrL .x1 rfl).trans ((hfrI .x1 rfl).trans
    hra))
  have hret := coreIoExec_jalr 0 0x7d2 .x1 cert_c0IsZRet cE im0 hpcE hntE hnpE hld
    (by rw [h1E]; exact hraEv)
  refine ⟨_, { cE with pc := getSReg cE .x1 },
    by
      rw [commProj_append, commProj_append, commProj_append, hcmI, hcmL, hcmE]
      rfl,
    ct (ct (ct hblkI hexL) hblkE) hret, h1E, hntE, hnpE,
    (getSReg_with_pc ..).trans h10E, fun reg h1 h2 h3 h4 => ?_⟩
  rw [getSReg_with_pc]
  exact (hfrE reg (by simp [regNotIn, h1.symm])).trans
    ((hfrL reg (by simp [regNotIn, h1.symm, h2.symm, h3.symm, h4.symm])).trans
      (hfrI reg (by simp [regNotIn, h2.symm, h3.symm])))

private noncomputable def c0EqInitOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x7d4, .imm .addi .x13 .x0 0, 2), (0x7d6, .imm .addi .x12 .x0 8, 2)]
private noncomputable def c0EqBodyOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x7d8, .lw .x14 .x10 0, 2), (0x7da, .lw .x15 .x11 0, 2),
   (0x7dc, .bin .xor .x14 .x14 .x15, 2), (0x7de, .bin .or .x13 .x13 .x14, 2),
   (0x7e0, .imm .addi .x10 .x10 4, 2), (0x7e2, .imm .addi .x11 .x11 4, 2),
   (0x7e4, .imm .addi .x12 .x12 (-1), 2)]
private noncomputable def c0EqEpiOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x7e8, .imm .sltiu .x10 .x13 1, 4)]
private theorem cert_c0EqInit : decodeMegaBlock 0 0x7d4 2 = some c0EqInitOps := by decide
private theorem cert_c0EqBody : decodeMegaBlock 0 0x7d8 7 = some c0EqBodyOps := by decide
private theorem cert_c0EqBr : checkBranchAt 0 0x7e6 1 .x12 .x0 (-14) 2 = true := by decide
private theorem cert_c0EqEpi : decodeMegaBlock 0 0x7e8 1 = some c0EqEpiOps := by decide
private theorem cert_c0EqRet : checkJalrAt 0 0x7ec .x1 = true := by decide

private theorem c0_eq_loop_exec (k : Nat) (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    (c0 : CSt) (im0 : Imem) (pA pB acc : W32) (xs ys : L32)
    (hxsL : xs.length = k) (hysL : ys.length = k)
    (ha4 : pA.toNat % 4 = 0) (haHi : pA.toNat + 4 * k ≤ 0x1000) (haRd : readWords im0 pA k = xs)
    (hb4 : pB.toNat % 4 = 0) (hbHi : pB.toNat + 4 * k ≤ 0x1000) (hbRd : readWords im0 pB k = ys)
    (hpc : c0.pc = 0x7d8#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (h10 : getSReg c0 .x10 = pA) (h11 : getSReg c0 .x11 = pB)
    (h12 : getSReg c0 .x12 = w32 k) (h13 : getSReg c0 .x13 = acc) :
    ∃ tr c1,
      commProj tr = [] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = 0x7e8#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x13 = (xs.zip ys).foldl (fun a p => a ||| (p.1 ^^^ p.2)) acc ∧
      ∀ r, regNotIn r [.x10, .x11, .x12, .x13, .x14, .x15] = true →
        getSReg c1 r = getSReg c0 r := by
  induction k generalizing c0 pA pB acc xs ys with
  | zero => lia
  | succ m ih =>
    rcases xs with _ | ⟨x, xt⟩
    · simp at hxsL
    rcases ys with _ | ⟨y, yt⟩
    · simp at hysL
    have hspA := readWords_cons im0 pA m (by lia)
    rw [haRd] at hspA
    injection hspA with hxEq hxtRd
    have hspB := readWords_cons im0 pB m (by lia)
    rw [hbRd] at hspB
    injection hspB with hyEq hytRd
    obtain ⟨cB, trB, hcmB, hblkB, hpcB, hntB, hnpB, h10B, h11B, h12B, h13B, hfrB⟩ :=
      run_blk (P := fun s => getSReg s .x10 = pA + 4#32 ∧ getSReg s .x11 = pB + 4#32 ∧
          getSReg s .x12 = w32 m ∧ getSReg s .x13 = acc ||| (x ^^^ y) ∧
          ∀ r, regNotIn r [.x10, .x11, .x12, .x13, .x14, .x15] = true →
            getSReg s r = getSReg c0 r)
        (imF := im0) (pc' := 0x7e6#32) cert_c0EqBody hpc hnt hnp hld
        (pre_lw h10 (i64w 0 0#32) (by rw [BitVec.add_zero]; exact ⟨by lia, ha4⟩) fun _ =>
          pre_lw (by sreg) (i64w 0 0#32) (by rw [BitVec.add_zero]; exact ⟨by lia, hb4⟩) fun _ =>
          ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩)
        (by decide) (by
          dsimp only [c0EqBodyOps]
          apply ev_lw (v := x) h10 (i64w 0 0#32) (by rw [BitVec.add_zero]; exact hxEq.symm)
          apply ev_lw (v := y) (by sreg) (i64w 0 0#32) (by rw [BitVec.add_zero]; exact hyEq.symm)
          apply ev_xor (by sreg) (by sreg)
          apply ev_or (by sreg) (by sreg)
          apply ev_addi (by sreg) (by rw [i64w 4 4#32])
          apply ev_addi (by sreg) (by rw [i64w 4 4#32])
          apply ev_addi (by sreg) (c0_w32_add_neg1 m)
          apply ev_done
          exact ⟨by sreg, by sreg, by sreg, by sreg, fun r hr => by sframe hr⟩)
    have hbr := coreIoExec_branch_tgt 0 0x7e6 1 .x12 .x0 (-14) 2 0x7d8#32 0x7e8#32
      cert_c0EqBr (by decide) (by decide) (by decide) cB im0 hpcB hntB hnpB hld
    cases m with
    | zero =>
      cases xt with
      | cons _ _ => simp at hxsL
      | nil =>
        cases yt with
        | cons _ _ => simp at hysL
        | nil =>
          have hc0 : branchCond 1 (getSReg cB .x12) (getSReg cB .x0) = false := by
            rw [h12B, gr_x0]
            rfl
          have hbr' : CoreIoExec 0 [(0x7e6#32, .pure)] (fun c im => c = cB ∧ im = im0)
              (fun c im => c = { cB with pc := 0x7e8#32 } ∧ im = im0 ∧
                c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded 0 im) := by
            simpa [hc0] using hbr
          refine ⟨_, { cB with pc := 0x7e8#32 }, by rw [commProj_append, hcmB]; rfl, ct hblkB hbr',
            rfl, hntB, hnpB, by rw [getSReg_with_pc, h13B]; rfl,
            fun r hr => (getSReg_with_pc ..).trans (hfrB r hr)⟩
    | succ m' =>
      have hc1 : branchCond 1 (getSReg cB .x12) (getSReg cB .x0) = true := by
        rw [h12B, gr_x0]
        have hne : w32 (m' + 1) ≠ 0#32 := by
          intro heq
          have := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat] at this
          lia
        simpa [branchCond] using hne
      let cN := { cB with pc := 0x7d8#32 }
      have hbr' : CoreIoExec 0 [(0x7e6#32, .pure)] (fun c im => c = cB ∧ im = im0)
          (fun c im => c = cN ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 0 im) := by simpa [hc1, cN] using hbr
      have ha4N : (pA + 4#32).toNat = pA.toNat + 4 := w32_add_nat_eq pA 4 (by lia)
      have hb4N : (pB + 4#32).toNat = pB.toNat + 4 := w32_add_nat_eq pB 4 (by lia)
      obtain ⟨trT, cEnd, hcmT, hexT, hpcE, hntE, hnpE, h13E, hfrE⟩ :=
        ih (by lia) (by lia) cN (pA + 4#32) (pB + 4#32) (acc ||| (x ^^^ y)) xt yt
          (by simpa using hxsL) (by simpa using hysL)
          (by lia) (by lia) hxtRd.symm (by lia) (by lia) hytRd.symm
          rfl hntB hnpB ((getSReg_with_pc ..).trans h10B) ((getSReg_with_pc ..).trans h11B)
          ((getSReg_with_pc ..).trans h12B) ((getSReg_with_pc ..).trans h13B)
      refine ⟨_, cEnd, by rw [commProj_append, commProj_append, hcmB, hcmT]; rfl,
        ct (ct hblkB hbr') hexT, hpcE, hntE, hnpE, h13E,
        fun r hr => (hfrE r hr).trans ((getSReg_with_pc ..).trans (hfrB r hr))⟩

theorem c0_eq8_exec (c0 : CSt) (im0 : Imem) (pA pB ra : W32) (xs ys : L32)
    (hxsL : xs.length = 8) (hysL : ys.length = 8)
    (ha4 : pA.toNat % 4 = 0) (haHi : pA.toNat + 32 ≤ 0x1000) (haRd : readWords im0 pA 8 = xs)
    (hb4 : pB.toNat % 4 = 0) (hbHi : pB.toNat + 32 ≤ 0x1000) (hbRd : readWords im0 pB 8 = ys)
    (hpc : c0.pc = 0x7d4#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (h10 : getSReg c0 .x10 = pA) (h11 : getSReg c0 .x11 = pB)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) :
    ∃ tr c1,
      commProj tr = [] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x10 = (if xs = ys then 1#32 else 0#32) ∧
      ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
        getSReg c1 reg = getSReg c0 reg := by
  obtain ⟨cI, trI, hcmI, hblkI, hpcI, hntI, hnpI, h12I, h13I, hfrI⟩ :=
    run_blk (P := fun s => getSReg s .x12 = w32 8 ∧ getSReg s .x13 = 0#32 ∧
        ∀ r, regNotIn r [.x12, .x13] = true → getSReg s r = getSReg c0 r)
      (imF := im0) (pc' := 0x7d8#32) cert_c0EqInit hpc hnt hnp hld ⟨trivial, trivial, trivial⟩
      (by decide) (by
        dsimp only [c0EqInitOps]
        apply ev_addi (v := 0#32) (gr_x0 _) (by decide)
        apply ev_addi (v := w32 8) (gr_x0 _) (by decide)
        apply ev_done
        exact ⟨by sreg, by sreg, fun r hr => by sframe hr⟩)
  obtain ⟨trL, cL, hcmL, hexL, hpcL, hntL, hnpL, h13L, hfrL⟩ :=
    c0_eq_loop_exec 8 (by decide) (by decide) cI im0 pA pB 0#32 xs ys hxsL hysL
      ha4 haHi haRd hb4 hbHi hbRd hpcI hntI hnpI hld ((hfrI .x10 rfl).trans h10)
      ((hfrI .x11 rfl).trans h11) h12I h13I
  have h10Eq : (if ((xs.zip ys).foldl (fun a p => a ||| (p.1 ^^^ p.2)) 0#32).ult 1#32 then
      (1#32 : W32) else 0#32) = if xs = ys then 1#32 else 0#32 := by
    rw [ult_one_eq_decide]
    have hiff := foldl_xor_or_zero_iff 0#32 xs ys (by lia)
    by_cases heq : xs = ys
    · rw [hiff.2 ⟨rfl, heq⟩, ite_eq_left heq]
      rfl
    · have hfnz : (xs.zip ys).foldl (fun a p => a ||| (p.1 ^^^ p.2)) 0#32 ≠ 0#32 :=
        fun h => heq (hiff.1 h).2
      rw [ite_eq_right heq, decide_eq_false hfnz]
      rfl
  obtain ⟨cE, trE, hcmE, hblkE, hpcE, hntE, hnpE, h10E, hfrE⟩ :=
    run_blk (P := fun s => getSReg s .x10 = (if xs = ys then 1#32 else 0#32) ∧
        ∀ r, regNotIn r [.x10] = true → getSReg s r = getSReg cL r)
      (imF := im0) (pc' := 0x7ec#32) cert_c0EqEpi hpcL hntL hnpL hld ⟨trivial, trivial⟩
      (by decide) (by
        dsimp only [c0EqEpiOps]
        apply ev_imm h13L (show evalMegaImmOp _ .sltiu _ 1 = _ by
          change (if ((xs.zip ys).foldl (fun a p => a ||| (p.1 ^^^ p.2)) 0#32).ult
            ((1 : Int64).toBitVec.setWidth 32) then 1#32 else 0#32) = _
          rw [i64w 1 1#32, h10Eq])
        apply ev_done
        exact ⟨by sreg, fun r hr => by sframe hr⟩)
  have h1E : getSReg cE .x1 = ra := (hfrE .x1 rfl).trans ((hfrL .x1 rfl).trans ((hfrI .x1 rfl).trans
    hra))
  have hret := coreIoExec_jalr 0 0x7ec .x1 cert_c0EqRet cE im0 hpcE hntE hnpE hld
    (by rw [h1E]; exact hraEv)
  refine ⟨_, { cE with pc := getSReg cE .x1 },
    by
      rw [commProj_append, commProj_append, commProj_append, hcmI, hcmL, hcmE]
      rfl,
    ct (ct (ct hblkI hexL) hblkE) hret, h1E, hntE, hnpE,
    (getSReg_with_pc ..).trans h10E, fun reg h1 h2 h3 h4 h5 h6 => ?_⟩
  rw [getSReg_with_pc]
  exact (hfrE reg (by simp [regNotIn, h1.symm])).trans
    ((hfrL reg (by simp [regNotIn, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm])).trans
      (hfrI reg (by simp [regNotIn, h3.symm, h4.symm])))

/-! ## 4. `c0_add8` (`0x7f8`), `c0_sub8` (`0x820`), `c0_lt8` (`0x7f0`) -/

private theorem bv32_adc_exact (a b c : W32) (hc : c = 0#32 ∨ c = 1#32) :
    let bc := b + c
    let c1 : W32 := if bc.ult c then 1#32 else 0#32
    let s := a + bc
    let c2 : W32 := if s.ult bc then 1#32 else 0#32
    let cout := c2 + c1
    (cout = 0#32 ∨ cout = 1#32) ∧
    s.toNat + cout.toNat * 2 ^ 32 = a.toNat + b.toNat + c.toNat := by
  dsimp only
  have h1 := bv32_add_carry b c
  have h2 := bv32_add_carry a (b + c)
  have := a.isLt
  have := b.isLt
  have : c.toNat ≤ 1 := by rcases hc with rfl | rfl <;> decide
  cases hb1 : (b + c).ult c <;> cases hb2 : (a + (b + c)).ult (b + c)
  · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero] at h1 h2 ⊢
    exact ⟨Or.inl trivial, by simp only [show (0#32 : W32).toNat = 0 from rfl]; lia⟩
  · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero] at h1 h2 ⊢
    exact ⟨Or.inr trivial, by simp only [show (1#32 : W32).toNat = 1 from rfl]; lia⟩
  · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, BitVec.zero_add] at h1 h2 ⊢
    exact ⟨Or.inr trivial, by simp only [show (1#32 : W32).toNat = 1 from rfl]; lia⟩
  · simp only [hb1, hb2, ↓reduceIte] at h1 h2
    lia

private theorem bv32_sbb_exact (a b c : W32) (hc : c = 0#32 ∨ c = 1#32) :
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
  have := a.isLt
  have := b.isLt
  have : c.toNat ≤ 1 := by rcases hc with rfl | rfl <;> decide
  cases hu1 : a.ult c <;> cases hu2 : (a - c).ult b
  · simp only [hu1, hu2, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero] at h1 h2 ⊢
    exact ⟨Or.inl trivial, by simp only [show (0#32 : W32).toNat = 0 from rfl]; lia⟩
  · simp only [hu1, hu2, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero] at h1 h2 ⊢
    exact ⟨Or.inr trivial, by simp only [show (1#32 : W32).toNat = 1 from rfl]; lia⟩
  · simp only [hu1, hu2, Bool.false_eq_true, ↓reduceIte, BitVec.zero_add] at h1 h2 ⊢
    exact ⟨Or.inr trivial, by simp only [show (1#32 : W32).toNat = 1 from rfl]; lia⟩
  · simp only [hu1, hu2, ↓reduceIte] at h1 h2
    lia

private theorem step_disj {pD pX : W32} {m : Nat} (hdHi : pD.toNat + 4 * (m + 2) ≤ 0x1000)
    (hxHi : pX.toNat + 4 * (m + 2) ≤ 0x1000)
    (hdisj : pD = pX ∨ pD.toNat + 4 * (m + 2) ≤ pX.toNat ∨ pX.toNat + 4 * (m + 2) ≤ pD.toNat) :
    (pD + 4#32 = pX + 4#32 ∨ (pD + 4#32).toNat + 4 * (m + 1) ≤ (pX + 4#32).toNat ∨
      (pX + 4#32).toNat + 4 * (m + 1) ≤ (pD + 4#32).toNat) ∧
    ((pX + 4#32).toNat + 4 * (m + 1) ≤ pD.toNat ∨ pD.toNat / 4 + 1 ≤ (pX + 4#32).toNat / 4) := by
  have hd4N : (pD + 4#32).toNat = pD.toNat + 4 := w32_add_nat_eq pD 4 (by lia)
  have hx4N : (pX + 4#32).toNat = pX.toNat + 4 := w32_add_nat_eq pX 4 (by lia)
  rcases hdisj with rfl | h1 | h2
  · exact ⟨Or.inl rfl, Or.inr (by lia)⟩
  · exact ⟨Or.inr (Or.inl (by lia)), Or.inr (by lia)⟩
  · exact ⟨Or.inr (Or.inr (by lia)), Or.inl (by lia)⟩

private noncomputable def c0AddInitOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x7f8, .imm .addi .x5 .x0 0, 2), (0x7fa, .imm .addi .x15 .x0 8, 2)]
private noncomputable def c0AddBodyOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x7fc, .lw .x13 .x11 0, 2), (0x7fe, .lw .x14 .x12 0, 2),
   (0x800, .bin .add .x14 .x14 .x5, 2), (0x802, .bin .sltu .x8 .x14 .x5, 4),
   (0x806, .bin .add .x13 .x13 .x14, 2), (0x808, .bin .sltu .x5 .x13 .x14, 4),
   (0x80c, .sw .x13 .x10 0, 2), (0x80e, .bin .add .x5 .x5 .x8, 2),
   (0x810, .imm .addi .x10 .x10 4, 2), (0x812, .imm .addi .x11 .x11 4, 2),
   (0x814, .imm .addi .x12 .x12 4, 2), (0x816, .imm .addi .x15 .x15 (-1), 2)]
private noncomputable def c0AddEpiOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x81a, .bin .add .x10 .x0 .x5, 2)]
private theorem cert_c0AddInit : decodeMegaBlock 0 0x7f8 2 = some c0AddInitOps := by decide
private theorem cert_c0AddBody : decodeMegaBlock 0 0x7fc 12 = some c0AddBodyOps := by decide
private theorem cert_c0AddBr : checkBranchAt 0 0x818 1 .x15 .x0 (-28) 2 = true := by decide
private theorem cert_c0AddEpi : decodeMegaBlock 0 0x81a 1 = some c0AddEpiOps := by decide
private theorem cert_c0AddRet : checkJalrAt 0 0x81c .x1 = true := by decide

private theorem c0_add_loop_exec (k : Nat) (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    (c0 : CSt) (im0 : Imem) (pD pA pB carry : W32) (xs ys : L32)
    (hc : carry = 0#32 ∨ carry = 1#32)
    (hxsL : xs.length = k) (hysL : ys.length = k)
    (hdLo : megaImageBytes 0 ≤ pD.toNat) (hd4 : pD.toNat % 4 = 0)
    (hdHi : pD.toNat + 4 * k ≤ 0x1000)
    (ha4 : pA.toNat % 4 = 0) (haHi : pA.toNat + 4 * k ≤ 0x1000) (haRd : readWords im0 pA k = xs)
    (hb4 : pB.toNat % 4 = 0) (hbHi : pB.toNat + 4 * k ≤ 0x1000) (hbRd : readWords im0 pB k = ys)
    (haDisj : pD = pA ∨ pD.toNat + 4 * k ≤ pA.toNat ∨ pA.toNat + 4 * k ≤ pD.toNat)
    (hbDisj : pD = pB ∨ pD.toNat + 4 * k ≤ pB.toNat ∨ pB.toNat + 4 * k ≤ pD.toNat)
    (hpc : c0.pc = 0x7fc#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (h10 : getSReg c0 .x10 = pD) (h11 : getSReg c0 .x11 = pA) (h12 : getSReg c0 .x12 = pB)
    (h5 : getSReg c0 .x5 = carry) (h15 : getSReg c0 .x15 = w32 k) :
    ∃ tr c1 im1 zs, ∃ cout : W32,
      commProj tr = [] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = 0x81a#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      zs.length = k ∧ readWords im1 pD k = zs ∧
      imemAgreeOutside im0 im1 (pD.toNat / 4) (pD.toNat / 4 + k) ∧
      (cout = 0#32 ∨ cout = 1#32) ∧ getSReg c1 .x5 = cout ∧
      words32Nat zs + cout.toNat * 2 ^ (32 * k) = words32Nat xs + words32Nat ys + carry.toNat ∧
      ∀ r, regNotIn r [.x5, .x8, .x10, .x11, .x12, .x13, .x14, .x15] = true →
        getSReg c1 r = getSReg c0 r := by
  induction k generalizing c0 im0 pD pA pB carry xs ys with
  | zero => lia
  | succ m ih =>
    rcases xs with _ | ⟨x, xt⟩
    · simp at hxsL
    rcases ys with _ | ⟨y, yt⟩
    · simp at hysL
    have hstk : isMegaStackWordAddr 0 pD := ⟨hdLo, by lia, hd4⟩
    have hspA := readWords_cons im0 pA m (by lia)
    rw [haRd] at hspA
    injection hspA with hxEq hxtRd
    have hspB := readWords_cons im0 pB m (by lia)
    rw [hbRd] at hspB
    injection hspB with hyEq hytRd
    let bc := y + carry
    let c1 : W32 := if bc.ult carry then 1#32 else 0#32
    let s := x + bc
    let c2 : W32 := if s.ult bc then 1#32 else 0#32
    let c' := c2 + c1
    let imB := im0.writeWord (pD.extractLsb' 2 10) s
    obtain ⟨cB, trB, hcmB, hblkB, hpcB, hntB, hnpB, h5B, h10B, h11B, h12B, h15B, hfrB⟩ :=
      run_blk (P := fun st => getSReg st .x5 = c' ∧ getSReg st .x10 = pD + 4#32 ∧
          getSReg st .x11 = pA + 4#32 ∧ getSReg st .x12 = pB + 4#32 ∧ getSReg st .x15 = w32 m ∧
          ∀ r, regNotIn r [.x5, .x8, .x10, .x11, .x12, .x13, .x14, .x15] = true →
            getSReg st r = getSReg c0 r)
        (imF := imB) (pc' := 0x818#32) cert_c0AddBody hpc hnt hnp hld
        (pre_lw h11 (i64w 0 0#32) (by rw [BitVec.add_zero]; exact ⟨by lia, ha4⟩) fun _ =>
          pre_lw (by sreg) (i64w 0 0#32) (by rw [BitVec.add_zero]; exact ⟨by lia, hb4⟩) fun _ =>
          pre_bin_skip fun _ => pre_bin_skip fun _ => pre_bin_skip fun _ => pre_bin_skip fun _ =>
          pre_sw (by sreg) (i64w 0 0#32) (by rw [BitVec.add_zero]; exact hstk) fun _ =>
          ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩)
        (by decide) (by
          dsimp only [c0AddBodyOps]
          apply ev_lw (v := x) h11 (i64w 0 0#32) (by rw [BitVec.add_zero]; exact hxEq.symm)
          apply ev_lw (v := y) (by sreg) (i64w 0 0#32) (by rw [BitVec.add_zero]; exact hyEq.symm)
          apply ev_add (by sreg) (by sreg)
          apply ev_sltu (by sreg) (by sreg)
          apply ev_add (by sreg) (by sreg)
          apply ev_sltu (by sreg) (by sreg)
          apply ev_sw (by sreg) (i64w 0 0#32) (by sreg)
          apply ev_add (by sreg) (by sreg)
          apply ev_addi (by sreg) (by rw [i64w 4 4#32])
          apply ev_addi (by sreg) (by rw [i64w 4 4#32])
          apply ev_addi (by sreg) (by rw [i64w 4 4#32])
          apply ev_addi (by sreg) (c0_w32_add_neg1 m)
          rw [BitVec.add_zero]
          apply ev_done
          exact ⟨by sreg, by sreg, by sreg, by sreg, by sreg, fun r hr => by sframe hr⟩)
    have hldB : MegaImemLoaded 0 imB := megaImemLoaded_writeWord_stack hld hstk
    have hagB : imemAgreeOutside im0 imB (pD.toNat / 4) (pD.toNat / 4 + 1) :=
      imemAgreeOutside_writeWord_addr (by lia) (by lia) (by lia)
    have hbr := coreIoExec_branch_tgt 0 0x818 1 .x15 .x0 (-28) 2 0x7fc#32 0x81a#32
      cert_c0AddBr (by decide) (by decide) (by decide) cB imB hpcB hntB hnpB hldB
    obtain ⟨hc'B, hadc⟩ := bv32_adc_exact x y carry hc
    cases m with
    | zero =>
      cases xt with
      | cons _ _ => simp at hxsL
      | nil =>
        cases yt with
        | cons _ _ => simp at hysL
        | nil =>
          have hc0 : branchCond 1 (getSReg cB .x15) (getSReg cB .x0) = false := by
            rw [h15B, gr_x0]
            rfl
          have hbr' : CoreIoExec 0 [(0x818#32, .pure)] (fun c im => c = cB ∧ im = imB)
              (fun c im => c = { cB with pc := 0x81a#32 } ∧ im = imB ∧
                c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded 0 im) := by
            simpa [hc0] using hbr
          refine ⟨_, { cB with pc := 0x81a#32 }, imB, [s], c',
            by
              rw [commProj_append, hcmB]
              rfl, ct hblkB hbr', rfl, hntB, hnpB, hldB, rfl, ?_,
            hagB, hc'B, (getSReg_with_pc ..).trans h5B, ?_,
            fun r hr => (getSReg_with_pc ..).trans (hfrB r hr)⟩
          · rw [readWords_cons imB pD 0 (by lia)]
            simp [readWords, imB, WordMem.readWord_writeWord_same]
          · simp only [words32Nat_cons, words32Nat_nil, Nat.mul_zero, Nat.add_zero]
            exact hadc
    | succ m' =>
      have hc1 : branchCond 1 (getSReg cB .x15) (getSReg cB .x0) = true := by
        rw [h15B, gr_x0]
        have hne : w32 (m' + 1) ≠ 0#32 := by
          intro heq
          have := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat] at this
          lia
        simpa [branchCond] using hne
      let cN := { cB with pc := 0x7fc#32 }
      have hbr' : CoreIoExec 0 [(0x818#32, .pure)] (fun c im => c = cB ∧ im = imB)
          (fun c im => c = cN ∧ im = imB ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 0 im) := by simpa [hc1, cN] using hbr
      have hd4N : (pD + 4#32).toNat = pD.toNat + 4 := w32_add_nat_eq pD 4 (by lia)
      have ha4N : (pA + 4#32).toNat = pA.toNat + 4 := w32_add_nat_eq pA 4 (by lia)
      have hb4N : (pB + 4#32).toNat = pB.toNat + 4 := w32_add_nat_eq pB 4 (by lia)
      obtain ⟨haDisj', haOut⟩ := step_disj hdHi haHi haDisj
      obtain ⟨hbDisj', hbOut⟩ := step_disj hdHi hbHi hbDisj
      have hxtRdB : readWords imB (pA + 4#32) (m' + 1) = xt := by
        rw [hxtRd]
        exact readWords_eq_of_agreeOutside hagB (by lia) (by lia)
          (by rcases haOut with h | h; exact Or.inl (by lia); exact Or.inr h)
      have hytRdB : readWords imB (pB + 4#32) (m' + 1) = yt := by
        rw [hytRd]
        exact readWords_eq_of_agreeOutside hagB (by lia) (by lia)
          (by rcases hbOut with h | h; exact Or.inl (by lia); exact Or.inr h)
      obtain ⟨trT, cEnd, imEnd, zsT, cout, hcmT, hexT, hpcE, hntE, hnpE, hldE, hzsTL, hrdT,
          hagT, hcoutB, h5E, hmathT, hfrE⟩ :=
        ih (by lia) (by lia) cN imB (pD + 4#32) (pA + 4#32) (pB + 4#32) c' xt yt
          hc'B (by simpa using hxsL) (by simpa using hysL)
          (by lia) (by lia) (by lia) (by lia) (by lia) hxtRdB
          (by lia) (by lia) hytRdB haDisj' hbDisj' rfl hntB hnpB hldB
          ((getSReg_with_pc ..).trans h10B) ((getSReg_with_pc ..).trans h11B)
          ((getSReg_with_pc ..).trans h12B) ((getSReg_with_pc ..).trans h5B)
          ((getSReg_with_pc ..).trans h15B)
      have hagAll : imemAgreeOutside im0 imEnd (pD.toNat / 4) (pD.toNat / 4 + (m' + 2)) :=
        imemAgreeOutside_trans
          (imemAgreeOutside_mono hagB (Nat.le_refl _) (by lia))
          (imemAgreeOutside_mono hagT (by lia) (by lia))
      have hrdAll : readWords imEnd pD (m' + 2) = s :: zsT := by
        rw [readWords_cons imEnd pD (m' + 1) (by lia), hrdT,
          hagT _ (Or.inl (by
            simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hd4N]
            lia))]
        simp [imB, WordMem.readWord_writeWord_same]
      refine ⟨_, cEnd, imEnd, s :: zsT, cout,
        by
          rw [commProj_append, commProj_append, hcmB, hcmT]
          rfl,
        ct (ct hblkB hbr') hexT, hpcE, hntE, hnpE, hldE, by simp [hzsTL], hrdAll, hagAll,
        hcoutB, h5E, ?_, fun r hr => (hfrE r hr).trans ((getSReg_with_pc ..).trans (hfrB r hr))⟩
      rw [words32Nat_cons, words32Nat_cons, words32Nat_cons,
        show 32 * (m' + 1 + 1) = 32 + 32 * (m' + 1) by lia, Nat.pow_add]
      have hmul := congrArg (2 ^ 32 * ·) hmathT
      rw [Nat.mul_add (2 ^ 32), Nat.mul_add (2 ^ 32), Nat.mul_add (2 ^ 32)] at hmul
      have hassoc : cout.toNat * (2 ^ 32 * 2 ^ (32 * (m' + 1))) =
          2 ^ 32 * (cout.toNat * 2 ^ (32 * (m' + 1))) := Nat.mul_left_comm ..
      have hcM : 2 ^ 32 * c'.toNat = c'.toNat * 2 ^ 32 := Nat.mul_comm ..
      rw [hassoc, Nat.add_assoc s.toNat, hmul, hcM]
      dsimp only [bc, c1, s, c2, c'] at hadc ⊢
      lia

theorem c0_add8_exec (c0 : CSt) (im0 : Imem) (pD pA pB ra : W32) (xs ys : L32)
    (hxsL : xs.length = 8) (hysL : ys.length = 8)
    (hdLo : megaImageBytes 0 ≤ pD.toNat) (hd4 : pD.toNat % 4 = 0) (hdHi : pD.toNat + 32 ≤ 0x1000)
    (ha4 : pA.toNat % 4 = 0) (haHi : pA.toNat + 32 ≤ 0x1000) (haRd : readWords im0 pA 8 = xs)
    (hb4 : pB.toNat % 4 = 0) (hbHi : pB.toNat + 32 ≤ 0x1000) (hbRd : readWords im0 pB 8 = ys)
    (haDisj : pD = pA ∨ pD.toNat + 32 ≤ pA.toNat ∨ pA.toNat + 32 ≤ pD.toNat)
    (hbDisj : pD = pB ∨ pD.toNat + 32 ≤ pB.toNat ∨ pB.toNat + 32 ≤ pD.toNat)
    (hpc : c0.pc = 0x7f8#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (h10 : getSReg c0 .x10 = pD) (h11 : getSReg c0 .x11 = pA) (h12 : getSReg c0 .x12 = pB)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) :
    let sum := words32Nat xs + words32Nat ys
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      imemAgreeOutside im0 im1 (pD.toNat / 4) (pD.toNat / 4 + 8) ∧
      readWords im1 pD 8 = natToWords32 8 (sum % 2 ^ 256) ∧
      getSReg c1 .x10 = (if 2 ^ 256 ≤ sum then 1#32 else 0#32) ∧
      ∀ reg, reg ≠ .x5 → reg ≠ .x8 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 →
        reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → getSReg c1 reg = getSReg c0 reg := by
  dsimp only
  obtain ⟨cI, trI, hcmI, hblkI, hpcI, hntI, hnpI, h5I, h15I, hfrI⟩ :=
    run_blk (P := fun s => getSReg s .x5 = 0#32 ∧ getSReg s .x15 = w32 8 ∧
        ∀ r, regNotIn r [.x5, .x15] = true → getSReg s r = getSReg c0 r)
      (imF := im0) (pc' := 0x7fc#32) cert_c0AddInit hpc hnt hnp hld ⟨trivial, trivial, trivial⟩
      (by decide) (by
        dsimp only [c0AddInitOps]
        apply ev_addi (v := 0#32) (gr_x0 _) (by decide)
        apply ev_addi (v := w32 8) (gr_x0 _) (by decide)
        apply ev_done
        exact ⟨by sreg, by sreg, fun r hr => by sframe hr⟩)
  obtain ⟨trL, cL, im1, zs, cout, hcmL, hexL, hpcL, hntL, hnpL, hld1, hzsL, hrd1, hag1,
      hcoutB, h5L, hmathL, hfrL⟩ :=
    c0_add_loop_exec 8 (by decide) (by decide) cI im0 pD pA pB 0#32 xs ys (Or.inl rfl)
      hxsL hysL hdLo hd4 hdHi ha4 haHi haRd hb4 hbHi hbRd haDisj hbDisj hpcI hntI hnpI hld
      ((hfrI .x10 rfl).trans h10) ((hfrI .x11 rfl).trans h11) ((hfrI .x12 rfl).trans h12) h5I h15I
  have hzsLt : words32Nat zs < 2 ^ 256 := words32Nat_lt_pow256 hzsL
  simp only [show (0#32 : W32).toNat = 0 from rfl, Nat.add_zero] at hmathL
  have hcoutEq : cout = (if 2 ^ 256 ≤ words32Nat xs + words32Nat ys then 1#32 else 0#32) := by
    rcases hcoutB with rfl | rfl
    · simp only [show (0#32 : W32).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero] at hmathL
      simp [show ¬ (2 ^ 256 ≤ words32Nat xs + words32Nat ys) by lia]
    · simp only [show (1#32 : W32).toNat = 1 from rfl, Nat.one_mul] at hmathL
      simp [show 2 ^ 256 ≤ words32Nat xs + words32Nat ys by lia]
  have hzsEq : zs = natToWords32 8 ((words32Nat xs + words32Nat ys) % 2 ^ 256) := by
    have hmod : (words32Nat xs + words32Nat ys) % 2 ^ 256 = words32Nat zs := by
      rw [← hmathL, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hzsLt]
    rw [hmod, ← hzsL, natToWords32_words32Nat]
  obtain ⟨cE, trE, hcmE, hblkE, hpcE, hntE, hnpE, h10E, hfrE⟩ :=
    run_blk (P := fun s => getSReg s .x10 = (if 2 ^ 256 ≤ words32Nat xs + words32Nat ys
        then 1#32 else 0#32) ∧
        ∀ r, regNotIn r [.x10] = true → getSReg s r = getSReg cL r)
      (imF := im1) (pc' := 0x81c#32) cert_c0AddEpi hpcL hntL hnpL hld1 ⟨trivial, trivial⟩
      (by decide) (by
        dsimp only [c0AddEpiOps]
        apply ev_add (gr_x0 _) h5L (by rw [BitVec.zero_add, hcoutEq])
        apply ev_done
        exact ⟨by sreg, fun r hr => by sframe hr⟩)
  have h1E := (hfrE .x1 rfl).trans ((hfrL .x1 rfl).trans ((hfrI .x1 rfl).trans hra))
  have hret := coreIoExec_jalr 0 0x81c .x1 cert_c0AddRet cE im1 hpcE hntE hnpE hld1
    (by rw [h1E]; exact hraEv)
  refine ⟨_, { cE with pc := getSReg cE .x1 }, im1,
    by
      rw [commProj_append, commProj_append, commProj_append, hcmI, hcmL, hcmE]
      rfl,
    ct (ct (ct hblkI hexL) hblkE) hret, h1E, hntE, hnpE, hld1, hag1,
    hzsEq ▸ hrd1, (getSReg_with_pc ..).trans h10E, fun reg h1 h2 h3 h4 h5' h6 h7 h8 => ?_⟩
  rw [getSReg_with_pc]
  exact (hfrE reg (by simp [regNotIn, h3.symm])).trans
    ((hfrL reg (by simp [regNotIn, h1.symm, h2.symm, h3.symm, h4.symm, h5'.symm,
      h6.symm, h7.symm, h8.symm])).trans (hfrI reg (by simp [regNotIn, h1.symm, h8.symm])))

private noncomputable def c0SubInitOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x820, .imm .addi .x5 .x0 0, 2), (0x822, .imm .addi .x15 .x0 8, 2)]
private noncomputable def c0SubBodyOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x824, .lw .x13 .x11 0, 2), (0x826, .lw .x14 .x12 0, 2),
   (0x828, .bin .sltu .x8 .x13 .x5, 4), (0x82c, .bin .sub .x13 .x13 .x5, 4),
   (0x830, .bin .sltu .x5 .x13 .x14, 4), (0x834, .bin .sub .x13 .x13 .x14, 2),
   (0x836, .sw .x13 .x10 0, 2), (0x838, .bin .add .x5 .x5 .x8, 2),
   (0x83a, .imm .addi .x10 .x10 4, 2), (0x83c, .imm .addi .x11 .x11 4, 2),
   (0x83e, .imm .addi .x12 .x12 4, 2), (0x840, .imm .addi .x15 .x15 (-1), 2)]
private noncomputable def c0SubEpiOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x844, .bin .add .x10 .x0 .x5, 2)]
private theorem cert_c0SubInit : decodeMegaBlock 0 0x820 2 = some c0SubInitOps := by decide
private theorem cert_c0SubBody : decodeMegaBlock 0 0x824 12 = some c0SubBodyOps := by decide
private theorem cert_c0SubBr : checkBranchAt 0 0x842 1 .x15 .x0 (-30) 2 = true := by decide
private theorem cert_c0SubEpi : decodeMegaBlock 0 0x844 1 = some c0SubEpiOps := by decide
private theorem cert_c0SubRet : checkJalrAt 0 0x846 .x1 = true := by decide

private theorem c0_sub_loop_exec (k : Nat) (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    (c0 : CSt) (im0 : Imem) (pD pA pB bor : W32) (xs ys : L32)
    (hc : bor = 0#32 ∨ bor = 1#32)
    (hxsL : xs.length = k) (hysL : ys.length = k)
    (hdLo : megaImageBytes 0 ≤ pD.toNat) (hd4 : pD.toNat % 4 = 0)
    (hdHi : pD.toNat + 4 * k ≤ 0x1000)
    (ha4 : pA.toNat % 4 = 0) (haHi : pA.toNat + 4 * k ≤ 0x1000) (haRd : readWords im0 pA k = xs)
    (hb4 : pB.toNat % 4 = 0) (hbHi : pB.toNat + 4 * k ≤ 0x1000) (hbRd : readWords im0 pB k = ys)
    (haDisj : pD = pA ∨ pD.toNat + 4 * k ≤ pA.toNat ∨ pA.toNat + 4 * k ≤ pD.toNat)
    (hbDisj : pD = pB ∨ pD.toNat + 4 * k ≤ pB.toNat ∨ pB.toNat + 4 * k ≤ pD.toNat)
    (hpc : c0.pc = 0x824#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (h10 : getSReg c0 .x10 = pD) (h11 : getSReg c0 .x11 = pA) (h12 : getSReg c0 .x12 = pB)
    (h5 : getSReg c0 .x5 = bor) (h15 : getSReg c0 .x15 = w32 k) :
    ∃ tr c1 im1 zs, ∃ bout : W32,
      commProj tr = [] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = 0x844#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      zs.length = k ∧ readWords im1 pD k = zs ∧
      imemAgreeOutside im0 im1 (pD.toNat / 4) (pD.toNat / 4 + k) ∧
      (bout = 0#32 ∨ bout = 1#32) ∧ getSReg c1 .x5 = bout ∧
      words32Nat zs + words32Nat ys + bor.toNat = words32Nat xs + bout.toNat * 2 ^ (32 * k) ∧
      ∀ r, regNotIn r [.x5, .x8, .x10, .x11, .x12, .x13, .x14, .x15] = true →
        getSReg c1 r = getSReg c0 r := by
  induction k generalizing c0 im0 pD pA pB bor xs ys with
  | zero => lia
  | succ m ih =>
    rcases xs with _ | ⟨x, xt⟩
    · simp at hxsL
    rcases ys with _ | ⟨y, yt⟩
    · simp at hysL
    have hstk : isMegaStackWordAddr 0 pD := ⟨hdLo, by lia, hd4⟩
    have hspA := readWords_cons im0 pA m (by lia)
    rw [haRd] at hspA
    injection hspA with hxEq hxtRd
    have hspB := readWords_cons im0 pB m (by lia)
    rw [hbRd] at hspB
    injection hspB with hyEq hytRd
    let b1 : W32 := if x.ult bor then 1#32 else 0#32
    let xc := x - bor
    let b2 : W32 := if xc.ult y then 1#32 else 0#32
    let d := xc - y
    let b' := b2 + b1
    let imB := im0.writeWord (pD.extractLsb' 2 10) d
    obtain ⟨cB, trB, hcmB, hblkB, hpcB, hntB, hnpB, h5B, h10B, h11B, h12B, h15B, hfrB⟩ :=
      run_blk (P := fun st => getSReg st .x5 = b' ∧ getSReg st .x10 = pD + 4#32 ∧
          getSReg st .x11 = pA + 4#32 ∧ getSReg st .x12 = pB + 4#32 ∧ getSReg st .x15 = w32 m ∧
          ∀ r, regNotIn r [.x5, .x8, .x10, .x11, .x12, .x13, .x14, .x15] = true →
            getSReg st r = getSReg c0 r)
        (imF := imB) (pc' := 0x842#32) cert_c0SubBody hpc hnt hnp hld
        (pre_lw h11 (i64w 0 0#32) (by rw [BitVec.add_zero]; exact ⟨by lia, ha4⟩) fun _ =>
          pre_lw (by sreg) (i64w 0 0#32) (by rw [BitVec.add_zero]; exact ⟨by lia, hb4⟩) fun _ =>
          pre_bin_skip fun _ => pre_bin_skip fun _ => pre_bin_skip fun _ => pre_bin_skip fun _ =>
          pre_sw (by sreg) (i64w 0 0#32) (by rw [BitVec.add_zero]; exact hstk) fun _ =>
          ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩)
        (by decide) (by
          dsimp only [c0SubBodyOps]
          apply ev_lw (v := x) h11 (i64w 0 0#32) (by rw [BitVec.add_zero]; exact hxEq.symm)
          apply ev_lw (v := y) (by sreg) (i64w 0 0#32) (by rw [BitVec.add_zero]; exact hyEq.symm)
          apply ev_sltu (by sreg) (by sreg)
          apply ev_sub (by sreg) (by sreg)
          apply ev_sltu (by sreg) (by sreg)
          apply ev_sub (by sreg) (by sreg)
          apply ev_sw (by sreg) (i64w 0 0#32) (by sreg)
          apply ev_add (by sreg) (by sreg)
          apply ev_addi (by sreg) (by rw [i64w 4 4#32])
          apply ev_addi (by sreg) (by rw [i64w 4 4#32])
          apply ev_addi (by sreg) (by rw [i64w 4 4#32])
          apply ev_addi (by sreg) (c0_w32_add_neg1 m)
          rw [BitVec.add_zero]
          apply ev_done
          exact ⟨by sreg, by sreg, by sreg, by sreg, by sreg, fun r hr => by sframe hr⟩)
    have hldB : MegaImemLoaded 0 imB := megaImemLoaded_writeWord_stack hld hstk
    have hagB : imemAgreeOutside im0 imB (pD.toNat / 4) (pD.toNat / 4 + 1) :=
      imemAgreeOutside_writeWord_addr (by lia) (by lia) (by lia)
    have hbr := coreIoExec_branch_tgt 0 0x842 1 .x15 .x0 (-30) 2 0x824#32 0x844#32
      cert_c0SubBr (by decide) (by decide) (by decide) cB imB hpcB hntB hnpB hldB
    obtain ⟨hb'B, hsbb⟩ := bv32_sbb_exact x y bor hc
    cases m with
    | zero =>
      cases xt with
      | cons _ _ => simp at hxsL
      | nil =>
        cases yt with
        | cons _ _ => simp at hysL
        | nil =>
          have hc0 : branchCond 1 (getSReg cB .x15) (getSReg cB .x0) = false := by
            rw [h15B, gr_x0]
            rfl
          have hbr' : CoreIoExec 0 [(0x842#32, .pure)] (fun c im => c = cB ∧ im = imB)
              (fun c im => c = { cB with pc := 0x844#32 } ∧ im = imB ∧
                c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded 0 im) := by
            simpa [hc0] using hbr
          refine ⟨_, { cB with pc := 0x844#32 }, imB, [d], b',
            by
              rw [commProj_append, hcmB]
              rfl, ct hblkB hbr', rfl, hntB, hnpB, hldB, rfl, ?_,
            hagB, hb'B, (getSReg_with_pc ..).trans h5B, ?_,
            fun r hr => (getSReg_with_pc ..).trans (hfrB r hr)⟩
          · rw [readWords_cons imB pD 0 (by lia)]
            simp [readWords, imB, WordMem.readWord_writeWord_same]
          · simp only [words32Nat_cons, words32Nat_nil, Nat.mul_zero, Nat.add_zero]
            exact hsbb
    | succ m' =>
      have hc1 : branchCond 1 (getSReg cB .x15) (getSReg cB .x0) = true := by
        rw [h15B, gr_x0]
        have hne : w32 (m' + 1) ≠ 0#32 := by
          intro heq
          have := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat] at this
          lia
        simpa [branchCond] using hne
      let cN := { cB with pc := 0x824#32 }
      have hbr' : CoreIoExec 0 [(0x842#32, .pure)] (fun c im => c = cB ∧ im = imB)
          (fun c im => c = cN ∧ im = imB ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 0 im) := by simpa [hc1, cN] using hbr
      have hd4N : (pD + 4#32).toNat = pD.toNat + 4 := w32_add_nat_eq pD 4 (by lia)
      have ha4N : (pA + 4#32).toNat = pA.toNat + 4 := w32_add_nat_eq pA 4 (by lia)
      have hb4N : (pB + 4#32).toNat = pB.toNat + 4 := w32_add_nat_eq pB 4 (by lia)
      obtain ⟨haDisj', haOut⟩ := step_disj hdHi haHi haDisj
      obtain ⟨hbDisj', hbOut⟩ := step_disj hdHi hbHi hbDisj
      have hxtRdB : readWords imB (pA + 4#32) (m' + 1) = xt := by
        rw [hxtRd]
        exact readWords_eq_of_agreeOutside hagB (by lia) (by lia)
          (by rcases haOut with h | h; exact Or.inl (by lia); exact Or.inr h)
      have hytRdB : readWords imB (pB + 4#32) (m' + 1) = yt := by
        rw [hytRd]
        exact readWords_eq_of_agreeOutside hagB (by lia) (by lia)
          (by rcases hbOut with h | h; exact Or.inl (by lia); exact Or.inr h)
      obtain ⟨trT, cEnd, imEnd, zsT, bout, hcmT, hexT, hpcE, hntE, hnpE, hldE, hzsTL, hrdT,
          hagT, hboutB, h5E, hmathT, hfrE⟩ :=
        ih (by lia) (by lia) cN imB (pD + 4#32) (pA + 4#32) (pB + 4#32) b' xt yt
          hb'B (by simpa using hxsL) (by simpa using hysL)
          (by lia) (by lia) (by lia) (by lia) (by lia) hxtRdB
          (by lia) (by lia) hytRdB haDisj' hbDisj' rfl hntB hnpB hldB
          ((getSReg_with_pc ..).trans h10B) ((getSReg_with_pc ..).trans h11B)
          ((getSReg_with_pc ..).trans h12B) ((getSReg_with_pc ..).trans h5B)
          ((getSReg_with_pc ..).trans h15B)
      have hagAll : imemAgreeOutside im0 imEnd (pD.toNat / 4) (pD.toNat / 4 + (m' + 2)) :=
        imemAgreeOutside_trans
          (imemAgreeOutside_mono hagB (Nat.le_refl _) (by lia))
          (imemAgreeOutside_mono hagT (by lia) (by lia))
      have hrdAll : readWords imEnd pD (m' + 2) = d :: zsT := by
        rw [readWords_cons imEnd pD (m' + 1) (by lia), hrdT,
          hagT _ (Or.inl (by
            simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hd4N]
            lia))]
        simp [imB, WordMem.readWord_writeWord_same]
      refine ⟨_, cEnd, imEnd, d :: zsT, bout,
        by
          rw [commProj_append, commProj_append, hcmB, hcmT]
          rfl,
        ct (ct hblkB hbr') hexT, hpcE, hntE, hnpE, hldE, by simp [hzsTL], hrdAll, hagAll,
        hboutB, h5E, ?_, fun r hr => (hfrE r hr).trans ((getSReg_with_pc ..).trans (hfrB r hr))⟩
      rw [words32Nat_cons, words32Nat_cons, words32Nat_cons,
        show 32 * (m' + 1 + 1) = 32 + 32 * (m' + 1) by lia, Nat.pow_add]
      have hmul := congrArg (2 ^ 32 * ·) hmathT
      rw [Nat.mul_add (2 ^ 32), Nat.mul_add (2 ^ 32), Nat.mul_add (2 ^ 32)] at hmul
      have hassoc : bout.toNat * (2 ^ 32 * 2 ^ (32 * (m' + 1))) =
          2 ^ 32 * (bout.toNat * 2 ^ (32 * (m' + 1))) := Nat.mul_left_comm ..
      have hbM : 2 ^ 32 * b'.toNat = b'.toNat * 2 ^ 32 := Nat.mul_comm ..
      rw [hassoc]
      dsimp only [b1, xc, b2, d, b'] at hsbb hmul hbM ⊢
      lia

theorem c0_sub8_exec (c0 : CSt) (im0 : Imem) (pD pA pB ra : W32) (xs ys : L32)
    (hxsL : xs.length = 8) (hysL : ys.length = 8)
    (hdLo : megaImageBytes 0 ≤ pD.toNat) (hd4 : pD.toNat % 4 = 0) (hdHi : pD.toNat + 32 ≤ 0x1000)
    (ha4 : pA.toNat % 4 = 0) (haHi : pA.toNat + 32 ≤ 0x1000) (haRd : readWords im0 pA 8 = xs)
    (hb4 : pB.toNat % 4 = 0) (hbHi : pB.toNat + 32 ≤ 0x1000) (hbRd : readWords im0 pB 8 = ys)
    (haDisj : pD = pA ∨ pD.toNat + 32 ≤ pA.toNat ∨ pA.toNat + 32 ≤ pD.toNat)
    (hbDisj : pD = pB ∨ pD.toNat + 32 ≤ pB.toNat ∨ pB.toNat + 32 ≤ pD.toNat)
    (hpc : c0.pc = 0x820#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (h10 : getSReg c0 .x10 = pD) (h11 : getSReg c0 .x11 = pA) (h12 : getSReg c0 .x12 = pB)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) :
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      imemAgreeOutside im0 im1 (pD.toNat / 4) (pD.toNat / 4 + 8) ∧
      readWords im1 pD 8 = natToWords32 8 ((2 ^ 256 + words32Nat xs - words32Nat ys) % 2 ^ 256) ∧
      getSReg c1 .x10 = (if words32Nat xs < words32Nat ys then 1#32 else 0#32) ∧
      ∀ reg, reg ≠ .x5 → reg ≠ .x8 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 →
        reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → getSReg c1 reg = getSReg c0 reg := by
  obtain ⟨cI, trI, hcmI, hblkI, hpcI, hntI, hnpI, h5I, h15I, hfrI⟩ :=
    run_blk (P := fun s => getSReg s .x5 = 0#32 ∧ getSReg s .x15 = w32 8 ∧
        ∀ r, regNotIn r [.x5, .x15] = true → getSReg s r = getSReg c0 r)
      (imF := im0) (pc' := 0x824#32) cert_c0SubInit hpc hnt hnp hld ⟨trivial, trivial, trivial⟩
      (by decide) (by
        dsimp only [c0SubInitOps]
        apply ev_addi (v := 0#32) (gr_x0 _) (by decide)
        apply ev_addi (v := w32 8) (gr_x0 _) (by decide)
        apply ev_done
        exact ⟨by sreg, by sreg, fun r hr => by sframe hr⟩)
  obtain ⟨trL, cL, im1, zs, bout, hcmL, hexL, hpcL, hntL, hnpL, hld1, hzsL, hrd1, hag1,
      hboutB, h5L, hmathL, hfrL⟩ :=
    c0_sub_loop_exec 8 (by decide) (by decide) cI im0 pD pA pB 0#32 xs ys (Or.inl rfl)
      hxsL hysL hdLo hd4 hdHi ha4 haHi haRd hb4 hbHi hbRd haDisj hbDisj hpcI hntI hnpI hld
      ((hfrI .x10 rfl).trans h10) ((hfrI .x11 rfl).trans h11) ((hfrI .x12 rfl).trans h12) h5I h15I
  have hzsLt : words32Nat zs < 2 ^ 256 := words32Nat_lt_pow256 hzsL
  have hxsLt : words32Nat xs < 2 ^ 256 := words32Nat_lt_pow256 hxsL
  have hysLt : words32Nat ys < 2 ^ 256 := words32Nat_lt_pow256 hysL
  simp only [show (0#32 : W32).toNat = 0 from rfl, Nat.add_zero] at hmathL
  have hboutEq : bout = (if words32Nat xs < words32Nat ys then 1#32 else 0#32) := by
    rcases hboutB with rfl | rfl
    · simp only [show (0#32 : W32).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero] at hmathL
      simp [show ¬ (words32Nat xs < words32Nat ys) by lia]
    · simp only [show (1#32 : W32).toNat = 1 from rfl, Nat.one_mul] at hmathL
      simp [show words32Nat xs < words32Nat ys by lia]
  have hzsEq : zs = natToWords32 8 ((2 ^ 256 + words32Nat xs - words32Nat ys) % 2 ^ 256) := by
    have hmod : (2 ^ 256 + words32Nat xs - words32Nat ys) % 2 ^ 256 = words32Nat zs := by
      rcases hboutB with rfl | rfl
      · simp only [show (0#32 : W32).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero] at hmathL
        have hsub : 2 ^ 256 + words32Nat xs - words32Nat ys = words32Nat zs + 1 * 2 ^ 256 := by
          lia
        rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hzsLt]
      · simp only [show (1#32 : W32).toNat = 1 from rfl, Nat.one_mul] at hmathL
        rw [show 2 ^ 256 + words32Nat xs - words32Nat ys = words32Nat zs by lia,
          Nat.mod_eq_of_lt hzsLt]
    rw [hmod, ← hzsL, natToWords32_words32Nat]
  obtain ⟨cE, trE, hcmE, hblkE, hpcE, hntE, hnpE, h10E, hfrE⟩ :=
    run_blk (P := fun s => getSReg s .x10 = (if words32Nat xs < words32Nat ys then 1#32 else 0#32) ∧
        ∀ r, regNotIn r [.x10] = true → getSReg s r = getSReg cL r)
      (imF := im1) (pc' := 0x846#32) cert_c0SubEpi hpcL hntL hnpL hld1 ⟨trivial, trivial⟩
      (by decide) (by
        dsimp only [c0SubEpiOps]
        apply ev_add (gr_x0 _) h5L (by rw [BitVec.zero_add, hboutEq])
        apply ev_done
        exact ⟨by sreg, fun r hr => by sframe hr⟩)
  have h1E := (hfrE .x1 rfl).trans ((hfrL .x1 rfl).trans ((hfrI .x1 rfl).trans hra))
  have hret := coreIoExec_jalr 0 0x846 .x1 cert_c0SubRet cE im1 hpcE hntE hnpE hld1
    (by rw [h1E]; exact hraEv)
  refine ⟨_, { cE with pc := getSReg cE .x1 }, im1,
    by
      rw [commProj_append, commProj_append, commProj_append, hcmI, hcmL, hcmE]
      rfl,
    ct (ct (ct hblkI hexL) hblkE) hret, h1E, hntE, hnpE, hld1, hag1,
    hzsEq ▸ hrd1, (getSReg_with_pc ..).trans h10E, fun reg h1 h2 h3 h4 h5' h6 h7 h8 => ?_⟩
  rw [getSReg_with_pc]
  exact (hfrE reg (by simp [regNotIn, h3.symm])).trans
    ((hfrL reg (by simp [regNotIn, h1.symm, h2.symm, h3.symm, h4.symm, h5'.symm,
      h6.symm, h7.symm, h8.symm])).trans (hfrI reg (by simp [regNotIn, h1.symm, h8.symm])))

/-! ## 5. `c0_lt8` (`0x7f0`), `c0_fe_add` (`0x848`), `c0_chk_1_lt_n` (`0x874`) -/

private noncomputable def c0LtOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x7f0, .bin .add .x12 .x0 .x11, 2), (0x7f2, .bin .add .x11 .x0 .x10, 2),
   (0x7f4, .imm .addi .x10 .x2 224, 2)]
private theorem cert_c0LtOps : decodeMegaBlock 0 0x7f0 3 = some c0LtOps := by decide
private theorem cert_c0LtJ : checkJalAt 0 0x7f6 .x0 42 2 = true := by decide

theorem c0_lt8_exec (c0 : CSt) (im0 : Imem) (pA pB ra : W32) (xs ys : L32)
    (hxsL : xs.length = 8) (hysL : ys.length = 8)
    (ha4 : pA.toNat % 4 = 0) (haHi : pA.toNat + 32 ≤ 0x1000) (haRd : readWords im0 pA 8 = xs)
    (hb4 : pB.toNat % 4 = 0) (hbHi : pB.toNat + 32 ≤ 0x1000) (hbRd : readWords im0 pB 8 = ys)
    (haDisj : c0Slot 7 = pA ∨ (c0Slot 7).toNat + 32 ≤ pA.toNat ∨ pA.toNat + 32 ≤ (c0Slot 7).toNat)
    (hbDisj : c0Slot 7 = pB ∨ (c0Slot 7).toNat + 32 ≤ pB.toNat ∨ pB.toNat + 32 ≤ (c0Slot 7).toNat)
    (hpc : c0.pc = 0x7f0#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp)
    (h10 : getSReg c0 .x10 = pA) (h11 : getSReg c0 .x11 = pB)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) :
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      imemAgreeOutside im0 im1 ((c0Slot 7).toNat / 4) ((c0Slot 7).toNat / 4 + 8) ∧
      getSReg c1 .x10 = (if words32Nat xs < words32Nat ys then 1#32 else 0#32) ∧
      ∀ reg, reg ≠ .x5 → reg ≠ .x8 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 →
        reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → getSReg c1 reg = getSReg c0 reg := by
  obtain ⟨cA, trA, hcmA, hblkA, hpcA, hntA, hnpA, h10A, h11A, h12A, hfrA⟩ :=
    run_blk (P := fun s => getSReg s .x10 = c0Slot 7 ∧ getSReg s .x11 = pA ∧ getSReg s .x12 = pB ∧
        ∀ r, regNotIn r [.x10, .x11, .x12] = true → getSReg s r = getSReg c0 r)
      (imF := im0) (pc' := 0x7f6#32) cert_c0LtOps hpc hnt hnp hld ⟨trivial, trivial, trivial,
        trivial⟩ (by decide) (by
        dsimp only [c0LtOps]
        apply ev_add (gr_x0 _) h11 (BitVec.zero_add _)
        apply ev_add (gr_x0 _) (by sreg) (BitVec.zero_add _)
        apply ev_addi (v := c0Slot 7) (by sreg) (by decide)
        apply ev_done
        exact ⟨by sreg, by sreg, by sreg, fun r hr => by sframe hr⟩)
  have hj := coreIoExec_jal_tgt 0 0x7f6 .x0 42 2 0x820#32 0x7f8#32 cert_c0LtJ
    (by decide) (by decide) (by decide) cA im0 hpcA hntA hnpA hld
  let cJ := { setSReg cA .x0 0x7f8#32 with pc := 0x820#32 }
  obtain ⟨trS, c1, im1, hcmS, hexS, hpc1, hnt1, hnp1, hld1, hag1, _, h10_1, hfr1⟩ :=
    c0_sub8_exec cJ im0 (c0Slot 7) pA pB ra xs ys hxsL hysL (by decide) (by decide) (by decide)
      ha4 haHi haRd hb4 hbHi hbRd haDisj hbDisj rfl hntA hnpA hld
      ((getSReg_with_pc ..).trans h10A) ((getSReg_with_pc ..).trans h11A)
      ((getSReg_with_pc ..).trans h12A) ((getSReg_with_pc ..).trans ((hfrA .x1 rfl).trans hra))
      hraEv
  refine ⟨_, c1, im1, by rw [commProj_append, commProj_append, hcmA, hcmS]; rfl,
    ct (ct hblkA hj) hexS, hpc1, hnt1, hnp1, hld1, hag1, h10_1,
    fun reg h1 h2 h3 h4 h5' h6 h7 h8 => ?_⟩
  rw [hfr1 reg h1 h2 h3 h4 h5' h6 h7 h8]
  exact (getSReg_with_pc ..).trans
    (hfrA reg (by simp [regNotIn, h3.symm, h4.symm, h5'.symm]))

private noncomputable def c0FeAddPreOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x848, .bin .add .x7 .x0 .x10, 2), (0x84a, .bin .add .x26 .x0 .x1, 2)]
private noncomputable def c0FeAddLoadOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x84e, .bin .add .x14 .x0 .x10, 2), (0x850, .bin .add .x1 .x0 .x26, 2),
   (0x852, .bin .add .x10 .x0 .x7, 2), (0x854, .lw .x8 .x10 0, 2),
   (0x856, .lw .x9 .x10 4, 2), (0x858, .lw .x3 .x10 8, 4),
   (0x85c, .lw .x4 .x10 12, 4), (0x860, .lw .x26 .x10 16, 4),
   (0x864, .lw .x13 .x10 20, 2), (0x866, .bin .add .x27 .x0 .x13, 2),
   (0x868, .lw .x11 .x10 24, 4), (0x86c, .lw .x12 .x10 28, 4)]
private theorem cert_c0FeAddPre : decodeMegaBlock 0 0x848 2 = some c0FeAddPreOps := by decide
private theorem cert_c0FeAddJAdd : checkJalAt 0 0x84c .x1 (-84) 2 = true := by decide
private theorem cert_c0FeAddLoadA :
    decodeMegaBlock 0 0x84e 6 = some (c0FeAddLoadOps.take 6) := by decide
private theorem cert_c0FeAddLoadB :
    decodeMegaBlock 0 0x85c 6 = some (c0FeAddLoadOps.drop 6) := by decide
private theorem cert_c0FeAddJCsub : checkJalAt 0 0x870 .x0 (-1860) 2 = true := by decide

theorem c0_fe_add_exec (c0 : CSt) (im0 : Imem) (pD pA pB ra : W32) (xs ys : L32)
    (hxsL : xs.length = 8) (hysL : ys.length = 8)
    (hxsLt : words32Nat xs < p256) (hysLt : words32Nat ys < p256)
    (hdLo : megaImageBytes 0 ≤ pD.toNat) (hd4 : pD.toNat % 4 = 0) (hdHi : pD.toNat + 32 ≤ 0x1000)
    (ha4 : pA.toNat % 4 = 0) (haHi : pA.toNat + 32 ≤ 0x1000) (haRd : readWords im0 pA 8 = xs)
    (hb4 : pB.toNat % 4 = 0) (hbHi : pB.toNat + 32 ≤ 0x1000) (hbRd : readWords im0 pB 8 = ys)
    (haDisj : pD = pA ∨ pD.toNat + 32 ≤ pA.toNat ∨ pA.toNat + 32 ≤ pD.toNat)
    (hbDisj : pD = pB ∨ pD.toNat + 32 ≤ pB.toNat ∨ pB.toNat + 32 ≤ pD.toNat)
    (hpc : c0.pc = 0x848#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (h10 : getSReg c0 .x10 = pD) (h11 : getSReg c0 .x11 = pA) (h12 : getSReg c0 .x12 = pB)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) :
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      imemAgreeOutside im0 im1 (pD.toNat / 4) (pD.toNat / 4 + 8) ∧
      readWords im1 pD 8 = natToWords32 8 (fpAdd (words32Nat xs) (words32Nat ys)) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = getSReg c0 .x2 := by
  have hw1 : isWritableSReg .x1 = true := by decide
  obtain ⟨cP, trP, hcmP, hblkP, hpcP, hntP, hnpP, h7P, h26P, hfrP⟩ :=
    run_blk (P := fun s => getSReg s .x7 = pD ∧ getSReg s .x26 = ra ∧
        ∀ r, regNotIn r [.x7, .x26] = true → getSReg s r = getSReg c0 r)
      (imF := im0) (pc' := 0x84c#32) cert_c0FeAddPre hpc hnt hnp hld ⟨trivial, trivial, trivial⟩
      (by decide) (by
        dsimp only [c0FeAddPreOps]
        apply ev_add (gr_x0 _) h10 (BitVec.zero_add _)
        apply ev_add (gr_x0 _) (by sreg) (BitVec.zero_add _)
        apply ev_done
        exact ⟨by sreg, by sreg, fun r hr => by sframe hr⟩)
  have hjA := coreIoExec_jal_tgt 0 0x84c .x1 (-84) 2 0x7f8#32 0x84e#32 cert_c0FeAddJAdd
    (by decide) (by decide) (by decide) cP im0 hpcP hntP hnpP hld
  let cJA := { setSReg cP .x1 0x84e#32 with pc := 0x7f8#32 }
  obtain ⟨trA, cA, imA, hcmA, hexA, hpcA, hntA, hnpA, hldA, hagA, hrdA, h10A, hfrA⟩ :=
    c0_add8_exec cJA im0 pD pA pB 0x84e#32 xs ys hxsL hysL hdLo hd4 hdHi ha4 haHi haRd
      hb4 hbHi hbRd haDisj hbDisj rfl (by simp only [cJA, setSReg_trapped, hntP])
      (by simp only [cJA, setSReg_pendingWb, hnpP]) hld
      (by dsimp only [cJA]; rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hfrP .x10 rfl,
        h10])
      (by dsimp only [cJA]; rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hfrP .x11 rfl,
        h11])
      (by dsimp only [cJA]; rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hfrP .x12 rfl,
        h12])
      (by dsimp only [cJA]; rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  have h7A : getSReg cA .x7 = pD :=
    (hfrA .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans (by dsimp only [cJA]; rw [getSReg_with_pc, getSReg_setSReg_ne _ (by
        decide), h7P])
  have h26A : getSReg cA .x26 = ra :=
    (hfrA .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans (by dsimp only [cJA]; rw [getSReg_with_pc, getSReg_setSReg_ne _ (by
        decide), h26P])
  have h2A : getSReg cA .x2 = getSReg c0 .x2 :=
    (hfrA .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans (by dsimp only [cJA]; rw [getSReg_with_pc, getSReg_setSReg_ne _ (by
        decide), hfrP .x2 rfl])
  let us := natToWords32 8 ((words32Nat xs + words32Nat ys) % 2 ^ 256)
  have husL : us.length = 8 := natToWords32_length 8 _
  rcases husEq : us with
    _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp [husEq] at husL)
  rw [show natToWords32 8 ((words32Nat xs + words32Nat ys) % 2 ^ 256) =
      [u0, u1, u2, u3, u4, u5, u6, u7] from husEq] at hrdA
  have huRd : ∀ (i : Nat) (hi : i < 8),
      imA.readWord ((pD + w32 (4 * i)).extractLsb' 2 10) =
        [u0, u1, u2, u3, u4, u5, u6, u7][i]'hi := fun i hi => by
    have hg := readWords_getElem imA pD 8 i hi (by lia)
    simpa [hrdA] using hg.symm
  have hlocD : ∀ (i : Nat), i < 8 → isLocalWordAddr (pD + w32 (4 * i)) := fun i hi =>
    addr_off_local pD (4 * i) (by lia) hd4 (by lia)
  let carry : W32 := if 2 ^ 256 ≤ words32Nat xs + words32Nat ys then 1#32 else 0#32
  obtain ⟨cLA, trLA, hcmLA, hblkLA, hpcLA, hntLA, hnpLA, h14LA, h1LA, h10LA, h2LA, h8LA, h9LA,
      h3LA⟩ :=
    run_blk (P := fun s => getSReg s .x14 = carry ∧ getSReg s .x1 = ra ∧ getSReg s .x10 = pD ∧
        getSReg s .x2 = getSReg c0 .x2 ∧ getSReg s .x8 = u0 ∧ getSReg s .x9 = u1 ∧
        getSReg s .x3 = u2)
      (imF := imA) (pc' := 0x85c#32) cert_c0FeAddLoadA hpcA hntA hnpA hldA
      (pre_bin_skip fun _ => pre_bin_skip fun _ =>
        pre_add_val (gr_x0 _) (by sreg) (BitVec.zero_add pD)
          (pre_lw (by sreg) (i64w 0 0#32) (hlocD 0 (by decide)) fun _ =>
            pre_lw (by sreg) (i64w 4 4#32) (hlocD 1 (by decide)) fun _ =>
            pre_lw (by sreg) (i64w 8 8#32) (hlocD 2 (by decide)) fun _ => trivial))
      (by decide) (by
        dsimp only [c0FeAddLoadOps, List.take]
        apply ev_add (gr_x0 _) h10A (BitVec.zero_add _)
        apply ev_add (gr_x0 _) (by sreg) (BitVec.zero_add _)
        apply ev_add (gr_x0 _) (by sreg) (BitVec.zero_add _)
        apply ev_lw (by sreg) (i64w 0 0#32) (huRd 0 (by decide))
        apply ev_lw (by sreg) (i64w 4 4#32) (huRd 1 (by decide))
        apply ev_lw (by sreg) (i64w 8 8#32) (huRd 2 (by decide))
        apply ev_done
        exact ⟨by sreg, by sreg, by sreg, by sreg, by sreg, by sreg, by sreg⟩)
  obtain ⟨cLB, trLB, hcmLB, hblkLB, hpcLB, hntLB, hnpLB, h1LB, h2LB, h10LB, h14LB, h8LB, h9LB,
      h3LB, h4LB, h26LB, h27LB, h11LB, h12LB⟩ :=
    run_blk (P := fun s => getSReg s .x1 = ra ∧ getSReg s .x2 = getSReg c0 .x2 ∧
        getSReg s .x10 = pD ∧ getSReg s .x14 = carry ∧ getSReg s .x8 = u0 ∧ getSReg s .x9 = u1 ∧
        getSReg s .x3 = u2 ∧ getSReg s .x4 = u3 ∧ getSReg s .x26 = u4 ∧ getSReg s .x27 = u5 ∧
        getSReg s .x11 = u6 ∧ getSReg s .x12 = u7)
      (imF := imA) (pc' := 0x870#32) cert_c0FeAddLoadB hpcLA hntLA hnpLA hldA
      (pre_lw h10LA (i64w 12 12#32) (hlocD 3 (by decide)) fun _ =>
        pre_lw (by sreg) (i64w 16 16#32) (hlocD 4 (by decide)) fun _ =>
        pre_lw (by sreg) (i64w 20 20#32) (hlocD 5 (by decide)) fun _ =>
        pre_bin_skip fun _ =>
        pre_lw (by sreg) (i64w 24 24#32) (hlocD 6 (by decide)) fun _ =>
        pre_lw (by sreg) (i64w 28 28#32) (hlocD 7 (by decide)) fun _ => trivial)
      (by decide) (by
        dsimp only [c0FeAddLoadOps, List.drop]
        apply ev_lw h10LA (i64w 12 12#32) (huRd 3 (by decide))
        apply ev_lw (by sreg) (i64w 16 16#32) (huRd 4 (by decide))
        apply ev_lw (by sreg) (i64w 20 20#32) (huRd 5 (by decide))
        apply ev_add (gr_x0 _) (by sreg) (BitVec.zero_add _)
        apply ev_lw (by sreg) (i64w 24 24#32) (huRd 6 (by decide))
        apply ev_lw (by sreg) (i64w 28 28#32) (huRd 7 (by decide))
        apply ev_done
        exact ⟨by sreg, by sreg, by sreg, by sreg, by sreg, by sreg, by sreg, by sreg, by sreg,
          by sreg, by sreg, by sreg⟩)
  have hjC := coreIoExec_jal_tgt 0 0x870 .x0 (-1860) 2 0x12c#32 0x872#32 cert_c0FeAddJCsub
    (by decide) (by decide) (by decide) cLB imA hpcLB hntLB hnpLB hldA
  let cJC := { setSReg cLB .x0 0x872#32 with pc := 0x12c#32 }
  have hsumEq : words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256 =
      words32Nat xs + words32Nat ys := by
    rw [← husEq, words32Nat_natToWords32, show 2 ^ (32 * 8) = 2 ^ 256 from rfl, Nat.mod_mod]
    by_cases hge : 2 ^ 256 ≤ words32Nat xs + words32Nat ys
    · simp only [carry, hge, ↓reduceIte, show (1#32 : W32).toNat = 1 from rfl, Nat.one_mul]
      have := words32Nat_lt_pow256 hxsL
      have := words32Nat_lt_pow256 hysL
      lia
    · simp only [carry, hge, ↓reduceIte, show (0#32 : W32).toNat = 0 from rfl, Nat.zero_mul,
        Nat.add_zero]
      exact Nat.mod_eq_of_lt (by lia)
  have hcarryB : carry = 0#32 ∨ carry = 1#32 := by dsimp only [carry]; split <;> simp
  obtain ⟨trC, c1, im1, hcmC, hexC, hpc1, hnt1, hnp1, hld1, hagC, hrd1, h1_1, h2_1⟩ :=
    csubPReg_exec true cJC imA pD ra u0 u1 u2 u3 u4 u5 u6 u7 carry hcarryB
      (by rw [hsumEq]; lia) rfl hntLB hnpLB hldA
      ((getSReg_with_pc ..).trans h10LB) ((getSReg_with_pc ..).trans h1LB) hraEv
      ((getSReg_with_pc ..).trans h8LB) ((getSReg_with_pc ..).trans h9LB)
      ((getSReg_with_pc ..).trans h3LB) ((getSReg_with_pc ..).trans h4LB)
      ((getSReg_with_pc ..).trans h26LB) ((getSReg_with_pc ..).trans h27LB)
      ((getSReg_with_pc ..).trans h11LB) ((getSReg_with_pc ..).trans h12LB)
      ((getSReg_with_pc ..).trans h14LB) hdLo hd4 hdHi
  rw [hsumEq] at hrd1
  exact ⟨_, c1, im1,
    by
      simp only [commProj_append, hcmP, hcmA, hcmLA, hcmLB, hcmC]
      rfl,
    ct (ct (ct (ct (ct (ct hblkP hjA) hexA) hblkLA) hblkLB) hjC) hexC,
    hpc1, hnt1, hnp1, hld1, imemAgreeOutside_trans hagA hagC, hrd1, h1_1,
    h2_1.trans ((getSReg_with_pc ..).trans h2LB)⟩

private noncomputable def c0ChkPreOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x874, .sw .x1 .x2 288, 4), (0x878, .bin .add .x7 .x0 .x10, 2)]
private noncomputable def c0ChkMidOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x87e, .bin .add .x10 .x0 .x7, 2), (0x880, .nop, 2),
   (0x882, .imm .auipc .x11 .x0 0, 4), (0x886, .imm .addi .x11 .x11 1366, 4)]
private noncomputable def c0ChkRetOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x88c, .lw .x1 .x2 288, 4)]
private noncomputable def c0ChkZeroOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x892, .imm .addi .x10 .x0 0, 2), (0x894, .lw .x1 .x2 288, 4)]
private theorem cert_c0ChkPre : decodeMegaBlock 0 0x874 2 = some c0ChkPreOps := by decide
private theorem cert_c0ChkJZ : checkJalAt 0 0x87a .x1 (-186) 2 = true := by decide
private theorem cert_c0ChkBr : checkBranchAt 0 0x87c 1 .x10 .x0 22 2 = true := by decide
private theorem cert_c0ChkMid : decodeMegaBlock 0 0x87e 4 = some c0ChkMidOps := by decide
private theorem cert_c0ChkJLt : checkJalAt 0 0x88a .x1 (-154) 2 = true := by decide
private theorem cert_c0ChkRetL : decodeMegaBlock 0 0x88c 1 = some c0ChkRetOps := by decide
private theorem cert_c0ChkRet1 : checkJalrAt 0 0x890 .x1 = true := by decide
private theorem cert_c0ChkZero : decodeMegaBlock 0 0x892 2 = some c0ChkZeroOps := by decide
private theorem cert_c0ChkRet2 : checkJalrAt 0 0x898 .x1 = true := by decide

theorem c0_chk_1_lt_n_exec (c0 : CSt) (im0 : Imem) (ptr ra : W32) (ws : L32)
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
      imemAgreeOutside im0 im1 ((c0Slot 7).toNat / 4) ((c0Sp + 292#32).toNat / 4) ∧
      getSReg c1 .x10 = (if 1 ≤ words32Nat ws ∧ words32Nat ws < n256 then 1#32 else 0#32) ∧
      getSReg c1 .x2 = c0Sp ∧ getSReg c1 .x9 = getSReg c0 .x9 := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have h288S : isMegaStackWordAddr 0 (c0Sp + 288#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  let imP := im0.writeWord ((c0Sp + 288#32).extractLsb' 2 10) ra
  obtain ⟨cP, trP, hcmP, hblkP, hpcP, hntP, hnpP, h2P, h7P, h10P, h9P⟩ :=
    run_blk (P := fun s => getSReg s .x2 = c0Sp ∧ getSReg s .x7 = ptr ∧ getSReg s .x10 = ptr ∧
        getSReg s .x9 = getSReg c0 .x9)
      (imF := imP) (pc' := 0x87a#32) cert_c0ChkPre hpc hnt hnp hld
      (pre_sw hsp (i64w 288 288#32) h288S fun _ => ⟨trivial, trivial⟩) (by decide) (by
        dsimp only [c0ChkPreOps]
        apply ev_sw hsp (i64w 288 288#32) hra
        apply ev_add (gr_x0 _) (by sreg) (BitVec.zero_add _)
        apply ev_done
        exact ⟨by sreg, by sreg, by sreg, by sreg⟩)
  have hldP : MegaImemLoaded 0 imP := megaImemLoaded_writeWord_stack hld h288S
  have hagP : imemAgreeOutside im0 imP 1016 1017 :=
    imemAgreeOutside_writeWord_addr (a := c0Sp + 288#32) (by decide) (by decide) (by decide)
  have hjZ := coreIoExec_jal_tgt 0 0x87a .x1 (-186) 2 0x7c0#32 0x87c#32 cert_c0ChkJZ
    (by decide) (by decide) (by decide) cP imP hpcP hntP hnpP hldP
  let cJZ := { setSReg cP .x1 0x87c#32 with pc := 0x7c0#32 }
  have hpRdP : readWords imP ptr 8 = ws := by
    rw [← hpRd]
    exact readWords_eq_of_agreeOutside hagP hpHi hp4
      (by rcases hpDisjRa with h1 | h2
          · exact Or.inl (by simp only [c0Sp, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; lia)
          · exact Or.inr (by simp only [c0Sp, BitVec.toNat_add, BitVec.toNat_ofNat] at h2; lia))
  obtain ⟨trZ, cZ, hcmZ, hexZ, hpcZ, hntZ, hnpZ, h10Z, hfrZ⟩ :=
    c0_is_zero8_exec cJZ imP ptr 0x87c#32 ws hwsL hp4 hpHi hpRdP rfl
      (by simp only [cJZ, setSReg_trapped, hntP]) (by simp only [cJZ, setSReg_pendingWb, hnpP]) hldP
      (by dsimp only [cJZ]; rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h10P])
      (by dsimp only [cJZ]; rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  have h2Z : getSReg cZ .x2 = c0Sp :=
    (hfrZ .x2 (by decide) (by decide) (by decide) (by decide)).trans
      (by dsimp only [cJZ]; rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h2P])
  have h7Z : getSReg cZ .x7 = ptr :=
    (hfrZ .x7 (by decide) (by decide) (by decide) (by decide)).trans
      (by dsimp only [cJZ]; rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h7P])
  have h9Z : getSReg cZ .x9 = getSReg c0 .x9 :=
    (hfrZ .x9 (by decide) (by decide) (by decide) (by decide)).trans
      (by dsimp only [cJZ]; rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h9P])
  have hbr := coreIoExec_branch_tgt 0 0x87c 1 .x10 .x0 22 2 0x892#32 0x87e#32 cert_c0ChkBr
    (by decide) (by decide) (by decide) cZ imP hpcZ hntZ hnpZ hldP
  have hpreZ := ct (ct hblkP hjZ) hexZ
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
      run_blk (P := fun s => getSReg s .x1 = ra ∧ getSReg s .x10 = 0#32 ∧ getSReg s .x2 = c0Sp ∧
          getSReg s .x9 = getSReg c0 .x9)
        (imF := imP) (pc' := 0x898#32) cert_c0ChkZero (c0 := cZ0) rfl hntZ hnpZ hldP
        (pre_imm_skip fun _ => pre_lw (by sreg) (i64w 288 288#32) (isMegaStackWordAddr_local h288S)
          fun _ => trivial)
        (by decide) (by
          dsimp only [c0ChkZeroOps]
          apply ev_addi (v := 0#32) (gr_x0 _) (by decide)
          apply ev_lw (by sreg) (i64w 288 288#32) hraP
          apply ev_done
          exact ⟨by sreg, by sreg, by sreg, by sreg⟩)
    have hret := coreIoExec_jalr 0 0x898 .x1 cert_c0ChkRet2 cE imP hpcE hntE hnpE hldP
      (by rw [h1E]; exact hraEv)
    refine ⟨_, { cE with pc := getSReg cE .x1 }, imP,
      by
        simp only [commProj_append, hcmP, hcmZ, hcmE]
        rfl,
      ct (ct (ct hpreZ hbr') hblkE) hret, h1E, hntE, hnpE, hldP,
      imemAgreeOutside_mono hagP (by decide) (by decide),
      by rw [getSReg_with_pc, h10E, ite_eq_right (by lia)],
      (getSReg_with_pc ..).trans h2E, (getSReg_with_pc ..).trans h9E⟩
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
      run_blk (P := fun s => getSReg s .x2 = c0Sp ∧ getSReg s .x10 = ptr ∧
          getSReg s .x11 = 0x0dd8#32 ∧ getSReg s .x9 = getSReg c0 .x9)
        (imF := imP) (pc' := 0x88a#32) cert_c0ChkMid (c0 := cM0) rfl hntZ hnpZ hldP
        ⟨trivial, trivial, trivial, trivial, trivial⟩ (by decide) (by
          dsimp only [c0ChkMidOps]
          apply ev_add (gr_x0 _) h7M0 (BitVec.zero_add _)
          apply ev_nop
          apply ev_auipc (pcW := 0x882#32) (v := 0x882#32)
            (by rw [pc_stepPc, pc_stepC]; rfl) (by decide)
          apply ev_addi (v := 0x0dd8#32) (by sreg) (by decide)
          apply ev_done
          exact ⟨by sreg, by sreg, by sreg, by sreg⟩)
    have hjLt := coreIoExec_jal_tgt 0 0x88a .x1 (-154) 2 0x7f0#32 0x88c#32 cert_c0ChkJLt
      (by decide) (by decide) (by decide) cM imP hpcM hntM hnpM hldP
    let cJL := { setSReg cM .x1 0x88c#32 with pc := 0x7f0#32 }
    obtain ⟨trLt, cLt, im1, hcmLt, hexLt, hpcLt, hntLt, hnpLt, hld1, hagLt, h10Lt, hfrLt⟩ :=
      c0_lt8_exec cJL imP ptr 0x0dd8#32 0x88c#32 ws constNWords hwsL (by decide)
        hp4 hpHi hpRdP (by decide) (by decide) (c0_rodata_const_N hldP) hpDisj7
        (Or.inr (Or.inr (by decide))) rfl (by simp only [cJL, setSReg_trapped, hntM])
        (by simp only [cJL, setSReg_pendingWb, hnpM]) hldP
        (by dsimp only [cJL]; rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h2M])
        (by dsimp only [cJL]; rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h10M])
        (by dsimp only [cJL]; rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h11M])
        (by dsimp only [cJL]; rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
    have h2Lt : getSReg cLt .x2 = c0Sp :=
      (hfrLt .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans (by dsimp only [cJL]; rw [getSReg_with_pc, getSReg_setSReg_ne _ (by
          decide), h2M])
    have h9Lt : getSReg cLt .x9 = getSReg c0 .x9 :=
      (hfrLt .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans (by dsimp only [cJL]; rw [getSReg_with_pc, getSReg_setSReg_ne _ (by
          decide), h9M])
    have hra1 : im1.readWord ((c0Sp + 288#32).extractLsb' 2 10) = ra := by
      rw [hagLt _ (Or.inr (by decide))]
      exact WordMem.readWord_writeWord_same ..
    rw [words32Nat_constN] at h10Lt
    have h10' : getSReg cLt .x10 =
        (if 1 ≤ words32Nat ws ∧ words32Nat ws < n256 then 1#32 else 0#32) := by
      rw [h10Lt]
      by_cases hlt : words32Nat ws < n256
      · rw [ite_eq_left hlt, ite_eq_left ⟨by lia, hlt⟩]
      · rw [ite_eq_right hlt, ite_eq_right (fun h => hlt h.2)]
    obtain ⟨cE, trE, hcmE, hblkE, hpcE, hntE, hnpE, h1E, h10E, h2E, h9E⟩ :=
      run_blk (P := fun s => getSReg s .x1 = ra ∧
          getSReg s .x10 = (if 1 ≤ words32Nat ws ∧ words32Nat ws < n256 then 1#32 else 0#32) ∧
          getSReg s .x2 = c0Sp ∧ getSReg s .x9 = getSReg c0 .x9)
        (imF := im1) (pc' := 0x890#32) cert_c0ChkRetL hpcLt hntLt hnpLt hld1
        (pre_lw h2Lt (i64w 288 288#32) (isMegaStackWordAddr_local h288S) fun _ => trivial)
        (by decide) (by
          dsimp only [c0ChkRetOps]
          apply ev_lw h2Lt (i64w 288 288#32) hra1
          apply ev_done
          exact ⟨by sreg, (gr_ne' _ rfl _ _).trans h10', by sreg, by sreg⟩)
    have hret := coreIoExec_jalr 0 0x890 .x1 cert_c0ChkRet1 cE im1 hpcE hntE hnpE hld1
      (by rw [h1E]; exact hraEv)
    refine ⟨_, { cE with pc := getSReg cE .x1 }, im1,
      by
        simp only [commProj_append, hcmP, hcmZ, hcmM, hcmLt, hcmE]
        rfl,
      ct (ct (ct (ct (ct (ct hpreZ hbr') hblkM) hjLt) hexLt) hblkE) hret, h1E, hntE, hnpE, hld1,
      imemAgreeOutside_trans (imemAgreeOutside_mono hagP (by decide) (by decide))
        (imemAgreeOutside_mono hagLt (Nat.le_refl _) (by decide)),
      (getSReg_with_pc ..).trans h10E, (getSReg_with_pc ..).trans h2E,
      (getSReg_with_pc ..).trans h9E⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
