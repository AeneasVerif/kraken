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
  omega

theorem c0Sp_add_slot {k : Nat} (hk : k ≤ 8) : c0Sp + w32 (32 * k) = c0Slot k := by
  apply BitVec.eq_of_toNat_eq
  rw [c0Slot_toNat hk, BitVec.toNat_add]
  simp only [c0Sp, BitVec.toNat_ofNat]
  omega

theorem c0Slot_agree_ne {im0 im1 : Imem} {d k : Nat} (hd : d ≤ 8) (hk : k ≤ 8) (hne : k ≠ d)
    (hag : imemAgreeOutside im0 im1 ((c0Slot d).toNat / 4) ((c0Slot d).toNat / 4 + 8)) :
    readWords im1 (c0Slot k) 8 = readWords im0 (c0Slot k) 8 := by
  have hdN := c0Slot_toNat hd
  have hkN := c0Slot_toNat hk
  exact readWords_eq_of_agreeOutside hag (by omega) (by omega) (by omega)

private theorem c0_getSReg_x0 (c : CSt) : getSReg c .x0 = 0#32 := rfl

private theorem c0_w32_add_neg1 (m : Nat) :
    w32 (m + 1) + (-1 : Int64).toBitVec.setWidth 32 = w32 m := by
  have h : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  rw [h]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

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
    by rw [commProj_append, commProj_cons_ite, commProj_copyWLoopTr]; rfl, hex, hrest⟩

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

/-! ## 2. `c0_is_zero8` (`0x7c0`) & `c0_eq8` (`0x7d4`) -/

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
      have hw0 : w = 0#32 := BitVec.eq_of_toNat_eq (by simp; omega)
      exact ⟨⟨rfl, hw0⟩, by omega⟩

private theorem foldl_xor_or_zero_iff (acc : W32) (xs ys : L32) (hlen : xs.length = ys.length) :
    (xs.zip ys).foldl (fun a p => a ||| (p.1 ^^^ p.2)) acc = 0#32 ↔ acc = 0#32 ∧ xs = ys := by
  induction xs generalizing acc ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons _ _ => simp at hlen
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
      ∀ reg, reg ≠ .x10 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 →
        getSReg c1 reg = getSReg c0 reg := by
  induction k generalizing c0 ptr acc ws with
  | zero => omega
  | succ m ih =>
    rcases ws with _ | ⟨w, tl⟩
    · simp at hwsL
    have hw10 : isWritableSReg .x10 = true := by decide
    have hw12 : isWritableSReg .x12 = true := by decide
    have hw13 : isWritableSReg .x13 = true := by decide
    have hw14 : isWritableSReg .x14 = true := by decide
    have hloc : isLocalWordAddr ptr := ⟨by omega, hptr4⟩
    have hsp := readWords_cons im0 ptr m (by omega)
    rw [hrd] at hsp
    injection hsp with hwEq htlRd
    have hpre : MegaBlockPre 0 c0IsZBodyOps c0 im0 [] := by
      simp only [c0IsZBodyOps, MegaBlockPre, MegaMiniPre, h10, i64w (0 : Int64) 0#32,
        BitVec.add_zero]
      exact ⟨hloc, trivial, trivial, trivial, trivial⟩
    let rB := evalMegaBlock c0IsZBodyOps c0 im0 []
    have hblk := coreIoExec_of_megaBlock 0 4 0x7c4 c0IsZBodyOps cert_c0IsZBody
      c0 im0 [] hpc hnt hnp hld hpre
    dsimp only at hblk
    have hpcB : rB.1.pc = 0x7cc#32 := by rw [evalMegaBlock_pc, hpc]; decide
    have hntB : rB.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
    have hnpB : rB.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
    have h10B : getSReg rB.1 .x10 = ptr + 4#32 := by
      simp only [rB, c0IsZBodyOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw13,
        getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, h10, i64w (4 : Int64) 4#32]
    have h12B : getSReg rB.1 .x12 = w32 m := by
      simp only [rB, c0IsZBodyOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw13,
        getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, h12, c0_w32_add_neg1]
    have h13B : getSReg rB.1 .x13 = acc ||| w := by
      simp only [rB, c0IsZBodyOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw13,
        getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, h10, h13,
        i64w (0 : Int64) 0#32, BitVec.add_zero, hwEq]
    have hfrB : ∀ reg, reg ≠ .x10 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 →
        getSReg rB.1 reg = getSReg c0 reg := fun reg h1 h2 h3 h4 => by
      simp only [rB, c0IsZBodyOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw13,
        getSReg_setSReg_ite _ hw14, h1, h2, h3, h4, ↓reduceIte]
    have hbr := coreIoExec_branch_tgt 0 0x7cc 1 .x12 .x0 (-8) 2 0x7c4#32 0x7ce#32
      cert_c0IsZBr (by decide) (by decide) (by decide) rB.1 im0 hpcB hntB hnpB hld
    cases m with
    | zero =>
      cases tl with
      | cons _ _ => simp at hwsL
      | nil =>
        have hc0 : branchCond 1 (getSReg rB.1 .x12) (getSReg rB.1 .x0) = false := by
          rw [h12B, c0_getSReg_x0]; rfl
        have hbr' : CoreIoExec 0 [(0x7cc#32, .pure)] (fun c im => c = rB.1 ∧ im = im0)
            (fun c im => c = { rB.1 with pc := 0x7ce#32 } ∧ im = im0 ∧
              c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded 0 im) := by
          simpa [hc0] using hbr
        refine ⟨_, { rB.1 with pc := 0x7ce#32 }, ?_,
          hblk.trans (hbr'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
          rfl, hntB, hnpB, by rw [getSReg_with_pc, h13B]; rfl,
          fun reg h1 h2 h3 h4 => (getSReg_with_pc ..).trans (hfrB reg h1 h2 h3 h4)⟩
        rw [commProj_append, show commProj (evalMegaBlock c0IsZBodyOps c0 im0 []).2.2.2 =
          [] from rfl]
        rfl
    | succ m' =>
      have hc1 : branchCond 1 (getSReg rB.1 .x12) (getSReg rB.1 .x0) = true := by
        rw [h12B, c0_getSReg_x0]
        have hne : w32 (m' + 1) ≠ 0#32 := by
          intro heq
          have := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat] at this
          omega
        simpa [branchCond] using hne
      let cN := { rB.1 with pc := 0x7c4#32 }
      have hbr' : CoreIoExec 0 [(0x7cc#32, .pure)] (fun c im => c = rB.1 ∧ im = im0)
          (fun c im => c = cN ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 0 im) := by simpa [hc1, cN] using hbr
      have hp4N : (ptr + 4#32).toNat = ptr.toNat + 4 := w32_add_nat_eq ptr 4 (by omega)
      obtain ⟨trT, cEnd, hcmT, hexT, hpcE, hntE, hnpE, h13E, hfrE⟩ :=
        ih (by omega) (by omega) cN (ptr + 4#32) (acc ||| w) tl (by simpa using hwsL)
          (by omega) (by omega) htlRd.symm rfl hntB hnpB
          (by rw [getSReg_with_pc]; exact h10B) (by rw [getSReg_with_pc]; exact h12B)
          (by rw [getSReg_with_pc]; exact h13B)
      refine ⟨_, cEnd, ?_,
        (hblk.trans (hbr'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
          (hexT.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
        hpcE, hntE, hnpE, h13E, fun reg h1 h2 h3 h4 =>
          (hfrE reg h1 h2 h3 h4).trans ((getSReg_with_pc ..).trans (hfrB reg h1 h2 h3 h4))⟩
      rw [commProj_append, commProj_append,
        show commProj (evalMegaBlock c0IsZBodyOps c0 im0 []).2.2.2 = [] from rfl, hcmT]
      rfl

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
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  let rI := evalMegaBlock c0IsZInitOps c0 im0 []
  have hblkI := coreIoExec_of_megaBlock 0 2 0x7c0 c0IsZInitOps cert_c0IsZInit c0 im0 []
    hpc hnt hnp hld (by simp only [c0IsZInitOps, MegaBlockPre, MegaMiniPre, and_self])
  dsimp only at hblkI
  have hpcI : rI.1.pc = 0x7c4#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntI : rI.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpI : rI.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have h10I : getSReg rI.1 .x10 = ptr := by
    simp only [rI, c0IsZInitOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, h10]
  have h12I : getSReg rI.1 .x12 = w32 8 := by
    simp only [rI, c0IsZInitOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw12, ↓reduceIte, c0_getSReg_x0]
    decide
  have h13I : getSReg rI.1 .x13 = 0#32 := by
    simp only [rI, c0IsZInitOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
      c0_getSReg_x0]
    decide
  have hfrI : ∀ reg, reg ≠ .x12 → reg ≠ .x13 → getSReg rI.1 reg = getSReg c0 reg :=
    fun reg h1 h2 => by
      simp only [rI, c0IsZInitOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw13, h1, h2, ↓reduceIte]
  obtain ⟨trL, cL, hcmL, hexL, hpcL, hntL, hnpL, h13L, hfrL⟩ :=
    c0_is_zero_loop_exec 8 (by decide) (by decide) rI.1 im0 ptr 0#32 ws hwsL hptr4 hptrHi hrd
      hpcI hntI hnpI hld h10I h12I h13I
  let rE := evalMegaBlock c0IsZEpiOps cL im0 []
  have hblkE := coreIoExec_of_megaBlock 0 1 0x7ce c0IsZEpiOps cert_c0IsZEpi cL im0 []
    hpcL hntL hnpL hld (by simp only [c0IsZEpiOps, MegaBlockPre, MegaMiniPre, and_self])
  dsimp only at hblkE
  have hpcE : rE.1.pc = 0x7d2#32 := by rw [evalMegaBlock_pc, hpcL]; decide
  have hntE : rE.1.trapped = false := (evalMegaBlock_trapped ..).trans hntL
  have hnpE : rE.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpL
  have h1E : getSReg rE.1 .x1 = ra := by
    simp only [rE, c0IsZEpiOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte]
    rw [hfrL .x1 (by decide) (by decide) (by decide) (by decide), hfrI .x1 (by decide) (by decide),
      hra]
  have h10E : getSReg rE.1 .x10 = (if words32Nat ws = 0 then 1#32 else 0#32) := by
    have hult : ∀ x : W32, x.ult 1#32 = decide (x = 0#32) := fun x => by
      simp only [BitVec.ult, show (1#32 : W32).toNat = 1 from rfl]
      by_cases h0 : x = 0#32
      · subst h0; decide
      · have hne : x.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
        simp [h0, show ¬ (x.toNat < 1) by omega]
    simp only [rE, c0IsZEpiOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_same _ hw10, i64w (1 : Int64) 1#32, h13L, hult]
    by_cases hz : words32Nat ws = 0
    · have hfz : ws.foldl (· ||| ·) 0#32 = 0#32 := (foldl_or_zero_iff 0#32 ws).2 ⟨rfl, hz⟩
      simp [hz, hfz]
    · have hfnz : ws.foldl (· ||| ·) 0#32 ≠ 0#32 :=
        fun h => hz ((foldl_or_zero_iff 0#32 ws).1 h).2
      simp [hz, hfnz]
  have hret := coreIoExec_jalr 0 0x7d2 .x1 cert_c0IsZRet rE.1 im0 hpcE hntE hnpE hld
    (by rw [h1E]; exact hraEv)
  have hrun := ((hblkI.trans (hexL.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hblkE.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hret.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
  refine ⟨_, { rE.1 with pc := getSReg rE.1 .x1 }, ?_, hrun, h1E, hntE, hnpE,
    by rw [getSReg_with_pc]; exact h10E, fun reg h1 h2 h3 h4 => ?_⟩
  · simp only [commProj_append,
      show commProj (evalMegaBlock c0IsZInitOps c0 im0 []).2.2.2 = [] from rfl, hcmL,
      show commProj (evalMegaBlock c0IsZEpiOps cL im0 []).2.2.2 = [] from rfl,
      show commProj [(0x7d2#32, .pure)] = [] from rfl, List.nil_append]
  · rw [getSReg_with_pc]
    have : getSReg rE.1 reg = getSReg cL reg := by
      simp only [rE, c0IsZEpiOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw10, h1, ↓reduceIte]
    rw [this, hfrL reg h1 h2 h3 h4, hfrI reg h2 h3]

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
      ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
        getSReg c1 reg = getSReg c0 reg := by
  induction k generalizing c0 pA pB acc xs ys with
  | zero => omega
  | succ m ih =>
    rcases xs with _ | ⟨x, xt⟩
    · simp at hxsL
    rcases ys with _ | ⟨y, yt⟩
    · simp at hysL
    have hw10 : isWritableSReg .x10 = true := by decide
    have hw11 : isWritableSReg .x11 = true := by decide
    have hw12 : isWritableSReg .x12 = true := by decide
    have hw13 : isWritableSReg .x13 = true := by decide
    have hw14 : isWritableSReg .x14 = true := by decide
    have hw15 : isWritableSReg .x15 = true := by decide
    have hspA := readWords_cons im0 pA m (by omega)
    rw [haRd] at hspA
    injection hspA with hxEq hxtRd
    have hspB := readWords_cons im0 pB m (by omega)
    rw [hbRd] at hspB
    injection hspB with hyEq hytRd
    have hpre : MegaBlockPre 0 c0EqBodyOps c0 im0 [] := by
      simp only [c0EqBodyOps, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, h10, h11,
        i64w (0 : Int64) 0#32, BitVec.add_zero]
      exact ⟨⟨by omega, ha4⟩, ⟨by omega, hb4⟩, trivial, trivial, trivial, trivial, trivial, trivial⟩
    let rB := evalMegaBlock c0EqBodyOps c0 im0 []
    have hblk := coreIoExec_of_megaBlock 0 7 0x7d8 c0EqBodyOps cert_c0EqBody
      c0 im0 [] hpc hnt hnp hld hpre
    dsimp only at hblk
    have hpcB : rB.1.pc = 0x7e6#32 := by rw [evalMegaBlock_pc, hpc]; decide
    have hntB : rB.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
    have hnpB : rB.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
    have h10B : getSReg rB.1 .x10 = pA + 4#32 := by
      simp only [rB, c0EqBodyOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
        getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15,
        reduceCtorEq, ↓reduceIte, h10, i64w (4 : Int64) 4#32]
    have h11B : getSReg rB.1 .x11 = pB + 4#32 := by
      simp only [rB, c0EqBodyOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
        getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15,
        reduceCtorEq, ↓reduceIte, h11, i64w (4 : Int64) 4#32]
    have h12B : getSReg rB.1 .x12 = w32 m := by
      simp only [rB, c0EqBodyOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
        getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15,
        reduceCtorEq, ↓reduceIte, h12, c0_w32_add_neg1]
    have h13B : getSReg rB.1 .x13 = acc ||| (x ^^^ y) := by
      simp only [rB, c0EqBodyOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
        getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15,
        reduceCtorEq, ↓reduceIte, h10, h11, h13, i64w (0 : Int64) 0#32, BitVec.add_zero,
        hxEq, hyEq]
    have hfrB : ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 →
        reg ≠ .x15 → getSReg rB.1 reg = getSReg c0 reg := fun reg h1 h2 h3 h4 h5 h6 => by
      simp only [rB, c0EqBodyOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
        getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15,
        h1, h2, h3, h4, h5, h6, ↓reduceIte]
    have hbr := coreIoExec_branch_tgt 0 0x7e6 1 .x12 .x0 (-14) 2 0x7d8#32 0x7e8#32
      cert_c0EqBr (by decide) (by decide) (by decide) rB.1 im0 hpcB hntB hnpB hld
    cases m with
    | zero =>
      cases xt with
      | cons _ _ => simp at hxsL
      | nil =>
        cases yt with
        | cons _ _ => simp at hysL
        | nil =>
          have hc0 : branchCond 1 (getSReg rB.1 .x12) (getSReg rB.1 .x0) = false := by
            rw [h12B, c0_getSReg_x0]; rfl
          have hbr' : CoreIoExec 0 [(0x7e6#32, .pure)] (fun c im => c = rB.1 ∧ im = im0)
              (fun c im => c = { rB.1 with pc := 0x7e8#32 } ∧ im = im0 ∧
                c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded 0 im) := by
            simpa [hc0] using hbr
          refine ⟨_, { rB.1 with pc := 0x7e8#32 }, ?_,
            hblk.trans (hbr'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
            rfl, hntB, hnpB, by rw [getSReg_with_pc, h13B]; rfl,
            fun reg h1 h2 h3 h4 h5 h6 => (getSReg_with_pc ..).trans (hfrB reg h1 h2 h3 h4 h5 h6)⟩
          rw [commProj_append,
            show commProj (evalMegaBlock c0EqBodyOps c0 im0 []).2.2.2 = [] from rfl]
          rfl
    | succ m' =>
      have hc1 : branchCond 1 (getSReg rB.1 .x12) (getSReg rB.1 .x0) = true := by
        rw [h12B, c0_getSReg_x0]
        have hne : w32 (m' + 1) ≠ 0#32 := by
          intro heq
          have := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat] at this
          omega
        simpa [branchCond] using hne
      let cN := { rB.1 with pc := 0x7d8#32 }
      have hbr' : CoreIoExec 0 [(0x7e6#32, .pure)] (fun c im => c = rB.1 ∧ im = im0)
          (fun c im => c = cN ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 0 im) := by simpa [hc1, cN] using hbr
      have ha4N : (pA + 4#32).toNat = pA.toNat + 4 := w32_add_nat_eq pA 4 (by omega)
      have hb4N : (pB + 4#32).toNat = pB.toNat + 4 := w32_add_nat_eq pB 4 (by omega)
      obtain ⟨trT, cEnd, hcmT, hexT, hpcE, hntE, hnpE, h13E, hfrE⟩ :=
        ih (by omega) (by omega) cN (pA + 4#32) (pB + 4#32) (acc ||| (x ^^^ y)) xt yt
          (by simpa using hxsL) (by simpa using hysL)
          (by omega) (by omega) hxtRd.symm (by omega) (by omega) hytRd.symm
          rfl hntB hnpB (by rw [getSReg_with_pc]; exact h10B) (by rw [getSReg_with_pc]; exact h11B)
          (by rw [getSReg_with_pc]; exact h12B) (by rw [getSReg_with_pc]; exact h13B)
      refine ⟨_, cEnd, ?_,
        (hblk.trans (hbr'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
          (hexT.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
        hpcE, hntE, hnpE, h13E, fun reg h1 h2 h3 h4 h5 h6 =>
          (hfrE reg h1 h2 h3 h4 h5 h6).trans
            ((getSReg_with_pc ..).trans (hfrB reg h1 h2 h3 h4 h5 h6))⟩
      rw [commProj_append, commProj_append,
        show commProj (evalMegaBlock c0EqBodyOps c0 im0 []).2.2.2 = [] from rfl, hcmT]
      rfl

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
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  let rI := evalMegaBlock c0EqInitOps c0 im0 []
  have hblkI := coreIoExec_of_megaBlock 0 2 0x7d4 c0EqInitOps cert_c0EqInit c0 im0 []
    hpc hnt hnp hld (by simp only [c0EqInitOps, MegaBlockPre, MegaMiniPre, and_self])
  dsimp only at hblkI
  have hpcI : rI.1.pc = 0x7d8#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntI : rI.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpI : rI.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have h10I : getSReg rI.1 .x10 = pA := by
    simp only [rI, c0EqInitOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, h10]
  have h11I : getSReg rI.1 .x11 = pB := by
    simp only [rI, c0EqInitOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, h11]
  have h12I : getSReg rI.1 .x12 = w32 8 := by
    simp only [rI, c0EqInitOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw12, ↓reduceIte, c0_getSReg_x0]
    decide
  have h13I : getSReg rI.1 .x13 = 0#32 := by
    simp only [rI, c0EqInitOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
      c0_getSReg_x0]
    decide
  have hfrI : ∀ reg, reg ≠ .x12 → reg ≠ .x13 → getSReg rI.1 reg = getSReg c0 reg :=
    fun reg h1 h2 => by
      simp only [rI, c0EqInitOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw13, h1, h2, ↓reduceIte]
  obtain ⟨trL, cL, hcmL, hexL, hpcL, hntL, hnpL, h13L, hfrL⟩ :=
    c0_eq_loop_exec 8 (by decide) (by decide) rI.1 im0 pA pB 0#32 xs ys hxsL hysL
      ha4 haHi haRd hb4 hbHi hbRd hpcI hntI hnpI hld h10I h11I h12I h13I
  let rE := evalMegaBlock c0EqEpiOps cL im0 []
  have hblkE := coreIoExec_of_megaBlock 0 1 0x7e8 c0EqEpiOps cert_c0EqEpi cL im0 []
    hpcL hntL hnpL hld (by simp only [c0EqEpiOps, MegaBlockPre, MegaMiniPre, and_self])
  dsimp only at hblkE
  have hpcE : rE.1.pc = 0x7ec#32 := by rw [evalMegaBlock_pc, hpcL]; decide
  have hntE : rE.1.trapped = false := (evalMegaBlock_trapped ..).trans hntL
  have hnpE : rE.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpL
  have h1E : getSReg rE.1 .x1 = ra := by
    simp only [rE, c0EqEpiOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte]
    rw [hfrL .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hfrI .x1 (by decide) (by decide), hra]
  have h10E : getSReg rE.1 .x10 = (if xs = ys then 1#32 else 0#32) := by
    have hult : ∀ x : W32, x.ult 1#32 = decide (x = 0#32) := fun x => by
      simp only [BitVec.ult, show (1#32 : W32).toNat = 1 from rfl]
      by_cases h0 : x = 0#32
      · subst h0; decide
      · have hne : x.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
        simp [h0, show ¬ (x.toNat < 1) by omega]
    simp only [rE, c0EqEpiOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_same _ hw10, i64w (1 : Int64) 1#32, h13L, hult]
    have hiff := foldl_xor_or_zero_iff 0#32 xs ys (by omega)
    by_cases heq : xs = ys
    · have hfz : (xs.zip ys).foldl (fun a p => a ||| (p.1 ^^^ p.2)) 0#32 = 0#32 :=
        hiff.2 ⟨rfl, heq⟩
      rw [hfz, ite_eq_left heq]; rfl
    · have hfnz : (xs.zip ys).foldl (fun a p => a ||| (p.1 ^^^ p.2)) 0#32 ≠ 0#32 :=
        fun h => heq (hiff.1 h).2
      rw [ite_eq_right heq, decide_eq_false hfnz]; rfl
  have hret := coreIoExec_jalr 0 0x7ec .x1 cert_c0EqRet rE.1 im0 hpcE hntE hnpE hld
    (by rw [h1E]; exact hraEv)
  have hrun := ((hblkI.trans (hexL.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hblkE.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hret.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
  refine ⟨_, { rE.1 with pc := getSReg rE.1 .x1 }, ?_, hrun, h1E, hntE, hnpE,
    by rw [getSReg_with_pc]; exact h10E, fun reg h1 h2 h3 h4 h5 h6 => ?_⟩
  · simp only [commProj_append,
      show commProj (evalMegaBlock c0EqInitOps c0 im0 []).2.2.2 = [] from rfl, hcmL,
      show commProj (evalMegaBlock c0EqEpiOps cL im0 []).2.2.2 = [] from rfl,
      show commProj [(0x7ec#32, .pure)] = [] from rfl, List.nil_append]
  · rw [getSReg_with_pc]
    have : getSReg rE.1 reg = getSReg cL reg := by
      simp only [rE, c0EqEpiOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw10, h1, ↓reduceIte]
    rw [this, hfrL reg h1 h2 h3 h4 h5 h6, hfrI reg h3 h4]

/-! ## 3. `c0_add8` (`0x7f8`), `c0_sub8` (`0x820`), `c0_lt8` (`0x7f0`) -/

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
  have ha := a.isLt
  have hb := b.isLt
  have hcN : c.toNat ≤ 1 := by rcases hc with rfl | rfl <;> decide
  cases hb1 : (b + c).ult c <;> cases hb2 : (a + (b + c)).ult (b + c)
  · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero] at h1 h2 ⊢
    exact ⟨Or.inl trivial, by simp only [show (0#32 : W32).toNat = 0 from rfl]; omega⟩
  · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero] at h1 h2 ⊢
    exact ⟨Or.inr trivial, by simp only [show (1#32 : W32).toNat = 1 from rfl]; omega⟩
  · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, BitVec.zero_add] at h1 h2 ⊢
    exact ⟨Or.inr trivial, by simp only [show (1#32 : W32).toNat = 1 from rfl]; omega⟩
  · simp only [hb1, hb2, ↓reduceIte] at h1 h2
    omega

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
  have ha := a.isLt
  have hb := b.isLt
  have hcN : c.toNat ≤ 1 := by rcases hc with rfl | rfl <;> decide
  cases hu1 : a.ult c <;> cases hu2 : (a - c).ult b
  · simp only [hu1, hu2, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero] at h1 h2 ⊢
    exact ⟨Or.inl trivial, by simp only [show (0#32 : W32).toNat = 0 from rfl]; omega⟩
  · simp only [hu1, hu2, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero] at h1 h2 ⊢
    exact ⟨Or.inr trivial, by simp only [show (1#32 : W32).toNat = 1 from rfl]; omega⟩
  · simp only [hu1, hu2, Bool.false_eq_true, ↓reduceIte, BitVec.zero_add] at h1 h2 ⊢
    exact ⟨Or.inr trivial, by simp only [show (1#32 : W32).toNat = 1 from rfl]; omega⟩
  · simp only [hu1, hu2, ↓reduceIte] at h1 h2
    omega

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
      ∀ reg, reg ≠ .x5 → reg ≠ .x8 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 →
        reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → getSReg c1 reg = getSReg c0 reg := by
  induction k generalizing c0 im0 pD pA pB carry xs ys with
  | zero => omega
  | succ m ih =>
    rcases xs with _ | ⟨x, xt⟩
    · simp at hxsL
    rcases ys with _ | ⟨y, yt⟩
    · simp at hysL
    have hw5 : isWritableSReg .x5 = true := by decide
    have hw8 : isWritableSReg .x8 = true := by decide
    have hw10 : isWritableSReg .x10 = true := by decide
    have hw11 : isWritableSReg .x11 = true := by decide
    have hw12 : isWritableSReg .x12 = true := by decide
    have hw13 : isWritableSReg .x13 = true := by decide
    have hw14 : isWritableSReg .x14 = true := by decide
    have hw15 : isWritableSReg .x15 = true := by decide
    have hstk : isMegaStackWordAddr 0 pD := ⟨hdLo, by omega, hd4⟩
    have hspA := readWords_cons im0 pA m (by omega)
    rw [haRd] at hspA
    injection hspA with hxEq hxtRd
    have hspB := readWords_cons im0 pB m (by omega)
    rw [hbRd] at hspB
    injection hspB with hyEq hytRd
    have hpre : MegaBlockPre 0 c0AddBodyOps c0 im0 [] := by
      simp only [c0AddBodyOps, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw13,
        getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, h10, h11, h12,
        i64w (0 : Int64) 0#32, BitVec.add_zero]
      exact ⟨⟨by omega, ha4⟩, ⟨by omega, hb4⟩, trivial, trivial, trivial, trivial, hstk,
        trivial, trivial, trivial, trivial, trivial, trivial⟩
    let rB := evalMegaBlock c0AddBodyOps c0 im0 []
    have hblk := coreIoExec_of_megaBlock 0 12 0x7fc c0AddBodyOps cert_c0AddBody
      c0 im0 [] hpc hnt hnp hld hpre
    dsimp only at hblk
    let bc := y + carry
    let c1 : W32 := if bc.ult carry then 1#32 else 0#32
    let s := x + bc
    let c2 : W32 := if s.ult bc then 1#32 else 0#32
    let c' := c2 + c1
    let imB := im0.writeWord (pD.extractLsb' 2 10) s
    have himB : rB.2.1 = imB := by
      simp only [rB, c0AddBodyOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw13,
        getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, h10, h11, h12, h5,
        i64w (0 : Int64) 0#32, BitVec.add_zero, hxEq, hyEq, bc, s, imB]
    have hldB : MegaImemLoaded 0 imB := megaImemLoaded_writeWord_stack hld hstk
    have hagB : imemAgreeOutside im0 imB (pD.toNat / 4) (pD.toNat / 4 + 1) :=
      imemAgreeOutside_writeWord_addr (by omega) (by omega) (by omega)
    have hpcB : rB.1.pc = 0x818#32 := by rw [evalMegaBlock_pc, hpc]; decide
    have hntB : rB.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
    have hnpB : rB.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
    have hregB : getSReg rB.1 .x5 = c' ∧ getSReg rB.1 .x10 = pD + 4#32 ∧
        getSReg rB.1 .x11 = pA + 4#32 ∧ getSReg rB.1 .x12 = pB + 4#32 ∧
        getSReg rB.1 .x15 = w32 m := by
      simp only [rB, c0AddBodyOps, evalMegaBlock, execMegaMini, evalMegaImmOp, evalMegaBinOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw8,
        getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
        getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15,
        reduceCtorEq, ↓reduceIte, h10, h11, h12, h5, h15,
        i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32, BitVec.add_zero, hxEq, hyEq,
        c0_w32_add_neg1, bc, c1, s, c2, c', and_self]
    have hfrB : ∀ reg, reg ≠ .x5 → reg ≠ .x8 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 →
        reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → getSReg rB.1 reg = getSReg c0 reg :=
      fun reg h1 h2 h3 h4 h5' h6 h7 h8 => by
        simp only [rB, c0AddBodyOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw10,
          getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw13,
          getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15,
          h1, h2, h3, h4, h5', h6, h7, h8, ↓reduceIte]
    have hbr := coreIoExec_branch_tgt 0 0x818 1 .x15 .x0 (-28) 2 0x7fc#32 0x81a#32
      cert_c0AddBr (by decide) (by decide) (by decide) rB.1 imB hpcB hntB hnpB hldB
    obtain ⟨hc'B, hadc⟩ := bv32_adc_exact x y carry hc
    have hblk' : CoreIoExec 0 (evalMegaBlock c0AddBodyOps c0 im0 []).2.2.2
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = rB.1 ∧ im = imB) :=
      hblk.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himB ▸ h.2.1⟩)
    cases m with
    | zero =>
      cases xt with
      | cons _ _ => simp at hxsL
      | nil =>
        cases yt with
        | cons _ _ => simp at hysL
        | nil =>
          have hc0 : branchCond 1 (getSReg rB.1 .x15) (getSReg rB.1 .x0) = false := by
            rw [hregB.2.2.2.2, c0_getSReg_x0]; rfl
          have hbr' : CoreIoExec 0 [(0x818#32, .pure)] (fun c im => c = rB.1 ∧ im = imB)
              (fun c im => c = { rB.1 with pc := 0x81a#32 } ∧ im = imB ∧
                c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded 0 im) := by
            simpa [hc0] using hbr
          refine ⟨_, { rB.1 with pc := 0x81a#32 }, imB, [s], c', ?_,
            hblk'.trans hbr', rfl, hntB, hnpB, hldB, rfl, ?_, hagB, hc'B,
            by rw [getSReg_with_pc]; exact hregB.1, ?_,
            fun reg h1 h2 h3 h4 h5' h6 h7 h8 =>
              (getSReg_with_pc ..).trans (hfrB reg h1 h2 h3 h4 h5' h6 h7 h8)⟩
          · rw [commProj_append,
              show commProj (evalMegaBlock c0AddBodyOps c0 im0 []).2.2.2 = [] from rfl]
            rfl
          · rw [readWords_cons imB pD 0 (by omega)]
            simp [readWords, imB, WordMem.readWord_writeWord_same]
          · simp only [words32Nat_cons, words32Nat_nil, Nat.mul_zero, Nat.add_zero]
            exact hadc
    | succ m' =>
      have hc1 : branchCond 1 (getSReg rB.1 .x15) (getSReg rB.1 .x0) = true := by
        rw [hregB.2.2.2.2, c0_getSReg_x0]
        have hne : w32 (m' + 1) ≠ 0#32 := by
          intro heq
          have := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat] at this
          omega
        simpa [branchCond] using hne
      let cN := { rB.1 with pc := 0x7fc#32 }
      have hbr' : CoreIoExec 0 [(0x818#32, .pure)] (fun c im => c = rB.1 ∧ im = imB)
          (fun c im => c = cN ∧ im = imB ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 0 im) := by simpa [hc1, cN] using hbr
      have hd4N : (pD + 4#32).toNat = pD.toNat + 4 := w32_add_nat_eq pD 4 (by omega)
      have ha4N : (pA + 4#32).toNat = pA.toNat + 4 := w32_add_nat_eq pA 4 (by omega)
      have hb4N : (pB + 4#32).toNat = pB.toNat + 4 := w32_add_nat_eq pB 4 (by omega)
      have hxtRdB : readWords imB (pA + 4#32) (m' + 1) = xt := by
        rw [hxtRd]
        exact readWords_eq_of_agreeOutside hagB (by omega) (by omega)
          (by rcases haDisj with rfl | h1 | h2
              · exact Or.inr (by omega)
              · exact Or.inr (by omega)
              · exact Or.inl (by omega))
      have hytRdB : readWords imB (pB + 4#32) (m' + 1) = yt := by
        rw [hytRd]
        exact readWords_eq_of_agreeOutside hagB (by omega) (by omega)
          (by rcases hbDisj with rfl | h1 | h2
              · exact Or.inr (by omega)
              · exact Or.inr (by omega)
              · exact Or.inl (by omega))
      have haDisj' : pD + 4#32 = pA + 4#32 ∨ (pD + 4#32).toNat + 4 * (m' + 1) ≤ (pA + 4#32).toNat ∨
          (pA + 4#32).toNat + 4 * (m' + 1) ≤ (pD + 4#32).toNat := by
        rcases haDisj with rfl | h1 | h2
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by omega))
      have hbDisj' : pD + 4#32 = pB + 4#32 ∨ (pD + 4#32).toNat + 4 * (m' + 1) ≤ (pB + 4#32).toNat ∨
          (pB + 4#32).toNat + 4 * (m' + 1) ≤ (pD + 4#32).toNat := by
        rcases hbDisj with rfl | h1 | h2
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by omega))
      obtain ⟨trT, cEnd, imEnd, zsT, cout, hcmT, hexT, hpcE, hntE, hnpE, hldE, hzsTL, hrdT,
          hagT, hcoutB, h5E, hmathT, hfrE⟩ :=
        ih (by omega) (by omega) cN imB (pD + 4#32) (pA + 4#32) (pB + 4#32) c' xt yt
          hc'B (by simpa using hxsL) (by simpa using hysL)
          (by omega) (by omega) (by omega) (by omega) (by omega) hxtRdB
          (by omega) (by omega) hytRdB haDisj' hbDisj' rfl hntB hnpB hldB
          (by rw [getSReg_with_pc]; exact hregB.2.1) (by rw [getSReg_with_pc]; exact hregB.2.2.1)
          (by rw [getSReg_with_pc]; exact hregB.2.2.2.1) (by rw [getSReg_with_pc]; exact hregB.1)
          (by rw [getSReg_with_pc]; exact hregB.2.2.2.2)
      have hagAll : imemAgreeOutside im0 imEnd (pD.toNat / 4) (pD.toNat / 4 + (m' + 2)) :=
        imemAgreeOutside_trans
          (imemAgreeOutside_mono hagB (Nat.le_refl _) (by omega))
          (imemAgreeOutside_mono hagT (by omega) (by omega))
      have hrdAll : readWords imEnd pD (m' + 2) = s :: zsT := by
        rw [readWords_cons imEnd pD (m' + 1) (by omega), hrdT,
          hagT _ (Or.inl (by simp only [BitVec.extractLsb', BitVec.toNat_ofNat,
            Nat.shiftRight_eq_div_pow, hd4N]; omega))]
        simp [imB, WordMem.readWord_writeWord_same]
      refine ⟨_, cEnd, imEnd, s :: zsT, cout, ?_,
        (hblk'.trans hbr').trans (hexT.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
        hpcE, hntE, hnpE, hldE, by simp [hzsTL], hrdAll, hagAll, hcoutB, h5E, ?_,
        fun reg h1 h2 h3 h4 h5' h6 h7 h8 =>
          (hfrE reg h1 h2 h3 h4 h5' h6 h7 h8).trans
            ((getSReg_with_pc ..).trans (hfrB reg h1 h2 h3 h4 h5' h6 h7 h8))⟩
      · rw [commProj_append, commProj_append,
          show commProj (evalMegaBlock c0AddBodyOps c0 im0 []).2.2.2 = [] from rfl, hcmT]
        rfl
      · rw [words32Nat_cons, words32Nat_cons, words32Nat_cons,
          show 32 * (m' + 1 + 1) = 32 + 32 * (m' + 1) by omega, Nat.pow_add]
        have hmul := congrArg (2 ^ 32 * ·) hmathT
        rw [Nat.mul_add (2 ^ 32), Nat.mul_add (2 ^ 32), Nat.mul_add (2 ^ 32)] at hmul
        have hassoc : cout.toNat * (2 ^ 32 * 2 ^ (32 * (m' + 1))) =
            2 ^ 32 * (cout.toNat * 2 ^ (32 * (m' + 1))) := Nat.mul_left_comm ..
        have hcM : 2 ^ 32 * c'.toNat = c'.toNat * 2 ^ 32 := Nat.mul_comm ..
        rw [hassoc, Nat.add_assoc s.toNat, hmul, hcM]
        dsimp only [bc, c1, s, c2, c'] at hadc ⊢
        omega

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
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  let rI := evalMegaBlock c0AddInitOps c0 im0 []
  have hblkI := coreIoExec_of_megaBlock 0 2 0x7f8 c0AddInitOps cert_c0AddInit c0 im0 []
    hpc hnt hnp hld (by simp only [c0AddInitOps, MegaBlockPre, MegaMiniPre, and_self])
  dsimp only at hblkI
  have hpcI : rI.1.pc = 0x7fc#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntI : rI.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpI : rI.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hfrI : ∀ reg, reg ≠ .x5 → reg ≠ .x15 → getSReg rI.1 reg = getSReg c0 reg :=
    fun reg h1 h2 => by
      simp only [rI, c0AddInitOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw15, h1, h2, ↓reduceIte]
  obtain ⟨trL, cL, im1, zs, cout, hcmL, hexL, hpcL, hntL, hnpL, hld1, hzsL, hrd1, hag1,
      hcoutB, h5L, hmathL, hfrL⟩ :=
    c0_add_loop_exec 8 (by decide) (by decide) rI.1 im0 pD pA pB 0#32 xs ys (Or.inl rfl)
      hxsL hysL hdLo hd4 hdHi ha4 haHi haRd hb4 hbHi hbRd haDisj hbDisj hpcI hntI hnpI hld
      (by rw [hfrI .x10 (by decide) (by decide), h10])
      (by rw [hfrI .x11 (by decide) (by decide), h11])
      (by rw [hfrI .x12 (by decide) (by decide), h12])
      (by simp only [rI, c0AddInitOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte,
        c0_getSReg_x0]; decide)
      (by simp only [rI, c0AddInitOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw15, ↓reduceIte, c0_getSReg_x0]; decide)
  let rE := evalMegaBlock c0AddEpiOps cL im1 []
  have hblkE := coreIoExec_of_megaBlock 0 1 0x81a c0AddEpiOps cert_c0AddEpi cL im1 []
    hpcL hntL hnpL hld1 (by simp only [c0AddEpiOps, MegaBlockPre, MegaMiniPre, and_self])
  dsimp only at hblkE
  have hpcE : rE.1.pc = 0x81c#32 := by rw [evalMegaBlock_pc, hpcL]; decide
  have hntE : rE.1.trapped = false := (evalMegaBlock_trapped ..).trans hntL
  have hnpE : rE.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpL
  have h1E : getSReg rE.1 .x1 = ra := by
    simp only [rE, c0AddEpiOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte]
    rw [hfrL .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hfrI .x1 (by decide) (by decide), hra]
  have hzsLt : words32Nat zs < 2 ^ 256 := words32Nat_lt_pow256 hzsL
  simp only [show (0#32 : W32).toNat = 0 from rfl, Nat.add_zero] at hmathL
  have hcoutEq : cout = (if 2 ^ 256 ≤ words32Nat xs + words32Nat ys then 1#32 else 0#32) := by
    rcases hcoutB with rfl | rfl
    · simp only [show (0#32 : W32).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero] at hmathL
      simp [show ¬ (2 ^ 256 ≤ words32Nat xs + words32Nat ys) by omega]
    · simp only [show (1#32 : W32).toNat = 1 from rfl, Nat.one_mul] at hmathL
      simp [show 2 ^ 256 ≤ words32Nat xs + words32Nat ys by omega]
  have hzsEq : zs = natToWords32 8 ((words32Nat xs + words32Nat ys) % 2 ^ 256) := by
    have hmod : (words32Nat xs + words32Nat ys) % 2 ^ 256 = words32Nat zs := by
      rw [← hmathL, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hzsLt]
    rw [hmod, ← hzsL, natToWords32_words32Nat]
  have h10E : getSReg rE.1 .x10 = (if 2 ^ 256 ≤
    words32Nat xs + words32Nat ys then 1#32 else 0#32) := by
    simp only [rE, c0AddEpiOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_same _ hw10, c0_getSReg_x0, BitVec.zero_add, h5L, hcoutEq]
  have hret := coreIoExec_jalr 0 0x81c .x1 cert_c0AddRet rE.1 im1 hpcE hntE hnpE hld1
    (by rw [h1E]; exact hraEv)
  have hrun := ((hblkI.trans (hexL.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hblkE.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hret.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
  refine ⟨_, { rE.1 with pc := getSReg rE.1 .x1 }, im1, ?_, hrun, h1E, hntE, hnpE, hld1, hag1,
    hzsEq ▸ hrd1, by rw [getSReg_with_pc]; exact h10E, fun reg h1 h2 h3 h4 h5' h6 h7 h8 => ?_⟩
  · simp only [commProj_append,
      show commProj (evalMegaBlock c0AddInitOps c0 im0 []).2.2.2 = [] from rfl, hcmL,
      show commProj (evalMegaBlock c0AddEpiOps cL im1 []).2.2.2 = [] from rfl,
      show commProj [(0x81c#32, .pure)] = [] from rfl, List.nil_append]
  · rw [getSReg_with_pc]
    have : getSReg rE.1 reg = getSReg cL reg := by
      simp only [rE, c0AddEpiOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw10, h3, ↓reduceIte]
    rw [this, hfrL reg h1 h2 h3 h4 h5' h6 h7 h8, hfrI reg h1 h8]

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
      ∀ reg, reg ≠ .x5 → reg ≠ .x8 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 →
        reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → getSReg c1 reg = getSReg c0 reg := by
  induction k generalizing c0 im0 pD pA pB bor xs ys with
  | zero => omega
  | succ m ih =>
    rcases xs with _ | ⟨x, xt⟩
    · simp at hxsL
    rcases ys with _ | ⟨y, yt⟩
    · simp at hysL
    have hw5 : isWritableSReg .x5 = true := by decide
    have hw8 : isWritableSReg .x8 = true := by decide
    have hw10 : isWritableSReg .x10 = true := by decide
    have hw11 : isWritableSReg .x11 = true := by decide
    have hw12 : isWritableSReg .x12 = true := by decide
    have hw13 : isWritableSReg .x13 = true := by decide
    have hw14 : isWritableSReg .x14 = true := by decide
    have hw15 : isWritableSReg .x15 = true := by decide
    have hstk : isMegaStackWordAddr 0 pD := ⟨hdLo, by omega, hd4⟩
    have hspA := readWords_cons im0 pA m (by omega)
    rw [haRd] at hspA
    injection hspA with hxEq hxtRd
    have hspB := readWords_cons im0 pB m (by omega)
    rw [hbRd] at hspB
    injection hspB with hyEq hytRd
    have hpre : MegaBlockPre 0 c0SubBodyOps c0 im0 [] := by
      simp only [c0SubBodyOps, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw13,
        getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, h10, h11, h12,
        i64w (0 : Int64) 0#32, BitVec.add_zero]
      exact ⟨⟨by omega, ha4⟩, ⟨by omega, hb4⟩, trivial, trivial, trivial, trivial, hstk,
        trivial, trivial, trivial, trivial, trivial, trivial⟩
    let rB := evalMegaBlock c0SubBodyOps c0 im0 []
    have hblk := coreIoExec_of_megaBlock 0 12 0x824 c0SubBodyOps cert_c0SubBody
      c0 im0 [] hpc hnt hnp hld hpre
    dsimp only at hblk
    let b1 : W32 := if x.ult bor then 1#32 else 0#32
    let xc := x - bor
    let b2 : W32 := if xc.ult y then 1#32 else 0#32
    let d := xc - y
    let b' := b2 + b1
    let imB := im0.writeWord (pD.extractLsb' 2 10) d
    have himB : rB.2.1 = imB := by
      simp only [rB, c0SubBodyOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw13,
        getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, h10, h11, h12, h5,
        i64w (0 : Int64) 0#32, BitVec.add_zero, hxEq, hyEq, xc, d, imB]
    have hldB : MegaImemLoaded 0 imB := megaImemLoaded_writeWord_stack hld hstk
    have hagB : imemAgreeOutside im0 imB (pD.toNat / 4) (pD.toNat / 4 + 1) :=
      imemAgreeOutside_writeWord_addr (by omega) (by omega) (by omega)
    have hpcB : rB.1.pc = 0x842#32 := by rw [evalMegaBlock_pc, hpc]; decide
    have hntB : rB.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
    have hnpB : rB.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
    have hregB : getSReg rB.1 .x5 = b' ∧ getSReg rB.1 .x10 = pD + 4#32 ∧
        getSReg rB.1 .x11 = pA + 4#32 ∧ getSReg rB.1 .x12 = pB + 4#32 ∧
        getSReg rB.1 .x15 = w32 m := by
      simp only [rB, c0SubBodyOps, evalMegaBlock, execMegaMini, evalMegaImmOp, evalMegaBinOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw8,
        getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
        getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15,
        reduceCtorEq, ↓reduceIte, h10, h11, h12, h5, h15,
        i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32, BitVec.add_zero, hxEq, hyEq,
        c0_w32_add_neg1, b1, xc, b2, b', and_self]
    have hfrB : ∀ reg, reg ≠ .x5 → reg ≠ .x8 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 →
        reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → getSReg rB.1 reg = getSReg c0 reg :=
      fun reg h1 h2 h3 h4 h5' h6 h7 h8 => by
        simp only [rB, c0SubBodyOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw10,
          getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw13,
          getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15,
          h1, h2, h3, h4, h5', h6, h7, h8, ↓reduceIte]
    have hbr := coreIoExec_branch_tgt 0 0x842 1 .x15 .x0 (-30) 2 0x824#32 0x844#32
      cert_c0SubBr (by decide) (by decide) (by decide) rB.1 imB hpcB hntB hnpB hldB
    obtain ⟨hb'B, hsbb⟩ := bv32_sbb_exact x y bor hc
    have hblk' : CoreIoExec 0 (evalMegaBlock c0SubBodyOps c0 im0 []).2.2.2
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = rB.1 ∧ im = imB) :=
      hblk.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himB ▸ h.2.1⟩)
    cases m with
    | zero =>
      cases xt with
      | cons _ _ => simp at hxsL
      | nil =>
        cases yt with
        | cons _ _ => simp at hysL
        | nil =>
          have hc0 : branchCond 1 (getSReg rB.1 .x15) (getSReg rB.1 .x0) = false := by
            rw [hregB.2.2.2.2, c0_getSReg_x0]; rfl
          have hbr' : CoreIoExec 0 [(0x842#32, .pure)] (fun c im => c = rB.1 ∧ im = imB)
              (fun c im => c = { rB.1 with pc := 0x844#32 } ∧ im = imB ∧
                c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded 0 im) := by
            simpa [hc0] using hbr
          refine ⟨_, { rB.1 with pc := 0x844#32 }, imB, [d], b', ?_,
            hblk'.trans hbr', rfl, hntB, hnpB, hldB, rfl, ?_, hagB, hb'B,
            by rw [getSReg_with_pc]; exact hregB.1, ?_,
            fun reg h1 h2 h3 h4 h5' h6 h7 h8 =>
              (getSReg_with_pc ..).trans (hfrB reg h1 h2 h3 h4 h5' h6 h7 h8)⟩
          · rw [commProj_append,
              show commProj (evalMegaBlock c0SubBodyOps c0 im0 []).2.2.2 = [] from rfl]
            rfl
          · rw [readWords_cons imB pD 0 (by omega)]
            simp [readWords, imB, WordMem.readWord_writeWord_same]
          · simp only [words32Nat_cons, words32Nat_nil, Nat.mul_zero, Nat.add_zero]
            exact hsbb
    | succ m' =>
      have hc1 : branchCond 1 (getSReg rB.1 .x15) (getSReg rB.1 .x0) = true := by
        rw [hregB.2.2.2.2, c0_getSReg_x0]
        have hne : w32 (m' + 1) ≠ 0#32 := by
          intro heq
          have := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat] at this
          omega
        simpa [branchCond] using hne
      let cN := { rB.1 with pc := 0x824#32 }
      have hbr' : CoreIoExec 0 [(0x842#32, .pure)] (fun c im => c = rB.1 ∧ im = imB)
          (fun c im => c = cN ∧ im = imB ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 0 im) := by simpa [hc1, cN] using hbr
      have hd4N : (pD + 4#32).toNat = pD.toNat + 4 := w32_add_nat_eq pD 4 (by omega)
      have ha4N : (pA + 4#32).toNat = pA.toNat + 4 := w32_add_nat_eq pA 4 (by omega)
      have hb4N : (pB + 4#32).toNat = pB.toNat + 4 := w32_add_nat_eq pB 4 (by omega)
      have hxtRdB : readWords imB (pA + 4#32) (m' + 1) = xt := by
        rw [hxtRd]
        exact readWords_eq_of_agreeOutside hagB (by omega) (by omega)
          (by rcases haDisj with rfl | h1 | h2
              · exact Or.inr (by omega)
              · exact Or.inr (by omega)
              · exact Or.inl (by omega))
      have hytRdB : readWords imB (pB + 4#32) (m' + 1) = yt := by
        rw [hytRd]
        exact readWords_eq_of_agreeOutside hagB (by omega) (by omega)
          (by rcases hbDisj with rfl | h1 | h2
              · exact Or.inr (by omega)
              · exact Or.inr (by omega)
              · exact Or.inl (by omega))
      have haDisj' : pD + 4#32 = pA + 4#32 ∨ (pD + 4#32).toNat + 4 * (m' + 1) ≤ (pA + 4#32).toNat ∨
          (pA + 4#32).toNat + 4 * (m' + 1) ≤ (pD + 4#32).toNat := by
        rcases haDisj with rfl | h1 | h2
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by omega))
      have hbDisj' : pD + 4#32 = pB + 4#32 ∨ (pD + 4#32).toNat + 4 * (m' + 1) ≤ (pB + 4#32).toNat ∨
          (pB + 4#32).toNat + 4 * (m' + 1) ≤ (pD + 4#32).toNat := by
        rcases hbDisj with rfl | h1 | h2
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by omega))
      obtain ⟨trT, cEnd, imEnd, zsT, bout, hcmT, hexT, hpcE, hntE, hnpE, hldE, hzsTL, hrdT,
          hagT, hboutB, h5E, hmathT, hfrE⟩ :=
        ih (by omega) (by omega) cN imB (pD + 4#32) (pA + 4#32) (pB + 4#32) b' xt yt
          hb'B (by simpa using hxsL) (by simpa using hysL)
          (by omega) (by omega) (by omega) (by omega) (by omega) hxtRdB
          (by omega) (by omega) hytRdB haDisj' hbDisj' rfl hntB hnpB hldB
          (by rw [getSReg_with_pc]; exact hregB.2.1) (by rw [getSReg_with_pc]; exact hregB.2.2.1)
          (by rw [getSReg_with_pc]; exact hregB.2.2.2.1) (by rw [getSReg_with_pc]; exact hregB.1)
          (by rw [getSReg_with_pc]; exact hregB.2.2.2.2)
      have hagAll : imemAgreeOutside im0 imEnd (pD.toNat / 4) (pD.toNat / 4 + (m' + 2)) :=
        imemAgreeOutside_trans
          (imemAgreeOutside_mono hagB (Nat.le_refl _) (by omega))
          (imemAgreeOutside_mono hagT (by omega) (by omega))
      have hrdAll : readWords imEnd pD (m' + 2) = d :: zsT := by
        rw [readWords_cons imEnd pD (m' + 1) (by omega), hrdT,
          hagT _ (Or.inl (by simp only [BitVec.extractLsb', BitVec.toNat_ofNat,
            Nat.shiftRight_eq_div_pow, hd4N]; omega))]
        simp [imB, WordMem.readWord_writeWord_same]
      refine ⟨_, cEnd, imEnd, d :: zsT, bout, ?_,
        (hblk'.trans hbr').trans (hexT.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
        hpcE, hntE, hnpE, hldE, by simp [hzsTL], hrdAll, hagAll, hboutB, h5E, ?_,
        fun reg h1 h2 h3 h4 h5' h6 h7 h8 =>
          (hfrE reg h1 h2 h3 h4 h5' h6 h7 h8).trans
            ((getSReg_with_pc ..).trans (hfrB reg h1 h2 h3 h4 h5' h6 h7 h8))⟩
      · rw [commProj_append, commProj_append,
          show commProj (evalMegaBlock c0SubBodyOps c0 im0 []).2.2.2 = [] from rfl, hcmT]
        rfl
      · rw [words32Nat_cons, words32Nat_cons, words32Nat_cons,
          show 32 * (m' + 1 + 1) = 32 + 32 * (m' + 1) by omega, Nat.pow_add]
        have hmul := congrArg (2 ^ 32 * ·) hmathT
        rw [Nat.mul_add (2 ^ 32), Nat.mul_add (2 ^ 32), Nat.mul_add (2 ^ 32)] at hmul
        have hassoc : bout.toNat * (2 ^ 32 * 2 ^ (32 * (m' + 1))) =
            2 ^ 32 * (bout.toNat * 2 ^ (32 * (m' + 1))) := Nat.mul_left_comm ..
        have hbM : 2 ^ 32 * b'.toNat = b'.toNat * 2 ^ 32 := Nat.mul_comm ..
        rw [hassoc]
        dsimp only [b1, xc, b2, d, b'] at hsbb hmul hbM ⊢
        omega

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
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  let rI := evalMegaBlock c0SubInitOps c0 im0 []
  have hblkI := coreIoExec_of_megaBlock 0 2 0x820 c0SubInitOps cert_c0SubInit c0 im0 []
    hpc hnt hnp hld (by simp only [c0SubInitOps, MegaBlockPre, MegaMiniPre, and_self])
  dsimp only at hblkI
  have hpcI : rI.1.pc = 0x824#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntI : rI.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpI : rI.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hfrI : ∀ reg, reg ≠ .x5 → reg ≠ .x15 → getSReg rI.1 reg = getSReg c0 reg :=
    fun reg h1 h2 => by
      simp only [rI, c0SubInitOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw15, h1, h2, ↓reduceIte]
  obtain ⟨trL, cL, im1, zs, bout, hcmL, hexL, hpcL, hntL, hnpL, hld1, hzsL, hrd1, hag1,
      hboutB, h5L, hmathL, hfrL⟩ :=
    c0_sub_loop_exec 8 (by decide) (by decide) rI.1 im0 pD pA pB 0#32 xs ys (Or.inl rfl)
      hxsL hysL hdLo hd4 hdHi ha4 haHi haRd hb4 hbHi hbRd haDisj hbDisj hpcI hntI hnpI hld
      (by rw [hfrI .x10 (by decide) (by decide), h10])
      (by rw [hfrI .x11 (by decide) (by decide), h11])
      (by rw [hfrI .x12 (by decide) (by decide), h12])
      (by simp only [rI, c0SubInitOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte,
        c0_getSReg_x0]; decide)
      (by simp only [rI, c0SubInitOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw15, ↓reduceIte, c0_getSReg_x0]; decide)
  let rE := evalMegaBlock c0SubEpiOps cL im1 []
  have hblkE := coreIoExec_of_megaBlock 0 1 0x844 c0SubEpiOps cert_c0SubEpi cL im1 []
    hpcL hntL hnpL hld1 (by simp only [c0SubEpiOps, MegaBlockPre, MegaMiniPre, and_self])
  dsimp only at hblkE
  have hpcE : rE.1.pc = 0x846#32 := by rw [evalMegaBlock_pc, hpcL]; decide
  have hntE : rE.1.trapped = false := (evalMegaBlock_trapped ..).trans hntL
  have hnpE : rE.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpL
  have h1E : getSReg rE.1 .x1 = ra := by
    simp only [rE, c0SubEpiOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte]
    rw [hfrL .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hfrI .x1 (by decide) (by decide), hra]
  have hzsLt : words32Nat zs < 2 ^ 256 := words32Nat_lt_pow256 hzsL
  have hxsLt : words32Nat xs < 2 ^ 256 := words32Nat_lt_pow256 hxsL
  have hysLt : words32Nat ys < 2 ^ 256 := words32Nat_lt_pow256 hysL
  simp only [show (0#32 : W32).toNat = 0 from rfl, Nat.add_zero] at hmathL
  have hboutEq : bout = (if words32Nat xs < words32Nat ys then 1#32 else 0#32) := by
    rcases hboutB with rfl | rfl
    · simp only [show (0#32 : W32).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero] at hmathL
      simp [show ¬ (words32Nat xs < words32Nat ys) by omega]
    · simp only [show (1#32 : W32).toNat = 1 from rfl, Nat.one_mul] at hmathL
      simp [show words32Nat xs < words32Nat ys by omega]
  have hzsEq : zs = natToWords32 8 ((2 ^ 256 + words32Nat xs - words32Nat ys) % 2 ^ 256) := by
    have hmod : (2 ^ 256 + words32Nat xs - words32Nat ys) % 2 ^ 256 = words32Nat zs := by
      rcases hboutB with rfl | rfl
      · simp only [show (0#32 : W32).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero] at hmathL
        have hsub : 2 ^ 256 + words32Nat xs - words32Nat ys = words32Nat zs + 1 * 2 ^ 256 := by
          omega
        rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hzsLt]
      · simp only [show (1#32 : W32).toNat = 1 from rfl, Nat.one_mul] at hmathL
        have hsub : 2 ^ 256 + words32Nat xs - words32Nat ys = words32Nat zs := by omega
        rw [hsub, Nat.mod_eq_of_lt hzsLt]
    rw [hmod, ← hzsL, natToWords32_words32Nat]
  have h10E : getSReg rE.1 .x10 = (if words32Nat xs < words32Nat ys then 1#32 else 0#32) := by
    simp only [rE, c0SubEpiOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_same _ hw10, c0_getSReg_x0, BitVec.zero_add, h5L, hboutEq]
  have hret := coreIoExec_jalr 0 0x846 .x1 cert_c0SubRet rE.1 im1 hpcE hntE hnpE hld1
    (by rw [h1E]; exact hraEv)
  have hrun := ((hblkI.trans (hexL.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hblkE.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hret.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
  refine ⟨_, { rE.1 with pc := getSReg rE.1 .x1 }, im1, ?_, hrun, h1E, hntE, hnpE, hld1, hag1,
    hzsEq ▸ hrd1, by rw [getSReg_with_pc]; exact h10E, fun reg h1 h2 h3 h4 h5' h6 h7 h8 => ?_⟩
  · simp only [commProj_append,
      show commProj (evalMegaBlock c0SubInitOps c0 im0 []).2.2.2 = [] from rfl, hcmL,
      show commProj (evalMegaBlock c0SubEpiOps cL im1 []).2.2.2 = [] from rfl,
      show commProj [(0x846#32, .pure)] = [] from rfl, List.nil_append]
  · rw [getSReg_with_pc]
    have : getSReg rE.1 reg = getSReg cL reg := by
      simp only [rE, c0SubEpiOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw10, h3, ↓reduceIte]
    rw [this, hfrL reg h1 h2 h3 h4 h5' h6 h7 h8, hfrI reg h1 h8]

/-! ## 4. `c0_lt8` (`0x7f0`), `c0_fe_add` (`0x848`), `c0_chk_1_lt_n` (`0x874`) -/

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
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  let r0 := evalMegaBlock c0LtOps c0 im0 []
  have hblk := coreIoExec_of_megaBlock 0 3 0x7f0 c0LtOps cert_c0LtOps c0 im0 [] hpc hnt hnp hld
    (by simp only [c0LtOps, MegaBlockPre, MegaMiniPre, and_self])
  dsimp only at hblk
  have hpc0 : r0.1.pc = 0x7f6#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hnt0 : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnp0 : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hj := coreIoExec_jal_tgt 0 0x7f6 .x0 42 2 0x820#32 0x7f8#32 cert_c0LtJ
    (by decide) (by decide) (by decide) r0.1 im0 hpc0 hnt0 hnp0 hld
  let cJ := { setSReg r0.1 .x0 0x7f8#32 with pc := 0x820#32 }
  have hcJ : cJ = { r0.1 with pc := 0x820#32 } := rfl
  have hreg0 : getSReg r0.1 .x10 = c0Slot 7 ∧ getSReg r0.1 .x11 = pA ∧ getSReg r0.1 .x12 = pB := by
    have h224 : c0Sp + (224 : Int64).toBitVec.setWidth 32 = c0Slot 7 := by decide
    simp only [r0, c0LtOps, evalMegaBlock, execMegaMini, evalMegaImmOp, evalMegaBinOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
      getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte,
      c0_getSReg_x0, BitVec.zero_add, hsp, h10, h11, h224, and_self]
  have hfr0 : ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → getSReg r0.1 reg = getSReg c0 reg :=
    fun reg h1 h2 h3 => by
      simp only [r0, c0LtOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
        h1, h2, h3, ↓reduceIte]
  obtain ⟨trS, c1, im1, hcmS, hexS, hpc1, hnt1, hnp1, hld1, hag1, _, h10_1, hfr1⟩ :=
    c0_sub8_exec cJ im0 (c0Slot 7) pA pB ra xs ys hxsL hysL (by decide) (by decide) (by decide)
      ha4 haHi haRd hb4 hbHi hbRd haDisj hbDisj rfl hnt0 hnp0 hld
      (by rw [hcJ, getSReg_with_pc]; exact hreg0.1)
      (by rw [hcJ, getSReg_with_pc]; exact hreg0.2.1)
      (by rw [hcJ, getSReg_with_pc]; exact hreg0.2.2)
      (by rw [hcJ, getSReg_with_pc, hfr0 .x1 (by decide) (by decide) (by decide), hra]) hraEv
  have hrun := (hblk.trans (hj.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hexS.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
  refine ⟨_, c1, im1, ?_, hrun, hpc1, hnt1, hnp1, hld1, hag1, h10_1,
    fun reg h1 h2 h3 h4 h5' h6 h7 h8 => ?_⟩
  · simp only [commProj_append,
      show commProj (evalMegaBlock c0LtOps c0 im0 []).2.2.2 = [] from rfl,
      show commProj [(0x7f6#32, .pure)] = [] from rfl, hcmS, List.nil_append]
  · rw [hfr1 reg h1 h2 h3 h4 h5' h6 h7 h8, hcJ, getSReg_with_pc, hfr0 reg h3 h4 h5']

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
  have hw3 : isWritableSReg .x3 = true := by decide
  have hw4 : isWritableSReg .x4 = true := by decide
  have hw7 : isWritableSReg .x7 = true := by decide
  have hw8 : isWritableSReg .x8 = true := by decide
  have hw9 : isWritableSReg .x9 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw26 : isWritableSReg .x26 = true := by decide
  have hw27 : isWritableSReg .x27 = true := by decide
  let r0 := evalMegaBlock c0FeAddPreOps c0 im0 []
  have hblk0 := coreIoExec_of_megaBlock 0 2 0x848 c0FeAddPreOps cert_c0FeAddPre c0 im0 []
    hpc hnt hnp hld (by simp only [c0FeAddPreOps, MegaBlockPre, MegaMiniPre, and_self])
  dsimp only at hblk0
  have hpc0 : r0.1.pc = 0x84c#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hnt0 : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnp0 : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hjA := coreIoExec_jal_tgt 0 0x84c .x1 (-84) 2 0x7f8#32 0x84e#32 cert_c0FeAddJAdd
    (by decide) (by decide) (by decide) r0.1 im0 hpc0 hnt0 hnp0 hld
  let cJA := { setSReg r0.1 .x1 0x84e#32 with pc := 0x7f8#32 }
  have hreg0 : getSReg r0.1 .x7 = pD ∧ getSReg r0.1 .x26 = ra ∧ getSReg r0.1 .x10 = pD ∧
      getSReg r0.1 .x11 = pA ∧ getSReg r0.1 .x12 = pB ∧ getSReg r0.1 .x2 = getSReg c0 .x2 := by
    simp only [r0, c0FeAddPreOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw7, getSReg_setSReg_ite _ hw26, reduceCtorEq, ↓reduceIte,
      c0_getSReg_x0, BitVec.zero_add, h10, h11, h12, hra, and_self]
  obtain ⟨trA, cA, imA, hcmA, hexA, hpcA, hntA, hnpA, hldA, hagA, hrdA, h10A, hfrA⟩ :=
    c0_add8_exec cJA im0 pD pA pB 0x84e#32 xs ys hxsL hysL hdLo hd4 hdHi ha4 haHi haRd
      hb4 hbHi hbRd haDisj hbDisj rfl (by simp only [cJA, setSReg_trapped, hnt0])
      (by simp only [cJA, setSReg_pendingWb, hnp0]) hld
      (by simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hreg0.2.2.1])
      (by simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hreg0.2.2.2.1])
      (by simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hreg0.2.2.2.2.1])
      (by simp only [cJA, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  have h7A : getSReg cA .x7 = pD := by
    rw [hfrA .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]
    simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte, hreg0.1]
  have h26A : getSReg cA .x26 = ra := by
    rw [hfrA .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]
    simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte, hreg0.2.1]
  have h2A : getSReg cA .x2 = getSReg c0 .x2 := by
    rw [hfrA .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]
    simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
      hreg0.2.2.2.2.2]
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
    have hg := readWords_getElem imA pD 8 i hi (by omega)
    simpa [hrdA] using hg.symm
  have hlocD : ∀ (i : Nat), i < 8 → isLocalWordAddr (pD + w32 (4 * i)) := fun i hi =>
    addr_off_local pD (4 * i) (by omega) hd4 (by omega)
  let opsA := c0FeAddLoadOps.take 6
  let opsB := c0FeAddLoadOps.drop 6
  have hpreLA : MegaBlockPre 0 opsA cA imA [] := by
    simp only [opsA, c0FeAddLoadOps, List.take, MegaBlockPre, MegaMiniPre, execMegaMini,
      evalMegaBinOp, getSReg_with_pc, getSReg_setSReg_ite _ hw1,
      getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw9, getSReg_setSReg_ite _ hw10,
      getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, c0_getSReg_x0, BitVec.zero_add, h7A,
      i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32, i64w (8 : Int64) 8#32]
    exact ⟨trivial, trivial, trivial, by simpa using hlocD 0 (by decide),
      hlocD 1 (by decide), hlocD 2 (by decide), trivial⟩
  let rLA := evalMegaBlock opsA cA imA []
  have hblkLA := coreIoExec_of_megaBlock 0 6 0x84e opsA cert_c0FeAddLoadA cA imA []
    hpcA hntA hnpA hldA hpreLA
  dsimp only at hblkLA
  have hpcLA : rLA.1.pc = 0x85c#32 := by rw [evalMegaBlock_pc, hpcA]; decide
  have hntLA : rLA.1.trapped = false := (evalMegaBlock_trapped ..).trans hntA
  have hnpLA : rLA.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpA
  have hregLA : getSReg rLA.1 .x14 =
    (if 2 ^ 256 ≤ words32Nat xs + words32Nat ys then 1#32 else 0#32) ∧
      getSReg rLA.1 .x1 = ra ∧ getSReg rLA.1 .x10 = pD ∧ getSReg rLA.1 .x2 = getSReg c0 .x2 ∧
      getSReg rLA.1 .x8 = u0 ∧ getSReg rLA.1 .x9 = u1 ∧ getSReg rLA.1 .x3 = u2 := by
    have h0' : imA.readWord (pD.extractLsb' 2 10) = u0 := by
      have h := huRd 0 (by decide); rw [show pD + w32 (4 * 0) = pD from by simp] at h; exact h
    have h1' : imA.readWord ((pD + 4#32).extractLsb' 2 10) = u1 := huRd 1 (by decide)
    have h2' : imA.readWord ((pD + 8#32).extractLsb' 2 10) = u2 := huRd 2 (by decide)
    simp only [rLA, opsA, c0FeAddLoadOps, List.take, evalMegaBlock, execMegaMini, evalMegaBinOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw3,
      getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw9, getSReg_setSReg_ite _ hw10,
      getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, c0_getSReg_x0, BitVec.zero_add,
      h10A, h26A, h7A, h2A, i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32,
      i64w (8 : Int64) 8#32, BitVec.add_zero, h0', h1', h2', and_self]
  have hpreLB : MegaBlockPre 0 opsB rLA.1 imA [] := by
    simp only [opsB, c0FeAddLoadOps, List.drop, MegaBlockPre, MegaMiniPre, execMegaMini,
      evalMegaBinOp, getSReg_with_pc, getSReg_setSReg_ite _ hw4, getSReg_setSReg_ite _ hw11,
      getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw26, getSReg_setSReg_ite _ hw27,
      reduceCtorEq, ↓reduceIte, hregLA.2.2.1, i64w (12 : Int64) 12#32, i64w (16 : Int64) 16#32,
      i64w (20 : Int64) 20#32, i64w (24 : Int64) 24#32, i64w (28 : Int64) 28#32]
    exact ⟨hlocD 3 (by decide), hlocD 4 (by decide), hlocD 5 (by decide), trivial,
      hlocD 6 (by decide), hlocD 7 (by decide), trivial⟩
  let rLB := evalMegaBlock opsB rLA.1 imA []
  have hblkLB := coreIoExec_of_megaBlock 0 6 0x85c opsB cert_c0FeAddLoadB rLA.1 imA []
    hpcLA hntLA hnpLA hldA hpreLB
  dsimp only at hblkLB
  have hpcLB : rLB.1.pc = 0x870#32 := by rw [evalMegaBlock_pc, hpcLA]; decide
  have hntLB : rLB.1.trapped = false := (evalMegaBlock_trapped ..).trans hntLA
  have hnpLB : rLB.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpLA
  have hregLB : getSReg rLB.1 .x1 = ra ∧ getSReg rLB.1 .x2 = getSReg c0 .x2 ∧
      getSReg rLB.1 .x10 = pD ∧
      getSReg rLB.1 .x14 = (if 2 ^ 256 ≤ words32Nat xs + words32Nat ys then 1#32 else 0#32) ∧
      getSReg rLB.1 .x8 = u0 ∧ getSReg rLB.1 .x9 = u1 ∧ getSReg rLB.1 .x3 = u2 ∧
      getSReg rLB.1 .x4 = u3 ∧ getSReg rLB.1 .x26 = u4 ∧ getSReg rLB.1 .x27 = u5 ∧
      getSReg rLB.1 .x11 = u6 ∧ getSReg rLB.1 .x12 = u7 := by
    have h3' : imA.readWord ((pD + 12#32).extractLsb' 2 10) = u3 := huRd 3 (by decide)
    have h4' : imA.readWord ((pD + 16#32).extractLsb' 2 10) = u4 := huRd 4 (by decide)
    have h5' : imA.readWord ((pD + 20#32).extractLsb' 2 10) = u5 := huRd 5 (by decide)
    have h6' : imA.readWord ((pD + 24#32).extractLsb' 2 10) = u6 := huRd 6 (by decide)
    have h7' : imA.readWord ((pD + 28#32).extractLsb' 2 10) = u7 := huRd 7 (by decide)
    simp only [rLB, opsB, c0FeAddLoadOps, List.drop, evalMegaBlock, execMegaMini, evalMegaBinOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw4, getSReg_setSReg_ite _ hw11,
      getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw26,
      getSReg_setSReg_ite _ hw27, reduceCtorEq, ↓reduceIte, c0_getSReg_x0, BitVec.zero_add,
      hregLA.1, hregLA.2.1, hregLA.2.2.1, hregLA.2.2.2.1, hregLA.2.2.2.2.1, hregLA.2.2.2.2.2.1,
      hregLA.2.2.2.2.2.2, i64w (12 : Int64) 12#32, i64w (16 : Int64) 16#32,
      i64w (20 : Int64) 20#32, i64w (24 : Int64) 24#32, i64w (28 : Int64) 28#32,
      h3', h4', h5', h6', h7', and_self]
  have hjC := coreIoExec_jal_tgt 0 0x870 .x0 (-1860) 2 0x12c#32 0x872#32 cert_c0FeAddJCsub
    (by decide) (by decide) (by decide) rLB.1 imA hpcLB hntLB hnpLB hldA
  let cJC := { setSReg rLB.1 .x0 0x872#32 with pc := 0x12c#32 }
  have hcJC : cJC = { rLB.1 with pc := 0x12c#32 } := rfl
  let carry : W32 := if 2 ^ 256 ≤ words32Nat xs + words32Nat ys then 1#32 else 0#32
  have hsumEq : words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256 =
      words32Nat xs + words32Nat ys := by
    rw [← husEq, words32Nat_natToWords32, show 2 ^ (32 * 8) = 2 ^ 256 from rfl, Nat.mod_mod]
    by_cases hge : 2 ^ 256 ≤ words32Nat xs + words32Nat ys
    · simp only [carry, hge, ↓reduceIte, show (1#32 : W32).toNat = 1 from rfl, Nat.one_mul]
      have hlt2 : words32Nat xs + words32Nat ys < 2 * 2 ^ 256 := by
        have := words32Nat_lt_pow256 hxsL
        have := words32Nat_lt_pow256 hysL
        omega
      omega
    · simp only [carry, hge, ↓reduceIte, show (0#32 : W32).toNat = 0 from rfl, Nat.zero_mul,
        Nat.add_zero]
      exact Nat.mod_eq_of_lt (by omega)
  have hcarryB : carry = 0#32 ∨ carry = 1#32 := by
    dsimp only [carry]
    split <;> simp
  obtain ⟨trC, c1, im1, hcmC, hexC, hpc1, hnt1, hnp1, hld1, hagC, hrd1, h1_1, h2_1⟩ :=
    csubPReg_exec true cJC imA pD ra u0 u1 u2 u3 u4 u5 u6 u7 carry hcarryB
      (by rw [hsumEq]; omega) rfl
      (by simp only [cJC, setSReg_trapped, hntLB])
      (by simp only [cJC, setSReg_pendingWb, hnpLB]) hldA
      (by rw [hcJC, getSReg_with_pc]; exact hregLB.2.2.1)
      (by rw [hcJC, getSReg_with_pc]; exact hregLB.1) hraEv
      (by rw [hcJC, getSReg_with_pc]; exact hregLB.2.2.2.2.1)
      (by rw [hcJC, getSReg_with_pc]; exact hregLB.2.2.2.2.2.1)
      (by rw [hcJC, getSReg_with_pc]; exact hregLB.2.2.2.2.2.2.1)
      (by rw [hcJC, getSReg_with_pc]; exact hregLB.2.2.2.2.2.2.2.1)
      (by rw [hcJC, getSReg_with_pc]; exact hregLB.2.2.2.2.2.2.2.2.1)
      (by rw [hcJC, getSReg_with_pc]; exact hregLB.2.2.2.2.2.2.2.2.2.1)
      (by rw [hcJC, getSReg_with_pc]; exact hregLB.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hcJC, getSReg_with_pc]; exact hregLB.2.2.2.2.2.2.2.2.2.2.2)
      (by rw [hcJC, getSReg_with_pc]; exact hregLB.2.2.2.1) hdLo hd4 hdHi
  rw [hsumEq] at hrd1
  have hrun := (((((hblk0.trans (hjA.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hexA.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hblkLA.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hblkLB.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hjC.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hexC.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
  refine ⟨_, c1, im1, ?_, hrun, hpc1, hnt1, hnp1, hld1,
    imemAgreeOutside_trans hagA hagC, hrd1, h1_1, ?_⟩
  · have hcm0 : commProj (evalMegaBlock c0FeAddPreOps c0 im0 []).2.2.2 = [] := rfl
    have hcmLA : commProj (evalMegaBlock opsA cA imA []).2.2.2 = [] := rfl
    have hcmLB : commProj (evalMegaBlock opsB rLA.1 imA []).2.2.2 = [] := rfl
    simp only [commProj_append, hcm0, hcmLA, hcmLB, hcmA, hcmC,
      show commProj [(0x84c#32, .pure)] = [] from rfl,
      show commProj [(0x870#32, .pure)] = [] from rfl, List.nil_append]
  · rw [h2_1, hcJC, getSReg_with_pc, hregLB.2.1]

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
  have hw7 : isWritableSReg .x7 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have h288S : isMegaStackWordAddr 0 (c0Sp + 288#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  let r0 := evalMegaBlock c0ChkPreOps c0 im0 []
  have hblk0 := coreIoExec_of_megaBlock 0 2 0x874 c0ChkPreOps cert_c0ChkPre c0 im0 [] hpc hnt hnp
    hld
    (by simp only [c0ChkPreOps, MegaBlockPre, MegaMiniPre, hsp, i64w (288 : Int64) 288#32]
        exact ⟨h288S, trivial, trivial⟩)
  dsimp only at hblk0
  let imP := im0.writeWord ((c0Sp + 288#32).extractLsb' 2 10) ra
  have himP : r0.2.1 = imP := by
    simp only [r0, c0ChkPreOps, evalMegaBlock, execMegaMini, getSReg_with_pc, hsp, hra,
      i64w (288 : Int64) 288#32, imP]
  have hldP : MegaImemLoaded 0 imP := megaImemLoaded_writeWord_stack hld h288S
  have hagP : imemAgreeOutside im0 imP 1016 1017 :=
    imemAgreeOutside_writeWord_addr (a := c0Sp + 288#32) (by decide) (by decide) (by decide)
  have hpc0 : r0.1.pc = 0x87a#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hnt0 : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnp0 : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hreg0 : getSReg r0.1 .x2 = c0Sp ∧ getSReg r0.1 .x7 = ptr ∧ getSReg r0.1 .x10 = ptr ∧
      getSReg r0.1 .x9 = getSReg c0 .x9 := by
    simp only [r0, c0ChkPreOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw7, reduceCtorEq, ↓reduceIte, c0_getSReg_x0, BitVec.zero_add,
      hsp, h10, and_self]
  have hjZ := coreIoExec_jal_tgt 0 0x87a .x1 (-186) 2 0x7c0#32 0x87c#32 cert_c0ChkJZ
    (by decide) (by decide) (by decide) r0.1 imP hpc0 hnt0 hnp0 hldP
  let cJZ := { setSReg r0.1 .x1 0x87c#32 with pc := 0x7c0#32 }
  have hpRdP : readWords imP ptr 8 = ws := by
    rw [← hpRd]
    exact readWords_eq_of_agreeOutside hagP hpHi hp4
      (by rcases hpDisjRa with h1 | h2
          · exact Or.inl (by simp only [c0Sp, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega)
          · exact Or.inr (by simp only [c0Sp, BitVec.toNat_add, BitVec.toNat_ofNat] at h2; omega))
  obtain ⟨trZ, cZ, hcmZ, hexZ, hpcZ, hntZ, hnpZ, h10Z, hfrZ⟩ :=
    c0_is_zero8_exec cJZ imP ptr 0x87c#32 ws hwsL hp4 hpHi hpRdP rfl
      (by simp only [cJZ, setSReg_trapped, hnt0])
      (by simp only [cJZ, setSReg_pendingWb, hnp0]) hldP
      (by simp only [cJZ, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hreg0.2.2.1])
      (by simp only [cJZ, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  have h2Z : getSReg cZ .x2 = c0Sp := by
    rw [hfrZ .x2 (by decide) (by decide) (by decide) (by decide)]
    simp only [cJZ, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte, hreg0.1]
  have h7Z : getSReg cZ .x7 = ptr := by
    rw [hfrZ .x7 (by decide) (by decide) (by decide) (by decide)]
    simp only [cJZ, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte, hreg0.2.1]
  have h9Z : getSReg cZ .x9 = getSReg c0 .x9 := by
    rw [hfrZ .x9 (by decide) (by decide) (by decide) (by decide)]
    simp only [cJZ, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
      hreg0.2.2.2]
  have hbr := coreIoExec_branch_tgt 0 0x87c 1 .x10 .x0 22 2 0x892#32 0x87e#32 cert_c0ChkBr
    (by decide) (by decide) (by decide) cZ imP hpcZ hntZ hnpZ hldP
  have hblk0' : CoreIoExec 0 (evalMegaBlock c0ChkPreOps c0 im0 []).2.2.2
      (fun c im => c = c0 ∧ im = im0) (fun c im => c = r0.1 ∧ im = imP) :=
    hblk0.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himP ▸ h.2.1⟩)
  have hpreZ := (hblk0'.trans hjZ).trans (hexZ.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
  by_cases hz : words32Nat ws = 0
  · have hcT : branchCond 1 (getSReg cZ .x10) (getSReg cZ .x0) = true := by
      rw [h10Z, ite_eq_left hz, c0_getSReg_x0]; decide
    let cZ0 := { cZ with pc := 0x892#32 }
    have hbr' : CoreIoExec 0 [(0x87c#32, .pure)] (fun c im => c = cZ ∧ im = imP)
        (fun c im => c = cZ0 ∧ im = imP ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) := by simpa [hcT, cZ0] using hbr
    let rE := evalMegaBlock c0ChkZeroOps cZ0 imP []
    have hblkE := coreIoExec_of_megaBlock 0 2 0x892 c0ChkZeroOps cert_c0ChkZero cZ0 imP []
      rfl hntZ hnpZ hldP
      (by simp only [c0ChkZeroOps, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte, cZ0, h2Z, i64w (288 : Int64) 288#32]
          exact ⟨trivial, isMegaStackWordAddr_local h288S, trivial⟩)
    dsimp only at hblkE
    have hpcE : rE.1.pc = 0x898#32 := by rw [evalMegaBlock_pc]; dsimp [cZ0]; decide
    have hntE : rE.1.trapped = false := (evalMegaBlock_trapped ..).trans hntZ
    have hnpE : rE.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpZ
    have hregE : getSReg rE.1 .x1 = ra ∧ getSReg rE.1 .x10 = 0#32 ∧ getSReg rE.1 .x2 = c0Sp ∧
        getSReg rE.1 .x9 = getSReg c0 .x9 := by
      have hraP : imP.readWord ((c0Sp + 288#32).extractLsb' 2 10) = ra :=
        WordMem.readWord_writeWord_same ..
      simp only [rE, c0ChkZeroOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte,
        c0_getSReg_x0, BitVec.zero_add, i64w (0 : Int64) 0#32, i64w (288 : Int64) 288#32,
        cZ0, h2Z, h9Z, hraP, and_self]
    have hret := coreIoExec_jalr 0 0x898 .x1 cert_c0ChkRet2 rE.1 imP hpcE hntE hnpE hldP
      (by rw [hregE.1]; exact hraEv)
    have hrun := ((hpreZ.trans (hbr'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblkE.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hret.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
    refine ⟨_, { rE.1 with pc := getSReg rE.1 .x1 }, imP, ?_, hrun, hregE.1, hntE, hnpE, hldP,
      imemAgreeOutside_mono hagP (by decide) (by decide),
      by rw [getSReg_with_pc, hregE.2.1, ite_eq_right (by omega)],
      by rw [getSReg_with_pc]; exact hregE.2.2.1, by rw [getSReg_with_pc]; exact hregE.2.2.2⟩
    simp only [commProj_append,
      show commProj (evalMegaBlock c0ChkPreOps c0 im0 []).2.2.2 = [] from rfl,
      show commProj [(0x87a#32, .pure)] = [] from rfl, hcmZ,
      show commProj [(0x87c#32, .pure)] = [] from rfl,
      show commProj (evalMegaBlock c0ChkZeroOps cZ0 imP []).2.2.2 = [] from rfl,
      show commProj [(0x898#32, .pure)] = [] from rfl, List.nil_append]
  · have hcF : branchCond 1 (getSReg cZ .x10) (getSReg cZ .x0) = false := by
      rw [h10Z, ite_eq_right hz, c0_getSReg_x0]; rfl
    let cM0 := { cZ with pc := 0x87e#32 }
    have hbr' : CoreIoExec 0 [(0x87c#32, .pure)] (fun c im => c = cZ ∧ im = imP)
        (fun c im => c = cM0 ∧ im = imP ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) := by simpa [hcF, cM0] using hbr
    let rM := evalMegaBlock c0ChkMidOps cM0 imP []
    have hblkM := coreIoExec_of_megaBlock 0 4 0x87e c0ChkMidOps cert_c0ChkMid cM0 imP []
      rfl hntZ hnpZ hldP (by simp only [c0ChkMidOps, MegaBlockPre, MegaMiniPre, and_self])
    dsimp only at hblkM
    have hpcM : rM.1.pc = 0x88a#32 := by rw [evalMegaBlock_pc]; dsimp [cM0]; decide
    have hntM : rM.1.trapped = false := (evalMegaBlock_trapped ..).trans hntZ
    have hnpM : rM.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpZ
    have hregM : getSReg rM.1 .x2 = c0Sp ∧ getSReg rM.1 .x10 = ptr ∧
        getSReg rM.1 .x11 = 0x0dd8#32 ∧ getSReg rM.1 .x9 = getSReg c0 .x9 := by
      have ha11 : (0x87e#32 + 2#32 + 2#32 +
          ((0 : Int64).toBitVec.setWidth 32 <<< 12) +
          (1366 : Int64).toBitVec.setWidth 32) = 0x0dd8#32 := by decide
      simp only [rM, c0ChkMidOps, evalMegaBlock, execMegaMini, evalMegaImmOp, evalMegaBinOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
        reduceCtorEq, ↓reduceIte, c0_getSReg_x0, BitVec.zero_add, cM0, h2Z, h7Z, h9Z, ha11,
        and_self]
    have hjLt := coreIoExec_jal_tgt 0 0x88a .x1 (-154) 2 0x7f0#32 0x88c#32 cert_c0ChkJLt
      (by decide) (by decide) (by decide) rM.1 imP hpcM hntM hnpM hldP
    let cJL := { setSReg rM.1 .x1 0x88c#32 with pc := 0x7f0#32 }
    have hconstN : readWords imP 0x0dd8#32 8 = constNWords := c0_rodata_const_N hldP
    obtain ⟨trLt, cLt, im1, hcmLt, hexLt, hpcLt, hntLt, hnpLt, hld1, hagLt, h10Lt, hfrLt⟩ :=
      c0_lt8_exec cJL imP ptr 0x0dd8#32 0x88c#32 ws constNWords hwsL (by decide)
        hp4 hpHi hpRdP (by decide) (by decide) hconstN hpDisj7 (Or.inr (Or.inr (by decide)))
        rfl (by simp only [cJL, setSReg_trapped, hntM])
        (by simp only [cJL, setSReg_pendingWb, hnpM]) hldP
        (by simp only [cJL, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
          hregM.1])
        (by simp only [cJL, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
          hregM.2.1])
        (by simp only [cJL, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
          hregM.2.2.1])
        (by simp only [cJL, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
    have h2Lt : getSReg cLt .x2 = c0Sp := by
      rw [hfrLt .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)]
      simp only [cJL, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte, hregM.1]
    have h9Lt : getSReg cLt .x9 = getSReg c0 .x9 := by
      rw [hfrLt .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)]
      simp only [cJL, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregM.2.2.2]
    have hra1 : im1.readWord ((c0Sp + 288#32).extractLsb' 2 10) = ra := by
      rw [hagLt _ (Or.inr (by decide))]
      exact WordMem.readWord_writeWord_same ..
    let rE := evalMegaBlock c0ChkRetOps cLt im1 []
    have hblkE := coreIoExec_of_megaBlock 0 1 0x88c c0ChkRetOps cert_c0ChkRetL cLt im1 []
      hpcLt hntLt hnpLt hld1
      (by simp only [c0ChkRetOps, MegaBlockPre, MegaMiniPre, h2Lt, i64w (288 : Int64) 288#32]
          exact ⟨isMegaStackWordAddr_local h288S, trivial⟩)
    dsimp only at hblkE
    have hpcE : rE.1.pc = 0x890#32 := by rw [evalMegaBlock_pc, hpcLt]; decide
    have hntE : rE.1.trapped = false := (evalMegaBlock_trapped ..).trans hntLt
    have hnpE : rE.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpLt
    have hregE : getSReg rE.1 .x1 = ra ∧
        getSReg rE.1 .x10 = (if 1 ≤ words32Nat ws ∧ words32Nat ws < n256 then 1#32 else 0#32) ∧
        getSReg rE.1 .x2 = c0Sp ∧ getSReg rE.1 .x9 = getSReg c0 .x9 := by
      rw [words32Nat_constN] at h10Lt
      have h10' : getSReg cLt .x10 =
          (if 1 ≤ words32Nat ws ∧ words32Nat ws < n256 then 1#32 else 0#32) := by
        rw [h10Lt]; by_cases hlt : words32Nat ws < n256
        · rw [ite_eq_left hlt, ite_eq_left ⟨by omega, hlt⟩]
        · rw [ite_eq_right hlt, ite_eq_right (fun h => hlt h.2)]
      simp only [rE, c0ChkRetOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte, h2Lt, h9Lt, h10',
        i64w (288 : Int64) 288#32, hra1, and_self]
    have hret := coreIoExec_jalr 0 0x890 .x1 cert_c0ChkRet1 rE.1 im1 hpcE hntE hnpE hld1
      (by rw [hregE.1]; exact hraEv)
    have hrun := (((((hpreZ.trans (hbr'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblkM.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hjLt.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexLt.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblkE.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hret.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
    refine ⟨_, { rE.1 with pc := getSReg rE.1 .x1 }, im1, ?_, hrun, hregE.1, hntE, hnpE, hld1,
      imemAgreeOutside_trans (imemAgreeOutside_mono hagP (by decide) (by decide))
        (imemAgreeOutside_mono hagLt (Nat.le_refl _) (by decide)),
      by rw [getSReg_with_pc]; exact hregE.2.1,
      by rw [getSReg_with_pc]; exact hregE.2.2.1,
      by rw [getSReg_with_pc]; exact hregE.2.2.2⟩
    simp only [commProj_append,
      show commProj (evalMegaBlock c0ChkPreOps c0 im0 []).2.2.2 = [] from rfl,
      show commProj [(0x87a#32, .pure)] = [] from rfl, hcmZ,
      show commProj [(0x87c#32, .pure)] = [] from rfl,
      show commProj (evalMegaBlock c0ChkMidOps cM0 imP []).2.2.2 = [] from rfl,
      show commProj [(0x88a#32, .pure)] = [] from rfl, hcmLt,
      show commProj (evalMegaBlock c0ChkRetOps cLt im1 []).2.2.2 = [] from rfl,
      show commProj [(0x890#32, .pure)] = [] from rfl, List.nil_append]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
