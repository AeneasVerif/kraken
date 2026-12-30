/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.CommonSubrs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core2FieldSubrs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.SharedMulMaster

/-!
# Core 2 Subroutines (`P256.Verify4Bio.Core2Subrs`)

Exact `CoreIoExec` proofs for all Core 2 (`p256_verify_mega_c2`) helper subroutines:
1. `c2_copy8_exec` (`0x674`), `c2_wait_c3_exec` (`0x6a8`), `c2_ack_c3_exec` (`0x6b4`),
   `c2_pop8_x17_exec` (`0x6bc`), `c2_push8_x17_exec` (`0x6cc`), `c2_pop8_x18_exec` (`0x6dc`),
   `c2_push8_x19_exec` (`0x700`) — direct 1-line instantiations of `CommonSubrs`.
2. `c2_lt8_exec` (`0x684`): exact 8-word unsigned comparison (`words32Nat xs < words32Nat ys`).
3. `c2_load_y_exec` (`0x724`): table lookup from `tbl_y_G[0..15]` or `tbl_y_Q[0..3]` with
   optional mod-`P` negation via `fe_sub`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_length readWords_append readWords_getElem
   imemAgreeOutside imemAgreeOutside_writeWord readWords_eq_of_agreeOutside)
open Kraken.RISCV

@[expose] public section

/-! ## 1. Core 2 Instantiations of `CommonSubrs` -/

private theorem cert_c2CopyInit :
    decodeMegaBlock 2 0x674 1 = some [(0x674, .imm .addi .x12 .x0 8, 2)] := by decide
private theorem cert_c2CopyBody :
    decodeMegaBlock 2 0x676 5 = some (copyWLoopOps 0x676) := by decide
private theorem cert_c2CopyBr : checkBranchAt 2 0x680 1 .x12 .x0 (-10) 2 = true := by decide
private theorem cert_c2CopyRet : checkJalrAt 2 0x682 .x1 = true := by decide
private theorem cert_c2WaitSet :
    decodeMegaBlock 2 0x6a8 1 = some [(0x6a8, .imm .addi .x27 .x0 0x200, 4)] := by decide
private theorem cert_c2WaitOp : checkEvWaitAt 2 0x6ac .x13 2 = true := by decide
private theorem cert_c2WaitClr : checkEvClrAt 2 0x6ae .x27 2 = true := by decide
private theorem cert_c2WaitRet : checkJalrAt 2 0x6b0 .x1 = true := by decide
private theorem cert_c2AckOps :
    decodeMegaBlock 2 0x6b4 2 =
      some [(0x6b4, .imm .addi .x13 .x0 0x100, 4), (0x6b8, .evSet .x13, 2)] := by decide
private theorem cert_c2AckRet : checkJalrAt 2 0x6ba .x1 = true := by decide
private theorem cert_c2Pop17Init :
    decodeMegaBlock 2 0x6bc 1 = some [(0x6bc, .imm .addi .x11 .x0 8, 2)] := by decide
private theorem cert_c2Pop17Body :
    decodeMegaBlock 2 0x6be 4 = some (pop8LoopOps 0x6be 1) := by decide
private theorem cert_c2Pop17Br : checkBranchAt 2 0x6c6 1 .x11 .x0 (-8) 2 = true := by decide
private theorem cert_c2Pop17Ret : checkJalrAt 2 0x6c8 .x1 = true := by decide
private theorem cert_c2Push17Init :
    decodeMegaBlock 2 0x6cc 1 = some [(0x6cc, .imm .addi .x11 .x0 8, 2)] := by decide
private theorem cert_c2Push17Body :
    decodeMegaBlock 2 0x6ce 4 = some (push8LoopOps 0x6ce 1) := by decide
private theorem cert_c2Push17Br : checkBranchAt 2 0x6d6 1 .x11 .x0 (-8) 2 = true := by decide
private theorem cert_c2Push17Ret : checkJalrAt 2 0x6d8 .x1 = true := by decide
private theorem cert_c2Pop18A :
    decodeMegaBlock 2 0x6dc 4 = some (pop8UnrollAOps 0x6dc 2) := by decide
private theorem cert_c2Pop18B :
    decodeMegaBlock 2 0x6ec 4 = some (pop8UnrollBOps 0x6dc 2) := by decide
private theorem cert_c2Pop18Ret : checkJalrAt 2 0x6fc .x1 = true := by decide
private theorem cert_c2Push19A :
    decodeMegaBlock 2 0x700 5 = some (push8UnrollAOps 0x700 3) := by decide
private theorem cert_c2Push19B :
    decodeMegaBlock 2 0x714 4 = some (push8UnrollBOps 0x700 3) := by decide
private theorem cert_c2Push19Ret : checkJalrAt 2 0x720 .x1 = true := by decide

theorem c2_copy8_exec (c0 : CSt) (im0 : Imem) (dstPtr srcPtr ra : W32) (ws : L32)
    (hwsLen : ws.length = 8) (hpc : c0.pc = 0x674#32)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 2 im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = dstPtr) (h11 : getSReg c0 .x11 = srcPtr)
    (hs4 : srcPtr.toNat % 4 = 0) (hsHi : srcPtr.toNat + 32 ≤ 0x1000)
    (hsRead : readWords im0 srcPtr 8 = ws)
    (hdLo : megaImageBytes 2 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (hdisj : dstPtr = srcPtr ∨ dstPtr.toNat + 32 ≤ srcPtr.toNat ∨
      srcPtr.toNat + 32 ≤ dstPtr.toNat) :
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 2 im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = ws ∧
      ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 →
        getSReg c1 reg = getSReg c0 reg := by
  obtain ⟨c1, im1, hex, hrest⟩ :=
    generic_copy8_exec 2 0x674 cert_c2CopyInit cert_c2CopyBody cert_c2CopyBr cert_c2CopyRet
      (by decide) (by decide) (by decide) (by decide) (by decide)
      c0 im0 dstPtr srcPtr ra ws hwsLen hpc hnt hnp hld hra hraEv h10 h11
      hs4 hsHi hsRead hdLo hd4 hdHi hdisj
  exact ⟨_, c1, im1, by rw [commProj_append, commProj_cons_ite, commProj_copyWLoopTr]; rfl, hex,
    hrest⟩

theorem c2_wait_c3_exec (c0 : CSt) (im0 : Imem) (ra : W32)
    (hpc : c0.pc = 0x6a8#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) :
    ∃ tr c1,
      commProj tr = [.evWait 0x200#32, .evClr 0x200#24] ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => (∃ v, c = setSReg c1 .x13 v) ∧ im = im0) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      ∀ reg, reg ≠ .x27 → reg ≠ .x13 → getSReg c1 reg = getSReg c0 reg := by
  obtain ⟨c1, hex, hrest⟩ :=
    generic_waitEv_exec 2 0x6a8 0x200 0x200#24 (by decide) (by decide) (by decide)
      cert_c2WaitSet cert_c2WaitOp cert_c2WaitClr cert_c2WaitRet (by decide) (by decide) (by decide)
      c0 im0 ra hpc hnt hnp hld hra hraEv
  exact ⟨_, c1, rfl, hex, hrest⟩

theorem c2_ack_c3_exec (c0 : CSt) (im0 : Imem) (ra : W32)
    (hpc : c0.pc = 0x6b4#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) :
    ∃ tr c1,
      commProj tr = [.evSet 0x100#24] ∧
      CoreIoExec 2 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      ∀ reg, reg ≠ .x13 → getSReg c1 reg = getSReg c0 reg := by
  obtain ⟨c1, hex, hrest⟩ :=
    generic_ackEv_exec 2 0x6b4 0x100 0x100#24 (by decide) cert_c2AckOps cert_c2AckRet (by decide)
      c0 im0 ra hpc hnt hnp hld hra hraEv
  exact ⟨_, c1, rfl, hex, hrest⟩

theorem c2_pop8_x17_exec (c0 : CSt) (im0 : Imem) (dstPtr ra : W32) (ws : L32)
    (hwsLen : ws.length = 8) (hpc : c0.pc = 0x6bc#32)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 2 im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) (h10 : getSReg c0 .x10 = dstPtr)
    (hdLo : megaImageBytes 2 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000) :
    ∃ tr c1 im1,
      commProj tr = ws.map (.fifoPop 1) ∧
      CoreIoExec 2 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 2 im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = ws ∧
      ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x13 → getSReg c1 reg = getSReg c0 reg := by
  obtain ⟨c1, im1, hex, hrest⟩ :=
    generic_pop8_loop_exec 2 0x6bc 1 cert_c2Pop17Init cert_c2Pop17Body cert_c2Pop17Br
      cert_c2Pop17Ret (by decide) (by decide) (by decide) (by decide) (by decide)
      c0 im0 dstPtr ra ws hwsLen hpc hnt hnp hld hra hraEv h10 hdLo hd4 hdHi
  exact ⟨_, c1, im1,
    by rw [commProj_append, commProj_cons_ite, commProj_pop8LoopTr]
       simp only [BioIoOp.isComm, commProj, Bool.false_eq_true, ↓reduceIte,
         List.nil_append, List.append_nil],
    hex, hrest⟩

theorem c2_push8_x17_exec (c0 : CSt) (im0 : Imem) (srcPtr ra : W32) (ws : L32)
    (hwsLen : ws.length = 8) (hpc : c0.pc = 0x6cc#32)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 2 im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) (h10 : getSReg c0 .x10 = srcPtr)
    (hs4 : srcPtr.toNat % 4 = 0) (hsHi : srcPtr.toNat + 32 ≤ 0x1000)
    (hsRead : readWords im0 srcPtr 8 = ws) :
    ∃ tr c1,
      commProj tr = ws.map (.fifoPush 1) ∧
      CoreIoExec 2 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x13 → getSReg c1 reg = getSReg c0 reg := by
  obtain ⟨c1, hex, hrest⟩ :=
    generic_push8_loop_exec 2 0x6cc 1 cert_c2Push17Init cert_c2Push17Body cert_c2Push17Br
      cert_c2Push17Ret (by decide) (by decide) (by decide) (by decide) (by decide)
      c0 im0 srcPtr ra ws hwsLen hpc hnt hnp hld hra hraEv h10 hs4 hsHi hsRead
  exact ⟨_, c1,
    by rw [commProj_append, commProj_cons_ite, commProj_push8LoopTr]
       simp only [BioIoOp.isComm, commProj, Bool.false_eq_true, ↓reduceIte,
         List.nil_append, List.append_nil],
    hex, hrest⟩

theorem c2_pop8_x18_exec (c0 : CSt) (im0 : Imem) (dstPtr ra : W32) (ws : L32)
    (hwsLen : ws.length = 8) (hpc : c0.pc = 0x6dc#32)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 2 im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) (h10 : getSReg c0 .x10 = dstPtr)
    (hdLo : megaImageBytes 2 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000) :
    ∃ tr c1 im1,
      commProj tr = ws.map (.fifoPop 2) ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 2 im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = ws ∧
      ∀ reg, getSReg c1 reg = getSReg c0 reg :=
  generic_pop8_unrolled_exec 2 0x6dc 2 cert_c2Pop18A cert_c2Pop18B cert_c2Pop18Ret
    (by decide) (by decide) c0 im0 dstPtr ra ws hwsLen hpc hnt hnp hld hra hraEv h10 hdLo hd4 hdHi

theorem c2_push8_x19_exec (c0 : CSt) (im0 : Imem) (srcPtr ra : W32) (ws : L32)
    (hwsLen : ws.length = 8) (hpc : c0.pc = 0x700#32)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 2 im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) (h10 : getSReg c0 .x10 = srcPtr)
    (hs4 : srcPtr.toNat % 4 = 0) (hsHi : srcPtr.toNat + 32 ≤ 0x1000)
    (hsRead : readWords im0 srcPtr 8 = ws) :
    ∃ tr c1,
      commProj tr = ws.map (.fifoPush 3) ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      ∀ reg, reg ≠ .x13 → getSReg c1 reg = getSReg c0 reg :=
  generic_push8_unrolled_exec 2 0x700 3 cert_c2Push19A cert_c2Push19B cert_c2Push19Ret
    (by decide) (by decide) c0 im0 srcPtr ra ws hwsLen hpc hnt hnp hld hra hraEv h10 hs4 hsHi hsRead

/-! ## 2. `c2_lt8` (`0x684`): Exact 8-Limb Unsigned Comparison -/

@[irreducible] private noncomputable def stepC (c : CSt) (rd : Reg) (v : W32) (sz : Nat) : CSt :=
  { setSReg c rd v with pc := c.pc + w32 sz }
private theorem gr_x0 (c : CSt) : getSReg c .x0 = 0#32 := rfl
private theorem gr_same (c : CSt) {r : Reg} (hw : isWritableSReg r = true) (v : W32) (sz : Nat) :
    getSReg (stepC c r v sz) r = v := by
  unfold stepC
  rw [getSReg_with_pc, getSReg_setSReg_same c hw v]
private theorem gr_ne' (c : CSt) {r1 r2 : Reg} (hne : (r1 != r2) = true) (v : W32) (sz : Nat) :
    getSReg (stepC c r2 v sz) r1 = getSReg c r1 := by
  unfold stepC
  rw [getSReg_with_pc, getSReg_setSReg_ne c (Ne.symm (reg_bne_ne hne)) v]
private theorem gr_ne_last {c : CSt} {r1 r2 : Reg} {v v' : W32} {sz : Nat}
    (hne : r1 ≠ r2) (h : getSReg c r1 = v') : getSReg (stepC c r2 v sz) r1 = v' := by
  unfold stepC
  rw [getSReg_with_pc, getSReg_setSReg_ne c (Ne.symm hne) v, h]
private def isPureOp : MegaMiniOp → Bool
  | .bin _ _ _ _ | .imm _ _ _ _ | .nop => true
  | _ => false
private theorem pre_pure {cid : CoreId} {ops : List (Nat × MegaMiniOp × Nat)}
    (h : ops.all (fun p => isPureOp p.2.1) = true) :
    ∀ c im pops, MegaBlockPre cid ops c im pops := by
  induction ops with
  | nil =>
    intro _ _ _
    trivial
  | cons hd tl ih =>
    intro c im pops
    rcases hd with ⟨_, op, _⟩
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases op with
    | bin _ _ _ _ | imm _ _ _ _ | nop => exact ⟨trivial, ih h.2 _ _ _⟩
    | _ => cases h.1
private theorem pre_lw {cid : CoreId} {pc sz : Nat} {rd base : Reg} {ofs : Int64} {ofs32 : W32}
    {rest : List (Nat × MegaMiniOp × Nat)} {c : CSt} {im : Imem} {pops : L32} {bv : W32}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hloc : isLocalWordAddr (bv + ofs32))
    (hrest : ∀ v, MegaBlockPre cid rest (stepC c rd v sz) im pops) :
    MegaBlockPre cid ((pc, .lw rd base ofs, sz) :: rest) c im pops := by
  subst hb hofs
  have h := hrest (im.readWord ((getSReg c base + ofs.toBitVec.setWidth 32).extractLsb' 2 10))
  unfold stepC at h
  exact ⟨hloc, h⟩
private abbrev EvBlk (ops : List (Nat × MegaMiniOp × Nat)) (c : CSt) (im : Imem) (P : CSt → Prop) :
    Prop :=
  ∃ cF trF, evalMegaBlock ops c im [] = (cF, im, [], trF) ∧ commProj trF = [] ∧ P cF
private theorem ev_done {c : CSt} {im : Imem} {P : CSt → Prop} (hp : P c) : EvBlk [] c im P :=
  ⟨c, [], rfl, rfl, hp⟩
private theorem ev_bin {pc sz bop rd rs1 rs2 rest c im P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : evalMegaBinOp bop v1 v2 = v)
    (hrest : EvBlk rest (stepC c rd v sz) im P) :
    EvBlk ((pc, .bin bop rd rs1 rs2, sz) :: rest) c im P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst h1 h2 hv
  unfold stepC at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ im []
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem ev_add {pc sz rd rs1 rs2 rest c im P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : v1 + v2 = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im P) :
    EvBlk ((pc, .bin .add rd rs1 rs2, sz) :: rest) c im P := ev_bin h1 h2 hv hrest
private theorem ev_sub {pc sz rd rs1 rs2 rest c im P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : v1 - v2 = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im P) :
    EvBlk ((pc, .bin .sub rd rs1 rs2, sz) :: rest) c im P := ev_bin h1 h2 hv hrest
private theorem ev_sltu {pc sz rd rs1 rs2 rest c im P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2)
    (hv : (if v1.ult v2 then 1#32 else 0#32) = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im P) :
    EvBlk ((pc, .bin .sltu rd rs1 rs2, sz) :: rest) c im P := ev_bin h1 h2 hv hrest
private theorem ev_imm {pc sz iop rd rs1 imm rest c im P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : evalMegaImmOp c.pc iop v1 imm = v)
    (hrest : EvBlk rest (stepC c rd v sz) im P) :
    EvBlk ((pc, .imm iop rd rs1 imm, sz) :: rest) c im P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst h1 hv
  unfold stepC at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ im []
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem ev_addi {pc sz rd rs1 imm rest c im P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 + imm.toBitVec.setWidth 32 = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im P) :
    EvBlk ((pc, .imm .addi rd rs1 imm, sz) :: rest) c im P := ev_imm h1 hv hrest
private theorem ev_lw {pc sz rd base ofs ofs32 rest c im P bv v}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hv : im.readWord ((bv + ofs32).extractLsb' 2 10) = v)
    (hrest : EvBlk rest (stepC c rd v sz) im P) :
    EvBlk ((pc, .lw rd base ofs, sz) :: rest) c im P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst hb hofs hv
  unfold stepC at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ im []
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem run_blk {n pc : Nat} {pc' : W32} {ops : List (Nat × MegaMiniOp × Nat)}
    (hcert : decodeMegaBlock 2 pc n = some ops) {c0 : CSt} {im0 : Imem} {P : CSt → Prop}
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) (hpre : MegaBlockPre 2 ops c0 im0 [])
    (hpc' : w32 pc + w32 (blockBytes ops) = pc') (hev : EvBlk ops c0 im0 P) :
    ∃ cF trF, commProj trF = [] ∧
      CoreIoExec 2 trF (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cF ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      cF.pc = pc' ∧ cF.trapped = false ∧ cF.pendingWb = none ∧ P cF := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hev
  have hblk := coreIoExec_of_megaBlock 2 n pc ops hcert c0 im0 [] hpc hnt hnp hld hpre
  have hpcF := evalMegaBlock_pc ops c0 im0 []
  have htrF := (evalMegaBlock_trapped ops c0 im0 []).trans hnt
  have hnpF := (evalMegaBlock_pendingWb ops c0 im0 []).trans hnp
  rw [hr] at hblk hpcF htrF hnpF
  dsimp only at hblk hpcF htrF hnpF
  rw [hpc] at hpcF
  exact ⟨cF, trF, hcm, hblk, hpcF.trans hpc', htrF, hnpF, hp⟩

local macro "sreg" : tactic =>
  `(tactic| repeat first
    | exact gr_x0 _
    | apply (gr_ne' _ rfl _ _).trans
    | (apply gr_ne_last; focus assumption)
    | exact gr_same _ rfl _ _
    | assumption
    | rfl)

private noncomputable def c2LtInitOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x684, .imm .addi .x5 .x0 0, 2), (0x686, .imm .addi .x12 .x0 8, 2)]
private noncomputable def c2LtBodyAOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x688, .lw .x13 .x10 0, 2), (0x68a, .lw .x14 .x11 0, 2),
   (0x68c, .bin .sltu .x15 .x13 .x5, 4), (0x690, .bin .sub .x13 .x13 .x5, 4),
   (0x694, .bin .sltu .x5 .x13 .x14, 4)]
private noncomputable def c2LtBodyBOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x698, .bin .add .x5 .x5 .x15, 2), (0x69a, .imm .addi .x10 .x10 4, 2),
   (0x69c, .imm .addi .x11 .x11 4, 2), (0x69e, .imm .addi .x12 .x12 (-1), 2)]
private theorem cert_c2LtInit : decodeMegaBlock 2 0x684 2 = some c2LtInitOps := by decide
private theorem cert_c2LtBodyA : decodeMegaBlock 2 0x688 5 = some c2LtBodyAOps := by decide
private theorem cert_c2LtBodyB : decodeMegaBlock 2 0x698 4 = some c2LtBodyBOps := by decide
private theorem cert_c2LtBr : checkBranchAt 2 0x6a0 1 .x12 .x0 (-24) 2 = true := by decide
private theorem cert_c2LtEpi :
    decodeMegaBlock 2 0x6a2 1 = some [(0x6a2, .bin .add .x10 .x0 .x5, 2)] := by decide
private theorem cert_c2LtRet : checkJalrAt 2 0x6a4 .x1 = true := by decide

private theorem lt8_borrow_step (xi yi bin : W32) (hbin : bin = 0#32 ∨ bin = 1#32) :
    let b1 : W32 := if xi.ult bin then 1#32 else 0#32
    let b2 : W32 := if (xi - bin).ult yi then 1#32 else 0#32
    let bout := b2 + b1
    (bout = 0#32 ∨ bout = 1#32) ∧ (bout = 1#32 ↔ xi.toNat < yi.toNat + bin.toNat) := by
  dsimp only
  have h1 := bv32_sub_borrow xi bin
  have h2 := bv32_sub_borrow (xi - bin) yi
  rcases hbin with rfl | rfl
  · have hlt0 : xi.ult 0#32 = false := by
      unfold BitVec.ult
      simp [BitVec.toNat_ofNat]
    simp only [hlt0, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, BitVec.add_zero,
      show (0#32 : W32).toNat = 0 from rfl, Nat.add_zero] at h2 ⊢
    cases hb : xi.ult yi
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, true_or, true_and,
        show (0#32 : W32) ≠ 1#32 from by decide, false_iff, Nat.not_lt] at h2 ⊢
      have := (xi - yi).isLt
      lia
    · simp only [hb, ↓reduceIte, or_true, true_and, true_iff] at h2 ⊢
      have := (xi - yi).isLt
      lia
  · simp only [show (1#32 : W32).toNat = 1 from rfl] at h1 ⊢
    cases hb1 : xi.ult 1#32 <;> cases hb2 : (xi - 1#32).ult yi <;>
      simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
    · exact ⟨Or.inl rfl, ⟨fun h => absurd h (by decide), fun h => by lia⟩⟩
    · exact ⟨Or.inr rfl, ⟨fun _ => by have := (xi - 1#32 - yi).isLt; lia, fun _ => rfl⟩⟩
    · exact ⟨Or.inr rfl, ⟨fun _ => by have := (xi - 1#32).isLt; lia, fun _ => rfl⟩⟩
    · have := xi.isLt
      have := yi.isLt
      lia

theorem c2_lt8_exec (c0 : CSt) (im0 : Imem) (xPtr yPtr ra : W32) (xs ys : L32)
    (hxLen : xs.length = 8) (hyLen : ys.length = 8)
    (hpc : c0.pc = 0x684#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = xPtr) (h11 : getSReg c0 .x11 = yPtr)
    (hx4 : xPtr.toNat % 4 = 0) (hxHi : xPtr.toNat + 32 ≤ 0x1000) (hxRead : readWords im0 xPtr 8 =
      xs)
    (hy4 : yPtr.toNat % 4 = 0) (hyHi : yPtr.toNat + 32 ≤ 0x1000) (hyRead : readWords im0 yPtr 8 =
      ys) :
    ∃ tr c1,
      commProj tr = [] ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x10 = (if words32Nat xs < words32Nat ys then 1#32 else 0#32) ∧
      ∀ reg, reg ≠ .x5 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 →
        reg ≠ .x15 → getSReg c1 reg = getSReg c0 reg := by
  have hstep : ∀ (c : CSt) (xp yp xi yi bin : W32) (k : Nat), 1 ≤ k → k ≤ 8 →
      (bin = 0#32 ∨ bin = 1#32) →
      c.pc = 0x688#32 → c.trapped = false → c.pendingWb = none →
      getSReg c .x5 = bin → getSReg c .x10 = xp → getSReg c .x11 = yp →
      getSReg c .x12 = w32 k →
      isLocalWordAddr xp → im0.readWord (xp.extractLsb' 2 10) = xi →
      isLocalWordAddr yp → im0.readWord (yp.extractLsb' 2 10) = yi →
      let b1 : W32 := if xi.ult bin then 1#32 else 0#32
      let b2 : W32 := if (xi - bin).ult yi then 1#32 else 0#32
      let bout := b2 + b1
      ∃ tr c1,
        commProj tr = [] ∧
        CoreIoExec 2 tr (fun c' im' => c' = c ∧ im' = im0)
          (fun c' im' => c' = c1 ∧ im' = im0 ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
            MegaImemLoaded 2 im') ∧
        c1.pc = w32 (if k = 1 then 0x6a2 else 0x688) ∧
        c1.trapped = false ∧ c1.pendingWb = none ∧
        getSReg c1 .x5 = bout ∧ getSReg c1 .x10 = xp + 4#32 ∧ getSReg c1 .x11 = yp + 4#32 ∧
        getSReg c1 .x12 = w32 (k - 1) ∧
        ∀ reg, reg ≠ .x5 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 →
          reg ≠ .x15 → getSReg c1 reg = getSReg c reg := by
    intro c xp yp xi yi bin k hk1 hk8 _ hpc' hnt' hnp' h5' h10' h11' h12' hxL hxV hyL hyV
    dsimp only
    obtain ⟨cA, trA, hcmA, hblkA, hpcA, htrA, hnpA, h5A, h15A, hfrA⟩ :=
      run_blk (P := fun s =>
          getSReg s .x5 = (if (xi - bin).ult yi then 1#32 else 0#32) ∧
          getSReg s .x15 = (if xi.ult bin then 1#32 else 0#32) ∧
          ∀ r, r ≠ .x5 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → getSReg s r = getSReg c r)
        (pc' := 0x698#32) cert_c2LtBodyA hpc' hnt' hnp' hld
        (pre_lw h10' (i64w 0 0#32) (by rw [BitVec.add_zero]; exact hxL) fun _ =>
          pre_lw (by sreg) (i64w 0 0#32) (by rw [BitVec.add_zero]; exact hyL) fun _ =>
          pre_pure rfl _ _ _)
        (by decide) (by
          dsimp only [c2LtBodyAOps]
          apply ev_lw (v := xi) h10' (i64w 0 0#32) (by rw [BitVec.add_zero]; exact hxV)
          apply ev_lw (v := yi) (by sreg) (i64w 0 0#32) (by rw [BitVec.add_zero]; exact hyV)
          apply ev_sltu (by sreg) (by sreg)
          apply ev_sub (by sreg) (by sreg)
          apply ev_sltu (by sreg) (by sreg)
          apply ev_done
          exact ⟨by sreg, by sreg, fun r h5 h13 h14 h15 => by sreg⟩)
    have h10A := (hfrA .x10 (by decide) (by decide) (by decide) (by decide)).trans h10'
    have h11A := (hfrA .x11 (by decide) (by decide) (by decide) (by decide)).trans h11'
    have h12A := (hfrA .x12 (by decide) (by decide) (by decide) (by decide)).trans h12'
    obtain ⟨cB, trB, hcmB, hblkB, hpcB, htrB, hnpB, h5B, h10B, h11B, h12B, hfrB⟩ :=
      run_blk (P := fun s =>
          getSReg s .x5 = (if (xi - bin).ult yi then 1#32 else 0#32) +
            (if xi.ult bin then 1#32 else 0#32) ∧
          getSReg s .x10 = xp + 4#32 ∧ getSReg s .x11 = yp + 4#32 ∧
          getSReg s .x12 = w32 (k - 1) ∧
          ∀ r, r ≠ .x5 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → getSReg s r = getSReg cA r)
        (pc' := 0x6a0#32) cert_c2LtBodyB hpcA htrA hnpA hld (pre_pure rfl _ _ _) (by decide) (by
          dsimp only [c2LtBodyBOps]
          apply ev_add h5A h15A
          apply ev_addi (by sreg) (by rw [i64w 4 4#32])
          apply ev_addi (by sreg) (by rw [i64w 4 4#32])
          apply ev_addi (by sreg) (bv32_add_neg1 k hk1 (by lia))
          apply ev_done
          exact ⟨by sreg, by sreg, by sreg, by sreg, fun r h5 h10 h11 h12 => by sreg⟩)
    have hbrStep := coreIoExec_branch_tgt 2 0x6a0 1 .x12 .x0 (-24) 2 0x688#32 0x6a2#32
      cert_c2LtBr (by decide) (by decide) (by decide) cB im0 hpcB htrB hnpB hld
    have hcond : branchCond 1 (getSReg cB .x12) (getSReg cB .x0) = decide (k ≠ 1) := by
      rw [h12B]
      change (w32 (k - 1) != 0#32) = decide (k ≠ 1)
      by_cases hk : k = 1
      · subst hk
        decide
      · have hne : w32 (k - 1) ≠ 0#32 := by
          intro h0
          have := congrArg BitVec.toNat h0
          simp [BitVec.toNat_ofNat] at this
          lia
        simp [bne, beq_false_of_ne hne, hk]
    let npc := if branchCond 1 (getSReg cB .x12) (getSReg cB .x0) then 0x688#32 else 0x6a2#32
    refine ⟨_, { cB with pc := npc },
      by
        rw [commProj_append, commProj_append, hcmA, hcmB]
        rfl,
      (hblkA.trans (hblkB.conseq (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hbrStep.conseq (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
      by dsimp only [npc]; rw [hcond]; by_cases hk : k = 1 <;> simp [hk],
      htrB, hnpB, by rw [getSReg_with_pc]; exact h5B,
      by rw [getSReg_with_pc]; exact h10B, by rw [getSReg_with_pc]; exact h11B,
      by
        rw [getSReg_with_pc]
        exact h12B,
      fun reg h5n h10n h11n h12n h13n h14n h15n => by
        rw [getSReg_with_pc]
        exact (hfrB reg h5n h10n h11n h12n).trans (hfrA reg h5n h13n h14n h15n)⟩
  have hloop : ∀ (as bs : L32) (c : CSt) (xp yp bin : W32),
      1 ≤ as.length → as.length ≤ 8 → as.length = bs.length → (bin = 0#32 ∨ bin = 1#32) →
      c.pc = 0x688#32 → c.trapped = false → c.pendingWb = none →
      getSReg c .x5 = bin → getSReg c .x10 = xp → getSReg c .x11 = yp →
      getSReg c .x12 = w32 as.length →
      xp.toNat % 4 = 0 → xp.toNat + 4 * as.length ≤ 0x1000 → readWords im0 xp as.length = as →
      yp.toNat % 4 = 0 → yp.toNat + 4 * bs.length ≤ 0x1000 → readWords im0 yp bs.length = bs →
      ∃ tr c1,
        commProj tr = [] ∧
        CoreIoExec 2 tr (fun c' im' => c' = c ∧ im' = im0)
          (fun c' im' => c' = c1 ∧ im' = im0 ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
            MegaImemLoaded 2 im') ∧
        c1.pc = 0x6a2#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
        getSReg c1 .x5 =
          (if words32Nat as < words32Nat bs + bin.toNat then 1#32 else 0#32) ∧
        ∀ reg, reg ≠ .x5 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 →
          reg ≠ .x15 → getSReg c1 reg = getSReg c reg := by
    intro as
    induction as with
    | nil =>
      intro _ _ _ _ _ h1
      cases h1
    | cons xi xrest ih =>
      intro bs c xp yp bin h1 h8 heqL hbin hpc' hnt' hnp' h5' h10' h11' h12' hx4' hxHi' hxR' hy4'
        hyHi' hyR'
      cases bs with
      | nil => cases heqL
      | cons yi yrest =>
        simp only [List.length_cons] at h1 h8 heqL h12' hxHi' hxR' hyHi' hyR'
        rw [readWords_cons im0 xp xrest.length hxHi'] at hxR'
        rw [readWords_cons im0 yp yrest.length hyHi'] at hyR'
        injection hxR' with hxiV hxrestR
        injection hyR' with hyiV hyrestR
        obtain ⟨tr1, c1, hcm1, hex1, hpc1', hnt1, hnp1, h5_1, h10_1, h11_1, h12_1, hfr1⟩ :=
          hstep c xp yp xi yi bin (xrest.length + 1) (by lia) h8 hbin hpc' hnt' hnp'
            h5' h10' h11' h12' ⟨by lia, hx4'⟩ hxiV ⟨by lia, hy4'⟩ hyiV
        have hbor := lt8_borrow_step xi yi bin hbin
        dsimp only at hbor
        cases xrest with
        | nil =>
          cases yrest with
          | cons _ _ => cases heqL
          | nil =>
            simp only [List.length_nil, ↓reduceIte] at hpc1' ⊢
            have h5eq : getSReg c1 .x5 =
                (if words32Nat [xi] < words32Nat [yi] + bin.toNat then 1#32 else 0#32) := by
              rw [h5_1]
              simp only [words32Nat, Nat.mul_zero, Nat.add_zero]
              rcases hbor.1 with h0 | h1b
              · rw [h0]
                have hn : ¬ (xi.toNat < yi.toNat + bin.toNat) := fun hlt => by
                  have := hbor.2.mpr hlt
                  rw [h0] at this
                  exact absurd this (by decide)
                simp [hn]
              · rw [h1b]
                simp [hbor.2.mp h1b]
            exact ⟨tr1, c1, hcm1, hex1, hpc1', hnt1, hnp1, h5eq, hfr1⟩
        | cons x2 xrest2 =>
          cases yrest with
          | nil => cases heqL
          | cons y2 yrest2 =>
            simp only [List.length_cons] at hpc1' h12_1 h8 heqL hxHi' hyHi' hxrestR hyrestR
            have hne1 : xrest2.length + 1 + 1 ≠ 1 := by lia
            simp only [hne1, ↓reduceIte] at hpc1'
            have hx4N : (xp + 4#32).toNat = xp.toNat + 4 := w32_add_nat_eq xp 4 (by lia)
            have hy4N : (yp + 4#32).toNat = yp.toNat + 4 := w32_add_nat_eq yp 4 (by lia)
            obtain ⟨tr2, c2, hcm2, hex2, hpc2', hnt2, hnp2, h5_2, hfr2⟩ :=
              ih (y2 :: yrest2) c1 (xp + 4#32) (yp + 4#32) _ (by simp) (by simp; lia)
                (by simp; lia) hbor.1 hpc1' hnt1 hnp1 h5_1 h10_1 h11_1
                (by simpa [Nat.add_sub_cancel] using h12_1)
                (by lia) (by simp; lia) (by simpa using hxrestR)
                (by lia) (by simp; lia) (by simpa using hyrestR)
            have hiff : (words32Nat (x2 :: xrest2) < words32Nat (y2 :: yrest2) +
                ((if (xi - bin).ult yi then 1#32 else 0#32) +
                  if xi.ult bin then 1#32 else 0#32).toNat) ↔
                (words32Nat (xi :: x2 :: xrest2) < words32Nat (yi :: y2 :: yrest2) + bin.toNat) :=
                  by
              have := xi.isLt
              have := yi.isLt
              have : bin.toNat ≤ 1 := by rcases hbin with rfl | rfl <;> decide
              simp only [words32Nat_cons]
              rcases hbor.1 with h0 | h1b
              · rw [h0]
                have hn : ¬ (xi.toNat < yi.toNat + bin.toNat) := fun hlt => by
                  have := hbor.2.mpr hlt
                  rw [h0] at this
                  exact absurd this (by decide)
                simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero]
                lia
              · rw [h1b]
                have := hbor.2.mp h1b
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32)]
                lia
            refine ⟨tr1 ++ tr2, c2, by rw [commProj_append, hcm1, hcm2]; rfl,
              hex1.trans (hex2.conseq (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
              hpc2', hnt2, hnp2,
              by rw [h5_2, ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)],
              fun reg h5n h10n h11n h12n h13n h14n h15n =>
                (hfr2 reg h5n h10n h11n h12n h13n h14n h15n).trans
                  (hfr1 reg h5n h10n h11n h12n h13n h14n h15n)⟩
  obtain ⟨cI, trI, hcmI, hblkI, hpcI, htrI, hnpI, h5I, h12I, hfrI⟩ :=
    run_blk (P := fun s => getSReg s .x5 = 0#32 ∧ getSReg s .x12 = 8#32 ∧
        ∀ r, r ≠ .x5 → r ≠ .x12 → getSReg s r = getSReg c0 r)
      (pc' := 0x688#32) cert_c2LtInit hpc hnt hnp hld (pre_pure rfl _ _ _) (by decide) (by
        dsimp only [c2LtInitOps]
        apply ev_addi (gr_x0 _) (by rw [i64w 0 0#32, BitVec.zero_add])
        apply ev_addi (gr_x0 _) (by rw [i64w 8 8#32, BitVec.zero_add])
        apply ev_done
        exact ⟨by sreg, by sreg, fun r h5 h12 => by sreg⟩)
  obtain ⟨trL, cL, hcmL, hexL, hpcL, hntL, hnpL, h5L, hfrL⟩ :=
    hloop xs ys cI xPtr yPtr 0#32 (by lia) (by lia) (by lia) (Or.inl rfl)
      hpcI htrI hnpI h5I ((hfrI .x10 (by decide) (by decide)).trans h10)
      ((hfrI .x11 (by decide) (by decide)).trans h11) (by rw [hxLen]; exact h12I)
      hx4 (by lia) (by rw [hxLen]; exact hxRead) hy4 (by lia) (by rw [hyLen]; exact hyRead)
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero] at h5L
  obtain ⟨cE, trE, hcmE, hblkE, hpcE, htrE, hnpE, h10E, hfrE⟩ :=
    run_blk (P := fun s =>
        getSReg s .x10 = (if words32Nat xs < words32Nat ys then 1#32 else 0#32) ∧
        ∀ r, r ≠ .x10 → getSReg s r = getSReg cL r)
      (pc' := 0x6a4#32) cert_c2LtEpi hpcL hntL hnpL hld (pre_pure rfl _ _ _) (by decide) (by
        apply ev_add (gr_x0 _) h5L (BitVec.zero_add _)
        apply ev_done
        exact ⟨by sreg, fun r h10 => by sreg⟩)
  have hraE : getSReg cE .x1 = ra :=
    (hfrE .x1 (by decide)).trans
      ((hfrL .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans ((hfrI .x1 (by decide) (by decide)).trans hra))
  have hretStep := coreIoExec_jalr 2 0x6a4 .x1 cert_c2LtRet cE im0 hpcE htrE hnpE hld
    (by rw [hraE]; exact hraEv)
  refine ⟨_, { cE with pc := getSReg cE .x1 },
    by
      rw [commProj_append, commProj_append, commProj_append, hcmI, hcmL, hcmE]
      rfl,
    ((hblkI.trans (hexL.conseq (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblkE.conseq (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hretStep.conseq (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hraE, htrE, hnpE, by rw [getSReg_with_pc]; exact h10E,
    fun reg h5n h10n h11n h12n h13n h14n h15n => by
      rw [getSReg_with_pc]
      exact (hfrE reg h10n).trans
        ((hfrL reg h5n h10n h11n h12n h13n h14n h15n).trans (hfrI reg h5n h12n))⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
