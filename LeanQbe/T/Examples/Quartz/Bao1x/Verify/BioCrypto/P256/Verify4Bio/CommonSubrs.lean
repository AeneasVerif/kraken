/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.SharedFieldSubrs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.SyncKit

/-!
# Shared Loop/FIFO/Event Subroutines Across All 4 Cores (`P256.Verify4Bio.CommonSubrs`)

Generic `CoreIoExec` proofs (with `c0`/`im0`-independent traces and `CoreIoExec.of_pointwise`)
covering all 24 identical helper subroutines across Cores 0, 1, 2, and 3:
1. `generic_copyW_exec` & `generic_copy8_exec` (`c0_copy8`, `c1_copy8`, `c2_copy8`, `c3_copy_w`),
2. `generic_pop8_loop_exec` (`c2_pop8_x17`, `c3_pop8_x17`),
3. `generic_push8_loop_exec` (`c2_push8_x17`, `c3_push8_x17`),
4. `generic_pop8_unrolled_exec` (`c0_pop8_x16`, `c0_pop8_x19`, `c1_pop8_x19`, `c1_pop8_x16`,
   `c2_pop8_x18`),
5. `generic_push8_unrolled_exec` (`c0_push8_x16`, `c0_push8_x18`, `c1_push8_x16`, `c2_push8_x19`),
6. `generic_waitEv_exec` (`c0_wait_c1`, `c1_wait_c0`, `c2_wait_c3`, `c3_wait_c2`),
7. `generic_ackEv_exec` (`c0_ack_c1`, `c1_ack_c0`, `c2_ack_c3`, `c3_ack_c2`).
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

/-! ## 1. `CoreIoExec` Pointwise Lifting & State-Update Helpers -/

theorem CoreIoExec.false_pre (cid : CoreId) (tr : IoTr) (Q : CSt → Imem → Prop) :
    CoreIoExec cid tr (fun _ _ => False) Q := by
  induction tr with
  | nil => exact .nil fun _ _ h => False.elim h
  | cons _ _ ih => exact .step (fun _ _ _ h => False.elim h) ih

theorem CoreIoExec.of_pointwise {cid : CoreId} {tr : IoTr} {P Q : CSt → Imem → Prop}
    (h : ∀ c0 im0, P c0 im0 → CoreIoExec cid tr (fun c im => c = c0 ∧ im = im0) Q) :
    CoreIoExec cid tr P Q := by
  have h' : CoreIoExec cid tr
      (fun c im => ∃ p : CSt × Imem, P p.1 p.2 ∧ c = p.1 ∧ im = p.2) Q :=
    CoreIoExec.exists_elim fun p => by
      by_cases hp : P p.1 p.2
      · exact (h p.1 p.2 hp).conseq (fun _ _ h1 => h1.2) (fun _ _ hq => hq)
      · exact (CoreIoExec.false_pre cid tr Q).conseq (fun _ _ h1 => hp h1.1) (fun _ _ hq => hq)
  exact h'.conseq (fun c im hp => ⟨(c, im), hp, rfl, rfl⟩) (fun _ _ hq => hq)

theorem setSReg_with_pc (c : CSt) (r : Reg) (v npc : W32) :
    { setSReg c r v with pc := npc } = setSReg { c with pc := npc } r v := by
  cases c
  cases r <;> rfl

theorem with_pc_with_pc (c : CSt) (p1 p2 : W32) :
    { { c with pc := p1 } with pc := p2 } = { c with pc := p2 } := by
  cases c
  rfl

theorem setSReg_setSReg_same_x13 (c : CSt) (v1 v2 : W32) :
    setSReg (setSReg c .x13 v1) .x13 v2 = setSReg c .x13 v2 := by
  cases c
  simp only [setSReg]
  congr 1

theorem CoreIoExec.elim_x13 {cid : CoreId} {tr : IoTr} {c0 : CSt} {im0 : Imem}
    {Q : CSt → Imem → Prop}
    (h : ∀ v : W32, CoreIoExec cid tr (fun c im => c = setSReg c0 .x13 v ∧ im = im0) Q) :
    CoreIoExec cid tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0) Q :=
  (CoreIoExec.exists_elim (P := fun v c im => c = setSReg c0 .x13 v ∧ im = im0) h).conseq
    (fun _ _ ⟨⟨v, hc⟩, hi⟩ => ⟨v, hc, hi⟩) (fun _ _ hq => hq)

/-! ## 2. Generic Word-Copy Loop (`c0_copy8`, `c1_copy8`, `c2_copy8`, `c3_copy_w`) -/

noncomputable def copyWLoopOps (pc : Nat) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x0, .lw .x13 .x11 0, 2),
   (pc + 0x2, .sw .x13 .x10 0, 2),
   (pc + 0x4, .imm .addi .x10 .x10 4, 2),
   (pc + 0x6, .imm .addi .x11 .x11 4, 2),
   (pc + 0x8, .imm .addi .x12 .x12 (-1), 2)]

noncomputable def copyWLoopTr (pc : Nat) : Nat → IoTr
  | 0 => []
  | k + 1 =>
    [(w32 (pc + 0x0), .pure), (w32 (pc + 0x2), .pure), (w32 (pc + 0x4), .pure),
     (w32 (pc + 0x6), .pure), (w32 (pc + 0x8), .pure), (w32 (pc + 0xa), .pure)] ++
    copyWLoopTr pc k

theorem commProj_copyWLoopTr (pc : Nat) (k : Nat) : commProj (copyWLoopTr pc k) = [] := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [copyWLoopTr, commProj_append, ih]
    rfl

private theorem copyW_step_exec (cid : CoreId) (pc : Nat)
    (hblk : decodeMegaBlock cid pc 5 = some (copyWLoopOps pc))
    (hbr : checkBranchAt cid (pc + 0xa) 1 .x12 .x0 (-10) 2 = true)
    (hpc1 : w32 pc + 10#32 = w32 (pc + 0xa))
    (hpc2 : w32 (pc + 0xa) + 2#32 = w32 (pc + 0xc))
    (hpcBack : w32 (pc + 0xa) + (-10 : Int64).toBitVec.setWidth 32 = w32 pc)
    (hpcEv : w32 pc &&& ~~~1#32 = w32 pc)
    (c0 : CSt) (im0 : Imem) (dstPtr srcPtr val : W32) (k : Nat) (hk1 : 1 ≤ k) (hkB : k ≤ 64)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded cid im0)
    (h10 : getSReg c0 .x10 = dstPtr) (h11 : getSReg c0 .x11 = srcPtr)
    (h12 : getSReg c0 .x12 = w32 k)
    (hsrcLoc : isLocalWordAddr srcPtr) (hsrcVal : im0.readWord (srcPtr.extractLsb' 2 10) = val)
    (hdstStk : isMegaStackWordAddr cid dstPtr) :
    let im1 := im0.writeWord (dstPtr.extractLsb' 2 10) val
    ∃ c1,
      CoreIoExec cid
        [(w32 (pc + 0x0), .pure), (w32 (pc + 0x2), .pure), (w32 (pc + 0x4), .pure),
         (w32 (pc + 0x6), .pure), (w32 (pc + 0x8), .pure), (w32 (pc + 0xa), .pure)]
        (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded cid im) ∧
      c1.pc = w32 (if k = 1 then pc + 0xc else pc) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded cid im1 ∧
      getSReg c1 .x10 = dstPtr + 4#32 ∧ getSReg c1 .x11 = srcPtr + 4#32 ∧
      getSReg c1 .x12 = w32 (k - 1) ∧
      ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 →
        getSReg c1 reg = getSReg c0 reg := by
  dsimp only
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hpre : MegaBlockPre cid (copyWLoopOps pc) c0 im0 [] := by
    simp only [copyWLoopOps, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, h10, h11,
      i64w (0 : Int64) 0#32, BitVec.add_zero]
    exact ⟨hsrcLoc, hdstStk, trivial, trivial, trivial, trivial⟩
  let r := evalMegaBlock (copyWLoopOps pc) c0 im0 []
  have hrun0 := coreIoExec_of_megaBlock cid 5 pc (copyWLoopOps pc) hblk c0 im0 []
    hpc hnt hnp hld hpre
  dsimp only at hrun0
  let im1 := im0.writeWord (dstPtr.extractLsb' 2 10) val
  have him1 : r.2.1 = im1 := by
    simp only [r, copyWLoopOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, h10, h11,
      i64w (0 : Int64) 0#32, BitVec.add_zero, hsrcVal, im1]
  have hld1 : MegaImemLoaded cid im1 := megaImemLoaded_writeWord_stack hld hdstStk
  have hpcR : r.1.pc = w32 (pc + 0xa) := by
    rw [show r.1.pc = c0.pc + w32 (blockBytes (copyWLoopOps pc)) from evalMegaBlock_pc .., hpc]
    exact hpc1
  have htrR : r.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpR : r.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hregR : getSReg r.1 .x10 = dstPtr + 4#32 ∧ getSReg r.1 .x11 = srcPtr + 4#32 ∧
      getSReg r.1 .x12 = w32 (k - 1) := by
    simp only [r, copyWLoopOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, h10, h11, h12,
      i64w (4 : Int64) 4#32, bv32_add_neg1 k hk1 (by omega), and_self]
  have hfrR : ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 →
      getSReg r.1 reg = getSReg c0 reg := fun reg h10n h11n h12n h13n => by
    simp only [r, copyWLoopOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ne _ (Ne.symm h10n), getSReg_setSReg_ne _ (Ne.symm h11n),
      getSReg_setSReg_ne _ (Ne.symm h12n), getSReg_setSReg_ne _ (Ne.symm h13n)]
  have hbrStep := coreIoExec_branch_tgt cid (pc + 0xa) 1 .x12 .x0 (-10) 2 (w32 pc)
    (w32 (pc + 0xc)) hbr hpc2 hpcBack hpcEv r.1 im1 hpcR htrR hnpR hld1
  have hcond : branchCond 1 (getSReg r.1 .x12) (getSReg r.1 .x0) = decide (k ≠ 1) := by
    rw [hregR.2.2]
    change (w32 (k - 1) != 0#32) = decide (k ≠ 1)
    by_cases hk : k = 1
    · subst hk
      decide
    · have hne : w32 (k - 1) ≠ 0#32 := by
        intro h0
        have := congrArg BitVec.toNat h0
        simp [BitVec.toNat_ofNat] at this
        omega
      simp [bne, beq_false_of_ne hne, hk]
  let npc := if branchCond 1 (getSReg r.1 .x12) (getSReg r.1 .x0) then w32 pc else w32 (pc + 0xc)
  have hrun0' : CoreIoExec cid r.2.2.2 (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = r.1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded cid im) :=
    hrun0.conseq (fun _ _ h => h) (fun c im h => ⟨h.1, him1 ▸ h.2.1, h.2.2⟩)
  have hrun := hrun0'.trans (hbrStep.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
  refine ⟨{ r.1 with pc := npc }, hrun,
    by dsimp only [npc]; rw [hcond]; by_cases hk : k = 1 <;> simp [hk],
    htrR, hnpR, hld1,
    by rw [getSReg_with_pc]; exact hregR.1, by rw [getSReg_with_pc]; exact hregR.2.1,
    by rw [getSReg_with_pc]; exact hregR.2.2,
    fun reg h10n h11n h12n h13n => by rw [getSReg_with_pc]; exact hfrR reg h10n h11n h12n h13n⟩

theorem generic_copyW_exec (cid : CoreId) (pc : Nat)
    (hblk : decodeMegaBlock cid pc 5 = some (copyWLoopOps pc))
    (hbr : checkBranchAt cid (pc + 0xa) 1 .x12 .x0 (-10) 2 = true)
    (hret : checkJalrAt cid (pc + 0xc) .x1 = true)
    (hpc1 : w32 pc + 10#32 = w32 (pc + 0xa))
    (hpc2 : w32 (pc + 0xa) + 2#32 = w32 (pc + 0xc))
    (hpcBack : w32 (pc + 0xa) + (-10 : Int64).toBitVec.setWidth 32 = w32 pc)
    (hpcEv : w32 pc &&& ~~~1#32 = w32 pc)
    (c0 : CSt) (im0 : Imem) (dstPtr srcPtr ra : W32) (ws : L32)
    (hws1 : 1 ≤ ws.length) (hws64 : ws.length ≤ 64)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded cid im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = dstPtr) (h11 : getSReg c0 .x11 = srcPtr)
    (h12 : getSReg c0 .x12 = w32 ws.length)
    (hs4 : srcPtr.toNat % 4 = 0) (hsHi : srcPtr.toNat + 4 * ws.length ≤ 0x1000)
    (hsRead : readWords im0 srcPtr ws.length = ws)
    (hdLo : megaImageBytes cid ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 4 * ws.length ≤ 0x1000)
    (hdisj : dstPtr = srcPtr ∨ dstPtr.toNat + 4 * ws.length ≤ srcPtr.toNat ∨
      srcPtr.toNat + 4 * ws.length ≤ dstPtr.toNat) :
    ∃ c1 im1,
      CoreIoExec cid (copyWLoopTr pc ws.length ++ [(w32 (pc + 0xc), .pure)])
        (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded cid im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded cid im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + ws.length) ∧
      readWords im1 dstPtr ws.length = ws ∧
      ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 →
        getSReg c1 reg = getSReg c0 reg := by
  have hloop : ∀ (bs : L32) (c : CSt) (im : Imem) (dp sp : W32),
      1 ≤ bs.length → bs.length ≤ 64 →
      c.pc = w32 pc → c.trapped = false → c.pendingWb = none → MegaImemLoaded cid im →
      getSReg c .x10 = dp → getSReg c .x11 = sp → getSReg c .x12 = w32 bs.length →
      sp.toNat % 4 = 0 → sp.toNat + 4 * bs.length ≤ 0x1000 → readWords im sp bs.length = bs →
      megaImageBytes cid ≤ dp.toNat → dp.toNat % 4 = 0 → dp.toNat + 4 * bs.length ≤ 0x1000 →
      (dp = sp ∨ dp.toNat + 4 * bs.length ≤ sp.toNat ∨ sp.toNat + 4 * bs.length ≤ dp.toNat) →
      ∃ c' im',
        CoreIoExec cid (copyWLoopTr pc bs.length) (fun c1 im1 => c1 = c ∧ im1 = im)
          (fun c1 im1 => c1 = c' ∧ im1 = im' ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
            MegaImemLoaded cid im1) ∧
        c'.pc = w32 (pc + 0xc) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        MegaImemLoaded cid im' ∧
        imemAgreeOutside im im' (dp.toNat / 4) (dp.toNat / 4 + bs.length) ∧
        readWords im' dp bs.length = bs ∧
        ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 →
          getSReg c' reg = getSReg c reg := by
    intro bs
    induction bs with
    | nil => intro _ _ _ _ h1; cases h1
    | cons w rest ih =>
      intro c im dp sp h1 h64 hpc' hnt' hnp' hld' h10' h11' h12' hs4' hsHi' hsR' hdLo' hd4' hdHi'
        hdJ'
      simp only [List.length_cons] at h1 h64 h12' hsHi' hsR' hdHi' hdJ'
      rw [readWords_cons im sp rest.length hsHi'] at hsR'
      injection hsR' with hwVal hrestR
      obtain ⟨c1, hex1, hpc1', hnt1, hnp1, hld1, h10_1, h11_1, h12_1, hfr1⟩ :=
        copyW_step_exec cid pc hblk hbr hpc1 hpc2 hpcBack hpcEv c im dp sp w (rest.length + 1)
          (by omega) h64 hpc' hnt' hnp' hld' h10' h11' h12' ⟨by omega, hs4'⟩ hwVal
          ⟨hdLo', by omega, hd4'⟩
      let im1 := im.writeWord (dp.extractLsb' 2 10) w
      have hag1 : imemAgreeOutside im im1 (dp.toNat / 4) (dp.toNat / 4 + 1) :=
        imemAgreeOutside_writeWord_addr (by omega) (by omega) (by omega)
      cases rest with
      | nil =>
        simp only [List.length_nil, ↓reduceIte] at hpc1' ⊢
        have hrd1 : readWords im1 dp 1 = [w] := by
          rw [readWords_cons im1 dp 0 (by omega)]
          simp [readWords, im1, WordMem.readWord_writeWord_same]
        exact ⟨c1, im1, by simpa [copyWLoopTr] using hex1, hpc1', hnt1, hnp1, hld1, hag1, hrd1,
          hfr1⟩
      | cons w2 rest2 =>
        simp only [List.length_cons] at hpc1' h12_1 h64 hsHi' hdHi' hrestR hdJ'
        have hne1 : rest2.length + 1 + 1 ≠ 1 := by omega
        simp only [hne1, ↓reduceIte] at hpc1'
        have hd4Nat : (dp + 4#32).toNat = dp.toNat + 4 := w32_add_nat_eq dp 4 (by omega)
        have hs4Nat : (sp + 4#32).toNat = sp.toNat + 4 := w32_add_nat_eq sp 4 (by omega)
        have hrestR1 : readWords im1 (sp + 4#32) (rest2.length + 1) = w2 :: rest2 := by
          rw [← hrestR]
          apply readWords_eq_of_agreeOutside hag1 (by omega) (by omega)
          rcases hdJ' with rfl | hlt | hgt
          · exact Or.inr (by omega)
          · exact Or.inr (by omega)
          · exact Or.inl (by omega)
        obtain ⟨c2, im2, hex2, hpc2', hnt2, hnp2, hld2, hag2, hrd2, hfr2⟩ :=
          ih c1 im1 (dp + 4#32) (sp + 4#32) (by simp) (by simp; omega) hpc1' hnt1 hnp1 hld1
            h10_1 h11_1 (by simpa [Nat.add_sub_cancel] using h12_1)
            (by omega) (by simp; omega) (by simpa using hrestR1)
            (by omega) (by omega) (by simp; omega)
            (by simp only [List.length_cons, hd4Nat, hs4Nat]
                rcases hdJ' with rfl | hlt | hgt
                · exact Or.inl rfl
                · exact Or.inr (Or.inl (by omega))
                · exact Or.inr (Or.inr (by omega)))
        have hag12 : imemAgreeOutside im im2 (dp.toNat / 4)
            (dp.toNat / 4 + (rest2.length + 1 + 1)) :=
          imemAgreeOutside_trans
            (imemAgreeOutside_mono hag1 (Nat.le_refl _) (by omega))
            (imemAgreeOutside_mono hag2 (by omega) (by simp [hd4Nat]; omega))
        have hwEq : im2.readWord (dp.extractLsb' 2 10) = w := by
          have hi : (dp.extractLsb' 2 10).toNat < (dp + 4#32).toNat / 4 := by
            simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hd4Nat]
            omega
          rw [hag2 _ (Or.inl hi)]
          exact WordMem.readWord_writeWord_same _ _ _
        have hrd12 : readWords im2 dp (rest2.length + 1 + 1) = w :: w2 :: rest2 := by
          rw [readWords_cons im2 dp (rest2.length + 1) (by omega), hwEq]
          simpa using congrArg (w :: ·) hrd2
        refine ⟨c2, im2, hex1.trans (hex2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
          hpc2', hnt2, hnp2, hld2, hag12, hrd12,
          fun reg h10n h11n h12n h13n =>
            (hfr2 reg h10n h11n h12n h13n).trans (hfr1 reg h10n h11n h12n h13n)⟩
  obtain ⟨cL, im1, hexL, hpcL, hntL, hnpL, hld1, hag1, hrd1, hfrL⟩ :=
    hloop ws c0 im0 dstPtr srcPtr hws1 hws64 hpc hnt hnp hld h10 h11 h12 hs4 hsHi hsRead
      hdLo hd4 hdHi hdisj
  have hraL : getSReg cL .x1 = ra :=
    (hfrL .x1 (by decide) (by decide) (by decide) (by decide)).trans hra
  have hretStep := coreIoExec_jalr cid (pc + 0xc) .x1 hret cL im1 hpcL hntL hnpL hld1
    (by rw [hraL]; exact hraEv)
  refine ⟨{ cL with pc := getSReg cL .x1 }, im1,
    hexL.trans (hretStep.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hraL, hntL, hnpL, hld1, hag1, hrd1,
    fun reg h10n h11n h12n h13n => by rw [getSReg_with_pc]; exact hfrL reg h10n h11n h12n h13n⟩

theorem generic_copy8_exec (cid : CoreId) (pc : Nat)
    (hinit : decodeMegaBlock cid pc 1 = some [(pc, .imm .addi .x12 .x0 8, 2)])
    (hblk : decodeMegaBlock cid (pc + 2) 5 = some (copyWLoopOps (pc + 2)))
    (hbr : checkBranchAt cid (pc + 0xc) 1 .x12 .x0 (-10) 2 = true)
    (hret : checkJalrAt cid (pc + 0xe) .x1 = true)
    (hpc0 : w32 pc + 2#32 = w32 (pc + 2))
    (hpc1 : w32 (pc + 2) + 10#32 = w32 (pc + 0xc))
    (hpc2 : w32 (pc + 0xc) + 2#32 = w32 (pc + 0xe))
    (hpcBack : w32 (pc + 0xc) + (-10 : Int64).toBitVec.setWidth 32 = w32 (pc + 2))
    (hpcEv : w32 (pc + 2) &&& ~~~1#32 = w32 (pc + 2))
    (c0 : CSt) (im0 : Imem) (dstPtr srcPtr ra : W32) (ws : L32) (hwsLen : ws.length = 8)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded cid im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = dstPtr) (h11 : getSReg c0 .x11 = srcPtr)
    (hs4 : srcPtr.toNat % 4 = 0) (hsHi : srcPtr.toNat + 32 ≤ 0x1000)
    (hsRead : readWords im0 srcPtr 8 = ws)
    (hdLo : megaImageBytes cid ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (hdisj : dstPtr = srcPtr ∨ dstPtr.toNat + 32 ≤ srcPtr.toNat ∨
      srcPtr.toNat + 32 ≤ dstPtr.toNat) :
    ∃ c1 im1,
      CoreIoExec cid ((w32 pc, .pure) :: copyWLoopTr (pc + 2) 8 ++ [(w32 (pc + 0xe), .pure)])
        (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded cid im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded cid im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = ws ∧
      ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 →
        getSReg c1 reg = getSReg c0 reg := by
  have hw12 : isWritableSReg .x12 = true := by decide
  let initOps : List (Nat × MegaMiniOp × Nat) := [(pc, .imm .addi .x12 .x0 8, 2)]
  let r0 := evalMegaBlock initOps c0 im0 []
  have hrun0 := coreIoExec_of_megaBlock cid 1 pc initOps hinit c0 im0 [] hpc hnt hnp hld
    (by simp [initOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hrun0
  have hpc0' : r0.1.pc = w32 (pc + 2) := by
    rw [show r0.1.pc = c0.pc + w32 (blockBytes initOps) from evalMegaBlock_pc .., hpc]
    exact hpc0
  have htr0 : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnp0 : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have h12_0 : getSReg r0.1 .x12 = 8#32 := by
    simp only [r0, initOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw12, ↓reduceIte, show getSReg c0 .x0 = 0#32 from rfl, BitVec.zero_add,
      i64w (8 : Int64) 8#32]
  have hfr0 : ∀ reg, reg ≠ .x12 → getSReg r0.1 reg = getSReg c0 reg := fun reg hne => by
    simp only [r0, initOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ne _ (Ne.symm hne)]
  obtain ⟨c1, im1, hex1, hpc1', hnt1, hnp1, hld1, hag1, hrd1, hfr1⟩ :=
    generic_copyW_exec cid (pc + 2) hblk hbr hret hpc1 hpc2 hpcBack hpcEv r0.1 im0
      dstPtr srcPtr ra ws (by omega) (by omega) hpc0' htr0 hnp0 hld
      ((hfr0 .x1 (by decide)).trans hra) hraEv ((hfr0 .x10 (by decide)).trans h10)
      ((hfr0 .x11 (by decide)).trans h11) (by rw [hwsLen]; exact h12_0)
      hs4 (by omega) (by rw [hwsLen]; exact hsRead) hdLo hd4 (by omega)
      (by rw [hwsLen]; exact hdisj)
  rw [hwsLen] at hex1 hag1 hrd1
  exact ⟨c1, im1, hrun0.trans (hex1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hpc1', hnt1, hnp1, hld1, hag1, hrd1,
    fun reg h10n h11n h12n h13n => (hfr1 reg h10n h11n h12n h13n).trans (hfr0 reg h12n)⟩

/-! ## 3. Generic 8-Word Loop FIFO Pop/Push (`c2_pop8_x17`, `c2_push8_x17`, `c3_pop8_x17`,
`c3_push8_x17`) -/

noncomputable def pop8LoopOps (pc : Nat) (fid : FifoId) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x0, .fifoPop .x13 fid, 2),
   (pc + 0x2, .sw .x13 .x10 0, 2),
   (pc + 0x4, .imm .addi .x10 .x10 4, 2),
   (pc + 0x6, .imm .addi .x11 .x11 (-1), 2)]

noncomputable def pop8LoopTr (pc : Nat) (fid : FifoId) : L32 → IoTr
  | [] => []
  | w :: rest =>
    [(w32 (pc + 0x0), .fifoPop fid w), (w32 (pc + 0x2), .pure),
     (w32 (pc + 0x4), .pure), (w32 (pc + 0x6), .pure), (w32 (pc + 0x8), .pure)] ++
    pop8LoopTr pc fid rest

theorem commProj_pop8LoopTr (pc : Nat) (fid : FifoId) (ws : L32) :
    commProj (pop8LoopTr pc fid ws) = ws.map (.fifoPop fid) := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    rw [pop8LoopTr, commProj_append, ih]
    rfl

theorem generic_pop8_loop_exec (cid : CoreId) (pc : Nat) (fid : FifoId)
    (hinit : decodeMegaBlock cid pc 1 = some [(pc, .imm .addi .x11 .x0 8, 2)])
    (hblk : decodeMegaBlock cid (pc + 2) 4 = some (pop8LoopOps (pc + 2) fid))
    (hbr : checkBranchAt cid (pc + 0xa) 1 .x11 .x0 (-8) 2 = true)
    (hret : checkJalrAt cid (pc + 0xc) .x1 = true)
    (hpc0 : w32 pc + 2#32 = w32 (pc + 2))
    (hpc1 : w32 (pc + 2) + 8#32 = w32 (pc + 0xa))
    (hpc2 : w32 (pc + 0xa) + 2#32 = w32 (pc + 0xc))
    (hpcBack : w32 (pc + 0xa) + (-8 : Int64).toBitVec.setWidth 32 = w32 (pc + 2))
    (hpcEv : w32 (pc + 2) &&& ~~~1#32 = w32 (pc + 2))
    (c0 : CSt) (im0 : Imem) (dstPtr ra : W32) (ws : L32) (hwsLen : ws.length = 8)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded cid im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = dstPtr)
    (hdLo : megaImageBytes cid ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000) :
    ∃ c1 im1,
      CoreIoExec cid ((w32 pc, .pure) :: pop8LoopTr (pc + 2) fid ws ++ [(w32 (pc + 0xc), .pure)])
        (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded cid im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded cid im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = ws ∧
      ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x13 → getSReg c1 reg = getSReg c0 reg := by
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hstep : ∀ (c : CSt) (im : Imem) (dp w : W32) (k : Nat), 1 ≤ k → k ≤ 8 →
      c.pc = w32 (pc + 2) → c.trapped = false → c.pendingWb = none → MegaImemLoaded cid im →
      getSReg c .x10 = dp → getSReg c .x11 = w32 k → isMegaStackWordAddr cid dp →
      let im1 := im.writeWord (dp.extractLsb' 2 10) w
      ∃ c1,
        CoreIoExec cid
          [(w32 (pc + 2 + 0x0), .fifoPop fid w), (w32 (pc + 2 + 0x2), .pure),
           (w32 (pc + 2 + 0x4), .pure), (w32 (pc + 2 + 0x6), .pure), (w32 (pc + 0xa), .pure)]
          (fun c' im' => (∃ v, c' = setSReg c .x13 v) ∧ im' = im)
          (fun c' im' => c' = c1 ∧ im' = im1 ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
            MegaImemLoaded cid im') ∧
        c1.pc = w32 (if k = 1 then pc + 0xc else pc + 2) ∧
        c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded cid im1 ∧
        getSReg c1 .x10 = dp + 4#32 ∧ getSReg c1 .x11 = w32 (k - 1) ∧
        ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x13 → getSReg c1 reg = getSReg c reg := by
    intro c im dp w k hk1 hk8 hpc' hnt' hnp' hld' h10' h11' hstk
    dsimp only
    let r0 := evalMegaBlock (pop8LoopOps (pc + 2) fid) c im [w]
    let im1 := im.writeWord (dp.extractLsb' 2 10) w
    have hld1 : MegaImemLoaded cid im1 := megaImemLoaded_writeWord_stack hld' hstk
    have hpcR : r0.1.pc = w32 (pc + 0xa) := by
      rw [show r0.1.pc = c.pc + w32 (blockBytes (pop8LoopOps (pc +
        2) fid)) from evalMegaBlock_pc .., hpc']
      exact hpc1
    have htrR : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt'
    have hnpR : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp'
    have hregR : getSReg r0.1 .x10 = dp + 4#32 ∧ getSReg r0.1 .x11 = w32 (k - 1) := by
      simp only [r0, pop8LoopOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw13,
        reduceCtorEq, ↓reduceIte, h10', h11', i64w (4 : Int64) 4#32,
        bv32_add_neg1 k hk1 (by omega), and_self]
    have hfrR : ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x13 → getSReg r0.1 reg = getSReg c reg :=
      fun reg h10n h11n h13n => by
        simp only [r0, pop8LoopOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_ne _ (Ne.symm h10n), getSReg_setSReg_ne _ (Ne.symm h11n),
          getSReg_setSReg_ne _ (Ne.symm h13n)]
    have hblkAny : CoreIoExec cid r0.2.2.2
        (fun c' im' => (∃ v, c' = setSReg c .x13 v) ∧ im' = im)
        (fun c' im' => c' = r0.1 ∧ im' = im1 ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          MegaImemLoaded cid im') := by
      apply CoreIoExec.elim_x13
      intro v
      have hpcV : (setSReg c .x13 v).pc = w32 (pc + 2) := (setSReg_pc ..).trans hpc'
      have htrV : (setSReg c .x13 v).trapped = false := (setSReg_trapped ..).trans hnt'
      have hnpV : (setSReg c .x13 v).pendingWb = none := (setSReg_pendingWb ..).trans hnp'
      have h10V : getSReg (setSReg c .x13 v) .x10 = dp :=
        (getSReg_setSReg_ne c (by decide) v).trans h10'
      have hpreV : MegaBlockPre cid (pop8LoopOps (pc + 2) fid) (setSReg c .x13 v) im [w] := by
        simp only [pop8LoopOps, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, h10',
          i64w (0 : Int64) 0#32, BitVec.add_zero, ne_eq, List.cons_ne_nil, not_false_eq_true]
        exact ⟨trivial, hstk, trivial, trivial, trivial⟩
      have hrunV := coreIoExec_of_megaBlock cid 4 (pc + 2) (pop8LoopOps (pc + 2) fid) hblk
        (setSReg c .x13 v) im [w] hpcV htrV hnpV hld' hpreV
      dsimp only at hrunV
      have heq1 : (evalMegaBlock (pop8LoopOps (pc + 2) fid) (setSReg c .x13 v) im [w]).1 = r0.1 :=
        by
        dsimp only [r0, pop8LoopOps, evalMegaBlock, execMegaMini, List.headD, List.tail_cons]
        rw [setSReg_setSReg_same_x13, setSReg_pc]
      have heq2 : (evalMegaBlock (pop8LoopOps (pc + 2) fid) (setSReg c .x13 v) im [w]).2.1 = im1 :=
        by
        simp only [pop8LoopOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, h10',
          i64w (0 : Int64) 0#32, BitVec.add_zero, List.headD, im1]
      have hrunV' : CoreIoExec cid r0.2.2.2 (fun c' im' => c' = setSReg c .x13 v ∧ im' = im)
          (fun c' im' => c' = r0.1 ∧ im' = im1 ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
            MegaImemLoaded cid im') :=
        hrunV.conseq (fun _ _ h => h) (fun c' im' h => ⟨heq1 ▸ h.1, heq2 ▸ h.2.1, h.2.2⟩)
      exact hrunV'
    have hbrStep := coreIoExec_branch_tgt cid (pc + 0xa) 1 .x11 .x0 (-8) 2 (w32 (pc + 2))
      (w32 (pc + 0xc)) hbr hpc2 hpcBack hpcEv r0.1 im1 hpcR htrR hnpR hld1
    have hcond : branchCond 1 (getSReg r0.1 .x11) (getSReg r0.1 .x0) = decide (k ≠ 1) := by
      rw [hregR.2]
      change (w32 (k - 1) != 0#32) = decide (k ≠ 1)
      by_cases hk : k = 1
      · subst hk; decide
      · have hne : w32 (k - 1) ≠ 0#32 := by
          intro h0; have := congrArg BitVec.toNat h0; simp [BitVec.toNat_ofNat] at this; omega
        simp [bne, beq_false_of_ne hne, hk]
    let npc := if branchCond 1 (getSReg r0.1 .x11) (getSReg r0.1 .x0) then w32 (pc + 2)
      else w32 (pc + 0xc)
    have htrEq : r0.2.2.2 ++ [(w32 (pc + 0xa), .pure)] =
        [(w32 (pc + 2 + 0x0), .fifoPop fid w), (w32 (pc + 2 + 0x2), .pure),
         (w32 (pc + 2 + 0x4), .pure), (w32 (pc + 2 + 0x6), .pure), (w32 (pc + 0xa), .pure)] := rfl
    refine ⟨{ r0.1 with pc := npc },
      htrEq ▸ hblkAny.trans (hbrStep.conseq (fun c' im' h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
      by dsimp only [npc]; rw [hcond]; by_cases hk : k = 1 <;> simp [hk],
      htrR, hnpR, hld1, by rw [getSReg_with_pc]; exact hregR.1,
      by rw [getSReg_with_pc]; exact hregR.2,
      fun reg h10n h11n h13n => by rw [getSReg_with_pc]; exact hfrR reg h10n h11n h13n⟩
  have hloop : ∀ (bs : L32) (c : CSt) (im : Imem) (dp : W32),
      1 ≤ bs.length → bs.length ≤ 8 →
      c.pc = w32 (pc + 2) → c.trapped = false → c.pendingWb = none → MegaImemLoaded cid im →
      getSReg c .x10 = dp → getSReg c .x11 = w32 bs.length →
      megaImageBytes cid ≤ dp.toNat → dp.toNat % 4 = 0 → dp.toNat + 4 * bs.length ≤ 0x1000 →
      ∃ c' im',
        CoreIoExec cid (pop8LoopTr (pc + 2) fid bs)
          (fun c1 im1 => (∃ v, c1 = setSReg c .x13 v) ∧ im1 = im)
          (fun c1 im1 => c1 = c' ∧ im1 = im' ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
            MegaImemLoaded cid im1) ∧
        c'.pc = w32 (pc + 0xc) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        MegaImemLoaded cid im' ∧
        imemAgreeOutside im im' (dp.toNat / 4) (dp.toNat / 4 + bs.length) ∧
        readWords im' dp bs.length = bs ∧
        ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x13 → getSReg c' reg = getSReg c reg := by
    intro bs
    induction bs with
    | nil => intro _ _ _ h1; cases h1
    | cons w rest ih =>
      intro c im dp h1 h8 hpc' hnt' hnp' hld' h10' h11' hdLo' hd4' hdHi'
      simp only [List.length_cons] at h1 h8 h11' hdHi'
      obtain ⟨c1, hex1, hpc1', hnt1, hnp1, hld1, h10_1, h11_1, hfr1⟩ :=
        hstep c im dp w (rest.length + 1) (by omega) h8 hpc' hnt' hnp' hld' h10' h11'
          ⟨hdLo', by omega, hd4'⟩
      let im1 := im.writeWord (dp.extractLsb' 2 10) w
      have hag1 : imemAgreeOutside im im1 (dp.toNat / 4) (dp.toNat / 4 + 1) :=
        imemAgreeOutside_writeWord_addr (by omega) (by omega) (by omega)
      cases rest with
      | nil =>
        simp only [List.length_nil, pop8LoopTr, List.append_nil, ↓reduceIte] at hpc1' ⊢
        have hrd1 : readWords im1 dp 1 = [w] := by
          rw [readWords_cons im1 dp 0 (by omega)]
          simp [readWords, im1, WordMem.readWord_writeWord_same]
        exact ⟨c1, im1, hex1, hpc1', hnt1, hnp1, hld1, hag1, hrd1, hfr1⟩
      | cons w2 rest2 =>
        simp only [List.length_cons] at hpc1' h11_1 h8 hdHi'
        have hne1 : rest2.length + 1 + 1 ≠ 1 := by omega
        simp only [hne1, ↓reduceIte] at hpc1'
        have hd4Nat : (dp + 4#32).toNat = dp.toNat + 4 := w32_add_nat_eq dp 4 (by omega)
        obtain ⟨c2, im2, hex2, hpc2', hnt2, hnp2, hld2, hag2, hrd2, hfr2⟩ :=
          ih c1 im1 (dp + 4#32) (by simp) (by simp; omega) hpc1' hnt1 hnp1 hld1
            h10_1 (by simpa [Nat.add_sub_cancel] using h11_1)
            (by omega) (by omega) (by simp; omega)
        have hself13 : ∀ c : CSt, c = setSReg c .x13 (getSReg c .x13) := fun c => by
          cases c; simp only [setSReg, getSReg]; congr 1
        have hag12 : imemAgreeOutside im im2 (dp.toNat / 4)
            (dp.toNat / 4 + (rest2.length + 1 + 1)) :=
          imemAgreeOutside_trans
            (imemAgreeOutside_mono hag1 (Nat.le_refl _) (by omega))
            (imemAgreeOutside_mono hag2 (by omega) (by simp [hd4Nat]; omega))
        have hwEq : im2.readWord (dp.extractLsb' 2 10) = w := by
          have hi : (dp.extractLsb' 2 10).toNat < (dp + 4#32).toNat / 4 := by
            simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hd4Nat]
            omega
          rw [hag2 _ (Or.inl hi)]
          exact WordMem.readWord_writeWord_same _ _ _
        have hrd12 : readWords im2 dp (rest2.length + 1 + 1) = w :: w2 :: rest2 := by
          rw [readWords_cons im2 dp (rest2.length + 1) (by omega), hwEq]
          simpa using congrArg (w :: ·) hrd2
        refine ⟨c2, im2,
          hex1.trans (hex2.conseq (fun c' im' h => ⟨⟨getSReg c1 .x13, h.1.trans (hself13 c1)⟩,
            h.2.1⟩)
            (fun _ _ h => h)),
          hpc2', hnt2, hnp2, hld2, hag12, hrd12,
          fun reg h10n h11n h13n => (hfr2 reg h10n h11n h13n).trans (hfr1 reg h10n h11n h13n)⟩
  let initOps : List (Nat × MegaMiniOp × Nat) := [(pc, .imm .addi .x11 .x0 8, 2)]
  let rInit := evalMegaBlock initOps c0 im0 []
  have hpcI : rInit.1.pc = w32 (pc + 2) := by
    rw [show rInit.1.pc = c0.pc + w32 (blockBytes initOps) from evalMegaBlock_pc .., hpc]
    exact hpc0
  have htrI : rInit.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpI : rInit.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have h11I : getSReg rInit.1 .x11 = 8#32 := by
    simp only [rInit, initOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw11, ↓reduceIte, show getSReg c0 .x0 = 0#32 from rfl, BitVec.zero_add,
      i64w (8 : Int64) 8#32]
  have hfrI : ∀ reg, reg ≠ .x11 → getSReg rInit.1 reg = getSReg c0 reg := fun reg hne => by
    simp only [rInit, initOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ne _ (Ne.symm hne)]
  have hinitAny : CoreIoExec cid [(w32 pc, .pure)]
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg rInit.1 .x13 v) ∧ im = im0) := by
    apply CoreIoExec.elim_x13
    intro v
    have hrunV := coreIoExec_of_megaBlock cid 1 pc initOps hinit (setSReg c0 .x13 v) im0 []
      ((setSReg_pc ..).trans hpc) ((setSReg_trapped ..).trans hnt)
      ((setSReg_pendingWb ..).trans hnp) hld (by simp [initOps, MegaBlockPre, MegaMiniPre])
    dsimp only at hrunV
    have hcomm : (evalMegaBlock initOps (setSReg c0 .x13 v) im0 []).1 = setSReg rInit.1 .x13 v := by
      cases c0
      simp only [rInit, initOps, evalMegaBlock, execMegaMini, evalMegaImmOp, setSReg, getSReg]
      congr 1
    have hrunV' : CoreIoExec cid [(w32 pc, .pure)]
        (fun c im => c = setSReg c0 .x13 v ∧ im = im0)
        (fun c im => (∃ v, c = setSReg rInit.1 .x13 v) ∧ im = im0) :=
      hrunV.conseq (fun _ _ h => h) (fun c im h => ⟨⟨v, hcomm ▸ h.1⟩, h.2.1⟩)
    exact hrunV'
  obtain ⟨cL, im1, hexL, hpcL, hntL, hnpL, hld1, hag1, hrd1, hfrL⟩ :=
    hloop ws rInit.1 im0 dstPtr (by omega) (by omega) hpcI htrI hnpI hld
      ((hfrI .x10 (by decide)).trans h10) (by rw [hwsLen]; exact h11I) hdLo hd4 (by omega)
  have hraL : getSReg cL .x1 = ra :=
    (hfrL .x1 (by decide) (by decide) (by decide)).trans ((hfrI .x1 (by decide)).trans hra)
  have hretStep := coreIoExec_jalr cid (pc + 0xc) .x1 hret cL im1 hpcL hntL hnpL hld1
    (by rw [hraL]; exact hraEv)
  rw [hwsLen] at hag1 hrd1
  refine ⟨{ cL with pc := getSReg cL .x1 }, im1,
    (hinitAny.trans hexL).trans (hretStep.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hraL, hntL, hnpL, hld1, hag1, hrd1,
    fun reg h10n h11n h13n => by
      rw [getSReg_with_pc]
      exact (hfrL reg h10n h11n h13n).trans (hfrI reg h11n)⟩

noncomputable def push8LoopOps (pc : Nat) (fid : FifoId) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x0, .lw .x13 .x10 0, 2),
   (pc + 0x2, .fifoPush fid .x13, 2),
   (pc + 0x4, .imm .addi .x10 .x10 4, 2),
   (pc + 0x6, .imm .addi .x11 .x11 (-1), 2)]

noncomputable def push8LoopTr (pc : Nat) (fid : FifoId) : L32 → IoTr
  | [] => []
  | w :: rest =>
    [(w32 (pc + 0x0), .pure), (w32 (pc + 0x2), .fifoPush fid w),
     (w32 (pc + 0x4), .pure), (w32 (pc + 0x6), .pure), (w32 (pc + 0x8), .pure)] ++
    push8LoopTr pc fid rest

theorem commProj_push8LoopTr (pc : Nat) (fid : FifoId) (ws : L32) :
    commProj (push8LoopTr pc fid ws) = ws.map (.fifoPush fid) := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    rw [push8LoopTr, commProj_append, ih]
    rfl

theorem generic_push8_loop_exec (cid : CoreId) (pc : Nat) (fid : FifoId)
    (hinit : decodeMegaBlock cid pc 1 = some [(pc, .imm .addi .x11 .x0 8, 2)])
    (hblk : decodeMegaBlock cid (pc + 2) 4 = some (push8LoopOps (pc + 2) fid))
    (hbr : checkBranchAt cid (pc + 0xa) 1 .x11 .x0 (-8) 2 = true)
    (hret : checkJalrAt cid (pc + 0xc) .x1 = true)
    (hpc0 : w32 pc + 2#32 = w32 (pc + 2))
    (hpc1 : w32 (pc + 2) + 8#32 = w32 (pc + 0xa))
    (hpc2 : w32 (pc + 0xa) + 2#32 = w32 (pc + 0xc))
    (hpcBack : w32 (pc + 0xa) + (-8 : Int64).toBitVec.setWidth 32 = w32 (pc + 2))
    (hpcEv : w32 (pc + 2) &&& ~~~1#32 = w32 (pc + 2))
    (c0 : CSt) (im0 : Imem) (srcPtr ra : W32) (ws : L32) (hwsLen : ws.length = 8)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded cid im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = srcPtr)
    (hs4 : srcPtr.toNat % 4 = 0) (hsHi : srcPtr.toNat + 32 ≤ 0x1000)
    (hsRead : readWords im0 srcPtr 8 = ws) :
    ∃ c1,
      CoreIoExec cid ((w32 pc, .pure) :: push8LoopTr (pc + 2) fid ws ++ [(w32 (pc + 0xc), .pure)])
        (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded cid im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x13 → getSReg c1 reg = getSReg c0 reg := by
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hstep : ∀ (c : CSt) (sp w : W32) (k : Nat), 1 ≤ k → k ≤ 8 →
      c.pc = w32 (pc + 2) → c.trapped = false → c.pendingWb = none →
      getSReg c .x10 = sp → getSReg c .x11 = w32 k →
      isLocalWordAddr sp → im0.readWord (sp.extractLsb' 2 10) = w →
      ∃ c1,
        CoreIoExec cid
          [(w32 (pc + 2 + 0x0), .pure), (w32 (pc + 2 + 0x2), .fifoPush fid w),
           (w32 (pc + 2 + 0x4), .pure), (w32 (pc + 2 + 0x6), .pure), (w32 (pc + 0xa), .pure)]
          (fun c' im' => (∃ v, c' = setSReg c .x13 v) ∧ im' = im0)
          (fun c' im' => c' = c1 ∧ im' = im0 ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
            MegaImemLoaded cid im') ∧
        c1.pc = w32 (if k = 1 then pc + 0xc else pc + 2) ∧
        c1.trapped = false ∧ c1.pendingWb = none ∧
        getSReg c1 .x10 = sp + 4#32 ∧ getSReg c1 .x11 = w32 (k - 1) ∧
        ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x13 → getSReg c1 reg = getSReg c reg := by
    intro c sp w k hk1 hk8 hpc' hnt' hnp' h10' h11' hloc hwVal
    let r0 := evalMegaBlock (push8LoopOps (pc + 2) fid) c im0 []
    have hpcR : r0.1.pc = w32 (pc + 0xa) := by
      rw [show r0.1.pc = c.pc + w32 (blockBytes (push8LoopOps (pc +
        2) fid)) from evalMegaBlock_pc .., hpc']
      exact hpc1
    have htrR : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt'
    have hnpR : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp'
    have hregR : getSReg r0.1 .x10 = sp + 4#32 ∧ getSReg r0.1 .x11 = w32 (k - 1) := by
      simp only [r0, push8LoopOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw13,
        reduceCtorEq, ↓reduceIte, h10', h11', i64w (4 : Int64) 4#32,
        bv32_add_neg1 k hk1 (by omega), and_self]
    have hfrR : ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x13 → getSReg r0.1 reg = getSReg c reg :=
      fun reg h10n h11n h13n => by
        simp only [r0, push8LoopOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_ne _ (Ne.symm h10n), getSReg_setSReg_ne _ (Ne.symm h11n),
          getSReg_setSReg_ne _ (Ne.symm h13n)]
    have htr0 : r0.2.2.2 =
        [(w32 (pc + 2 + 0x0), .pure), (w32 (pc + 2 + 0x2), .fifoPush fid w),
         (w32 (pc + 2 + 0x4), .pure), (w32 (pc + 2 + 0x6), .pure)] := by
      dsimp only [r0, push8LoopOps, evalMegaBlock, execMegaMini]
      simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw13, ↓reduceIte, h10',
        i64w (0 : Int64) 0#32, BitVec.add_zero, hwVal]
    have hblkAny : CoreIoExec cid r0.2.2.2
        (fun c' im' => (∃ v, c' = setSReg c .x13 v) ∧ im' = im0)
        (fun c' im' => c' = r0.1 ∧ im' = im0 ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          MegaImemLoaded cid im') := by
      apply CoreIoExec.elim_x13
      intro v
      have h10V : getSReg (setSReg c .x13 v) .x10 = sp :=
        (getSReg_setSReg_ne c (by decide) v).trans h10'
      have hpreV : MegaBlockPre cid (push8LoopOps (pc + 2) fid) (setSReg c .x13 v) im0 [] := by
        simp only [push8LoopOps, MegaBlockPre, MegaMiniPre, h10V,
          i64w (0 : Int64) 0#32, BitVec.add_zero]
        exact ⟨hloc, trivial, trivial, trivial, trivial⟩
      have hrunV := coreIoExec_of_megaBlock cid 4 (pc + 2) (push8LoopOps (pc + 2) fid) hblk
        (setSReg c .x13 v) im0 [] ((setSReg_pc ..).trans hpc')
        ((setSReg_trapped ..).trans hnt') ((setSReg_pendingWb ..).trans hnp') hld hpreV
      dsimp only at hrunV
      have heq1 : (evalMegaBlock (push8LoopOps (pc + 2) fid) (setSReg c .x13 v) im0 []).1 = r0.1 :=
        by
        dsimp only [r0, push8LoopOps, evalMegaBlock, execMegaMini]
        rw [h10V, h10', setSReg_setSReg_same_x13, setSReg_pc]
      have htrV : (evalMegaBlock (push8LoopOps (pc + 2) fid) (setSReg c .x13 v) im0 []).2.2.2 =
          r0.2.2.2 := by
        rw [htr0]
        dsimp only [push8LoopOps, evalMegaBlock, execMegaMini]
        simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, h10',
          i64w (0 : Int64) 0#32, BitVec.add_zero, hwVal]
      rw [htrV] at hrunV
      have hrunV' : CoreIoExec cid r0.2.2.2 (fun c' im' => c' = setSReg c .x13 v ∧ im' = im0)
          (fun c' im' => c' = r0.1 ∧ im' = im0 ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
            MegaImemLoaded cid im') :=
        hrunV.conseq (fun _ _ h => h) (fun c' im' h => ⟨heq1 ▸ h.1, h.2⟩)
      exact hrunV'
    have hbrStep := coreIoExec_branch_tgt cid (pc + 0xa) 1 .x11 .x0 (-8) 2 (w32 (pc + 2))
      (w32 (pc + 0xc)) hbr hpc2 hpcBack hpcEv r0.1 im0 hpcR htrR hnpR hld
    have hcond : branchCond 1 (getSReg r0.1 .x11) (getSReg r0.1 .x0) = decide (k ≠ 1) := by
      rw [hregR.2]
      change (w32 (k - 1) != 0#32) = decide (k ≠ 1)
      by_cases hk : k = 1
      · subst hk; decide
      · have hne : w32 (k - 1) ≠ 0#32 := by
          intro h0; have := congrArg BitVec.toNat h0; simp [BitVec.toNat_ofNat] at this; omega
        simp [bne, beq_false_of_ne hne, hk]
    let npc := if branchCond 1 (getSReg r0.1 .x11) (getSReg r0.1 .x0) then w32 (pc + 2)
      else w32 (pc + 0xc)
    rw [htr0] at hblkAny
    refine ⟨{ r0.1 with pc := npc },
      hblkAny.trans (hbrStep.conseq (fun c' im' h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
      by dsimp only [npc]; rw [hcond]; by_cases hk : k = 1 <;> simp [hk],
      htrR, hnpR, by rw [getSReg_with_pc]; exact hregR.1,
      by rw [getSReg_with_pc]; exact hregR.2,
      fun reg h10n h11n h13n => by rw [getSReg_with_pc]; exact hfrR reg h10n h11n h13n⟩
  have hloop : ∀ (bs : L32) (c : CSt) (sp : W32),
      1 ≤ bs.length → bs.length ≤ 8 →
      c.pc = w32 (pc + 2) → c.trapped = false → c.pendingWb = none →
      getSReg c .x10 = sp → getSReg c .x11 = w32 bs.length →
      sp.toNat % 4 = 0 → sp.toNat + 4 * bs.length ≤ 0x1000 → readWords im0 sp bs.length = bs →
      ∃ c',
        CoreIoExec cid (push8LoopTr (pc + 2) fid bs)
          (fun c1 im1 => (∃ v, c1 = setSReg c .x13 v) ∧ im1 = im0)
          (fun c1 im1 => c1 = c' ∧ im1 = im0 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
            MegaImemLoaded cid im1) ∧
        c'.pc = w32 (pc + 0xc) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x13 → getSReg c' reg = getSReg c reg := by
    intro bs
    induction bs with
    | nil => intro _ _ h1; cases h1
    | cons w rest ih =>
      intro c sp h1 h8 hpc' hnt' hnp' h10' h11' hs4' hsHi' hsR'
      simp only [List.length_cons] at h1 h8 h11' hsHi' hsR'
      rw [readWords_cons im0 sp rest.length hsHi'] at hsR'
      injection hsR' with hwVal hrestR
      obtain ⟨c1, hex1, hpc1', hnt1, hnp1, h10_1, h11_1, hfr1⟩ :=
        hstep c sp w (rest.length + 1) (by omega) h8 hpc' hnt' hnp' h10' h11'
          ⟨by omega, hs4'⟩ hwVal
      cases rest with
      | nil =>
        simp only [List.length_nil, push8LoopTr, List.append_nil, ↓reduceIte] at hpc1' ⊢
        exact ⟨c1, hex1, hpc1', hnt1, hnp1, hfr1⟩
      | cons w2 rest2 =>
        simp only [List.length_cons] at hpc1' h11_1 h8 hsHi' hrestR
        have hne1 : rest2.length + 1 + 1 ≠ 1 := by omega
        simp only [hne1, ↓reduceIte] at hpc1'
        have hs4Nat : (sp + 4#32).toNat = sp.toNat + 4 := w32_add_nat_eq sp 4 (by omega)
        obtain ⟨c2, hex2, hpc2', hnt2, hnp2, hfr2⟩ :=
          ih c1 (sp + 4#32) (by simp) (by simp; omega) hpc1' hnt1 hnp1
            h10_1 (by simpa [Nat.add_sub_cancel] using h11_1)
            (by omega) (by simp; omega) (by simpa using hrestR)
        have hself13 : ∀ c : CSt, c = setSReg c .x13 (getSReg c .x13) := fun c => by
          cases c; simp only [setSReg, getSReg]; congr 1
        refine ⟨c2,
          hex1.trans (hex2.conseq (fun c' im' h => ⟨⟨getSReg c1 .x13, h.1.trans (hself13 c1)⟩,
            h.2.1⟩)
            (fun _ _ h => h)),
          hpc2', hnt2, hnp2,
          fun reg h10n h11n h13n => (hfr2 reg h10n h11n h13n).trans (hfr1 reg h10n h11n h13n)⟩
  let initOps : List (Nat × MegaMiniOp × Nat) := [(pc, .imm .addi .x11 .x0 8, 2)]
  let rInit := evalMegaBlock initOps c0 im0 []
  have hpcI : rInit.1.pc = w32 (pc + 2) := by
    rw [show rInit.1.pc = c0.pc + w32 (blockBytes initOps) from evalMegaBlock_pc .., hpc]
    exact hpc0
  have htrI : rInit.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpI : rInit.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have h11I : getSReg rInit.1 .x11 = 8#32 := by
    simp only [rInit, initOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw11, ↓reduceIte, show getSReg c0 .x0 = 0#32 from rfl, BitVec.zero_add,
      i64w (8 : Int64) 8#32]
  have hfrI : ∀ reg, reg ≠ .x11 → getSReg rInit.1 reg = getSReg c0 reg := fun reg hne => by
    simp only [rInit, initOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ne _ (Ne.symm hne)]
  have hinitAny : CoreIoExec cid [(w32 pc, .pure)]
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg rInit.1 .x13 v) ∧ im = im0) := by
    apply CoreIoExec.elim_x13
    intro v
    have hrunV := coreIoExec_of_megaBlock cid 1 pc initOps hinit (setSReg c0 .x13 v) im0 []
      ((setSReg_pc ..).trans hpc) ((setSReg_trapped ..).trans hnt)
      ((setSReg_pendingWb ..).trans hnp) hld (by simp [initOps, MegaBlockPre, MegaMiniPre])
    dsimp only at hrunV
    have hcomm : (evalMegaBlock initOps (setSReg c0 .x13 v) im0 []).1 = setSReg rInit.1 .x13 v := by
      cases c0
      simp only [rInit, initOps, evalMegaBlock, execMegaMini, evalMegaImmOp, setSReg, getSReg]
      congr 1
    have hrunV' : CoreIoExec cid [(w32 pc, .pure)]
        (fun c im => c = setSReg c0 .x13 v ∧ im = im0)
        (fun c im => (∃ v, c = setSReg rInit.1 .x13 v) ∧ im = im0) :=
      hrunV.conseq (fun _ _ h => h) (fun c im h => ⟨⟨v, hcomm ▸ h.1⟩, h.2.1⟩)
    exact hrunV'
  obtain ⟨cL, hexL, hpcL, hntL, hnpL, hfrL⟩ :=
    hloop ws rInit.1 srcPtr (by omega) (by omega) hpcI htrI hnpI
      ((hfrI .x10 (by decide)).trans h10) (by rw [hwsLen]; exact h11I)
      hs4 (by omega) (by rw [hwsLen]; exact hsRead)
  have hraL : getSReg cL .x1 = ra :=
    (hfrL .x1 (by decide) (by decide) (by decide)).trans ((hfrI .x1 (by decide)).trans hra)
  have hretStep := coreIoExec_jalr cid (pc + 0xc) .x1 hret cL im0 hpcL hntL hnpL hld
    (by rw [hraL]; exact hraEv)
  refine ⟨{ cL with pc := getSReg cL .x1 },
    (hinitAny.trans hexL).trans (hretStep.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hraL, hntL, hnpL,
    fun reg h10n h11n h13n => by
      rw [getSReg_with_pc]
      exact (hfrL reg h10n h11n h13n).trans (hfrI reg h11n)⟩

/-! ## 4. Generic Unrolled `DIST_POP8` & `DIST_PUSH8` Subroutines -/

noncomputable def pop8UnrollAOps (pc : Nat) (fid : FifoId) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x00, .swFifo fid .x10 0, 4), (pc + 0x04, .swFifo fid .x10 4, 4),
   (pc + 0x08, .swFifo fid .x10 8, 4), (pc + 0x0c, .swFifo fid .x10 12, 4)]

noncomputable def pop8UnrollBOps (pc : Nat) (fid : FifoId) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x10, .swFifo fid .x10 16, 4), (pc + 0x14, .swFifo fid .x10 20, 4),
   (pc + 0x18, .swFifo fid .x10 24, 4), (pc + 0x1c, .swFifo fid .x10 28, 4)]

noncomputable def push8UnrollAOps (pc : Nat) (fid : FifoId) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x00, .lwFifo fid .x10 0, 4), (pc + 0x04, .lwFifo fid .x10 4, 4),
   (pc + 0x08, .lwFifo fid .x10 8, 4), (pc + 0x0c, .lwFifo fid .x10 12, 4),
   (pc + 0x10, .lwFifo fid .x10 16, 4)]

noncomputable def push8UnrollBOps (pc : Nat) (fid : FifoId) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x14, .lw .x13 .x10 20, 2), (pc + 0x16, .fifoPush fid .x13, 2),
   (pc + 0x18, .lwFifo fid .x10 24, 4), (pc + 0x1c, .lwFifo fid .x10 28, 4)]

theorem generic_pop8_unrolled_exec (cid : CoreId) (pc : Nat) (fid : FifoId)
    (hblkA : decodeMegaBlock cid pc 4 = some (pop8UnrollAOps pc fid))
    (hblkB : decodeMegaBlock cid (pc + 0x10) 4 = some (pop8UnrollBOps pc fid))
    (hret : checkJalrAt cid (pc + 0x20) .x1 = true)
    (hpc1 : w32 pc + 16#32 = w32 (pc + 0x10))
    (hpc2 : w32 (pc + 0x10) + 16#32 = w32 (pc + 0x20))
    (c0 : CSt) (im0 : Imem) (dstPtr ra : W32) (ws : L32) (hwsLen : ws.length = 8)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded cid im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = dstPtr)
    (hdLo : megaImageBytes cid ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000) :
    ∃ tr c1 im1,
      commProj tr = ws.map (.fifoPop fid) ∧
      CoreIoExec cid tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded cid im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded cid im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = ws ∧
      ∀ reg, getSReg c1 reg = getSReg c0 reg := by
  rcases hws : ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp [hws] at hwsLen)
  subst hws
  have hstk : ∀ o, o % 4 = 0 → o < 32 → isMegaStackWordAddr cid (dstPtr + w32 o) := fun o h4 hlt =>
    addr_off_stack cid dstPtr o hdLo (by omega) hd4 h4
  have hpA : MegaBlockPre cid (pop8UnrollAOps pc fid) c0 im0 [w0, w1, w2, w3] := by
    simp only [pop8UnrollAOps, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc, h10,
      i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32, i64w (8 : Int64) 8#32, i64w (12 : Int64) 12#32,
      List.tail_cons, ne_eq, List.cons_ne_nil, not_false_eq_true]
    exact ⟨⟨trivial, hstk 0 (by decide) (by decide)⟩, ⟨trivial, hstk 4 (by decide) (by decide)⟩,
      ⟨trivial, hstk 8 (by decide) (by decide)⟩, ⟨trivial, hstk 12 (by decide) (by decide)⟩,
        trivial⟩
  let rA := evalMegaBlock (pop8UnrollAOps pc fid) c0 im0 [w0, w1, w2, w3]
  have hrunA := coreIoExec_of_megaBlock cid 4 pc (pop8UnrollAOps pc fid) hblkA
    c0 im0 [w0, w1, w2, w3] hpc hnt hnp hld hpA
  dsimp only at hrunA
  let imA := (((im0.writeWord ((dstPtr + 0#32).extractLsb' 2 10) w0).writeWord
    ((dstPtr + 4#32).extractLsb' 2 10) w1).writeWord
    ((dstPtr + 8#32).extractLsb' 2 10) w2).writeWord ((dstPtr + 12#32).extractLsb' 2 10) w3
  have himA : rA.2.1 = imA := by
    simp only [rA, pop8UnrollAOps, evalMegaBlock, execMegaMini, getSReg_with_pc, h10,
      List.headD, List.tail_cons, i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32,
      i64w (8 : Int64) 8#32, i64w (12 : Int64) 12#32, imA]
  have hldA : MegaImemLoaded cid imA :=
    megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack
      (megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack hld (hstk 0 (by decide) (by
        decide)))
        (hstk 4 (by decide) (by decide))) (hstk 8 (by decide) (by decide)))
          (hstk 12 (by decide) (by decide))
  have hpcA : rA.1.pc = w32 (pc + 0x10) := by
    rw [show rA.1.pc = c0.pc + w32 (blockBytes (pop8UnrollAOps pc fid)) from evalMegaBlock_pc ..,
      hpc]
    exact hpc1
  have htrA : rA.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpA : rA.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hfrA : ∀ reg, getSReg rA.1 reg = getSReg c0 reg := fun reg => by
    simp only [rA, pop8UnrollAOps, evalMegaBlock, execMegaMini, getSReg_with_pc]
  have hcmA : commProj rA.2.2.2 = [w0, w1, w2, w3].map (.fifoPop fid) := rfl
  obtain ⟨cA, trA, hrunA', hpcA', htrA', hnpA', hcmA', hfrA'⟩ :
      ∃ cA trA,
        CoreIoExec cid trA (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = cA ∧ im = imA ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded cid im) ∧
        cA.pc = w32 (pc + 0x10) ∧ cA.trapped = false ∧ cA.pendingWb = none ∧
        commProj trA = [w0, w1, w2, w3].map (.fifoPop fid) ∧
        ∀ reg, getSReg cA reg = getSReg c0 reg :=
    ⟨rA.1, rA.2.2.2, hrunA.conseq (fun _ _ h => h) (fun c im h => ⟨h.1, himA ▸ h.2.1, h.2.2⟩),
      hpcA, htrA, hnpA, hcmA, hfrA⟩
  have h10A : getSReg cA .x10 = dstPtr := (hfrA' .x10).trans h10
  have hpB : MegaBlockPre cid (pop8UnrollBOps pc fid) cA imA [w4, w5, w6, w7] := by
    simp only [pop8UnrollBOps, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc, h10A,
      i64w (16 : Int64) 16#32, i64w (20 : Int64) 20#32, i64w (24 : Int64) 24#32,
      i64w (28 : Int64) 28#32, List.tail_cons, ne_eq, List.cons_ne_nil, not_false_eq_true]
    exact ⟨⟨trivial, hstk 16 (by decide) (by decide)⟩, ⟨trivial, hstk 20 (by decide) (by decide)⟩,
      ⟨trivial, hstk 24 (by decide) (by decide)⟩, ⟨trivial, hstk 28 (by decide) (by decide)⟩,
        trivial⟩
  let rB := evalMegaBlock (pop8UnrollBOps pc fid) cA imA [w4, w5, w6, w7]
  have hrunB := coreIoExec_of_megaBlock cid 4 (pc + 0x10) (pop8UnrollBOps pc fid) hblkB
    cA imA [w4, w5, w6, w7] hpcA' htrA' hnpA' hldA hpB
  dsimp only at hrunB
  let imB := (((imA.writeWord ((dstPtr + 16#32).extractLsb' 2 10) w4).writeWord
    ((dstPtr + 20#32).extractLsb' 2 10) w5).writeWord
    ((dstPtr + 24#32).extractLsb' 2 10) w6).writeWord ((dstPtr + 28#32).extractLsb' 2 10) w7
  have himB : rB.2.1 = imB := by
    simp only [rB, pop8UnrollBOps, evalMegaBlock, execMegaMini, getSReg_with_pc, h10A,
      List.headD, List.tail_cons, i64w (16 : Int64) 16#32, i64w (20 : Int64) 20#32,
      i64w (24 : Int64) 24#32, i64w (28 : Int64) 28#32, imB]
  have hldB : MegaImemLoaded cid imB :=
    megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack
      (megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack hldA (hstk 16 (by decide) (by
        decide)))
        (hstk 20 (by decide) (by decide))) (hstk 24 (by decide) (by decide)))
          (hstk 28 (by decide) (by decide))
  have hpcB : rB.1.pc = w32 (pc + 0x20) := by
    rw [show rB.1.pc = cA.pc + w32 (blockBytes (pop8UnrollBOps pc fid)) from evalMegaBlock_pc ..,
      hpcA']
    exact hpc2
  have htrB : rB.1.trapped = false := (evalMegaBlock_trapped ..).trans htrA'
  have hnpB : rB.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpA'
  have hfrB : ∀ reg, getSReg rB.1 reg = getSReg c0 reg := fun reg => by
    refine Eq.trans ?_ (hfrA' reg)
    simp only [rB, pop8UnrollBOps, evalMegaBlock, execMegaMini, getSReg_with_pc]
  have hcmB : commProj rB.2.2.2 = [w4, w5, w6, w7].map (.fifoPop fid) := rfl
  obtain ⟨hrd8, hag8⟩ := readWords_write8 im0 dstPtr w0 w1 w2 w3 w4 w5 w6 w7 hd4 hdHi
  have hretStep := coreIoExec_jalr cid (pc + 0x20) .x1 hret rB.1 imB hpcB htrB hnpB hldB
    (by rw [(hfrB .x1).trans hra]; exact hraEv)
  have hrunB' : CoreIoExec cid rB.2.2.2 (fun c im => c = cA ∧ im = imA ∧ c.trapped = false ∧
      c.pendingWb = none ∧ MegaImemLoaded cid im)
      (fun c im => c = rB.1 ∧ im = imB ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded cid im) :=
    hrunB.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun c im h => ⟨h.1, himB ▸ h.2.1, h.2.2⟩)
  refine ⟨_, { rB.1 with pc := getSReg rB.1 .x1 }, imB,
    by rw [commProj_append, commProj_append, hcmA', hcmB]; rfl,
    (hrunA'.trans hrunB').trans
      (hretStep.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    (hfrB .x1).trans hra, htrB, hnpB, hldB, hag8, hrd8,
    fun reg => by rw [getSReg_with_pc]; exact hfrB reg⟩

theorem generic_push8_unrolled_exec (cid : CoreId) (pc : Nat) (fid : FifoId)
    (hblkA : decodeMegaBlock cid pc 5 = some (push8UnrollAOps pc fid))
    (hblkB : decodeMegaBlock cid (pc + 0x14) 4 = some (push8UnrollBOps pc fid))
    (hret : checkJalrAt cid (pc + 0x20) .x1 = true)
    (hpc1 : w32 pc + 20#32 = w32 (pc + 0x14))
    (hpc2 : w32 (pc + 0x14) + 12#32 = w32 (pc + 0x20))
    (c0 : CSt) (im0 : Imem) (srcPtr ra : W32) (ws : L32) (hwsLen : ws.length = 8)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded cid im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = srcPtr)
    (hs4 : srcPtr.toNat % 4 = 0) (hsHi : srcPtr.toNat + 32 ≤ 0x1000)
    (hsRead : readWords im0 srcPtr 8 = ws) :
    ∃ tr c1,
      commProj tr = ws.map (.fifoPush fid) ∧
      CoreIoExec cid tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded cid im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      ∀ reg, reg ≠ .x13 → getSReg c1 reg = getSReg c0 reg := by
  rcases hws : ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp [hws] at hwsLen)
  subst hws
  have hw13 : isWritableSReg .x13 = true := by decide
  have hloc : ∀ o, o % 4 = 0 → o < 32 → isLocalWordAddr (srcPtr + w32 o) := fun o h4 hlt =>
    addr_off_local srcPtr o (by omega) hs4 h4
  have hcell : ∀ (k : Nat) (hk : k < 8),
      im0.readWord ((srcPtr + w32 (4 * k)).extractLsb' 2 10) =
        [w0, w1, w2, w3, w4, w5, w6, w7][k]'hk := fun k hk => by
    rw [← readWords_getElem im0 srcPtr 8 k hk hsHi]; simp only [hsRead]
  have hpA : MegaBlockPre cid (push8UnrollAOps pc fid) c0 im0 [] := by
    simp only [push8UnrollAOps, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc, h10,
      i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32, i64w (8 : Int64) 8#32,
      i64w (12 : Int64) 12#32, i64w (16 : Int64) 16#32]
    exact ⟨hloc 0 (by decide) (by decide), hloc 4 (by decide) (by decide),
      hloc 8 (by decide) (by decide), hloc 12 (by decide) (by decide),
      hloc 16 (by decide) (by decide), trivial⟩
  let rA := evalMegaBlock (push8UnrollAOps pc fid) c0 im0 []
  have hrunA := coreIoExec_of_megaBlock cid 5 pc (push8UnrollAOps pc fid) hblkA
    c0 im0 [] hpc hnt hnp hld hpA
  dsimp only at hrunA
  have hpcA : rA.1.pc = w32 (pc + 0x14) := by
    rw [show rA.1.pc = c0.pc + w32 (blockBytes (push8UnrollAOps pc fid)) from evalMegaBlock_pc ..,
      hpc]
    exact hpc1
  have htrA : rA.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpA : rA.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hfrA : ∀ reg, getSReg rA.1 reg = getSReg c0 reg := fun reg => by
    simp only [rA, push8UnrollAOps, evalMegaBlock, execMegaMini, getSReg_with_pc]
  have hcmA : commProj rA.2.2.2 = [w0, w1, w2, w3, w4].map (.fifoPush fid) := by
    dsimp only [rA, push8UnrollAOps, evalMegaBlock, execMegaMini, commProj, BioIoOp.isComm,
      List.map]
    simp only [getSReg_with_pc, ↓reduceIte, h10, i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32,
      i64w (8 : Int64) 8#32, i64w (12 : Int64) 12#32, i64w (16 : Int64) 16#32,
      hcell 0 (by decide), hcell 1 (by decide), hcell 2 (by decide),
      hcell 3 (by decide), hcell 4 (by decide)]
    rfl
  obtain ⟨cA, trA, hrunA', hpcA', htrA', hnpA', hcmA', hfrA'⟩ :
      ∃ cA trA,
        CoreIoExec cid trA (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = cA ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded cid im) ∧
        cA.pc = w32 (pc + 0x14) ∧ cA.trapped = false ∧ cA.pendingWb = none ∧
        commProj trA = [w0, w1, w2, w3, w4].map (.fifoPush fid) ∧
        ∀ reg, getSReg cA reg = getSReg c0 reg :=
    ⟨rA.1, rA.2.2.2, hrunA, hpcA, htrA, hnpA, hcmA, hfrA⟩
  have h10A : getSReg cA .x10 = srcPtr := (hfrA' .x10).trans h10
  have hpB : MegaBlockPre cid (push8UnrollBOps pc fid) cA im0 [] := by
    simp only [push8UnrollBOps, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, h10A,
      i64w (20 : Int64) 20#32, i64w (24 : Int64) 24#32, i64w (28 : Int64) 28#32]
    exact ⟨hloc 20 (by decide) (by decide), trivial, hloc 24 (by decide) (by decide),
      hloc 28 (by decide) (by decide), trivial⟩
  let rB := evalMegaBlock (push8UnrollBOps pc fid) cA im0 []
  have hrunB := coreIoExec_of_megaBlock cid 4 (pc + 0x14) (push8UnrollBOps pc fid) hblkB
    cA im0 [] hpcA' htrA' hnpA' hld hpB
  dsimp only at hrunB
  have hpcB : rB.1.pc = w32 (pc + 0x20) := by
    rw [show rB.1.pc = cA.pc + w32 (blockBytes (push8UnrollBOps pc fid)) from evalMegaBlock_pc ..,
      hpcA']
    exact hpc2
  have htrB : rB.1.trapped = false := (evalMegaBlock_trapped ..).trans htrA'
  have hnpB : rB.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpA'
  have hfrB : ∀ reg, reg ≠ .x13 → getSReg rB.1 reg = getSReg c0 reg := fun reg hne => by
    refine Eq.trans ?_ (hfrA' reg)
    simp only [rB, push8UnrollBOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ne _ (Ne.symm hne)]
  have hcmB : commProj rB.2.2.2 = [w5, w6, w7].map (.fifoPush fid) := by
    dsimp only [rB, push8UnrollBOps, evalMegaBlock, execMegaMini, commProj, BioIoOp.isComm,
      List.map]
    simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
      Bool.false_eq_true, h10A, i64w (20 : Int64) 20#32, i64w (24 : Int64) 24#32,
      i64w (28 : Int64) 28#32, hcell 5 (by decide), hcell 6 (by decide), hcell 7 (by decide)]
    rfl
  have hretStep := coreIoExec_jalr cid (pc + 0x20) .x1 hret rB.1 im0 hpcB htrB hnpB hld
    (by rw [(hfrB .x1 (by decide)).trans hra]; exact hraEv)
  refine ⟨_, { rB.1 with pc := getSReg rB.1 .x1 },
    by rw [commProj_append, commProj_append, hcmA', hcmB]; rfl,
    (hrunA'.trans (hrunB.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hretStep.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    (hfrB .x1 (by decide)).trans hra, htrB, hnpB,
    fun reg hne => by rw [getSReg_with_pc]; exact hfrB reg hne⟩

/-! ## 5. Generic Event Wait/Clear & Ack Subroutines (`*_wait_*`, `*_ack_*`) -/

theorem generic_waitEv_exec (cid : CoreId) (pc : Nat) (maskI : Int64) (mask24 : BitVec 24)
    (hmask : maskI.toBitVec.setWidth 32 = mask24.setWidth 32)
    (hmaskNz : mask24.setWidth 32 ≠ 0#32)
    (hmaskExt : (mask24.setWidth 32).extractLsb' 0 24 = mask24)
    (hset : decodeMegaBlock cid pc 1 = some [(pc, .imm .addi .x27 .x0 maskI, 4)])
    (hwait : checkEvWaitAt cid (pc + 4) .x13 2 = true)
    (hclr : checkEvClrAt cid (pc + 6) .x27 2 = true)
    (hret : checkJalrAt cid (pc + 8) .x1 = true)
    (hpc1 : w32 pc + 4#32 = w32 (pc + 4))
    (hpc2 : w32 (pc + 4) + 2#32 = w32 (pc + 6))
    (hpc3 : w32 (pc + 6) + 2#32 = w32 (pc + 8))
    (c0 : CSt) (im0 : Imem) (ra : W32)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded cid im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) :
    ∃ c1,
      CoreIoExec cid
        [(w32 pc, .pure), (w32 (pc + 4), .evWait (mask24.setWidth 32)),
         (w32 (pc + 6), .evClr mask24), (w32 (pc + 8), .pure)]
        (fun c im => c = c0 ∧ im = im0)
        (fun c im => (∃ v, c = setSReg c1 .x13 v) ∧ im = im0) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      ∀ reg, reg ≠ .x27 → reg ≠ .x13 → getSReg c1 reg = getSReg c0 reg := by
  have hw27 : isWritableSReg .x27 = true := by decide
  let setOps : List (Nat × MegaMiniOp × Nat) := [(pc, .imm .addi .x27 .x0 maskI, 4)]
  let rS := evalMegaBlock setOps c0 im0 []
  have hrunS := coreIoExec_of_megaBlock cid 1 pc setOps hset c0 im0 [] hpc hnt hnp hld
    (by simp [setOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hrunS
  have hpcS : rS.1.pc = w32 (pc + 4) := by
    rw [show rS.1.pc = c0.pc + w32 (blockBytes setOps) from evalMegaBlock_pc .., hpc]; exact hpc1
  have htrS : rS.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpS : rS.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hmaskS : rS.1.eventMask = mask24.setWidth 32 := by
    change getSReg rS.1 .x27 = mask24.setWidth 32
    simp only [rS, setOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw27, ↓reduceIte, show getSReg c0 .x0 = 0#32 from rfl, BitVec.zero_add,
      hmask]
  have hfrS : ∀ reg, reg ≠ .x27 → getSReg rS.1 reg = getSReg c0 reg := fun reg hne => by
    simp only [rS, setOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ne _ (Ne.symm hne)]
  obtain ⟨cS, hrunS', hpcS', htrS', hnpS', hmaskS', hfrS'⟩ :
      ∃ cS,
        CoreIoExec cid [(w32 pc, .pure)] (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = cS ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded cid im) ∧
        cS.pc = w32 (pc + 4) ∧ cS.trapped = false ∧ cS.pendingWb = none ∧
        cS.eventMask = mask24.setWidth 32 ∧
        ∀ reg, reg ≠ .x27 → getSReg cS reg = getSReg c0 reg :=
    ⟨rS.1, hrunS, hpcS, htrS, hnpS, hmaskS, hfrS⟩
  have hwaitStep := coreIoExec_evWait cid (pc + 4) .x13 2 (w32 (pc + 6)) hwait hpc2
    cS im0 hpcS' htrS' hnpS' hld (by rw [hmaskS']; exact hmaskNz)
  rw [hmaskS'] at hwaitStep
  have hclrRet : CoreIoExec cid [(w32 (pc + 6), .evClr mask24), (w32 (pc + 8), .pure)]
      (fun c im => ∃ v, c = { setSReg cS .x13 v with pc := w32 (pc + 6) } ∧ im = im0 ∧
        c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded cid im)
      (fun c im => (∃ v, c = setSReg { cS with pc := ra } .x13 v) ∧ im = im0) := by
    apply CoreIoExec.exists_elim
    intro v
    have h27v : (getSReg { setSReg cS .x13 v with pc := w32 (pc + 6) } .x27).extractLsb' 0 24 =
      mask24 := by
      rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]
      change cS.eventMask.extractLsb' 0 24 = mask24
      rw [hmaskS', hmaskExt]
    have hclrStep := coreIoExec_evClr cid (pc + 6) .x27 2 (w32 (pc + 8)) hclr hpc3
      { setSReg cS .x13 v with pc := w32 (pc + 6) } im0 rfl htrS' hnpS' hld
    rw [h27v] at hclrStep
    let c8 := { { setSReg cS .x13 v with pc := w32 (pc + 6) } with pc := w32 (pc + 8) }
    have hra8 : getSReg c8 .x1 = ra := by
      dsimp only [c8]
      rw [getSReg_with_pc, getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]
      exact (hfrS' .x1 (by decide)).trans hra
    have hretStep := coreIoExec_jalr cid (pc + 8) .x1 hret c8 im0 rfl htrS' hnpS' hld
      (by rw [hra8]; exact hraEv)
    have hfinEq : { c8 with pc := getSReg c8 .x1 } = setSReg { cS with pc := ra } .x13 v := by
      dsimp only [c8]
      rw [hra8, with_pc_with_pc, with_pc_with_pc, setSReg_with_pc]
    exact (hclrStep.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)).trans
      (hretStep.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun c im h => ⟨⟨v, hfinEq ▸ h.1⟩, h.2.1⟩))
  refine ⟨{ cS with pc := ra },
    (hrunS'.trans (hwaitStep.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans hclrRet,
    rfl, htrS', hnpS', fun reg h27n _ => by rw [getSReg_with_pc]; exact hfrS' reg h27n⟩

theorem generic_ackEv_exec (cid : CoreId) (pc : Nat) (maskI : Int64) (mask24 : BitVec 24)
    (hmask : (maskI.toBitVec.setWidth 32).extractLsb' 0 24 = mask24)
    (hblk : decodeMegaBlock cid pc 2 =
      some [(pc, .imm .addi .x13 .x0 maskI, 4), (pc + 4, .evSet .x13, 2)])
    (hret : checkJalrAt cid (pc + 6) .x1 = true)
    (hpc1 : w32 pc + 6#32 = w32 (pc + 6))
    (c0 : CSt) (im0 : Imem) (ra : W32)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded cid im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) :
    ∃ c1,
      CoreIoExec cid [(w32 pc, .pure), (w32 (pc + 4), .evSet mask24), (w32 (pc + 6), .pure)]
        (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded cid im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      ∀ reg, reg ≠ .x13 → getSReg c1 reg = getSReg c0 reg := by
  have hw13 : isWritableSReg .x13 = true := by decide
  let ackOps : List (Nat × MegaMiniOp × Nat) :=
    [(pc, .imm .addi .x13 .x0 maskI, 4), (pc + 4, .evSet .x13, 2)]
  let rA := evalMegaBlock ackOps c0 im0 []
  have hpcA : rA.1.pc = w32 (pc + 6) := by
    rw [show rA.1.pc = c0.pc + w32 (blockBytes ackOps) from evalMegaBlock_pc .., hpc]; exact hpc1
  have htrA : rA.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpA : rA.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hfrA : ∀ reg, reg ≠ .x13 → getSReg rA.1 reg = getSReg c0 reg := fun reg hne => by
    simp only [rA, ackOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ne _ (Ne.symm hne)]
  have htrEq : rA.2.2.2 = [(w32 pc, .pure), (w32 (pc + 4), .evSet mask24)] := by
    dsimp only [rA, ackOps, evalMegaBlock, execMegaMini, evalMegaImmOp]
    simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw13, ↓reduceIte,
      show getSReg c0 .x0 = 0#32 from rfl, BitVec.zero_add, hmask]
  have hblkAny : CoreIoExec cid [(w32 pc, .pure), (w32 (pc + 4), .evSet mask24)]
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => c = rA.1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded cid im) := by
    apply CoreIoExec.elim_x13
    intro v
    have hrunV := coreIoExec_of_megaBlock cid 2 pc ackOps hblk (setSReg c0 .x13 v) im0 []
      ((setSReg_pc ..).trans hpc) ((setSReg_trapped ..).trans hnt)
      ((setSReg_pendingWb ..).trans hnp) hld (by simp [ackOps, MegaBlockPre, MegaMiniPre])
    dsimp only at hrunV
    have heq1 : (evalMegaBlock ackOps (setSReg c0 .x13 v) im0 []).1 = rA.1 := by
      dsimp only [rA, ackOps, evalMegaBlock, execMegaMini, evalMegaImmOp]
      rw [show getSReg (setSReg c0 .x13 v) .x0 = getSReg c0 .x0 from rfl,
        setSReg_setSReg_same_x13, setSReg_pc]
    have htrV : (evalMegaBlock ackOps (setSReg c0 .x13 v) im0 []).2.2.2 =
        [(w32 pc, .pure), (w32 (pc + 4), .evSet mask24)] := by
      dsimp only [ackOps, evalMegaBlock, execMegaMini, evalMegaImmOp]
      simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
        show getSReg c0 .x0 = 0#32 from rfl, BitVec.zero_add, hmask]
    rw [htrV] at hrunV
    have hrunV' : CoreIoExec cid [(w32 pc, .pure), (w32 (pc + 4), .evSet mask24)]
        (fun c im => c = setSReg c0 .x13 v ∧ im = im0)
        (fun c im => c = rA.1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded cid im) :=
      hrunV.conseq (fun _ _ h => h) (fun c im h => ⟨heq1 ▸ h.1, h.2⟩)
    exact hrunV'
  have hretStep := coreIoExec_jalr cid (pc + 6) .x1 hret rA.1 im0 hpcA htrA hnpA hld
    (by rw [(hfrA .x1 (by decide)).trans hra]; exact hraEv)
  refine ⟨{ rA.1 with pc := getSReg rA.1 .x1 },
    hblkAny.trans (hretStep.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    (hfrA .x1 (by decide)).trans hra, htrA, hnpA,
    fun reg hne => by rw [getSReg_with_pc]; exact hfrA reg hne⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
