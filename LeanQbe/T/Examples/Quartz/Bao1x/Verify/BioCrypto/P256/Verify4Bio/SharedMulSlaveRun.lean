/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.SharedFieldSubrs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.SyncKit

/-!
# Shared 2-Core Distributed Multiplier Slave Entrypoints (`P256.Verify4Bio.SharedMulSlaveRun`)

Composes `SharedMulSlaveLoops` into full `CoreIoExec` theorems for `fe_mul_2c_slave` and
`fe_mul_2c_nodisp_slave` across both Core 1 (`F0`, `0x0218`/`0x0254`) and Core 3
(`F1`, `0x0008`/`0x0044`), producing the exact 13-word product `slaveProdWords aHi b`.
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

/-! ## 1. Shared Slave Body (`pc = base + 0x54` → `ret`) -/

private theorem slave_body_exec (isC1 : Bool) (c0 : CSt) (im0 : Imem)
    (a3 a4 a5 a6 a7 : W32) (b : L32) (bPtr sp ra : W32)
    (hbLen : b.length = 8)
    (hpc : c0.pc = w32 (slaveBase isC1 + 0x54))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (slaveCid isC1) im0)
    (hs0 : getSReg c0 .x8 = a3) (hs1 : getSReg c0 .x9 = a4)
    (hgp : getSReg c0 .x3 = a5) (htp : getSReg c0 .x4 = a6)
    (ha2 : getSReg c0 .x12 = bPtr) (hsp : getSReg c0 .x2 = sp)
    (hspLo : megaImageBytes (slaveCid isC1) ≤ sp.toNat)
    (hspAlign : sp.toNat % 4 = 0) (hspHi : sp.toNat + 64 ≤ 0x1000)
    (ha7Val : im0.readWord ((sp + 48#32).extractLsb' 2 10) = a7)
    (hraVal : im0.readWord ((sp + 52#32).extractLsb' 2 10) = ra)
    (hraEven : ra &&& ~~~1#32 = ra)
    (hbAlign : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000)
    (hbRead : readWords im0 bPtr 8 = b)
    (hbDisj : bPtr.toNat + 32 ≤ sp.toNat + 32 ∨ sp.toNat + 60 ≤ bPtr.toNat) :
    ∃ tr c1 im1,
      commProj tr = (slaveProdWords [a3, a4, a5, a6, a7] b).map (.fifoPush (slaveFid isC1)) ∧
      CoreIoExec (slaveCid isC1) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (slaveCid isC1) im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      MegaImemLoaded (slaveCid isC1) im1 ∧
      imemAgreeOutside im0 im1 (sp.toNat / 4 + 8) (sp.toNat / 4 + 15) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp + 64#32 := by
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw7 : isWritableSReg .x7 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw3 : isWritableSReg .x3 = true := by decide
  have hw8 : isWritableSReg .x8 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw26 : isWritableSReg .x26 = true := by decide
  have hw27 : isWritableSReg .x27 = true := by decide
  -- 1. bodyInitOps (6 ops)
  have hstk56 : isMegaStackWordAddr (slaveCid isC1) (sp + (56 : Int64).toBitVec.setWidth 32) := by
    simpa [i64w (56 : Int64) 56#32] using
      addr_off_stack (slaveCid isC1) sp 56 hspLo (by omega) hspAlign (by decide)
  have hpreI0 : MegaBlockPre (slaveCid isC1) (bodyInitOps isC1) c0 im0 [] := by
    simp only [bodyInitOps, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw7,
      getSReg_setSReg_ite _ hw26, reduceCtorEq, ↓reduceIte, hsp]
    exact ⟨trivial, trivial, trivial, trivial, hstk56, trivial, trivial⟩
  let rI0 := evalMegaBlock (bodyInitOps isC1) c0 im0 []
  let imI0 := im0.writeWord ((sp + 56#32).extractLsb' 2 10) bPtr
  have hblkI0 := coreIoExec_of_megaBlock (slaveCid isC1) 6 (slaveBase isC1 + 0x54)
    (bodyInitOps isC1) (cert_bodyInit isC1) c0 im0 [] hpc hnt hnp hld hpreI0
  dsimp only at hblkI0
  have himI0 : rI0.2.1 = imI0 := by
    simp only [rI0, bodyInitOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw7,
      getSReg_setSReg_ite _ hw26, reduceCtorEq, ↓reduceIte, hsp, ha2, i64w (56 : Int64) 56#32, imI0]
  have hpcI0 : rI0.1.pc = w32 (slaveBase isC1 + 0x60) := by
    rw [evalMegaBlock_pc, hpc]; cases isC1 <;> decide
  have htrI0 : rI0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpI0 : rI0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hldI0 : MegaImemLoaded (slaveCid isC1) imI0 :=
    megaImemLoaded_writeWord_stack hld (by simpa [i64w (56 : Int64) 56#32] using hstk56)
  have hagI0 : imemAgreeOutside im0 imI0 (sp.toNat / 4 + 14) (sp.toNat / 4 + 15) :=
    imemAgreeOutside_writeWord_addr (by rw [w32_add_nat_eq sp 56 (by omega)]; omega)
      (by rw [w32_add_nat_eq sp 56 (by omega)]; omega)
      (by rw [w32_add_nat_eq sp 56 (by omega)]; omega)
  have hregI0 : getSReg rI0.1 .x2 = sp ∧ getSReg rI0.1 .x8 = a3 ∧ getSReg rI0.1 .x9 = a4 ∧
      getSReg rI0.1 .x3 = a5 ∧ getSReg rI0.1 .x4 = a6 ∧ getSReg rI0.1 .x6 = 0#32 ∧
      getSReg rI0.1 .x7 = 0#32 ∧ getSReg rI0.1 .x26 = 0#32 ∧ getSReg rI0.1 .x5 = 0#32 ∧
      getSReg rI0.1 .x12 = bPtr ∧ getSReg rI0.1 .x27 = 4#32 := by
    simp only [rI0, bodyInitOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw7,
      getSReg_setSReg_ite _ hw26, getSReg_setSReg_ite _ hw27, reduceCtorEq, ↓reduceIte,
      hsp, hs0, hs1, hgp, htp, ha2, show getSReg c0 .x0 = 0#32 from rfl,
      i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32, BitVec.zero_add, and_self]
  have hbLoL : (b.take 4).length = 4 := by simp [hbLen]
  have hbHiL : (b.drop 4).length = 4 := by simp [hbLen]
  have hbReadI0 : readWords imI0 bPtr 8 = b := by
    rw [← hbRead]
    apply readWords_eq_of_agreeOutside hagI0 (by omega) hbAlign
    rcases hbDisj with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hbLoReadI0 : readWords imI0 bPtr 4 = b.take 4 := by
    have hsp8 := readWords_append imI0 bPtr 4 4 (by omega)
    rw [hbReadI0] at hsp8
    have htk := congrArg (List.take 4) hsp8
    simpa [List.take_append_of_le_length, readWords_length] using htk.symm
  have hbHiReadI0 : readWords imI0 (bPtr + 16#32) 4 = b.drop 4 := by
    have hsp8 := readWords_append imI0 bPtr 4 4 (by omega)
    rw [hbReadI0] at hsp8
    have hdr := congrArg (List.drop 4) hsp8
    simpa [List.drop_append_of_le_length, readWords_length] using hdr.symm
  -- 2. Pass 1a loop
  have hp1a := p1a_loop_exec isC1 rI0.1 imI0 a3 a4 a5 a6 bPtr (b.take 4) 0#32 0#32 0#32 0#32
    (by omega) (by omega) hpcI0 htrI0 hnpI0 hldI0 hregI0.2.1 hregI0.2.2.1 hregI0.2.2.2.1
    hregI0.2.2.2.2.1 hregI0.2.2.2.2.2.1 hregI0.2.2.2.2.2.2.1 hregI0.2.2.2.2.2.2.2.1
    hregI0.2.2.2.2.2.2.2.2.1 hregI0.2.2.2.2.2.2.2.2.2.1
      (by rw [hbLoL]; exact hregI0.2.2.2.2.2.2.2.2.2.2)
    hbAlign (by omega) (by rw [hbLoL]; exact hbLoReadI0)
  rcases hr1 : p1Run a3 a4 a5 a6 (b.take 4) (0#32, 0#32, 0#32, 0#32) with ⟨paLo, ⟨m1, m2, m3, m4⟩⟩
  rw [hr1] at hp1a
  dsimp only at hp1a
  obtain ⟨tr1a, c1a, hcm1a, hex1a, hpc1a, hnt1a, hnp1a, h2_1a, h8_1a, h9_1a, h3_1a, h4_1a,
    h6_1a, h7_1a, h26_1a, h5_1a, h12_1a⟩ := hp1a
  rw [hregI0.1] at h2_1a
  rw [hbLoL] at h12_1a
  -- 3. p1bInitOps (3 ops)
  have hpreI1 : MegaBlockPre (slaveCid isC1) (p1bInitOps isC1) c1a imI0 [] := by
    simp [p1bInitOps, MegaBlockPre, MegaMiniPre]
  let rI1 := evalMegaBlock (p1bInitOps isC1) c1a imI0 []
  have hblkI1 := coreIoExec_of_megaBlock (slaveCid isC1) 3 (slaveBase isC1 + 0xd0)
    (p1bInitOps isC1) (cert_p1bInit isC1) c1a imI0 [] hpc1a hnt1a hnp1a hldI0 hpreI1
  dsimp only at hblkI1
  have hpcI1 : rI1.1.pc = w32 (slaveBase isC1 + 0xd8) := by
    rw [evalMegaBlock_pc, hpc1a]; cases isC1 <;> decide
  have htrI1 : rI1.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt1a
  have hnpI1 : rI1.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp1a
  have hregI1 : getSReg rI1.1 .x2 = sp ∧ getSReg rI1.1 .x8 = a3 ∧ getSReg rI1.1 .x9 = a4 ∧
      getSReg rI1.1 .x3 = a5 ∧ getSReg rI1.1 .x4 = a6 ∧ getSReg rI1.1 .x6 = m1 ∧
      getSReg rI1.1 .x7 = m2 ∧ getSReg rI1.1 .x26 = m3 ∧ getSReg rI1.1 .x5 = m4 ∧
      getSReg rI1.1 .x12 = bPtr + 16#32 ∧ getSReg rI1.1 .x11 = sp + 32#32 ∧
      getSReg rI1.1 .x27 = 4#32 := by
    simp only [rI1, p1bInitOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw27, reduceCtorEq, ↓reduceIte,
      h2_1a, h8_1a, h9_1a, h3_1a, h4_1a, h6_1a, h7_1a, h26_1a, h5_1a, h12_1a,
      show getSReg c1a .x0 = 0#32 from rfl, i64w (32 : Int64) 32#32, i64w (4 : Int64) 4#32,
      BitVec.zero_add, and_self]
  -- 4. Pass 1b loop
  have hb16Nat : (bPtr + 16#32).toNat = bPtr.toNat + 16 := w32_add_nat_eq bPtr 16 (by omega)
  have hsp32Nat : (sp + 32#32).toNat = sp.toNat + 32 := w32_add_nat_eq sp 32 (by omega)
  have hp1b := p1b_loop_exec isC1 rI1.1 imI0 a3 a4 a5 a6 (bPtr + 16#32) (sp + 32#32) (b.drop 4)
    m1 m2 m3 m4 (by omega) (by omega) hpcI1 htrI1 hnpI1 hldI0
    hregI1.2.1 hregI1.2.2.1 hregI1.2.2.2.1 hregI1.2.2.2.2.1 hregI1.2.2.2.2.2.1
    hregI1.2.2.2.2.2.2.1 hregI1.2.2.2.2.2.2.2.1 hregI1.2.2.2.2.2.2.2.2.1
    hregI1.2.2.2.2.2.2.2.2.2.1 hregI1.2.2.2.2.2.2.2.2.2.2.1
    (by rw [hbHiL]; exact hregI1.2.2.2.2.2.2.2.2.2.2.2)
    (by omega) (by rw [hbHiL, hb16Nat]; omega) (by rw [hbHiL]; exact hbHiReadI0)
    (by omega) (by omega) (by rw [hbHiL, hsp32Nat]; omega)
    (by rw [hbHiL, hb16Nat, hsp32Nat]; omega)
  rcases hr2 : p1Run a3 a4 a5 a6 (b.drop 4) (m1, m2, m3, m4) with ⟨paHi, ⟨t1, t2, x26, t0⟩⟩
  rw [hr2] at hp1b
  dsimp only at hp1b
  obtain ⟨tr1b, c1b, im1b, hcm1b, hex1b, hpc1b, hnt1b, hnp1b, hld1b, hag1b, hpaHiRead,
    h2_1b, h6_1b, h7_1b, h26_1b, h5_1b⟩ := hp1b
  rw [hregI1.1] at h2_1b
  rw [hbHiL] at hag1b hpaHiRead
  have hag01b : imemAgreeOutside im0 im1b (sp.toNat / 4 + 8) (sp.toNat / 4 + 15) :=
    imemAgreeOutside_trans
      (imemAgreeOutside_mono hagI0 (by omega) (Nat.le_refl _))
      (imemAgreeOutside_mono hag1b (by omega) (by omega))
  -- 5. p2aInitOps (5 ops)
  have hloc48 : isLocalWordAddr (sp + (48 : Int64).toBitVec.setWidth 32) := by
    simpa [i64w (48 : Int64) 48#32] using addr_off_local sp 48 (by omega) hspAlign (by decide)
  have hloc56 : isLocalWordAddr (sp + (56 : Int64).toBitVec.setWidth 32) := by
    simpa [i64w (56 : Int64) 56#32] using addr_off_local sp 56 (by omega) hspAlign (by decide)
  have hpreI2 : MegaBlockPre (slaveCid isC1) (p2aInitOps isC1) c1b im1b [] := by
    simp only [p2aInitOps, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw8, reduceCtorEq, ↓reduceIte, h2_1b]
    exact ⟨hloc48, hloc56, trivial, trivial, trivial, trivial⟩
  let rI2 := evalMegaBlock (p2aInitOps isC1) c1b im1b []
  have hblkI2 := coreIoExec_of_megaBlock (slaveCid isC1) 5 (slaveBase isC1 + 0x14c)
    (p2aInitOps isC1) (cert_p2aInit isC1) c1b im1b [] hpc1b hnt1b hnp1b hld1b hpreI2
  dsimp only at hblkI2
  have hpcI2 : rI2.1.pc = w32 (slaveBase isC1 + 0x158) := by
    rw [evalMegaBlock_pc, hpc1b]; cases isC1 <;> decide
  have htrI2 : rI2.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt1b
  have hnpI2 : rI2.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp1b
  have ha7_1b : im1b.readWord ((sp + 48#32).extractLsb' 2 10) = a7 := by
    have hi : (sp + 32#32).toNat / 4 + 4 ≤ ((sp + 48#32).extractLsb' 2 10).toNat := by
      rw [w32_extract_eq_of_add sp 48 (by omega), hsp32Nat]; omega
    rw [hag1b _ (Or.inr hi), hagI0 _ (Or.inl (by
      rw [w32_extract_eq_of_add sp 48 (by omega)]
      omega))]
    exact ha7Val
  have hbPtr_1b : im1b.readWord ((sp + 56#32).extractLsb' 2 10) = bPtr := by
    have hi : (sp + 32#32).toNat / 4 + 4 ≤ ((sp + 56#32).extractLsb' 2 10).toNat := by
      rw [w32_extract_eq_of_add sp 56 (by omega), hsp32Nat]; omega
    rw [hag1b _ (Or.inr hi)]
    exact WordMem.readWord_writeWord_same _ _ _
  have hra_1b : im1b.readWord ((sp + 52#32).extractLsb' 2 10) = ra := by
    have hi : (sp + 32#32).toNat / 4 + 4 ≤ ((sp + 52#32).extractLsb' 2 10).toNat := by
      rw [w32_extract_eq_of_add sp 52 (by omega), hsp32Nat]; omega
    rw [hag1b _ (Or.inr hi), hagI0 _ (Or.inl (by
      rw [w32_extract_eq_of_add sp 52 (by omega)]
      omega))]
    exact hraVal
  have hregI2 : getSReg rI2.1 .x8 = a7 ∧ getSReg rI2.1 .x12 = bPtr ∧
      getSReg rI2.1 .x3 = sp + 32#32 ∧ getSReg rI2.1 .x1 = 0#32 ∧
      getSReg rI2.1 .x27 = 4#32 ∧ getSReg rI2.1 .x2 = sp ∧
      getSReg rI2.1 .x6 = t1 ∧ getSReg rI2.1 .x7 = t2 ∧
      getSReg rI2.1 .x26 = x26 ∧ getSReg rI2.1 .x5 = t0 := by
    simp only [rI2, p2aInitOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw1,
      getSReg_setSReg_ite _ hw27, getSReg_setSReg_ite _ hw3, reduceCtorEq, ↓reduceIte,
      h2_1b, h6_1b, h7_1b, h26_1b, h5_1b, show getSReg c1b .x0 = 0#32 from rfl,
      i64w (48 : Int64) 48#32, i64w (56 : Int64) 56#32, i64w (0 : Int64) 0#32,
      i64w (4 : Int64) 4#32, i64w (32 : Int64) 32#32, ha7_1b, hbPtr_1b, BitVec.zero_add, and_self]
  have hbRead1b : readWords im1b bPtr 8 = b := by
    rw [← hbRead]
    apply readWords_eq_of_agreeOutside hag01b (by omega) hbAlign
    rcases hbDisj with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hbLoRead1b : readWords im1b bPtr 4 = b.take 4 := by
    have hsp8 := readWords_append im1b bPtr 4 4 (by omega)
    rw [hbRead1b] at hsp8
    have htk := congrArg (List.take 4) hsp8
    simpa [List.take_append_of_le_length, readWords_length] using htk.symm
  have hbHiRead1b : readWords im1b (bPtr + 16#32) 4 = b.drop 4 := by
    have hsp8 := readWords_append im1b bPtr 4 4 (by omega)
    rw [hbRead1b] at hsp8
    have hdr := congrArg (List.drop 4) hsp8
    simpa [List.drop_append_of_le_length, readWords_length] using hdr.symm
  have hpaHiLen : paHi.length = 4 := by
    have := congrArg List.length hpaHiRead
    simpa [readWords_length] using this.symm
  -- 6. Pass 2a loop
  have hp2a := p2a_loop_exec isC1 rI2.1 im1b a7 bPtr (sp + 32#32) (b.take 4) paHi 0#32
    (by omega) (by omega) (by omega) hpcI2 htrI2 hnpI2 hld1b
    hregI2.1 hregI2.2.1 hregI2.2.2.1 hregI2.2.2.2.1 (by rw [hbLoL]; exact hregI2.2.2.2.2.1)
    hbAlign (by omega) (by rw [hbLoL]; exact hbLoRead1b)
    (by omega) (by rw [hbLoL, hsp32Nat]; omega) (by rw [hbLoL]; exact hpaHiRead)
  rcases hr3 : p2Run a7 (b.take 4) paHi 0#32 with ⟨p2Lo, cMid⟩
  rw [hr3] at hp2a
  dsimp only at hp2a
  obtain ⟨tr2a, c2a, hcm2a, hex2a, hpc2a, hnt2a, hnp2a, h8_2a, h12_2a, h1_2a,
    h2_2a, h6_2a, h7_2a, h26_2a, h5_2a⟩ := hp2a
  rw [hbLoL] at h12_2a
  rw [hregI2.2.2.2.2.2.1] at h2_2a
  rw [hregI2.2.2.2.2.2.2.1] at h6_2a
  rw [hregI2.2.2.2.2.2.2.2.1] at h7_2a
  rw [hregI2.2.2.2.2.2.2.2.2.1] at h26_2a
  rw [hregI2.2.2.2.2.2.2.2.2.2] at h5_2a
  -- 7. Pass 2b epilogue + ret
  rcases hbHiEq : b.drop 4 with _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩ <;>
    try (simp [hbHiEq] at hbHiL)
  rw [hbHiEq] at hbHiRead1b
  have hp2b := p2b_epilogue_exec isC1 c2a im1b a7 b4 b5 b6 b7 t1 t2 x26 t0 cMid (bPtr + 16#32)
    sp ra hpc2a hnt2a hnp2a hld1b h8_2a h12_2a h2_2a h1_2a h6_2a h7_2a h26_2a h5_2a
    (by omega) (by omega) hbHiRead1b hspAlign hspHi hra_1b hraEven
  rcases hr4 : p2Run a7 [b4, b5, b6, b7] [t1, t2, x26, t0] cMid with ⟨p2Hi, cFin⟩
  rw [hr4] at hp2b
  dsimp only at hp2b
  obtain ⟨tr2b, c2b, hcm2b, hex2b, hpc2b, hnt2b, hnp2b, h1_2b, h2_2b⟩ := hp2b
  -- 8. Chain all 7 segments + apply slave_full_eq
  have hfull := slave_full_eq a3 a4 a5 a6 a7 b hbLen
  dsimp only at hfull
  rw [hr1, hbHiEq] at hfull
  rw [hbHiEq] at hr2
  rw [hr2, hr3, hr4] at hfull
  dsimp only at hfull
  have hrun : CoreIoExec (slaveCid isC1)
      (((((rI0.2.2.2 ++ tr1a) ++ rI1.2.2.2) ++ tr1b) ++ rI2.2.2.2) ++ tr2a ++ tr2b)
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = c2b ∧ im = im1b ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded (slaveCid isC1) im) := by
    have s1 := hblkI0.trans (hex1a.conseq (fun c im h => ⟨h.1, himI0 ▸ h.2.1⟩) (fun _ _ h => h))
    have s2 := s1.trans (hblkI1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
    have s3 := s2.trans (hex1b.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
    have s4 := s3.trans (hblkI2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
    have s5 := s4.trans (hex2a.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
    have s6 := s5.trans (hex2b.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
    simpa [List.append_assoc] using s6
  have hcmAll : commProj (((((rI0.2.2.2 ++ tr1a) ++ rI1.2.2.2) ++ tr1b) ++ rI2.2.2.2) ++
      tr2a ++ tr2b) = (slaveProdWords [a3, a4, a5, a6, a7] b).map (.fifoPush (slaveFid isC1)) := by
    rw [commProj_append, commProj_append, commProj_append, commProj_append,
      commProj_append, commProj_append,
      show commProj rI0.2.2.2 = [] from rfl, hcm1a,
      show commProj rI1.2.2.2 = [] from rfl, hcm1b,
      show commProj rI2.2.2.2 = [] from rfl, hcm2a, hcm2b]
    rw [← hfull]
    simp [List.map_append, List.append_assoc]
  exact ⟨_, c2b, im1b, hcmAll, hrun, hpc2b, hnt2b, hnp2b, hld1b, hag01b, h1_2b, h2_2b⟩

/-! ## 2. Public Entry Theorems: `fe_mul_2c_slave` & `fe_mul_2c_nodisp_slave` -/

@[expose] public section

private noncomputable def dispEntryA1Ops (isC1 : Bool) : List (Nat × MegaMiniOp × Nat) :=
  [(slaveBase isC1 + 0x00, .imm .addi .x2 .x2 (-64), 2),
   (slaveBase isC1 + 0x02, .sw .x1 .x2 52, 2),
   (slaveBase isC1 + 0x04, .fifoPop .x8 (slaveFid isC1), 2),
   (slaveBase isC1 + 0x06, .fifoPop .x9 (slaveFid isC1), 2),
   (slaveBase isC1 + 0x08, .fifoPop .x3 (slaveFid isC1), 2)]

private noncomputable def dispEntryA2Ops (isC1 : Bool) : List (Nat × MegaMiniOp × Nat) :=
  [(slaveBase isC1 + 0x0a, .fifoPop .x4 (slaveFid isC1), 2),
   (slaveBase isC1 + 0x0c, .swFifo (slaveFid isC1) .x2 48, 4),
   (slaveBase isC1 + 0x10, .swFifo (slaveFid isC1) .x2 0, 4),
   (slaveBase isC1 + 0x14, .swFifo (slaveFid isC1) .x2 4, 4)]

private noncomputable def dispEntryB1Ops (isC1 : Bool) : List (Nat × MegaMiniOp × Nat) :=
  [(slaveBase isC1 + 0x18, .swFifo (slaveFid isC1) .x2 8, 4),
   (slaveBase isC1 + 0x1c, .swFifo (slaveFid isC1) .x2 12, 4),
   (slaveBase isC1 + 0x20, .swFifo (slaveFid isC1) .x2 16, 4),
   (slaveBase isC1 + 0x24, .swFifo (slaveFid isC1) .x2 20, 4),
   (slaveBase isC1 + 0x28, .swFifo (slaveFid isC1) .x2 24, 4)]

private noncomputable def dispEntryB2Ops (isC1 : Bool) : List (Nat × MegaMiniOp × Nat) :=
  let ack : Int64 := if isC1 then 0x80 else 0x200
  [(slaveBase isC1 + 0x2c, .swFifo (slaveFid isC1) .x2 28, 4),
   (slaveBase isC1 + 0x30, .imm .addi .x13 .x0 ack, 4),
   (slaveBase isC1 + 0x34, .evSet .x13, 2),
   (slaveBase isC1 + 0x36, .bin .add .x12 .x0 .x2, 2)]

private noncomputable def nodispEntry1Ops (isC1 : Bool) : List (Nat × MegaMiniOp × Nat) :=
  [(slaveBase isC1 + 0x3c, .imm .addi .x2 .x2 (-64), 2),
   (slaveBase isC1 + 0x3e, .sw .x1 .x2 52, 2),
   (slaveBase isC1 + 0x40, .lw .x8 .x11 12, 2),
   (slaveBase isC1 + 0x42, .lw .x9 .x11 16, 2),
   (slaveBase isC1 + 0x44, .lw .x13 .x11 20, 2)]

private noncomputable def nodispEntry2Ops (isC1 : Bool) : List (Nat × MegaMiniOp × Nat) :=
  [(slaveBase isC1 + 0x46, .bin .add .x3 .x0 .x13, 2),
   (slaveBase isC1 + 0x48, .lw .x4 .x11 24, 4),
   (slaveBase isC1 + 0x4c, .lw .x13 .x11 28, 4),
   (slaveBase isC1 + 0x50, .sw .x13 .x2 48, 4)]

private theorem cert_dispEntryA1 (isC1 : Bool) :
    decodeMegaBlock (slaveCid isC1) (slaveBase isC1) 5 = some (dispEntryA1Ops isC1) := by
  cases isC1 <;> decide

private theorem cert_dispEntryA2 (isC1 : Bool) :
    decodeMegaBlock (slaveCid isC1) (slaveBase isC1 + 0x0a) 4 = some (dispEntryA2Ops isC1) := by
  cases isC1 <;> decide

private theorem cert_dispEntryB1 (isC1 : Bool) :
    decodeMegaBlock (slaveCid isC1) (slaveBase isC1 + 0x18) 5 = some (dispEntryB1Ops isC1) := by
  cases isC1 <;> decide

private theorem cert_dispEntryB2 (isC1 : Bool) :
    decodeMegaBlock (slaveCid isC1) (slaveBase isC1 + 0x2c) 4 = some (dispEntryB2Ops isC1) := by
  cases isC1 <;> decide

private theorem cert_nodispEntry1 (isC1 : Bool) :
    decodeMegaBlock (slaveCid isC1) (slaveBase isC1 + 0x3c) 5 = some (nodispEntry1Ops isC1) := by
  cases isC1 <;> decide

private theorem cert_nodispEntry2 (isC1 : Bool) :
    decodeMegaBlock (slaveCid isC1) (slaveBase isC1 + 0x46) 4 = some (nodispEntry2Ops isC1) := by
  cases isC1 <;> decide

private noncomputable def dispEntryATr (isC1 : Bool) (a3 a4 a5 a6 a7 b0 b1 : W32) : IoTr :=
  let b := slaveBase isC1
  let f := slaveFid isC1
  [(w32 (b + 0x00), .pure), (w32 (b + 0x02), .pure),
   (w32 (b + 0x04), .fifoPop f a3), (w32 (b + 0x06), .fifoPop f a4),
   (w32 (b + 0x08), .fifoPop f a5), (w32 (b + 0x0a), .fifoPop f a6),
   (w32 (b + 0x0c), .fifoPop f a7), (w32 (b + 0x10), .fifoPop f b0),
   (w32 (b + 0x14), .fifoPop f b1)]

private noncomputable def dispEntryBTr (isC1 : Bool) (b2 b3 b4 b5 b6 b7 : W32) : IoTr :=
  let b := slaveBase isC1
  let f := slaveFid isC1
  [(w32 (b + 0x18), .fifoPop f b2), (w32 (b + 0x1c), .fifoPop f b3),
   (w32 (b + 0x20), .fifoPop f b4), (w32 (b + 0x24), .fifoPop f b5),
   (w32 (b + 0x28), .fifoPop f b6), (w32 (b + 0x2c), .fifoPop f b7),
   (w32 (b + 0x30), .pure), (w32 (b + 0x34), .evSet (slaveAck isC1)),
   (w32 (b + 0x36), .pure)]

private theorem setSReg_with_pc (c : CSt) (npc : W32) (r : Reg) (v : W32) :
    setSReg { c with pc := npc } r v = { setSReg c r v with pc := npc } := by
  cases r <;> rfl

private theorem with_pc_with_pc (c : CSt) (p1 p2 : W32) :
    { { c with pc := p1 } with pc := p2 } = { c with pc := p2 } := rfl

private theorem setSReg_x13_comm (c : CSt) {r : Reg} (hr : r ≠ .x13) (v1 v2 : W32) :
    setSReg (setSReg c .x13 v1) r v2 = setSReg (setSReg c r v2) .x13 v1 := by
  rcases c with ⟨pc, regs, g, e, t, p⟩
  cases regs
  cases r <;> first | rfl | exact absurd rfl hr

private theorem setSReg_x13_overwrite (c : CSt) (v1 v2 : W32) :
    setSReg (setSReg c .x13 v1) .x13 v2 = setSReg c .x13 v2 := by
  rcases c with ⟨pc, regs, g, e, t, p⟩
  cases regs; rfl

private theorem setSReg_x13_self (c : CSt) :
    setSReg c .x13 (getSReg c .x13) = c := by
  rcases c with ⟨pc, regs, g, e, t, p⟩
  cases regs; rfl

private theorem dispEntryA_exec (isC1 : Bool) (c0 : CSt) (im0 : Imem)
    (a3 a4 a5 a6 a7 b0 b1 sp0 ra : W32)
    (hpc : c0.pc = w32 (slaveBase isC1))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (slaveCid isC1) im0)
    (hsp : getSReg c0 .x2 = sp0) (hra : getSReg c0 .x1 = ra)
    (hspLo : megaImageBytes (slaveCid isC1) + 64 ≤ sp0.toNat)
    (hspAlign : sp0.toNat % 4 = 0) (hspHi : sp0.toNat ≤ 0x1000) :
    let sp := sp0 - 64#32
    let imA := (((im0.writeWord ((sp + 52#32).extractLsb' 2 10) ra).writeWord
      ((sp + 48#32).extractLsb' 2 10) a7).writeWord
      ((sp + 0#32).extractLsb' 2 10) b0).writeWord
      ((sp + 4#32).extractLsb' 2 10) b1
    let cA := { setSReg (setSReg (setSReg (setSReg (setSReg c0 .x2 sp) .x8 a3) .x9 a4) .x3 a5)
      .x4 a6 with pc := w32 (slaveBase isC1 + 0x18) }
    commProj (dispEntryATr isC1 a3 a4 a5 a6 a7 b0 b1) =
      [a3, a4, a5, a6, a7, b0, b1].map (.fifoPop (slaveFid isC1)) ∧
    CoreIoExec (slaveCid isC1) (dispEntryATr isC1 a3 a4 a5 a6 a7 b0 b1)
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = cA ∧ im = imA ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded (slaveCid isC1) im) ∧
    cA.pc = w32 (slaveBase isC1 + 0x18) ∧ cA.trapped = false ∧ cA.pendingWb = none ∧
    MegaImemLoaded (slaveCid isC1) imA ∧
    getSReg cA .x2 = sp ∧ getSReg cA .x8 = a3 ∧ getSReg cA .x9 = a4 ∧
    getSReg cA .x3 = a5 ∧ getSReg cA .x4 = a6 := by
  dsimp only
  let sp := sp0 - 64#32
  have hspNat : sp.toNat = sp0.toNat - 64 := by
    change (sp0 - 64#32).toNat = sp0.toNat - 64
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; simp [BitVec.toNat_ofNat]
  have hspAdd : sp0 + (-64 : Int64).toBitVec.setWidth 32 = sp := by
    apply BitVec.eq_of_toNat_eq
    rw [show (-64 : Int64).toBitVec.setWidth 32 = 0xffffffc0#32 from rfl,
      BitVec.toNat_add, BitVec.toNat_ofNat, hspNat]; omega
  have hstk : ∀ off, off % 4 = 0 → off < 64 →
      isMegaStackWordAddr (slaveCid isC1) (sp + w32 off) := fun off h4 hlt =>
    addr_off_stack (slaveCid isC1) sp off (by omega) (by omega) (by omega) h4
  have hw2 : isWritableSReg .x2 = true := by decide
  have hw3 : isWritableSReg .x3 = true := by decide
  have hw4 : isWritableSReg .x4 = true := by decide
  have hw8 : isWritableSReg .x8 = true := by decide
  have hw9 : isWritableSReg .x9 = true := by decide
  have hpreA1 : MegaBlockPre (slaveCid isC1) (dispEntryA1Ops isC1) c0 im0 [a3, a4, a5] := by
    simp only [dispEntryA1Ops, MegaBlockPre, MegaMiniPre, execMegaMini, evalMegaImmOp,
      getSReg_with_pc,
      getSReg_setSReg_ite _ hw2, reduceCtorEq, ↓reduceIte, hsp, hspAdd,
      i64w (52 : Int64) 52#32, List.tail_cons, ne_eq, List.cons_ne_nil, not_false_eq_true]
    exact ⟨trivial, hstk 52 (by decide) (by decide), trivial, trivial, trivial, trivial⟩
  let rA1 := evalMegaBlock (dispEntryA1Ops isC1) c0 im0 [a3, a4, a5]
  have hblkA1 := coreIoExec_of_megaBlock (slaveCid isC1) 5 (slaveBase isC1) (dispEntryA1Ops isC1)
    (cert_dispEntryA1 isC1) c0 im0 [a3, a4, a5] hpc hnt hnp hld hpreA1
  dsimp only at hblkA1
  let imA1 := im0.writeWord ((sp + 52#32).extractLsb' 2 10) ra
  have himA1 : rA1.2.1 = imA1 := by
    simp only [rA1, dispEntryA1Ops, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw2, reduceCtorEq, ↓reduceIte, hsp, hra, hspAdd,
      i64w (52 : Int64) 52#32, imA1]
  have hldA1 : MegaImemLoaded (slaveCid isC1) imA1 :=
    megaImemLoaded_writeWord_stack hld (hstk 52 (by decide) (by decide))
  have hpcA1 : rA1.1.pc = w32 (slaveBase isC1 + 0x0a) := by
    rw [evalMegaBlock_pc, hpc]
    exact (fun x : Bool => show w32 (slaveBase x) + w32 (blockBytes (dispEntryA1Ops x)) =
      w32 (slaveBase x + 0x0a) by cases x <;> decide) isC1
  have htrA1 : rA1.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpA1 : rA1.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hcA1Eq : rA1.1 = { setSReg (setSReg (setSReg (setSReg c0 .x2 sp) .x8 a3) .x9 a4)
      .x3 a5 with pc := w32 (slaveBase isC1 + 0x0a) } := by
    have hpcStep : ((((c0.pc + 2#32) + 2#32) + 2#32) + 2#32) + 2#32 =
        w32 (slaveBase isC1 + 0x0a) := by rw [hpc]; cases isC1 <;> decide
    simp only [rA1, dispEntryA1Ops, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      setSReg_with_pc, List.headD, List.tail_cons, hsp, hspAdd, hpcStep]
  let cA1 := { setSReg (setSReg (setSReg (setSReg c0 .x2 sp) .x8 a3) .x9 a4)
    .x3 a5 with pc := w32 (slaveBase isC1 + 0x0a) }
  have hregA1 : getSReg cA1 .x2 = sp ∧ getSReg cA1 .x8 = a3 ∧ getSReg cA1 .x9 = a4 ∧
      getSReg cA1 .x3 = a5 := by
    simp only [cA1, getSReg_with_pc, getSReg_setSReg_ite _ hw2, getSReg_setSReg_ite _ hw3,
      getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw9, reduceCtorEq, ↓reduceIte, and_self]
  have hpreA2 : MegaBlockPre (slaveCid isC1) (dispEntryA2Ops isC1) cA1 imA1 [a6, a7, b0, b1] := by
    simp only [dispEntryA2Ops, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw4, reduceCtorEq, ↓reduceIte, hregA1.1,
      i64w (48 : Int64) 48#32, i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32,
      List.tail_cons, ne_eq, List.cons_ne_nil, not_false_eq_true]
    exact ⟨trivial, ⟨trivial, hstk 48 (by decide) (by decide)⟩,
      ⟨trivial, hstk 0 (by decide) (by decide)⟩, ⟨trivial, hstk 4 (by decide) (by decide)⟩, trivial⟩
  let rA2 := evalMegaBlock (dispEntryA2Ops isC1) cA1 imA1 [a6, a7, b0, b1]
  have hblkA2 := coreIoExec_of_megaBlock (slaveCid isC1) 4 (slaveBase isC1 + 0x0a)
    (dispEntryA2Ops isC1)
    (cert_dispEntryA2 isC1) cA1 imA1 [a6, a7, b0, b1] rfl
    (by simp only [cA1, setSReg_trapped, hnt])
    (by simp only [cA1, setSReg_pendingWb, hnp]) hldA1 hpreA2
  dsimp only at hblkA2
  have himA2 : rA2.2.1 =
      ((imA1.writeWord ((sp + 48#32).extractLsb' 2 10) a7).writeWord
        ((sp + 0#32).extractLsb' 2 10) b0).writeWord ((sp + 4#32).extractLsb' 2 10) b1 := by
    simp only [rA2, dispEntryA2Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw4, reduceCtorEq, ↓reduceIte, hregA1.1,
      List.headD, List.tail_cons, i64w (48 : Int64) 48#32, i64w (0 : Int64) 0#32,
        i64w (4 : Int64) 4#32]
  have hldA : MegaImemLoaded (slaveCid isC1)
      (((imA1.writeWord ((sp + 48#32).extractLsb' 2 10) a7).writeWord
        ((sp + 0#32).extractLsb' 2 10) b0).writeWord ((sp + 4#32).extractLsb' 2 10) b1) :=
    megaImemLoaded_writeWord_stack
      (megaImemLoaded_writeWord_stack
        (megaImemLoaded_writeWord_stack hldA1 (hstk 48 (by decide) (by decide)))
        (hstk 0 (by decide) (by decide))) (hstk 4 (by decide) (by decide))
  let cA := { setSReg (setSReg (setSReg (setSReg (setSReg c0 .x2 sp) .x8 a3) .x9 a4) .x3 a5)
    .x4 a6 with pc := w32 (slaveBase isC1 + 0x18) }
  have hcAEq : rA2.1 = cA := by
    have hpcStep : ((((w32 (slaveBase isC1 + 0x0a) + 2#32) + 4#32) + 4#32) + 4#32) =
        w32 (slaveBase isC1 + 0x18) := by cases isC1 <;> decide
    simp only [rA2, dispEntryA2Ops, evalMegaBlock, execMegaMini, setSReg_with_pc,
      List.headD, List.tail_cons, cA1, cA, hpcStep]
  have htr1 : rA1.2.2.2 =
      let b := slaveBase isC1; let f := slaveFid isC1
      [(w32 (b + 0x00), .pure), (w32 (b + 0x02), .pure),
       (w32 (b + 0x04), .fifoPop f a3), (w32 (b + 0x06), .fifoPop f a4),
       (w32 (b + 0x08), .fifoPop f a5)] := rfl
  have htr2 : rA2.2.2.2 =
      let b := slaveBase isC1; let f := slaveFid isC1
      [(w32 (b + 0x0a), .fifoPop f a6), (w32 (b + 0x0c), .fifoPop f a7),
       (w32 (b + 0x10), .fifoPop f b0), (w32 (b + 0x14), .fifoPop f b1)] := rfl
  have htrEq : rA1.2.2.2 ++ rA2.2.2.2 = dispEntryATr isC1 a3 a4 a5 a6 a7 b0 b1 := by
    rw [htr1, htr2]; rfl
  have hrun1 : CoreIoExec (slaveCid isC1) rA1.2.2.2
      (fun c im => c = c0 ∧ im = im0) (fun c im => c = cA1 ∧ im = imA1) :=
    hblkA1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1.trans hcA1Eq, himA1 ▸ h.2.1⟩)
  have hrun : CoreIoExec (slaveCid isC1) (rA1.2.2.2 ++ rA2.2.2.2)
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = cA ∧ im = (((im0.writeWord ((sp + 52#32).extractLsb' 2 10) ra).writeWord
        ((sp + 48#32).extractLsb' 2 10) a7).writeWord
        ((sp + 0#32).extractLsb' 2 10) b0).writeWord ((sp + 4#32).extractLsb' 2 10) b1 ∧
        c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded (slaveCid isC1) im) :=
    hrun1.trans (hblkA2.conseq (fun _ _ h => h)
      (fun _ _ h => ⟨hcAEq ▸ h.1, himA2 ▸ h.2.1, h.2.2⟩))
  rw [htrEq] at hrun
  refine ⟨by cases isC1 <;> rfl, hrun, rfl,
    by simp only [setSReg_trapped, hnt], by simp only [setSReg_pendingWb, hnp], hldA, ?_⟩
  simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw2, getSReg_setSReg_ite _ hw3,
    getSReg_setSReg_ite _ hw4, getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw9,
    reduceCtorEq, ↓reduceIte, and_self]

private theorem dispEntryB_exec (isC1 : Bool) (cA : CSt) (imA : Imem)
    (a3 a4 a5 a6 b2 b3 b4 b5 b6 b7 sp : W32)
    (hpc : cA.pc = w32 (slaveBase isC1 + 0x18))
    (hnt : cA.trapped = false) (hnp : cA.pendingWb = none)
    (hld : MegaImemLoaded (slaveCid isC1) imA)
    (hsp : getSReg cA .x2 = sp) (h8 : getSReg cA .x8 = a3) (h9 : getSReg cA .x9 = a4)
    (h3 : getSReg cA .x3 = a5) (h4 : getSReg cA .x4 = a6)
    (hspLo : megaImageBytes (slaveCid isC1) ≤ sp.toNat)
    (hspAlign : sp.toNat % 4 = 0) (hspHi : sp.toNat + 64 ≤ 0x1000) :
    let imD := ((((((imA.writeWord ((sp + 8#32).extractLsb' 2 10) b2).writeWord
      ((sp + 12#32).extractLsb' 2 10) b3).writeWord
      ((sp + 16#32).extractLsb' 2 10) b4).writeWord
      ((sp + 20#32).extractLsb' 2 10) b5).writeWord
      ((sp + 24#32).extractLsb' 2 10) b6).writeWord
      ((sp + 28#32).extractLsb' 2 10) b7)
    let cD := { setSReg (setSReg cA .x13 (if isC1 then 0x80#32 else 0x200#32)) .x12 sp
      with pc := w32 (slaveBase isC1 + 0x38) }
    commProj (dispEntryBTr isC1 b2 b3 b4 b5 b6 b7) =
      [b2, b3, b4, b5, b6, b7].map (.fifoPop (slaveFid isC1)) ++ [.evSet (slaveAck isC1)] ∧
    CoreIoExec (slaveCid isC1) (dispEntryBTr isC1 b2 b3 b4 b5 b6 b7)
      (fun c im => c = cA ∧ im = imA)
      (fun c im => c = cD ∧ im = imD ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded (slaveCid isC1) im) ∧
    cD.pc = w32 (slaveBase isC1 + 0x38) ∧ cD.trapped = false ∧ cD.pendingWb = none ∧
    MegaImemLoaded (slaveCid isC1) imD ∧
    getSReg cD .x2 = sp ∧ getSReg cD .x8 = a3 ∧ getSReg cD .x9 = a4 ∧
    getSReg cD .x3 = a5 ∧ getSReg cD .x4 = a6 ∧ getSReg cD .x12 = sp := by
  dsimp only
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hstk : ∀ off, off % 4 = 0 → off < 64 →
      isMegaStackWordAddr (slaveCid isC1) (sp + w32 off) := fun off h4 hlt =>
    addr_off_stack (slaveCid isC1) sp off hspLo (by omega) hspAlign h4
  have hpreB1 : MegaBlockPre (slaveCid isC1) (dispEntryB1Ops isC1) cA imA [b2, b3, b4, b5, b6] := by
    simp only [dispEntryB1Ops, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
      hsp, i64w (8 : Int64) 8#32, i64w (12 : Int64) 12#32, i64w (16 : Int64) 16#32,
      i64w (20 : Int64) 20#32, i64w (24 : Int64) 24#32,
      List.tail_cons, ne_eq, List.cons_ne_nil, not_false_eq_true]
    exact ⟨⟨trivial, hstk 8 (by decide) (by decide)⟩, ⟨trivial, hstk 12 (by decide) (by decide)⟩,
      ⟨trivial, hstk 16 (by decide) (by decide)⟩, ⟨trivial, hstk 20 (by decide) (by decide)⟩,
      ⟨trivial, hstk 24 (by decide) (by decide)⟩, trivial⟩
  let rB1 := evalMegaBlock (dispEntryB1Ops isC1) cA imA [b2, b3, b4, b5, b6]
  have hblkB1 := coreIoExec_of_megaBlock (slaveCid isC1) 5 (slaveBase isC1 + 0x18)
    (dispEntryB1Ops isC1)
    (cert_dispEntryB1 isC1) cA imA [b2, b3, b4, b5, b6] hpc hnt hnp hld hpreB1
  dsimp only at hblkB1
  let imB1 := ((((imA.writeWord ((sp + 8#32).extractLsb' 2 10) b2).writeWord
    ((sp + 12#32).extractLsb' 2 10) b3).writeWord
    ((sp + 16#32).extractLsb' 2 10) b4).writeWord
    ((sp + 20#32).extractLsb' 2 10) b5).writeWord ((sp + 24#32).extractLsb' 2 10) b6
  have himB1 : rB1.2.1 = imB1 := by
    simp only [rB1, dispEntryB1Ops, evalMegaBlock, execMegaMini, getSReg_with_pc, hsp,
      List.headD, List.tail_cons, i64w (8 : Int64) 8#32, i64w (12 : Int64) 12#32,
      i64w (16 : Int64) 16#32, i64w (20 : Int64) 20#32, i64w (24 : Int64) 24#32, imB1]
  have hldB1 : MegaImemLoaded (slaveCid isC1) imB1 :=
    megaImemLoaded_writeWord_stack
      (megaImemLoaded_writeWord_stack
        (megaImemLoaded_writeWord_stack
          (megaImemLoaded_writeWord_stack
            (megaImemLoaded_writeWord_stack hld (hstk 8 (by decide) (by decide)))
            (hstk 12 (by decide) (by decide))) (hstk 16 (by decide) (by decide)))
        (hstk 20 (by decide) (by decide))) (hstk 24 (by decide) (by decide))
  let cB1 := { cA with pc := w32 (slaveBase isC1 + 0x2c) }
  have hcB1Eq : rB1.1 = cB1 := by
    have hpcStep : ((((cA.pc + 4#32) + 4#32) + 4#32) + 4#32) + 4#32 =
        w32 (slaveBase isC1 + 0x2c) := by rw [hpc]; cases isC1 <;> decide
    simp only [rB1, dispEntryB1Ops, evalMegaBlock, execMegaMini, cB1, hpcStep]
  have hpreB2 : MegaBlockPre (slaveCid isC1) (dispEntryB2Ops isC1) cB1 imB1 [b7] := by
    simp only [dispEntryB2Ops, MegaBlockPre, MegaMiniPre, cB1, getSReg_with_pc, hsp,
      i64w (28 : Int64) 28#32, ne_eq, List.cons_ne_nil, not_false_eq_true]
    exact ⟨⟨trivial, hstk 28 (by decide) (by decide)⟩, trivial, trivial, trivial, trivial⟩
  let rD := evalMegaBlock (dispEntryB2Ops isC1) cB1 imB1 [b7]
  have hblkB2 := coreIoExec_of_megaBlock (slaveCid isC1) 4 (slaveBase isC1 + 0x2c)
    (dispEntryB2Ops isC1)
    (cert_dispEntryB2 isC1) cB1 imB1 [b7] rfl hnt hnp hldB1 hpreB2
  dsimp only at hblkB2
  have himD : rD.2.1 = imB1.writeWord ((sp + 28#32).extractLsb' 2 10) b7 := by
    simp only [rD, dispEntryB2Ops, evalMegaBlock, execMegaMini, getSReg_with_pc, cB1, hsp,
      List.headD, List.tail_cons, i64w (28 : Int64) 28#32]
  have hldD : MegaImemLoaded (slaveCid isC1) (imB1.writeWord ((sp + 28#32).extractLsb' 2 10) b7) :=
    megaImemLoaded_writeWord_stack hldB1 (hstk 28 (by decide) (by decide))
  let cD := { setSReg (setSReg cA .x13 (if isC1 then 0x80#32 else 0x200#32)) .x12 sp
    with pc := w32 (slaveBase isC1 + 0x38) }
  have hcDEq : rD.1 = cD := by
    have hpcStep : (((w32 (slaveBase isC1 + 0x2c) + 4#32) + 4#32) + 2#32) + 2#32 =
        w32 (slaveBase isC1 + 0x38) := by cases isC1 <;> decide
    have hackEq : (0#32 + (if isC1 then (0x80 : Int64) else 0x200).toBitVec.setWidth 32) =
        if isC1 then 0x80#32 else 0x200#32 := by cases isC1 <;> decide
    have hx0 : getSReg cA .x0 = 0#32 := rfl
    simp only [rD, dispEntryB2Ops, evalMegaBlock, execMegaMini, evalMegaImmOp, evalMegaBinOp,
      getSReg_with_pc, setSReg_with_pc, getSReg_setSReg_ite _ hw13,
      reduceCtorEq, ↓reduceIte, cB1, hx0, hsp, BitVec.zero_add, hackEq, hpcStep, cD]
  have htrB1 : rB1.2.2.2 =
      let b := slaveBase isC1; let f := slaveFid isC1
      [(w32 (b + 0x18), .fifoPop f b2), (w32 (b + 0x1c), .fifoPop f b3),
       (w32 (b + 0x20), .fifoPop f b4), (w32 (b + 0x24), .fifoPop f b5),
       (w32 (b + 0x28), .fifoPop f b6)] := rfl
  have htrB2 : rD.2.2.2 =
      let b := slaveBase isC1; let f := slaveFid isC1
      [(w32 (b + 0x2c), .fifoPop f b7), (w32 (b + 0x30), .pure),
       (w32 (b + 0x34), .evSet (slaveAck isC1)), (w32 (b + 0x36), .pure)] := by
    have hackW : ((0#32 + (if isC1 then (0x80 : Int64) else 0x200).toBitVec.setWidth 32).extractLsb'
      0 24) =
        slaveAck isC1 := by cases isC1 <;> decide
    have hx0 : getSReg cA .x0 = 0#32 := rfl
    dsimp only [rD, dispEntryB2Ops, evalMegaBlock, execMegaMini, evalMegaImmOp, List.headD,
      List.tail_cons, cB1]
    simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw13, ↓reduceIte, hx0, hackW]
  have htrEq : rB1.2.2.2 ++ rD.2.2.2 = dispEntryBTr isC1 b2 b3 b4 b5 b6 b7 := by
    rw [htrB1, htrB2]; rfl
  have hrun1 : CoreIoExec (slaveCid isC1) rB1.2.2.2
      (fun c im => c = cA ∧ im = imA) (fun c im => c = cB1 ∧ im = imB1) :=
    hblkB1.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcB1Eq ▸ h.1, himB1 ▸ h.2.1⟩)
  have hrun : CoreIoExec (slaveCid isC1) (rB1.2.2.2 ++ rD.2.2.2)
      (fun c im => c = cA ∧ im = imA)
      (fun c im => c = cD ∧ im = imB1.writeWord ((sp + 28#32).extractLsb' 2 10) b7 ∧
        c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded (slaveCid isC1) im) :=
    hrun1.trans (hblkB2.conseq (fun _ _ h => h)
      (fun _ _ h => ⟨hcDEq ▸ h.1, himD ▸ h.2.1, h.2.2⟩))
  rw [htrEq] at hrun
  refine ⟨by cases isC1 <;> rfl, hrun, rfl,
    by simp only [setSReg_trapped, hnt], by simp only [setSReg_pendingWb, hnp], hldD, ?_⟩
  simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw13,
    reduceCtorEq, ↓reduceIte, hsp, h8, h9, h3, h4, and_self]

theorem fe_mul_2c_slave_x13_exec (isC1 : Bool) (c0 : CSt) (im0 : Imem)
    (aHi b : L32) (sp0 ra : W32)
    (haLen : aHi.length = 5) (hbLen : b.length = 8)
    (hpc : c0.pc = w32 (slaveBase isC1))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (slaveCid isC1) im0)
    (hsp : getSReg c0 .x2 = sp0) (hra : getSReg c0 .x1 = ra)
    (hspLo : megaImageBytes (slaveCid isC1) + 64 ≤ sp0.toNat)
    (hspAlign : sp0.toNat % 4 = 0) (hspHi : sp0.toNat ≤ 0x1000)
    (hraEven : ra &&& ~~~1#32 = ra) :
    ∃ tr c1 im1,
      commProj tr =
        aHi.map (.fifoPop (slaveFid isC1)) ++
        b.map (.fifoPop (slaveFid isC1)) ++
        [.evSet (slaveAck isC1)] ++
        (slaveProdWords aHi b).map (.fifoPush (slaveFid isC1)) ∧
      CoreIoExec (slaveCid isC1) tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (slaveCid isC1) im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      MegaImemLoaded (slaveCid isC1) im1 ∧
      imemAgreeOutside im0 im1 ((sp0.toNat - 64) / 4) (sp0.toNat / 4) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  rcases haEq : aHi with _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩ <;>
    try (simp [haEq] at haLen)
  rcases hbEq : b with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp [hbEq] at hbLen)
  subst haEq; subst hbEq
  let sp := sp0 - 64#32
  have hspNat : sp.toNat = sp0.toNat - 64 := by
    change (sp0 - 64#32).toNat = sp0.toNat - 64
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; simp [BitVec.toNat_ofNat]
  have hspBack : sp + 64#32 = sp0 := by
    apply BitVec.eq_of_toNat_eq; rw [w32_add_nat_eq sp 64 (by omega), hspNat]; omega
  have hsp4 : sp.toNat % 4 = 0 := by omega
  let imA := (((im0.writeWord ((sp + 52#32).extractLsb' 2 10) ra).writeWord
    ((sp + 48#32).extractLsb' 2 10) a7).writeWord
    ((sp + 0#32).extractLsb' 2 10) b0).writeWord ((sp + 4#32).extractLsb' 2 10) b1
  let imD := ((((((imA.writeWord ((sp + 8#32).extractLsb' 2 10) b2).writeWord
    ((sp + 12#32).extractLsb' 2 10) b3).writeWord
    ((sp + 16#32).extractLsb' 2 10) b4).writeWord
    ((sp + 20#32).extractLsb' 2 10) b5).writeWord
    ((sp + 24#32).extractLsb' 2 10) b6).writeWord ((sp + 28#32).extractLsb' 2 10) b7)
  let cA := { setSReg (setSReg (setSReg (setSReg (setSReg c0 .x2 sp) .x8 a3) .x9 a4) .x3 a5)
    .x4 a6 with pc := w32 (slaveBase isC1 + 0x18) }
  let cD := { setSReg (setSReg cA .x13 (if isC1 then 0x80#32 else 0x200#32)) .x12 sp
    with pc := w32 (slaveBase isC1 + 0x38) }
  obtain ⟨hcmA, _, hpcA, hntA, hnpA, hldA, hspA, h8A, h9A, h3A, h4A⟩ :=
    dispEntryA_exec isC1 c0 im0 a3 a4 a5 a6 a7 b0 b1 sp0 ra hpc hnt hnp hld hsp hra hspLo hspAlign
      hspHi
  obtain ⟨hcmB, _, hpcD, hntD, hnpD, hldD, hspD, h8D, h9D, h3D, h4D, h12D⟩ :=
    dispEntryB_exec isC1 cA imA a3 a4 a5 a6 b2 b3 b4 b5 b6 b7 sp hpcA hntA hnpA hldA
      hspA h8A h9A h3A h4A (by omega) hsp4 (by omega)
  have hexAB : CoreIoExec (slaveCid isC1)
      (dispEntryATr isC1 a3 a4 a5 a6 a7 b0 b1 ++ dispEntryBTr isC1 b2 b3 b4 b5 b6 b7)
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => c = cD ∧ im = imD ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded (slaveCid isC1) im) := by
    have hE := CoreIoExec.exists_elim
      (P := fun (v : W32) c im => c = setSReg c0 .x13 v ∧ im = im0)
      (Q := fun c im => c = cD ∧ im = imD ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded (slaveCid isC1) im) fun v => by
      have hw13 : isWritableSReg .x13 = true := by decide
      obtain ⟨_, hexAv, hpcAv, hntAv, hnpAv, hldAv, hspAv, h8Av, h9Av, h3Av, h4Av⟩ :=
        dispEntryA_exec isC1 (setSReg c0 .x13 v) im0 a3 a4 a5 a6 a7 b0 b1 sp0 ra
          (by rw [setSReg_pc, hpc]) (by rw [setSReg_trapped, hnt])
          (by rw [setSReg_pendingWb, hnp]) hld
          (by simp [getSReg_setSReg_ite _ hw13, hsp])
          (by simp [getSReg_setSReg_ite _ hw13, hra]) hspLo hspAlign hspHi
      obtain ⟨_, hexBv, _⟩ :=
        dispEntryB_exec isC1 _ imA a3 a4 a5 a6 b2 b3 b4 b5 b6 b7 sp hpcAv hntAv hnpAv hldAv
          hspAv h8Av h9Av h3Av h4Av (by omega) hsp4 (by omega)
      have hcDEqV :
          { setSReg (setSReg { setSReg (setSReg (setSReg (setSReg (setSReg (setSReg c0 .x13 v)
            .x2 sp) .x8 a3) .x9 a4) .x3 a5) .x4 a6 with pc := w32 (slaveBase isC1 + 0x18) }
            .x13 (if isC1 then 0x80#32 else 0x200#32)) .x12 sp
            with pc := w32 (slaveBase isC1 + 0x38) } = cD := by
        simp only [cD, cA, setSReg_with_pc,
          setSReg_x13_comm _ (by decide : Reg.x2 ≠ .x13),
          setSReg_x13_comm _ (by decide : Reg.x8 ≠ .x13),
          setSReg_x13_comm _ (by decide : Reg.x9 ≠ .x13),
          setSReg_x13_comm _ (by decide : Reg.x3 ≠ .x13),
          setSReg_x13_comm _ (by decide : Reg.x4 ≠ .x13),
          setSReg_x13_overwrite]
      exact (hexAv.trans (hexBv.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).conseq
        (fun _ _ h => h) (fun c im h => ⟨hcDEqV ▸ h.1, h.2⟩)
    exact hE.conseq (fun _ _ ⟨⟨v, hc⟩, hi⟩ => ⟨v, hc, hi⟩) (fun _ _ h => h)
  let im0' := (im0.writeWord ((sp + 52#32).extractLsb' 2 10) ra).writeWord
    ((sp + 48#32).extractLsb' 2 10) a7
  obtain ⟨hbD, hagB8⟩ := readWords_write8 im0' sp b0 b1 b2 b3 b4 b5 b6 b7 hsp4 (by omega)
  have hag0' : imemAgreeOutside im0 im0' (sp.toNat / 4) (sp0.toNat / 4) :=
    imemAgreeOutside_trans
      (imemAgreeOutside_writeWord_addr (by rw [w32_add_nat_eq sp 52 (by omega)]; omega)
        (by rw [w32_add_nat_eq sp 52 (by omega)]; omega)
        (by rw [w32_add_nat_eq sp 52 (by omega)]; omega))
      (imemAgreeOutside_writeWord_addr (by rw [w32_add_nat_eq sp 48 (by omega)]; omega)
        (by rw [w32_add_nat_eq sp 48 (by omega)]; omega)
        (by rw [w32_add_nat_eq sp 48 (by omega)]; omega))
  have hagD : imemAgreeOutside im0 imD (sp.toNat / 4) (sp0.toNat / 4) :=
    imemAgreeOutside_trans hag0' (imemAgreeOutside_mono hagB8 (Nat.le_refl _) (by omega))
  have hraD : imD.readWord ((sp + 52#32).extractLsb' 2 10) = ra := by
    rw [hagB8 _ (Or.inr (by rw [w32_extract_eq_of_add sp 52 (by omega)]; omega))]
    rw [readWord_writeWord_of_ne_addr _ _ _ a7
      (by rw [w32_add_nat_eq sp 48 (by omega)]; omega)
      (by rw [w32_add_nat_eq sp 52 (by omega)]; omega)
      (by rw [w32_add_nat_eq sp 48 (by omega), w32_add_nat_eq sp 52 (by omega)]; omega)]
    exact WordMem.readWord_writeWord_same _ _ _
  have ha7D : imD.readWord ((sp + 48#32).extractLsb' 2 10) = a7 := by
    rw [hagB8 _ (Or.inr (by rw [w32_extract_eq_of_add sp 48 (by omega)]; omega))]
    exact WordMem.readWord_writeWord_same _ _ _
  have hjmp := coreIoExec_jal_tgt (slaveCid isC1) (slaveBase isC1 + 0x38) .x0 28 2
    (w32 (slaveBase isC1 + 0x54)) (w32 (slaveBase isC1 + 0x3a)) (cert_dispJump isC1)
    ((fun x : Bool => show w32 (slaveBase x + 0x38) + 2#32 =
      w32 (slaveBase x + 0x3a) by cases x <;> decide) isC1)
    ((fun x : Bool => show w32 (slaveBase x + 0x38) + (28 : Int64).toBitVec.setWidth 32 =
      w32 (slaveBase x + 0x54) by cases x <;> decide) isC1)
    (slave_pc_even isC1 0x54 (by decide) (by decide)) cD imD hpcD hntD hnpD hldD
  let cJ := { setSReg cD .x0 (w32 (slaveBase isC1 + 0x3a)) with pc := w32 (slaveBase isC1 + 0x54) }
  have hgetJ : ∀ r, getSReg cJ r = getSReg cD r := fun r => by simp [cJ, setSReg, getSReg_with_pc]
  obtain ⟨trBody, c1, im1, hcmBody, hexBody, hpc1, hnt1, hnp1, hld1, hagB, h1_1, h2_1⟩ :=
    slave_body_exec isC1 cJ imD a3 a4 a5 a6 a7 [b0, b1, b2, b3, b4, b5, b6, b7] sp sp ra
      rfl rfl hntD hnpD hldD ((hgetJ .x8).trans h8D) ((hgetJ .x9).trans h9D)
      ((hgetJ .x3).trans h3D) ((hgetJ .x4).trans h4D) ((hgetJ .x12).trans h12D)
      ((hgetJ .x2).trans hspD) (by omega) hsp4 (by omega) ha7D hraD hraEven hsp4 (by omega)
      hbD (Or.inl (Nat.le_refl _))
  have hagAll : imemAgreeOutside im0 im1 ((sp0.toNat - 64) / 4) (sp0.toNat / 4) := by
    rw [← hspNat]
    exact imemAgreeOutside_trans hagD (imemAgreeOutside_mono hagB (by omega) (by omega))
  have hrun := (hexAB.trans (hjmp.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hexBody.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
  refine ⟨_, c1, im1,
    by rw [commProj_append, commProj_append, commProj_append, hcmA, hcmB, hcmBody]
       simp only [commProj, BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte,
         List.map, List.cons_append, List.nil_append],
    hrun, hpc1, hnt1, hnp1, hld1, hagAll, h1_1, by rw [h2_1, hspBack]⟩

theorem fe_mul_2c_slave_exec (isC1 : Bool) (c0 : CSt) (im0 : Imem)
    (aHi b : L32) (sp0 ra : W32)
    (haLen : aHi.length = 5) (hbLen : b.length = 8)
    (hpc : c0.pc = w32 (slaveBase isC1))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (slaveCid isC1) im0)
    (hsp : getSReg c0 .x2 = sp0) (hra : getSReg c0 .x1 = ra)
    (hspLo : megaImageBytes (slaveCid isC1) + 64 ≤ sp0.toNat)
    (hspAlign : sp0.toNat % 4 = 0) (hspHi : sp0.toNat ≤ 0x1000)
    (hraEven : ra &&& ~~~1#32 = ra) :
    ∃ tr c1 im1,
      commProj tr =
        aHi.map (.fifoPop (slaveFid isC1)) ++
        b.map (.fifoPop (slaveFid isC1)) ++
        [.evSet (slaveAck isC1)] ++
        (slaveProdWords aHi b).map (.fifoPush (slaveFid isC1)) ∧
      CoreIoExec (slaveCid isC1) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (slaveCid isC1) im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      MegaImemLoaded (slaveCid isC1) im1 ∧
      imemAgreeOutside im0 im1 ((sp0.toNat - 64) / 4) (sp0.toNat / 4) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  obtain ⟨tr, c1, im1, hcm, hex, hrest⟩ :=
    fe_mul_2c_slave_x13_exec isC1 c0 im0 aHi b sp0 ra haLen hbLen hpc hnt hnp hld hsp hra
      hspLo hspAlign hspHi hraEven
  exact ⟨tr, c1, im1, hcm,
    hex.conseq (fun _ _ ⟨hc, hi⟩ => ⟨⟨getSReg c0 .x13, by rw [setSReg_x13_self]; exact hc⟩, hi⟩)
      (fun _ _ h => h),
    hrest⟩

theorem fe_mul_2c_nodisp_slave_exec (isC1 : Bool) (c0 : CSt) (im0 : Imem)
    (aHi b : L32) (aPtr bPtr sp0 ra : W32)
    (haLen : aHi.length = 5) (hbLen : b.length = 8)
    (hpc : c0.pc = w32 (slaveBase isC1 + 0x3c))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (slaveCid isC1) im0)
    (hsp : getSReg c0 .x2 = sp0) (hra : getSReg c0 .x1 = ra)
    (ha1 : getSReg c0 .x11 = aPtr) (ha2 : getSReg c0 .x12 = bPtr)
    (hspLo : megaImageBytes (slaveCid isC1) + 64 ≤ sp0.toNat)
    (hspAlign : sp0.toNat % 4 = 0) (hspHi : sp0.toNat ≤ 0x1000)
    (hraEven : ra &&& ~~~1#32 = ra)
    (haAlign : aPtr.toNat % 4 = 0) (haHi : aPtr.toNat + 32 ≤ 0x1000)
    (haRead : readWords im0 (aPtr + 12#32) 5 = aHi)
    (haDisj : aPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ aPtr.toNat)
    (hbAlign : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000)
    (hbRead : readWords im0 bPtr 8 = b)
    (hbDisj : bPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ bPtr.toNat) :
    ∃ tr c1 im1,
      commProj tr = (slaveProdWords aHi b).map (.fifoPush (slaveFid isC1)) ∧
      CoreIoExec (slaveCid isC1) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (slaveCid isC1) im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      MegaImemLoaded (slaveCid isC1) im1 ∧
      imemAgreeOutside im0 im1 ((sp0.toNat - 64) / 4) (sp0.toNat / 4) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  rcases haEq : aHi with _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩ <;>
    try (simp [haEq] at haLen)
  let sp := sp0 - 64#32
  have hspNat : sp.toNat = sp0.toNat - 64 := by
    change (sp0 - 64#32).toNat = sp0.toNat - 64
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
    simp [BitVec.toNat_ofNat]
  have hspAdd : sp0 + (-64 : Int64).toBitVec.setWidth 32 = sp := by
    apply BitVec.eq_of_toNat_eq
    rw [show (-64 : Int64).toBitVec.setWidth 32 = 0xffffffc0#32 from rfl,
      BitVec.toNat_add, BitVec.toNat_ofNat, hspNat]
    omega
  have hspBack : sp + 64#32 = sp0 := by
    apply BitVec.eq_of_toNat_eq
    rw [w32_add_nat_eq sp 64 (by omega), hspNat]
    omega
  have hsp4 : sp.toNat % 4 = 0 := by omega
  have hstk52 : isMegaStackWordAddr (slaveCid isC1) (sp + 52#32) :=
    addr_off_stack (slaveCid isC1) sp 52 (by omega) (by omega) hsp4 (by decide)
  have hstk48 : isMegaStackWordAddr (slaveCid isC1) (sp + 48#32) :=
    addr_off_stack (slaveCid isC1) sp 48 (by omega) (by omega) hsp4 (by decide)
  have ha12Nat : (aPtr + 12#32).toNat = aPtr.toNat + 12 := w32_add_nat_eq aPtr 12 (by omega)
  have haCell : ∀ (k : Nat) (hk : k < 5),
      im0.readWord ((aPtr + w32 (12 + 4 * k)).extractLsb' 2 10) =
        [a3, a4, a5, a6, a7][k]'hk := fun k hk => by
    have hg := readWords_getElem im0 (aPtr + 12#32) 5 k hk (by omega)
    have hadd : aPtr + 12#32 + w32 (4 * k) = aPtr + w32 (12 + 4 * k) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hadd] at hg
    rw [← hg]
    simp only [haRead, haEq]
  have hw2 : isWritableSReg .x2 = true := by decide
  have hw3 : isWritableSReg .x3 = true := by decide
  have hw4 : isWritableSReg .x4 = true := by decide
  have hw8 : isWritableSReg .x8 = true := by decide
  have hw9 : isWritableSReg .x9 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have haReadAfterRa : ∀ (k : Nat) (hk : k < 5),
      (im0.writeWord ((sp + 52#32).extractLsb' 2 10) ra).readWord
        ((aPtr + w32 (12 + 4 * k)).extractLsb' 2 10) = [a3, a4, a5, a6, a7][k]'hk := fun k hk => by
    rw [readWord_writeWord_of_ne_addr im0 _ _ ra
      (by rw [w32_add_nat_eq sp 52 (by omega)]; omega)
      (by rw [w32_add_nat_eq aPtr (12 + 4 * k) (by omega)]; omega)
      (by rw [w32_add_nat_eq sp 52 (by omega), w32_add_nat_eq aPtr (12 + 4 * k) (by omega)]; omega)]
    exact haCell k hk
  have hpreN1 : MegaBlockPre (slaveCid isC1) (nodispEntry1Ops isC1) c0 im0 [] := by
    simp only [nodispEntry1Ops, MegaBlockPre, MegaMiniPre, execMegaMini, evalMegaImmOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw2, getSReg_setSReg_ite _ hw8,
      getSReg_setSReg_ite _ hw9, reduceCtorEq, ↓reduceIte,
      hsp, ha1, hspAdd, i64w (52 : Int64) 52#32, i64w (12 : Int64) 12#32,
      i64w (16 : Int64) 16#32, i64w (20 : Int64) 20#32]
    exact ⟨trivial, hstk52, addr_off_local aPtr 12 (by omega) haAlign (by decide),
      addr_off_local aPtr 16 (by omega) haAlign (by decide),
      addr_off_local aPtr 20 (by omega) haAlign (by decide), trivial⟩
  let rN1 := evalMegaBlock (nodispEntry1Ops isC1) c0 im0 []
  have hblkN1 := coreIoExec_of_megaBlock (slaveCid isC1) 5 (slaveBase isC1 + 0x3c)
    (nodispEntry1Ops isC1) (cert_nodispEntry1 isC1) c0 im0 [] hpc hnt hnp hld hpreN1
  dsimp only at hblkN1
  let imN1 := im0.writeWord ((sp + 52#32).extractLsb' 2 10) ra
  have himN1 : rN1.2.1 = imN1 := by
    simp only [rN1, nodispEntry1Ops, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw2, reduceCtorEq, ↓reduceIte, hsp, hra, hspAdd,
      i64w (52 : Int64) 52#32, imN1]
  have hldN1 : MegaImemLoaded (slaveCid isC1) imN1 := megaImemLoaded_writeWord_stack hld hstk52
  have hpcN1 : rN1.1.pc = w32 (slaveBase isC1 + 0x46) := by
    rw [evalMegaBlock_pc, hpc]
    exact (fun x : Bool => show w32 (slaveBase x + 0x3c) + w32 (blockBytes (nodispEntry1Ops x)) =
      w32 (slaveBase x + 0x46) by cases x <;> decide) isC1
  have htrN1 : rN1.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpN1 : rN1.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hregN1 : getSReg rN1.1 .x2 = sp ∧ getSReg rN1.1 .x8 = a3 ∧ getSReg rN1.1 .x9 = a4 ∧
      getSReg rN1.1 .x13 = a5 ∧ getSReg rN1.1 .x11 = aPtr ∧ getSReg rN1.1 .x12 = bPtr := by
    simp only [rN1, nodispEntry1Ops, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw2, getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw9,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hsp, hra, ha1, ha2, hspAdd,
      i64w (52 : Int64) 52#32, i64w (12 : Int64) 12#32, i64w (16 : Int64) 16#32,
      i64w (20 : Int64) 20#32, haReadAfterRa 0 (by decide), haReadAfterRa 1 (by decide),
      haReadAfterRa 2 (by decide)]
    exact ⟨trivial, rfl, rfl, rfl, trivial, trivial⟩
  have hcmN1 : commProj rN1.2.2.2 = [] := rfl
  obtain ⟨cN1, trN1, hblkN1', hpcN1', htrN1', hnpN1', hcmN1', hregN1'⟩ :
      ∃ cN1 trN1,
        CoreIoExec (slaveCid isC1) trN1 (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = cN1 ∧ im = imN1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded (slaveCid isC1) im) ∧
        cN1.pc = w32 (slaveBase isC1 + 0x46) ∧ cN1.trapped = false ∧ cN1.pendingWb = none ∧
        commProj trN1 = [] ∧
        (getSReg cN1 .x2 = sp ∧ getSReg cN1 .x8 = a3 ∧ getSReg cN1 .x9 = a4 ∧
          getSReg cN1 .x13 = a5 ∧ getSReg cN1 .x11 = aPtr ∧ getSReg cN1 .x12 = bPtr) :=
    ⟨rN1.1, rN1.2.2.2, hblkN1.conseq (fun _ _ h => h) (fun c im h => ⟨h.1, himN1 ▸ h.2.1, h.2.2⟩),
      hpcN1, htrN1, hnpN1, hcmN1, hregN1⟩
  have hpreN2 : MegaBlockPre (slaveCid isC1) (nodispEntry2Ops isC1) cN1 imN1 [] := by
    simp only [nodispEntry2Ops, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw4, getSReg_setSReg_ite _ hw13,
      reduceCtorEq, ↓reduceIte, hregN1'.1, hregN1'.2.2.2.2.1,
      i64w (24 : Int64) 24#32, i64w (28 : Int64) 28#32, i64w (48 : Int64) 48#32]
    exact ⟨trivial, addr_off_local aPtr 24 (by omega) haAlign (by decide),
      addr_off_local aPtr 28 (by omega) haAlign (by decide), hstk48, trivial⟩
  let rN := evalMegaBlock (nodispEntry2Ops isC1) cN1 imN1 []
  have hblkN2 := coreIoExec_of_megaBlock (slaveCid isC1) 4 (slaveBase isC1 + 0x46)
    (nodispEntry2Ops isC1) (cert_nodispEntry2 isC1) cN1 imN1 [] hpcN1' htrN1' hnpN1' hldN1 hpreN2
  dsimp only at hblkN2
  have hpcN : rN.1.pc = w32 (slaveBase isC1 + 0x54) := by
    rw [evalMegaBlock_pc, hpcN1']
    exact (fun x : Bool => show w32 (slaveBase x + 0x46) + w32 (blockBytes (nodispEntry2Ops x)) =
      w32 (slaveBase x + 0x54) by cases x <;> decide) isC1
  have htrN : rN.1.trapped = false := (evalMegaBlock_trapped ..).trans htrN1'
  have hnpN : rN.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpN1'
  let imN := imN1.writeWord ((sp + 48#32).extractLsb' 2 10) a7
  have himN : rN.2.1 = imN := by
    simp only [rN, nodispEntry2Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw4, getSReg_setSReg_ite _ hw13,
      reduceCtorEq, ↓reduceIte, hregN1'.1, hregN1'.2.2.2.2.1,
      i64w (28 : Int64) 28#32, i64w (48 : Int64) 48#32, imN, imN1, haReadAfterRa 4 (by decide)]
    rfl
  have hregN : getSReg rN.1 .x2 = sp ∧ getSReg rN.1 .x8 = a3 ∧ getSReg rN.1 .x9 = a4 ∧
      getSReg rN.1 .x3 = a5 ∧ getSReg rN.1 .x4 = a6 ∧ getSReg rN.1 .x12 = bPtr := by
    simp only [rN, nodispEntry2Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw4, getSReg_setSReg_ite _ hw13,
      reduceCtorEq, ↓reduceIte, hregN1'.1, hregN1'.2.1, hregN1'.2.2.1, hregN1'.2.2.2.1,
      hregN1'.2.2.2.2.1, hregN1'.2.2.2.2.2, show getSReg cN1 .x0 = 0#32 from rfl, BitVec.zero_add,
      i64w (24 : Int64) 24#32, i64w (28 : Int64) 28#32, i64w (48 : Int64) 48#32,
      imN1, haReadAfterRa 3 (by decide)]
    exact ⟨trivial, trivial, trivial, trivial, rfl, trivial⟩
  have hcmN2 : commProj rN.2.2.2 = [] := rfl
  have hldN : MegaImemLoaded (slaveCid isC1) imN := megaImemLoaded_writeWord_stack hldN1 hstk48
  obtain ⟨cN, trN, hblkN, hpcN', htrN', hnpN', hcmN', hregN'⟩ :
      ∃ cN trN,
        CoreIoExec (slaveCid isC1) trN (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = cN ∧ im = imN ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded (slaveCid isC1) im) ∧
        cN.pc = w32 (slaveBase isC1 + 0x54) ∧ cN.trapped = false ∧ cN.pendingWb = none ∧
        commProj trN = [] ∧
        (getSReg cN .x2 = sp ∧ getSReg cN .x8 = a3 ∧ getSReg cN .x9 = a4 ∧
          getSReg cN .x3 = a5 ∧ getSReg cN .x4 = a6 ∧ getSReg cN .x12 = bPtr) :=
    ⟨rN.1, trN1 ++ rN.2.2.2,
      hblkN1'.trans (hblkN2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun c im h => ⟨h.1, himN ▸ h.2.1,
        h.2.2⟩)),
      hpcN, htrN, hnpN, by rw [commProj_append, hcmN1', hcmN2]; rfl, hregN⟩
  have hagN : imemAgreeOutside im0 imN (sp.toNat / 4) (sp0.toNat / 4) :=
    imemAgreeOutside_trans
      (imemAgreeOutside_writeWord_addr (by rw [w32_add_nat_eq sp 52 (by omega)]; omega)
        (by rw [w32_add_nat_eq sp 52 (by omega)]; omega)
        (by rw [w32_add_nat_eq sp 52 (by omega)]; omega))
      (imemAgreeOutside_writeWord_addr (by rw [w32_add_nat_eq sp 48 (by omega)]; omega)
        (by rw [w32_add_nat_eq sp 48 (by omega)]; omega)
        (by rw [w32_add_nat_eq sp 48 (by omega)]; omega))
  have ha7N : imN.readWord ((sp + 48#32).extractLsb' 2 10) = a7 :=
    WordMem.readWord_writeWord_same _ _ _
  have hraN : imN.readWord ((sp + 52#32).extractLsb' 2 10) = ra := by
    rw [readWord_writeWord_of_ne_addr _ _ _ a7
      (by rw [w32_add_nat_eq sp 48 (by omega)]; omega)
      (by rw [w32_add_nat_eq sp 52 (by omega)]; omega)
      (by rw [w32_add_nat_eq sp 48 (by omega), w32_add_nat_eq sp 52 (by omega)]; omega)]
    exact WordMem.readWord_writeWord_same _ _ _
  have hbReadN : readWords imN bPtr 8 = b := by
    rw [← hbRead]
    apply readWords_eq_of_agreeOutside hagN (by omega) hbAlign
    rcases hbDisj with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  obtain ⟨trB, c1, im1, hcmB, hexB, hpc1, hnt1, hnp1, hld1, hagB, h1_1, h2_1⟩ :=
    slave_body_exec isC1 cN imN a3 a4 a5 a6 a7 b bPtr sp ra
      hbLen hpcN' htrN' hnpN' hldN hregN'.2.1 hregN'.2.2.1 hregN'.2.2.2.1 hregN'.2.2.2.2.1
      hregN'.2.2.2.2.2 hregN'.1 (by omega) hsp4 (by omega) ha7N hraN hraEven hbAlign hbHi
      hbReadN (by rcases hbDisj with h1 | h2; exact Or.inl (by omega); exact Or.inr (by omega))
  have hagAll : imemAgreeOutside im0 im1 ((sp0.toNat - 64) / 4) (sp0.toNat / 4) := by
    rw [← hspNat]
    exact imemAgreeOutside_trans hagN (imemAgreeOutside_mono hagB (by omega) (by omega))
  refine ⟨trN ++ trB, c1, im1,
    by rw [commProj_append, hcmN', hcmB, List.nil_append],
    hblkN.trans (hexB.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hpc1, hnt1, hnp1, hld1, hagAll, h1_1, by rw [h2_1, hspBack]⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
