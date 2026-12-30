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
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hR2L : constR2PWords.length = 8 := by decide
  have hR2Lt : words32Nat constR2PWords < p256 := by rw [words32Nat_constR2P]; decide
  have hBL : constBMontWords.length = 8 := by decide
  have hBLt : words32Nat constBMontWords < p256 := by
    rw [words32Nat_constBMont]; unfold toMont; exact Nat.mod_lt _ p256_pos
  -- 1. Push s, r, zMod to F2; pop qx, qy from F3
  obtain ⟨trPS, cPS, hcmPS, hexPS, hpcPS, hntPS, hnpPS, hspPS⟩ :=
    c0_call_1arg_push_exec 0xb6c 0 2 (by decide) (Or.inr ⟨rfl, by decide⟩) (.bin .add .x10 .x0 .x2)
      cert_p0bPushS (fun c im hpc hsp => by
        refine ⟨by simp [MegaBlockPre, MegaMiniPre], ?_, rfl⟩
        simp only [evalMegaBlock, execMegaMini, evalMegaBinOp, c0d_getSReg_x0, hsp, hpc,
          BitVec.zero_add, show c0Sp = c0Slot 0 from rfl,
            show (0xb6c#32 : W32) + 2#32 = 0xb6e#32 from rfl])
      0x8f8 rfl cert_p0bPushSJ (by decide) (by decide) c0 im0 s hsL hrdS hpc hnt hnp hld hsp
  -- Push r (slot 8) directly via 1-op + jal 0x8f8
  let rPR := evalMegaBlock [(0xb70, .imm .addi .x10 .x2 0x100, 2)] cPS im0 []
  have hblkPR := coreIoExec_of_megaBlock 0 1 0xb70 [(0xb70, .imm .addi .x10 .x2 0x100, 2)]
    cert_p0bPushR cPS im0 [] hpcPS hntPS hnpPS hld (by simp [MegaBlockPre, MegaMiniPre])
  dsimp only at hblkPR
  have hpcPR : rPR.1.pc = 0xb72#32 := by rw [evalMegaBlock_pc, hpcPS]; decide
  have hntPR : rPR.1.trapped = false := (evalMegaBlock_trapped ..).trans hntPS
  have hnpPR : rPR.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpPS
  have hjPR := coreIoExec_jal_tgt 0 0xb72 .x1 (c0RelI64 0x8f8 0xb72) 2 0x8f8#32 0xb74#32
    cert_p0bPushRJ (by decide) (by decide) (by decide) rPR.1 im0 hpcPR hntPR hnpPR hld
  let cJPR := { setSReg rPR.1 .x1 0xb74#32 with pc := 0x8f8#32 }
  obtain ⟨trPR, cPR, hcmPR, hexPR, hpcPR', hntPR', hnpPR', hfrPR⟩ :=
    c0_push8_x18_exec cJPR im0 (c0Slot 8) 0xb74#32 r hrL rfl
      (by simp only [cJPR, setSReg_trapped, hntPR]) (by simp only [cJPR, setSReg_pendingWb, hnpPR])
      hld (by simp only [cJPR, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by simp only [cJPR, rPR, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw1, getSReg_setSReg_same _ hw10, reduceCtorEq, ↓reduceIte, hspPS,
        i64w (0x100 : Int64) 0x100#32]; decide) (by decide) (by decide) hrdR
  have hspPR : getSReg cPR .x2 = c0Sp := by
    rw [hfrPR .x2 (by decide)]
    simp only [cJPR, rPR, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte, hspPS]
  obtain ⟨trPZ, cPZ, hcmPZ, hexPZ, hpcPZ, hntPZ, hnpPZ, hspPZ⟩ :=
    c0_call_1arg_push_exec 0xb74 1 2 (by decide) (Or.inr ⟨rfl,
      by decide⟩) (.imm .addi .x10 .x2 0x20)
      cert_p0bPushZ (fun c im hpc hsp => by
        refine ⟨by simp [MegaBlockPre, MegaMiniPre], ?_, rfl⟩
        simp only [evalMegaBlock, execMegaMini, evalMegaImmOp, hsp, hpc,
          i64w (0x20 : Int64) 0x20#32,
          show c0Sp + 0x20#32 = c0Slot 1 from by decide,
            show (0xb74#32 : W32) + 2#32 = 0xb76#32 from rfl])
      0x8f8 rfl cert_p0bPushZJ (by decide) (by decide) cPR im0 zMod hzL hrdZ hpcPR' hntPR' hnpPR'
        hld hspPR
  obtain ⟨trQx, cQx, imQx, hcmQx, hexQx, hpcQx, hntQx, hnpQx, hldQx, hspQx, hagQx, hrdQx⟩ :=
    c0_call_1arg_pop19_exec 0xb78 0 (by decide) (by decide) (.bin .add .x10 .x0 .x2)
      cert_p0bPopQx (fun c im hpc hsp => by
        refine ⟨by simp [MegaBlockPre, MegaMiniPre], ?_, rfl⟩
        simp only [evalMegaBlock, execMegaMini, evalMegaBinOp, c0d_getSReg_x0, hsp, hpc,
          BitVec.zero_add, show c0Sp = c0Slot 0 from rfl,
            show (0xb78#32 : W32) + 2#32 = 0xb7a#32 from rfl])
      cert_p0bPopQxJ (by decide) (by decide) cPZ im0 qx hqxL hpcPZ hntPZ hnpPZ hld hspPZ
  obtain ⟨trQy, cQy, imQy, hcmQy, hexQy, hpcQy, hntQy, hnpQy, hldQy, hspQy, hagQy, hrdQy⟩ :=
    c0_call_1arg_pop19_exec 0xb7c 1 (by decide) (by decide) (.imm .addi .x10 .x2 0x20)
      cert_p0bPopQy (fun c im hpc hsp => by
        refine ⟨by simp [MegaBlockPre, MegaMiniPre], ?_, rfl⟩
        simp only [evalMegaBlock, execMegaMini, evalMegaImmOp, hsp, hpc,
          i64w (0x20 : Int64) 0x20#32,
          show c0Sp + 0x20#32 = c0Slot 1 from by decide,
            show (0xb7c#32 : W32) + 2#32 = 0xb7e#32 from rfl])
      cert_p0bPopQyJ (by decide) (by decide) cQx imQx qy hqyL hpcQx hntQx hnpQx hldQx hspQx
  -- 2. Fetch R2P -> slot 2; mul qx, qy into Mont domain; fetch b_mont -> slot 2
  let rFR2 := evalMegaBlock p0bFetchR2Ops cQy imQy []
  have hblkFR2 := coreIoExec_of_megaBlock 0 2 0xb80 p0bFetchR2Ops cert_p0bFetchR2 cQy imQy []
    hpcQy hntQy hnpQy hldQy (by simp [p0bFetchR2Ops, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkFR2
  have hpcFR2 : rFR2.1.pc = 0xb84#32 := by rw [evalMegaBlock_pc, hpcQy]; decide
  have hntFR2 : rFR2.1.trapped = false := (evalMegaBlock_trapped ..).trans hntQy
  have hnpFR2 : rFR2.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpQy
  have hjFR2 := coreIoExec_jal_tgt 0 0xb84 .x1 (c0RelI64 0x94c 0xb84) 2 0x94c#32 0xb86#32
    cert_p0bFetchR2J (by decide) (by decide) (by decide) rFR2.1 imQy hpcFR2 hntFR2 hnpFR2 hldQy
  let cJR2 := { setSReg rFR2.1 .x1 0xb86#32 with pc := 0x94c#32 }
  obtain ⟨trR2, cR2, imR2, hcmR2, hexR2, hpcR2, hntR2, hnpR2, hldR2, hagR2, hrdR2, _, hspR2⟩ :=
    c0_fetch_const_exec cJR2 imQy (c0Slot 2) 2#32 0xb86#32 constR2PWords hR2L
      (by decide) (by decide) (by decide) rfl
      (by simp only [cJR2, setSReg_trapped, hntFR2]) (by simp only [cJR2, setSReg_pendingWb,
        hnpFR2])
      hldQy (by simp only [cJR2, rFR2, p0bFetchR2Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
        reduceCtorEq, ↓reduceIte, hspQy])
      (by simp only [cJR2, rFR2, p0bFetchR2Ops, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw11,
        getSReg_setSReg_same _ hw10, reduceCtorEq, ↓reduceIte, hspQy,
        i64w (0x40 : Int64) 0x40#32]; decide)
      (by simp only [cJR2, rFR2, p0bFetchR2Ops, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_same _ hw11,
        reduceCtorEq, ↓reduceIte, c0d_getSReg_x0, BitVec.zero_add, i64w (2 : Int64) 2#32])
      (by simp only [cJR2, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  have hrdQxR2 : readWords imR2 (c0Slot 0) 8 = qx :=
    (c0Slot_agree_fetch (by decide) (by decide) (by decide) hagR2).trans
      ((c0Slot_agree_ne (by decide) (by decide) (by decide) hagQy).trans hrdQx)
  have hrdQyR2 : readWords imR2 (c0Slot 1) 8 = qy :=
    (c0Slot_agree_fetch (by decide) (by decide) (by decide) hagR2).trans hrdQy
  obtain ⟨trMxs, cMxs, hcmMxs, hexMxs, hpcMxs, hntMxs, hnpMxs, h1Mxs, h2Mxs, h10Mxs, h11Mxs,
    h12Mxs⟩ :=
    c0_call_setup3_exec 0xb86 0xb8c 0x942 0xb8e 0 0 2 3 2 p0bMulQxOps cert_p0bMulQx
      (fun c im hpc hsp => by
        refine ⟨by simp [p0bMulQxOps, MegaBlockPre, MegaMiniPre], rfl,
          by rw [evalMegaBlock_pc, hpc]; decide, rfl, ?_, ?_, ?_, ?_⟩
        all_goals simp only [p0bMulQxOps, evalMegaBlock, execMegaMini, evalMegaImmOp, evalMegaBinOp,
          getSReg_with_pc, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
          getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, hsp, c0d_getSReg_x0,
          i64w (0x40 : Int64) 0x40#32, BitVec.zero_add] <;> decide)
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
      (fun c im hpc hsp => by
        refine ⟨by simp [p0bMulQyOps, MegaBlockPre, MegaMiniPre], rfl,
          by rw [evalMegaBlock_pc, hpc]; decide, rfl, ?_, ?_, ?_, ?_⟩
        all_goals simp only [p0bMulQyOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
          getSReg_with_pc, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
          getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, hsp,
          i64w (0x20 : Int64) 0x20#32, i64w (0x40 : Int64) 0x40#32] <;> decide)
      cert_p0bMulQyJ (by decide) (by decide) (by decide) cMx imMx hpcMx hntMx hnpMx hldMx hspMx
  obtain ⟨trMy, cMy, imMy, hcmMy, hexMy, hpcMy, hntMy, hnpMy, hldMy, hagMy, hrdQyM, _, hspMy⟩ :=
    c0_p0_mul_exec cMys imMx (c0Slot 1) (c0Slot 1) (c0Slot 2) 0xb96#32 qy constR2PWords
      hqyL hR2L hqyLt hR2Lt hpcMys hntMys hnpMys hldMx h2Mys h1Mys (by decide) h10Mys h11Mys h12Mys
      (by decide) (by decide) (by decide) (by decide) (by decide) hrdQyMx (by decide)
      (by decide) (by decide) hrdR2Mx (by decide)
  let rFB := evalMegaBlock p0bFetchBOps cMy imMy []
  have hblkFB := coreIoExec_of_megaBlock 0 2 0xb96 p0bFetchBOps cert_p0bFetchB cMy imMy []
    hpcMy hntMy hnpMy hldMy (by simp [p0bFetchBOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkFB
  have hpcFB : rFB.1.pc = 0xb9a#32 := by rw [evalMegaBlock_pc, hpcMy]; decide
  have hntFB : rFB.1.trapped = false := (evalMegaBlock_trapped ..).trans hntMy
  have hnpFB : rFB.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpMy
  have hjFB := coreIoExec_jal_tgt 0 0xb9a .x1 (c0RelI64 0x94c 0xb9a) 2 0x94c#32 0xb9c#32
    cert_p0bFetchBJ (by decide) (by decide) (by decide) rFB.1 imMy hpcFB hntFB hnpFB hldMy
  let cJFB := { setSReg rFB.1 .x1 0xb9c#32 with pc := 0x94c#32 }
  obtain ⟨trFB, cFB, imFB, hcmFB, hexFB, hpcFB', hntFB', hnpFB', hldFB, hagFB, hrdB, _, hspFB⟩ :=
    c0_fetch_const_exec cJFB imMy (c0Slot 2) 3#32 0xb9c#32 constBMontWords hBL
      (by decide) (by decide) (by decide) rfl
      (by simp only [cJFB, setSReg_trapped, hntFB]) (by simp only [cJFB, setSReg_pendingWb, hnpFB])
      hldMy (by simp only [cJFB, rFB, p0bFetchBOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
        reduceCtorEq, ↓reduceIte, hspMy])
      (by simp only [cJFB, rFB, p0bFetchBOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw11,
        getSReg_setSReg_same _ hw10, reduceCtorEq, ↓reduceIte, hspMy,
        i64w (0x40 : Int64) 0x40#32]; decide)
      (by simp only [cJFB, rFB, p0bFetchBOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_same _ hw11,
        reduceCtorEq, ↓reduceIte, c0d_getSReg_x0, BitVec.zero_add, i64w (3 : Int64) 3#32])
      (by simp only [cJFB, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  have ⟨hqxML, hqxMLt⟩ : qxM.length = 8 ∧ words32Nat qxM < p256 := by
    rw [hqxM]; exact c0d_natToWords_lt (montMul_lt (words32Nat qx) (words32Nat constR2PWords))
  have ⟨hqyML, hqyMLt⟩ : qyM.length = 8 ∧ words32Nat qyM < p256 := by
    rw [hqyM]; exact c0d_natToWords_lt (montMul_lt (words32Nat qy) (words32Nat constR2PWords))
  have hsOn0V : (c0Phase0BSlots im0 qxM qyM).validMask (fun i => decide (i.val < 3)) := fun i hi =>
    by
    dsimp only [c0Phase0BSlots]
    by_cases h0 : i.val = 0
    · rw [ite_eq_left h0]; exact ⟨hqxML, hqxMLt⟩
    · rw [ite_eq_right h0]; by_cases h1 : i.val = 1
      · rw [ite_eq_left h1]; exact ⟨hqyML, hqyMLt⟩
      · rw [ite_eq_right h1]; have h2 : i.val = 2 := by have := of_decide_eq_true hi; omega
        rw [ite_eq_left h2]; exact ⟨hBL, hBLt⟩
  have hsOn0M : (c0Phase0BSlots im0 qxM qyM).inMem imFB := fun i => by
    dsimp only [c0Phase0BSlots]
    by_cases h0 : i.val = 0
    · rw [ite_eq_left h0, h0, hqxM]
      exact (c0Slot_agree_fetch (by decide) (by decide) (by decide) hagFB).trans
        ((c0Slot_read_of_agree_mul (by decide) (by decide) (by decide) hagMy).trans hrdQxM)
    · rw [ite_eq_right h0]; by_cases h1 : i.val = 1
      · rw [ite_eq_left h1, h1, hqyM]
        exact (c0Slot_agree_fetch (by decide) (by decide) (by decide) hagFB).trans hrdQyM
      · rw [ite_eq_right h1]; by_cases h2 : i.val = 2
        · rw [ite_eq_left h2, h2]; exact hrdB
        · rw [ite_eq_right h2]
          have h3 : 3 ≤ i.val := by omega
          have h8 : i.val ≤ 8 := by omega
          exact (c0Slot_agree_fetch (by decide) h8 (by omega) hagFB).trans
            ((c0Slot_read_of_agree_mul (by decide) h8 (by omega) hagMy).trans
              ((c0Slot_read_of_agree_mul (by decide) h8 (by omega) hagMx).trans
                ((c0Slot_agree_fetch (by decide) h8 (by omega) hagR2).trans
                  ((c0Slot_agree_ne (by decide) h8 (by omega) hagQy).trans
                    (c0Slot_agree_ne (by decide) h8 (by omega) hagQx)))))
  have hrdRFB : readWords imFB (c0Slot 8) 8 = r :=
    (c0Slot_agree_fetch (by decide) (by decide) (by decide) hagFB).trans
      ((c0Slot_read_of_agree_mul (by decide) (by decide) (by decide) hagMy).trans
        ((c0Slot_read_of_agree_mul (by decide) (by decide) (by decide) hagMx).trans
          ((c0Slot_agree_fetch (by decide) (by decide) (by decide) hagR2).trans
            ((c0Slot_agree_ne (by decide) (by decide) (by decide) hagQy).trans
              ((c0Slot_agree_ne (by decide) (by decide) (by decide) hagQx).trans hrdR)))))
  -- 3. c0_run_bc(bc_oncurve) + eq8(slot 3, slot 4) + push okCurve + branch
  let rOP := evalMegaBlock p0bOncurvePtrOps cFB imFB []
  have hblkOP := coreIoExec_of_megaBlock 0 4 0xb9c p0bOncurvePtrOps cert_p0bOncurvePtr cFB imFB []
    hpcFB' hntFB' hnpFB' hldFB (by simp [p0bOncurvePtrOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkOP
  have hpcOP : rOP.1.pc = 0xba8#32 := by rw [evalMegaBlock_pc, hpcFB']; decide
  have hntOP : rOP.1.trapped = false := (evalMegaBlock_trapped ..).trans hntFB'
  have hnpOP : rOP.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpFB'
  have hjOn := coreIoExec_jal_tgt 0 0xba8 .x1 (c0RelI64 0x984 0xba8) 2 0x984#32 0xbaa#32
    cert_p0bOncurveJ (by decide) (by decide) (by decide) rOP.1 imFB hpcOP hntOP hnpOP hldFB
  let cJOn := { setSReg rOP.1 .x1 0xbaa#32 with pc := 0x984#32 }
  have hOnRes := c0_run_bc_masked_exec c0BcOncurve 0x0d80 cJOn imFB 0xbaa#32
    (c0Phase0BSlots im0 qxM qyM)
    (fun i => decide (i.val < 3))
    (by decide) (by decide) (by decide) c0_bc_oncurve_read c0_oncurve_opM c0_oncurve_term
    (by decide) hsOn0V hsOn0M rfl (by simp only [cJOn, setSReg_trapped, hntOP])
    (by simp only [cJOn, setSReg_pendingWb, hnpOP]) hldFB
    (by simp only [cJOn, rOP, p0bOncurvePtrOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte, hspFB])
    (by simp only [cJOn, rOP, p0bOncurvePtrOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_same _ hw10, reduceCtorEq,
      ↓reduceIte, hpcFB', i64w (0 : Int64) 0#32, i64w (480 : Int64) 480#32]; decide)
    (by simp only [cJOn, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  rcases rOn with ⟨cmOn, sOn⟩
  rw [← hrOn] at hOnRes
  obtain ⟨trOn, cOn, imOn, hcmOn, hexOn, hpcOn, hntOn, hnpOn, hldOn, _, hspOn, hsOnmV, hsmOn,
    hpresOn⟩ := hOnRes
  have hsOnV5 : sOn.validMask (fun i => decide (i.val < 5)) := fun i hi => hsOnmV i (by
    have h : ∀ j : Fin 8, j.val < 5 →
      c0BcMaskOut c0BcOncurve (fun k => decide (k.val < 3)) j = true := by decide
    exact h i (of_decide_eq_true hi))
  have hsOnV : sOn.validMask (fun i => decide (i.val < 2)) := fun i hi =>
    hsOnV5 i (decide_eq_true (by have := of_decide_eq_true hi; omega))
  have hrdROn : readWords imOn (c0Slot 8) 8 = r := by
    refine (List.ext_getElem (by simp [readWords_length]) fun i hi _ => ?_).trans hrdRFB
    rw [readWords_length] at hi
    rw [readWords_getElem imOn _ 8 i hi (by decide), readWords_getElem imFB _ 8 i hi (by decide)]
    have hidx : ((c0Slot 8 + w32 (4 * i)).extractLsb' 2 10).toNat = 1008 + i := by
      have h8N : (c0Slot 8).toNat = 4032 := by decide
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add,
        Nat.shiftRight_eq_div_pow]; omega
    exact hpresOn _ (Or.inl (by omega))
  have hsOn01 : sOn ⟨0, by decide⟩ = qxM ∧ sOn ⟨1, by decide⟩ = qyM := by
    have h0 := c0BcProgSpec_unwritten (prog := c0BcOncurve) (s := c0Phase0BSlots im0 qxM qyM) (d :=
      ⟨0, by decide⟩) (by decide)
    have h1 := c0BcProgSpec_unwritten (prog := c0BcOncurve) (s := c0Phase0BSlots im0 qxM qyM) (d :=
      ⟨1, by decide⟩) (by decide)
    rw [← hrOn] at h0 h1
    exact ⟨h0, h1⟩
  -- eq8(slot 3, slot 4) + push okCurve to F2
  let rEq := evalMegaBlock p0bEqOps cOn imOn []
  have hblkEq := coreIoExec_of_megaBlock 0 2 0xbaa p0bEqOps cert_p0bEq cOn imOn []
    hpcOn hntOn hnpOn hldOn (by simp [p0bEqOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkEq
  have hpcEq : rEq.1.pc = 0xbae#32 := by rw [evalMegaBlock_pc, hpcOn]; decide
  have hntEq : rEq.1.trapped = false := (evalMegaBlock_trapped ..).trans hntOn
  have hnpEq : rEq.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpOn
  have hjEq := coreIoExec_jal_tgt 0 0xbae .x1 (c0RelI64 0x7d4 0xbae) 2 0x7d4#32 0xbb0#32
    cert_p0bEqJ (by decide) (by decide) (by decide) rEq.1 imOn hpcEq hntEq hnpEq hldOn
  let cJEq := { setSReg rEq.1 .x1 0xbb0#32 with pc := 0x7d4#32 }
  obtain ⟨trEq, cEq, hcmEq, hexEq, hpcEq', hntEq', hnpEq', h10Eq, hfrEq⟩ :=
    c0_eq8_exec cJEq imOn (c0Slot 3) (c0Slot 4) 0xbb0#32
      (sOn ⟨3, by decide⟩) (sOn ⟨4, by decide⟩) (hsOnV5 ⟨3, by decide⟩ (by decide)).1
      (hsOnV5 ⟨4, by decide⟩ (by decide)).1
      (by decide) (by decide) (hsmOn ⟨3, by decide⟩) (by decide) (by decide) (hsmOn ⟨4, by decide⟩)
      rfl (by simp only [cJEq, setSReg_trapped, hntEq]) (by simp only [cJEq, setSReg_pendingWb,
        hnpEq])
      hldOn (by simp only [cJEq, rEq, p0bEqOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw11,
        getSReg_setSReg_same _ hw10, reduceCtorEq, ↓reduceIte, hspOn,
        i64w (0x60 : Int64) 0x60#32]; decide)
      (by simp only [cJEq, rEq, p0bEqOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
        getSReg_setSReg_same _ hw11, reduceCtorEq, ↓reduceIte, hspOn,
        i64w (0x80 : Int64) 0x80#32]; decide)
      (by simp only [cJEq, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  have hspEq : getSReg cEq .x2 = c0Sp := by
    rw [hfrEq .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [cJEq, rEq, p0bEqOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
      reduceCtorEq, ↓reduceIte, hspOn]
  let rOk := evalMegaBlock p0bPushOkOps cEq imOn []
  have hblkOk := coreIoExec_of_megaBlock 0 1 0xbb0 p0bPushOkOps cert_p0bPushOk cEq imOn []
    hpcEq' hntEq' hnpEq' hldOn (by simp [p0bPushOkOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkOk
  have hpcOk : rOk.1.pc = 0xbb2#32 := by rw [evalMegaBlock_pc, hpcEq']; decide
  have hntOk : rOk.1.trapped = false := (evalMegaBlock_trapped ..).trans hntEq'
  have hnpOk : rOk.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpEq'
  let okCurve : W32 := if sOn ⟨3, by decide⟩ = sOn ⟨4, by decide⟩ then 1#32 else 0#32
  have h10Ok : getSReg rOk.1 .x10 = okCurve := by
    simp only [rOk, p0bPushOkOps, evalMegaBlock, execMegaMini, getSReg_with_pc, h10Eq, okCurve]
  have h2Ok : getSReg rOk.1 .x2 = c0Sp := by
    simp only [rOk, p0bPushOkOps, evalMegaBlock, execMegaMini, getSReg_with_pc, hspEq]
  have hcmOk : commProj rOk.2.2.2 = [.fifoPush 2 okCurve] := by
    simp only [rOk, p0bPushOkOps, evalMegaBlock, execMegaMini, commProj, BioIoOp.isComm,
      ↓reduceIte, h10Eq, okCurve]
  obtain ⟨trP1, hcmP1, hexP1⟩ : ∃ tr,
      commProj tr = s.map (.fifoPush 2) ++ r.map (.fifoPush 2) ++ zMod.map (.fifoPush 2) ++
        qx.map (.fifoPop 3) ++ qy.map (.fifoPop 3) ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0) (fun c im => c = cQy ∧ im = imQy) := by
    refine ⟨_, ?_,
      ((((((hexPS.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
        (hblkPR.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hjPR.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hexPR.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hexPZ.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hexQx.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hexQy.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))⟩
    simp only [commProj_append, hcmPS,
      c0_commProj_evalMegaBlock_free [(0xb70, .imm .addi .x10 .x2 0x100, 2)] (by decide),
      show commProj [(0xb72#32, .pure)] = [] from rfl, hcmPR, hcmPZ, hcmQx, hcmQy,
      show (2 = 0) = False from by decide, ↓reduceIte]
    simp only [List.nil_append, List.append_assoc]
  obtain ⟨trP2, hcmP2, hexP2⟩ : ∃ tr,
      commProj tr = c0FetchComm 4#32 2#32 constR2PWords ++
        c0P0MulComm qx constR2PWords ++ c0P0MulComm qy constR2PWords ++
        c0FetchComm 4#32 3#32 constBMontWords ∧
      CoreIoExec 0 tr (fun c im => c = cQy ∧ im = imQy) (fun c im => c = cFB ∧ im = imFB) := by
    refine ⟨_, ?_,
      ((((((((hblkFR2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
        (hjFR2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hexR2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexMxs).trans
        (hexMx.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexMys).trans
        (hexMy.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hblkFB.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hjFB.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)) |>.trans
        (hexFB.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))⟩
    rw [commProj_append, commProj_append, commProj_append, commProj_append,
      commProj_append, commProj_append, commProj_append, commProj_append, commProj_append]
    rw [c0_commProj_evalMegaBlock_free p0bFetchR2Ops (by decide),
      show commProj [(0xb84#32, .pure)] = [] from rfl, hcmR2, hcmMxs, hcmMx, hcmMys, hcmMy,
      c0_commProj_evalMegaBlock_free p0bFetchBOps (by decide),
      show commProj [(0xb9a#32, .pure)] = [] from rfl, hcmFB]
    simp only [List.nil_append, List.append_nil, List.append_assoc]
  obtain ⟨trP3, hcmP3, hexP3⟩ : ∃ tr,
      commProj tr = cmOn ++ [.fifoPush 2 okCurve] ∧
      CoreIoExec 0 tr (fun c im => c = cFB ∧ im = imFB) (fun c im => c = rOk.1 ∧ im = imOn) := by
    refine ⟨_, ?_,
      (((((hblkOP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
        (hjOn.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hexOn.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hblkEq.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hjEq.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hexEq.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)) |>.trans
        (hblkOk.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))⟩
    dsimp only [rOk] at hcmOk
    rw [commProj_append, commProj_append, commProj_append, commProj_append,
      commProj_append, commProj_append]
    rw [c0_commProj_evalMegaBlock_free p0bOncurvePtrOps (by decide),
      show commProj [(0xba8#32, .pure)] = [] from rfl, hcmOn,
      c0_commProj_evalMegaBlock_free p0bEqOps (by decide),
      show commProj [(0xbae#32, .pure)] = [] from rfl, hcmEq, hcmOk]
    simp only [List.nil_append, List.append_nil]
  have hPreEx : CoreIoExec 0 (trP1 ++ trP2 ++ trP3) (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = rOk.1 ∧ im = imOn) := (hexP1.trans hexP2).trans hexP3
  have hbr := coreIoExec_branch_tgt 0 0xbb2 1 .x10 .x0 8 2 0xbba#32 0xbb4#32 cert_p0bBrOk
    (by decide) (by decide) (by decide) rOk.1 imOn hpcOk hntOk hnpOk hldOn
  by_cases hOk0 : okCurve = 0#32
  · have hcF : branchCond 1 (getSReg rOk.1 .x10) (getSReg rOk.1 .x0) = false := by
      rw [h10Ok, hOk0, c0d_getSReg_x0]; rfl
    have hbr' : CoreIoExec 0 [(0xbb2#32, .pure)] (fun c im => c = rOk.1 ∧ im = imOn)
        (fun c im => c = { rOk.1 with pc := 0xbb4#32 } ∧ im = imOn ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcF] using hbr
    let rRj := evalMegaBlock p0bRejOps { rOk.1 with pc := 0xbb4#32 } imOn []
    have hblkRj := coreIoExec_of_megaBlock 0 2 0xbb4 p0bRejOps cert_p0bRej
      { rOk.1 with pc := 0xbb4#32 } imOn [] rfl hntOk hnpOk hldOn
      (by simp [p0bRejOps, MegaBlockPre, MegaMiniPre])
    dsimp only at hblkRj
    have hpcRj : rRj.1.pc = 0xbb8#32 := by rw [evalMegaBlock_pc]; dsimp only; decide
    have hntRj : rRj.1.trapped = false := (evalMegaBlock_trapped ..).trans hntOk
    have hnpRj : rRj.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpOk
    have hjRj := coreIoExec_jal_tgt 0 0xbb8 .x0 (c0RelI64 0xd5a 0xbb8) 2 0xd5a#32 0xbba#32
      cert_p0bRejJ (by decide) (by decide) (by decide) rRj.1 imOn hpcRj hntRj hnpRj hldOn
    have hcmRj : commProj (evalMegaBlock p0bRejOps { rOk.1 with pc := 0xbb4#32 } imOn []).2.2.2 =
        [.fifoPush 0 0#32, .fifoPush 0 0#32] := by
      simp only [p0bRejOps, evalMegaBlock, execMegaMini, commProj, BioIoOp.isComm, ↓reduceIte]
    refine ⟨_, { rRj.1 with pc := 0xd5a#32 }, imOn, ?_,
      ((hPreEx.trans (hbr'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hblkRj.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hjRj,
      by dsimp only; rw [ite_eq_left hOk0], hntRj, hnpRj, hldOn,
      by simp only [rRj, p0bRejOps, evalMegaBlock, execMegaMini, getSReg_with_pc, h2Ok],
      hrdROn, hsOnV, hsmOn, hsOn01.1, hsOn01.2⟩
    dsimp only; rw [ite_eq_left hOk0]
    simp only [commProj_append, hcmP1, hcmP2, hcmP3,
      show commProj [(0xbb2#32, .pure)] = [] from rfl, hcmRj,
      show commProj [(0xbb8#32, .pure)] = [] from rfl,
      List.nil_append, List.append_nil, List.append_assoc, okCurve]
  · have hcT : branchCond 1 (getSReg rOk.1 .x10) (getSReg rOk.1 .x0) = true := by
      rw [h10Ok, c0d_getSReg_x0]; simp only [branchCond, bne_iff_ne]; exact hOk0
    have hbr' : CoreIoExec 0 [(0xbb2#32, .pure)] (fun c im => c = rOk.1 ∧ im = imOn)
        (fun c im => c = { rOk.1 with pc := 0xbba#32 } ∧ im = imOn ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcT] using hbr
    refine ⟨_, { rOk.1 with pc := 0xbba#32 }, imOn, ?_, hPreEx.trans hbr',
      by dsimp only; rw [ite_eq_right hOk0], hntOk, hnpOk, hldOn,
      by rw [getSReg_with_pc]; exact h2Ok, hrdROn, hsOnV, hsmOn, hsOn01.1, hsOn01.2⟩
    dsimp only; rw [ite_eq_right hOk0]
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
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw2 : isWritableSReg .x2 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  -- 1. lui sp, 1; j 0xb20
  let r0 := evalMegaBlock c0StartOps c0 im0 []
  have hblk0 := coreIoExec_of_megaBlock 0 1 0x0 c0StartOps cert_c0Start c0 im0 []
    hpc hnt hnp hld (by simp [c0StartOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblk0
  have hpc0 : r0.1.pc = 0x4#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hnt0 : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnp0 : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have h2_0 : getSReg r0.1 .x2 = 0x1000#32 := by
    simp only [r0, c0StartOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_same _ hw2]; decide
  have hj0 := coreIoExec_jal_tgt 0 0x4 .x0 (c0RelI64 0xb20 0x4) 4 0xb20#32 0x8#32
    cert_c0StartJ (by decide) (by decide) (by decide) r0.1 im0 hpc0 hnt0 hnp0 hld
  let cM0 := { r0.1 with pc := 0xb20#32 }
  -- 2. Isolated 1-op (-0x140 : Int64) block at 0xb20
  let rSp := evalMegaBlock c0ProSpOps cM0 im0 []
  have hblkSp := coreIoExec_of_megaBlock 0 1 0xb20 c0ProSpOps cert_c0ProSp cM0 im0 []
    rfl hnt0 hnp0 hld (by trivial)
  have htrSp : commProj rSp.2.2.2 = [] := rfl
  have hpcSp : rSp.1.pc = 0xb22#32 := by rw [evalMegaBlock_pc]; dsimp [cM0]; decide
  have h2Sp : getSReg rSp.1 .x2 = c0Sp := by
    change getSReg { setSReg cM0 .x2 (getSReg cM0 .x2 + (-0x140 : Int64).toBitVec.setWidth 32)
      with pc := cM0.pc + 2#32 } .x2 = c0Sp
    rw [getSReg_with_pc, getSReg_setSReg_same _ hw2, show getSReg cM0 .x2 = 0x1000#32 from h2_0]
    decide
  obtain ⟨cSp, hcSp⟩ : ∃ c, rSp.1 = c := ⟨_, rfl⟩
  have hblkSp' : CoreIoExec 0 rSp.2.2.2 (fun c im => c = cM0 ∧ im = im0)
      (fun c im => c = cSp ∧ im = im0) :=
    hblkSp.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcSp ▸ h.1, h.2.1⟩)
  rw [hcSp] at hpcSp h2Sp
  have hntSp : cSp.trapped = false := hcSp ▸ (evalMegaBlock_trapped ..).trans hnt0
  have hnpSp : cSp.pendingWb = none := hcSp ▸ (evalMegaBlock_pendingWb ..).trans hnp0
  -- 3. mv a0, sp; jal 0x8b0 (pop s -> slot 0); mv t0, t6 (readClk)
  let rPS := evalMegaBlock c0PopSOps cSp im0 []
  have hblkPS := coreIoExec_of_megaBlock 0 1 0xb22 c0PopSOps cert_c0PopS cSp im0 []
    hpcSp hntSp hnpSp hld (by simp [c0PopSOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkPS
  have hpcPS : rPS.1.pc = 0xb24#32 := by rw [evalMegaBlock_pc, hpcSp]; decide
  have hntPS : rPS.1.trapped = false := (evalMegaBlock_trapped ..).trans hntSp
  have hnpPS : rPS.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpSp
  have hjPS := coreIoExec_jal_tgt 0 0xb24 .x1 (c0RelI64 0x8b0 0xb24) 2 0x8b0#32 0xb26#32
    cert_c0PopSJ (by decide) (by decide) (by decide) rPS.1 im0 hpcPS hntPS hnpPS hld
  let cJPS := { setSReg rPS.1 .x1 0xb26#32 with pc := 0x8b0#32 }
  obtain ⟨trPS, c1, im1, hcmPS, hexPS, hpc1, hnt1, hnp1, hld1, hag1, hrdS, hfr1⟩ :=
    c0_pop8_x16_exec cJPS im0 (c0Slot 0) 0xb26#32 s hsL rfl
      (by simp only [cJPS, setSReg_trapped, hntPS]) (by simp only [cJPS, setSReg_pendingWb, hnpPS])
      hld (by simp only [cJPS, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by simp only [cJPS, rPS, c0PopSOps, evalMegaBlock, execMegaMini, evalMegaBinOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_same _ hw10, reduceCtorEq,
        ↓reduceIte, c0d_getSReg_x0, h2Sp, BitVec.zero_add]; rfl) (by decide) (by decide) (by decide)
  have h2_1 : getSReg c1 .x2 = c0Sp := by
    rw [hfr1 .x2]
    simp only [cJPS, rPS, c0PopSOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte, h2Sp]
  have hclk := coreIoExec_readClk 0 0xb26 .x5 2 0xb28#32 cert_c0ReadClk (by decide) c1 im1
    hpc1 hnt1 hnp1 hld1
  have hexAll :=
    ((((((hblk0.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
      (hj0.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hblkSp').trans
      (hblkPS.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hjPS.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexPS.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hclk
  refine ⟨_, c1, im1, ?_, hexAll, hnt1, hnp1, hld1, h2_1, hrdS,
    by have h0N : (c0Slot 0).toNat / 4 = 944 := by decide
       rw [h0N] at hag1; exact hag1⟩
  simp only [commProj_append,
    c0_commProj_evalMegaBlock_free c0StartOps (by decide),
    show commProj [(0x4#32, .pure)] = [] from rfl, htrSp,
    c0_commProj_evalMegaBlock_free c0PopSOps (by decide),
    show commProj [(0xb24#32, .pure)] = [] from rfl, hcmPS,
    show commProj [(0xb26#32, .readClk)] = [] from rfl, List.nil_append, List.append_nil]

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
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw7 : isWritableSReg .x7 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have h288S : isMegaStackWordAddr 0 (c0Sp + 288#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  let r0 := evalMegaBlock c0ChkPreOpsD c0 im0 []
  have hblk0 := coreIoExec_of_megaBlock 0 2 0x874 c0ChkPreOpsD cert_c0ChkPreD c0 im0 [] hpc hnt hnp
    hld
    (by simp only [c0ChkPreOpsD, MegaBlockPre, MegaMiniPre, hsp, i64w (288 : Int64) 288#32]
        exact ⟨h288S, trivial, trivial⟩)
  dsimp only at hblk0
  let imP := im0.writeWord ((c0Sp + 288#32).extractLsb' 2 10) ra
  have himP : r0.2.1 = imP := by
    simp only [r0, c0ChkPreOpsD, evalMegaBlock, execMegaMini, getSReg_with_pc, hsp, hra,
      i64w (288 : Int64) 288#32, imP]
  have hldP : MegaImemLoaded 0 imP := megaImemLoaded_writeWord_stack hld h288S
  have hagP : imemAgreeOutside im0 imP 1016 1017 :=
    imemAgreeOutside_writeWord_addr (a := c0Sp + 288#32) (by decide) (by decide) (by decide)
  have hpc0 : r0.1.pc = 0x87a#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hnt0 : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnp0 : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hreg0 : getSReg r0.1 .x2 = c0Sp ∧ getSReg r0.1 .x7 = ptr ∧ getSReg r0.1 .x10 = ptr ∧
      getSReg r0.1 .x9 = getSReg c0 .x9 := by
    simp only [r0, c0ChkPreOpsD, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw7, reduceCtorEq, ↓reduceIte, c0d_getSReg_x0, BitVec.zero_add,
      hsp, h10, and_self]
  have hjZ := coreIoExec_jal_tgt 0 0x87a .x1 (-186) 2 0x7c0#32 0x87c#32 cert_c0ChkJZD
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
  have hbr := coreIoExec_branch_tgt 0 0x87c 1 .x10 .x0 22 2 0x892#32 0x87e#32 cert_c0ChkBrD
    (by decide) (by decide) (by decide) cZ imP hpcZ hntZ hnpZ hldP
  have hblk0' : CoreIoExec 0 (evalMegaBlock c0ChkPreOpsD c0 im0 []).2.2.2
      (fun c im => c = c0 ∧ im = im0) (fun c im => c = r0.1 ∧ im = imP) :=
    hblk0.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himP ▸ h.2.1⟩)
  have hpreZ := (hblk0'.trans hjZ).trans (hexZ.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
  by_cases hz : words32Nat ws = 0
  · have hcT : branchCond 1 (getSReg cZ .x10) (getSReg cZ .x0) = true := by
      rw [h10Z, ite_eq_left hz, c0d_getSReg_x0]; decide
    let cZ0 := { cZ with pc := 0x892#32 }
    have hbr' : CoreIoExec 0 [(0x87c#32, .pure)] (fun c im => c = cZ ∧ im = imP)
        (fun c im => c = cZ0 ∧ im = imP ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) := by simpa [hcT, cZ0] using hbr
    let rE := evalMegaBlock c0ChkZeroOpsD cZ0 imP []
    have hblkE := coreIoExec_of_megaBlock 0 2 0x892 c0ChkZeroOpsD cert_c0ChkZeroD cZ0 imP []
      rfl hntZ hnpZ hldP
      (by simp only [c0ChkZeroOpsD, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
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
      simp only [rE, c0ChkZeroOpsD, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte,
        c0d_getSReg_x0, BitVec.zero_add, i64w (0 : Int64) 0#32, i64w (288 : Int64) 288#32,
        cZ0, h2Z, h9Z, hraP, and_self]
    have hret := coreIoExec_jalr 0 0x898 .x1 cert_c0ChkRet2D rE.1 imP hpcE hntE hnpE hldP
      (by rw [hregE.1]; exact hraEv)
    have hrun := ((hpreZ.trans (hbr'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblkE.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hret.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
    refine ⟨_, { rE.1 with pc := getSReg rE.1 .x1 }, imP, ?_, hrun, hregE.1, hntE, hnpE, hldP,
      fun w _ hne => hagP w (by omega),
      by rw [getSReg_with_pc, hregE.2.1, ite_eq_right (fun h => by have := h.1; omega)],
      by rw [getSReg_with_pc]; exact hregE.2.2.1, by rw [getSReg_with_pc]; exact hregE.2.2.2⟩
    simp only [commProj_append,
      c0_commProj_evalMegaBlock_free c0ChkPreOpsD (by decide),
      show commProj [(0x87a#32, .pure)] = [] from rfl, hcmZ,
      show commProj [(0x87c#32, .pure)] = [] from rfl,
      c0_commProj_evalMegaBlock_free c0ChkZeroOpsD (by decide),
      show commProj [(0x898#32, .pure)] = [] from rfl, List.nil_append]
  · have hcF : branchCond 1 (getSReg cZ .x10) (getSReg cZ .x0) = false := by
      rw [h10Z, ite_eq_right hz, c0d_getSReg_x0]; rfl
    let cM0 := { cZ with pc := 0x87e#32 }
    have hbr' : CoreIoExec 0 [(0x87c#32, .pure)] (fun c im => c = cZ ∧ im = imP)
        (fun c im => c = cM0 ∧ im = imP ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) := by simpa [hcF, cM0] using hbr
    let rM := evalMegaBlock c0ChkMidOpsD cM0 imP []
    have hblkM := coreIoExec_of_megaBlock 0 4 0x87e c0ChkMidOpsD cert_c0ChkMidD cM0 imP []
      rfl hntZ hnpZ hldP (by simp only [c0ChkMidOpsD, MegaBlockPre, MegaMiniPre, and_self])
    dsimp only at hblkM
    have hpcM : rM.1.pc = 0x88a#32 := by rw [evalMegaBlock_pc]; dsimp [cM0]; decide
    have hntM : rM.1.trapped = false := (evalMegaBlock_trapped ..).trans hntZ
    have hnpM : rM.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpZ
    have hregM : getSReg rM.1 .x2 = c0Sp ∧ getSReg rM.1 .x10 = ptr ∧
        getSReg rM.1 .x11 = 0x0dd8#32 ∧ getSReg rM.1 .x9 = getSReg c0 .x9 := by
      have ha11 : (0x87e#32 + 2#32 + 2#32 +
          ((0 : Int64).toBitVec.setWidth 32 <<< 12) +
          (1366 : Int64).toBitVec.setWidth 32) = 0x0dd8#32 := by decide
      simp only [rM, c0ChkMidOpsD, evalMegaBlock, execMegaMini, evalMegaImmOp, evalMegaBinOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
        reduceCtorEq, ↓reduceIte, c0d_getSReg_x0, BitVec.zero_add, cM0, h2Z, h7Z, h9Z, ha11,
        and_self]
    have hjLt := coreIoExec_jal_tgt 0 0x88a .x1 (-154) 2 0x7f0#32 0x88c#32 cert_c0ChkJLtD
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
    let rE := evalMegaBlock c0ChkRetOpsD cLt im1 []
    have hblkE := coreIoExec_of_megaBlock 0 1 0x88c c0ChkRetOpsD cert_c0ChkRetLD cLt im1 []
      hpcLt hntLt hnpLt hld1
      (by simp only [c0ChkRetOpsD, MegaBlockPre, MegaMiniPre, h2Lt, i64w (288 : Int64) 288#32]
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
        · rw [ite_eq_left hlt, ite_eq_left ⟨Nat.pos_of_ne_zero hz, hlt⟩]
        · rw [ite_eq_right hlt, ite_eq_right (fun h => hlt h.2)]
      simp only [rE, c0ChkRetOpsD, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte, h2Lt, h9Lt, h10',
        i64w (288 : Int64) 288#32, hra1, and_self]
    have hret := coreIoExec_jalr 0 0x890 .x1 cert_c0ChkRet1D rE.1 im1 hpcE hntE hnpE hld1
      (by rw [hregE.1]; exact hraEv)
    have hrun := (((((hpreZ.trans (hbr'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblkM.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hjLt.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexLt.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblkE.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hret.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
    have hslot7N : (c0Slot 7).toNat / 4 = 1000 := by decide
    refine ⟨_, { rE.1 with pc := getSReg rE.1 .x1 }, im1, ?_, hrun, hregE.1, hntE, hnpE, hld1,
      fun w hw hne => by
        rw [hagLt w (by rw [hslot7N]; omega), hagP w (by omega)],
      by rw [getSReg_with_pc]; exact hregE.2.1,
      by rw [getSReg_with_pc]; exact hregE.2.2.1,
      by rw [getSReg_with_pc]; exact hregE.2.2.2⟩
    simp only [commProj_append,
      c0_commProj_evalMegaBlock_free c0ChkPreOpsD (by decide),
      show commProj [(0x87a#32, .pure)] = [] from rfl, hcmZ,
      show commProj [(0x87c#32, .pure)] = [] from rfl,
      c0_commProj_evalMegaBlock_free c0ChkMidOpsD (by decide),
      show commProj [(0x88a#32, .pure)] = [] from rfl, hcmLt,
      c0_commProj_evalMegaBlock_free c0ChkRetOpsD (by decide),
      show commProj [(0x890#32, .pure)] = [] from rfl, List.nil_append]

private theorem c0_nat_sub_mod_eq {z n P : Nat} (hz : z < P) (_hn : n < P) (hge : ¬ z < n) :
    (P + z - n) % P = z - n := by
  have h1 : P + z - n = (z - n) + P := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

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
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw9 : isWritableSReg .x9 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have h128S : isMegaStackWordAddr 0 (c0Sp + 0x128#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  -- 1. sw t0, 0x128(sp); pop r -> slot 8; pop z -> slot 1
  let rSw := evalMegaBlock c0SwClkOps c0 im0 []
  have hblkSw := coreIoExec_of_megaBlock 0 2 0xb28 c0SwClkOps cert_c0SwClk c0 im0 []
    hpc hnt hnp hld (by simp only [c0SwClkOps, MegaBlockPre, MegaMiniPre, hsp,
      i64w (0x128 : Int64) 0x128#32, h128S, and_self])
  dsimp only at hblkSw
  let imSw := im0.writeWord ((c0Sp + 0x128#32).extractLsb' 2 10) (getSReg c0 .x5)
  have himSw : rSw.2.1 = imSw := by
    simp only [rSw, c0SwClkOps, evalMegaBlock, execMegaMini, hsp,
      i64w (0x128 : Int64) 0x128#32, imSw]
  have hagSw : imemAgreeOutside im0 imSw 1018 1019 :=
    imemAgreeOutside_writeWord_addr (a := c0Sp + 0x128#32) (by decide) (by decide) (by decide)
  have hldSw : MegaImemLoaded 0 imSw := megaImemLoaded_writeWord_stack hld h128S
  have hpcSw : rSw.1.pc = 0xb2e#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntSw : rSw.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpSw : rSw.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hjPR := coreIoExec_jal_tgt 0 0xb2e .x1 (c0RelI64 0x8b0 0xb2e) 2 0x8b0#32 0xb30#32
    cert_c0PopRJ (by decide) (by decide) (by decide) rSw.1 imSw hpcSw hntSw hnpSw hldSw
  let cJPR := { setSReg rSw.1 .x1 0xb30#32 with pc := 0x8b0#32 }
  obtain ⟨trPR, cPR, imPR, hcmPR, hexPR, hpcPR, hntPR, hnpPR, hldPR, hagPR, hrdR, hfrPR⟩ :=
    c0_pop8_x16_exec cJPR imSw (c0Slot 8) 0xb30#32 r hrL rfl
      (by simp only [cJPR, setSReg_trapped, hntSw]) (by simp only [cJPR, setSReg_pendingWb, hnpSw])
      hldSw (by simp only [cJPR, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by simp only [cJPR, rSw, c0SwClkOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_same _ hw10, reduceCtorEq,
        ↓reduceIte, hsp, i64w (0x100 : Int64) 0x100#32]; decide) (by decide) (by decide) (by decide)
  have hspPR : getSReg cPR .x2 = c0Sp := by
    rw [hfrPR .x2]; simp only [cJPR, rSw, c0SwClkOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte, hsp]
  let rPZ := evalMegaBlock c0PopZOps cPR imPR []
  have hblkPZ := coreIoExec_of_megaBlock 0 1 0xb30 c0PopZOps cert_c0PopZ cPR imPR []
    hpcPR hntPR hnpPR hldPR (by simp [c0PopZOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkPZ
  have hpcPZ : rPZ.1.pc = 0xb32#32 := by rw [evalMegaBlock_pc, hpcPR]; decide
  have hntPZ : rPZ.1.trapped = false := (evalMegaBlock_trapped ..).trans hntPR
  have hnpPZ : rPZ.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpPR
  have hjPZ := coreIoExec_jal_tgt 0 0xb32 .x1 (c0RelI64 0x8b0 0xb32) 2 0x8b0#32 0xb34#32
    cert_c0PopZJ (by decide) (by decide) (by decide) rPZ.1 imPR hpcPZ hntPZ hnpPZ hldPR
  let cJPZ := { setSReg rPZ.1 .x1 0xb34#32 with pc := 0x8b0#32 }
  obtain ⟨trPZ, cPZ, imPZ, hcmPZ, hexPZ, hpcPZ', hntPZ', hnpPZ', hldPZ, hagPZ, hrdZ, hfrPZ⟩ :=
    c0_pop8_x16_exec cJPZ imPR (c0Slot 1) 0xb34#32 z hzL rfl
      (by simp only [cJPZ, setSReg_trapped, hntPZ]) (by simp only [cJPZ, setSReg_pendingWb, hnpPZ])
      hldPR (by simp only [cJPZ, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by simp only [cJPZ, rPZ, c0PopZOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_same _ hw10, reduceCtorEq,
        ↓reduceIte, hspPR, i64w (0x20 : Int64) 0x20#32]; decide) (by decide) (by decide) (by decide)
  have hspPZ : getSReg cPZ .x2 = c0Sp := by
    rw [hfrPZ .x2]; simp only [cJPZ, rPZ, c0PopZOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte, hspPR]
  have hrdSPZ : readWords imPZ (c0Slot 0) 8 = s :=
    (c0Slot_agree_ne (by decide) (by decide) (by decide) hagPZ).trans
      ((c0Slot_agree_ne (by decide) (by decide) (by decide) hagPR).trans
        ((readWords_eq_of_agreeOutside hagSw (by decide) (by decide) (Or.inl (by decide))).trans
          hrdS))
  have hrdRPZ : readWords imPZ (c0Slot 8) 8 = r :=
    (c0Slot_agree_ne (by decide) (by decide) (by decide) hagPZ).trans hrdR
  -- 2. evSet 2; chk_1_lt_n(s); chk_1_lt_n(r); and s1, s1, a0; lt8(z, const_N)
  let rE2 := evalMegaBlock c0Ev2ChkSOps cPZ imPZ []
  have hblkE2 := coreIoExec_of_megaBlock 0 3 0xb34 c0Ev2ChkSOps cert_c0Ev2ChkS cPZ imPZ []
    hpcPZ' hntPZ' hnpPZ' hldPZ (by simp [c0Ev2ChkSOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkE2
  have hpcE2 : rE2.1.pc = 0xb3a#32 := by rw [evalMegaBlock_pc, hpcPZ']; decide
  have hntE2 : rE2.1.trapped = false := (evalMegaBlock_trapped ..).trans hntPZ'
  have hnpE2 : rE2.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpPZ'
  have hcmE2 : commProj rE2.2.2.2 = [.evSet 2#24] := by
    simp only [rE2, c0Ev2ChkSOps, evalMegaBlock, execMegaMini, evalMegaImmOp, commProj,
      BioIoOp.isComm, ↓reduceIte, Bool.false_eq_true, getSReg_with_pc,
      getSReg_setSReg_same _ hw13, c0d_getSReg_x0, BitVec.zero_add, i64w (2 : Int64) 2#32]; rfl
  have hjCS := coreIoExec_jal_tgt 0 0xb3a .x1 (c0RelI64 0x874 0xb3a) 2 0x874#32 0xb3c#32
    cert_c0ChkSJ (by decide) (by decide) (by decide) rE2.1 imPZ hpcE2 hntE2 hnpE2 hldPZ
  let cJCS := { setSReg rE2.1 .x1 0xb3c#32 with pc := 0x874#32 }
  obtain ⟨trCS, cCS, imCS, hcmCS, hexCS, hpcCS, hntCS, hnpCS, hldCS, hagCS, h10CS, hspCS, _⟩ :=
    c0_chk_1_lt_n_exec_tight cJCS imPZ (c0Slot 0) 0xb3c#32 s hsL (by decide) (by decide) hrdSPZ
      (by decide) (by decide) rfl (by simp only [cJCS, setSReg_trapped, hntE2])
      (by simp only [cJCS, setSReg_pendingWb, hnpE2]) hldPZ
      (by simp only [cJCS, rE2, c0Ev2ChkSOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw13,
        reduceCtorEq, ↓reduceIte, hspPZ])
      (by simp only [cJCS, rE2, c0Ev2ChkSOps, evalMegaBlock, execMegaMini, evalMegaBinOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_same _ hw10,
        getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, c0d_getSReg_x0, hspPZ,
        BitVec.zero_add]; rfl)
      (by simp only [cJCS, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  have hrdRCS : readWords imCS (c0Slot 8) 8 = r := by
    refine (List.ext_getElem (by simp [readWords_length]) fun i hi _ => ?_).trans hrdRPZ
    rw [readWords_length] at hi
    rw [readWords_getElem imCS _ 8 i hi (by decide), readWords_getElem imPZ _ 8 i hi (by decide)]
    have hidx : ((c0Slot 8 + w32 (4 * i)).extractLsb' 2 10).toNat = 1008 + i := by
      have h8N : (c0Slot 8).toNat = 4032 := by decide
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add,
        Nat.shiftRight_eq_div_pow]; omega
    exact hagCS _ (Or.inr (by omega)) (by omega)
  let rCR := evalMegaBlock c0ChkROps cCS imCS []
  have hblkCR := coreIoExec_of_megaBlock 0 2 0xb3c c0ChkROps cert_c0ChkR cCS imCS []
    hpcCS hntCS hnpCS hldCS (by simp [c0ChkROps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkCR
  have hpcCR : rCR.1.pc = 0xb40#32 := by rw [evalMegaBlock_pc, hpcCS]; decide
  have hntCR : rCR.1.trapped = false := (evalMegaBlock_trapped ..).trans hntCS
  have hnpCR : rCR.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpCS
  have hjCR := coreIoExec_jal_tgt 0 0xb40 .x1 (c0RelI64 0x874 0xb40) 2 0x874#32 0xb42#32
    cert_c0ChkRJ (by decide) (by decide) (by decide) rCR.1 imCS hpcCR hntCR hnpCR hldCS
  let cJCR := { setSReg rCR.1 .x1 0xb42#32 with pc := 0x874#32 }
  obtain ⟨trCR, cCR, imCR, hcmCR, hexCR, hpcCR', hntCR', hnpCR', hldCR, hagCR, h10CR, hspCR,
    h9CR⟩ :=
    c0_chk_1_lt_n_exec_tight cJCR imCS (c0Slot 8) 0xb42#32 r hrL (by decide) (by decide) hrdRCS
      (by decide) (by decide) rfl (by simp only [cJCR, setSReg_trapped, hntCR])
      (by simp only [cJCR, setSReg_pendingWb, hnpCR]) hldCS
      (by simp only [cJCR, rCR, c0ChkROps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw9, getSReg_setSReg_ite _ hw10,
        reduceCtorEq, ↓reduceIte, hspCS])
      (by simp only [cJCR, rCR, c0ChkROps, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw9,
        getSReg_setSReg_same _ hw10, reduceCtorEq, ↓reduceIte, hspCS,
        i64w (0x100 : Int64) 0x100#32]; decide)
      (by simp only [cJCR, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  have h9CR' : getSReg cCR .x9 = (if 1 ≤ words32Nat s ∧ words32Nat s < n256 then 1#32 else 0#32) :=
    by
    rw [h9CR]
    simp only [cJCR, rCR, c0ChkROps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, getSReg_setSReg_same _ hw9,
      reduceCtorEq, ↓reduceIte, c0d_getSReg_x0, BitVec.zero_add, h10CS]
  have hagCRSlot : ∀ k : Nat, k ≤ 8 → k ≠ 7 →
    readWords imCR (c0Slot k) 8 = readWords imPZ (c0Slot k) 8 := by
    intro k hk hne
    have hkN := c0Slot_toNat hk
    apply List.ext_getElem (by simp [readWords_length])
    intro i hi _; rw [readWords_length] at hi
    rw [readWords_getElem imCR _ 8 i hi (by omega), readWords_getElem imPZ _ 8 i hi (by omega)]
    have hidx : ((c0Slot k + w32 (4 * i)).extractLsb' 2 10).toNat = (c0Slot k).toNat / 4 + i := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add,
        Nat.shiftRight_eq_div_pow]; omega
    rw [hagCR _ (by omega) (by omega), hagCS _ (by omega) (by omega)]
  have hrdZCR : readWords imCR (c0Slot 1) 8 = z := (hagCRSlot 1 (by decide) (by decide)).trans hrdZ
  let rAL := evalMegaBlock c0AndLtOps cCR imCR []
  have hblkAL := coreIoExec_of_megaBlock 0 4 0xb42 c0AndLtOps cert_c0AndLt cCR imCR []
    hpcCR' hntCR' hnpCR' hldCR (by simp [c0AndLtOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkAL
  have hpcAL : rAL.1.pc = 0xb4e#32 := by rw [evalMegaBlock_pc, hpcCR']; decide
  have hntAL : rAL.1.trapped = false := (evalMegaBlock_trapped ..).trans hntCR'
  have hnpAL : rAL.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpCR'
  have hjLt := coreIoExec_jal_tgt 0 0xb4e .x1 (c0RelI64 0x7f0 0xb4e) 2 0x7f0#32 0xb50#32
    cert_c0LtZJ (by decide) (by decide) (by decide) rAL.1 imCR hpcAL hntAL hnpAL hldCR
  let cJLt := { setSReg rAL.1 .x1 0xb50#32 with pc := 0x7f0#32 }
  obtain ⟨trLt, cLt, imLt, hcmLt, hexLt, hpcLt, hntLt, hnpLt, hldLt, hagLt, h10Lt, hfrLt⟩ :=
    c0_lt8_exec cJLt imCR (c0Slot 1) 0x0dd8#32 0xb50#32 z constNWords hzL (by decide)
      (by decide) (by decide) hrdZCR (by decide) (by decide) (c0_rodata_const_N hldCR)
      (by decide) (by decide) rfl
      (by simp only [cJLt, setSReg_trapped, hntAL]) (by simp only [cJLt, setSReg_pendingWb, hnpAL])
      hldCR
      (by simp only [cJLt, rAL, c0AndLtOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw9, getSReg_setSReg_ite _ hw10,
        getSReg_setSReg_ite _ hw11, reduceCtorEq, ↓reduceIte, hspCR])
      (by simp only [cJLt, rAL, c0AndLtOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw11,
        getSReg_setSReg_same _ hw10, getSReg_setSReg_ite _ hw9, reduceCtorEq, ↓reduceIte, hspCR,
        i64w (0x20 : Int64) 0x20#32]; decide)
      (by simp only [cJLt, rAL, c0AndLtOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_same _ hw11, reduceCtorEq,
        ↓reduceIte, hpcCR', i64w (0 : Int64) 0#32, i64w (658 : Int64) 658#32]; decide)
      (by simp only [cJLt, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  rw [words32Nat_constN] at h10Lt
  let okS : W32 := if 1 ≤ words32Nat s ∧ words32Nat s < n256 then 1#32 else 0#32
  let okR : W32 := if 1 ≤ words32Nat r ∧ words32Nat r < n256 then 1#32 else 0#32
  let okRs : W32 := okS &&& okR
  have h2Lt : getSReg cLt .x2 = c0Sp := by
    rw [hfrLt .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide)]
    simp only [cJLt, rAL, c0AndLtOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw9, getSReg_setSReg_ite _ hw10,
      getSReg_setSReg_ite _ hw11, reduceCtorEq, ↓reduceIte, hspCR]
  have h9Lt : getSReg cLt .x9 = okRs := by
    rw [hfrLt .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide)]
    simp only [cJLt, rAL, c0AndLtOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
      getSReg_setSReg_same _ hw9, reduceCtorEq, ↓reduceIte, h9CR', h10CR, okRs, okS, okR]
  have hrdZLt : readWords imLt (c0Slot 1) 8 = z :=
    (readWords_eq_of_agreeOutside hagLt (by decide) (by decide) (Or.inl (by decide))).trans hrdZCR
  -- 3. Conditional z := z - N -> 0xb62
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
        rw [h10Lt, ite_eq_left hZlt, c0d_getSReg_x0]; rfl
      have hbr' : CoreIoExec 0 [(0xb50#32, .pure)] (fun c im => c = cLt ∧ im = imLt)
          (fun c im => c = { cLt with pc := 0xb62#32 } ∧ im = imLt ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcT] using hbrZ
      exact ⟨_, { cLt with pc := 0xb62#32 }, imLt, rfl,
        hbr'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩), rfl, hntLt, hnpLt, hldLt,
        by rw [getSReg_with_pc]; exact h2Lt, by rw [getSReg_with_pc]; exact h9Lt,
        fun _ _ => rfl, by dsimp only [zMod]; rw [ite_eq_left hZlt]; exact hrdZLt⟩
    · have hcF : branchCond 1 (getSReg cLt .x10) (getSReg cLt .x0) = false := by
        rw [h10Lt, ite_eq_right hZlt, c0d_getSReg_x0]; rfl
      have hbr' : CoreIoExec 0 [(0xb50#32, .pure)] (fun c im => c = cLt ∧ im = imLt)
          (fun c im => c = { cLt with pc := 0xb52#32 } ∧ im = imLt ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcF] using hbrZ
      let rSb := evalMegaBlock c0SubZOps { cLt with pc := 0xb52#32 } imLt []
      have hblkSb := coreIoExec_of_megaBlock 0 5 0xb52 c0SubZOps cert_c0SubZ
        { cLt with pc := 0xb52#32 } imLt [] rfl hntLt hnpLt hldLt
        (by simp [c0SubZOps, MegaBlockPre, MegaMiniPre])
      dsimp only at hblkSb
      have hpcSb : rSb.1.pc = 0xb60#32 := by rw [evalMegaBlock_pc]; dsimp only; decide
      have hntSb : rSb.1.trapped = false := (evalMegaBlock_trapped ..).trans hntLt
      have hnpSb : rSb.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpLt
      have hjSb := coreIoExec_jal_tgt 0 0xb60 .x1 (c0RelI64 0x820 0xb60) 2 0x820#32 0xb62#32
        cert_c0SubZJ (by decide) (by decide) (by decide) rSb.1 imLt hpcSb hntSb hnpSb hldLt
      let cJSb := { setSReg rSb.1 .x1 0xb62#32 with pc := 0x820#32 }
      obtain ⟨trSb, cSb, imSb, hcmSb, hexSb, hpcSb', hntSb', hnpSb', hldSb, hagSb, hrdSb, _,
        hfrSb⟩ :=
        c0_sub8_exec cJSb imLt (c0Slot 1) (c0Slot 1) 0x0dd8#32 0xb62#32 z constNWords hzL
          (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) hrdZLt (by decide) (by decide)
          (c0_rodata_const_N hldLt) (Or.inl rfl) (by decide) rfl
          (by simp only [cJSb, setSReg_trapped, hntSb]) (by simp only [cJSb, setSReg_pendingWb,
            hnpSb])
          hldLt
          (by simp only [cJSb, rSb, c0SubZOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
            getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw11,
            getSReg_setSReg_ite _ hw12, getSReg_setSReg_same _ hw10, reduceCtorEq, ↓reduceIte,
            h2Lt, i64w (0x20 : Int64) 0x20#32]; decide)
          (by simp only [cJSb, rSb, c0SubZOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
            getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
            getSReg_setSReg_ite _ hw12, getSReg_setSReg_same _ hw11, reduceCtorEq, ↓reduceIte,
            h2Lt, i64w (0x20 : Int64) 0x20#32]; decide)
          (by simp only [cJSb, rSb, c0SubZOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
            getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_same _ hw12,
            reduceCtorEq, ↓reduceIte, i64w (0 : Int64) 0#32, i64w (640 : Int64) 640#32]; decide)
          (by simp only [cJSb, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      rw [words32Nat_constN] at hrdSb
      have hsubEq : (2 ^ 256 + words32Nat z - n256) % 2 ^ 256 = words32Nat z - n256 :=
        c0_nat_sub_mod_eq (words32Nat_lt_pow256 hzL) (by decide) hZlt
      refine ⟨_, cSb, imSb, ?_,
        (((hbr'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
          (hblkSb.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hjSb.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hexSb.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)),
        hpcSb', hntSb', hnpSb', hldSb,
        by rw [hfrSb .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          decide) (by decide)]
           simp only [cJSb, rSb, c0SubZOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
             getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
             getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, h2Lt],
        by rw [hfrSb .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          decide) (by decide)]
           simp only [cJSb, rSb, c0SubZOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
             getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
             getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, h9Lt],
        by have h1N : (c0Slot 1).toNat / 4 = 952 := by decide
           rw [h1N] at hagSb; exact hagSb,
        by dsimp only [zMod]; rw [ite_eq_right hZlt, ← hsubEq]; exact hrdSb⟩
      simp only [commProj_append, show commProj [(0xb50#32, .pure)] = [] from rfl,
        c0_commProj_evalMegaBlock_free c0SubZOps (by decide),
        show commProj [(0xb60#32, .pure)] = [] from rfl, hcmSb, List.nil_append]
  -- 4. Push okRs, pop okBasic, push okBasic, beqz -> 0xd5a / 0xb6c
  let rOk := evalMegaBlock c0OkBasicOps cZM imZM [okBasic]
  have hblkOk := coreIoExec_of_megaBlock 0 3 0xb62 c0OkBasicOps cert_c0OkBasic cZM imZM [okBasic]
    hpcZM hntZM hnpZM hldZM (by simp [c0OkBasicOps, MegaBlockPre, MegaMiniPre, execMegaMini])
  dsimp only at hblkOk
  have hpcOk : rOk.1.pc = 0xb68#32 := by rw [evalMegaBlock_pc, hpcZM]; decide
  have hntOk : rOk.1.trapped = false := (evalMegaBlock_trapped ..).trans hntZM
  have hnpOk : rOk.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpZM
  have h13Ok : getSReg rOk.1 .x13 = okBasic := by
    simp only [rOk, c0OkBasicOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_same _ hw13, List.headD]
  have h2Ok : getSReg rOk.1 .x2 = c0Sp := by
    simp only [rOk, c0OkBasicOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hspZM]
  have hcmOk : commProj rOk.2.2.2 = [.fifoPush 2 okRs, .fifoPop 3 okBasic, .fifoPush 0 okBasic] :=
    by
    simp only [rOk, c0OkBasicOps, evalMegaBlock, execMegaMini, commProj, BioIoOp.isComm,
      ↓reduceIte, getSReg_with_pc, getSReg_setSReg_same _ hw13, h9ZM, List.headD]
  have hbr := coreIoExec_branch_tgt 0 0xb68 0 .x13 .x0 498 4 0xd5a#32 0xb6c#32 cert_c0BrBasic
    (by decide) (by decide) (by decide) rOk.1 imZM hpcOk hntOk hnpOk hldZM
  let cEnd := { rOk.1 with pc := if okBasic = 0#32 then 0xd5a#32 else 0xb6c#32 }
  have hbr' : CoreIoExec 0 [(0xb68#32, .pure)] (fun c im => c = rOk.1 ∧ im = imZM)
      (fun c im => c = cEnd ∧ im = imZM ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 0 im) := by
    by_cases h0 : okBasic = 0#32
    · have hcT : branchCond 0 (getSReg rOk.1 .x13) (getSReg rOk.1 .x0) = true := by
        rw [h13Ok, h0, c0d_getSReg_x0]; rfl
      simpa [hcT, h0, cEnd] using hbr
    · have hcF : branchCond 0 (getSReg rOk.1 .x13) (getSReg rOk.1 .x0) = false := by
        rw [h13Ok, c0d_getSReg_x0]; simp only [branchCond, beq_eq_false_iff_ne]; exact h0
      simpa [hcF, h0, cEnd] using hbr
  have hexAll :=
    (((((((((((((((((hblkSw.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himSw ▸ h.2.1⟩)).trans
      (hjPR.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexPR.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkPZ.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hjPZ.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexPZ.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkE2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hjCS.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexCS.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkCR.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hjCR.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexCR.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkAL.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hjLt.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexLt.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexZM) |>.trans
      (hblkOk.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))) |>.trans hbr'
  refine ⟨_, cEnd, imZM, ?_, hexAll, rfl, hntOk, hnpOk, hldZM,
    by rw [getSReg_with_pc]; exact h2Ok,
    (readWords_eq_of_agreeOutside hagZM (by decide) (by decide) (Or.inl (by decide))).trans
      ((readWords_eq_of_agreeOutside hagLt (by decide) (by decide) (Or.inl (by decide))).trans
        ((hagCRSlot 0 (by decide) (by decide)).trans hrdSPZ)),
    hrdZM,
    (readWords_eq_of_agreeOutside hagZM (by decide) (by decide) (Or.inr (by decide))).trans
      ((readWords_eq_of_agreeOutside hagLt (by decide) (by decide) (Or.inr (by decide))).trans
        ((hagCRSlot 8 (by decide) (by decide)).trans hrdRPZ))⟩
  dsimp only [rE2] at hcmE2
  dsimp only [rOk] at hcmOk
  simp only [commProj_append,
    c0_commProj_evalMegaBlock_free c0SwClkOps (by decide),
    show commProj [(0xb2e#32, .pure)] = [] from rfl, hcmPR,
    c0_commProj_evalMegaBlock_free c0PopZOps (by decide),
    show commProj [(0xb32#32, .pure)] = [] from rfl, hcmPZ,
    hcmE2, show commProj [(0xb3a#32, .pure)] = [] from rfl, hcmCS,
    c0_commProj_evalMegaBlock_free c0ChkROps (by decide),
    show commProj [(0xb40#32, .pure)] = [] from rfl, hcmCR,
    c0_commProj_evalMegaBlock_free c0AndLtOps (by decide),
    show commProj [(0xb4e#32, .pure)] = [] from rfl, hcmLt,
    hcmZM, hcmOk, show commProj [(0xb68#32, .pure)] = [] from rfl, List.nil_append, List.append_nil]
  simp only [List.cons_append, List.nil_append, List.append_assoc, okRs, okS, okR]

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
      have hi2 : i.val = 2 := by omega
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
        have hi2 : i.val = 2 := by omega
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
    intro i hi; dsimp only [setC0Slot]
    by_cases h2 : i = ⟨2, by decide⟩
    · simp only [h2, ↓reduceIte]; exact hD.2 ⟨6, by decide⟩ (by decide)
    · simp only [h2, ↓reduceIte]; exact hD.2 i hi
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
          · rw [ite_eq_left hR]; dsimp only [c0DblBodySpec]
            exact ⟨c0d_natToWords_lt (fpSub_lt ..), c0d_natToWords_lt (fpSub_lt ..),
              ⟨hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩
          · rw [ite_eq_right hR]; exact ⟨⟨hxL, hxLt⟩, ⟨hyL, hyLt⟩, ⟨hzL, hzLt⟩⟩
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
    unfold c0MainSpec; rw [ite_eq_left hB0]
    simp only [commProj_append, hcm0a, c0_epi_d5a_comm, List.append_assoc]
  · have hpc0a' : c0a.pc = 0xb6c#32 := by rw [hpc0a, ite_eq_right hB0]
    let zMod := if words32Nat d.z < n256 then d.z else natToWords32 8 (words32Nat d.z - n256)
    have hzModL : zMod.length = 8 := by
      dsimp only [zMod]; by_cases h : words32Nat d.z < n256
      · rw [ite_eq_left h]; exact hv.2.2.1
      · rw [ite_eq_right h]; exact natToWords32_length ..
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
      dsimp only [okCurve]; rw [hOnInd.2.1, hOnInd.2.2]
    by_cases hC0 : okCurve = 0#32
    · have hpc0b' : c0b.pc = 0xd5a#32 := by rw [hpc0b, ite_eq_left hC0]
      have hEpi := c0_epilogue_at_d5a_exec c0b im0b hpc0b' hnt0b hnp0b hld0b hsp0b
      refine ⟨_, ?_, ((hex0a.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
        (hex0b.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hEpi⟩
      rw [c0MainSpec_eq_ok d hB0 qxM qyM rOnB hqxM hqyM hrOnB]
      unfold c0MainSpecOk; dsimp only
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
            Nat.shiftRight_eq_div_pow]; omega
        rw [hprP1 _ (Or.inl (by omega)), hpr0c _ (by omega)]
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
          rw [h.1]; cases c0c with
          | mk pc regs gm em tr wb =>
            cases regs; rfl⟩, h.2⟩)
          (fun _ _ h => ⟨h.1, h.2.1⟩)
      refine ⟨_, ?_,
        ((((hex0a.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
          (hex0b.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hex0c.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          hP1Cast).trans hexP2⟩
      rw [c0MainSpec_eq_ok d hB0 qxM qyM rOnB hqxM hqyM hrOnB]
      unfold c0MainSpecOk; dsimp only
      rw [ite_eq_right (hOkEq ▸ hC0)]
      rw [commProj_append, commProj_append, commProj_append, commProj_append,
        hcm0a, hcm0b, ite_eq_right hC0, hOnInd.1, hOnInd.2.1, hOnInd.2.2,
        hcm0c, hcmP1, hcmP2]
      dsimp only [rP1]
      rw [h0cInd]
      simp only [List.append_nil, List.append_assoc, zMod]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
