/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384MontMulOuter
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# RV32IMAC Lifting Proofs for `mont_mul` (`P384MontMulProof`)

Exact machine-code lifting directly over `P384SafeSteps` (224 B = 56 words stack):
- `mont_mul_spec` & `mont_mul_self_spec` (`0x6009_0c12`) — exact `ciosMontMul` for ANY odd
  384-bit modulus `m`!
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.FiatCrypto.P384Ecc

@[expose] public section

/-! ## 1. 36-Word Frame Split/Merge & Final CIOS Reduction Arithmetic -/

private theorem frame36_split (spB : BitVec 32) (ws : Nat → BitVec 32)
    (hWrap : spB.toNat + 144 ≤ 2 ^ 32) :
    (P384Region.word spB 36 ws).asSep =
      (P384Region.word spB 2 ws).asSep ⋆
      ((P384Region.word (spB + 8#32) 13 (fun i => ws (2 + i))).asSep ⋆
      ((P384Region.word (spB + 60#32) 13 (fun i => ws (15 + i))).asSep ⋆
      (P384Region.word (spB + 112#32) 8 (fun i => ws (28 + i))).asSep)) := by
  have h1 := wordRegion_split_add spB 2 34 ws hWrap
  have h2 := wordRegion_split_add (spB + 8#32) 13 21 (fun i => ws (2 + i)) (by
    rw [bv32_add_toNat_of_le (by omega)]; omega)
  have h3 := wordRegion_split_add (spB + 60#32) 13 8 (fun i => ws (15 + i)) (by
    rw [bv32_add_toNat_of_le (by omega)]; omega)
  have hC1 : (P384Region.word (spB + 60#32) 21 (fun i => ws (2 + (13 + i)))).asSep =
      (P384Region.word (spB + 60#32) (13 + 8) (fun i => ws (15 + i))).asSep :=
    wordRegion_congr (fun i _ => by congr 1; omega)
  have hC2 : (P384Region.word (spB + 112#32) 8 (fun i => ws (15 + (13 + i)))).asSep =
      (P384Region.word (spB + 112#32) 8 (fun i => ws (28 + i))).asSep :=
    wordRegion_congr (fun i _ => by congr 1; omega)
  change (P384Region.word spB (2 + 34) ws).asSep = _
  rw [h1, show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl]
  change _ ⋆ (P384Region.word (spB + 8#32) (13 + 21) (fun i => ws (2 + i))).asSep = _
  rw [h2, show spB + 8#32 + BitVec.ofNat 32 (4 * 13) = spB + 60#32 by rw [BitVec.add_assoc]; rfl,
    hC1, h3,
    show spB + 60#32 + BitVec.ofNat 32 (4 * 13) = spB + 112#32 by rw [BitVec.add_assoc]; rfl,
    hC2]

private theorem frame36_merge_exists {sp : BitVec 32} {wsCal wP wT wS wSv : Nat → BitVec 32}
    {frame : Mem 32 → Prop} {dmem : Mem 32} (hGe : 224 ≤ sp.toNat)
    (hMem : dmem =⋆ stackSep (sp - 144#32) 20 wsCal ⋆
      ((P384Region.word (sp - 144#32) 2 wP).asSep ⋆
      ((P384Region.word (sp - 144#32 + 8#32) 13 wT).asSep ⋆
      ((P384Region.word (sp - 144#32 + 60#32) 13 wS).asSep ⋆
      ((P384Region.word (sp - 144#32 + 112#32) 8 wSv).asSep ⋆ frame))))) :
    ∃ wsSp', dmem =⋆ stackSep sp 56 wsSp' ⋆ frame := by
  let spB := sp - 144#32
  have hWrap : spB.toNat + 144 ≤ 2 ^ 32 := by
    have hSub : spB.toNat = sp.toNat - 144 := bv32_sub_toNat (by omega)
    have := sp.isLt; omega
  let wFr : Nat → BitVec 32 := fun i =>
    if i < 2 then wP i else if i < 15 then wT (i - 2)
    else if i < 28 then wS (i - 15) else wSv (i - 28)
  have hFr : (P384Region.word spB 2 wP).asSep ⋆
      ((P384Region.word (spB + 8#32) 13 wT).asSep ⋆
      ((P384Region.word (spB + 60#32) 13 wS).asSep ⋆
      (P384Region.word (spB + 112#32) 8 wSv).asSep)) = (P384Region.word spB 36 wFr).asSep := by
    rw [frame36_split spB wFr hWrap]
    have hA : (P384Region.word spB 2 wFr).asSep = (P384Region.word spB 2 wP).asSep :=
      wordRegion_congr (fun i hi => by simp [wFr, hi])
    have hB : (P384Region.word (spB + 8#32) 13 (fun i => wFr (2 + i))).asSep =
        (P384Region.word (spB + 8#32) 13 wT).asSep :=
      wordRegion_congr (fun i hi => by
        simp [wFr, show ¬(2 + i < 2) by omega, show 2 + i < 15 by omega])
    have hC : (P384Region.word (spB + 60#32) 13 (fun i => wFr (15 + i))).asSep =
        (P384Region.word (spB + 60#32) 13 wS).asSep :=
      wordRegion_congr (fun i hi => by
        simp [wFr, show ¬(15 + i < 2) by omega, show ¬(15 + i < 15) by omega,
          show 15 + i < 28 by omega])
    have hD : (P384Region.word (spB + 112#32) 8 (fun i => wFr (28 + i))).asSep =
        (P384Region.word (spB + 112#32) 8 wSv).asSep :=
      wordRegion_congr (fun i _ => by
        simp [wFr, show ¬(28 + i < 2) by omega, show ¬(28 + i < 15) by omega,
          show ¬(28 + i < 28) by omega])
    rw [hA, hB, hC, hD]
  have hM' : dmem =⋆ stackSep spB 20 wsCal ⋆ ((P384Region.word spB 36 wFr).asSep ⋆ frame) := by
    rw [← hFr]; fperm
  exact stackSep_merge_exists (nCal := 20) (nFrame := 36) (by omega) hM'

private theorem cios_final_sub {tW : Nat → BitVec 32} {m : Nat}
    (hmLt : m < R384) (hLt : limbsVal tW 13 < 2 * m) :
    let tLo := fe12Val (wordsToFe12 tW)
    (tW 12 ≠ 0#32 ∨ m ≤ tLo →
      (subRawSpec tLo m).1 = (if m ≤ limbsVal tW 13 then limbsVal tW 13 - m else limbsVal tW 13)) ∧
    (tW 12 = 0#32 ∧ tLo < m →
      tLo = (if m ≤ limbsVal tW 13 then limbsVal tW 13 - m else limbsVal tW 13)) := by
  intro tLo
  have hLoEq : tLo = limbsVal tW 12 := by
    unfold tLo fe12Val; exact limbsVal_congr (fun i hi => by simp [wordsToFe12, hi])
  have h13 : limbsVal tW 13 = tLo + (tW 12).toNat * R384 := by rw [hLoEq]; rfl
  have hLoLt : tLo < R384 := fe12Val_lt _
  have hHiLe : (tW 12).toNat ≤ 1 := by
    by_cases hGt : (tW 12).toNat ≤ 1
    · exact hGt
    · have hGe2 : 2 ≤ (tW 12).toNat := by omega
      have hMul : 2 * R384 ≤ (tW 12).toNat * R384 := Nat.mul_le_mul_right R384 hGe2
      omega
  have hHi01 : (tW 12).toNat = 0 ∨ (tW 12).toNat = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp hHiLe
  constructor
  · intro hCond
    rcases hHi01 with h0 | h1
    · have hZ : tW 12 = 0#32 := BitVec.eq_of_toNat_eq h0
      have hGeM : m ≤ tLo := by
        rcases hCond with hne | hge
        · exact absurd hZ hne
        · exact hge
      rw [h13, h0, Nat.zero_mul, Nat.add_zero]
      simp [subRawSpec, hGeM]
    · rw [h13, h1, Nat.one_mul] at hLt ⊢
      have hGe : m ≤ tLo + R384 := by omega
      have hNotGe : ¬(m ≤ tLo) := by omega
      simp only [subRawSpec, hNotGe, hGe, ↓reduceIte]; omega
  · rintro ⟨hZ, hLtM⟩
    have h0 : (tW 12).toNat = 0 := by rw [hZ]; rfl
    rw [h13, h0, Nat.zero_mul, Nat.add_zero]
    simp [show ¬(m ≤ tLo) by omega]

/-! ## 2. `mont_mul` (`0x6009_0c12`, 224 B stack = 56 words) -/

private noncomputable abbrev trMontPro : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090c12#32, 2, .ADDI .sp .sp (.int64 (-144))),
    (0x60090c14#32, 2, .SW .ra ⟨.sp, .int64 140⟩),
    (0x60090c16#32, 2, .SW .s0 ⟨.sp, .int64 136⟩),
    (0x60090c18#32, 2, .SW .s1 ⟨.sp, .int64 132⟩),
    (0x60090c1a#32, 2, .SW .s2 ⟨.sp, .int64 128⟩),
    (0x60090c1c#32, 2, .SW .s3 ⟨.sp, .int64 124⟩),
    (0x60090c1e#32, 2, .SW .s4 ⟨.sp, .int64 120⟩),
    (0x60090c20#32, 2, .SW .s5 ⟨.sp, .int64 116⟩),
    (0x60090c22#32, 2, .SW .s6 ⟨.sp, .int64 112⟩),
    (0x60090c24#32, 2, .ADD .s4 .x0 .a4),
    (0x60090c26#32, 2, .ADD .s3 .x0 .a3),
    (0x60090c28#32, 2, .ADD .s5 .x0 .a2),
    (0x60090c2a#32, 2, .ADD .s6 .x0 .a1),
    (0x60090c2c#32, 2, .ADD .s2 .x0 .a0),
    (0x60090c2e#32, 2, .ADDI .a0 .sp (.int64 8)),
    (0x60090c30#32, 4, .ADDI .a2 .x0 (.int64 52)),
    (0x60090c34#32, 2, .ADDI .a1 .x0 (.int64 0)) ]

private noncomputable abbrev trMontSetup : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090c3e#32, 2, .ADDI .a4 .x0 (.int64 0)),
    (0x60090c40#32, 2, .ADDI .t1 .x0 (.int64 0)),
    (0x60090c42#32, 4, .LW .t0 ⟨.s3, .int64 0⟩),
    (0x60090c46#32, 4, .ADDI .a6 .s3 (.int64 4)),
    (0x60090c4a#32, 4, .ADDI .a7 .sp (.int64 12)) ]

private noncomputable abbrev trMontGe : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090cf8#32, 2, .ADDI .a0 .sp (.int64 8)),
    (0x60090cfa#32, 2, .ADD .a1 .x0 .s3) ]

private noncomputable abbrev trMontSub : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090d06#32, 2, .ADDI .a0 .sp (.int64 60)),
    (0x60090d08#32, 2, .ADDI .a1 .sp (.int64 8)),
    (0x60090d0a#32, 2, .ADD .a2 .x0 .s3) ]

private noncomputable abbrev trMontCopy : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090d16#32, 4, .ADDI .a2 .x0 (.int64 48)),
    (0x60090d1a#32, 2, .ADD .a0 .x0 .s2) ]

private noncomputable abbrev trMontEpi : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090d24#32, 2, .LW .ra ⟨.sp, .int64 140⟩),
    (0x60090d26#32, 2, .LW .s0 ⟨.sp, .int64 136⟩),
    (0x60090d28#32, 2, .LW .s1 ⟨.sp, .int64 132⟩),
    (0x60090d2a#32, 2, .LW .s2 ⟨.sp, .int64 128⟩),
    (0x60090d2c#32, 2, .LW .s3 ⟨.sp, .int64 124⟩),
    (0x60090d2e#32, 2, .LW .s4 ⟨.sp, .int64 120⟩),
    (0x60090d30#32, 2, .LW .s5 ⟨.sp, .int64 116⟩),
    (0x60090d32#32, 2, .LW .s6 ⟨.sp, .int64 112⟩),
    (0x60090d34#32, 2, .ADDI .sp .sp (.int64 144)) ]

private theorem chk_mont_pro : p384CheckTrace trMontPro := by decide +kernel
private theorem chk_mont_setup : p384CheckTrace trMontSetup := by decide +kernel
private theorem chk_mont_ge : p384CheckTrace trMontGe := by decide +kernel
private theorem chk_mont_sub : p384CheckTrace trMontSub := by decide +kernel
private theorem chk_mont_copy : p384CheckTrace trMontCopy := by decide +kernel
private theorem chk_mont_epi : p384CheckTrace trMontEpi := by decide +kernel

private def MontKeepCal (c0 : P384Callee) (spB pOut pM : BitVec 32) (rf : RegFile 32) : Prop :=
  rf.get .sp = spB ∧ rf.get .s2 = pOut ∧ rf.get .s3 = pM ∧
  rf.get .gp = c0.gp ∧ rf.get .tp = c0.tp ∧ rf.get .s7 = c0.s7 ∧
  rf.get .s8 = c0.s8 ∧ rf.get .s9 = c0.s9 ∧ rf.get .s10 = c0.s10 ∧ rf.get .s11 = c0.s11

private theorem montKeepCal_abi {c0 : P384Callee} {spB pOut pM : BitVec 32}
    {rf1 rf2 : RegFile 32} (hA : P384AbiPreserved rf1 rf2)
    (hK : MontKeepCal c0 spB pOut pM rf1) : MontKeepCal c0 spB pOut pM rf2 :=
  ⟨(hA .sp rfl).trans hK.1, (hA .s2 rfl).trans hK.2.1, (hA .s3 rfl).trans hK.2.2.1,
    (hA .gp rfl).trans hK.2.2.2.1, (hA .tp rfl).trans hK.2.2.2.2.1,
    (hA .s7 rfl).trans hK.2.2.2.2.2.1, (hA .s8 rfl).trans hK.2.2.2.2.2.2.1,
    (hA .s9 rfl).trans hK.2.2.2.2.2.2.2.1, (hA .s10 rfl).trans hK.2.2.2.2.2.2.2.2.1,
    (hA .s11 rfl).trans hK.2.2.2.2.2.2.2.2.2⟩

private theorem mont_mul_finish {st0 stC : MachineState 32} {ra sp pOut pM pSrc : BitVec 32}
    {old m resFe : Fe12} {wsSp wsCC wTC wSC wSv : Nat → BitVec 32} {inSep frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 224 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0) (hOutWrap : pOut.toNat + 48 ≤ 2 ^ 32)
    (hSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s6)
    (hSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s5)
    (hSv2 : wSv 2 = (p384CalleeOfRf st0.data.regs).s4)
    (hSv3 : wSv 3 = (p384CalleeOfRf st0.data.regs).s3)
    (hSv4 : wSv 4 = (p384CalleeOfRf st0.data.regs).s2)
    (hSv5 : wSv 5 = (p384CalleeOfRf st0.data.regs).s1)
    (hSv6 : wSv 6 = (p384CalleeOfRf st0.data.regs).s0)
    (hSv7 : wSv 7 = ra)
    (hPcC : stC.pc = p384Pc64 0x60090d16#32)
    (hKeepC : MontKeepCal (p384CalleeOfRf st0.data.regs) (sp - 144#32) pOut pM stC.data.regs)
    (hA1C : stC.data.regs.get .a1 = pSrc) (hSrcWrap : pSrc.toNat + 48 ≤ 2 ^ 32)
    (hSrcCase :
      (pSrc = (sp - 144#32) + 8#32 ∧ (P384Region.word ((sp - 144#32) + 8#32) 13 wTC).asSep =
        fe12Sep ((sp - 144#32) + 8#32) resFe ⋆
        (P384Region.word ((sp - 144#32) + 56#32) 1 (fun _ => wTC 12)).asSep) ∨
      (pSrc = (sp - 144#32) + 60#32 ∧ (P384Region.word ((sp - 144#32) + 60#32) 13 wSC).asSep =
        fe12Sep ((sp - 144#32) + 60#32) resFe ⋆
        (P384Region.word ((sp - 144#32) + 108#32) 1 (fun _ => wSC 12)).asSep))
    (hMemC : stC.data.dmem =⋆ stackSep (sp - 144#32) 20 wsCC ⋆
      ((P384Region.word (sp - 144#32) 2 (fun i => wsSp (20 + i))).asSep ⋆
      ((P384Region.word ((sp - 144#32) + 8#32) 13 wTC).asSep ⋆
      ((P384Region.word ((sp - 144#32) + 60#32) 13 wSC).asSep ⋆
      ((P384Region.word ((sp - 144#32) + 112#32) 8 wSv).asSep ⋆
      (fe12Sep pOut old ⋆ (fe12Sep pM m ⋆ (inSep ⋆ frame)))))))) :
    ∃ nF stF wsSp', P384SafeSteps nF stC stF ∧
      stF.pc = p384Pc64 ra ∧ stF.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧
      stF.data.dmem =⋆ stackSep sp 56 wsSp' ⋆
        (fe12Sep pOut resFe ⋆ (fe12Sep pM m ⋆ (inSep ⋆ frame))) := by
  let spB : BitVec 32 := sp - 144#32
  have hSpB : spB + 144#32 = sp := BitVec.sub_add_cancel sp 144#32
  have hSpBToNat : spB.toNat = sp.toNat - 144 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 144 ≤ 2 ^ 32 := by have := sp.isLt; omega
  have hSvAdd32 : (spB + 112#32) + 32#32 = sp := by
    rw [BitVec.add_assoc, show (112#32 : BitVec 32) + 32#32 = 144#32 from rfl, hSpB]
  have hSvSub112 : (spB + 112#32) + (-112#32 : BitVec 32) = spB := by
    rw [BitVec.add_assoc]; simp
  let c0 := p384CalleeOfRf st0.data.regs
  obtain ⟨regsD, stDa, hPDa, hPcDa, hRegsDa, hOutDa, hDmemDa⟩ :=
    p384Trace_pure_checkpoint chk_mont_copy hPcC
      (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
      (0#32 + stC.data.regs.X18, stC.data.regs.X11, 0#32 + 48#32,
        p384CalleeOfRf stC.data.regs) rfl
  obtain ⟨stD, hCallCp, hPcD, hRaD, hRegsDb, hDmemDb⟩ :=
    p384Step_call_at 0x60090d1c#32 PC_MEMCPY 0 0x346 hPcDa
  have hKeepD : MontKeepCal c0 spB pOut pM stD.data.regs := by
    apply montKeepCal_abi (p384AbiPreserved_of_ne_ra hRegsDb)
    apply montKeepCal_abi (p384AbiPreserved_of_calleeEq _) hKeepC
    have h : p384CalleeOfSym regsD = p384CalleeOfRf stC.data.regs :=
      congrArg (fun x => x.2.2.2) hOutDa
    unfold p384CalleeOfSym at h; unfold p384CalleeOfRf
    rw [hRegsDa .sp, hRegsDa .gp, hRegsDa .tp, hRegsDa .s0, hRegsDa .s1, hRegsDa .s2,
        hRegsDa .s3, hRegsDa .s4, hRegsDa .s5, hRegsDa .s6, hRegsDa .s7, hRegsDa .s8,
        hRegsDa .s9, hRegsDa .s10, hRegsDa .s11]; exact h
  have hA0_D : stD.data.regs.get .a0 = pOut := by
    have hs2 : stC.data.regs.X18 = pOut := hKeepC.2.1
    simpa [hs2] using (hRegsDb .a0 (by decide)).trans
      ((hRegsDa .a0).trans (congrArg Prod.fst hOutDa))
  have hA1_D : stD.data.regs.get .a1 = pSrc := by
    have ha1 : stC.data.regs.X11 = pSrc := hA1C
    simpa [ha1] using (hRegsDb .a1 (by decide)).trans
      ((hRegsDa .a1).trans (congrArg (fun x => x.2.1) hOutDa))
  have hA2_D : stD.data.regs.get .a2 = 48#32 := by
    simpa using (hRegsDb .a2 (by decide)).trans
      ((hRegsDa .a2).trans (congrArg (fun x => x.2.2.1) hOutDa))
  have hCpDone : ∃ nCp stE, P384SafeSteps nCp stD stE ∧
      stE.pc = p384Pc64 0x60090d24#32 ∧ P384AbiPreserved stD.data.regs stE.data.regs ∧
      stE.data.dmem =⋆ stackSep spB 20 wsCC ⋆
        ((P384Region.word spB 2 (fun i => wsSp (20 + i))).asSep ⋆
        ((P384Region.word (spB + 8#32) 13 wTC).asSep ⋆
        ((P384Region.word (spB + 60#32) 13 wSC).asSep ⋆
        ((P384Region.word (spB + 112#32) 8 wSv).asSep ⋆
        (fe12Sep pOut resFe ⋆ (fe12Sep pM m ⋆ (inSep ⋆ frame))))))) := by
    rcases hSrcCase with ⟨rfl, hSp1⟩ | ⟨rfl, hSp2⟩
    · have hMemD : stD.data.dmem =⋆ fe12Sep pOut old ⋆ (fe12Sep (spB + 8#32) resFe ⋆
          (stackSep spB 20 wsCC ⋆ ((P384Region.word spB 2 (fun i => wsSp (20 + i))).asSep ⋆
          ((P384Region.word (spB + 56#32) 1 (fun _ => wTC 12)).asSep ⋆
          ((P384Region.word (spB + 60#32) 13 wSC).asSep ⋆
          ((P384Region.word (spB + 112#32) 8 wSv).asSep ⋆
          (fe12Sep pM m ⋆ (inSep ⋆ frame)))))))) := by
        rw [hDmemDb, hDmemDa]; rw [hSp1] at hMemC; fperm
      obtain ⟨nCp, stE, hCp, hPcE, _, _, hAbiE, hMemE⟩ :=
        memcpy_fe12_spec hPcD hRaD (by decide) hA0_D hA1_D hA2_D hOutWrap hSrcWrap hMemD
      refine ⟨nCp, stE, hCp, hPcE, hAbiE, ?_⟩; rw [hSp1]; fperm
    · have hMemD : stD.data.dmem =⋆ fe12Sep pOut old ⋆ (fe12Sep (spB + 60#32) resFe ⋆
          (stackSep spB 20 wsCC ⋆ ((P384Region.word spB 2 (fun i => wsSp (20 + i))).asSep ⋆
          ((P384Region.word (spB + 8#32) 13 wTC).asSep ⋆
          ((P384Region.word (spB + 108#32) 1 (fun _ => wSC 12)).asSep ⋆
          ((P384Region.word (spB + 112#32) 8 wSv).asSep ⋆
          (fe12Sep pM m ⋆ (inSep ⋆ frame)))))))) := by
        rw [hDmemDb, hDmemDa]; rw [hSp2] at hMemC; fperm
      obtain ⟨nCp, stE, hCp, hPcE, _, _, hAbiE, hMemE⟩ :=
        memcpy_fe12_spec hPcD hRaD (by decide) hA0_D hA1_D hA2_D hOutWrap hSrcWrap hMemD
      refine ⟨nCp, stE, hCp, hPcE, hAbiE, ?_⟩; rw [hSp2]; fperm
  obtain ⟨nCp, stE, hCp, hPcE, hAbiE, hMemE⟩ := hCpDone
  have hKeepE : MontKeepCal c0 spB pOut pM stE.data.regs := montKeepCal_abi hAbiE hKeepD
  let frEpi : Mem 32 → Prop :=
    stackSep spB 20 wsCC ⋆ ((P384Region.word spB 2 (fun i => wsSp (20 + i))).asSep ⋆
    ((P384Region.word (spB + 8#32) 13 wTC).asSep ⋆
    ((P384Region.word (spB + 60#32) 13 wSC).asSep ⋆
    (fe12Sep pOut resFe ⋆ (fe12Sep pM m ⋆ (inSep ⋆ frame))))))
  let mE : P384Mem := { P384Mem.empty with r0 := .word (spB + 112#32) 8 wSv }
  let crE := (CryptoRegsV2.ofRegFile stE.data.regs).set .sp (.ptr 0 (spB + 112#32) (-112#32))
  have hME : (⟨0x60090d24#32, crE, mE⟩ : P384SymState).Matches frEpi stE :=
    ⟨hPcE, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile mE stE.data.regs)
      .sp (.ptr 0 (spB + 112#32) (-112#32)) rfl (by rw [hKeepE.1]; exact hSvSub112.symm),
      p384Mem1_matches (bv32_word_valid_of_off (off := 28) (n := 8) (m := 36) hSpBAl hSpBWrap
        (by decide)) (by dsimp only [frEpi]; fperm)⟩
  let cFExp : P384Callee :=
    { p384CalleeOfRf stE.data.regs with
      sp := (spB + 112#32) + 32#32, s0 := wSv 6, s1 := wSv 5, s2 := wSv 4,
      s3 := wSv 3, s4 := wSv 2, s5 := wSv 1, s6 := wSv 0 }
  obtain ⟨regsF, wSvF, stF, hPF, hPcF, hAgF, hMemF, hOutF⟩ :=
    p384Trace_mem1_checkpoint chk_mont_epi hME
      (fun regs _ => ((regs.get .ra).eval, p384CalleeOfSym regs))
      (wSv 7, cFExp) rfl
  have hRaF : stF.data.regs.get .ra = ra :=
    ((hAgF .ra).1.trans (congrArg Prod.fst hOutF)).trans hSv7
  have hCalF : p384CalleeOfRf stF.data.regs = c0 := by
    have hS : p384CalleeOfSym regsF = cFExp := congrArg Prod.snd hOutF
    rw [p384CalleeOfRf_eq_of_agree hAgF, hS]
    dsimp only [cFExp, c0, p384CalleeOfRf]
    rw [hSvAdd32, hSp, hSv6, hSv5, hSv4, hSv3, hSv2, hSv1, hSv0,
      hKeepE.2.2.2.1, hKeepE.2.2.2.2.1, hKeepE.2.2.2.2.2.1, hKeepE.2.2.2.2.2.2.1,
      hKeepE.2.2.2.2.2.2.2.1, hKeepE.2.2.2.2.2.2.2.2.1, hKeepE.2.2.2.2.2.2.2.2.2]
    rfl
  have hRet := p384Step_ret_at 0x60090d36#32 2 hPcF hRaF hRaAl
  have hMemF' : stF.data.dmem =⋆ stackSep spB 20 wsCC ⋆
      ((P384Region.word spB 2 (fun i => wsSp (20 + i))).asSep ⋆
      ((P384Region.word (spB + 8#32) 13 wTC).asSep ⋆
      ((P384Region.word (spB + 60#32) 13 wSC).asSep ⋆
      ((P384Region.word (spB + 112#32) 8 wSvF).asSep ⋆
      (fe12Sep pOut resFe ⋆ (fe12Sep pM m ⋆ (inSep ⋆ frame))))))) := by
    dsimp only [frEpi] at hMemF; fperm
  obtain ⟨wsSp', hMerged⟩ := frame36_merge_exists hSpGe hMemF'
  exact ⟨_, _, wsSp', (((hPDa.trans hCallCp).trans hCp).trans hPF).trans hRet,
    rfl, hRaF, p384AbiPreserved_of_calleeEq hCalF, hMerged⟩

private theorem mont_mul_gen {st0 : MachineState 32} {ra sp pOut pA pB pM m0inv : BitVec 32}
    {old a b m : Fe12} {wsSp : Nat → BitVec 32} {inSep frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_MONT_MUL)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 224 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pOut) (hA1 : st0.data.regs.get .a1 = pA)
    (hA2 : st0.data.regs.get .a2 = pB) (hA3 : st0.data.regs.get .a3 = pM)
    (hA4 : st0.data.regs.get .a4 = m0inv)
    (hOutWrap : pOut.toNat + 48 ≤ 2 ^ 32)
    (hAAl : pA.toNat % 4 = 0) (hAWrap : pA.toNat + 48 ≤ 2 ^ 32)
    (hBAl : pB.toNat % 4 = 0) (hBWrap : pB.toNat + 48 ≤ 2 ^ 32)
    (hMAl : pM.toNat % 4 = 0) (hMWrap : pM.toNat + 48 ≤ 2 ^ 32)
    (hMInv : (fe12Val m * m0inv.toNat + 1) % 2 ^ 32 = 0)
    (hBLt : fe12Val b < fe12Val m)
    (hInA : ∃ rA, inSep = fe12Sep pA a ⋆ rA)
    (hInB : ∃ rB, inSep = fe12Sep pB b ⋆ rB)
    (hMem : st0.data.dmem =⋆ stackSep sp 56 wsSp ⋆
      (fe12Sep pOut old ⋆ (fe12Sep pM m ⋆ (inSep ⋆ frame)))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp 56 wsSp' ⋆
        (fe12Sep pOut (fe12OfNat (ciosMontMul (fe12Val a) (fe12Val b) (fe12Val m) m0inv.toNat)) ⋆
        (fe12Sep pM m ⋆ (inSep ⋆ frame))) := by
  let spB : BitVec 32 := sp - 144#32
  have hSpB : spB + 144#32 = sp := BitVec.sub_add_cancel sp 144#32
  have hSpBToNat : spB.toNat = sp.toNat - 144 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 144 ≤ 2 ^ 32 := by have := sp.isLt; omega
  have hTAl : (spB + 8#32).toNat % 4 = 0 := bv32_add_align4 hSpBAl (by decide) (by omega)
  have hTWrap : (spB + 8#32).toNat + 52 ≤ 2 ^ 32 := by rw [bv32_add_toNat_of_le (by omega)]; omega
  have hSAl : (spB + 60#32).toNat % 4 = 0 := bv32_add_align4 hSpBAl (by decide) (by omega)
  have hSWrap : (spB + 60#32).toNat + 52 ≤ 2 ^ 32 := by rw [bv32_add_toNat_of_le (by omega)]; omega
  have hSvAdd32 : (spB + 112#32) + 32#32 = sp := by
    rw [BitVec.add_assoc, show (112#32 : BitVec 32) + 32#32 = 144#32 from rfl, hSpB]
  have hSvSub112 : (spB + 112#32) + (-112#32 : BitVec 32) = spB := by rw [BitVec.add_assoc]; simp
  have hSvSub104 : (spB + 112#32) + (-104#32 : BitVec 32) = spB + 8#32 := by
    rw [BitVec.add_assoc]; rfl
  let c0 := p384CalleeOfRf st0.data.regs
  have hSpSplit : stackSep sp 56 wsSp =
      stackSep spB 20 wsSp ⋆
      ((P384Region.word spB 2 (fun i => wsSp (20 + i))).asSep ⋆
      ((P384Region.word (spB + 8#32) 13 (fun i => wsSp (22 + i))).asSep ⋆
      ((P384Region.word (spB + 60#32) 13 (fun i => wsSp (35 + i))).asSep ⋆
      (P384Region.word (spB + 112#32) 8 (fun i => wsSp (48 + i))).asSep))) := by
    change stackSep sp (20 + 36) wsSp = _
    rw [stackSep_split sp 20 36 wsSp (by omega), show BitVec.ofNat 32 (4 * 36) = 144#32 from rfl,
      frame36_split spB _ hSpBWrap]
    have h2 : (P384Region.word (spB + 8#32) 13 (fun i => wsSp (20 + (2 + i)))).asSep =
        (P384Region.word (spB + 8#32) 13 (fun i => wsSp (22 + i))).asSep :=
      wordRegion_congr (fun i _ => by congr 1; omega)
    have h3 : (P384Region.word (spB + 60#32) 13 (fun i => wsSp (20 + (15 + i)))).asSep =
        (P384Region.word (spB + 60#32) 13 (fun i => wsSp (35 + i))).asSep :=
      wordRegion_congr (fun i _ => by congr 1; omega)
    have h4 : (P384Region.word (spB + 112#32) 8 (fun i => wsSp (20 + (28 + i)))).asSep =
        (P384Region.word (spB + 112#32) 8 (fun i => wsSp (48 + i))).asSep :=
      wordRegion_congr (fun i _ => by congr 1; omega)
    rw [h2, h3, h4]
  rw [hSpSplit] at hMem
  let frPro : Mem 32 → Prop :=
    stackSep spB 20 wsSp ⋆ ((P384Region.word spB 2 (fun i => wsSp (20 + i))).asSep ⋆
    ((P384Region.word (spB + 8#32) 13 (fun i => wsSp (22 + i))).asSep ⋆
    ((P384Region.word (spB + 60#32) 13 (fun i => wsSp (35 + i))).asSep ⋆
    (fe12Sep pOut old ⋆ (fe12Sep pM m ⋆ (inSep ⋆ frame))))))
  have hMem0 : st0.data.dmem =⋆
      (P384Region.word (spB + 112#32) 8 (fun i => wsSp (48 + i))).asSep ⋆ frPro := by
    dsimp only [frPro]; fperm
  let m0 : P384Mem := { P384Mem.empty with r0 := .word (spB + 112#32) 8 (fun i => wsSp (48 + i)) }
  let cr0 := ((((((CryptoRegsV2.ofRegFile st0.data.regs).set .sp (.ptr 0 (spB + 112#32) 32#32)).set
    .ra (.val ra)).set .a0 (.val pOut)).set .a1 (.val pA)).set .a2 (.val pB)).set
    .a3 (.val pM) |>.set .a4 (.val m0inv)
  have hM0 : (⟨PC_MONT_MUL, cr0, m0⟩ : P384SymState).Matches frPro st0 :=
    ⟨hPc,
      p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set
        (p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set
          (p384RegsAgree_ofRegFile m0 st0.data.regs)
        .sp (.ptr 0 (spB + 112#32) 32#32) rfl (by rw [hSp]; exact hSvAdd32.symm))
        .ra (.val ra) trivial hRa) .a0 (.val pOut) trivial hA0) .a1 (.val pA) trivial hA1)
        .a2 (.val pB) trivial hA2) .a3 (.val pM) trivial hA3) .a4 (.val m0inv) trivial hA4,
      p384Mem1_matches (bv32_word_valid_of_off (off := 28) (n := 8) (m := 36) hSpBAl hSpBWrap
        (by decide)) hMem0⟩
  let spM112 : BitVec 32 := (spB + 112#32) + (-112#32 : BitVec 32)
  let spM104 : BitVec 32 := (spB + 112#32) + (-104#32 : BitVec 32)
  let c1Raw : P384Callee :=
    { c0 with
      sp := spM112, s2 := 0#32 + pOut, s3 := 0#32 + pM, s4 := 0#32 + m0inv,
      s5 := 0#32 + pB, s6 := 0#32 + pA }
  obtain ⟨regs1, wSv, st1a, hP1a, hPc1a, hAg1, hMem1a, hOut1⟩ :=
    p384Trace_mem1_checkpoint chk_mont_pro hM0
      (fun regs w => (w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, (regs.get .a0).eval,
        (regs.get .a1).eval, (regs.get .a2).eval, p384CalleeOfSym regs))
      (c0.s6, c0.s5, c0.s4, c0.s3, c0.s2, c0.s1, c0.s0, ra, spM104, 0#32 + 0#32, 0#32 + 52#32,
        c1Raw) rfl
  have hSv0 : wSv 0 = c0.s6 := congrArg Prod.fst hOut1
  have hSv1 : wSv 1 = c0.s5 := congrArg (fun x => x.2.1) hOut1
  have hSv2 : wSv 2 = c0.s4 := congrArg (fun x => x.2.2.1) hOut1
  have hSv3 : wSv 3 = c0.s3 := congrArg (fun x => x.2.2.2.1) hOut1
  have hSv4 : wSv 4 = c0.s2 := congrArg (fun x => x.2.2.2.2.1) hOut1
  have hSv5 : wSv 5 = c0.s1 := congrArg (fun x => x.2.2.2.2.2.1) hOut1
  have hSv6 : wSv 6 = c0.s0 := congrArg (fun x => x.2.2.2.2.2.2.1) hOut1
  have hSv7 : wSv 7 = ra := congrArg (fun x => x.2.2.2.2.2.2.2.1) hOut1
  have hA0_1a : (regs1.get .a0).eval = spB + 8#32 :=
    (congrArg (fun x => x.2.2.2.2.2.2.2.2.1) hOut1).trans hSvSub104
  have hA1_1a : (regs1.get .a1).eval = 0#32 := by
    simpa using congrArg (fun x => x.2.2.2.2.2.2.2.2.2.1) hOut1
  have hA2_1a : (regs1.get .a2).eval = 52#32 := by
    simpa using congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.1) hOut1
  have hCal1Eq : p384CalleeOfSym regs1 = c1Raw :=
    congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.2) hOut1
  obtain ⟨st1, hCallMs, hPc1, hRa1, hRegs1a, hDmem1a⟩ :=
    p384Step_call_at 0x60090c36#32 PC_MEMSET 0 0x442 hPc1a
  have hP1 := hP1a.trans hCallMs
  have hMem1' : st1.data.dmem =⋆
      (P384Region.byte (spB + 8#32) 52 (wordsToBytes (fun i => wsSp (22 + i)))).asSep ⋆
      (stackSep spB 20 wsSp ⋆ ((P384Region.word spB 2 (fun i => wsSp (20 + i))).asSep ⋆
      ((P384Region.word (spB + 60#32) 13 (fun i => wsSp (35 + i))).asSep ⋆
      ((P384Region.word (spB + 112#32) 8 wSv).asSep ⋆
      (fe12Sep pOut old ⋆ (fe12Sep pM m ⋆ (inSep ⋆ frame))))))) := by
    rw [hDmem1a]; dsimp only [frPro] at hMem1a
    rw [wordRegion_eq_byteRegion (spB + 8#32) 13] at hMem1a; fperm
  obtain ⟨nMs, st2, hMs, hPc2, _, _, hAbi2, hMem2⟩ :=
    memset_spec hPc1 hRa1 (by decide)
      ((hRegs1a .a0 (by decide)).trans ((hAg1 .a0).1.trans hA0_1a))
      ((hRegs1a .a1 (by decide)).trans ((hAg1 .a1).1.trans hA1_1a))
      ((hRegs1a .a2 (by decide)).trans ((hAg1 .a2).1.trans hA2_1a))
      (by decide) hTWrap hMem1'
  have hCal2 : p384CalleeOfRf st2.data.regs =
      { c0 with sp := spB, s2 := pOut, s3 := pM, s4 := m0inv, s5 := pB, s6 := pA } := by
    rw [p384CalleeOfRf_eq_of_abi hAbi2,
      p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hRegs1a),
      p384CalleeOfRf_eq_of_agree hAg1, hCal1Eq]
    dsimp only [c1Raw, spM112]; rw [hSvSub112]; simp
  have hZero13 : (P384Region.byte (spB + 8#32) 52
      (fun _ => UInt8.ofBitVec ((0#32 : BitVec 32).setWidth 8))).asSep =
      (P384Region.word (spB + 8#32) 13 (fun _ => 0#32)).asSep := by
    rw [wordRegion_eq_byteRegion]
    exact byteRegion_congr (fun _ _ => by simp [wordsToBytes])
  rw [hZero13] at hMem2
  -- Setup registers before outer loop (`0x6009_0c3e..0x6009_0c4e`)
  let m2 : P384Mem := { P384Mem.empty with r0 := .word pM 12 (fe12Words m) }
  let cr2 := ((CryptoRegsV2.ofRegFile st2.data.regs).set .s3 (.ptr 0 pM 0#32)).set .sp (.val spB)
  have hSp2 : st2.data.regs.get .sp = spB := congrArg P384Callee.sp hCal2
  have hS3_2 : st2.data.regs.get .s3 = pM := congrArg P384Callee.s3 hCal2
  let frSet : Mem 32 → Prop :=
    (P384Region.word (spB + 8#32) 13 (fun _ => 0#32)).asSep ⋆
    (stackSep spB 20 wsSp ⋆ ((P384Region.word spB 2 (fun i => wsSp (20 + i))).asSep ⋆
    ((P384Region.word (spB + 60#32) 13 (fun i => wsSp (35 + i))).asSep ⋆
    ((P384Region.word (spB + 112#32) 8 wSv).asSep ⋆ (fe12Sep pOut old ⋆ (inSep ⋆ frame))))))
  have hM2 : (⟨0x60090c3e#32, cr2, m2⟩ : P384SymState).Matches frSet st2 :=
    ⟨hPc2, p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_ofRegFile m2 st2.data.regs)
      .s3 (.ptr 0 pM 0#32) rfl (by rw [hS3_2]; simp [RVal.eval])) .sp (.val spB) trivial hSp2,
      p384Mem1_matches ⟨hMAl, hMWrap⟩ (by dsimp only [frSet]; fperm [fe12Sep] hMem2)⟩
  let c3Exp : P384Callee :=
    { p384CalleeOfRf st2.data.regs with sp := spB, s3 := pM + 0#32 }
  obtain ⟨cs3, st3, hP3, hM3, hOut3⟩ :=
    p384Trace_checkpoint chk_mont_setup hM2
      (fun cs => (cs.pc, cs.mem, (cs.regs.get .a4).eval, (cs.regs.get .t1).eval,
        (cs.regs.get .t0).eval, (cs.regs.get .a6).eval, (cs.regs.get .a7).eval,
        p384CalleeOfSym cs.regs))
      (0x60090c4e#32, m2, 0#32 + 0#32, 0#32 + 0#32, fe12Words m 0, pM + (0#32 + 4#32),
        spB + 12#32, c3Exp) rfl
  have hPc3 : st3.pc = p384Pc64 0x60090c4e#32 :=
    hM3.1.trans (congrArg p384Pc64 (congrArg Prod.fst hOut3))
  have hMem3Eq : cs3.mem = m2 := congrArg (fun x => x.2.1) hOut3
  have hCal3 : p384CalleeOfRf st3.data.regs =
      { c0 with sp := spB, s2 := pOut, s3 := pM, s4 := m0inv, s5 := pB, s6 := pA } := by
    have h : p384CalleeOfSym cs3.regs = c3Exp := congrArg (fun x => x.2.2.2.2.2.2.2) hOut3
    rw [p384CalleeOfRf_eq_of_agree hM3.2.1, h]; dsimp only [c3Exp]; rw [hCal2]; simp
  have hMem3' : st3.data.dmem =⋆ (P384Region.word (spB + 8#32) 13 (fun _ => 0#32)).asSep ⋆
      (fe12Sep pM m ⋆ (inSep ⋆ (stackSep spB 20 wsSp ⋆
      ((P384Region.word spB 2 (fun i => wsSp (20 + i))).asSep ⋆
      ((P384Region.word (spB + 60#32) 13 (fun i => wsSp (35 + i))).asSep ⋆
      ((P384Region.word (spB + 112#32) 8 wSv).asSep ⋆ (fe12Sep pOut old ⋆ frame))))))) := by
    have hM3M := hM3.2.2; rw [hMem3Eq] at hM3M
    have hU := p384Mem1_unmatch hM3M
    change st3.data.dmem =⋆ fe12Sep pM m ⋆ frSet at hU
    dsimp only [frSet] at hU; fperm
  -- Run the 12-iteration CIOS outer loop!
  obtain ⟨nLoop, st4, tW, hLoop, hPc4, hA4_4, hKeep4, hVal4, hMem4⟩ :=
    mont_mul_outer_loop_spec hPc3 hSpBAl hSpBWrap hAAl hAWrap hBAl hBWrap hMAl hMWrap
      hMInv hBLt hInA hInB
      (congrArg P384Callee.sp hCal3) (congrArg P384Callee.s3 hCal3)
      (congrArg P384Callee.s4 hCal3) (congrArg P384Callee.s5 hCal3)
      (congrArg P384Callee.s6 hCal3)
      ((hM3.2.1 .t0).1.trans (congrArg (fun x => x.2.2.2.2.1) hOut3))
      (by simpa using (hM3.2.1 .t1).1.trans (congrArg (fun x => x.2.2.2.1) hOut3))
      (by simpa using (hM3.2.1 .a4).1.trans (congrArg (fun x => x.2.2.1) hOut3))
      (by simpa using (hM3.2.1 .a6).1.trans (congrArg (fun x => x.2.2.2.2.2.1) hOut3))
      ((hM3.2.1 .a7).1.trans (congrArg (fun x => x.2.2.2.2.2.2.1) hOut3))
      hMem3'
  have hCal4Eq : st4.data.regs.get .sp = spB ∧ st4.data.regs.get .s2 = pOut ∧
      st4.data.regs.get .s3 = pM ∧ st4.data.regs.get .gp = c0.gp ∧
      st4.data.regs.get .tp = c0.tp ∧ st4.data.regs.get .s7 = c0.s7 ∧
      st4.data.regs.get .s8 = c0.s8 ∧ st4.data.regs.get .s9 = c0.s9 ∧
      st4.data.regs.get .s10 = c0.s10 ∧ st4.data.regs.get .s11 = c0.s11 := by
    refine ⟨(congrArg MontKeep.sp hKeep4).trans (congrArg P384Callee.sp hCal3),
      (congrArg MontKeep.s2 hKeep4).trans (congrArg P384Callee.s2 hCal3),
      (congrArg MontKeep.s3 hKeep4).trans (congrArg P384Callee.s3 hCal3),
      (congrArg MontKeep.gp hKeep4).trans (congrArg P384Callee.gp hCal3),
      (congrArg MontKeep.tp hKeep4).trans (congrArg P384Callee.tp hCal3),
      (congrArg MontKeep.s7 hKeep4).trans (congrArg P384Callee.s7 hCal3),
      (congrArg MontKeep.s8 hKeep4).trans (congrArg P384Callee.s8 hCal3),
      (congrArg MontKeep.s9 hKeep4).trans (congrArg P384Callee.s9 hCal3),
      (congrArg MontKeep.s10 hKeep4).trans (congrArg P384Callee.s10 hCal3),
      (congrArg MontKeep.s11 hKeep4).trans (congrArg P384Callee.s11 hCal3)⟩
  let keepCal (rf : RegFile 32) : Prop := MontKeepCal c0 spB pOut pM rf
  have hKeepAbi : ∀ {rf1 rf2 : RegFile 32}, P384AbiPreserved rf1 rf2 → keepCal rf1 → keepCal rf2 :=
    fun hA hK => montKeepCal_abi hA hK
  have hKeepOfCalEq : ∀ {rf1 rf2 : RegFile 32}, p384CalleeOfRf rf2 = p384CalleeOfRf rf1 →
      keepCal rf1 → keepCal rf2 := fun hE hK => hKeepAbi (p384AbiPreserved_of_calleeEq hE) hK
  let resFe := fe12OfNat (ciosMontMul (fe12Val a) (fe12Val b) (fe12Val m) m0inv.toNat)
  have hVal4Lt : limbsVal tW 13 < 2 * fe12Val m := by
    rw [hVal4]; exact (ciosLoop_inv hMInv hBLt 12).1
  have hResCios : ciosMontMul (fe12Val a) (fe12Val b) (fe12Val m) m0inv.toNat =
      (if fe12Val m ≤ limbsVal tW 13 then limbsVal tW 13 - fe12Val m else limbsVal tW 13) := by
    unfold ciosMontMul; rw [hVal4]
  -- Shared epilogue from `0x6009_0d16`: `memcpy(s2, a1, 48)` + restore `ra, s0..s6` + `ret`
  have hFinish := fun stC wsCC wTC wSC pSrc hPcC hKeepC hA1C hSrcWrap hSrcCase hMemC =>
    mont_mul_finish (st0 := st0) (stC := stC) (ra := ra) (sp := sp) (pOut := pOut) (pM := pM)
      (pSrc := pSrc) (old := old) (m := m) (resFe := resFe) (wsSp := wsSp) (wsCC := wsCC)
      (wTC := wTC) (wSC := wSC) (wSv := wSv) (inSep := inSep) (frame := frame)
      hSp hSpAl hSpGe hRaAl hOutWrap hSv0 hSv1 hSv2 hSv3 hSv4 hSv5 hSv6 hSv7
      hPcC hKeepC hA1C hSrcWrap hSrcCase hMemC
  -- Shared subtraction branch from `0x6009_0d06`
  have hSubBranch : ∀ (stS : MachineState 32),
      stS.pc = p384Pc64 0x60090d06#32 → keepCal stS.data.regs →
      (tW 12 ≠ 0#32 ∨ fe12Val m ≤ fe12Val (wordsToFe12 tW)) →
      (stS.data.dmem =⋆ (P384Region.word (spB + 8#32) 13 tW).asSep ⋆
        (fe12Sep pM m ⋆ (inSep ⋆ (stackSep spB 20 wsSp ⋆
        ((P384Region.word spB 2 (fun i => wsSp (20 + i))).asSep ⋆
        ((P384Region.word (spB + 60#32) 13 (fun i => wsSp (35 + i))).asSep ⋆
        ((P384Region.word (spB + 112#32) 8 wSv).asSep ⋆ (fe12Sep pOut old ⋆ frame)))))))) →
      ∃ nS stF wsSp', P384SafeSteps nS stS stF ∧
        stF.pc = p384Pc64 ra ∧ stF.data.regs.get .ra = ra ∧
        P384AbiPreserved st0.data.regs stF.data.regs ∧
        stF.data.dmem =⋆ stackSep sp 56 wsSp' ⋆
          (fe12Sep pOut resFe ⋆ (fe12Sep pM m ⋆ (inSep ⋆ frame))) := by
    intro stS hPcS hKeepS hCond hMemS
    obtain ⟨regs5, st5a, hP5a, hPc5a, hRegs5a, hOut5a, hDmem5a⟩ :=
      p384Trace_pure_checkpoint chk_mont_sub hPcS
        (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
        (stS.data.regs.X2 + 60#32, stS.data.regs.X2 + 8#32, 0#32 + stS.data.regs.X19,
          p384CalleeOfRf stS.data.regs) rfl
    obtain ⟨st5, hCallSub, hPc5, hRa5, hRegs5b, hDmem5b⟩ :=
      p384Step_call_at 0x60090d0c#32 PC_SUB_RAW 0 (-0x176) hPc5a
    have hKeep5 : keepCal st5.data.regs := by
      apply hKeepAbi (p384AbiPreserved_of_ne_ra hRegs5b)
      apply hKeepOfCalEq _ hKeepS
      have h : p384CalleeOfSym regs5 = p384CalleeOfRf stS.data.regs :=
        congrArg (fun x => x.2.2.2) hOut5a
      unfold p384CalleeOfSym at h; unfold p384CalleeOfRf
      rw [hRegs5a .sp, hRegs5a .gp, hRegs5a .tp, hRegs5a .s0, hRegs5a .s1, hRegs5a .s2,
          hRegs5a .s3, hRegs5a .s4, hRegs5a .s5, hRegs5a .s6, hRegs5a .s7, hRegs5a .s8,
          hRegs5a .s9, hRegs5a .s10, hRegs5a .s11]; exact h
    have hSpS : stS.data.regs.X2 = spB := hKeepS.1
    have hS3S : stS.data.regs.X19 = pM := hKeepS.2.2.1
    have hTSplit : (P384Region.word (spB + 8#32) 13 tW).asSep =
        fe12Sep (spB + 8#32) (wordsToFe12 tW) ⋆
        (P384Region.word (spB + 56#32) 1 (fun i => tW (12 + i))).asSep := by
      have h := wordRegion_split_add (spB + 8#32) 12 1 tW hTWrap
      change (P384Region.word (spB + 8#32) (12 + 1) tW).asSep = _
      rw [h, wordRegion_eq_fe12Sep, show spB + 8#32 + BitVec.ofNat 32 (4 * 12) = spB + 56#32 by
        rw [BitVec.add_assoc]; rfl]
    have hMem5' : st5.data.dmem =⋆ stackSep spB 20 wsSp ⋆
        ((P384Region.word (spB + 60#32) 13 (fun i => wsSp (35 + i))).asSep ⋆
        (fe12Sep (spB + 8#32) (wordsToFe12 tW) ⋆ (fe12Sep pM m ⋆
        ((P384Region.word (spB + 56#32) 1 (fun i => tW (12 + i))).asSep ⋆
        ((P384Region.word spB 2 (fun i => wsSp (20 + i))).asSep ⋆
        ((P384Region.word (spB + 112#32) 8 wSv).asSep ⋆
        (fe12Sep pOut old ⋆ (inSep ⋆ frame)))))))) := by
      rw [hDmem5b, hDmem5a]; rw [hTSplit] at hMemS; fperm
    obtain ⟨nSub, st6, wsC6, hSub, hPc6, _, hAbi6, hMem6⟩ :=
      sub_raw_spec hPc5 hRa5 (by decide) hKeep5.1 hSpBAl (by omega)
        (by simpa [hSpS] using ((hRegs5b .a0 (by decide)).trans
          ((hRegs5a .a0).trans (congrArg Prod.fst hOut5a))))
        (by simpa [hSpS] using ((hRegs5b .a1 (by decide)).trans
          ((hRegs5a .a1).trans (congrArg (fun x => x.2.1) hOut5a))))
        (by simpa [hS3S] using ((hRegs5b .a2 (by decide)).trans
          ((hRegs5a .a2).trans (congrArg (fun x => x.2.2.1) hOut5a))))
        hSAl hSWrap hTAl (by omega) hMAl hMWrap hMem5'
    have hKeep6 : keepCal st6.data.regs := hKeepAbi hAbi6 hKeep5
    obtain ⟨regs7, st7, hP7, hPc7, hRegs7, hOut7, hDmem7⟩ :=
      p384Trace_pure_checkpoint (tr := [(0x60090d14#32, 2, .ADDI .a1 .sp (.int64 60))])
        (by decide +kernel) hPc6
        (fun r => ((r.get .a1).eval, p384CalleeOfSym r))
        (st6.data.regs.X2 + 60#32, p384CalleeOfRf st6.data.regs) rfl
    have hKeep7 : keepCal st7.data.regs := by
      apply hKeepOfCalEq _ hKeep6
      have h : p384CalleeOfSym regs7 = p384CalleeOfRf st6.data.regs := congrArg Prod.snd hOut7
      unfold p384CalleeOfSym at h; unfold p384CalleeOfRf
      rw [hRegs7 .sp, hRegs7 .gp, hRegs7 .tp, hRegs7 .s0, hRegs7 .s1, hRegs7 .s2,
          hRegs7 .s3, hRegs7 .s4, hRegs7 .s5, hRegs7 .s6, hRegs7 .s7, hRegs7 .s8,
          hRegs7 .s9, hRegs7 .s10, hRegs7 .s11]; exact h
    have hA1_7 : st7.data.regs.get .a1 = spB + 60#32 := by
      have hsp6 : st6.data.regs.X2 = spB := hKeep6.1
      simpa [hsp6] using (hRegs7 .a1).trans (congrArg Prod.fst hOut7)
    have hSubEq : fe12OfNat (subRawSpec (fe12Val (wordsToFe12 tW)) (fe12Val m)).1 = resFe := by
      dsimp only [resFe]; rw [hResCios, (cios_final_sub (fe12Val_lt m) hVal4Lt).1 hCond]
    let borBv := BitVec.ofNat 32 (subRawSpec (fe12Val (wordsToFe12 tW)) (fe12Val m)).2
    let wS7 : Nat → BitVec 32 := fun i => if i < 12 then fe12Words resFe i else borBv
    have hWS7 := word13_of_fe12_word1 (spB + 60#32) resFe borBv hSWrap
    have hAdd108 : (spB + 60#32) + 48#32 = spB + 108#32 := by rw [BitVec.add_assoc]; rfl
    rw [hAdd108] at hWS7 hMem6; rw [hSubEq] at hMem6
    have hMem7 : st7.data.dmem =⋆ stackSep spB 20 wsC6 ⋆
        ((P384Region.word spB 2 (fun i => wsSp (20 + i))).asSep ⋆
        ((P384Region.word (spB + 8#32) 13 tW).asSep ⋆
        ((P384Region.word (spB + 60#32) 13 wS7).asSep ⋆
        ((P384Region.word (spB + 112#32) 8 wSv).asSep ⋆
        (fe12Sep pOut old ⋆ (fe12Sep pM m ⋆ (inSep ⋆ frame))))))) := by
      rw [hDmem7, hTSplit, ← hWS7]; fperm
    obtain ⟨nF, stF, wsSp', hF, hPcF, hRaF, hAbiF, hMemF⟩ :=
      hFinish st7 wsC6 tW wS7 (spB + 60#32) hPc7 hKeep7 hA1_7 (by omega)
        (Or.inr ⟨rfl, by have h12 : wS7 12 = borBv := rfl; simpa [h12] using hWS7.symm⟩) hMem7
    exact ⟨_, stF, wsSp', (((hP5a.trans hCallSub).trans hSub).trans hP7).trans hF,
      hPcF, hRaF, hAbiF, hMemF⟩
  -- Branch on `a4 = tW 12` at `0x6009_0cf6`
  have hBrHi := p384Step_bne_at 0x60090cf6#32 2 .a4 .x0 16 hPc4
  rw [hA4_4, RegFile.get_x0] at hBrHi
  by_cases hHi0 : tW 12 = 0#32
  · simp only [hHi0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hBrHi
    obtain ⟨regsG, stGa, hPGa, hPcGa, hRegsGa, hOutGa, hDmemGa⟩ :=
      p384Trace_pure_checkpoint chk_mont_ge
        (show (⟨st4.data, p384Pc64 0x60090cf8#32⟩ : MachineState 32).pc =
          p384Pc64 0x60090cf8#32 from rfl)
        (fun r => ((r.get .a0).eval, (r.get .a1).eval, p384CalleeOfSym r))
        (st4.data.regs.X2 + 8#32, 0#32 + st4.data.regs.X19, p384CalleeOfRf st4.data.regs) rfl
    obtain ⟨stG, hCallGe, hPcG, hRaG, hRegsGb, hDmemGb⟩ :=
      p384Step_call_at 0x60090cfc#32 PC_GE 0 (-0x52c) hPcGa
    have hKeepG : keepCal stG.data.regs := by
      apply hKeepAbi (p384AbiPreserved_of_ne_ra hRegsGb)
      apply hKeepOfCalEq _ hCal4Eq
      have h : p384CalleeOfSym regsG = p384CalleeOfRf st4.data.regs :=
        congrArg (fun x => x.2.2) hOutGa
      unfold p384CalleeOfSym at h; unfold p384CalleeOfRf
      rw [hRegsGa .sp, hRegsGa .gp, hRegsGa .tp, hRegsGa .s0, hRegsGa .s1, hRegsGa .s2,
          hRegsGa .s3, hRegsGa .s4, hRegsGa .s5, hRegsGa .s6, hRegsGa .s7, hRegsGa .s8,
          hRegsGa .s9, hRegsGa .s10, hRegsGa .s11]; exact h
    have hSp4 : st4.data.regs.X2 = spB := hCal4Eq.1
    have hS3_4 : st4.data.regs.X19 = pM := hCal4Eq.2.2.1
    have hTSplit : (P384Region.word (spB + 8#32) 13 tW).asSep =
        fe12Sep (spB + 8#32) (wordsToFe12 tW) ⋆
        (P384Region.word (spB + 56#32) 1 (fun i => tW (12 + i))).asSep := by
      have h := wordRegion_split_add (spB + 8#32) 12 1 tW hTWrap
      change (P384Region.word (spB + 8#32) (12 + 1) tW).asSep = _
      rw [h, wordRegion_eq_fe12Sep, show spB + 8#32 + BitVec.ofNat 32 (4 * 12) = spB + 56#32 by
        rw [BitVec.add_assoc]; rfl]
    have hMemG' : stG.data.dmem =⋆ fe12Sep (spB + 8#32) (wordsToFe12 tW) ⋆ (fe12Sep pM m ⋆
        ((P384Region.word (spB + 56#32) 1 (fun i => tW (12 + i))).asSep ⋆
        (inSep ⋆ (stackSep spB 20 wsSp ⋆ ((P384Region.word spB 2 (fun i => wsSp (20 + i))).asSep ⋆
        ((P384Region.word (spB + 60#32) 13 (fun i => wsSp (35 + i))).asSep ⋆
        ((P384Region.word (spB + 112#32) 8 wSv).asSep ⋆ (fe12Sep pOut old ⋆ frame)))))))) := by
      rw [hDmemGb, hDmemGa]; rw [hTSplit] at hMem4; fperm
    obtain ⟨nGe, stH, hGe, hPcH, _, hA0_H, hAbiH, hMemH⟩ :=
      ge_spec hPcG hRaG (by decide)
        (by simpa [hSp4] using ((hRegsGb .a0 (by decide)).trans
          ((hRegsGa .a0).trans (congrArg Prod.fst hOutGa))))
        (by simpa [hS3_4] using ((hRegsGb .a1 (by decide)).trans
          ((hRegsGa .a1).trans (congrArg (fun x => x.2.1) hOutGa))))
        hTAl (by omega) hMAl hMWrap hMemG'
    have hKeepH : keepCal stH.data.regs := hKeepAbi hAbiH hKeepG
    have hMemH' : stH.data.dmem =⋆ (P384Region.word (spB + 8#32) 13 tW).asSep ⋆
        (fe12Sep pM m ⋆ (inSep ⋆ (stackSep spB 20 wsSp ⋆
        ((P384Region.word spB 2 (fun i => wsSp (20 + i))).asSep ⋆
        ((P384Region.word (spB + 60#32) 13 (fun i => wsSp (35 + i))).asSep ⋆
        ((P384Region.word (spB + 112#32) 8 wSv).asSep ⋆ (fe12Sep pOut old ⋆ frame))))))) := by
      rw [hTSplit]; fperm
    have hBrGe := p384Step_beq_at 0x60090d04#32 2 .a0 .x0 52 hPcH
    rw [hA0_H, RegFile.get_x0] at hBrGe
    by_cases hGeM : fe12Val m ≤ fe12Val (wordsToFe12 tW)
    · simp only [hGeM, ↓reduceIte, show (1#32 == 0#32) = false by decide] at hBrGe
      obtain ⟨nS, stF, wsSp', hS, hPcF, hRaF, hAbiF, hMemF⟩ :=
        hSubBranch ⟨stH.data, p384Pc64 0x60090d06#32⟩ rfl hKeepH (Or.inr hGeM) hMemH'
      exact ⟨_, stF, wsSp',
        ((((((((hP1.trans hMs).trans hP3).trans hLoop).trans hBrHi).trans hPGa).trans hCallGe).trans
          hGe).trans hBrGe).trans hS, hPcF, hRaF, hAbiF, hMemF⟩
    · simp only [hGeM, ↓reduceIte, beq_self_eq_true] at hBrGe
      obtain ⟨regsK, stKa, hPKa, hPcKa, hRegsKa, hOutKa, hDmemKa⟩ :=
        p384Trace_pure_checkpoint (tr := [(0x60090d38#32, 2, .ADDI .a1 .sp (.int64 8))])
          (by decide +kernel)
          (show (⟨stH.data, p384Pc64 0x60090d38#32⟩ : MachineState 32).pc =
            p384Pc64 0x60090d38#32 from rfl)
          (fun r => ((r.get .a1).eval, p384CalleeOfSym r))
          (stH.data.regs.X2 + 8#32, p384CalleeOfRf stH.data.regs) rfl
      obtain ⟨stK, hJmp, hPcK, hRegsKb, hDmemKb⟩ :=
        p384Step_j_at 0x60090d3a#32 0x60090d16#32 2 (-36) hPcKa
      have hKeepK : keepCal stK.data.regs := by
        rw [hRegsKb]; apply hKeepOfCalEq _ hKeepH
        have h : p384CalleeOfSym regsK = p384CalleeOfRf stH.data.regs := congrArg Prod.snd hOutKa
        unfold p384CalleeOfSym at h; unfold p384CalleeOfRf
        rw [hRegsKa .sp, hRegsKa .gp, hRegsKa .tp, hRegsKa .s0, hRegsKa .s1, hRegsKa .s2,
            hRegsKa .s3, hRegsKa .s4, hRegsKa .s5, hRegsKa .s6, hRegsKa .s7, hRegsKa .s8,
            hRegsKa .s9, hRegsKa .s10, hRegsKa .s11]; exact h
      have hA1_K : stK.data.regs.get .a1 = spB + 8#32 := by
        have hspH : stH.data.regs.X2 = spB := hKeepH.1
        rw [hRegsKb]; simpa [hspH] using (hRegsKa .a1).trans (congrArg Prod.fst hOutKa)
      have hNoSubEq : wordsToFe12 tW = resFe := by
        apply fe12Val_injective
        dsimp only [resFe]; rw [hResCios,
          ← (cios_final_sub (fe12Val_lt m) hVal4Lt).2 ⟨hHi0, by omega⟩,
          fe12Val_fe12OfNat_of_lt (fe12Val_lt _)]
      have hTSplit' : (P384Region.word (spB + 8#32) 13 tW).asSep =
          fe12Sep (spB + 8#32) resFe ⋆
          (P384Region.word (spB + 56#32) 1 (fun _ => tW 12)).asSep := by
        rw [hTSplit, hNoSubEq]
        exact congrArg (fe12Sep (spB + 8#32) resFe ⋆ ·)
          (wordRegion_congr (fun i hi => by
            have hi0 : i = 0 := by omega
            subst hi0
            rfl))
      have hMemK : stK.data.dmem =⋆ stackSep spB 20 wsSp ⋆
          ((P384Region.word spB 2 (fun i => wsSp (20 + i))).asSep ⋆
          ((P384Region.word (spB + 8#32) 13 tW).asSep ⋆
          ((P384Region.word (spB + 60#32) 13 (fun i => wsSp (35 + i))).asSep ⋆
          ((P384Region.word (spB + 112#32) 8 wSv).asSep ⋆
          (fe12Sep pOut old ⋆ (fe12Sep pM m ⋆ (inSep ⋆ frame))))))) := by
        rw [hDmemKb, hDmemKa]; fperm
      obtain ⟨nF, stF, wsSp', hF, hPcF, hRaF, hAbiF, hMemF⟩ :=
        hFinish stK wsSp tW (fun i => wsSp (35 + i)) (spB + 8#32) hPcK hKeepK hA1_K (by omega)
          (Or.inl ⟨rfl, hTSplit'⟩) hMemK
      exact ⟨_, stF, wsSp',
        ((((((((((hP1.trans hMs).trans hP3).trans hLoop).trans hBrHi).trans hPGa).trans
          hCallGe).trans
          hGe).trans hBrGe).trans hPKa).trans hJmp).trans hF, hPcF, hRaF, hAbiF, hMemF⟩
  · have hNe : (tW 12 != 0#32) = true := bne_iff_ne.mpr hHi0
    rw [hNe] at hBrHi; dsimp only [↓reduceIte] at hBrHi
    obtain ⟨nS, stF, wsSp', hS, hPcF, hRaF, hAbiF, hMemF⟩ :=
      hSubBranch ⟨st4.data, p384Pc64 0x60090d06#32⟩ rfl hCal4Eq (Or.inl hHi0) hMem4
    exact ⟨_, stF, wsSp',
      ((((hP1.trans hMs).trans hP3).trans hLoop).trans hBrHi).trans hS, hPcF, hRaF, hAbiF, hMemF⟩

/-- Exact RV32IMAC lifting of `mont_mul(out, a, b, m, m0inv)` (`0x6009_0c12`, 224 B stack)
for disjoint `a` and `b`. -/
theorem mont_mul_spec {st0 : MachineState 32} {ra sp pOut pA pB pM m0inv : BitVec 32}
    {old a b m : Fe12} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_MONT_MUL)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 224 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pOut) (hA1 : st0.data.regs.get .a1 = pA)
    (hA2 : st0.data.regs.get .a2 = pB) (hA3 : st0.data.regs.get .a3 = pM)
    (hA4 : st0.data.regs.get .a4 = m0inv)
    (hOutWrap : pOut.toNat + 48 ≤ 2 ^ 32)
    (hAAl : pA.toNat % 4 = 0) (hAWrap : pA.toNat + 48 ≤ 2 ^ 32)
    (hBAl : pB.toNat % 4 = 0) (hBWrap : pB.toNat + 48 ≤ 2 ^ 32)
    (hMAl : pM.toNat % 4 = 0) (hMWrap : pM.toNat + 48 ≤ 2 ^ 32)
    (hMInv : (fe12Val m * m0inv.toNat + 1) % 2 ^ 32 = 0)
    (hBLt : fe12Val b < fe12Val m)
    (hMem : st0.data.dmem =⋆ stackSep sp 56 wsSp ⋆
      (fe12Sep pOut old ⋆ (fe12Sep pM m ⋆ (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ frame))))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp 56 wsSp' ⋆
        (fe12Sep pOut (fe12OfNat (ciosMontMul (fe12Val a) (fe12Val b) (fe12Val m) m0inv.toNat)) ⋆
        (fe12Sep pM m ⋆ (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ frame)))) := by
  obtain ⟨steps, st1, wsSp', hSt, hPc1, hRa1, hAbi1, hMem1⟩ :=
    mont_mul_gen (inSep := fe12Sep pA a ⋆ fe12Sep pB b) hPc hRa hRaAl hSp hSpAl hSpGe
      hA0 hA1 hA2 hA3 hA4 hOutWrap hAAl hAWrap hBAl hBWrap hMAl hMWrap hMInv hBLt
      ⟨fe12Sep pB b, rfl⟩ ⟨fe12Sep pA a, Std.ExtHashMap.sep_comm _ _⟩ (by fperm)
  exact ⟨steps, st1, wsSp', hSt, hPc1, hRa1, hAbi1, by fperm⟩

/-- Exact RV32IMAC lifting of `mont_mul(out, a, a, m, m0inv)` (`0x6009_0c12`, 224 B stack)
for aliased inputs (`fe_sqr` and `mont_pow` squaring step). -/
theorem mont_mul_self_spec {st0 : MachineState 32} {ra sp pOut pA pM m0inv : BitVec 32}
    {old a m : Fe12} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_MONT_MUL)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 224 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pOut) (hA1 : st0.data.regs.get .a1 = pA)
    (hA2 : st0.data.regs.get .a2 = pA) (hA3 : st0.data.regs.get .a3 = pM)
    (hA4 : st0.data.regs.get .a4 = m0inv)
    (hOutWrap : pOut.toNat + 48 ≤ 2 ^ 32)
    (hAAl : pA.toNat % 4 = 0) (hAWrap : pA.toNat + 48 ≤ 2 ^ 32)
    (hMAl : pM.toNat % 4 = 0) (hMWrap : pM.toNat + 48 ≤ 2 ^ 32)
    (hMInv : (fe12Val m * m0inv.toNat + 1) % 2 ^ 32 = 0)
    (hALt : fe12Val a < fe12Val m)
    (hMem : st0.data.dmem =⋆ stackSep sp 56 wsSp ⋆
      (fe12Sep pOut old ⋆ (fe12Sep pM m ⋆ (fe12Sep pA a ⋆ frame)))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp 56 wsSp' ⋆
        (fe12Sep pOut (fe12OfNat (ciosMontMul (fe12Val a) (fe12Val a) (fe12Val m) m0inv.toNat)) ⋆
        (fe12Sep pM m ⋆ (fe12Sep pA a ⋆ frame))) :=
  mont_mul_gen (inSep := fe12Sep pA a) hPc hRa hRaAl hSp hSpAl hSpGe
    hA0 hA1 hA2 hA3 hA4 hOutWrap hAAl hAWrap hAAl hAWrap hMAl hMWrap hMInv hALt
    ⟨Std.ExtHashMap.emp, (Std.ExtHashMap.sep_emp _).symm⟩
    ⟨Std.ExtHashMap.emp, (Std.ExtHashMap.sep_emp _).symm⟩ hMem

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

