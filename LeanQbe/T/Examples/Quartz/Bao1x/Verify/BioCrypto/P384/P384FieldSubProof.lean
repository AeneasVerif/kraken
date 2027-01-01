/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384FieldProof
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# RV32IMAC Lifting Proofs for `fe_sub` & `reduce_mod_n` (`P384FieldSubProof`)

Exact machine-code lifting directly over `P384SafeSteps`:
1. `fe_sub_spec` (`0x6009_0896`, 192 B stack = 48 words)
2. `reduce_mod_n_spec` (`0x6009_0014`, 144 B stack = 36 words)
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.FiatCrypto.P384Ecc

@[expose] public section

/-! ## 3. `fe_sub` (`0x6009_0896`, 192 B stack = 48 words) -/

private noncomputable abbrev trFeSubPro : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090896#32, 2, .ADDI .sp .sp (.int64 (-112))),
    (0x60090898#32, 2, .SW .ra ⟨.sp, .int64 108⟩),
    (0x6009089a#32, 2, .SW .s0 ⟨.sp, .int64 104⟩),
    (0x6009089c#32, 2, .ADD .s0 .x0 .a0),
    (0x6009089e#32, 2, .ADD .a0 .x0 .sp) ]

private noncomputable abbrev trFeSubAdd : List (BitVec 32 × Nat × Operation) :=
  [ (0x600908ac#32, 4, .LUI .a2 (.int64 0x60091)),
    (0x600908b0#32, 4, .ADDI .a2 .a2 (.int64 0x154)),
    (0x600908b4#32, 2, .ADDI .a0 .sp (.int64 52)),
    (0x600908b6#32, 2, .ADD .a1 .x0 .sp) ]

private noncomputable abbrev trFeSubCopy : List (BitVec 32 × Nat × Operation) :=
  [ (0x600908c6#32, 4, .ADDI .a2 .x0 (.int64 48)),
    (0x600908ca#32, 2, .ADD .a0 .x0 .s0) ]

private noncomputable abbrev trFeSubEpi : List (BitVec 32 × Nat × Operation) :=
  [ (0x600908d4#32, 2, .LW .ra ⟨.sp, .int64 108⟩),
    (0x600908d6#32, 2, .LW .s0 ⟨.sp, .int64 104⟩),
    (0x600908d8#32, 2, .ADDI .sp .sp (.int64 112)) ]

private theorem chk_feSub_pro : p384CheckTrace trFeSubPro := by decide +kernel
private theorem chk_feSub_add : p384CheckTrace trFeSubAdd := by decide +kernel
private theorem chk_feSub_copy : p384CheckTrace trFeSubCopy := by decide +kernel
private theorem chk_feSub_epi : p384CheckTrace trFeSubEpi := by decide +kernel

private theorem callee_eq_sym {r1 r2 : RegFile 32} {sr : CryptoRegsV2} {c : P384Callee}
    (hAbi : P384AbiPreserved r1 r2) (hR : ∀ reg, r1.get reg = (sr.get reg).eval)
    (hOut : p384CalleeOfSym sr = c) : p384CalleeOfRf r2 = c := by
  rw [p384CalleeOfRf_eq_of_abi hAbi]
  unfold p384CalleeOfRf
  rw [hR .sp, hR .gp, hR .tp, hR .s0, hR .s1, hR .s2, hR .s3, hR .s4, hR .s5,
      hR .s6, hR .s7, hR .s8, hR .s9, hR .s10, hR .s11]
  exact hOut

/-- Exact RV32IMAC lifting of `fe_sub(out, a, b)` (`0x6009_0896`, 192 B stack = 48 words). -/
theorem fe_sub_p_spec {st0 : MachineState 32} {ra sp pOut pA pB : BitVec 32}
    {old a b : Fe12} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_FE_SUB)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 192 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pOut) (hA1 : st0.data.regs.get .a1 =
      pA) (hA2 : st0.data.regs.get .a2 = pB)
    (hOutWrap : pOut.toNat + 48 ≤ 2 ^ 32)
    (hAAl : pA.toNat % 4 = 0) (hAWrap : pA.toNat + 48 ≤ 2 ^ 32)
    (hBAl : pB.toNat % 4 = 0) (hBWrap : pB.toNat + 48 ≤ 2 ^ 32)
    (hALt : fe12Val a < p384) (hBLt : fe12Val b < p384)
    (hMem : st0.data.dmem =⋆ stackSep sp 48 wsSp ⋆
      (fe12Sep pOut old ⋆ (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ (fe12Sep RO_P P_FE ⋆ frame))))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧ st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp 48 wsSp' ⋆
        (fe12Sep pOut (fe12OfNat (fpSub (fe12Val a) (fe12Val b))) ⋆
        (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ (fe12Sep RO_P P_FE ⋆ frame)))) := by
  let spB : BitVec 32 := sp - 112#32
  have hSpB : spB + 112#32 = sp := BitVec.sub_add_cancel sp 112#32
  have hSpBToNat : spB.toNat = sp.toNat - 112 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 112 ≤ 2 ^ 32 := by
    have := sp.isLt
    omega
  have hB2Al : (spB + 52#32).toNat % 4 = 0 := bv32_add_align4 hSpBAl (by decide) (by omega)
  have hB2Wrap : (spB + 52#32).toNat + 52 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]
    omega
  have hSvAdd8 : (spB + 104#32) + 8#32 = sp := by rw [BitVec.add_assoc,
      show (104#32 : BitVec 32) + 8#32 = 112#32 from rfl, hSpB]
  have hSvSub104 : (spB + 104#32) + (-104#32 : BitVec 32) = spB := by
    rw [BitVec.add_assoc]
    simp
  let c0 := p384CalleeOfRf st0.data.regs
  have hSpSplit : stackSep sp 48 wsSp =
      stackSep spB 20 wsSp ⋆ ((P384Region.word spB 13 (fun i => wsSp (20 + i))).asSep ⋆
      ((P384Region.word (spB + 52#32) 13 (fun i => wsSp (33 + i))).asSep ⋆
      (P384Region.word (spB + 104#32) 2 (fun i => wsSp (46 + i))).asSep)) := by
    change stackSep sp (20 + 28) wsSp = _
    rw [stackSep_split sp 20 28 wsSp (by omega), show BitVec.ofNat 32 (4 * 28) = 112#32 from rfl,
      frame28_split spB _ hSpBWrap,
      wordRegion_congr (base := spB + 52#32) (n := 13) (ws2 := fun i => wsSp (33 + i)) (fun i _ =>
        by
            congr 1
            omega),
      wordRegion_congr (base := spB + 104#32) (n := 2) (ws2 := fun i => wsSp (46 + i)) (fun i _ =>
        by
            congr 1
            omega)]
  rw [hSpSplit] at hMem
  let inF : Mem 32 → Prop := fe12Sep pA a ⋆ (fe12Sep pB b ⋆ (fe12Sep RO_P P_FE ⋆ frame))
  let frPro : Mem 32 → Prop :=
    stackSep spB 20 wsSp ⋆ ((P384Region.word spB 13 (fun i => wsSp (20 + i))).asSep ⋆
    ((P384Region.word (spB + 52#32) 13 (fun i => wsSp (33 + i))).asSep ⋆ (fe12Sep pOut old ⋆ inF)))
  let m0 : P384Mem := { P384Mem.empty with r0 := .word (spB + 104#32) 2 (fun i => wsSp (46 + i)) }
  let cr0 := ((((CryptoRegsV2.ofRegFile st0.data.regs).set .sp (.ptr 0 (spB + 104#32) 8#32)).set
    .ra (.val ra)).set .a0 (.val pOut)).set .a1 (.val pA) |>.set .a2 (.val pB)
  have hM0 : (⟨PC_FE_SUB, cr0, m0⟩ : P384SymState).Matches frPro st0 :=
    ⟨hPc, p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set
        (p384RegsAgree_eq_set (p384RegsAgree_ofRegFile m0 st0.data.regs)
        .sp (.ptr 0 (spB + 104#32) 8#32) rfl (by
            rw [hSp]
            exact hSvAdd8.symm))
        .ra (.val ra) trivial hRa) .a0 (.val pOut) trivial hA0)
        .a1 (.val pA) trivial hA1) .a2 (.val pB) trivial hA2,
      p384Mem1_matches (bv32_word_valid_of_off (off := 26) (n := 2) (m :=
        28) hSpBAl hSpBWrap (by decide))
        (by
          dsimp only [frPro, inF]
          fperm)⟩
  let spM104 : BitVec 32 := (spB + 104#32) + (-104#32 : BitVec 32)
  let c1Raw : P384Callee := { c0 with sp := spM104, s0 := 0#32 + pOut }
  obtain ⟨regs1, wSv, st1a, hP1a, hPc1a, hAg1, hMem1a, hOut1⟩ :=
    p384Trace_mem1_checkpoint chk_feSub_pro hM0
      (fun regs w => (w 0, w 1, (regs.get .a0).eval, (regs.get .a1).eval, (regs.get .a2).eval,
        p384CalleeOfSym regs))
      (c0.s0, ra, (spB + 104#32) + ((-104#32 : BitVec 32) + 0#32), pA, pB, c1Raw) rfl
  have hWSv0 : wSv 0 = c0.s0 := congrArg Prod.fst hOut1
  have hWSv1 : wSv 1 = ra := congrArg (fun x => x.2.1) hOut1
  have hA0_1a : (regs1.get .a0).eval = spB := by
    have h := congrArg (fun x => x.2.2.1) hOut1
    rw [BitVec.add_zero, hSvSub104] at h
    exact h
  obtain ⟨st1, hCallSub, hPc1, hRa1, hRegs1a,
      hDmem1a⟩ := p384Step_call_at 0x600908a0#32 PC_SUB_RAW 0 0x2f6 hPc1a
  have hP1 := hP1a.trans hCallSub
  have hCal1 : p384CalleeOfRf st1.data.regs = { c0 with sp := spB, s0 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hRegs1a),
      p384CalleeOfRf_eq_of_agree hAg1,
      show p384CalleeOfSym regs1 = c1Raw from congrArg (fun x => x.2.2.2.2.2) hOut1]
    dsimp only [c1Raw, spM104]
    rw [hSvSub104]
    simp
  obtain ⟨_, st2, wsC2, hSub, hPc2, _, hAbi2, hMem2⟩ :=
    sub_raw_spec hPc1 hRa1 (by decide) (show st1.data.regs.get .sp = spB from
      congrArg P384Callee.sp hCal1)
      hSpBAl (by omega)
      ((hRegs1a .a0 (by decide)).trans ((hAg1 .a0).1.trans hA0_1a))
      ((hRegs1a .a1 (by decide)).trans ((hAg1 .a1).1.trans (congrArg (fun x => x.2.2.2.1) hOut1)))
      ((hRegs1a .a2 (by decide)).trans ((hAg1 .a2).1.trans (congrArg (fun x => x.2.2.2.2.1) hOut1)))
      hSpBAl (by omega) hAAl hAWrap hBAl hBWrap (by
          rw [hDmem1a]
          dsimp only [frPro, inF] at hMem1a
          fperm)
  have hCal2 := (p384CalleeOfRf_eq_of_abi hAbi2).trans hCal1
  let diffFe := fe12OfNat (subRawSpec (fe12Val a) (fe12Val b)).1
  let borBv : BitVec 32 := BitVec.ofNat 32 (subRawSpec (fe12Val a) (fe12Val b)).2
  let frBor : Mem 32 → Prop :=
    stackSep spB 20 wsC2 ⋆ (fe12Sep spB diffFe ⋆
      ((P384Region.word (spB + 52#32) 13 (fun i => wsSp (33 + i))).asSep ⋆
    ((P384Region.word (spB + 104#32) 2 wSv).asSep ⋆ (fe12Sep pOut old ⋆ inF))))
  let m2 : P384Mem := { P384Mem.empty with r0 := .word (spB + 48#32) 1 (fun _ => borBv) }
  have hSpPtr48 : (spB + 48#32) + (-48#32 : BitVec 32) = spB := by
    rw [BitVec.add_assoc]
    simp
  let cr2 := (CryptoRegsV2.ofRegFile st2.data.regs).set .sp (.ptr 0 (spB + 48#32) (-48#32))
  have hSp2 : st2.data.regs.get .sp = spB := congrArg P384Callee.sp hCal2
  have hM2 : (⟨0x600908a8#32, cr2, m2⟩ : P384SymState).Matches frBor st2 :=
    ⟨hPc2, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile m2 st2.data.regs)
      .sp (.ptr 0 (spB + 48#32) (-48#32)) rfl (by
          rw [hSp2]
          exact hSpPtr48.symm),
      p384Mem1_matches (bv32_word_valid_of_off (off := 12) (n := 1) (m :=
        28) hSpBAl hSpBWrap (by decide))
        (by
          dsimp only [frBor, inF, diffFe, borBv]
          fperm)⟩
  have hLwBor : p384SymStep ⟨0x600908a8#32, cr2, m2⟩ = some ⟨0x600908aa#32,
      cr2.set .a0 (.val borBv), m2⟩ := by
    rw [p384SymStep_at 0x600908a8#32 2 (.LW .a0 ⟨.sp, .int64 48⟩)]
    simp [cr2, m2, p384SymOp, p384SymAlu, p384SymMem, CryptoRegsV2.get_set, P384Mem.get]
  obtain ⟨st3, hP3, hM3⟩ := p384SymStep_sound hM2 hLwBor
  have hA0_3 : st3.data.regs.get .a0 = borBv := by simpa [CryptoRegsV2.get_set,
      RVal.eval] using (hM3.2.1 .a0).1
  have hCal3 : p384CalleeOfRf st3.data.regs = { c0 with sp := spB, s0 := pOut } := by
    rw [← hCal2, p384CalleeOfRf_eq_of_agree hM3.2.1]
    simp [p384CalleeOfSym, p384CalleeOfRf, cr2, CryptoRegsV2.get_set, p384Get_ofRegFile, RVal.eval,
      hSp2]
    exact hSpPtr48
  have hMem3 := p384Mem1_unmatch hM3.2.2
  have hFinish : ∀ (stC : MachineState 32) (wsCC w1C w2C : Nat →
      BitVec 32) (resFe : Fe12) (pSrc : BitVec 32),
      stC.pc = p384Pc64 0x600908c6#32 → p384CalleeOfRf stC.data.regs =
          { c0 with
            sp := spB,
            s0 := pOut } →
      stC.data.regs.get .a1 = pSrc → pSrc.toNat + 48 ≤ 2 ^ 32 →
      ((pSrc = spB ∧ (P384Region.word spB 13 w1C).asSep =
          fe12Sep spB resFe ⋆ (P384Region.word (spB + 48#32) 1 (fun _ => w1C 12)).asSep) ∨
       (pSrc = spB + 52#32 ∧ (P384Region.word (spB + 52#32) 13 w2C).asSep =
          fe12Sep (spB + 52#32) resFe ⋆ (P384Region.word (spB + 100#32) 1 (fun _ =>
            w2C 12)).asSep)) →
      (stC.data.dmem =⋆ stackSep spB 20 wsCC ⋆ ((P384Region.word spB 13 w1C).asSep ⋆
        ((P384Region.word (spB + 52#32) 13 w2C).asSep ⋆
          ((P384Region.word (spB + 104#32) 2 wSv).asSep ⋆
        (fe12Sep pOut old ⋆ inF))))) →
      ∃ nF stF wsSp', P384SafeSteps nF stC stF ∧ stF.pc = p384Pc64 ra ∧ stF.data.regs.get .ra = ra ∧
        P384AbiPreserved st0.data.regs stF.data.regs ∧
        stF.data.dmem =⋆ stackSep sp 48 wsSp' ⋆ (fe12Sep pOut resFe ⋆ inF) := by
    intro stC wsCC w1C w2C resFe pSrc hPcC hCalC hA1C hSrcWrap hSrcCase hMemC
    obtain ⟨_, stDa, hPDa, hPcDa, hRegsDa, hOutDa, hDmemDa⟩ :=
      p384Trace_pure_checkpoint chk_feSub_copy hPcC
        (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
        (0#32 + stC.data.regs.X8, stC.data.regs.X11, 0#32 + 48#32, p384CalleeOfRf stC.data.regs) rfl
    obtain ⟨stD, hCallCp, hPcD, hRaD, hRegsDb,
        hDmemDb⟩ := p384Step_call_at 0x600908cc#32 PC_MEMCPY 0 0x796 hPcDa
    have hCalD := (callee_eq_sym (p384AbiPreserved_of_ne_ra hRegsDb) hRegsDa (congrArg (fun x =>
        x.2.2.2) hOutDa)).trans hCalC
    have hA0_D : stD.data.regs.get .a0 = pOut := by
      simpa [show stC.data.regs.X8 = pOut from congrArg P384Callee.s0 hCalC] using
        (hRegsDb .a0 (by decide)).trans ((hRegsDa .a0).trans (congrArg Prod.fst hOutDa))
    have hA1_D : stD.data.regs.get .a1 = pSrc := by
      simpa [show stC.data.regs.X11 = pSrc from hA1C] using
        (hRegsDb .a1 (by decide)).trans ((hRegsDa .a1).trans (congrArg (fun x => x.2.1) hOutDa))
    have hA2_D : stD.data.regs.get .a2 = 48#32 := by
      simpa using (hRegsDb .a2 (by decide)).trans ((hRegsDa .a2).trans (congrArg (fun x =>
        x.2.2.1) hOutDa))
    have hCpDone : ∃ nCp stE, P384SafeSteps nCp stD stE ∧ stE.pc = p384Pc64 0x600908d4#32 ∧
        P384AbiPreserved stD.data.regs stE.data.regs ∧
        stE.data.dmem =⋆ stackSep spB 20 wsCC ⋆ ((P384Region.word spB 13 w1C).asSep ⋆
          ((P384Region.word (spB + 52#32) 13 w2C).asSep ⋆
            ((P384Region.word (spB + 104#32) 2 wSv).asSep ⋆
          (fe12Sep pOut resFe ⋆ inF)))) := by
      rcases hSrcCase with ⟨rfl, hSp1⟩ | ⟨rfl, hSp2⟩
      · obtain ⟨nCp, stE, hCp, hPcE, _, _, hAbiE, hMemE⟩ :=
          memcpy_fe12_spec (xDst := old) (xSrc := resFe)
            (frame := stackSep spB 20 wsCC ⋆
              ((P384Region.word (spB + 48#32) 1 (fun _ => w1C 12)).asSep ⋆
              ((P384Region.word (spB + 52#32) 13 w2C).asSep ⋆
                ((P384Region.word (spB + 104#32) 2 wSv).asSep ⋆ inF))))
            hPcD hRaD (by decide) hA0_D hA1_D hA2_D hOutWrap hSrcWrap
            (by
              rw [hDmemDb, hDmemDa]
              rw [hSp1] at hMemC
              fperm)
        refine ⟨nCp, stE, hCp, hPcE, hAbiE, ?_⟩
        rw [hSp1]
        fperm
      · obtain ⟨nCp, stE, hCp, hPcE, _, _, hAbiE, hMemE⟩ :=
          memcpy_fe12_spec (xDst := old) (xSrc := resFe)
            (frame := stackSep spB 20 wsCC ⋆ ((P384Region.word spB 13 w1C).asSep ⋆
              ((P384Region.word (spB + 100#32) 1 (fun _ => w2C 12)).asSep ⋆
              ((P384Region.word (spB + 104#32) 2 wSv).asSep ⋆ inF))))
            hPcD hRaD (by decide) hA0_D hA1_D hA2_D hOutWrap hSrcWrap
            (by
              rw [hDmemDb, hDmemDa]
              rw [hSp2] at hMemC
              fperm)
        refine ⟨nCp, stE, hCp, hPcE, hAbiE, ?_⟩
        rw [hSp2]
        fperm
    obtain ⟨_, stE, hCp, hPcE, hAbiE, hMemE⟩ := hCpDone
    have hCalE := (p384CalleeOfRf_eq_of_abi hAbiE).trans hCalD
    let frEpi : Mem 32 → Prop :=
      stackSep spB 20 wsCC ⋆ ((P384Region.word spB 13 w1C).asSep ⋆
      ((P384Region.word (spB + 52#32) 13 w2C).asSep ⋆ (fe12Sep pOut resFe ⋆ inF)))
    let mE : P384Mem := { P384Mem.empty with r0 := .word (spB + 104#32) 2 wSv }
    let crE := (CryptoRegsV2.ofRegFile stE.data.regs).set .sp (.ptr 0 (spB + 104#32) (-104#32))
    have hME : (⟨0x600908d4#32, crE, mE⟩ : P384SymState).Matches frEpi stE :=
      ⟨hPcE, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile mE stE.data.regs)
        .sp (.ptr 0 (spB + 104#32) (-104#32)) rfl
        (by
          rw [show stE.data.regs.get .sp = spB from congrArg P384Callee.sp hCalE]
          exact hSvSub104.symm),
        p384Mem1_matches (bv32_word_valid_of_off (off := 26) (n := 2) (m :=
          28) hSpBAl hSpBWrap (by decide))
          (by
            dsimp only [frEpi]
            fperm)⟩
    obtain ⟨_, wSvF, stF, hPF, hPcF, hAgF, hMemF, hOutF⟩ :=
      p384Trace_mem1_checkpoint chk_feSub_epi hME (fun regs _ => ((regs.get .ra).eval,
        p384CalleeOfSym regs))
        (wSv 1, { p384CalleeOfRf stE.data.regs with sp := (spB + 104#32) + 8#32, s0 := wSv 0 }) rfl
    have hRaF : stF.data.regs.get .ra = ra :=
        ((hAgF .ra).1.trans (congrArg Prod.fst hOutF)).trans hWSv1
    have hCalF : p384CalleeOfRf stF.data.regs = c0 := by
      rw [p384CalleeOfRf_eq_of_agree hAgF, show p384CalleeOfSym _ = _ from congrArg Prod.snd hOutF,
        hCalE, hSvAdd8, hWSv0]
      dsimp only [c0, p384CalleeOfRf]
      rw [hSp]
    have hRet := p384Step_ret_at 0x600908da#32 2 hPcF hRaF hRaAl
    obtain ⟨wsSp', hMerged⟩ := frame28_merge_exists (dmem := stF.data.dmem) hSpGe (by
        dsimp only [frEpi, spB] at hMemF ⊢
        fperm)
    exact ⟨_, _, wsSp', (((hPDa.trans hCallCp).trans hCp).trans hPF).trans hRet,
      rfl, hRaF, p384AbiPreserved_of_calleeEq hCalF, hMerged⟩
  have hBrBor := p384Step_beq_at 0x600908aa#32 2 .a0 .x0 26 hM3.1
  rw [hA0_3, RegFile.get_x0, bv32_ofNat_eq_zero_iff (by
      unfold subRawSpec
      split <;> (dsimp only; decide))] at hBrBor
  by_cases hB0 : (subRawSpec (fe12Val a) (fe12Val b)).2 = 0
  · simp only [hB0, beq_self_eq_true, ↓reduceIte] at hBrBor
    obtain ⟨_, stK, hPK, hPcK, hRegsK, hOutK, hDmemK⟩ :=
      p384Trace_pure_checkpoint (tr := [(0x600908c4#32, 2, .ADD .a1 .x0 .sp)]) (by decide +kernel)
        (st0 := ⟨st3.data, p384Pc64 0x600908c4#32⟩) rfl
        (fun r => ((r.get .a1).eval, p384CalleeOfSym r)) (0#32 + st3.data.regs.X2,
          p384CalleeOfRf st3.data.regs) rfl
    have hCalK := (callee_eq_sym (fun _ _ => rfl) hRegsK (congrArg Prod.snd hOutK)).trans hCal3
    have hDiffEq : diffFe = fe12OfNat (fpSub (fe12Val a) (fe12Val b)) := by
      dsimp only [diffFe]
      rw [(fpSub_of_subRaw hALt hBLt).1 hB0]
    let w1F : Nat → BitVec 32 := fun i => if i < 12 then fe12Words diffFe i else borBv
    have hW1Eq := word13_of_fe12_word1 spB diffFe borBv (by omega)
    obtain ⟨_, stF, wsSp', hF, hPcF, hRaF, hAbiF, hMemF⟩ :=
      hFinish stK wsC2 w1F (fun i => wsSp (33 +
        i)) (fe12OfNat (fpSub (fe12Val a) (fe12Val b))) spB hPcK hCalK
        (by simpa [show st3.data.regs.X2 = spB from congrArg P384Callee.sp hCal3] using
          (hRegsK .a1).trans (congrArg Prod.fst hOutK))
        (by omega) (Or.inl ⟨rfl, by
          rw [← hDiffEq]
          simpa [show w1F 12 = borBv from rfl] using
          hW1Eq.symm⟩)
        (by
          rw [hDmemK, ← hW1Eq]
          dsimp only [frBor] at hMem3
          fperm)
    exact ⟨_, stF, wsSp', ((((hP1.trans hSub).trans hP3).trans hBrBor).trans hPK).trans hF, hPcF,
      hRaF, hAbiF, hMemF⟩
  · rw [beq_false_of_ne hB0] at hBrBor
    dsimp only [Bool.false_eq_true, ↓reduceIte] at hBrBor
    obtain ⟨_, st4a, hP4a, hPc4a, hRegs4a, hOut4a, hDmem4a⟩ :=
      p384Trace_pure_checkpoint chk_feSub_add (st0 := ⟨st3.data, p384Pc64 0x600908ac#32⟩) rfl
        (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
        (st3.data.regs.X2 + 52#32, 0#32 + st3.data.regs.X2, RO_P, p384CalleeOfRf st3.data.regs) rfl
    obtain ⟨st4, hCallAdd, hPc4, hRa4, hRegs4b,
        hDmem4b⟩ := p384Step_call_at 0x600908b8#32 PC_ADD_RAW 0 0x24e hPc4a
    have hCal4 := (callee_eq_sym (p384AbiPreserved_of_ne_ra hRegs4b) hRegs4a (congrArg (fun x =>
        x.2.2.2) hOut4a)).trans hCal3
    have hSp3 : st3.data.regs.X2 = spB := congrArg P384Callee.sp hCal3
    obtain ⟨_, st5, wsC5, hAdd, hPc5, _, hAbi5, hMem5⟩ :=
      add_raw_spec hPc4 hRa4 (by decide) (show st4.data.regs.get .sp = spB from
        congrArg P384Callee.sp hCal4)
        hSpBAl (by omega)
        (by simpa [hSp3] using
          (hRegs4b .a0 (by decide)).trans ((hRegs4a .a0).trans (congrArg Prod.fst hOut4a)))
        (by simpa [hSp3] using
          (hRegs4b .a1 (by decide)).trans ((hRegs4a .a1).trans (congrArg (fun x => x.2.1) hOut4a)))
        (show st4.data.regs.get .a2 = RO_P from
          (hRegs4b .a2 (by decide)).trans ((hRegs4a .a2).trans (congrArg (fun x =>
            x.2.2.1) hOut4a)))
        hB2Al hB2Wrap hSpBAl (by omega) (by decide) (by decide)
        (by
          rw [hDmem4b, hDmem4a]
          dsimp only [frBor, inF] at hMem3
          fperm)
    have hCal5 := (p384CalleeOfRf_eq_of_abi hAbi5).trans hCal4
    obtain ⟨_, st6a, hP6a, hPc6a, hRegs6a, hOut6a, hDmem6a⟩ :=
      p384Trace_pure_checkpoint (tr := [(0x600908c0#32, 2,
        .ADDI .a1 .sp (.int64 52))]) (by decide +kernel) hPc5
        (fun r => ((r.get .a1).eval, p384CalleeOfSym r)) (st5.data.regs.X2 + 52#32,
          p384CalleeOfRf st5.data.regs) rfl
    obtain ⟨st6, hJmp, hPc6, hRegs6b, hDmem6b⟩ :=
        p384Step_j_at 0x600908c2#32 0x600908c6#32 2 4 hPc6a
    have hA1_6 : st6.data.regs.get .a1 = spB + 52#32 := by
      rw [hRegs6b]
      simpa [show st5.data.regs.X2 = spB from congrArg P384Callee.sp hCal5] using
        (hRegs6a .a1).trans (congrArg Prod.fst hOut6a)
    have hCal6 : p384CalleeOfRf st6.data.regs = { c0 with sp := spB, s0 := pOut } := by
      rw [hRegs6b]
      exact (callee_eq_sym (fun _ _ => rfl) hRegs6a (congrArg Prod.snd hOut6a)).trans hCal5
    have hResEq : fe12OfNat (addRawSpec (fe12Val diffFe) (fe12Val P_FE)).1 =
        fe12OfNat (fpSub (fe12Val a) (fe12Val b)) := by
      rw [show fe12Val diffFe = (subRawSpec (fe12Val a) (fe12Val b)).1 from
            fe12Val_fe12OfNat_of_lt (by
                unfold subRawSpec
                have := fe12Val_lt a
                have := fe12Val_lt b
                split <;> omega),
        fe12Val_P, (fpSub_of_subRaw hALt hBLt).2 hB0]
    let w1F : Nat → BitVec 32 := fun i => if i < 12 then fe12Words diffFe i else borBv
    let carBv := BitVec.ofNat 32 (addRawSpec (fe12Val diffFe) (fe12Val P_FE)).2
    let w2F : Nat → BitVec 32 := fun i =>
        if i < 12 then fe12Words (fe12OfNat (fpSub (fe12Val a) (fe12Val b))) i else carBv
    have hW1Eq := word13_of_fe12_word1 spB diffFe borBv (by omega)
    have hW2Eq := word13_of_fe12_word1 (spB +
        52#32) (fe12OfNat (fpSub (fe12Val a) (fe12Val b))) carBv hB2Wrap
    rw [show (spB + 52#32) + 48#32 = spB + 100#32 from
      (BitVec.add_assoc ..).trans rfl] at hW2Eq hMem5
    rw [hResEq] at hMem5
    obtain ⟨_, stF, wsSp', hF, hPcF, hRaF, hAbiF, hMemF⟩ :=
      hFinish st6 wsC5 w1F w2F (fe12OfNat (fpSub (fe12Val a) (fe12Val b))) (spB +
        52#32) hPc6 hCal6 hA1_6
        (by omega) (Or.inr ⟨rfl, by simpa [show w2F 12 = carBv from rfl] using hW2Eq.symm⟩)
        (by
          rw [hDmem6b, hDmem6a, ← hW1Eq, ← hW2Eq]
          dsimp only [inF]
          fperm)
    exact ⟨_, stF, wsSp',
      ((((((((hP1.trans hSub).trans hP3).trans hBrBor).trans hP4a).trans hCallAdd).trans
        hAdd).trans hP6a).trans hJmp).trans hF,
      hPcF, hRaF, hAbiF, hMemF⟩

/-- Exact RV32IMAC lifting of `fe_sub(out, a, b)` (`0x6009_0896`, 192 B stack = 48 words). -/
theorem fe_sub_spec {st0 : MachineState 32} {ra sp pOut pA pB : BitVec 32}
    {old a b : Fe12} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_FE_SUB)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 192 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pOut) (hA1 : st0.data.regs.get .a1 =
      pA) (hA2 : st0.data.regs.get .a2 = pB)
    (hOutWrap : pOut.toNat + 48 ≤ 2 ^ 32)
    (hAAl : pA.toNat % 4 = 0) (hAWrap : pA.toNat + 48 ≤ 2 ^ 32)
    (hBAl : pB.toNat % 4 = 0) (hBWrap : pB.toNat + 48 ≤ 2 ^ 32)
    (hALt : fe12Val a < p384) (hBLt : fe12Val b < p384)
    (hMem : st0.data.dmem =⋆ stackSep sp 48 wsSp ⋆
      (fe12Sep pOut old ⋆ (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ (P384RodataSep ⋆ frame))))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧ st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp 48 wsSp' ⋆
        (fe12Sep pOut (fe12OfNat (fpSub (fe12Val a) (fe12Val b))) ⋆
        (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ (P384RodataSep ⋆ frame)))) := by
  obtain ⟨roRest, hRoP⟩ := rodata_pull_P
  obtain ⟨steps, st1, wsSp', hSt, hPc1, hRa1, hAbi1, hMem1⟩ :=
    fe_sub_p_spec (wsSp := wsSp) (old := old) (frame := roRest ⋆ frame)
      hPc hRa hRaAl hSp hSpAl hSpGe hA0 hA1 hA2 hOutWrap hAAl hAWrap hBAl hBWrap
      hALt hBLt (by
          rw [hRoP] at hMem
          fperm)
  refine ⟨steps, st1, wsSp', hSt, hPc1, hRa1, hAbi1, ?_⟩
  rw [hRoP]
  fperm

/-! ## 4. `reduce_mod_n` (`0x6009_0014`, 144 B stack = 36 words) -/

private noncomputable abbrev trRedNPro : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090014#32, 2, .ADDI .sp .sp (.int64 (-64))),
    (0x60090016#32, 2, .SW .ra ⟨.sp, .int64 60⟩),
    (0x60090018#32, 2, .SW .s0 ⟨.sp, .int64 56⟩),
    (0x6009001a#32, 2, .SW .s1 ⟨.sp, .int64 52⟩),
    (0x6009001c#32, 2, .ADD .s1 .x0 .a1),
    (0x6009001e#32, 2, .ADD .s0 .x0 .a0),
    (0x60090020#32, 4, .LUI .a1 (.int64 0x60091)),
    (0x60090024#32, 4, .ADDI .a1 .a1 (.int64 0xa8)),
    (0x60090028#32, 2, .ADD .a0 .x0 .s1) ]

private noncomputable abbrev trRedNSub : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090034#32, 4, .LUI .a2 (.int64 0x60091)),
    (0x60090038#32, 4, .ADDI .a2 .a2 (.int64 0xa8)),
    (0x6009003c#32, 2, .ADD .a0 .x0 .sp),
    (0x6009003e#32, 2, .ADD .a1 .x0 .s1) ]

private noncomputable abbrev trRedNCopy : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090048#32, 2, .ADD .a1 .x0 .sp),
    (0x6009004a#32, 4, .ADDI .a2 .x0 (.int64 48)),
    (0x6009004e#32, 2, .ADD .a0 .x0 .s0) ]

private noncomputable abbrev trRedNEpi1 : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090058#32, 2, .LW .ra ⟨.sp, .int64 60⟩),
    (0x6009005a#32, 2, .LW .s0 ⟨.sp, .int64 56⟩),
    (0x6009005c#32, 2, .LW .s1 ⟨.sp, .int64 52⟩),
    (0x6009005e#32, 2, .ADDI .sp .sp (.int64 64)) ]

private noncomputable abbrev trRedNTail : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090062#32, 4, .ADDI .a2 .x0 (.int64 48)),
    (0x60090066#32, 2, .ADD .a0 .x0 .s0),
    (0x60090068#32, 2, .ADD .a1 .x0 .s1),
    (0x6009006a#32, 2, .LW .ra ⟨.sp, .int64 60⟩),
    (0x6009006c#32, 2, .LW .s0 ⟨.sp, .int64 56⟩),
    (0x6009006e#32, 2, .LW .s1 ⟨.sp, .int64 52⟩),
    (0x60090070#32, 2, .ADDI .sp .sp (.int64 64)) ]

private theorem chk_redN_pro : p384CheckTrace trRedNPro := by decide +kernel
private theorem chk_redN_sub : p384CheckTrace trRedNSub := by decide +kernel
private theorem chk_redN_copy : p384CheckTrace trRedNCopy := by decide +kernel
private theorem chk_redN_epi1 : p384CheckTrace trRedNEpi1 := by decide +kernel
private theorem chk_redN_tail : p384CheckTrace trRedNTail := by decide +kernel

/-- Exact RV32IMAC lifting of `reduce_mod_n(out, a)` (`0x6009_0014`, 144 B stack = 36 words). -/
theorem reduce_mod_n_spec {st0 : MachineState 32} {ra sp pOut pA : BitVec 32}
    {old a : Fe12} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_REDUCE_MOD_N)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 144 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pOut) (hA1 : st0.data.regs.get .a1 = pA)
    (hOutWrap : pOut.toNat + 48 ≤ 2 ^ 32)
    (hAAl : pA.toNat % 4 = 0) (hAWrap : pA.toNat + 48 ≤ 2 ^ 32)
    (hMem : st0.data.dmem =⋆ stackSep sp 36 wsSp ⋆
      (fe12Sep pOut old ⋆ (fe12Sep pA a ⋆ (P384RodataSep ⋆ frame)))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧ st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp 36 wsSp' ⋆
        (fe12Sep pOut (fe12OfNat (reduceModNSpec (fe12Val a))) ⋆ (fe12Sep pA a ⋆ (P384RodataSep ⋆
          frame))) := by
  let spB : BitVec 32 := sp - 64#32
  have hSpB : spB + 64#32 = sp := BitVec.sub_add_cancel sp 64#32
  have hSpBToNat : spB.toNat = sp.toNat - 64 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 64 ≤ 2 ^ 32 := by
    have := sp.isLt
    omega
  have hSvAdd12 : (spB + 52#32) + 12#32 = sp := by rw [BitVec.add_assoc,
      show (52#32 : BitVec 32) + 12#32 = 64#32 from rfl, hSpB]
  have hSvSub52 : (spB + 52#32) + (-52#32 : BitVec 32) = spB := by
    rw [BitVec.add_assoc]
    simp
  let c0 := p384CalleeOfRf st0.data.regs
  have hSpSplit : stackSep sp 36 wsSp =
      stackSep spB 20 wsSp ⋆ ((P384Region.word spB 13 (fun i => wsSp (20 + i))).asSep ⋆
      (P384Region.word (spB + 52#32) 3 (fun i => wsSp (33 + i))).asSep) := by
    change stackSep sp (20 + 16) wsSp = _
    rw [stackSep_split sp 20 16 wsSp (by omega), show BitVec.ofNat 32 (4 * 16) = 64#32 from rfl]
    have h1 := wordRegion_split_add spB 13 3 (fun i => wsSp (20 + i)) hSpBWrap
    change _ ⋆ (P384Region.word spB (13 + 3) (fun i => wsSp (20 + i))).asSep = _
    rw [h1, show BitVec.ofNat 32 (4 * 13) = 52#32 from rfl,
      wordRegion_congr (base := spB + 52#32) (n := 3) (ws2 := fun i => wsSp (33 + i)) (fun i _ => by
          congr 1
          omega)]
  have hMerge : ∀ (wsC wB wSv : Nat → BitVec 32) (fr : Mem 32 → Prop) (dm : Mem 32),
      (dm =⋆ stackSep spB 20 wsC ⋆ ((P384Region.word spB 13 wB).asSep ⋆
        ((P384Region.word (spB + 52#32) 3 wSv).asSep ⋆ fr))) →
      ∃ wsSp', dm =⋆ stackSep sp 36 wsSp' ⋆ fr := fun wsC wB wSv fr dm hD => by
    have hF := wordRegion_merge_add spB 13 3 wB wSv hSpBWrap
    exact stackSep_merge_exists (dmem := dm) (nCal := 20) (nFrame := 16) (by omega)
      (by
        rw [show BitVec.ofNat 32 (4 * 13) = 52#32 from rfl] at hF
        rw [← hF]
        fperm)
  rw [hSpSplit] at hMem
  let frPro : Mem 32 → Prop :=
    stackSep spB 20 wsSp ⋆ ((P384Region.word spB 13 (fun i => wsSp (20 + i))).asSep ⋆
    (fe12Sep pOut old ⋆ (fe12Sep pA a ⋆ (P384RodataSep ⋆ frame))))
  let m0 : P384Mem := { P384Mem.empty with r0 := .word (spB + 52#32) 3 (fun i => wsSp (33 + i)) }
  let cr0 := (((CryptoRegsV2.ofRegFile st0.data.regs).set .sp (.ptr 0 (spB + 52#32) 12#32)).set
    .ra (.val ra)).set .a0 (.val pOut) |>.set .a1 (.val pA)
  have hM0 : (⟨PC_REDUCE_MOD_N, cr0, m0⟩ : P384SymState).Matches frPro st0 :=
    ⟨hPc, p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set
        (p384RegsAgree_ofRegFile m0 st0.data.regs)
        .sp (.ptr 0 (spB + 52#32) 12#32) rfl (by
            rw [hSp]
            exact hSvAdd12.symm))
        .ra (.val ra) trivial hRa) .a0 (.val pOut) trivial hA0) .a1 (.val pA) trivial hA1,
      p384Mem1_matches (bv32_word_valid_of_off (off := 13) (n := 3) (m :=
        16) hSpBAl hSpBWrap (by decide))
        (by
          dsimp only [frPro]
          fperm)⟩
  let spM52 : BitVec 32 := (spB + 52#32) + (-52#32 : BitVec 32)
  let c1Raw : P384Callee := { c0 with sp := spM52, s0 := 0#32 + pOut, s1 := 0#32 + pA }
  obtain ⟨_, wSv, st1a, hP1a, hPc1a, hAg1, hMem1a, hOut1⟩ :=
    p384Trace_mem1_checkpoint chk_redN_pro hM0
      (fun regs w => (w 0, w 1, w 2, (regs.get .a0).eval, (regs.get .a1).eval,
        p384CalleeOfSym regs))
      (c0.s1, c0.s0, ra, 0#32 + (0#32 + pA), RO_N, c1Raw) rfl
  have hWSv0 : wSv 0 = c0.s1 := congrArg Prod.fst hOut1
  have hWSv1 : wSv 1 = c0.s0 := congrArg (fun x => x.2.1) hOut1
  have hWSv2 : wSv 2 = ra := congrArg (fun x => x.2.2.1) hOut1
  obtain ⟨st1, hCallGe, hPc1, hRa1, hRegs1a,
      hDmem1a⟩ := p384Step_call_at 0x6009002a#32 PC_GE 0 0x7a6 hPc1a
  have hP1 := hP1a.trans hCallGe
  have hCal1 : p384CalleeOfRf st1.data.regs = { c0 with sp := spB, s0 := pOut, s1 := pA } := by
    rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hRegs1a),
      p384CalleeOfRf_eq_of_agree hAg1,
      show p384CalleeOfSym _ = c1Raw from congrArg (fun x => x.2.2.2.2.2) hOut1]
    dsimp only [c1Raw, spM52]
    rw [hSvSub52]
    simp
  obtain ⟨roRest, hRoN⟩ := rodata_pull_N
  obtain ⟨_, st2, hGe, hPc2, _, hA0_2, hAbi2, hMem2⟩ :=
    ge_spec (a := a) (b := N_FE)
      (frame := stackSep spB 20 wsSp ⋆ ((P384Region.word spB 13 (fun i => wsSp (20 + i))).asSep ⋆
        ((P384Region.word (spB + 52#32) 3 wSv).asSep ⋆ (fe12Sep pOut old ⋆ (roRest ⋆ frame)))))
      hPc1 hRa1 (by decide)
      (by simpa using (hRegs1a .a0 (by decide)).trans ((hAg1 .a0).1.trans (congrArg (fun x =>
        x.2.2.2.1) hOut1)))
      (show st1.data.regs.get .a1 = RO_N from
        (hRegs1a .a1 (by decide)).trans ((hAg1 .a1).1.trans (congrArg (fun x =>
          x.2.2.2.2.1) hOut1)))
      hAAl hAWrap (by decide) (by decide)
      (by
        rw [hDmem1a]
        dsimp only [frPro] at hMem1a
        rw [hRoN] at hMem1a
        fperm)
  have hCal2 := (p384CalleeOfRf_eq_of_abi hAbi2).trans hCal1
  rw [fe12Val_N] at hA0_2
  have hBrGe := p384Step_beq_at 0x60090032#32 2 .a0 .x0 48 hPc2
  rw [hA0_2, RegFile.get_x0] at hBrGe
  by_cases hGeN : n384 ≤ fe12Val a
  · simp only [hGeN, ↓reduceIte, show (1#32 == 0#32) = false by decide] at hBrGe
    obtain ⟨_, st3a, hP3a, hPc3a, hRegs3a, hOut3a, hDmem3a⟩ :=
      p384Trace_pure_checkpoint chk_redN_sub (st0 := ⟨st2.data, p384Pc64 0x60090034#32⟩) rfl
        (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
        (0#32 + st2.data.regs.X2, 0#32 + st2.data.regs.X9, RO_N, p384CalleeOfRf st2.data.regs) rfl
    obtain ⟨st3, hCallSub, hPc3, hRa3, hRegs3b,
        hDmem3b⟩ := p384Step_call_at 0x60090040#32 PC_SUB_RAW 1 (-0x4aa) hPc3a
    have hCal3 := (callee_eq_sym (p384AbiPreserved_of_ne_ra hRegs3b) hRegs3a (congrArg (fun x =>
        x.2.2.2) hOut3a)).trans hCal2
    obtain ⟨_, st4, wsC4, hSub, hPc4, _, hAbi4, hMem4⟩ :=
      sub_raw_spec (wsSp := wsSp) (wsOut := fun i => wsSp (20 + i)) (a := a) (b := N_FE)
        (frame := (P384Region.word (spB + 52#32) 3 wSv).asSep ⋆ (fe12Sep pOut old ⋆ (roRest ⋆
          frame)))
        hPc3 hRa3 (by decide) (show st3.data.regs.get .sp = spB from congrArg P384Callee.sp hCal3)
        hSpBAl (by omega)
        (by simpa [show st2.data.regs.X2 = spB from congrArg P384Callee.sp hCal2] using
          (hRegs3b .a0 (by decide)).trans ((hRegs3a .a0).trans (congrArg Prod.fst hOut3a)))
        (by simpa [show st2.data.regs.X9 = pA from congrArg P384Callee.s1 hCal2] using
          (hRegs3b .a1 (by decide)).trans ((hRegs3a .a1).trans (congrArg (fun x => x.2.1) hOut3a)))
        (show st3.data.regs.get .a2 = RO_N from
          (hRegs3b .a2 (by decide)).trans ((hRegs3a .a2).trans (congrArg (fun x =>
            x.2.2.1) hOut3a)))
        hSpBAl (by omega) hAAl hAWrap (by decide) (by decide) (by
            rw [hDmem3b, hDmem3a]
            fperm)
    have hCal4 := (p384CalleeOfRf_eq_of_abi hAbi4).trans hCal3
    obtain ⟨_, st5a, hP5a, hPc5a, hRegs5a, hOut5a, hDmem5a⟩ :=
      p384Trace_pure_checkpoint chk_redN_copy hPc4
        (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
        (0#32 + st4.data.regs.X8, 0#32 + st4.data.regs.X2, 0#32 + 48#32,
          p384CalleeOfRf st4.data.regs) rfl
    obtain ⟨st5, hCallCp, hPc5, hRa5, hRegs5b,
        hDmem5b⟩ := p384Step_call_at 0x60090050#32 PC_MEMCPY 1 0x12 hPc5a
    have hCal5 := (callee_eq_sym (p384AbiPreserved_of_ne_ra hRegs5b) hRegs5a (congrArg (fun x =>
        x.2.2.2) hOut5a)).trans hCal4
    rw [show fe12OfNat (subRawSpec (fe12Val a) (fe12Val N_FE)).1 =
      fe12OfNat (reduceModNSpec (fe12Val a)) by
      rw [fe12Val_N]
      simp [subRawSpec, reduceModNSpec, hGeN]] at hMem4
    obtain ⟨_, st6, hCp, hPc6, _, _, hAbi6, hMem6⟩ :=
      memcpy_fe12_spec (xDst := old) (xSrc := fe12OfNat (reduceModNSpec (fe12Val a)))
        (frame := stackSep spB 20 wsC4 ⋆
          ((P384Region.word (spB + 48#32) 1 (fun _ =>
            BitVec.ofNat 32 (subRawSpec (fe12Val a) (fe12Val N_FE)).2)).asSep ⋆
          ((P384Region.word (spB + 52#32) 3 wSv).asSep ⋆ (fe12Sep pA a ⋆ (P384RodataSep ⋆ frame)))))
        hPc5 hRa5 (by decide)
        (by simpa [show st4.data.regs.X8 = pOut from congrArg P384Callee.s0 hCal4] using
          (hRegs5b .a0 (by decide)).trans ((hRegs5a .a0).trans (congrArg Prod.fst hOut5a)))
        (by simpa [show st4.data.regs.X2 = spB from congrArg P384Callee.sp hCal4] using
          (hRegs5b .a1 (by decide)).trans ((hRegs5a .a1).trans (congrArg (fun x => x.2.1) hOut5a)))
        (by simpa using (hRegs5b .a2 (by decide)).trans ((hRegs5a .a2).trans (congrArg (fun x =>
          x.2.2.1) hOut5a)))
        hOutWrap (by omega) (by
            rw [hDmem5b, hDmem5a, hRoN]
            fperm)
    have hCal6 := (p384CalleeOfRf_eq_of_abi hAbi6).trans hCal5
    let borBv := BitVec.ofNat 32 (subRawSpec (fe12Val a) (fe12Val N_FE)).2
    let wB6 : Nat → BitVec 32 := fun i =>
        if i < 12 then fe12Words (fe12OfNat (reduceModNSpec (fe12Val a))) i else borBv
    have hWB6 := word13_of_fe12_word1 spB (fe12OfNat (reduceModNSpec (fe12Val a))) borBv (by omega)
    let frEpi : Mem 32 → Prop :=
      stackSep spB 20 wsC4 ⋆ ((P384Region.word spB 13 wB6).asSep ⋆
      (fe12Sep pOut (fe12OfNat (reduceModNSpec (fe12Val a))) ⋆ (fe12Sep pA a ⋆ (P384RodataSep ⋆
        frame))))
    let m6 : P384Mem := { P384Mem.empty with r0 := .word (spB + 52#32) 3 wSv }
    let cr6 := (CryptoRegsV2.ofRegFile st6.data.regs).set .sp (.ptr 0 (spB + 52#32) (-52#32))
    have hM6 : (⟨0x60090058#32, cr6, m6⟩ : P384SymState).Matches frEpi st6 :=
      ⟨hPc6, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile m6 st6.data.regs)
        .sp (.ptr 0 (spB + 52#32) (-52#32)) rfl
        (by
          rw [show st6.data.regs.get .sp = spB from congrArg P384Callee.sp hCal6]
          exact hSvSub52.symm),
        p384Mem1_matches (bv32_word_valid_of_off (off := 13) (n := 3) (m :=
          16) hSpBAl hSpBWrap (by decide))
          (by
            dsimp only [frEpi]
            rw [← hWB6]
            fperm)⟩
    obtain ⟨_, wSv7, st7, hP7, hPc7, hAg7, hMem7, hOut7⟩ :=
      p384Trace_mem1_checkpoint chk_redN_epi1 hM6 (fun regs _ => ((regs.get .ra).eval,
        p384CalleeOfSym regs))
        (wSv 2,
          { p384CalleeOfRf st6.data.regs with
            sp := (spB + 52#32) + 12#32, s0 := wSv 1,
            s1 := wSv 0 }) rfl
    have hRa7 : st7.data.regs.get .ra = ra :=
        ((hAg7 .ra).1.trans (congrArg Prod.fst hOut7)).trans hWSv2
    have hCal7 : p384CalleeOfRf st7.data.regs = c0 := by
      rw [p384CalleeOfRf_eq_of_agree hAg7, show p384CalleeOfSym _ = _ from congrArg Prod.snd hOut7,
        hCal6, hSvAdd12, hWSv1, hWSv0]
      dsimp only [c0, p384CalleeOfRf]
      rw [hSp]
    have hRet := p384Step_ret_at 0x60090060#32 2 hPc7 hRa7 hRaAl
    obtain ⟨wsSp', hMerged⟩ := hMerge wsC4 wB6 wSv7
      (fe12Sep pOut (fe12OfNat (reduceModNSpec (fe12Val a))) ⋆ (fe12Sep pA a ⋆ (P384RodataSep ⋆
        frame)))
      st7.data.dmem (by
          dsimp only [frEpi] at hMem7
          fperm)
    exact ⟨_, _, wsSp',
      ((((((((hP1.trans hGe).trans hBrGe).trans hP3a).trans hCallSub).trans hSub).trans hP5a).trans
        hCallCp).trans hCp).trans (hP7.trans hRet), rfl, hRa7, p384AbiPreserved_of_calleeEq hCal7,
          hMerged⟩
  · simp only [hGeN, ↓reduceIte, beq_self_eq_true] at hBrGe
    let frT : Mem 32 → Prop :=
      stackSep spB 20 wsSp ⋆ ((P384Region.word spB 13 (fun i => wsSp (20 + i))).asSep ⋆
      (fe12Sep pOut old ⋆ (fe12Sep pA a ⋆ (P384RodataSep ⋆ frame))))
    let m2 : P384Mem := { P384Mem.empty with r0 := .word (spB + 52#32) 3 wSv }
    let cr2 := (((CryptoRegsV2.ofRegFile st2.data.regs).set .sp (.ptr 0 (spB + 52#32) (-52#32))).set
      .s0 (.val pOut)).set .s1 (.val pA)
    have hM2 : (⟨0x60090062#32, cr2, m2⟩ : P384SymState).Matches frT ⟨st2.data,
        p384Pc64 0x60090062#32⟩ :=
      ⟨rfl, p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set
        (p384RegsAgree_ofRegFile m2 st2.data.regs)
        .sp (.ptr 0 (spB + 52#32) (-52#32)) rfl
        (by
          rw [show st2.data.regs.get .sp = spB from congrArg P384Callee.sp hCal2]
          exact hSvSub52.symm))
        .s0 (.val pOut) trivial (congrArg P384Callee.s0 hCal2))
        .s1 (.val pA) trivial (congrArg P384Callee.s1 hCal2),
        p384Mem1_matches (bv32_word_valid_of_off (off := 13) (n := 3) (m :=
          16) hSpBAl hSpBWrap (by decide))
          (by
            dsimp only [frT]
            rw [hRoN]
            fperm)⟩
    obtain ⟨_, wSv3, st3a, hP3a, hPc3a, hAg3, hMem3a, hOut3⟩ :=
      p384Trace_mem1_checkpoint chk_redN_tail hM2
        (fun regs _ => ((regs.get .ra).eval, (regs.get .a0).eval, (regs.get .a1).eval,
          (regs.get .a2).eval, p384CalleeOfSym regs))
        (wSv 2, 0#32 + pOut, 0#32 + pA, 0#32 + 48#32,
          { p384CalleeOfRf st2.data.regs with
            sp := (spB + 52#32) + 12#32, s0 := wSv 1,
            s1 := wSv 0 }) rfl
    obtain ⟨st3, hTail, hPc3, hRegs3b, hDmem3b⟩ :=
        p384Step_tailcall_at 0x60090072#32 PC_MEMCPY 1 (-0x10) hPc3a
    have hRa3 : st3.data.regs.get .ra = ra :=
      (hRegs3b .ra (by decide)).trans (((hAg3 .ra).1.trans (congrArg Prod.fst hOut3)).trans hWSv2)
    have hCal3 : p384CalleeOfRf st3.data.regs = c0 := by
      rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_t1 hRegs3b),
        p384CalleeOfRf_eq_of_agree hAg3,
        show p384CalleeOfSym _ = _ from congrArg (fun x => x.2.2.2.2) hOut3, hCal2, hSvAdd12, hWSv1,
          hWSv0]
      dsimp only [c0, p384CalleeOfRf]
      rw [hSp]
    obtain ⟨wsSp', hMerged⟩ := hMerge wsSp (fun i => wsSp (20 + i)) wSv3
      (fe12Sep pOut old ⋆ (fe12Sep pA a ⋆ (P384RodataSep ⋆ frame))) st3.data.dmem
      (by
        rw [hDmem3b]
        dsimp only [frT] at hMem3a
        fperm)
    obtain ⟨_, st4, hCp, hPc4, hRa4, _, hAbi4, hMem4⟩ :=
      memcpy_fe12_spec (xDst := old) (xSrc := a) (frame := stackSep sp 36 wsSp' ⋆ (P384RodataSep ⋆
        frame))
        hPc3 hRa3 hRaAl
        (by simpa using (hRegs3b .a0 (by decide)).trans ((hAg3 .a0).1.trans (congrArg (fun x =>
          x.2.1) hOut3)))
        (by simpa using (hRegs3b .a1 (by decide)).trans ((hAg3 .a1).1.trans (congrArg (fun x =>
          x.2.2.1) hOut3)))
        (by simpa using (hRegs3b .a2 (by decide)).trans ((hAg3 .a2).1.trans (congrArg (fun x =>
          x.2.2.2.1) hOut3)))
        hOutWrap hAWrap (by fperm)
    rw [show fe12OfNat (reduceModNSpec (fe12Val a)) = a by
        unfold reduceModNSpec
        simp [hGeN,
      fe12OfNat_fe12Val]]
    exact ⟨_, st4, wsSp', ((((hP1.trans hGe).trans hBrGe).trans hP3a).trans hTail).trans hCp,
      hPc4, hRa4, (p384AbiPreserved_of_calleeEq hCal3).trans hAbi4, by fperm⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
