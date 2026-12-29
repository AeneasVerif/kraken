/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.ExecKitBase
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Master Pure-Kraken → `EcdhExec` Bridge (`Ecdh1Bio.ExecKit`)

Clean factored bridge lifting ANY `Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg
0#32)` proof (all 9 landed `P256.Subr` kernels + all `p256_ecdh_1core` pure subroutines) into
`EcdhExec` (simultaneously certifying `CoreIoExec`, exact `BioObsStep` observation trace, prefix
`EcdhImemLoaded`, `StepPrecondStream`, and `ExactCycleStepPrecond` + `ImgMatchesStep`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

@[expose] public section

private theorem noQuantaRd_branch_tgt {sh : BioSharedState} (him : EcdhImemLoaded sh.imems)
    {tgt : BitVec 32} (hlt : tgt.toNat < 3054) (hev : tgt &&& ~~~1#32 = tgt)
    (hchk : checkNoQuantaRdEcdh tgt = true) :
    NoQuantaRdAt 0 sh tgt := by
  by_cases h52 : tgt.toNat + 2 < 3054
  · exact noQuantaRdAt_of_checkImg him h52 hchk
  · have heven : tgt.toNat % 2 = 0 := by wnf_omega
    have hEq : tgt = 3052#32 := BitVec.eq_of_toNat_eq (by simp; omega)
    rw [hEq]; exact noQuantaRdAt_3052 him

private theorem bioReadWord32_hi16_eq_ecdhHalfAt {sh : BioSharedState}
    (him : EcdhImemLoaded sh.imems) {nextPc : BitVec 32} (hle : nextPc.toNat ≤ 3054) :
    (bioReadWord32 0 sh nextPc).extractLsb' 16 16 =
      ecdhHalfAt ((nextPc &&& ~~~3#32) + 2#32) := by
  have h3 : (nextPc &&& ~~~3#32).toNat = (nextPc.toNat / 4) * 4 := by wnf_omega
  have hlt2 : (nextPc.toNat / 4) * 4 + 2 < 2 ^ 32 := by omega
  have hsum : ((nextPc &&& ~~~3#32) + 2#32).toNat = (nextPc.toNat / 4) * 4 + 2 := by
    rw [BitVec.toNat_add, h3, show (2#32 : BitVec 32).toNat = 2 from rfl, Nat.mod_eq_of_lt hlt2]
  have h1 : (bioReadWord32 0 sh nextPc).extractLsb' 16 16 =
      bioFetchHalf 0 sh ((nextPc &&& ~~~3#32) + 2#32) := by
    unfold bioFetchHalf bioReadHalf
    have hb1 : ((nextPc &&& ~~~3#32) + 2#32).getLsbD 1 = true := by
      simp only [BitVec.getLsbD, hsum, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
      omega
    rw [hb1, ite_eq_left rfl]
    unfold bioReadWord32 routeAddr
    rw [show (((nextPc &&& ~~~3#32) + 2#32) &&& ~~~3#32) = (nextPc &&& ~~~3#32) by
      apply BitVec.eq_of_toNat_eq
      have h4 : (((nextPc &&& ~~~3#32) + 2#32) &&& ~~~3#32).toNat =
          (((nextPc &&& ~~~3#32) + 2#32).toNat / 4) * 4 := by wnf_omega
      rw [h4, hsum, h3]; omega]
  rw [h1]
  by_cases h54 : ((nextPc &&& ~~~3#32) + 2#32).toNat < 3054
  · exact bioFetchHalf_eq_ecdhHalfAt him h54
  · have hEq54 : ((nextPc &&& ~~~3#32) + 2#32) = 3054#32 := by
      apply BitVec.eq_of_toNat_eq
      have h3054 : (3054#32 : BitVec 32).toNat = 3054 := rfl
      rw [hsum, h3054]; rw [hsum] at h54; omega
    rw [hEq54, bioFetchHalf_3054 him]
    exact (by decide +kernel : ecdhHalfAt 3054#32 = 0#16).symm

private theorem bioWrite_kind_preserves_lt {sh : BioSharedState} {k : PicoStoreKind}
    {addr val : BitVec 32} (ha : 0x0d30 ≤ addr.toNat ∧ addr.toNat < 0x1000)
    {a : BitVec 32} (hlt : a.toNat < 0x0d30) :
    bioReadWord32 0 (match k with
      | .sb => bioWriteByte 0 sh addr (val.setWidth 8)
      | .sh => bioWriteHalf 0 sh addr (val.setWidth 16)
      | .sw => bioWriteWord32 0 sh addr val) a = bioReadWord32 0 sh a := by
  cases k <;> exact (bioWriteMasked_preserves_ecdhImem sh addr _ _ ha.1 ha.2).2.2 a hlt

private theorem pureStep_stepPrecondStream {img : ByteArray}
    {c : BioCoreState} {sh : BioSharedState} {ks : MachineState 32} {d : DecodedBioInstr}
    (hrel : BioKrakenRelScratch 0 img 0#32 c sh ks)
    (him : EcdhImemLoaded sh.imems)
    (hpcEven : c.pc &&& ~~~1#32 = c.pc)
    (hdec : bioDecode (bioFetchHalf 0 sh c.pc) (bioFetchWord32 0 sh c.pc) = some d)
    (href : bioRefinableInstr d = true)
    (hextra : checkEcdhPureExtra d = true)
    (hnq1 : NoQuantaRdAt 0 sh (c.pc + BitVec.ofNat 32 d.size))
    (hbr : checkEcdhBranchSafe c.pc d.size d.instr.op = true)
    (hpcEnd : c.pc.toNat + d.size ≤ 3054)
    (hfd : fetchDecode Config.rv32imc img 0#32 ks.pc = some (d.size, d.instr))
    (hlokΔ : EcdhPureLeakOk (byteStepDelta Config.rv32imc CtProfile.bao1x img 0#32 ks))
    (env : BioCoreEnv) :
    StepPrecondStream 0 c sh env := by
  have hle54 : (c.pc + BitVec.ofNat 32 d.size).toNat ≤ 3054 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact hpcEnd
  refine ⟨?_, ?_⟩
  · unfold StepPrecond
    rw [hrel.notTrapped, hrel.noPending]
    dsimp only; rw [hpcEven, hdec]
    refine ⟨href, hnq1, fun k rs1 rs2 imm64 hop => ?_⟩
    have ha := pureStep_store_addr_in_stack hrel hextra hfd hlokΔ hop env
    have hpop0 : popMaskedFifos sh (bioFifoRdMask d) = sh := by
      rw [(pureExtra_blocks_none (core := c) (sh := sh) (env := env) hextra).1]
      exact popMaskedFifos_zero sh
    rw [hpop0]
    have hlt0 : (c.pc + BitVec.ofNat 32 d.size).toNat < 0x0d30 := by omega
    have hlt2 : (c.pc + BitVec.ofNat 32 d.size + 2#32).toNat < 0x0d30 := by
      rw [BitVec.toNat_add, show (2#32 : BitVec 32).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    have hlt4 : (c.pc + BitVec.ofNat 32 d.size + 4#32).toNat < 0x0d30 := by
      rw [BitVec.toNat_add, show (4#32 : BitVec 32).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    exact ⟨bioWrite_kind_preserves_lt ha hlt0,
      bioWrite_kind_preserves_lt ha hlt2,
      bioWrite_kind_preserves_lt ha hlt4⟩
  · rw [hrel.notTrapped, hrel.noPending]
    dsimp only; rw [hpcEven, hdec]
    intro k rs1 rs2 imm64 hop _
    rw [hop] at hbr
    have hNoQW : ∀ w, checkNoQuantaRdWordEcdh w = true → NoQuantaRdWord w := fun w hw => by
      unfold NoQuantaRdWord; rw [picoDecodeAll_eq_direct]
      unfold checkNoQuantaRdWordEcdh at hw
      simpa [Bool.and_eq_true, bne_iff_ne] using hw
    have hEvTgt : ∀ a : BitVec 32, (a &&& ~~~1#32) &&& ~~~1#32 = a &&& ~~~1#32 := fun a => by wnf_bv
    cases k <;> (
      simp only [PicoBranchKind.toOp, checkEcdhBranchSafe, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', bne_iff_ne, decide_eq_true_eq] at hbr
      refine ⟨noQuantaRd_branch_tgt him hbr.1.1.2 (hEvTgt _) hbr.1.2, fun hlsb => ?_⟩
      rw [bioReadWord32_hi16_eq_ecdhHalfAt him hle54]
      rcases hbr.2 with hfalse | hokw
      · rw [hlsb] at hfalse; cases hfalse
      · exact hNoQW _ hokw)

private theorem pureStep_exactCyclePrecond
    {c : BioCoreState} {sh : BioSharedState} {d : DecodedBioInstr} {clk : BitVec 30}
    (him : EcdhImemLoaded sh.imems)
    (hpre : StepPrecond 0 c sh { quantum := false, clkCount := clk })
    (hpcEven : c.pc &&& ~~~1#32 = c.pc)
    (hdec : bioDecode (bioFetchHalf 0 sh c.pc) (bioFetchWord32 0 sh c.pc) = some d)
    (hextra : checkEcdhPureExtra d = true)
    (hbr : checkEcdhBranchSafe c.pc d.size d.instr.op = true)
    (hnextNq : NoQuantaRdAt 0 sh (stepCore 0 c sh { quantum := false, clkCount := clk }).1.pc) :
    ExactCycleStepPrecond 0 c sh { quantum := false, clkCount := clk } := by
  have hrb := pureExtra_blocks_none (core := c) (sh := sh)
    (env := { quantum := false, clkCount := clk }) hextra
  have hEvTgt : ∀ a : BitVec 32, (a &&& ~~~1#32) &&& ~~~1#32 = a &&& ~~~1#32 := fun a => by wnf_bv
  refine ⟨hpre, hnextNq, d, by rwa [hpcEven], hrb.2.1, fun r hr => ?_, ?_⟩
  · rw [hrb.1, popMaskedFifos_zero]; exact hrb.2.2 r hr
  · intro k rs1 rs2 imm64 hop
    rw [hop] at hbr
    rw [hpcEven]
    cases k <;> (
      simp only [PicoBranchKind.toOp, checkEcdhBranchSafe, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', bne_iff_ne, decide_eq_true_eq] at hbr
      exact ⟨hbr.1.1.1, noQuantaRd_branch_tgt him hbr.1.1.2 (hEvTgt _) hbr.1.2⟩)

private theorem pureStep_imgMatchesStep {sh : BioSharedState} {pc nextPc : BitVec 32}
    {d : DecodedBioInstr}
    (him : EcdhImemLoaded sh.imems)
    (heven : pc.toNat % 2 = 0) (hlt : pc.toNat < 3054) (hpcEnd : pc.toNat + d.size ≤ 3054)
    (hnextLt : nextPc.toNat < 3054)
    (hdec : bioDecode (bioFetchHalf 0 sh pc) (bioFetchWord32 0 sh pc) = some d) :
    ImgMatchesStep 0 p256_ecdh_1core sh pc nextPc := by
  by_cases hlt4 : pc.toNat + 4 < 3054
  · exact imgMatchesStep_of_imem him hlt4 hnextLt
  · have hImg3054 : fetchHalfAtImg p256_ecdh_1core 3054#32 = 0#16 := by
      unfold fetchHalfAtImg
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by rw [ecdhTextHws_length]; decide)]; rfl
    have hsz : (classifyRv32imcAtImg p256_ecdh_1core pc).1 = d.size := by
      unfold classifyRv32imcAtImg classifyRv32imcWords
      rw [← bioFetchHalf_eq_img him hlt]
      have h32 : (bioFetchHalf 0 sh pc &&& 3#16 == 3#16) =
          ((bioFetchHalf 0 sh pc).extractLsb' 0 2 == 3#2) := by
        generalize bioFetchHalf 0 sh pc = h; wnf_bv
      rw [h32]
      unfold bioDecode at hdec
      by_cases hc32 : ((bioFetchHalf 0 sh pc).extractLsb' 0 2 == 3#2) = true
      · rw [hc32] at hdec ⊢; simp only [↓reduceIte] at hdec ⊢
        cases hd32 : decode32 .RV32 (bioFetchWord32 0 sh pc) with
        | none => rw [hd32] at hdec; cases hdec
        | some ins0 =>
          rw [hd32] at hdec; dsimp only at hdec
          split at hdec <;> cases hdec; rfl
      · rw [ite_eq_right hc32] at hdec
        simp only [hc32, Bool.false_eq_true, ↓reduceIte]
        cases hd16 : decode16 .RV32 (bioFetchHalf 0 sh pc) with
        | none => rw [hd16] at hdec; cases hdec
        | some ins0 =>
          rw [hd16] at hdec; dsimp only at hdec
          split at hdec <;> cases hdec; rfl
    refine ⟨bioFetchHalf_eq_img him hlt, ?_, ?_, bioFetchHalf_eq_img him hnextLt⟩
    · by_cases h2 : pc.toNat + 2 < 3054
      · exact bioFetchWord32_eq_img him h2
      · have h52 : pc = 3052#32 := BitVec.eq_of_toNat_eq (by simp; omega)
        rw [h52, bioFetchWord32_3052 him]
        have hhiE : ecdhHalfAt (3052#32 + 2#32) = 0#16 := by decide +kernel
        unfold ecdhWord32At fetchWord32AtImg
        rw [hhiE, show (3052#32 + 2#32 : BitVec 32) = 3054#32 by decide, hImg3054,
          ecdhHalfAt_eq_fetchHalfAtImg (by decide)]
    · rw [hsz]
      by_cases hltN : (pc + BitVec.ofNat 32 d.size).toNat < 3054
      · exact bioFetchHalf_eq_img him hltN
      · have hEq54 : pc + BitVec.ofNat 32 d.size = 3054#32 := BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hltN ⊢
          have : (3054#32 : BitVec 32).toNat = 3054 := rfl
          omega)
        rw [hEq54, bioFetchHalf_3054 him, hImg3054]

private theorem ecdhExec_of_eventually_pred_aux {img : ByteArray}
    (hszImg : img.size = 3054)
    (hu16Img : ∀ k, k < 1527 → readU16LE img (2 * k) = p256_ecdh_1core.textHalfwords.getD k 0#16)
    {P : MachineState 32 → Prop}
    (hend : ∀ ks, P ks → isValidEcdhPc (ks.pc.toBitVec.setWidth 32) = true)
    (st : MachineStateCT 32) (T : LeakTrace 32)
    (hevT : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img 0#32)
      (fun st' => P st'.ms ∧ st'.leak = T) st) :
    ∀ (Lrem : LeakTrace 32), T = st.leak ++ Lrem →
    ∀ (c : BioCoreState) (sh : BioSharedState),
      BioKrakenRelScratch 0 img 0#32 c sh st.ms →
      EcdhImemLoaded sh.imems →
      EcdhDmemDom st.ms.data.dmem →
      isValidEcdhPc c.pc = true →
      EcdhPureLeakOk Lrem →
      StartsWithFetchOrNil Lrem ∧
      ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (ks₁ : MachineState 32),
        (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak Lrem).length →
          EcdhExec c sh clks c₁ sh₁ [] (fetchPcsOfLeak Lrem) (obsTraceOfLeak Lrem)) ∧
        BioKrakenRelScratch 0 img 0#32 c₁ sh₁ ks₁ ∧
        P ks₁ ∧ EcdhDmemDom ks₁.data.dmem ∧ EcdhImemLoaded sh₁.imems ∧
        sh₁.fifos = sh.fifos ∧ sh₁.gpio = sh.gpio ∧
        sh₁.eventBits = sh.eventBits ∧ sh₁.fifoEvents = sh.fifoEvents ∧
        sh₁.filter = sh.filter ∧ sh₁.irqCfg = sh.irqCfg := by
  induction hevT with
  | done st hdone =>
    intro Lrem hTeq c sh hrel him hdom _ _
    have hLnil : Lrem = [] := by
      have h1 := hdone.2; rw [hTeq] at h1
      exact List.append_right_eq_self.mp h1.symm
    subst hLnil
    refine ⟨Or.inl rfl, c, sh, st.ms, fun clks hcl => ?_, hrel, hdone.1, hdom, him,
      rfl, rfl, rfl, rfl, rfl, rfl⟩
    cases clks with
    | nil => exact EcdhExec.refl him
    | cons _ _ => simp [fetchPcsOfLeak] at hcl
  | step st mid_p hstep hrest ih =>
    intro Lrem hTeq c sh hrel him hdom hvalPc hlokR
    rcases st with ⟨ks, tr⟩
    have hstep1 : byteStep1 Config.rv32imc img 0#32 ks
        (fun ms' => mid_p ⟨ms', tr ++ byteStepDelta Config.rv32imc CtProfile.bao1x img 0#32 ks⟩) :=
      hstep
    obtain ⟨ks1', hr1, hmid1⟩ := byteStepCT_step_exists hstep
    have hin : pcInImage 0#32 img.size ks.pc := pcInImage_of_valid hszImg hrel hvalPc
    obtain ⟨sz, ins, hfd, _, _⟩ := fetchDecode_some_of_byteStepRel_inImage hin hr1
    obtain ⟨Ltail, hTtail, _, _⟩ := eventually_byteStepCT_leak_decomp (hrest _ hmid1)
    have hLremEq : Lrem = byteStepDelta Config.rv32imc CtProfile.bao1x img 0#32 ks ++ Ltail := by
      rw [hTeq, List.append_assoc] at hTtail
      exact List.append_cancel_left hTtail
    subst hLremEq
    obtain ⟨hlokΔ, hlokTail⟩ := ecdhPureLeakOk_of_append hlokR
    have hpcSw : ks.pc.toBitVec.setWidth 32 = c.pc := by
      rw [hrel.pcEq, Int64.toBitVec_ofBitVec]; wnf_omega
    have hpcEven : c.pc &&& ~~~1#32 = c.pc := by have := hrel.pcEven; wnf_omega
    have hpPure : isPureEcdhPc c.pc = true := by
      unfold byteStepDelta at hlokΔ; rw [hfd, hpcSw] at hlokΔ; exact hlokΔ.1
    obtain ⟨hevenPc, hlt, _, d, hdec, _, href, hpure, hextra, _, hnq1, hmemD, hint, hbr, hpcEnd⟩ :=
      ecdh_purePc_meta him hpPure
    have hsim := stepCore_simulates_byteStep1_scratch (env := { quantum := false, clkCount :=
      0#30 })
      hrel hin hstep1 (by rw [hdec]; exact hpure)
    rcases hstep0 : stepCore 0 c sh { quantum := false, clkCount :=
      0#30 } with ⟨cNext, shNext, stNext⟩
    dsimp only at hsim
    rw [hstep0] at hsim
    obtain ⟨hst0, hfifos, hgpio, hevBits, hfev, hflt, hirq, hotherIm, _, ks', hdomEq, hrel',
      hMid'⟩ := hsim
    have hEv' := hrest _ hMid'
    have hdom' : EcdhDmemDom ks'.data.dmem := fun a ha => hdom a ((hdomEq a).mp ha)
    have hmatch : d.size = sz ∧ d.instr = ins :=
      fetchDecode_eq_of_imem hszImg hu16Img hrel him hin hdec hfd
    have hfd' : fetchDecode Config.rv32imc img 0#32 ks.pc = some (d.size, d.instr) := by
      rw [hmatch.1, hmatch.2]; exact hfd
    have hImExt := pureStep_preserves_imem_ext hrel him hextra hint (by rwa [hpcEven])
      hfd' hlokΔ { quantum := false, clkCount := 0#30 }
    rw [hstep0] at hImExt
    obtain ⟨him', hext⟩ := hImExt
    have hNextValid : isValidEcdhPc cNext.pc = true := by
      cases hEv' with
      | done _ hd' =>
        have hks'Pc : ks'.pc.toBitVec.setWidth 32 = cNext.pc := by
          rw [hrel'.pcEq, Int64.toBitVec_ofBitVec]; wnf_omega
        rw [← hks'Pc]; exact hend ks' hd'.1
      | step _ mid_p' hstep' hrest' =>
        obtain ⟨ms2, hr', hmid'⟩ := byteStepCT_step_exists hstep'
        obtain ⟨L2, hT2, _, _⟩ := eventually_byteStepCT_leak_decomp (hrest' _ hmid')
        have hLtailDecomp : Ltail =
            byteStepDelta Config.rv32imc CtProfile.bao1x img 0#32 ks' ++ L2 := by
          dsimp only at hT2
          rw [hTeq, ← List.append_assoc, List.append_assoc (tr ++ _)] at hT2
          exact List.append_cancel_left hT2
        by_cases hin' : pcInImage 0#32 img.size ks'.pc
        · obtain ⟨sz', _, hfd2, _, _⟩ := fetchDecode_some_of_byteStepRel_inImage hin' hr'
          have hks'Pc : ks'.pc.toBitVec.setWidth 32 = cNext.pc := by
            rw [hrel'.pcEq, Int64.toBitVec_ofBitVec]; wnf_omega
          rw [hLtailDecomp] at hlokTail
          have hlokΔ' := (ecdhPureLeakOk_of_append hlokTail).1
          unfold byteStepDelta at hlokΔ'; rw [hfd2, hks'Pc] at hlokΔ'
          dsimp only [EcdhPureLeakOk] at hlokΔ'
          have hp' : isPureEcdhPc cNext.pc = true := hlokΔ'.1
          unfold isPureEcdhPc at hp'
          exact ((Bool.and_eq_true _ _).mp hp').1
        · have hstuck : ∀ (stA : MachineStateCT 32),
              Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img 0#32)
                (fun st' => P st'.ms ∧ st'.leak = T) stA →
              ¬ pcInImage 0#32 img.size stA.ms.pc →
              ∃ ksEnd, P ksEnd ∧ ksEnd.pc = stA.ms.pc := by
            intro stA hevA
            induction hevA with
            | done s hdA => intro _; exact ⟨s.ms, hdA.1, rfl⟩
            | step s mpA hsA _ ihA =>
              intro hni
              obtain ⟨msA, hrA, hmA⟩ := byteStepCT_step_exists hsA
              have heqA : msA = s.ms := by
                unfold byteStepRel stepB at hrA
                simp only [hni, ↓reduceIte] at hrA
                cases hrA; rfl
              obtain ⟨ksEnd, hPEnd, hpcEndA⟩ := ihA _ hmA (heqA ▸ hni)
              exact ⟨ksEnd, hPEnd, by rw [hpcEndA, heqA]⟩
          obtain ⟨ksEnd, hPEnd, hpcEndA⟩ := hstuck _ (hrest _ hMid') hin'
          have hvEnd := hend ksEnd hPEnd
          have hks'Pc : ks'.pc.toBitVec.setWidth 32 = cNext.pc := by
            rw [hrel'.pcEq, Int64.toBitVec_ofBitVec]; wnf_omega
          rw [← hks'Pc, ← hpcEndA]; exact hvEnd
    obtain ⟨hHeadTail, c₁, sh₁, ks₁, hExecTail, hrel₁, hP₁, hdom₁, him₁,
      hfifos₁, hgpio₁, hev₁, hfev₁, hflt₁, hirq₁⟩ :=
      ih ⟨ks', tr ++ byteStepDelta Config.rv32imc CtProfile.bao1x img 0#32 ks⟩ hMid'
        Ltail (by rw [hTeq, List.append_assoc]) cNext shNext hrel' him' hdom' hNextValid hlokTail
    have hObs1 := memAccessOfLeakEvents_op_eq hrel hpure (by rwa [hpcEven]) hint hfd'
    obtain ⟨hmaEq, tail, hΔEq, hTailCases⟩ := hObs1
    have hΔEq' : byteStepDelta Config.rv32imc CtProfile.bao1x img 0#32 ks =
        .fetch c.pc d.size :: tail := by rwa [hpcSw] at hΔEq
    have hFpcs : fetchPcsOfLeak (byteStepDelta Config.rv32imc CtProfile.bao1x img 0#32 ks ++
      Ltail) =
        c.pc :: fetchPcsOfLeak Ltail := by
      rw [fetchPcsOfLeak_append, hΔEq']
      rcases hTailCases with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨e, rfl, hnf, _, _⟩
      · rfl
      · rfl
      · rfl
      · cases e <;> first | rfl | cases hnf
    have hObsEq : obsTraceOfLeak (byteStepDelta Config.rv32imc CtProfile.bao1x img 0#32 ks ++
      Ltail) =
        { pc := c.pc, memAccess := bioCoreMemAccess 0 c sh, status := some .stepped } ::
          obsTraceOfLeak Ltail := by
      rw [obsTraceOfLeak_append_step hΔEq' hHeadTail hTailCases, ← hmaEq]
    refine ⟨Or.inr ⟨c.pc, d.size, tail ++ Ltail, by rw [hΔEq']; rfl⟩,
      c₁, sh₁, ks₁, fun clks hcl => ?_, hrel₁, hP₁, hdom₁, him₁,
      hfifos₁.trans hfifos, hgpio₁.trans hgpio, hev₁.trans hevBits,
      hfev₁.trans hfev, hflt₁.trans hflt, hirq₁.trans hirq⟩
    cases clks with
    | nil => rw [hFpcs] at hcl; simp at hcl
    | cons clk restClks =>
      rw [hFpcs] at hcl
      have hRestLen : restClks.length = (fetchPcsOfLeak Ltail).length := Nat.succ.inj hcl
      have hEnvIrrel : stepCore 0 c sh { quantum := false, clkCount := clk } =
          (cNext, shNext, stNext) :=
        (stepCore_env_irrelevant_of_pureRv32eScratch 0 c sh _ _ hrel.notTrapped hrel.noPending
          (by rwa [hpcEven]) hpure).trans hstep0
      have hPreAll : ∀ env : BioCoreEnv, StepPrecondStream 0 c sh env :=
        pureStep_stepPrecondStream hrel him hpcEven hdec href hextra hnq1 hbr hpcEnd hfd' hlokΔ
      have hNextLt : cNext.pc.toNat < 3054 := by
        unfold isValidEcdhPc at hNextValid
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hNextValid; omega
      have hExact1 := pureStep_exactCyclePrecond him (hPreAll _).1 hpcEven hdec hextra hbr
        (by rw [hEnvIrrel]; exact noQuantaRdAt_of_validPc him hNextValid)
      have hImg1 := pureStep_imgMatchesStep him hevenPc hlt hpcEnd hNextLt hdec
      have hIo1 : CoreIoExec 0 c sh [clk] cNext shNext [] [c.pc] :=
        { run_eq := by simp [nonQuantumEnvs, bioCoreSteps, hEnvIrrel]
        , pcs_len := rfl
        , pcs_at := fun k hk => by
            have hk0 : k = 0 := by simp at hk; omega
            subst hk0; rfl
        , prefix_safe := fun k hk => by
            have hk0 : k = 0 := by simp at hk; omega
            subst hk0
            refine ⟨hrel.notTrapped, ?_, bioCoreGpioIrrel_of_pure hrel.notTrapped hrel.noPending
              (by rwa [hpcEven]) hpure⟩
            unfold NoQuantumAccess isWaitingQuantum
            rw [stepCore_env_irrelevant_of_pureRv32eScratch 0 c sh {}
              { quantum := false, clkCount := 0#30 } hrel.notTrapped hrel.noPending
              (by rwa [hpcEven]) hpure, hstep0, hst0]
        , comm_eq := ⟨hfifos, hevBits, hfev, hext, hflt, hirq⟩
        , gpio_eq := hgpio
        , other_imem_eq := hotherIm }
      have hExec1 := EcdhExec.single hIo1 him him' hPreAll hpcEven rfl
        (by rw [hEnvIrrel]; exact hst0) hExact1 hImg1
      rw [hFpcs, hObsEq]
      exact hExec1.trans (hExecTail restClks hRestLen)

/-- **Master Pure-Kraken Bridge (`ecdhExec_of_eventually_pred`):**
lifts ANY `Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)` theorem (including
all 9 landed `P256.Subr` kernels and all pure subroutines) directly into `EcdhExec`, preserving
`BioKrakenRelScratch`, `EcdhDmemDom`, `EcdhImemLoaded`, exact `bioCoreObsTrace`,
`StepPrecondStream`, and `ExactCycleStepPrecond` + `ImgMatchesStep`! -/
theorem ecdhExec_of_eventually_pred
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {P : MachineState 32 → Prop} {L : LeakTrace 32}
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (him₀ : EcdhImemLoaded sh₀.imems)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem)
    (hstartPc : isValidEcdhPc c₀.pc = true)
    (hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => P st.ms ∧ st.leak = [] ++ L) ⟨ks₀, []⟩)
    (hlok : EcdhPureLeakOk L)
    (hend : ∀ ks, P ks → isValidEcdhPc (ks.pc.toBitVec.setWidth 32) = true) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (ks₁ : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak L).length →
        EcdhExec c₀ sh₀ clks c₁ sh₁ [] (fetchPcsOfLeak L) (obsTraceOfLeak L)) ∧
      BioKrakenRelScratch 0 ecdhImg 0#32 c₁ sh₁ ks₁ ∧
      P ks₁ ∧
      EcdhDmemDom ks₁.data.dmem ∧
      EcdhImemLoaded sh₁.imems ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.gpio = sh₀.gpio ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents ∧
      sh₁.filter = sh₀.filter ∧ sh₁.irqCfg = sh₀.irqCfg :=
  (ecdhExec_of_eventually_pred_aux ecdhImg_size
    (fun k hk => readU16LE_bioHalfwordsToBytes_pub p256_ecdh_1core.textHalfwords k
      (by rw [ecdhTextHws_length]; exact hk))
    hend ⟨ks₀, []⟩ ([] ++ L) hev L rfl c₀ sh₀ hrel₀ him₀ hdom₀ hstartPc hlok).2

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio
