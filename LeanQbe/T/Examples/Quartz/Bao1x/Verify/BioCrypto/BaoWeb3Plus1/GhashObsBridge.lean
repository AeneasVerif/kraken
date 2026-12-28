/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1.GhashObsSpans
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 3 GHASH Full-Job BDMA Observation Bridge (`BaoWeb3Plus1.GhashObsBridge`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective

@[expose] public section

/-! ## 1. Secret-Independent Expected `(pc, bdmaBusAddr?, status)` Traces -/

noncomputable def ghashBootBdmaObs (cfg : FilterConfig) : List BioObsEvent :=
  bdmaObsOfExtLeak cfg (extBusLeak bootLeak)

noncomputable def ghashSetKeyBdmaObs (cfg : FilterConfig) : List BioObsEvent :=
  bdmaObsOfExtLeak cfg (extBusLeak pollGotCmdLeak) ++
  [{ pc := 0x26#32, memAddr? := none, status := .stepped }] ++
  bdmaObsOfExtLeak cfg (extBusLeak dispatchSetKeyLeak) ++
  [{ pc := 0x82#32, memAddr? := none, status := .stepped }] ++
  bdmaObsOfExtLeak cfg (extBusLeak rebuildTablesCoreLeak) ++
  [{ pc := 0xac#32, memAddr? := none, status := .stepped }] ++
  bdmaObsOfExtLeak cfg (extBusLeak (rebuildEpilogueLeak true)) ++
  bdmaObsOfExtLeak cfg (extBusLeak resetAndStoreTagYLeak) ++
  [{ pc := 0x58#32, memAddr? := none, status := .stepped }] ++
  bdmaObsOfExtLeak cfg (extBusLeak finishOkPreAckLeak) ++
  bdmaObsOfExtLeak cfg (extBusLeak commitAckLoopLeak)

noncomputable def ghashUpdateBdmaObs (cfg : FilterConfig) (dmaBase : BitVec 32)
    (n : Nat) (resetY : Bool) : List BioObsEvent :=
  bdmaObsOfExtLeak cfg (extBusLeak pollGotCmdLeak) ++
  [{ pc := 0x26#32, memAddr? := none, status := .stepped }] ++
  bdmaObsOfExtLeak cfg (extBusLeak (dispatchGhashValLeak false false)) ++
  bdmaObsOfExtLeak cfg (ghashBodyExtLeak dmaBase n resetY) ++
  [{ pc := 0x58#32, memAddr? := none, status := .stepped }] ++
  bdmaObsOfExtLeak cfg (extBusLeak finishOkPreAckLeak) ++
  bdmaObsOfExtLeak cfg (extBusLeak commitAckLoopLeak)

noncomputable def ghashOneShotBdmaObs (cfg : FilterConfig) (dmaBase : BitVec 32)
    (n : Nat) (reloadH resetY : Bool) : List BioObsEvent :=
  bdmaObsOfExtLeak cfg (extBusLeak pollGotCmdLeak) ++
  [{ pc := 0x26#32, memAddr? := none, status := .stepped }] ++
  bdmaObsOfExtLeak cfg (extBusLeak (dispatchGhashValLeak true reloadH)) ++
  (if reloadH then
    [{ pc := 0x82#32, memAddr? := none, status := .stepped }] ++
    bdmaObsOfExtLeak cfg (extBusLeak rebuildTablesCoreLeak) ++
    [{ pc := 0xac#32, memAddr? := none, status := .stepped }] ++
    bdmaObsOfExtLeak cfg (extBusLeak (rebuildEpilogueLeak false))
   else []) ++
  bdmaObsOfExtLeak cfg (ghashBodyExtLeak dmaBase n resetY) ++
  [{ pc := 0x58#32, memAddr? := none, status := .stepped }] ++
  bdmaObsOfExtLeak cfg (extBusLeak finishOkPreAckLeak) ++
  bdmaObsOfExtLeak cfg (extBusLeak commitAckLoopLeak)

end

/-! ## 2. Private Snapshot, Step Composition & Epilogue Helpers -/

private noncomputable abbrev obsL (cfg : FilterConfig) (L : LeakTrace 32) :=
  bdmaObsOfExtLeak cfg (extBusLeak L)
private abbrev clkO (pc : BitVec 32) : List BioObsEvent :=
  [{ pc := pc, memAddr? := none, status := .stepped }]
private abbrev bSteps (c : BioCoreState) (sh : BioSharedState) (ks : List (BitVec 30)) :=
  bioCoreSteps 3 c sh (nonQuantumEnvs ks)
private noncomputable abbrev bObs (c : BioCoreState) (sh : BioSharedState)
    (ks : List (BitVec 30)) := bioBdmaObsList 3 c sh ks
private abbrev kRel (c : BioCoreState) (sh : BioSharedState) (ks : MachineState 32) :=
  BioKrakenRelScratch 3 ghashImg 0#32 c sh ks

private theorem bSteps_append (c : BioCoreState) (sh : BioSharedState) (a b : List (BitVec 30)) :
    bSteps c sh (a ++ b) = let p := bSteps c sh a
    bSteps p.1 p.2 b := by
  simp [bSteps, nonQuantumEnvs, bioCoreSteps_append]

private theorem bObs_append (c : BioCoreState) (sh : BioSharedState) (a b : List (BitVec 30)) :
    bObs c sh (a ++ b) = bObs c sh a ++ let p := bSteps c sh a
    bObs p.1 p.2 b :=
  bioBdmaObsList_append 3 c sh a b

private noncomputable def obsRegsOfCore (c : BioCoreState) : RegFile 32 :=
  { X1 := c.regs.get .x1, X2 := c.regs.get .x2, X3 := c.regs.get .x3, X4 := c.regs.get .x4,
    X5 := c.regs.get .x5, X6 := c.regs.get .x6, X7 := c.regs.get .x7, X8 := c.regs.get .x8,
    X9 := c.regs.get .x9, X10 := c.regs.get .x10, X11 := c.regs.get .x11, X12 := c.regs.get .x12,
    X13 := c.regs.get .x13, X14 := c.regs.get .x14, X15 := c.regs.get .x15,
    X26 := c.gpioMask, X27 := c.eventMask }

private theorem obsRegsOfCore_lt16 (c : BioCoreState) (r : Reg) (hr : r.toNat < 16) :
    (obsRegsOfCore c).get r = c.regs.get r := by
  cases r <;> first | rfl | exact absurd hr (by decide)

private noncomputable def obsSnap (sh : BioSharedState) (dmaBase : BitVec 32)
    (dmaWords : List (BitVec 32)) : GhashMemState where
  sram := sramOfShared sh
  mbCmd := mbCmdOfShared sh
  mbAck? := none
  mbBody := mbBodyOfShared sh
  dmaBase := dmaBase
  dmaWords := dmaWords

private theorem obsMkRel {c : BioCoreState} {sh : BioSharedState}
    {pc : Nat} {dmaBase : BitVec 32} {dmaWords : List (BitVec 32)}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hpcLt : pc < 2 ^ 32) (hpcEv : pc % 2 = 0)
    (him : GhashCore3ImemLoaded sh.imems) (hcfg : Ifram0Window0Config sh.filter)
    (hdma : GhashDmaValid sh.filter dmaBase dmaWords)
    (hdmaAg : ∀ (i : Nat) (hi : i < dmaWords.length),
      sh.extMem.readWord ((dmaBase + BitVec.ofNat 32 (4 * i)).extractLsb' 2 30) = dmaWords[i]) :
    kRel c sh ⟨⟨obsRegsOfCore c, mkGhashMem (obsSnap sh dmaBase dmaWords), {}⟩,
      Int64.ofNat pc⟩ := by
  have hinv := mkGhashMem_invariants hcfg (obsSnap sh dmaBase dmaWords) hdma
  refine ⟨⟨hnt, hnp, ?_, hpc.symm ▸ (int64_ofNat_zx pc hpcLt).symm, obsRegsOfCore_lt16 c,
    bioMemAgrees_mkGhashMem hcfg _ hdma (fun _ => rfl) rfl (fun _ h => nomatch h) (fun _ => rfl)
      hdmaAg,
    hinv.1, ghashCodeMatchesImage him, fun a ha => by simpa [ghashImg_size] using hinv.2.1 a ha⟩,
    rfl, rfl⟩
  rw [hpc]
  simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpcLt, Nat.testBit_zero,
    decide_eq_false_iff_not]
  omega

private theorem obsReadbackPc {c : BioCoreState} {sh : BioSharedState} {d : MachineData 32}
    {pc : Nat} (hpcLt : pc < 2 ^ 32) (hrel : kRel c sh ⟨d, Int64.ofNat pc⟩) :
    c.pc = BitVec.ofNat 32 pc := by
  have h := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) hrel.pcEq
  dsimp only at h
  rw [int64_ofNat_sw32 pc hpcLt,
    show (Int64.ofBitVec (c.pc.zeroExtend 64)).toBitVec.setWidth 32 = c.pc by wnf_omega] at h
  exact h.symm

private theorem obsSplit2 {α : Type} (xs : List α) (a b : Nat) (h : xs.length = a + b) :
    ∃ x1 x2, xs = x1 ++ x2 ∧ x1.length = a ∧ x2.length = b :=
  ⟨xs.take a, xs.drop a, (List.take_append_drop a xs).symm, by grind, by grind⟩

private theorem obsSplit1 {α : Type} (xs : List α) (h : xs.length = 1) : ∃ x, xs = [x] := by
  cases xs with
  | nil => simp at h
  | cons x t =>
    cases t with
    | nil => exact ⟨x, rfl⟩
    | cons _ _ => simp at h

private theorem obs_emptyDma_ok {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg) :
    GhashDmaValid cfg 0x50000080#32 [] := by
  refine ⟨by decide, by decide, ?_⟩
  have := hcfg.2.2.1
  unfold ifram0Window0End
  simp only [BitVec.toNat_ofNat, List.length_nil, Nat.mul_zero, Nat.add_zero]
  omega

/-- Compact one-shot wrapper combining `bioCoreExec3_of_ctReach` + `ctReach_bioBdmaObsList`. -/
private theorem step_ct_obs {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs₀ : RegFile 32} {m₀ : GhashMemState} {csrs : CsrFile 32} {pc₀ : Int64}
    {ks₁ : MachineState 32} {L : LeakTrace 32}
    (him : GhashCore3ImemLoaded sh₀.imems) (hcfg : Ifram0Window0Config sh₀.filter)
    (hdma : GhashDmaValid sh₀.filter m₀.dmaBase m₀.dmaWords)
    (hrel : kRel c₀ sh₀ ⟨⟨regs₀, mkGhashMem m₀, csrs⟩, pc₀⟩)
    (hCt : CtReach ⟨⟨regs₀, mkGhashMem m₀, csrs⟩, pc₀⟩ ks₁ L) (hP : GhashPureLeak L)
    (clks : List (BitVec 30)) (hlen : clks.length = (fetchPcsOfLeak L).length) :
    ∃ c₁ sh₁, bSteps c₀ sh₀ clks = (c₁, sh₁) ∧
      sh₁.filter = sh₀.filter ∧ GhashCore3ImemLoaded sh₁.imems ∧
      bObs c₀ sh₀ clks = obsL sh₀.filter L ∧ kRel c₁ sh₁ ks₁ := by
  obtain ⟨c₁, sh₁, hExAll, hrel₁, _, _⟩ :=
    bioCoreExec3_of_ctReach him hrel (mkGhashMem_invariants hcfg m₀ hdma).2.2.1 hCt hP
  have hEx := hExAll clks hlen
  exact ⟨c₁, sh₁, hEx.run_eq, hEx.filter_eq, hEx.imem3_ok,
    ctReach_bioBdmaObsList him hrel hCt hP clks hlen, hrel₁⟩

/-- Compact one-shot wrapper combining `bioCoreExec3_cmv_x31` + `cmv_x31_bioBdmaObs`. -/
private theorem step_cmv_obs {c : BioCoreState} {sh : BioSharedState}
    {regs : RegFile 32} {dmem : Mem 32} {csrs : CsrFile 32} {pc : Nat} {rd : Reg}
    (clk : BitVec 30) (hmem : pc ∈ ghashValidPcs) (him : GhashCore3ImemLoaded sh.imems)
    (hrel : kRel c sh ⟨⟨regs, dmem, csrs⟩, Int64.ofNat pc⟩)
    (hdecOp : bioDecode (readU16LE ghashImg pc) (readU32LE ghashImg pc) =
      some ⟨⟨.ADD rd .x0 .x31⟩, 2, .x0, .x31, true, true, some rd⟩)
    (hlt : pc + 2 < 706 := by decide) (hev : pc % 2 = 0 := by decide)
    (hrd0 : rd ≠ .x0 := by decide) (hrd16 : rd.toNat < 16 := by decide) :
    ∃ c₁, bSteps c sh [clk] = (c₁, sh) ∧ bObs c sh [clk] = clkO (BitVec.ofNat 32 pc) ∧
      kRel c₁ sh ⟨⟨regs.set rd (3#2 ++ clk), dmem, csrs⟩, Int64.ofNat (pc + 2)⟩ := by
  have hpc := obsReadbackPc (by omega) hrel
  obtain ⟨hEx, hrel₁⟩ := bioCoreExec3_cmv_x31 clk hpc hmem hlt hev hrd0 hrd16 him hrel hdecOp
  exact ⟨_, hEx.run_eq, cmv_x31_bioBdmaObs clk hpc hmem hlt hev hrd0 hrd16 him hrel hdecOp, hrel₁⟩

private theorem obs_poll_clk26_bdmaObs {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {jobs lastAck dmaBase : BitVec 32} {ws : List (BitVec 32)}
    (hPoll : GhashCore3AtPoll c₀ sh₀ jobs lastAck) (hNew : mbCmdOfShared sh₀ ≠ lastAck)
    (hdma : GhashDmaValid sh₀.filter dmaBase ws)
    (hdmaAg : ∀ (i : Nat) (hi : i < ws.length),
      sh₀.extMem.readWord ((dmaBase + BitVec.ofNat 32 (4 * i)).extractLsb' 2 30) = ws[i])
    (clks : List (BitVec 30)) (hl : clks.length = (fetchPcsOfLeak pollGotCmdLeak).length + 1) :
    let m0 := obsSnap sh₀ dmaBase ws
    let rA := (((obsRegsOfCore c₀).set .x13 0x50000000#32).set .x15 (m0.sram ⟨11,
      by decide⟩)).set .x14 m0.mbCmd
    let mA := { m0 with sram := wordArrSet m0.sram ⟨4, by decide⟩ m0.mbCmd }
    ∃ (clkB : BitVec 30), ∃ cB1 shB1, bSteps c₀ sh₀ clks = (cB1, shB1) ∧
      shB1.filter = sh₀.filter ∧ GhashCore3ImemLoaded shB1.imems ∧
      bObs c₀ sh₀ clks = obsL sh₀.filter pollGotCmdLeak ++ clkO 0x26#32 ∧
      kRel cB1 shB1 ⟨⟨rA.set .x12 (3#2 ++ clkB), mkGhashMem mA, {}⟩, Int64.ofNat 0x28⟩ ∧
      (rA.set .x12 (3#2 ++ clkB)).get .x2 = 0x02D0#32 ∧
      (rA.set .x12 (3#2 ++ clkB)).get .x13 = 0x50000000#32 := by
  obtain ⟨cA, cB, rfl, hlA, hlB⟩ := obsSplit2 clks _ 1 hl
  obtain ⟨clkB, rfl⟩ := obsSplit1 cB hlB
  rcases hPoll with ⟨hnt, hnp, hpc, hsp, him, hcfg, _, hlack⟩
  let m0 := obsSnap sh₀ dmaBase ws
  have hrel0 := obsMkRel hnt hnp hpc (by decide) (by decide) him hcfg hdma hdmaAg
  obtain ⟨hCtA, hPA⟩ :=
    obs_poll_got_cmd_ct_spec hcfg (regs := obsRegsOfCore c₀) (m := m0) (csrs := {})
      hdma (by rw [obsRegsOfCore_lt16 _ .x2 (by decide), hsp])
      (by
        change mbCmdOfShared sh₀ ≠ sramOfShared sh₀ ⟨11, by decide⟩
        rwa [hlack])
  obtain ⟨cA1, shA1, hRunA, hFltA, hImA, hObsA, hrelA⟩ :=
    step_ct_obs him hcfg hdma hrel0 hCtA hPA cA hlA
  obtain ⟨cB1, hRunB, hObsB, hrelB⟩ :=
    step_cmv_obs clkB dec_0x26.2 hImA hrelA ghashClkBioDecode_all.1
  exact ⟨clkB, cB1, shA1, by rw [bSteps_append, hRunA, hRunB], hFltA, hImA,
    by rw [bObs_append, hRunA, hObsA, hObsB], hrelB,
    by simp [obsRegsOfCore_lt16 _ .x2 (by decide), hsp], by simp⟩

private theorem obs_rebuild_with_clks_bdmaObs {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs₀ : RegFile 32} {m₀ : GhashMemState} {h : BioWords4}
    (him₀ : GhashCore3ImemLoaded sh₀.imems) (hcfg₀ : Ifram0Window0Config sh₀.filter)
    (hdma₀ : GhashDmaValid sh₀.filter m₀.dmaBase m₀.dmaWords)
    (hsp : regs₀.get .x2 = 0x02D0#32) (ha3 : regs₀.get .x13 = 0x50000000#32)
    (hH : (m₀.mbBody ⟨5, by decide⟩, m₀.mbBody ⟨6, by decide⟩, m₀.mbBody ⟨7, by decide⟩,
      m₀.mbBody ⟨8, by decide⟩) = h)
    (hrel₀ : kRel c₀ sh₀ ⟨⟨regs₀, mkGhashMem m₀, {}⟩, Int64.ofNat 0x82⟩)
    (clks : List (BitVec 30))
    (hl : clks.length = 1 + (fetchPcsOfLeak rebuildTablesCoreLeak).length + 1) :
    ∃ (clk2 : BitVec 30) (c₁ : BioCoreState) (sh₁ : BioSharedState)
      (regsE : RegFile 32) (sramE : Fin 844 → BitVec 32),
      bSteps c₀ sh₀ clks = (c₁, sh₁) ∧ sh₁.filter = sh₀.filter ∧
      GhashCore3ImemLoaded sh₁.imems ∧
      bObs c₀ sh₀ clks = clkO 0x82#32 ++ obsL sh₀.filter rebuildTablesCoreLeak ++ clkO 0xac#32 ∧
      kRel c₁ sh₁ ⟨⟨regsE.set .x15 (3#2 ++ clk2), mkGhashMem { m₀ with sram := sramE }, {}⟩,
        Int64.ofNat 0xae⟩ ∧
      SramHasShoupTables sramE (words4ToBv128 h) ∧ regsE.get .x2 = 0x02D0#32 ∧
      (∀ i : Fin 844, (i.val < 6 ∧ i.val ≠ 3) ∨ i.val = 10 ∨ i.val = 11 → sramE i = m₀.sram i) := by
  obtain ⟨c12, cF, rfl, hl12, hlF⟩ := obsSplit2 clks _ 1 hl
  obtain ⟨cD, cE, rfl, hlD, hlE⟩ := obsSplit2 c12 1 _ hl12
  obtain ⟨clk1, rfl⟩ := obsSplit1 cD hlD
  obtain ⟨clk2, rfl⟩ := obsSplit1 cF hlF
  obtain ⟨c1, hR1, hO1, hrel1⟩ :=
    step_cmv_obs clk1 dec_0x82.2 him₀ hrel₀ ghashClkBioDecode_all.2.2.1
  obtain ⟨regsE, sramE, hCtE, hTabsE, hspE, hFrSE, hPE⟩ :=
    obs_rebuild_tables_core_ct_spec hcfg₀ (regs := regs₀.set .x15 (3#2 ++ clk1)) (m := m₀)
      (csrs := {}) hdma₀ (by simp [hsp]) (by simp [ha3])
      (hH.trans (bv128ToWords4_words4ToBv128 h).symm)
  obtain ⟨cE1, shE1, hRE, hFltE, hImE, hOE, hrelE⟩ :=
    step_ct_obs him₀ hcfg₀ hdma₀ hrel1 hCtE hPE cE hlE
  obtain ⟨c2, hR2, hO2, hrel2⟩ :=
    step_cmv_obs clk2 dec_0xac.2 hImE hrelE ghashClkBioDecode_all.2.2.2
  exact ⟨clk2, c2, shE1, regsE, sramE,
    by rw [bSteps_append, bSteps_append, hR1, hRE, hR2], hFltE, hImE,
    by rw [bObs_append, bObs_append, bSteps_append, hR1, hRE, hO1, hOE, hO2],
    hrel2, hTabsE, hspE, hFrSE⟩

private theorem obs_finish_ok_and_ack_bdmaObs {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs₀ : RegFile 32} {m₀ : GhashMemState} {csrs : CsrFile 32}
    (him₀ : GhashCore3ImemLoaded sh₀.imems) (hcfg₀ : Ifram0Window0Config sh₀.filter)
    (hdma₀ : GhashDmaValid sh₀.filter m₀.dmaBase m₀.dmaWords)
    (hsp : regs₀.get .x2 = 0x02D0#32) (ha3 : regs₀.get .x13 = 0x50000000#32)
    (hrel₀ : kRel c₀ sh₀ ⟨⟨regs₀, mkGhashMem m₀, csrs⟩, Int64.ofNat 0x58⟩)
    (clks : List (BitVec 30))
    (hlen : clks.length =
      1 + (fetchPcsOfLeak finishOkPreAckLeak).length + (fetchPcsOfLeak commitAckLoopLeak).length) :
    bObs c₀ sh₀ clks = clkO 0x58#32 ++ obsL sh₀.filter finishOkPreAckLeak ++
      obsL sh₀.filter commitAckLoopLeak ∧
    mbCmdOfShared (bSteps c₀ sh₀ clks).2 = m₀.mbCmd := by
  obtain ⟨c01, tail2, rfl, hl01, hl2⟩ := obsSplit2 clks _ _ hlen
  obtain ⟨c0, mid1, rfl, hl0, hl1⟩ := obsSplit2 c01 1 _ hl01
  obtain ⟨clk0, rfl⟩ := obsSplit1 c0 hl0
  obtain ⟨c1, hR0, hO0, hrel1⟩ :=
    step_cmv_obs clk0 dec_0x58.2 him₀ hrel₀ ghashClkBioDecode_all.2.1
  let regs1 := regs₀.set .x14 (3#2 ++ clk0)
  obtain ⟨regs2, hCt2, _, ha3_2, hP2⟩ :=
    obs_finish_ok_pre_ack_ct_spec hcfg₀ (regs := regs1) (m := m₀) (csrs := csrs) hdma₀
      (by simp [regs1, hsp]) (by simp [regs1, ha3])
  obtain ⟨c2, sh2, hR2, hFlt2, hIm2, hO2, hrel2⟩ :=
    step_ct_obs him₀ hcfg₀ hdma₀ hrel1 hCt2 hP2 mid1 hl1
  have hcfg2 : Ifram0Window0Config sh2.filter := hFlt2 ▸ hcfg₀
  have hdma2 : GhashDmaValid sh2.filter m₀.dmaBase m₀.dmaWords := hFlt2 ▸ hdma₀
  let sram2 :=
    wordArrSet (wordArrSet m₀.sram ⟨10, by decide⟩ (m₀.sram ⟨10, by decide⟩ + 1#32))
      ⟨11, by decide⟩ (m₀.sram ⟨4, by decide⟩)
  let body2 := wordArrSet (wordArrSet (wordArrSet (wordArrSet m₀.mbBody
    ⟨13, by decide⟩ (regs1.get .x14 - m₀.sram ⟨2, by decide⟩))
    ⟨14, by decide⟩ (m₀.sram ⟨3, by decide⟩))
    ⟨15, by decide⟩ (m₀.sram ⟨10, by decide⟩ + 1#32)) ⟨1, by decide⟩ 0#32
  let m2pre : GhashMemState := { m₀ with sram := sram2, mbBody := body2 }
  let m2a : GhashMemState := { m2pre with mbAck? := some (mbAckOfShared sh2) }
  have h5 : 0x50005000 ≤ ifram0Window0End sh2.filter := by
    have := hcfg2.2.2.1
    unfold ifram0Window0End
    omega
  have hend : ifram0Window0End sh2.filter ≤ 0x5001F000 := by
    have := hcfg2.2.2.2.1
    unfold ifram0Window0End
    omega
  have hrel2a : kRel c2 sh2 ⟨⟨regs2, mkGhashMem m2a, csrs⟩, Int64.ofNat 0x7c⟩ := by
    have hinv := mkGhashMem_invariants hcfg2 m2a hdma2
    refine ⟨⟨hrel2.notTrapped, hrel2.noPending, hrel2.pcEven, hrel2.pcEq, hrel2.regsEq,
      bioMemAgrees_mkGhashMem hcfg2 m2a hdma2
        (fun i => bioMemAgrees_sramWord hrel2.memEq (loadInt_mkGhashMem_sram hcfg2 m2pre hdma2 i))
        (bioMemAgrees_extWord hcfg2 hrel2.memEq (by decide) (by decide) (by grind)
          (loadInt_mkGhashMem_mbCmd hcfg2 m2pre hdma2))
        (fun _ hv => Option.some.inj hv ▸ rfl)
        (fun i => bioMemAgrees_extWord hcfg2 hrel2.memEq (by grind) (by grind) (by grind)
          (loadInt_mkGhashMem_mbBody hcfg2 m2pre hdma2 i))
        (fun i hi => bioMemAgrees_extWord hcfg2 hrel2.memEq ?_ ?_ ?_
          (loadInt_mkGhashMem_dma hcfg2 m2pre hdma2 hi)),
      hinv.1, hrel2.codeEq, fun a ha => by simpa [ghashImg_size] using hinv.2.1 a ha⟩,
      hrel2.x26Eq, hrel2.x27Eq⟩
    all_goals
      have := hdma2.1
      have := hdma2.2.1
      have := hdma2.2.2
      dsimp only [m2a, m2pre] at hi ⊢
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  obtain ⟨_, hCt3, hP3⟩ :=
    obs_commit_ack_ct_spec hcfg2 (regs := regs2) (m := m2a) (csrs := csrs) hdma2 rfl ha3_2
  obtain ⟨c3, sh3, hR3, hFlt3, _, hO3, hrel3⟩ :=
    step_ct_obs (m₀ := m2a) hIm2 hcfg2 hdma2 hrel2a hCt3 hP3 tail2 hl2
  refine ⟨by rw [bObs_append, bObs_append, bSteps_append, hR0, hR2, hO0, hO2, hO3, hFlt2], ?_⟩
  rw [bSteps_append, bSteps_append, hR0, hR2, hR3]
  exact bioMemAgrees_extWord (hFlt3 ▸ hcfg2) hrel3.memEq (by decide) (by decide)
    (by
      simp [hFlt3]
      omega)
    (loadInt_mkGhashMem_mbCmd (hFlt3 ▸ hcfg2) { m2a with mbAck? := some (regs2.get .x15) }
      (hFlt3 ▸ hdma2))

/-! ## 3. Public Full-Job `(pc, bdmaBusAddr?, status)` Observation Theorems -/

@[expose] public section

theorem ghash_core3_boot_bdmaObs {c₀ : BioCoreState} {sh₀ : BioSharedState}
    (clks : List (BitVec 30)) (hlen : clks.length = bootPcs.length)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0#32)
    (him : GhashCore3ImemLoaded sh₀.imems) (hcfg : Ifram0Window0Config sh₀.filter) :
    bioBdmaObsList 3 c₀ sh₀ clks = ghashBootBdmaObs sh₀.filter := by
  have hdma0 := obs_emptyDma_ok hcfg
  have hrel0 :=
    obsMkRel hnt hnp hpc (by decide) (by decide) him hcfg hdma0 (fun _ h => nomatch h)
  obtain ⟨hCt, hPure⟩ :=
    boot_ct_spec hcfg (regs := obsRegsOfCore c₀) (m := obsSnap sh₀ 0x50000080#32 [])
      (csrs := {}) hdma0
  exact ctReach_bioBdmaObsList him hrel0 hCt hPure clks hlen

theorem ghash_core3_setKey_bdmaObs {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {jobs lastAck : BitVec 32} {h : BioWords4}
    (clks : List (BitVec 30)) (hlen : clks.length = setKeyPcs.length)
    (hPoll : GhashCore3AtPoll c₀ sh₀ jobs lastAck) (hNew : mbCmdOfShared sh₀ ≠ lastAck)
    (hOp : mbBodyOfShared sh₀ ⟨0, by decide⟩ = 1#32) (hKey : mbHKeyOfShared sh₀ = h) :
    bioBdmaObsList 3 c₀ sh₀ clks = ghashSetKeyBdmaObs sh₀.filter ∧
    mbCmdOfShared (bioCoreSteps 3 c₀ sh₀ (nonQuantumEnvs clks)).2 = mbCmdOfShared sh₀ := by
  have hcfg := hPoll.2.2.2.2.2.1
  have hdma0 := obs_emptyDma_ok hcfg
  obtain ⟨c123456, c78, rfl, hl123456, hl78⟩ := obsSplit2 clks
    (((fetchPcsOfLeak pollGotCmdLeak).length + 1 + (fetchPcsOfLeak dispatchSetKeyLeak).length) +
      (1 + (fetchPcsOfLeak rebuildTablesCoreLeak).length + 1))
    (((fetchPcsOfLeak (rebuildEpilogueLeak true)).length +
      (fetchPcsOfLeak resetAndStoreTagYLeak).length) +
      (1 + (fetchPcsOfLeak finishOkPreAckLeak).length +
        (fetchPcsOfLeak commitAckLoopLeak).length))
    (by
      simp [hlen, setKeyPcs]
      omega)
  obtain ⟨c123, c456, rfl, hl123, hl456⟩ := obsSplit2 c123456 _ _ hl123456
  obtain ⟨cAB, cC, rfl, hlAB, hlC⟩ := obsSplit2 c123 _ _ hl123
  obtain ⟨cG, cH, rfl, hlG, hlH⟩ := obsSplit2 c78 _ _ hl78
  obtain ⟨clkB, cB1, shB1, hRunAB, hFltAB, hImAB, hObsAB, hrelB, hspB, ha3B⟩ :=
    obs_poll_clk26_bdmaObs hPoll hNew hdma0 (fun _ h => nomatch h) cAB hlAB
  have hcfgA : Ifram0Window0Config shB1.filter := hFltAB ▸ hcfg
  have hdmaA : GhashDmaValid shB1.filter 0x50000080#32 [] := hFltAB ▸ hdma0
  let m0 := obsSnap sh₀ 0x50000080#32 []
  let rA := (((obsRegsOfCore c₀).set .x13 0x50000000#32).set .x15 (m0.sram ⟨11,
    by decide⟩)).set .x14 m0.mbCmd
  let mA := { m0 with sram := wordArrSet m0.sram ⟨4, by decide⟩ m0.mbCmd }
  obtain ⟨regsC, hCtC, hspC, ha3C, hPC⟩ :=
    obs_dispatch_set_key_ct_spec hcfgA (regs := rA.set .x12 (3#2 ++ clkB)) (m := mA) (csrs := {})
      hdmaA hspB ha3B hOp
  obtain ⟨cC1, shC1, hRunC, hFltC, hImC, hObsC, hrelC1⟩ :=
    step_ct_obs hImAB hcfgA hdmaA hrelB hCtC hPC cC hlC
  let mC := { mA with
    sram := wordArrSet (wordArrSet (wordArrSet mA.sram ⟨2, by decide⟩ (3#2 ++ clkB))
      ⟨3, by decide⟩ 0#32) ⟨0, by decide⟩ 0#32 }
  obtain ⟨clkF, cF1, shF1, regsE, sramE, hRunReb, hFltF, hImF, hObsReb, hrelF, _, hspE, hFrSE⟩ :=
    obs_rebuild_with_clks_bdmaObs hImC (hFltC ▸ hcfgA) (hFltC ▸ hdmaA) hspC ha3C hKey hrelC1
      c456 hl456
  have hcfgE : Ifram0Window0Config shF1.filter := hFltF ▸ hFltC ▸ hcfgA
  have hdmaE : GhashDmaValid shF1.filter 0x50000080#32 [] := hFltF ▸ hFltC ▸ hdmaA
  let mE := { mC with sram := sramE }
  have hS0 : mE.sram ⟨0, by decide⟩ = 0#32 := hFrSE ⟨0, by decide⟩ (by decide)
  obtain ⟨regsG1, hCtG1, hspG1, ha3G1, hPG1⟩ :=
    obs_rebuild_epilogue_ct_spec hcfgE (regs := regsE.set .x15 (3#2 ++ clkF)) (m := mE)
      (csrs := {}) hdmaE (by simp [hspE])
  simp only [hS0, beq_self_eq_true, ↓reduceIte] at hCtG1 hPG1
  let mG1 := { mE with
    sram := wordArrSet sramE ⟨3, by decide⟩
      ((regsE.set .x15 (3#2 ++ clkF)).get .x15 - sramE ⟨3, by decide⟩) }
  obtain ⟨regsG2, hCtG2, hspG2, ha3G2, hPG2⟩ :=
    obs_reset_and_store_tag_y_ct_spec hcfgE (regs := regsG1) (m := mG1) (csrs := {}) hdmaE
      hspG1 ha3G1
  obtain ⟨cG1, shG1, hRunG, hFltG, hImG, hObsG, hrelG1⟩ :=
    step_ct_obs hImF hcfgE hdmaE hrelF (hCtG1.trans hCtG2) (ghashPureLeak_append hPG1 hPG2) cG
      (by rw [hlG, fetchPcsOfLeak_append, List.length_append])
  dsimp only [obsL] at hObsG
  rw [extBusLeak_append,
    bdmaObsOfExtLeak_append_of_fetch _ _ (extBusLeak resetAndStoreTagYLeak)
      (.inr ⟨0x44#32, 2, _, rfl⟩)] at hObsG
  obtain ⟨hObsH, hCmdH⟩ :=
    obs_finish_ok_and_ack_bdmaObs hImG (hFltG ▸ hcfgE) (hFltG ▸ hdmaE) hspG2 ha3G2 hrelG1 cH hlH
  refine ⟨?_, ?_⟩
  · change bObs c₀ sh₀ _ = _
    simp only [bObs_append, hRunAB, hRunC, hRunReb, hRunG, hObsAB, hObsC,
      hObsReb, hObsG, hObsH, hFltG, hFltF, hFltC, hFltAB, ghashSetKeyBdmaObs, List.append_assoc]
  · change mbCmdOfShared (bSteps c₀ sh₀ _).2 = _
    simp only [bSteps_append, hRunAB, hRunC, hRunReb, hRunG]
    exact hCmdH

theorem ghash_core3_ghash_bdmaObs {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {jobs lastAck dmaBase : BitVec 32} {h : BioWords4} {blocks : List BioWords4}
    {isOneShot reloadH resetY : Bool} (hRelImp : reloadH = true → isOneShot = true)
    (clks : List (BitVec 30))
    (hlen : clks.length =
      (if isOneShot then oneShotPcs blocks.length reloadH resetY else updatePcs blocks.length
        resetY).length)
    (hPoll : GhashCore3AtPoll c₀ sh₀ jobs lastAck) (hNew : mbCmdOfShared sh₀ ≠ lastAck)
    (hOp : mbBodyOfShared sh₀ ⟨0, by decide⟩ = if isOneShot then 3#32 else 2#32)
    (hPtr : mbBodyOfShared sh₀ ⟨2, by decide⟩ = dmaBase)
    (hNum : mbBodyOfShared sh₀ ⟨3, by decide⟩ = BitVec.ofNat 32 blocks.length)
    (hFlg0 : (mbBodyOfShared sh₀ ⟨4, by decide⟩).getLsbD 0 = resetY)
    (hFlg1 : (mbBodyOfShared sh₀ ⟨4, by decide⟩).getLsbD 1 = reloadH)
    (hnPos : 1 ≤ blocks.length) (hnLt : blocks.length < 8192)
    (hdma : GhashDmaValid sh₀.filter dmaBase (blocksToDmaWords blocks))
    (hDmaMem : ExtHasDmaBlocks sh₀ dmaBase blocks)
    (hKeyCond : if reloadH then mbHKeyOfShared sh₀ = h else GhashCore3KeyLoaded sh₀ h) :
    bioBdmaObsList 3 c₀ sh₀ clks =
      (if isOneShot then ghashOneShotBdmaObs sh₀.filter dmaBase blocks.length reloadH resetY
       else ghashUpdateBdmaObs sh₀.filter dmaBase blocks.length resetY) ∧
    mbCmdOfShared (bioCoreSteps 3 c₀ sh₀ (nonQuantumEnvs clks)).2 = mbCmdOfShared sh₀ := by
  have hcfg := hPoll.2.2.2.2.2.1
  let ws := blocksToDmaWords blocks
  have hwsLen : ws.length = 4 * blocks.length := blocksToDmaWords_length blocks
  have hfit : dmaBase.toNat + 16 * blocks.length ≤ 0x5001F000 := by
    have := hcfg.2.2.2.1
    have := hdma.2.2
    unfold ifram0Window0End at this
    rw [hwsLen] at this
    omega
  let nR := if reloadH then 1 + (fetchPcsOfLeak rebuildTablesCoreLeak).length + 1 +
    (fetchPcsOfLeak (rebuildEpilogueLeak false)).length else 0
  have hlenS : clks.length =
      (((fetchPcsOfLeak pollGotCmdLeak).length + 1 +
        (fetchPcsOfLeak (dispatchGhashValLeak isOneShot reloadH)).length) + nR) +
      ((ghashBodyPcs blocks.length resetY).length +
        (1 + (fetchPcsOfLeak finishOkPreAckLeak).length +
          (fetchPcsOfLeak commitAckLoopLeak).length)) := by
    cases isOneShot <;> cases reloadH
    all_goals simp_all [oneShotPcs, updatePcs, nR]
    all_goals omega
  obtain ⟨c123R, cDH, rfl, hl123R, hlDH⟩ := obsSplit2 clks _ _ hlenS
  obtain ⟨c123, cR, rfl, hl123, hlR⟩ := obsSplit2 c123R _ _ hl123R
  obtain ⟨cAB, cC, rfl, hlAB, hlC⟩ := obsSplit2 c123 _ _ hl123
  obtain ⟨cD, cH, rfl, hlD, hlH⟩ := obsSplit2 cDH _ _ hlDH
  obtain ⟨clkB, cB1, shB1, hRunAB, hFltAB, hImAB, hObsAB, hrelB, hspB, ha3B⟩ :=
    obs_poll_clk26_bdmaObs hPoll hNew hdma hDmaMem cAB hlAB
  have hcfgA : Ifram0Window0Config shB1.filter := hFltAB ▸ hcfg
  have hdmaA : GhashDmaValid shB1.filter dmaBase ws := hFltAB ▸ hdma
  let m0 := obsSnap sh₀ dmaBase ws
  let rA := (((obsRegsOfCore c₀).set .x13 0x50000000#32).set .x15 (m0.sram ⟨11,
    by decide⟩)).set .x14 m0.mbCmd
  let mA := { m0 with sram := wordArrSet m0.sram ⟨4, by decide⟩ m0.mbCmd }
  obtain ⟨regsC, hCtC, hspC, ha3C, hPC⟩ :=
    obs_dispatch_ghash_val_ct_spec hcfgA (regs := rA.set .x12 (3#2 ++ clkB)) (m := mA)
      (csrs := {}) (isOneShot := isOneShot) (reloadH := reloadH) (n := blocks.length)
      hdmaA hspB ha3B hOp hPtr hNum hnPos hnLt hfit hFlg1
  rw [show (isOneShot && reloadH) = reloadH by cases reloadH <;> simp_all] at hCtC
  obtain ⟨cC1, shC1, hRunC, hFltC, hImC, hObsC, hrelC1⟩ :=
    step_ct_obs hImAB hcfgA hdmaA hrelB hCtC hPC cC hlC
  have hcfgC : Ifram0Window0Config shC1.filter := hFltC ▸ hcfgA
  have hdmaC : GhashDmaValid shC1.filter dmaBase ws := hFltC ▸ hdmaA
  let mC := { mA with sram := wordArrSet (wordArrSet (wordArrSet (wordArrSet mA.sram
    ⟨2, by decide⟩ (3#2 ++ clkB)) ⟨3, by decide⟩ 0#32)
    ⟨0, by decide⟩ (BitVec.ofNat 32 blocks.length)) ⟨1, by decide⟩ dmaBase }
  have hAtFa : ∃ (cF : BioCoreState) (shF : BioSharedState) (regsF : RegFile 32)
      (sramF : Fin 844 → BitVec 32),
      bSteps cC1 shC1 cR = (cF, shF) ∧ shF.filter = shC1.filter ∧ GhashCore3ImemLoaded shF.imems ∧
      bObs cC1 shC1 cR =
        (if reloadH then clkO 0x82#32 ++ obsL shC1.filter rebuildTablesCoreLeak ++ clkO 0xac#32 ++
          obsL shC1.filter (rebuildEpilogueLeak false) else []) ∧
      kRel cF shF ⟨⟨regsF, mkGhashMem { mC with sram := sramF }, {}⟩, Int64.ofNat 0xfa⟩ ∧
      regsF.get .x2 = 0x02D0#32 ∧ regsF.get .x13 = 0x50000000#32 ∧
      SramHasShoupTables sramF (words4ToBv128 h) ∧
      sramF ⟨0, by decide⟩ = BitVec.ofNat 32 blocks.length ∧ sramF ⟨1, by decide⟩ = dmaBase := by
    cases hr : reloadH with
    | false =>
      simp only [hr, Bool.false_eq_true, ↓reduceIte] at hrelC1 hKeyCond ⊢
      obtain rfl : cR = [] := List.eq_nil_of_length_eq_zero (by simpa [nR, hr] using hlR)
      refine ⟨cC1, shC1, regsC, mC.sram, rfl, rfl, hImC, rfl, hrelC1, hspC, ha3C, ?_,
        by simp [mC], by simp [mC]⟩
      refine sramHasShoupTables_of_ge12 hKeyCond fun i hi => ?_
      have hne : ∀ k : Fin 844, k.val < 12 → i ≠ k := fun k hk h => by
        subst h
        omega
      dsimp only [mC, mA, m0, obsSnap]
      rw [wordArrSet_ne _ (hne ⟨1, by decide⟩ (by decide)),
        wordArrSet_ne _ (hne ⟨0, by decide⟩ (by decide)),
        wordArrSet_ne _ (hne ⟨3, by decide⟩ (by decide)),
        wordArrSet_ne _ (hne ⟨2, by decide⟩ (by decide)),
        wordArrSet_ne _ (hne ⟨4, by decide⟩ (by decide))]
    | true =>
      simp only [hr, ↓reduceIte] at hrelC1 hKeyCond ⊢
      obtain ⟨cReb, cREp, rfl, hlReb, hlEp⟩ := obsSplit2 cR _ _ (by simpa [nR, hr] using hlR)
      obtain ⟨clkR2, cR2, shR2, regsE, sramE, hRunReb, hFltR2, hImR2, hObsReb, hrelR2, hTabsE,
        hspE, hFrSE⟩ :=
        obs_rebuild_with_clks_bdmaObs hImC hcfgC hdmaC hspC ha3C hKeyCond hrelC1 cReb hlReb
      have hcfgE : Ifram0Window0Config shR2.filter := hFltR2 ▸ hcfgC
      have hdmaE : GhashDmaValid shR2.filter dmaBase ws := hFltR2 ▸ hdmaC
      let mE := { mC with sram := sramE }
      have hS0 : mE.sram ⟨0, by decide⟩ = BitVec.ofNat 32 blocks.length :=
        hFrSE ⟨0, by decide⟩ (by decide)
      have hS0Ne : (mE.sram ⟨0, by decide⟩ == 0#32) = false := by
        rw [hS0]
        exact beq_false_of_ne fun heq => by
          have := congrArg BitVec.toNat heq
          simp at this
          omega
      obtain ⟨regsEp, hCtEp, hspEp, ha3Ep, hPEp⟩ :=
        obs_rebuild_epilogue_ct_spec hcfgE (regs := regsE.set .x15 (3#2 ++ clkR2)) (m := mE)
          (csrs := {}) hdmaE (by simp [hspE])
      simp only [hS0Ne, Bool.false_eq_true, ↓reduceIte] at hCtEp hPEp
      obtain ⟨cEp1, shEp1, hRunEp, hFltEp, hImEp, hObsEp, hrelEp1⟩ :=
        step_ct_obs hImR2 hcfgE hdmaE hrelR2 hCtEp hPEp cREp hlEp
      let sramF :=
        wordArrSet sramE ⟨3, by decide⟩
          ((regsE.set .x15 (3#2 ++ clkR2)).get .x15 - sramE ⟨3, by decide⟩)
      exact ⟨cEp1, shEp1, regsEp, sramF,
        by rw [bSteps_append, hRunReb, hRunEp], hFltEp.trans hFltR2, hImEp,
        by rw [bObs_append, hRunReb, hObsReb, hObsEp, hFltR2, List.append_assoc],
        hrelEp1, hspEp, ha3Ep,
        sramHasShoupTables_of_ge12 hTabsE fun i hi =>
          wordArrSet_ne sramE (fun h => by
            subst h
            simp at hi) _,
        by
          dsimp only [sramF]
          rw [wordArrSet_ne sramE (by decide)]
          exact hS0,
        by
          dsimp only [sramF]
          rw [wordArrSet_ne sramE (by decide), hFrSE ⟨1, by decide⟩ (by decide)]
          rfl⟩
  obtain ⟨cF, shF, regsF, sramF, hRunR, hFltR, hImF, hObsR, hrelF, hspF, ha3F, hTabsF, hS0F,
    hS1F⟩ := hAtFa
  have hcfgF : Ifram0Window0Config shF.filter := hFltR ▸ hcfgC
  have hdmaF : GhashDmaValid shF.filter dmaBase ws := hFltR ▸ hdmaC
  let mF := { mC with sram := sramF }
  obtain ⟨regsD, _, _, ΔD, hCtD, hspD', ha3D, hPD, hPcD, hExtD⟩ :=
    obs_ghash_body_ct_spec hcfgF (regs := regsF) (m := mF) (csrs := {}) (h := words4ToBv128 h)
      (n := blocks.length) (resetY := resetY) hdmaF hnPos hnLt
      (by simp [mF, mC, mA, m0, obsSnap, hwsLen]) hspF ha3F hS0F hS1F hTabsF hFlg0
  obtain ⟨cD1, shD1, hRunD, hFltD, hImD, hObsD, hrelD1⟩ :=
    step_ct_obs hImF hcfgF hdmaF hrelF hCtD hPD cD (hPcD.symm ▸ hlD)
  obtain ⟨hObsH, hCmdH⟩ :=
    obs_finish_ok_and_ack_bdmaObs hImD (hFltD ▸ hcfgF) (hFltD ▸ hdmaF) hspD' ha3D hrelD1 cH hlH
  refine ⟨?_, ?_⟩
  · change bObs c₀ sh₀ _ = _
    have hDmaF : mF.dmaBase = dmaBase := rfl
    rw [hDmaF] at hExtD
    cases isOneShot <;> cases reloadH
    all_goals simp_all [bObs_append, obsL, ghashOneShotBdmaObs, ghashUpdateBdmaObs,
      List.append_assoc]
  · change mbCmdOfShared (bSteps c₀ sh₀ _).2 = _
    simp only [bSteps_append, hRunAB, hRunC, hRunR, hRunD]
    exact hCmdH

/-! ## 4. Valid-PC Membership Certificates (`pc.toNat ∈ ghashValidPcs`) -/

private theorem fetchPcsOfLeak_valid_of_pure {L : LeakTrace 32} (hP : GhashPureLeak L) :
    ∀ pc ∈ fetchPcsOfLeak L, pc.toNat ∈ ghashValidPcs := by
  induction L with
  | nil => exact fun _ h => nomatch h
  | cons e _ ih =>
    intro pc hpc
    have hRest := ih fun x hx => hP x (List.mem_cons_of_mem _ hx)
    cases e with
    | fetch _ _ =>
      rcases List.mem_cons.mp hpc with rfl | htl
      · exact (hP _ (List.mem_cons_self ..)).1
      · exact hRest pc htl
    | _ => exact hRest pc hpc

private def dummyCfg : FilterConfig :=
  { disableFilterMem := false, r0 := { base := 0x50000#20, length := 5#20 },
    r1 := { base := 0#20, length := 0#20 }, r2 := { base := 0#20, length := 0#20 },
    r3 := { base := 0#20, length := 0#20 }, periGutter := 0x5000004C#32 }

private theorem dummyCfg_ok : Ifram0Window0Config dummyCfg :=
  ⟨rfl, rfl, by decide, by decide, rfl, rfl, rfl, rfl⟩
private def dummyR : RegFile 32 := (({} : RegFile 32).set .x2 0x02D0#32).set .x13 0x50000000#32

private def dummyMem (op : BitVec 32) (n : Nat) (flg : BitVec 32)
    (ack? : Option (BitVec 32)) (dmaWs : List (BitVec 32)) : GhashMemState where
  sram := fun i =>
    if i.val = 0 then BitVec.ofNat 32 n else if i.val = 1 then 0x50000080#32 else 0#32
  mbCmd := 1#32
  mbAck? := ack?
  mbBody := fun i => if i.val = 0 then op else if i.val = 2 then 0x50000080#32
    else if i.val = 3 then BitVec.ofNat 32 n else if i.val = 4 then flg else 0#32
  dmaBase := 0x50000080#32
  dmaWords := dmaWs

private theorem dummyDma_ok {ws : List (BitVec 32)} (hlen : ws.length ≤ 4) :
    GhashDmaValid dummyCfg 0x50000080#32 ws := by
  refine ⟨by decide, by decide, ?_⟩
  unfold ifram0Window0End dummyCfg
  simp only [BitVec.toNat_ofNat]
  omega

private theorem pollGotCmd_valid : ∀ pc ∈ fetchPcsOfLeak pollGotCmdLeak, pc.toNat ∈ ghashValidPcs :=
  fetchPcsOfLeak_valid_of_pure (obs_poll_got_cmd_ct_spec dummyCfg_ok (regs := dummyR)
    (m := dummyMem 1#32 0 0#32 none []) (csrs := {}) (dummyDma_ok (by decide))
    (by decide) (by decide)).2

private theorem rebuildTablesCore_valid :
    ∀ pc ∈ fetchPcsOfLeak rebuildTablesCoreLeak, pc.toNat ∈ ghashValidPcs :=
  fetchPcsOfLeak_valid_of_pure (obs_rebuild_tables_core_ct_spec dummyCfg_ok (regs := dummyR)
    (m := dummyMem 1#32 0 0#32 none []) (csrs := {}) (h := 0#128) (dummyDma_ok (by decide))
    (by decide) (by decide) (by decide)).choose_spec.choose_spec.2.2.2.2

private theorem rebuildEpilogue_valid (b : Bool) :
    ∀ pc ∈ fetchPcsOfLeak (rebuildEpilogueLeak b), pc.toNat ∈ ghashValidPcs := by
  cases b
  · exact fetchPcsOfLeak_valid_of_pure (obs_rebuild_epilogue_ct_spec dummyCfg_ok (regs := dummyR)
      (m := dummyMem 1#32 1 0#32 none []) (csrs := {}) (dummyDma_ok (by decide))
      (by decide)).choose_spec.2.2.2
  · exact fetchPcsOfLeak_valid_of_pure (obs_rebuild_epilogue_ct_spec dummyCfg_ok (regs := dummyR)
      (m := dummyMem 1#32 0 0#32 none []) (csrs := {}) (dummyDma_ok (by decide))
      (by decide)).choose_spec.2.2.2

private theorem finishOkPreAck_valid :
    ∀ pc ∈ fetchPcsOfLeak finishOkPreAckLeak, pc.toNat ∈ ghashValidPcs :=
  fetchPcsOfLeak_valid_of_pure (obs_finish_ok_pre_ack_ct_spec dummyCfg_ok (regs := dummyR)
    (m := dummyMem 1#32 0 0#32 none []) (csrs := {}) (dummyDma_ok (by decide))
    (by decide) (by decide)).choose_spec.2.2.2

private theorem commitAckLoop_valid :
    ∀ pc ∈ fetchPcsOfLeak commitAckLoopLeak, pc.toNat ∈ ghashValidPcs :=
  fetchPcsOfLeak_valid_of_pure (obs_commit_ack_ct_spec dummyCfg_ok (regs := dummyR)
    (m := dummyMem 1#32 0 0#32 (some 0#32) []) (csrs := {}) (dummyDma_ok (by decide))
    rfl (by decide)).choose_spec.2

private theorem dispatchGhashVal_valid (isOneShot reloadH : Bool) :
    ∀ pc ∈ fetchPcsOfLeak (dispatchGhashValLeak isOneShot reloadH), pc.toNat ∈ ghashValidPcs :=
  fetchPcsOfLeak_valid_of_pure (obs_dispatch_ghash_val_ct_spec dummyCfg_ok (regs := dummyR)
    (m := dummyMem (if isOneShot then 3#32 else 2#32) 1 (if reloadH then 2#32 else 0#32) none
      [0#32, 0#32, 0#32, 0#32])
    (csrs := {}) (isOneShot := isOneShot) (reloadH := reloadH) (n := 1)
    (dummyDma_ok (by simp [dummyMem])) (by decide) (by decide) rfl rfl rfl (by decide)
    (by decide) (by
      dsimp only [dummyMem]
      decide)
    (by cases isOneShot <;> cases reloadH <;> decide)).choose_spec.2.2.2

private theorem ghashBodyPcs_valid (n : Nat) (resetY : Bool) :
    ∀ pc ∈ ghashBodyPcs n resetY, pc.toNat ∈ ghashValidPcs := by
  have hIter : ∀ pc ∈ blockIterPcs, pc.toNat ∈ ghashValidPcs := by
    let m0 := dummyMem 2#32 1 0#32 none [0#32, 0#32, 0#32, 0#32]
    obtain ⟨_, sramT, _, hTabs, _, hFr, _⟩ := obs_rebuild_tables_core_ct_spec dummyCfg_ok
      (regs := dummyR) (m := m0) (csrs := {}) (h := 0#128) (dummyDma_ok (by simp [m0, dummyMem]))
      (by decide) (by decide) (by decide)
    let r : RegFile 32 :=
      ((({} : RegFile 32).set .x2 0x02D0#32).set .x4 0x0C00#32).set .x5 0x0800#32
    obtain ⟨_, _, _, _, _, _, _, _, _, hP, hPc, _⟩ :=
      block_loop_spec dummyCfg_ok 1 0 (by decide) (by decide) r { m0 with sram := sramT } {}
        (dummyDma_ok (by simp [m0, dummyMem])) (by simp [m0, dummyMem]) (by simp [r]) (by simp [r])
        (by simp [r]) (hFr ⟨0, by decide⟩ (by decide)) (hFr ⟨1, by decide⟩ (by decide)) hTabs
    exact fun pc hpc => fetchPcsOfLeak_valid_of_pure hP pc (by simpa [hPc, blockLoopPcs] using hpc)
  have hLoop : ∀ m, ∀ pc ∈ blockLoopPcs m, pc.toNat ∈ ghashValidPcs := fun m => by
    induction m with
    | zero => exact fun _ h => nomatch h
    | succ _ ih => exact fun pc hpc => (List.mem_append.mp hpc).elim (hIter pc) (ih pc)
  intro pc hpc
  cases resetY <;>
    simp only [ghashBodyPcs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      Bool.false_eq_true, ↓reduceIte] at hpc
  all_goals grind [dec_0xfa.2, dec_0xfc.2, dec_0xfe.2, dec_0x102.2, dec_0x104.2,
    dec_0x106.2, dec_0x108.2, dec_0x10a.2, dec_0x10c.2, dec_0x10e.2, dec_0x110.2, dec_0x114.2,
    dec_0x116.2, dec_0x118.2, dec_0x11a.2, dec_0x190.2, dec_0x194.2, dec_0x4c.2, dec_0x50.2,
    dec_0x52.2, dec_0x54.2, dec_0x56.2]

theorem ghash_bootPcs_valid : ∀ pc ∈ bootPcs, pc.toNat ∈ ghashValidPcs :=
  fetchPcsOfLeak_valid_of_pure
    (boot_ct_spec dummyCfg_ok (regs := {}) (m := dummyMem 1#32 0 0#32 none []) (csrs := {})
      (dummyDma_ok (by decide))).2

theorem ghash_setKeyPcs_valid : ∀ pc ∈ setKeyPcs, pc.toNat ∈ ghashValidPcs := by
  have hD := fetchPcsOfLeak_valid_of_pure (obs_dispatch_set_key_ct_spec dummyCfg_ok (regs := dummyR)
    (m := dummyMem 1#32 0 0#32 none []) (csrs := {}) (dummyDma_ok (by decide))
    (by decide) (by decide) rfl).choose_spec.2.2.2
  have hR := fetchPcsOfLeak_valid_of_pure (obs_reset_and_store_tag_y_ct_spec dummyCfg_ok
    (regs := dummyR) (m := dummyMem 1#32 0 0#32 none []) (csrs := {})
    (dummyDma_ok (by decide)) (by decide) (by decide)).choose_spec.2.2.2
  intro pc hpc
  simp only [setKeyPcs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hpc
  grind [pollGotCmd_valid, dec_0x26.2, dec_0x82.2, rebuildTablesCore_valid, dec_0xac.2,
    rebuildEpilogue_valid, dec_0x58.2, finishOkPreAck_valid, commitAckLoop_valid]

theorem ghash_updatePcs_valid (n : Nat) (resetY : Bool) :
    ∀ pc ∈ updatePcs n resetY, pc.toNat ∈ ghashValidPcs := by
  intro pc hpc
  simp only [updatePcs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hpc
  grind [pollGotCmd_valid, dec_0x26.2, dispatchGhashVal_valid, ghashBodyPcs_valid, dec_0x58.2,
    finishOkPreAck_valid, commitAckLoop_valid]

theorem ghash_oneShotPcs_valid (n : Nat) (reloadH resetY : Bool) :
    ∀ pc ∈ oneShotPcs n reloadH resetY, pc.toNat ∈ ghashValidPcs := by
  intro pc hpc
  cases reloadH <;>
    simp only [oneShotPcs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      Bool.false_eq_true, ↓reduceIte] at hpc
  all_goals grind [pollGotCmd_valid, dec_0x26.2, dispatchGhashVal_valid, dec_0x82.2,
    rebuildTablesCore_valid, dec_0xac.2, rebuildEpilogue_valid, ghashBodyPcs_valid, dec_0x58.2,
    finishOkPreAck_valid, commitAckLoop_valid]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1
