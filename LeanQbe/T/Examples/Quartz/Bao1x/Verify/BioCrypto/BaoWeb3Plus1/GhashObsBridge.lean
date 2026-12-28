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

Private-helper module composing `GhashObsSpans`, `GhashObsBridgeCore`, and `Ghash.Driver` to prove
exact secret-independent `(pc, bdmaBusAddr?, status)` traces (`bioBdmaObsList 3`) for EVERY
Core 3 GHASH execution mode:
1. `_start` boot (`ghash_core3_boot_bdmaObs`)
2. `GhashSetKey` (`ghash_core3_setKey_bdmaObs`)
3. Unified `GhashUpdate` & `GhashOneShot` (`ghash_core3_ghash_bdmaObs`)
4. Valid-PC membership (`ghash_{boot,setKey,update,oneShot}Pcs_valid`) for `DmaCore3ConfinedAt`.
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

/-- Exact `(pc, bdmaBusAddr?, status)` trace of Core 3 `_start` boot (`5` steps). -/
noncomputable def ghashBootBdmaObs (cfg : FilterConfig) : List BioObsEvent :=
  bdmaObsOfExtLeak cfg (extBusLeak bootLeak)

/-- Exact `(pc, bdmaBusAddr?, status)` trace of `GhashSetKey` (`opcode = 1`),
**100% independent of secret key `H`**. -/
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

/-- Exact `(pc, bdmaBusAddr?, status)` trace of `GhashUpdate` (`opcode = 2`),
**100% independent of secret key `H`, accumulator `Y₀`, and DMA block bytes**. -/
noncomputable def ghashUpdateBdmaObs (cfg : FilterConfig) (dmaBase : BitVec 32)
    (n : Nat) (resetY : Bool) : List BioObsEvent :=
  bdmaObsOfExtLeak cfg (extBusLeak pollGotCmdLeak) ++
  [{ pc := 0x26#32, memAddr? := none, status := .stepped }] ++
  bdmaObsOfExtLeak cfg (extBusLeak (dispatchGhashValLeak false false)) ++
  bdmaObsOfExtLeak cfg (ghashBodyExtLeak dmaBase n resetY) ++
  [{ pc := 0x58#32, memAddr? := none, status := .stepped }] ++
  bdmaObsOfExtLeak cfg (extBusLeak finishOkPreAckLeak) ++
  bdmaObsOfExtLeak cfg (extBusLeak commitAckLoopLeak)

/-- Exact `(pc, bdmaBusAddr?, status)` trace of `GhashOneShot` (`opcode = 3`),
**100% independent of secret key `H`, accumulator `Y₀`, and DMA block bytes**. -/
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

/-! ## 2. Private Snapshot, Readback & Epilogue Observation Helpers -/

private noncomputable def obsRegsOfCore (c : BioCoreState) : RegFile 32 :=
  { X1 := c.regs.get .x1, X2 := c.regs.get .x2, X3 := c.regs.get .x3, X4 := c.regs.get .x4,
    X5 := c.regs.get .x5, X6 := c.regs.get .x6, X7 := c.regs.get .x7, X8 := c.regs.get .x8,
    X9 := c.regs.get .x9, X10 := c.regs.get .x10, X11 := c.regs.get .x11, X12 := c.regs.get .x12,
    X13 := c.regs.get .x13, X14 := c.regs.get .x14, X15 := c.regs.get .x15,
    X26 := c.gpioMask, X27 := c.eventMask }

private theorem obsRegsOfCore_lt16 (c : BioCoreState) (r : Reg) (hr : r.toNat < 16) :
    (obsRegsOfCore c).get r = c.regs.get r := by
  cases r <;> first | rfl | exact absurd hr (by decide)

private noncomputable def obsSnapshotMem (sh : BioSharedState)
    (dmaBase : BitVec 32) (dmaWords : List (BitVec 32)) (ack? : Option (BitVec 32)) :
    GhashMemState where
  sram := sramOfShared sh
  mbCmd := mbCmdOfShared sh
  mbAck? := ack?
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
    let m := obsSnapshotMem sh dmaBase dmaWords none
    BioKrakenRelScratch 3 ghashImg 0#32 c sh
      ⟨⟨obsRegsOfCore c, mkGhashMem m, {}⟩, Int64.ofNat pc⟩ := by
  intro m
  have hinv := mkGhashMem_invariants hcfg m hdma
  refine ⟨⟨hnt, hnp, ?_, ?_, fun r hr => obsRegsOfCore_lt16 c r hr, ?_, hinv.1,
    ghashCodeMatchesImage him, ?_⟩, rfl, rfl⟩
  · rw [hpc]
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpcLt,
      Nat.testBit_zero, decide_eq_false_iff_not]
    omega
  · rw [hpc]
    exact (int64_ofNat_zx pc hpcLt).symm
  · exact bioMemAgrees_mkGhashMem hcfg m hdma (fun _ => rfl) rfl (fun _ h => nomatch h)
      (fun _ => rfl) hdmaAg
  · intro a ha
    simpa [ghashImg_size] using hinv.2.1 a ha

private theorem obsReadbackPc {c : BioCoreState} {sh : BioSharedState}
    {d : MachineData 32} {pc : Nat} (hpcLt : pc < 2 ^ 32)
    (hrel : BioKrakenRelScratch 3 ghashImg 0#32 c sh ⟨d, Int64.ofNat pc⟩) :
    c.pc = BitVec.ofNat 32 pc := by
  have h := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) hrel.pcEq
  dsimp only at h
  have hl : (Int64.ofNat pc).toBitVec.setWidth 32 = BitVec.ofNat 32 pc :=
    int64_ofNat_sw32 pc hpcLt
  have hr : (Int64.ofBitVec (c.pc.zeroExtend 64)).toBitVec.setWidth 32 = c.pc := by wnf_omega
  rw [hl, hr] at h
  exact h.symm

private theorem obsListSplit3 {α : Type} (xs : List α) (a b c : Nat)
    (hlen : xs.length = a + b + c) :
    ∃ x1 x2 x3, xs = x1 ++ x2 ++ x3 ∧ x1.length = a ∧ x2.length = b ∧ x3.length = c := by
  refine ⟨xs.take a, (xs.drop a).take b, xs.drop (a + b), ?_, by grind, by grind, by grind⟩
  rw [← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]

private theorem obs_finish_ok_and_ack_bdmaObs {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs₀ : RegFile 32} {m₀ : GhashMemState} {csrs : CsrFile 32}
    (him₀ : GhashCore3ImemLoaded sh₀.imems) (hcfg₀ : Ifram0Window0Config sh₀.filter)
    (hdma₀ : GhashDmaValid sh₀.filter m₀.dmaBase m₀.dmaWords)
    (hsp : regs₀.get .x2 = 0x02D0#32) (ha3 : regs₀.get .x13 = 0x50000000#32)
    (hrel₀ : BioKrakenRelScratch 3 ghashImg 0#32 c₀ sh₀
      ⟨⟨regs₀, mkGhashMem m₀, csrs⟩, Int64.ofNat 0x58⟩)
    (clks : List (BitVec 30))
    (hlen : clks.length = 1 + (fetchPcsOfLeak finishOkPreAckLeak).length +
      (fetchPcsOfLeak commitAckLoopLeak).length) :
    bioBdmaObsList 3 c₀ sh₀ clks =
      [{ pc := 0x58#32, memAddr? := none, status := .stepped }] ++
      bdmaObsOfExtLeak sh₀.filter (extBusLeak finishOkPreAckLeak) ++
      bdmaObsOfExtLeak sh₀.filter (extBusLeak commitAckLoopLeak) ∧
    mbCmdOfShared (bioCoreSteps 3 c₀ sh₀ (nonQuantumEnvs clks)).2 = m₀.mbCmd := by
  let clk0 := clks.head (by grind)
  let rest1 := clks.tail
  have hclks1 : clks = [clk0] ++ rest1 := by
    cases clks with
    | nil => grind
    | cons _ _ => rfl
  let mid1 := rest1.take (fetchPcsOfLeak finishOkPreAckLeak).length
  let tail2 := rest1.drop (fetchPcsOfLeak finishOkPreAckLeak).length
  have hrest1 : rest1 = mid1 ++ tail2 := (List.take_append_drop _ _).symm
  have hmid1L : mid1.length = (fetchPcsOfLeak finishOkPreAckLeak).length := by grind
  have htail2L : tail2.length = (fetchPcsOfLeak commitAckLoopLeak).length := by grind
  obtain ⟨hEx0, hrel1⟩ := bioCoreExec3_cmv_x31 clk0 (obsReadbackPc (by decide) hrel₀)
    dec_0x58.2 (by decide) (by decide) (by decide) (by decide) him₀ hrel₀
    ghashClkBioDecode_all.2.1
  have hObs0 := cmv_x31_bioBdmaObs clk0 (obsReadbackPc (by decide) hrel₀)
    dec_0x58.2 (by decide) (by decide) (by decide) (by decide) him₀ hrel₀
    ghashClkBioDecode_all.2.1
  let regs1 := regs₀.set .x14 (3#2 ++ clk0)
  obtain ⟨regs2, hCt2, _, ha3_2, hP2⟩ :=
    obs_finish_ok_pre_ack_ct_spec hcfg₀ (regs := regs1) (m := m₀) (csrs := csrs) hdma₀
      (by simp [regs1, hsp]) (by simp [regs1, ha3])
  obtain ⟨c2, sh2, hEx2All, hrel2, _, _⟩ :=
    bioCoreExec3_of_ctReach him₀ hrel1 (mkGhashMem_invariants hcfg₀ m₀ hdma₀).2.2.1 hCt2 hP2
  have hEx2 := hEx2All mid1 hmid1L
  have hObs2 := ctReach_bioBdmaObsList him₀ hrel1 hCt2 hP2 mid1 hmid1L
  have hcfg2 : Ifram0Window0Config sh2.filter := hEx2.filter_eq ▸ hcfg₀
  have hdma2 : GhashDmaValid sh2.filter m₀.dmaBase m₀.dmaWords := hEx2.filter_eq ▸ hdma₀
  let sram2 := wordArrSet (wordArrSet m₀.sram ⟨10, by decide⟩ (m₀.sram ⟨10, by decide⟩ + 1#32))
    ⟨11, by decide⟩ (m₀.sram ⟨4, by decide⟩)
  let body2 := wordArrSet (wordArrSet (wordArrSet (wordArrSet m₀.mbBody
    ⟨13, by decide⟩ (regs1.get .x14 - m₀.sram ⟨2, by decide⟩))
    ⟨14, by decide⟩ (m₀.sram ⟨3, by decide⟩))
    ⟨15, by decide⟩ (m₀.sram ⟨10, by decide⟩ + 1#32))
    ⟨1, by decide⟩ 0#32
  let m2pre : GhashMemState := { m₀ with sram := sram2, mbBody := body2 }
  have hrel2pre : BioKrakenRelScratch 3 ghashImg 0#32 c2 sh2
      ⟨⟨regs2, mkGhashMem m2pre, csrs⟩, Int64.ofNat 0x7c⟩ := hrel2
  let m2a : GhashMemState :=
    { m₀ with sram := sram2, mbBody := body2, mbAck? := some (mbAckOfShared sh2) }
  have hrel2a : BioKrakenRelScratch 3 ghashImg 0#32 c2 sh2
      ⟨⟨regs2, mkGhashMem m2a, csrs⟩, Int64.ofNat 0x7c⟩ := by
    have hinv := mkGhashMem_invariants hcfg2 m2a hdma2
    have h5 : 0x50005000 ≤ ifram0Window0End sh2.filter := by
      have := hcfg2.2.2.1
      unfold ifram0Window0End
      omega
    have hend : ifram0Window0End sh2.filter ≤ 0x5001F000 := by
      have := hcfg2.2.2.2.1
      unfold ifram0Window0End
      omega
    have hBodyBnd : ∀ i : Fin 16,
        (0x5000000C#32 + BitVec.ofNat 32 (4 * i.val)).toNat % 4 = 0 ∧
        0x50000000 ≤ (0x5000000C#32 + BitVec.ofNat 32 (4 * i.val)).toNat ∧
        (0x5000000C#32 + BitVec.ofNat 32 (4 * i.val)).toNat + 4 ≤
          ifram0Window0End sh2.filter := fun i => by
      have := i.isLt
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hDmaBnd : ∀ (i : Nat), i < m2a.dmaWords.length →
        (m2a.dmaBase + BitVec.ofNat 32 (4 * i)).toNat % 4 = 0 ∧
        0x50000000 ≤ (m2a.dmaBase + BitVec.ofNat 32 (4 * i)).toNat ∧
        (m2a.dmaBase + BitVec.ofNat 32 (4 * i)).toNat + 4 ≤
          ifram0Window0End sh2.filter := fun i hi => by
      have := hdma2.1
      have := hdma2.2.1
      have := hdma2.2.2
      have hi' : i < m₀.dmaWords.length := hi
      simp only [m2a, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    refine ⟨⟨hrel2.notTrapped, hrel2.noPending, hrel2.pcEven, hrel2.pcEq, hrel2.regsEq,
      bioMemAgrees_mkGhashMem hcfg2 m2a hdma2
        (fun i => bioMemAgrees_sramWord hrel2pre.memEq
          (loadInt_mkGhashMem_sram hcfg2 m2pre hdma2 i))
        (bioMemAgrees_extWord hcfg2 hrel2pre.memEq (by decide) (by decide)
          (by
            simp only [BitVec.toNat_ofNat]
            omega)
          (loadInt_mkGhashMem_mbCmd hcfg2 m2pre hdma2))
        (fun v hv => Option.some.inj hv ▸ rfl)
        (fun i => bioMemAgrees_extWord hcfg2 hrel2pre.memEq
          (hBodyBnd i).1 (hBodyBnd i).2.1 (hBodyBnd i).2.2
          (loadInt_mkGhashMem_mbBody hcfg2 m2pre hdma2 i))
        (fun i hi => bioMemAgrees_extWord hcfg2 hrel2pre.memEq
          (hDmaBnd i hi).1 (hDmaBnd i hi).2.1 (hDmaBnd i hi).2.2
          (loadInt_mkGhashMem_dma hcfg2 m2pre hdma2 hi)),
      hinv.1, hrel2.codeEq,
      fun a ha => by simpa [ghashImg_size] using hinv.2.1 a ha⟩, hrel2.x26Eq, hrel2.x27Eq⟩
  obtain ⟨regs3, hCt3, hP3⟩ :=
    obs_commit_ack_ct_spec hcfg2 (regs := regs2) (m := m2a) (csrs := csrs) hdma2 rfl ha3_2
  obtain ⟨c3, sh3, hEx3All, hrel3, _, _⟩ :=
    bioCoreExec3_of_ctReach hEx2.imem3_ok hrel2a (mkGhashMem_invariants hcfg2 m2a hdma2).2.2.1
      hCt3 hP3
  have hEx3 := hEx3All tail2 htail2L
  have hObs3 := ctReach_bioBdmaObsList hEx2.imem3_ok hrel2a hCt3 hP3 tail2 htail2L
  have hcfg3 : Ifram0Window0Config sh3.filter := hEx3.filter_eq ▸ hcfg2
  have hdma3 : GhashDmaValid sh3.filter m₀.dmaBase m₀.dmaWords := hEx3.filter_eq ▸ hdma2
  have h5_3 : 0x50005000 ≤ ifram0Window0End sh3.filter := by
    have := hcfg3.2.2.1
    unfold ifram0Window0End
    omega
  have hCmd3 : mbCmdOfShared sh3 = m₀.mbCmd :=
    bioMemAgrees_extWord hcfg3 hrel3.memEq (by decide) (by decide)
      (by
        simp only [BitVec.toNat_ofNat]
        omega)
      (loadInt_mkGhashMem_mbCmd hcfg3 { m2a with mbAck? := some (regs2.get .x15) } hdma3)
  refine ⟨?_, ?_⟩
  · rw [hclks1, bioBdmaObsList_append, hEx0.run_eq, hObs0]
    dsimp only
    rw [hrest1, bioBdmaObsList_append, hEx2.run_eq, hObs2, hObs3, hEx2.filter_eq, List.append_assoc]
  · have hEnvA : ∀ a b : List (BitVec 30), nonQuantumEnvs (a ++ b) =
        nonQuantumEnvs a ++ nonQuantumEnvs b := fun _ _ => by simp [nonQuantumEnvs]
    rw [hclks1, hEnvA, bioCoreSteps_append, hEx0.run_eq]
    dsimp only
    rw [hrest1, hEnvA, bioCoreSteps_append, hEx2.run_eq]
    dsimp only
    rw [hEx3.run_eq]
    exact hCmd3

/-! ## 3. Public Full-Job `(pc, bdmaBusAddr?, status)` Observation Theorems -/

@[expose] public section

theorem ghash_core3_boot_bdmaObs {c₀ : BioCoreState} {sh₀ : BioSharedState}
    (clks : List (BitVec 30)) (hlen : clks.length = bootPcs.length)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0#32)
    (him : GhashCore3ImemLoaded sh₀.imems) (hcfg : Ifram0Window0Config sh₀.filter) :
    bioBdmaObsList 3 c₀ sh₀ clks = ghashBootBdmaObs sh₀.filter := by
  have hdma0 : GhashDmaValid sh₀.filter 0x50000080#32 [] := by
    refine ⟨by decide, by decide, ?_⟩
    have := hcfg.2.2.1
    unfold ifram0Window0End
    simp only [BitVec.toNat_ofNat, List.length_nil, Nat.mul_zero, Nat.add_zero]
    omega
  let m0 := obsSnapshotMem sh₀ 0x50000080#32 [] none
  have hrel0 := obsMkRel hnt hnp hpc (by decide) (by decide) him hcfg hdma0
    (fun _ h => absurd h (by simp))
  obtain ⟨hCt, hPure⟩ := boot_ct_spec hcfg (regs := obsRegsOfCore c₀) (m := m0) (csrs := {}) hdma0
  exact ctReach_bioBdmaObsList him hrel0 hCt hPure clks hlen

theorem ghash_core3_setKey_bdmaObs {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {jobs lastAck : BitVec 32} {h : BioWords4}
    (clks : List (BitVec 30)) (hlen : clks.length = setKeyPcs.length)
    (hPoll : GhashCore3AtPoll c₀ sh₀ jobs lastAck)
    (hNew : mbCmdOfShared sh₀ ≠ lastAck)
    (hOp : mbBodyOfShared sh₀ ⟨0, by decide⟩ = 1#32)
    (hKey : mbHKeyOfShared sh₀ = h) :
    bioBdmaObsList 3 c₀ sh₀ clks = ghashSetKeyBdmaObs sh₀.filter ∧
    mbCmdOfShared (bioCoreSteps 3 c₀ sh₀ (nonQuantumEnvs clks)).2 = mbCmdOfShared sh₀ := by
  rcases hPoll with ⟨hnt, hnp, hpc, hsp, him, hcfg, _, hlack⟩
  have hdma0 : GhashDmaValid sh₀.filter 0x50000080#32 [] := by
    refine ⟨by decide, by decide, ?_⟩
    have := hcfg.2.2.1
    unfold ifram0Window0End
    simp only [BitVec.toNat_ofNat, List.length_nil, Nat.mul_zero, Nat.add_zero]
    omega
  let m0 := obsSnapshotMem sh₀ 0x50000080#32 [] none
  have hrel0 := obsMkRel hnt hnp hpc (by decide) (by decide) him hcfg hdma0
    (fun _ h => absurd h (by simp))
  let nA := (fetchPcsOfLeak pollGotCmdLeak).length
  let nC := (fetchPcsOfLeak dispatchSetKeyLeak).length
  let nE := (fetchPcsOfLeak rebuildTablesCoreLeak).length
  let nG := (fetchPcsOfLeak (rebuildEpilogueLeak true)).length +
    (fetchPcsOfLeak resetAndStoreTagYLeak).length
  let nH := 1 + (fetchPcsOfLeak finishOkPreAckLeak).length +
    (fetchPcsOfLeak commitAckLoopLeak).length
  have hlenS : clks.length = (nA + 1 + nC) + (1 + nE + 1) + (nG + nH) := by
    rw [hlen]
    simp only [setKeyPcs, nA, nC, nE, nG, nH, List.length_append,
      List.length_cons, List.length_nil]
    omega
  obtain ⟨c123, c456, c78, hsp1, hl123, hl456, hl78⟩ := obsListSplit3 clks _ _ _ hlenS
  obtain ⟨cA, cB, cC, hspA, hlA, hlB, hlC⟩ := obsListSplit3 c123 nA 1 nC hl123
  obtain ⟨cD, cE, cF, hspD, hlD, hlE, hlF⟩ := obsListSplit3 c456 1 nE 1 hl456
  let cG := c78.take nG
  let cH := c78.drop nG
  have hspG : c78 = cG ++ cH := (List.take_append_drop nG c78).symm
  have hlG : cG.length = nG := by simp [cG, hl78]
  have hlH : cH.length = nH := by simp [cH, hl78]
  cases cB with
  | nil => simp at hlB
  | cons clkB cB' =>
  have hcB' : cB' = [] := List.eq_nil_of_length_eq_zero (by grind)
  subst hcB'
  cases cD with
  | nil => simp at hlD
  | cons clkD cD' =>
  have hcD' : cD' = [] := List.eq_nil_of_length_eq_zero (by grind)
  subst hcD'
  cases cF with
  | nil => simp at hlF
  | cons clkF cF' =>
  have hcF' : cF' = [] := List.eq_nil_of_length_eq_zero (by grind)
  subst hcF'
  obtain ⟨hCtA, hPA⟩ := obs_poll_got_cmd_ct_spec hcfg (regs := obsRegsOfCore c₀) (m := m0)
    (csrs := {}) hdma0 (by rw [obsRegsOfCore_lt16 _ .x2 (by decide), hsp])
    (by
      change mbCmdOfShared sh₀ ≠ sramOfShared sh₀ ⟨11, by decide⟩
      rw [hlack]
      exact hNew)
  obtain ⟨cA1, shA1, hExAAll, hrelA1, _, _⟩ :=
    bioCoreExec3_of_ctReach him hrel0 (mkGhashMem_invariants hcfg m0 hdma0).2.2.1 hCtA hPA
  have hExA := hExAAll cA hlA
  have hObsA := ctReach_bioBdmaObsList him hrel0 hCtA hPA cA hlA
  have hcfgA : Ifram0Window0Config shA1.filter := hExA.filter_eq ▸ hcfg
  have hdmaA : GhashDmaValid shA1.filter 0x50000080#32 [] := hExA.filter_eq ▸ hdma0
  obtain ⟨hExB, hrelB⟩ := bioCoreExec3_cmv_x31 clkB (obsReadbackPc (by decide) hrelA1)
    dec_0x26.2 (by decide) (by decide) (by decide) (by decide) hExA.imem3_ok hrelA1
    ghashClkBioDecode_all.1
  have hObsB := cmv_x31_bioBdmaObs clkB (obsReadbackPc (by decide) hrelA1)
    dec_0x26.2 (by decide) (by decide) (by decide) (by decide) hExA.imem3_ok hrelA1
    ghashClkBioDecode_all.1
  let rA := (((obsRegsOfCore c₀).set .x13 0x50000000#32).set .x15 (m0.sram ⟨11, by decide⟩)).set
    .x14 m0.mbCmd
  let mA := { m0 with sram := wordArrSet m0.sram ⟨4, by decide⟩ m0.mbCmd }
  obtain ⟨regsC, hCtC, hspC, ha3C, hPC⟩ :=
    obs_dispatch_set_key_ct_spec hcfgA (regs := rA.set .x12 (3#2 ++ clkB)) (m := mA) (csrs := {})
      hdmaA (by simp only [rA, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
        obsRegsOfCore_lt16 _ .x2 (by decide), hsp]) (by simp [rA]) hOp
  obtain ⟨cC1, shC1, hExCAll, hrelC1, _, _⟩ :=
    bioCoreExec3_of_ctReach hExB.imem3_ok hrelB (mkGhashMem_invariants hcfgA mA hdmaA).2.2.1
      hCtC hPC
  have hExC := hExCAll cC hlC
  have hObsC := ctReach_bioBdmaObsList hExB.imem3_ok hrelB hCtC hPC cC hlC
  have hcfgC : Ifram0Window0Config shC1.filter := hExC.filter_eq ▸ hcfgA
  have hdmaC : GhashDmaValid shC1.filter 0x50000080#32 [] := hExC.filter_eq ▸ hdmaA
  obtain ⟨hExD, hrelD⟩ := bioCoreExec3_cmv_x31 clkD (obsReadbackPc (by decide) hrelC1)
    dec_0x82.2 (by decide) (by decide) (by decide) (by decide) hExC.imem3_ok hrelC1
    ghashClkBioDecode_all.2.2.1
  have hObsD := cmv_x31_bioBdmaObs clkD (obsReadbackPc (by decide) hrelC1)
    dec_0x82.2 (by decide) (by decide) (by decide) (by decide) hExC.imem3_ok hrelC1
    ghashClkBioDecode_all.2.2.1
  let mC := { mA with sram := wordArrSet (wordArrSet (wordArrSet mA.sram
    ⟨2, by decide⟩ (3#2 ++ clkB)) ⟨3, by decide⟩ 0#32) ⟨0, by decide⟩ 0#32 }
  have hHEq : (mC.mbBody ⟨5, by decide⟩, mC.mbBody ⟨6, by decide⟩,
      mC.mbBody ⟨7, by decide⟩, mC.mbBody ⟨8, by decide⟩) = bv128ToWords4 (words4ToBv128 h) :=
    hKey.trans (bv128ToWords4_words4ToBv128 h).symm
  obtain ⟨regsE, sramE, hCtE, _, hspE, hFrSE, hPE⟩ :=
    obs_rebuild_tables_core_ct_spec hcfgC (regs := regsC.set .x15 (3#2 ++ clkD)) (m := mC)
      (csrs := {}) hdmaC (by simp [hspC]) (by simp [ha3C]) hHEq
  obtain ⟨cE1, shE1, hExEAll, hrelE1, _, _⟩ :=
    bioCoreExec3_of_ctReach hExD.imem3_ok hrelD (mkGhashMem_invariants hcfgC mC hdmaC).2.2.1
      hCtE hPE
  have hExE := hExEAll cE hlE
  have hObsE := ctReach_bioBdmaObsList hExD.imem3_ok hrelD hCtE hPE cE hlE
  have hcfgE : Ifram0Window0Config shE1.filter := hExE.filter_eq ▸ hcfgC
  have hdmaE : GhashDmaValid shE1.filter 0x50000080#32 [] := hExE.filter_eq ▸ hdmaC
  obtain ⟨hExF, hrelF⟩ := bioCoreExec3_cmv_x31 clkF (obsReadbackPc (by decide) hrelE1)
    dec_0xac.2 (by decide) (by decide) (by decide) (by decide) hExE.imem3_ok hrelE1
    ghashClkBioDecode_all.2.2.2
  have hObsF := cmv_x31_bioBdmaObs clkF (obsReadbackPc (by decide) hrelE1)
    dec_0xac.2 (by decide) (by decide) (by decide) (by decide) hExE.imem3_ok hrelE1
    ghashClkBioDecode_all.2.2.2
  let mE := { mC with sram := sramE }
  have hS0 : mE.sram ⟨0, by decide⟩ = 0#32 := by
    change sramE ⟨0, by decide⟩ = 0#32
    rw [hFrSE ⟨0, by decide⟩ (by decide)]
    simp [mC]
  obtain ⟨regsG1, hCtG1, hspG1, ha3G1, hPG1⟩ :=
    obs_rebuild_epilogue_ct_spec hcfgE (regs := regsE.set .x15 (3#2 ++ clkF)) (m := mE)
      (csrs := {}) hdmaE (by simp [hspE])
  simp only [hS0, beq_self_eq_true, ↓reduceIte] at hCtG1 hPG1
  let vG1 := (regsE.set .x15 (3#2 ++ clkF)).get .x15 - sramE ⟨3, by decide⟩
  let mG1 := { mE with sram := wordArrSet sramE ⟨3, by decide⟩ vG1 }
  obtain ⟨regsG2, hCtG2, hspG2, ha3G2, hPG2⟩ :=
    obs_reset_and_store_tag_y_ct_spec hcfgE (regs := regsG1) (m := mG1) (csrs := {})
      hdmaE hspG1 ha3G1
  have hCtG := hCtG1.trans hCtG2
  have hPG := ghashPureLeak_append hPG1 hPG2
  obtain ⟨cG1, shG1, hExGAll, hrelG1, _, _⟩ :=
    bioCoreExec3_of_ctReach hExF.imem3_ok hrelF (mkGhashMem_invariants hcfgE mE hdmaE).2.2.1
      hCtG hPG
  have hExG := hExGAll cG (by rw [hlG, fetchPcsOfLeak_append, List.length_append])
  have hObsG := ctReach_bioBdmaObsList hExF.imem3_ok hrelF hCtG hPG cG
    (by rw [hlG, fetchPcsOfLeak_append, List.length_append])
  have hcfgG : Ifram0Window0Config shG1.filter := hExG.filter_eq ▸ hcfgE
  have hdmaG : GhashDmaValid shG1.filter 0x50000080#32 [] := hExG.filter_eq ▸ hdmaE
  obtain ⟨hObsH, hCmdH⟩ :=
    obs_finish_ok_and_ack_bdmaObs hExG.imem3_ok hcfgG hdmaG hspG2 ha3G2 hrelG1 cH hlH
  have hHeadReset : extBusLeak resetAndStoreTagYLeak = [] ∨
      ∃ pc sz t, extBusLeak resetAndStoreTagYLeak = .fetch pc sz :: t :=
    Or.inr ⟨0x44#32, 2, _, rfl⟩
  rw [extBusLeak_append, bdmaObsOfExtLeak_append_of_fetch _ _ _ hHeadReset] at hObsG
  have hEnvA : ∀ a b : List (BitVec 30), nonQuantumEnvs (a ++ b) =
      nonQuantumEnvs a ++ nonQuantumEnvs b := fun _ _ => by simp [nonQuantumEnvs]
  refine ⟨?_, ?_⟩
  · rw [hsp1, hspA, hspD, hspG]
    simp only [bioBdmaObsList_append, hExA.run_eq, hExB.run_eq,
      hExC.run_eq, hExD.run_eq, hExE.run_eq, hExF.run_eq, hExG.run_eq, hObsA, hObsB, hObsC,
      hObsD, hObsE, hObsF, hObsG, hObsH, hExG.filter_eq, hExE.filter_eq, hExC.filter_eq,
      hExA.filter_eq, ghashSetKeyBdmaObs, List.append_assoc]
  · rw [hsp1, hspA, hspD, hspG]
    simp only [hEnvA, bioCoreSteps_append, hExA.run_eq, hExB.run_eq, hExC.run_eq, hExD.run_eq,
      hExE.run_eq, hExF.run_eq, hExG.run_eq]
    exact hCmdH

theorem ghash_core3_ghash_bdmaObs {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {jobs lastAck dmaBase : BitVec 32} {h : BioWords4} {blocks : List BioWords4}
    {isOneShot reloadH resetY : Bool}
    (hRelImp : reloadH = true → isOneShot = true)
    (clks : List (BitVec 30))
    (hlen : clks.length =
      (if isOneShot then oneShotPcs blocks.length reloadH resetY
       else updatePcs blocks.length resetY).length)
    (hPoll : GhashCore3AtPoll c₀ sh₀ jobs lastAck)
    (hNew : mbCmdOfShared sh₀ ≠ lastAck)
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
  rcases hPoll with ⟨hnt, hnp, hpc, hsp, him, hcfg, _, hlack⟩
  let ws := blocksToDmaWords blocks
  have hwsLen : ws.length = 4 * blocks.length := blocksToDmaWords_length blocks
  have hend : ifram0Window0End sh₀.filter ≤ 0x5001F000 := by
    have := hcfg.2.2.2.1
    unfold ifram0Window0End
    omega
  have hfit : dmaBase.toNat + 16 * blocks.length ≤ 0x5001F000 := by
    have := hdma.2.2
    rw [hwsLen] at this
    omega
  let m0 := obsSnapshotMem sh₀ dmaBase ws none
  have hrel0 := obsMkRel hnt hnp hpc (by decide) (by decide) him hcfg hdma hDmaMem
  let nA := (fetchPcsOfLeak pollGotCmdLeak).length
  let nC := (fetchPcsOfLeak (dispatchGhashValLeak isOneShot reloadH)).length
  let nR := if reloadH then
      1 + (fetchPcsOfLeak rebuildTablesCoreLeak).length + 1 +
      (fetchPcsOfLeak (rebuildEpilogueLeak false)).length
    else 0
  let nD := (ghashBodyPcs blocks.length resetY).length
  let nH := 1 + (fetchPcsOfLeak finishOkPreAckLeak).length +
    (fetchPcsOfLeak commitAckLoopLeak).length
  have hlenS : clks.length = (nA + 1 + nC) + nR + (nD + nH) := by
    rw [hlen]
    cases isOneShot with
    | true =>
      cases reloadH <;> simp only [oneShotPcs, nA, nC, nR, nD, nH, List.length_append,
        List.length_cons, List.length_nil, ↓reduceIte, Bool.false_eq_true] <;> omega
    | false =>
      have hrF : reloadH = false := by
        cases hr : reloadH
        · rfl
        · exact absurd (hRelImp hr) (by decide)
      subst hrF
      simp only [updatePcs, nA, nC, nR, nD, nH, List.length_append, List.length_cons,
        List.length_nil, Bool.false_eq_true, ↓reduceIte]
      omega
  obtain ⟨c123, cR, cDH, hsp1, hl123, hlR, hlDH⟩ := obsListSplit3 clks _ _ _ hlenS
  obtain ⟨cA, cB, cC, hspA, hlA, hlB, hlC⟩ := obsListSplit3 c123 nA 1 nC hl123
  let cD := cDH.take nD
  let cH := cDH.drop nD
  have hspD : cDH = cD ++ cH := (List.take_append_drop nD cDH).symm
  have hlD : cD.length = nD := by simp [cD, hlDH]
  have hlH : cH.length = nH := by simp [cH, hlDH]
  cases cB with
  | nil => simp at hlB
  | cons clkB cB' =>
  have hcB' : cB' = [] := List.eq_nil_of_length_eq_zero (by grind)
  subst hcB'
  obtain ⟨hCtA, hPA⟩ := obs_poll_got_cmd_ct_spec hcfg (regs := obsRegsOfCore c₀) (m := m0)
    (csrs := {}) hdma (by rw [obsRegsOfCore_lt16 _ .x2 (by decide), hsp])
    (by
      change mbCmdOfShared sh₀ ≠ sramOfShared sh₀ ⟨11, by decide⟩
      rw [hlack]
      exact hNew)
  obtain ⟨cA1, shA1, hExAAll, hrelA1, _, _⟩ :=
    bioCoreExec3_of_ctReach him hrel0 (mkGhashMem_invariants hcfg m0 hdma).2.2.1 hCtA hPA
  have hExA := hExAAll cA hlA
  have hObsA := ctReach_bioBdmaObsList him hrel0 hCtA hPA cA hlA
  have hcfgA : Ifram0Window0Config shA1.filter := hExA.filter_eq ▸ hcfg
  have hdmaA : GhashDmaValid shA1.filter dmaBase ws := hExA.filter_eq ▸ hdma
  obtain ⟨hExB, hrelB⟩ := bioCoreExec3_cmv_x31 clkB (obsReadbackPc (by decide) hrelA1)
    dec_0x26.2 (by decide) (by decide) (by decide) (by decide) hExA.imem3_ok hrelA1
    ghashClkBioDecode_all.1
  have hObsB := cmv_x31_bioBdmaObs clkB (obsReadbackPc (by decide) hrelA1)
    dec_0x26.2 (by decide) (by decide) (by decide) (by decide) hExA.imem3_ok hrelA1
    ghashClkBioDecode_all.1
  let rA := (((obsRegsOfCore c₀).set .x13 0x50000000#32).set .x15 (m0.sram ⟨11, by decide⟩)).set
    .x14 m0.mbCmd
  let mA := { m0 with sram := wordArrSet m0.sram ⟨4, by decide⟩ m0.mbCmd }
  obtain ⟨regsC, hCtC, hspC, ha3C, hPC⟩ :=
    obs_dispatch_ghash_val_ct_spec hcfgA (regs := rA.set .x12 (3#2 ++ clkB)) (m := mA) (csrs := {})
      (isOneShot := isOneShot) (reloadH := reloadH) (n := blocks.length) hdmaA
      (by simp only [rA, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
        obsRegsOfCore_lt16 _ .x2 (by decide), hsp]) (by simp [rA])
      hOp hPtr hNum hnPos hnLt hfit hFlg1
  have hRelEq : (isOneShot && reloadH) = reloadH := by
    cases hr : reloadH
    · simp
    · simp [hRelImp hr]
  rw [hRelEq] at hCtC
  obtain ⟨cC1, shC1, hExCAll, hrelC1, _, _⟩ :=
    bioCoreExec3_of_ctReach hExB.imem3_ok hrelB (mkGhashMem_invariants hcfgA mA hdmaA).2.2.1
      hCtC hPC
  have hExC := hExCAll cC hlC
  have hObsC := ctReach_bioBdmaObsList hExB.imem3_ok hrelB hCtC hPC cC hlC
  have hcfgC : Ifram0Window0Config shC1.filter := hExC.filter_eq ▸ hcfgA
  have hdmaC : GhashDmaValid shC1.filter dmaBase ws := hExC.filter_eq ▸ hdmaA
  let mC := { mA with sram := wordArrSet (wordArrSet (wordArrSet (wordArrSet mA.sram
    ⟨2, by decide⟩ (3#2 ++ clkB)) ⟨3, by decide⟩ 0#32)
    ⟨0, by decide⟩ (BitVec.ofNat 32 blocks.length)) ⟨1, by decide⟩ dmaBase }
  have hAtFa : ∃ (cF : BioCoreState) (shF : BioSharedState) (regsF : RegFile 32)
      (sramF : Fin 844 → BitVec 32),
      bioCoreSteps 3 cC1 shC1 (nonQuantumEnvs cR) = (cF, shF) ∧
      shF.filter = shC1.filter ∧ GhashCore3ImemLoaded shF.imems ∧
      bioBdmaObsList 3 cC1 shC1 cR =
        (if reloadH then
          [{ pc := 0x82#32, memAddr? := none, status := .stepped }] ++
          bdmaObsOfExtLeak shC1.filter (extBusLeak rebuildTablesCoreLeak) ++
          [{ pc := 0xac#32, memAddr? := none, status := .stepped }] ++
          bdmaObsOfExtLeak shC1.filter (extBusLeak (rebuildEpilogueLeak false))
         else []) ∧
      BioKrakenRelScratch 3 ghashImg 0#32 cF shF
        ⟨⟨regsF, mkGhashMem { mC with sram := sramF }, {}⟩, Int64.ofNat 0xfa⟩ ∧
      regsF.get .x2 = 0x02D0#32 ∧ regsF.get .x13 = 0x50000000#32 ∧
      SramHasShoupTables sramF (words4ToBv128 h) ∧
      sramF ⟨0, by decide⟩ = BitVec.ofNat 32 blocks.length ∧
      sramF ⟨1, by decide⟩ = dmaBase := by
    cases hr : reloadH with
    | false =>
      simp only [hr, Bool.false_eq_true, ↓reduceIte] at hrelC1 hKeyCond ⊢
      have hcR0 : cR = [] := List.eq_nil_of_length_eq_zero (by simpa [nR, hr] using hlR)
      subst hcR0
      refine ⟨cC1, shC1, regsC, mC.sram, rfl, rfl, hExC.imem3_ok, rfl, hrelC1, hspC, ha3C, ?_,
        by simp [mC], by simp [mC]⟩
      refine sramHasShoupTables_of_ge12 hKeyCond fun i hi => ?_
      dsimp only [mC, mA, m0, obsSnapshotMem]
      have hne : ∀ k : Fin 844, k.val < 12 → i ≠ k := fun k hk h => by
        subst h
        omega
      rw [wordArrSet_ne _ (hne ⟨1, by decide⟩ (by decide)),
          wordArrSet_ne _ (hne ⟨0, by decide⟩ (by decide)),
          wordArrSet_ne _ (hne ⟨3, by decide⟩ (by decide)),
          wordArrSet_ne _ (hne ⟨2, by decide⟩ (by decide)),
          wordArrSet_ne _ (hne ⟨4, by decide⟩ (by decide))]
    | true =>
      simp only [hr, ↓reduceIte] at hrelC1 hKeyCond ⊢
      let nE := (fetchPcsOfLeak rebuildTablesCoreLeak).length
      let nEp := (fetchPcsOfLeak (rebuildEpilogueLeak false)).length
      have hlR' : cR.length = 1 + nE + (1 + nEp) := by
        simp only [nR, hr, ↓reduceIte] at hlR
        omega
      obtain ⟨cR1, cRE, cR23, hspR1, hlR1, hlRE, hlR23⟩ := obsListSplit3 cR 1 nE (1 + nEp) hlR'
      cases cR1 with
      | nil => simp at hlR1
      | cons clkR1 cR1' =>
      have hcR1' : cR1' = [] := List.eq_nil_of_length_eq_zero (by grind)
      subst hcR1'
      cases cR23 with
      | nil => grind
      | cons clkR2 cREp =>
      have hlREp : cREp.length = nEp := by grind
      obtain ⟨hExR1, hrelR1⟩ := bioCoreExec3_cmv_x31 clkR1 (obsReadbackPc (by decide) hrelC1)
        dec_0x82.2 (by decide) (by decide) (by decide) (by decide) hExC.imem3_ok hrelC1
        ghashClkBioDecode_all.2.2.1
      have hObsR1 := cmv_x31_bioBdmaObs clkR1 (obsReadbackPc (by decide) hrelC1)
        dec_0x82.2 (by decide) (by decide) (by decide) (by decide) hExC.imem3_ok hrelC1
        ghashClkBioDecode_all.2.2.1
      have hHEq : (mC.mbBody ⟨5, by decide⟩, mC.mbBody ⟨6, by decide⟩,
          mC.mbBody ⟨7, by decide⟩, mC.mbBody ⟨8, by decide⟩) =
            bv128ToWords4 (words4ToBv128 h) :=
        hKeyCond.trans (bv128ToWords4_words4ToBv128 h).symm
      obtain ⟨regsE, sramE, hCtE, hTabsE, hspE, hFrSE, hPE⟩ :=
        obs_rebuild_tables_core_ct_spec hcfgC (regs := regsC.set .x15 (3#2 ++ clkR1)) (m := mC)
          (csrs := {}) hdmaC (by simp [hspC]) (by simp [ha3C]) hHEq
      obtain ⟨cE1, shE1, hExEAll, hrelE1, _, _⟩ :=
        bioCoreExec3_of_ctReach hExR1.imem3_ok hrelR1 (mkGhashMem_invariants hcfgC mC hdmaC).2.2.1
          hCtE hPE
      have hExE := hExEAll cRE hlRE
      have hObsE := ctReach_bioBdmaObsList hExR1.imem3_ok hrelR1 hCtE hPE cRE hlRE
      have hcfgE : Ifram0Window0Config shE1.filter := hExE.filter_eq ▸ hcfgC
      have hdmaE : GhashDmaValid shE1.filter dmaBase ws := hExE.filter_eq ▸ hdmaC
      obtain ⟨hExR2, hrelR2⟩ := bioCoreExec3_cmv_x31 clkR2 (obsReadbackPc (by decide) hrelE1)
        dec_0xac.2 (by decide) (by decide) (by decide) (by decide) hExE.imem3_ok hrelE1
        ghashClkBioDecode_all.2.2.2
      have hObsR2 := cmv_x31_bioBdmaObs clkR2 (obsReadbackPc (by decide) hrelE1)
        dec_0xac.2 (by decide) (by decide) (by decide) (by decide) hExE.imem3_ok hrelE1
        ghashClkBioDecode_all.2.2.2
      let mE := { mC with sram := sramE }
      have hS0 : mE.sram ⟨0, by decide⟩ = BitVec.ofNat 32 blocks.length := by
        change sramE ⟨0, by decide⟩ = _
        rw [hFrSE ⟨0, by decide⟩ (by decide)]
        simp [mC]
      have hS0Ne : (mE.sram ⟨0, by decide⟩ == 0#32) = false := by
        rw [hS0]
        refine beq_false_of_ne fun heq => ?_
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at this
        omega
      obtain ⟨regsEp, hCtEp, hspEp, ha3Ep, hPEp⟩ :=
        obs_rebuild_epilogue_ct_spec hcfgE (regs := regsE.set .x15 (3#2 ++ clkR2)) (m := mE)
          (csrs := {}) hdmaE (by simp [hspE])
      simp only [hS0Ne, Bool.false_eq_true, ↓reduceIte] at hCtEp hPEp
      obtain ⟨cEp1, shEp1, hExEpAll, hrelEp1, _, _⟩ :=
        bioCoreExec3_of_ctReach hExR2.imem3_ok hrelR2 (mkGhashMem_invariants hcfgE mE hdmaE).2.2.1
          hCtEp hPEp
      have hExEp := hExEpAll cREp hlREp
      have hObsEp := ctReach_bioBdmaObsList hExR2.imem3_ok hrelR2 hCtEp hPEp cREp hlREp
      let sramF := wordArrSet sramE ⟨3, by decide⟩
        ((regsE.set .x15 (3#2 ++ clkR2)).get .x15 - sramE ⟨3, by decide⟩)
      have hExAllR := ((hExR1.trans hExE).trans hExR2).trans hExEp
      refine ⟨cEp1, shEp1, regsEp, sramF, ?_, hExAllR.filter_eq, hExEp.imem3_ok, ?_,
        hrelEp1, hspEp, ha3Ep,
        sramHasShoupTables_of_ge12 hTabsE (fun i hi =>
          wordArrSet_ne sramE (fun h => by
            subst h
            simp at hi) _),
        by
          dsimp only [sramF]
          rw [wordArrSet_ne sramE (by decide)]
          exact hS0,
        by
          dsimp only [sramF]
          rw [wordArrSet_ne sramE (by decide), hFrSE ⟨1, by decide⟩ (by decide)]
          simp [mC]⟩
      · rw [hspR1, show [clkR1] ++ cRE ++ (clkR2 :: cREp) =
          (([clkR1] ++ cRE) ++ [clkR2]) ++ cREp by simp [List.append_assoc]]
        exact hExAllR.run_eq
      · rw [hspR1, show [clkR1] ++ cRE ++ (clkR2 :: cREp) =
          (([clkR1] ++ cRE) ++ [clkR2]) ++ cREp by simp [List.append_assoc]]
        simp only [bioBdmaObsList_append, hExR1.run_eq, hExE.run_eq, hExR2.run_eq,
          hObsR1, hObsE, hObsR2, hObsEp, hExE.filter_eq, List.append_assoc]
  obtain ⟨cF, shF, regsF, sramF, hRunR, hFltR, hImF, hObsR, hrelF, hspF, ha3F, hTabsF,
    hS0F, hS1F⟩ := hAtFa
  have hcfgF : Ifram0Window0Config shF.filter := hFltR ▸ hcfgC
  have hdmaF : GhashDmaValid shF.filter dmaBase ws := hFltR ▸ hdmaC
  let mF := { mC with sram := sramF }
  obtain ⟨regsD, _, _, ΔD, hCtD, hspD', ha3D, hPD, hPcD, hExtD⟩ :=
    obs_ghash_body_ct_spec hcfgF (regs := regsF) (m := mF) (csrs := {})
      (h := words4ToBv128 h) (n := blocks.length) (resetY := resetY)
      hdmaF hnPos hnLt
        (by simp [mF, mC, mA, m0, obsSnapshotMem, hwsLen])
      hspF ha3F hS0F hS1F hTabsF hFlg0
  obtain ⟨cD1, shD1, hExDAll, hrelD1, _, _⟩ :=
    bioCoreExec3_of_ctReach hImF hrelF (mkGhashMem_invariants hcfgF mF hdmaF).2.2.1 hCtD hPD
  have hExD := hExDAll cD (hPcD.symm ▸ hlD)
  have hObsD := ctReach_bioBdmaObsList hImF hrelF hCtD hPD cD (hPcD.symm ▸ hlD)
  have hcfgD : Ifram0Window0Config shD1.filter := hExD.filter_eq ▸ hcfgF
  have hdmaD : GhashDmaValid shD1.filter dmaBase ws := hExD.filter_eq ▸ hdmaF
  obtain ⟨hObsH, hCmdH⟩ :=
    obs_finish_ok_and_ack_bdmaObs hExD.imem3_ok hcfgD hdmaD hspD' ha3D hrelD1 cH hlH
  have hEnvA : ∀ a b : List (BitVec 30), nonQuantumEnvs (a ++ b) =
      nonQuantumEnvs a ++ nonQuantumEnvs b := fun _ _ => by simp [nonQuantumEnvs]
  refine ⟨?_, ?_⟩
  · rw [hsp1, hspA, hspD]
    simp only [bioBdmaObsList_append, hEnvA, bioCoreSteps_append, hExA.run_eq, hExB.run_eq,
      hExC.run_eq, hRunR, hExD.run_eq, hObsA, hObsB, hObsC, hObsR, hObsD, hObsH, hExtD,
      hExD.filter_eq, hFltR, hExC.filter_eq, hExA.filter_eq, mF, mC, mA, m0, obsSnapshotMem]
    cases isOneShot with
    | true =>
      simp only [↓reduceIte, ghashOneShotBdmaObs, List.append_assoc]
    | false =>
      have hrF : reloadH = false := by
        cases hr : reloadH
        · rfl
        · exact absurd (hRelImp hr) (by decide)
      subst hrF
      simp only [Bool.false_eq_true, ↓reduceIte, ghashUpdateBdmaObs, List.nil_append,
        List.append_assoc]
  · rw [hsp1, hspA, hspD]
    simp only [hEnvA, bioCoreSteps_append, hExA.run_eq, hExB.run_eq, hExC.run_eq, hRunR,
      hExD.run_eq]
    exact hCmdH

/-! ## 4. Valid-PC Membership Certificates (`pc.toNat ∈ ghashValidPcs`, Zero Kernel `decide`) -/

private theorem fetchPcsOfLeak_valid_of_pure {L : LeakTrace 32} (hP : GhashPureLeak L) :
    ∀ pc ∈ fetchPcsOfLeak L, pc.toNat ∈ ghashValidPcs := by
  induction L with
  | nil => exact fun _ h => nomatch h
  | cons e rest ih =>
    intro pc hpc
    have hRest := ih fun x hx => hP x (List.mem_cons_of_mem _ hx)
    cases e with
    | fetch p sz =>
      simp only [fetchPcsOfLeak, List.mem_cons] at hpc
      rcases hpc with rfl | htl
      · exact (hP _ (List.mem_cons_self ..)).1
      · exact hRest pc htl
    | _ => exact hRest pc hpc

private def dummyCfg : FilterConfig :=
  { disableFilterMem := false
    r0 := { base := 0x50000#20, length := 5#20 }
    r1 := { base := 0#20, length := 0#20 }
    r2 := { base := 0#20, length := 0#20 }
    r3 := { base := 0#20, length := 0#20 }
    periGutter := 0x5000004C#32 }

private theorem dummyCfg_ok : Ifram0Window0Config dummyCfg :=
  ⟨rfl, rfl, by decide, by decide, rfl, rfl, rfl, rfl⟩

private def dummyMem (op : BitVec 32) (n : Nat) (flg : BitVec 32)
    (ack? : Option (BitVec 32)) (dmaWs : List (BitVec 32)) : GhashMemState where
  sram := fun i =>
    if i.val = 0 then BitVec.ofNat 32 n else if i.val = 1 then 0x50000080#32 else 0#32
  mbCmd := 1#32
  mbAck? := ack?
  mbBody := fun i =>
    if i.val = 0 then op else if i.val = 2 then 0x50000080#32
    else if i.val = 3 then BitVec.ofNat 32 n else if i.val = 4 then flg else 0#32
  dmaBase := 0x50000080#32
  dmaWords := dmaWs

private theorem dummyDma_ok {ws : List (BitVec 32)} (hlen : ws.length ≤ 4) :
    GhashDmaValid dummyCfg 0x50000080#32 ws := by
  refine ⟨by decide, by decide, ?_⟩
  unfold ifram0Window0End dummyCfg
  simp only [BitVec.toNat_ofNat]
  omega

private theorem pollGotCmd_valid :
    ∀ pc ∈ fetchPcsOfLeak pollGotCmdLeak, pc.toNat ∈ ghashValidPcs := by
  let r : RegFile 32 := ({} : RegFile 32).set .x2 0x02D0#32
  have hP := (obs_poll_got_cmd_ct_spec dummyCfg_ok (regs := r) (m := dummyMem 1#32 0 0#32 none [])
    (csrs := {}) (dummyDma_ok (by decide)) (by simp [r]) (by decide)).2
  exact fetchPcsOfLeak_valid_of_pure hP

private theorem dispatchSetKey_valid :
    ∀ pc ∈ fetchPcsOfLeak dispatchSetKeyLeak, pc.toNat ∈ ghashValidPcs := by
  let r : RegFile 32 := (({} : RegFile 32).set .x2 0x02D0#32).set .x13 0x50000000#32
  obtain ⟨_, _, _, _, hP⟩ := obs_dispatch_set_key_ct_spec dummyCfg_ok (regs := r)
    (m := dummyMem 1#32 0 0#32 none []) (csrs := {}) (dummyDma_ok (by decide))
    (by simp [r]) (by simp [r]) rfl
  exact fetchPcsOfLeak_valid_of_pure hP

private theorem rebuildTablesCore_valid :
    ∀ pc ∈ fetchPcsOfLeak rebuildTablesCoreLeak, pc.toNat ∈ ghashValidPcs := by
  let r : RegFile 32 := (({} : RegFile 32).set .x2 0x02D0#32).set .x13 0x50000000#32
  obtain ⟨_, _, _, _, _, _, hP⟩ := obs_rebuild_tables_core_ct_spec dummyCfg_ok (regs := r)
    (m := dummyMem 1#32 0 0#32 none []) (csrs := {}) (h := 0#128) (dummyDma_ok (by decide))
    (by simp [r]) (by simp [r]) (by decide)
  exact fetchPcsOfLeak_valid_of_pure hP

private theorem rebuildEpilogue_valid (b : Bool) :
    ∀ pc ∈ fetchPcsOfLeak (rebuildEpilogueLeak b), pc.toNat ∈ ghashValidPcs := by
  let r : RegFile 32 := ({} : RegFile 32).set .x2 0x02D0#32
  cases b with
  | true =>
    obtain ⟨_, _, _, _, hP⟩ := obs_rebuild_epilogue_ct_spec dummyCfg_ok (regs := r)
      (m := dummyMem 1#32 0 0#32 none []) (csrs := {}) (dummyDma_ok (by decide)) (by simp [r])
    exact fetchPcsOfLeak_valid_of_pure hP
  | false =>
    obtain ⟨_, _, _, _, hP⟩ := obs_rebuild_epilogue_ct_spec dummyCfg_ok (regs := r)
      (m := dummyMem 1#32 1 0#32 none []) (csrs := {}) (dummyDma_ok (by decide)) (by simp [r])
    exact fetchPcsOfLeak_valid_of_pure hP

private theorem resetAndStoreTagY_valid :
    ∀ pc ∈ fetchPcsOfLeak resetAndStoreTagYLeak, pc.toNat ∈ ghashValidPcs := by
  let r : RegFile 32 := (({} : RegFile 32).set .x2 0x02D0#32).set .x13 0x50000000#32
  obtain ⟨_, _, _, _, hP⟩ := obs_reset_and_store_tag_y_ct_spec dummyCfg_ok (regs := r)
    (m := dummyMem 1#32 0 0#32 none []) (csrs := {}) (dummyDma_ok (by decide))
    (by simp [r]) (by simp [r])
  exact fetchPcsOfLeak_valid_of_pure hP

private theorem finishOkPreAck_valid :
    ∀ pc ∈ fetchPcsOfLeak finishOkPreAckLeak, pc.toNat ∈ ghashValidPcs := by
  let r : RegFile 32 := (({} : RegFile 32).set .x2 0x02D0#32).set .x13 0x50000000#32
  obtain ⟨_, _, _, _, hP⟩ := obs_finish_ok_pre_ack_ct_spec dummyCfg_ok (regs := r)
    (m := dummyMem 1#32 0 0#32 none []) (csrs := {}) (dummyDma_ok (by decide))
    (by simp [r]) (by simp [r])
  exact fetchPcsOfLeak_valid_of_pure hP

private theorem commitAckLoop_valid :
    ∀ pc ∈ fetchPcsOfLeak commitAckLoopLeak, pc.toNat ∈ ghashValidPcs := by
  let r : RegFile 32 := ({} : RegFile 32).set .x13 0x50000000#32
  obtain ⟨_, _, hP⟩ := obs_commit_ack_ct_spec dummyCfg_ok (regs := r)
    (m := dummyMem 1#32 0 0#32 (some 0#32) []) (csrs := {}) (dummyDma_ok (by decide)) rfl
    (by simp [r])
  exact fetchPcsOfLeak_valid_of_pure hP

private theorem dispatchGhashVal_valid (isOneShot reloadH : Bool) :
    ∀ pc ∈ fetchPcsOfLeak (dispatchGhashValLeak isOneShot reloadH), pc.toNat ∈ ghashValidPcs := by
  let r : RegFile 32 := (({} : RegFile 32).set .x2 0x02D0#32).set .x13 0x50000000#32
  let op : BitVec 32 := if isOneShot then 3#32 else 2#32
  let flg : BitVec 32 := if reloadH then 2#32 else 0#32
  obtain ⟨_, _, _, _, hP⟩ := obs_dispatch_ghash_val_ct_spec dummyCfg_ok (regs := r)
    (m := dummyMem op 1 flg none [0#32, 0#32, 0#32, 0#32]) (csrs := {})
    (isOneShot := isOneShot) (reloadH := reloadH) (n := 1) (dummyDma_ok (by simp [dummyMem]))
    (by simp [r]) (by simp [r]) rfl rfl rfl (by decide) (by decide)
    (by
      dsimp only [dummyMem]
      decide)
    (by cases isOneShot <;> cases reloadH <;> decide)
  exact fetchPcsOfLeak_valid_of_pure hP

private theorem blockIterPcs_valid : ∀ pc ∈ blockIterPcs, pc.toNat ∈ ghashValidPcs := by
  let rT : RegFile 32 := (({} : RegFile 32).set .x2 0x02D0#32).set .x13 0x50000000#32
  let m0 := dummyMem 2#32 1 0#32 none [0#32, 0#32, 0#32, 0#32]
  obtain ⟨_, sramT, _, hTabs, _, hFr, _⟩ := obs_rebuild_tables_core_ct_spec dummyCfg_ok
    (regs := rT) (m := m0) (csrs := {}) (h := 0#128) (dummyDma_ok (by simp [m0, dummyMem]))
    (by simp [rT]) (by simp [rT]) (by decide)
  let r : RegFile 32 := ((({} : RegFile 32).set .x2 0x02D0#32).set .x4 0x0C00#32).set .x5 0x0800#32
  let m1 : GhashMemState := { m0 with sram := sramT }
  obtain ⟨_, _, Δ, _, _, _, _, _, _, hP, hPc, _⟩ :=
    block_loop_spec dummyCfg_ok 1 0 (by decide) (by decide) r m1 {}
      (dummyDma_ok (by simp [m1, m0, dummyMem]))
      (by simp [m1, m0, dummyMem]) (by simp [r]) (by simp [r]) (by simp [r])
      (hFr ⟨0, by decide⟩ (by decide))
      (hFr ⟨1, by decide⟩ (by decide))
      hTabs
  intro pc hpc
  exact fetchPcsOfLeak_valid_of_pure hP pc (by simpa [hPc, blockLoopPcs] using hpc)

private theorem blockLoopPcs_valid (n : Nat) :
    ∀ pc ∈ blockLoopPcs n, pc.toNat ∈ ghashValidPcs := by
  induction n with
  | zero => exact fun _ h => nomatch h
  | succ k ih =>
    intro pc hpc
    rcases List.mem_append.mp hpc with h1 | h2
    · exact blockIterPcs_valid pc h1
    · exact ih pc h2

private theorem ghashBodyPcs_valid (n : Nat) (resetY : Bool) :
    ∀ pc ∈ ghashBodyPcs n resetY, pc.toNat ∈ ghashValidPcs := by
  intro pc hpc
  simp only [ghashBodyPcs, List.mem_append] at hpc
  rcases hpc with ((h1 | h2) | h3) | h4
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dec_0xfa.2
    · exact dec_0xfc.2
    · exact dec_0xfe.2
    · exact dec_0x102.2
    · exact dec_0x104.2
    · exact dec_0x106.2
    · exact dec_0x108.2
    · exact dec_0x10a.2
    · exact dec_0x10c.2
    · exact dec_0x10e.2
  · cases resetY with
    | true => cases h2
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl | rfl | rfl
      · exact dec_0x110.2
      · exact dec_0x114.2
      · exact dec_0x116.2
      · exact dec_0x118.2
      · exact dec_0x11a.2
  · exact blockLoopPcs_valid n pc h3
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
    rcases h4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dec_0x190.2
    · exact dec_0x194.2
    · exact dec_0x4c.2
    · exact dec_0x50.2
    · exact dec_0x52.2
    · exact dec_0x54.2
    · exact dec_0x56.2

theorem ghash_bootPcs_valid : ∀ pc ∈ bootPcs, pc.toNat ∈ ghashValidPcs :=
  fetchPcsOfLeak_valid_of_pure
    (boot_ct_spec dummyCfg_ok (regs := {}) (m := dummyMem 1#32 0 0#32 none []) (csrs := {})
      (dummyDma_ok (by decide))).2

theorem ghash_setKeyPcs_valid : ∀ pc ∈ setKeyPcs, pc.toNat ∈ ghashValidPcs := by
  intro pc hpc
  simp only [setKeyPcs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with (((((((((h1 | rfl) | h3) | rfl) | h5) | rfl) | h7) | h8) | rfl) | h10) | h11
  · exact pollGotCmd_valid pc h1
  · exact dec_0x26.2
  · exact dispatchSetKey_valid pc h3
  · exact dec_0x82.2
  · exact rebuildTablesCore_valid pc h5
  · exact dec_0xac.2
  · exact rebuildEpilogue_valid true pc h7
  · exact resetAndStoreTagY_valid pc h8
  · exact dec_0x58.2
  · exact finishOkPreAck_valid pc h10
  · exact commitAckLoop_valid pc h11

theorem ghash_updatePcs_valid (n : Nat) (resetY : Bool) :
    ∀ pc ∈ updatePcs n resetY, pc.toNat ∈ ghashValidPcs := by
  intro pc hpc
  simp only [updatePcs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with (((((h1 | rfl) | h3) | h4) | rfl) | h6) | h7
  · exact pollGotCmd_valid pc h1
  · exact dec_0x26.2
  · exact dispatchGhashVal_valid false false pc h3
  · exact ghashBodyPcs_valid n resetY pc h4
  · exact dec_0x58.2
  · exact finishOkPreAck_valid pc h6
  · exact commitAckLoop_valid pc h7

theorem ghash_oneShotPcs_valid (n : Nat) (reloadH resetY : Bool) :
    ∀ pc ∈ oneShotPcs n reloadH resetY, pc.toNat ∈ ghashValidPcs := by
  intro pc hpc
  simp only [oneShotPcs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with ((((((h1 | rfl) | h3) | h4) | h5) | rfl) | h7) | h8
  · exact pollGotCmd_valid pc h1
  · exact dec_0x26.2
  · exact dispatchGhashVal_valid true reloadH pc h3
  · cases reloadH with
    | false => cases h4
    | true =>
      simp at h4
      rcases h4 with rfl | h4b | rfl | h4d
      · exact dec_0x82.2
      · exact rebuildTablesCore_valid pc h4b
      · exact dec_0xac.2
      · exact rebuildEpilogue_valid false pc h4d
  · exact ghashBodyPcs_valid n resetY pc h5
  · exact dec_0x58.2
  · exact finishOkPreAck_valid pc h7
  · exact commitAckLoop_valid pc h8

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1
