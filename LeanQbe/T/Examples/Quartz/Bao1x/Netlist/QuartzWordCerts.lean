/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.QuartzWordCerts.Codec
public import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.QuartzWordCerts.Soc
public import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.QuartzWordCerts.VexComb
public import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.QuartzWordCerts.VexSeq
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x

/-!
# Kernel-Checked Modular `W2AG` v1 Flattening of `11,548`-FF `qBaochip1xSiliconWrap`
  (`QuartzWordCerts`)

Complete, 100%-kernel-checked (`<= std3`, `0` `_native_obs`, `0` `sorry`, `0` warnings) modular
word-level package for the entire `11,548`-FF `qBaochip1xSiliconWrap` (zero child inlining!):

- **`62` modular functions** in bottom-up topological order:
  - `0..18`: `CramAxiSoc` (`QuartzWordCerts.Soc`),
  - `19..38`: `VexRiscv` combinational leaves (`QuartzWordCerts.VexComb`),
  - `39..53`: `VexRiscv` sequential & Debug/JTAG leaves (`QuartzWordCerts.VexSeq`),
  - `54..61`: `stepCpuAclk`, `qVexRiscvCore`, `qRam512x64`, `qRam128x22`, `qRam1024x32Mask4`,
    `stepVexCacheSramsFn`, `baochip1xCoreStepFn`, `qBaochip1xSiliconWrap`.
- **`baochip1xModWordPkg : ModWordPkg`**: unified `62`-function `ModWordPkg`.
- **`baochip1xModWordPkg_wf`**: `baochip1xModWordPkg.checkWf = true` (`<= std3`).
- **`baochip1xModWordPkg_sound`**: bit-exact agreement between
  `baochip1xModWordPkg.evalFn (baochip1xModWordPkg.fns.size - 1)` and
  `qBaochip1xSiliconWrap.stepFn` under `QType.pack` (`<= std3`).
- **`baochip1xQuartzPkgSb : SizedBytes`**, **`baochip1xQuartzPkgSb_valid`**, &
  **`baochip1xQuartzPkgSb_parse`**: `W2AG` v1 `SizedBytes` encoding built via per-module
  `encodeModWordFnSized` + `O(k)` `FastEncode.sbConcatList`, proved `Valid` and exact under
  `parseModWordPkg` (`<= std3`).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace QuartzWordCerts

open LeanQbe.T.Native
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CramAxiSoc
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open QuartzWordCerts.Soc
open QuartzWordCerts.VexComb
open QuartzWordCerts.VexSeq

@[expose] public section

/-! ## 1. Top-Level `8` Modular `ModWordFn` Definitions (`54..61`) & `baochip1xModWordPkg` -/

def stepCpuAclkCallees : List (Option Nat) :=
  bindCallee DbusAxi.dbusAxiFullOut.body 19 ++
  bindCallee CsrTrap.csrTrapEarlyMod.body 20 ++
  bindCallee Mmu.mmuLookup.body 21 ++
  bindCallee ICache.icacheLookupFn 22 ++
  bindCallee Decode.rvcDecomp.body 23 ++
  bindCallee Decode.rv32Decode.body 24 ++
  bindCallee DataCache.dcacheWbCombMod.body 25 ++
  bindCallee AluBranchShift.srcPluginFn 26 ++
  bindCallee AluBranchShift.intAluFn 27 ++
  bindCallee AluBranchShift.branchUnitFn 28 ++
  bindCallee AluBranchShift.shiftStage1Fn 29 ++
  bindCallee AluBranchShift.memResultMuxFn 30 ++
  bindCallee Lsu.lsuStoreAlignMod.body 31 ++
  bindCallee RegFile.wbStageCombFn 32 ++
  bindCallee CsrTrap.csrRmwMod.body 33 ++
  bindCallee PipeArb.wbCommitEval.body 34 ++
  bindCallee RegFile.resolveOperand.body 35 ++
  bindCallee PipeArb.fourStageArb.body 36 ++
  bindCallee PipeArb.jumpArb.body 37 ++
  bindCallee Fetch.nextPcFn 38 ++
  bindCallee Fetch.qFetchStep.step 39 ++
  bindCallee Fetch.qDecompStep.step 40 ++
  bindCallee StageRegs.qStageRegsStep.step 41 ++
  bindCallee RegFile.qRegFileNext.step 42 ++
  bindCallee MulDiv.qMulDiv.step 43 ++
  bindCallee AesZkn.qAesZkn.step 44 ++
  bindCallee CsrTrap.csrTrapNextMod.body 45 ++
  bindCallee Mmu.mmuNext.body 46 ++
  bindCallee ICache.icacheNextFn 47 ++
  bindCallee DataCache.dcacheNextMod.body 48 ++
  bindCallee DbusAxi.dbusAxiNext.body 49

def fn54_stepCpuAclk : ModWordFn := flattenModQFnsOpt stepCpuAclkCallees Core.stepCpuAclk.body

def vexCoreCallees : List (Option Nat) :=
  bindCallee Debug.debugAclkMooreOut.body 50 ++
  bindCallee Core.stepCpuAclk.body 54 ++
  bindCallee Debug.stepDebugAclk.body 51 ++
  bindCallee Debug.stepJtagTckPos.body 52 ++
  bindCallee Debug.stepJtagTckNeg.body 53

def fn55_vexRiscvCore : ModWordFn := flattenModQSeq vexCoreCallees Core.qVexRiscvCore

def fn56_ram512x64 : ModWordFn := flattenModQSeq [] qRam512x64
def fn57_ram128x22 : ModWordFn := flattenModQSeq [] qRam128x22
def fn58_ram1024x32Mask4 : ModWordFn := flattenModQSeq [] qRam1024x32Mask4

def stepVexCacheSramsCallees : List (Option Nat) :=
  bindCallee qRam512x64.step 56 ++
  bindCallee qRam128x22.step 57 ++
  bindCallee qRam1024x32Mask4.step 58

def fn59_stepVexCacheSrams : ModWordFn :=
  flattenModQFnsOpt stepVexCacheSramsCallees stepVexCacheSramsFn

def baochip1xCoreStepCallees : List (Option Nat) :=
  bindCallee DbusAxi.dbusAxiFullOut.body 19 ++
  bindCallee Debug.debugAclkMooreOut.body 50 ++
  bindCallee qCramAxiSoc.step 18 ++
  bindCallee Core.qVexRiscvCore.step 55 ++
  bindCallee stepVexCacheSramsFn 59

def fn60_baochip1xCoreStep : ModWordFn :=
  flattenModQFnsOpt baochip1xCoreStepCallees baochip1xCoreStepFn

def baochip1xSiliconWrapCallees : List (Option Nat) :=
  bindCallee baochip1xCoreStepFn 60

def fn61_baochip1xSiliconWrap : ModWordFn :=
  flattenModQSeq baochip1xSiliconWrapCallees qBaochip1xSiliconWrap

/-- Top-level `8` functions (`54..61`). -/
def topFns : Array ModWordFn :=
  #[ fn54_stepCpuAclk, fn55_vexRiscvCore, fn56_ram512x64, fn57_ram128x22
   , fn58_ram1024x32Mask4, fn59_stepVexCacheSrams, fn60_baochip1xCoreStep
   , fn61_baochip1xSiliconWrap ]

/-- **Complete `62`-module `W2AG` v1 `ModWordPkg` for `11,548`-FF `qBaochip1xSiliconWrap`**
(zero child inlining!). -/
def baochip1xModWordPkg : ModWordPkg where
  fns :=
    #[ fn0_csrBridge, fn1_irqBank, fn2_irqCluster, fn3_mailbox, fn4_ticktimer
     , fn5_cramsocTimer, fn6_d11cTime, fn7_coreUser, fn8_idleSleep, fn9_resetStatus
     , fn10_debugResetSync, fn11_csrWtest, fn12_csrSubsys, fn13_axiCrossbar
     , fn14_crossbarAsyncRst, fn15_axiAxilAdapter, fn16_fdreCosim
     , fn17_ram1024x32Unmasked, fn18_cramAxiSoc
     , fn19_dbusAxiFullOut, fn20_csrTrapEarly, fn21_mmuLookup, fn22_icacheLookup
     , fn23_rvcDecomp, fn24_rv32Decode, fn25_dcacheWbComb, fn26_srcPlugin
     , fn27_intAlu, fn28_branchUnit, fn29_shiftStage1, fn30_memResultMux
     , fn31_lsuStoreAlign, fn32_wbStageComb, fn33_csrRmw, fn34_wbCommitEval
     , fn35_resolveOperand, fn36_fourStageArb, fn37_jumpArb, fn38_nextPc
     , fn39_fetchStep, fn40_decompStep, fn41_stageRegsStep, fn42_regFileNext
     , fn43_mulDiv, fn44_aesZkn, fn45_csrTrapNext, fn46_mmuNext
     , fn47_icacheNext, fn48_dcacheNext, fn49_dbusAxiNext
     , fn50_debugAclkMoore, fn51_stepDebugAclk, fn52_stepJtagTckPos, fn53_stepJtagTckNeg
     , fn54_stepCpuAclk, fn55_vexRiscvCore, fn56_ram512x64, fn57_ram128x22
     , fn58_ram1024x32Mask4, fn59_stepVexCacheSrams, fn60_baochip1xCoreStep
     , fn61_baochip1xSiliconWrap ]

/-- Canonical `W2AG` v1 `SizedBytes` encoding of `baochip1xModWordPkg` built via per-module
`encodeModWordFnSized` and `O(k)` `FastEncode.sbConcatList`. -/
def baochip1xQuartzPkgSb : SizedBytes :=
  encodeModWordPkgSized baochip1xModWordPkg

end

public section

/-! ## 2. Top-Level `u32` Range Proofs, `baochip1xQuartzPkgSb_valid`, & `parseModWordPkg` -/

theorem fn54_u32 : modWordFnWordsU32 fn54_stepCpuAclk = true := rfl
theorem fn55_u32 : modWordFnWordsU32 fn55_vexRiscvCore = true := rfl
theorem fn56_u32 : modWordFnWordsU32 fn56_ram512x64 = true := rfl
theorem fn57_u32 : modWordFnWordsU32 fn57_ram128x22 = true := rfl
theorem fn58_u32 : modWordFnWordsU32 fn58_ram1024x32Mask4 = true := rfl
theorem fn59_u32 : modWordFnWordsU32 fn59_stepVexCacheSrams = true := rfl
theorem fn60_u32 : modWordFnWordsU32 fn60_baochip1xCoreStep = true := rfl
theorem fn61_u32 : modWordFnWordsU32 fn61_baochip1xSiliconWrap = true := rfl

private theorem topFns_all_u32 : ∀ f ∈ topFns.toList, modWordFnWordsU32 f = true := by
  intro f hf
  change f ∈
    [ fn54_stepCpuAclk, fn55_vexRiscvCore, fn56_ram512x64, fn57_ram128x22
    , fn58_ram1024x32Mask4, fn59_stepVexCacheSrams, fn60_baochip1xCoreStep
    , fn61_baochip1xSiliconWrap ] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fn54_u32
  · exact fn55_u32
  · exact fn56_u32
  · exact fn57_u32
  · exact fn58_u32
  · exact fn59_u32
  · exact fn60_u32
  · exact fn61_u32

private theorem baochip1xModWordPkg_all_u32 :
    ∀ f ∈ baochip1xModWordPkg.fns.toList, modWordFnWordsU32 f = true := by
  intro f hf
  have hSplit : baochip1xModWordPkg.fns.toList =
      socFns.toList ++ vexCombFns.toList ++ vexSeqFns.toList ++ topFns.toList := rfl
  rw [hSplit, List.mem_append, List.mem_append, List.mem_append] at hf
  rcases hf with ((h1 | h2) | h3) | h4
  · exact socFns_all_u32 f h1
  · exact vexCombFns_all_u32 f h2
  · exact vexSeqFns_all_u32 f h3
  · exact topFns_all_u32 f h4

/-- `baochip1xQuartzPkgSb` is a canonical valid `SizedBytes` (`<= std3`). -/
theorem baochip1xQuartzPkgSb_valid : baochip1xQuartzPkgSb.Valid :=
  encodeModWordPkgSized_valid baochip1xModWordPkg (by decide) baochip1xModWordPkg_all_u32

/-- Exact `W2AG` v1 parser roundtrip: `parseModWordPkg baochip1xQuartzPkgSb.toList` recovers
`baochip1xModWordPkg` identically (`<= std3`, `0` full-stream kernel parsing!). -/
theorem baochip1xQuartzPkgSb_parse :
    parseModWordPkg baochip1xQuartzPkgSb.toList = some baochip1xModWordPkg :=
  parseModWordPkg_encodeModWordPkgSized baochip1xModWordPkg (by decide) baochip1xModWordPkg_all_u32

/-! ## 3. Complete `62`-Module `checkWf` & `qBaochip1xSiliconWrap` Soundness (`<= std3`) -/

private theorem pkg_fns_eq :
    baochip1xModWordPkg.fns = ((socFns ++ vexCombFns) ++ vexSeqFns) ++ topFns := rfl

private theorem getElem_append4 {α : Type} (a b c d : Array α) (i : Nat)
    (hi : i < (((a ++ b) ++ c) ++ d).size) :
    (((a ++ b) ++ c) ++ d)[i]'hi =
      if h1 : i < a.size then a[i]'h1
      else if h2 : i < a.size + b.size then b[i - a.size]'(by omega)
      else if h3 : i < a.size + b.size + c.size then c[i - (a.size + b.size)]'(by omega)
      else d[i - (a.size + b.size + c.size)]'(by simp only [Array.size_append] at hi; omega) := by
  by_cases h1 : i < a.size
  · have h12 : i < (a ++ b).size := by simp only [Array.size_append]; omega
    have h123 : i < ((a ++ b) ++ c).size := by simp only [Array.size_append]; omega
    simp only [h1, ↓reduceDIte, Array.getElem_append_left h123,
      Array.getElem_append_left h12, Array.getElem_append_left h1]
  · by_cases h2 : i < a.size + b.size
    · have h12 : i < (a ++ b).size := by simp only [Array.size_append]; omega
      have h123 : i < ((a ++ b) ++ c).size := by simp only [Array.size_append]; omega
      have hge : a.size ≤ i := by omega
      simp only [h1, h2, ↓reduceDIte, Array.getElem_append_left h123,
        Array.getElem_append_left h12, Array.getElem_append_right hge]
    · by_cases h3 : i < a.size + b.size + c.size
      · have h123 : i < ((a ++ b) ++ c).size := by simp only [Array.size_append]; omega
        have hge : (a ++ b).size ≤ i := by simp only [Array.size_append]; omega
        simp only [h1, h2, h3, ↓reduceDIte, Array.getElem_append_left h123,
          Array.getElem_append_right hge, Array.size_append]
      · have hge : ((a ++ b) ++ c).size ≤ i := by simp only [Array.size_append]; omega
        simp only [h1, h2, h3, ↓reduceDIte, Array.getElem_append_right hge, Array.size_append]

private theorem baochip1x_callees_and_sound :
    baochip1xModWordPkg.checkWf = true ∧
    (∀ (st : Baochip1xState.interp) (wInp : Baochip1xSiliconWrapIn.interp),
      baochip1xModWordPkg.evalFn (baochip1xModWordPkg.fns.size - 1)
        ((QType.pair Baochip1xState Baochip1xSiliconWrapIn).pack (st, wInp)) =
      (QType.pair Baochip1xState Baochip1xOut).pack (qBaochip1xSiliconWrap.stepFn st wInp)) ∧
    CalleesOk baochip1xModWordPkg (baochip1xModWordPkg.fns.size - 1)
      baochip1xSiliconWrapCallees (qBaochip1xSiliconWrap.step QType.interp QType.interpFn) := by
  let pkg := baochip1xModWordPkg
  have ⟨hSocWf, hs18⟩ := soc_wf_and_sound pkg
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hs19 := flattenModQFnsOpt_sound pkg 19 [] _ rfl DbusAxi.dbusAxiFullOut_wf trivial
  have hs20 := flattenModQFnsOpt_sound pkg 20 [] _ rfl CsrTrap.csrTrapEarlyMod_wf trivial
  have hs21 := flattenModQFnsOpt_sound pkg 21 [] _ rfl Mmu.mmuLookup_wf trivial
  have hs22 := flattenModQFnsOpt_sound pkg 22 [] ICache.icacheLookupFn rfl
    ICache.icacheLookupFn_wf trivial
  have hs23 := flattenModQFnsOpt_sound pkg 23 [] _ rfl Decode.rvcDecomp_wf trivial
  have hs24 := flattenModQFnsOpt_sound pkg 24 [] _ rfl Decode.rv32Decode_wf trivial
  have hs25 := flattenModQFnsOpt_sound pkg 25 [] _ rfl DataCache.dcacheWbCombMod_wf trivial
  have hs26 := flattenModQFnsOpt_sound pkg 26 [] AluBranchShift.srcPluginFn rfl
    AluBranchShift.srcPluginFn_wf trivial
  have hs27 := flattenModQFnsOpt_sound pkg 27 [] AluBranchShift.intAluFn rfl
    AluBranchShift.intAluFn_wf trivial
  have hs28 := flattenModQFnsOpt_sound pkg 28 [] AluBranchShift.branchUnitFn rfl
    AluBranchShift.branchUnitFn_wf trivial
  have hs29 := flattenModQFnsOpt_sound pkg 29 [] AluBranchShift.shiftStage1Fn rfl
    AluBranchShift.shiftStage1Fn_wf trivial
  have hs30 := flattenModQFnsOpt_sound pkg 30 [] AluBranchShift.memResultMuxFn rfl
    AluBranchShift.memResultMuxFn_wf trivial
  have hs31 := flattenModQFnsOpt_sound pkg 31 [] _ rfl Lsu.lsuStoreAlignMod_wf trivial
  have hs32 := flattenModQFnsOpt_sound pkg 32 [] RegFile.wbStageCombFn rfl
    RegFile.wbStageCombFn_wf trivial
  have hs33 := flattenModQFnsOpt_sound pkg 33 [] _ rfl CsrTrap.csrRmwMod_wf trivial
  have hs34 := flattenModQFnsOpt_sound pkg 34 [] _ rfl PipeArb.wbCommitEval_wf trivial
  have hs35 := flattenModQFnsOpt_sound pkg 35 [] _ rfl RegFile.resolveOperand_wf trivial
  have hs36 := flattenModQFnsOpt_sound pkg 36 [] _ rfl PipeArb.fourStageArb_wf trivial
  have hs37 := flattenModQFnsOpt_sound pkg 37 [] _ rfl PipeArb.jumpArb_wf trivial
  have hs38 := flattenModQFnsOpt_sound pkg 38 [] Fetch.nextPcFn rfl Fetch.nextPcFn_wf trivial
  have hs39 := flattenModQFnsOpt_sound pkg 39 [] _ rfl Fetch.qFetchStep_wf.1 trivial
  have hs40 := flattenModQFnsOpt_sound pkg 40 [] _ rfl Fetch.qDecompStep_wf.1 trivial
  have hs41 := flattenModQFnsOpt_sound pkg 41 [] _ rfl StageRegs.qStageRegsStep_wf.1 trivial
  have hs42 := flattenModQFnsOpt_sound pkg 42 [] _ rfl RegFile.qRegFileNext_wf.1 trivial
  have hs43 := flattenModQFnsOpt_sound pkg 43 [] _ rfl MulDiv.qMulDiv_wf.1 trivial
  have hs44 := flattenModQFnsOpt_sound pkg 44 [] _ rfl AesZkn.qAesZkn_wf.1 trivial
  have hs45 := flattenModQFnsOpt_sound pkg 45 [] _ rfl CsrTrap.csrTrapNextMod_wf trivial
  have hs46 := flattenModQFnsOpt_sound pkg 46 [] _ rfl Mmu.mmuNext_wf trivial
  have hs47 := flattenModQFnsOpt_sound pkg 47 [] ICache.icacheNextFn rfl
    ICache.icacheNextFn_wf trivial
  have hs48 := flattenModQFnsOpt_sound pkg 48 [] _ rfl DataCache.dcacheNextMod_wf trivial
  have hs49 := flattenModQFnsOpt_sound pkg 49 [] _ rfl DbusAxi.dbusAxiNext_wf trivial
  have hs50 := flattenModQFnsOpt_sound pkg 50 [] _ rfl Debug.debugAclkMooreOut_wf trivial
  have hs51 := flattenModQFnsOpt_sound pkg 51 [] _ rfl Debug.stepDebugAclk_wf trivial
  have hs52 := flattenModQFnsOpt_sound pkg 52 [] _ rfl Debug.stepJtagTckPos_wf trivial
  have hs53 := flattenModQFnsOpt_sound pkg 53 [] _ rfl Debug.stepJtagTckNeg_wf trivial
  have hCal54 : CalleesOk pkg 54 stepCpuAclkCallees
      (Core.stepCpuAclk.body QType.interp QType.interpFn) := by
    dsimp only [stepCpuAclkCallees, Core.stepCpuAclk]
    refine calleesOk_bindQFns DbusAxi.dbusAxiFullOut_wf _ _ (by decide)
      ⟨fn19_dbusAxiFullOut, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs19 ?_
    refine calleesOk_bindQFns CsrTrap.csrTrapEarlyMod_wf _ _ (by decide)
      ⟨fn20_csrTrapEarly, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs20 ?_
    refine calleesOk_bindQFns Mmu.mmuLookup_wf _ _ (by decide)
      ⟨fn21_mmuLookup, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs21 ?_
    refine calleesOk_bindQFns ICache.icacheLookupFn_wf _ _ (by decide)
      ⟨fn22_icacheLookup, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs22 ?_
    refine calleesOk_bindQFns Decode.rvcDecomp_wf _ _ (by decide)
      ⟨fn23_rvcDecomp, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs23 ?_
    refine calleesOk_bindQFns Decode.rv32Decode_wf _ _ (by decide)
      ⟨fn24_rv32Decode, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs24 ?_
    refine calleesOk_bindQFns DataCache.dcacheWbCombMod_wf _ _ (by decide)
      ⟨fn25_dcacheWbComb, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs25 ?_
    refine calleesOk_bindQFns AluBranchShift.srcPluginFn_wf _ _ (by decide)
      ⟨fn26_srcPlugin, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs26 ?_
    refine calleesOk_bindQFns AluBranchShift.intAluFn_wf _ _ (by decide)
      ⟨fn27_intAlu, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs27 ?_
    refine calleesOk_bindQFns AluBranchShift.branchUnitFn_wf _ _ (by decide)
      ⟨fn28_branchUnit, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs28 ?_
    refine calleesOk_bindQFns AluBranchShift.shiftStage1Fn_wf _ _ (by decide)
      ⟨fn29_shiftStage1, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs29 ?_
    refine calleesOk_bindQFns AluBranchShift.memResultMuxFn_wf _ _ (by decide)
      ⟨fn30_memResultMux, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs30 ?_
    refine calleesOk_bindQFns Lsu.lsuStoreAlignMod_wf _ _ (by decide)
      ⟨fn31_lsuStoreAlign, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs31 ?_
    refine calleesOk_bindQFns RegFile.wbStageCombFn_wf _ _ (by decide)
      ⟨fn32_wbStageComb, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs32 ?_
    refine calleesOk_bindQFns CsrTrap.csrRmwMod_wf _ _ (by decide)
      ⟨fn33_csrRmw, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs33 ?_
    refine calleesOk_bindQFns PipeArb.wbCommitEval_wf _ _ (by decide)
      ⟨fn34_wbCommitEval, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs34 ?_
    refine calleesOk_bindQFns RegFile.resolveOperand_wf _ _ (by decide)
      ⟨fn35_resolveOperand, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs35 ?_
    refine calleesOk_bindQFns PipeArb.fourStageArb_wf _ _ (by decide)
      ⟨fn36_fourStageArb, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs36 ?_
    refine calleesOk_bindQFns PipeArb.jumpArb_wf _ _ (by decide)
      ⟨fn37_jumpArb, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs37 ?_
    refine calleesOk_bindQFns Fetch.nextPcFn_wf _ _ (by decide)
      ⟨fn38_nextPc, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs38 ?_
    refine calleesOk_bindQFns Fetch.qFetchStep_wf.1 _ _ (by decide)
      ⟨fn39_fetchStep, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs39 ?_
    refine calleesOk_bindQFns Fetch.qDecompStep_wf.1 _ _ (by decide)
      ⟨fn40_decompStep, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs40 ?_
    refine calleesOk_bindQFns StageRegs.qStageRegsStep_wf.1 _ _ (by decide)
      ⟨fn41_stageRegsStep, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs41 ?_
    refine calleesOk_bindQFns RegFile.qRegFileNext_wf.1 _ _ (by decide)
      ⟨fn42_regFileNext, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs42 ?_
    refine calleesOk_bindQFns MulDiv.qMulDiv_wf.1 _ _ (by decide)
      ⟨fn43_mulDiv, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs43 ?_
    refine calleesOk_bindQFns AesZkn.qAesZkn_wf.1 _ _ (by decide)
      ⟨fn44_aesZkn, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs44 ?_
    refine calleesOk_bindQFns CsrTrap.csrTrapNextMod_wf _ _ (by decide)
      ⟨fn45_csrTrapNext, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs45 ?_
    refine calleesOk_bindQFns Mmu.mmuNext_wf _ _ (by decide)
      ⟨fn46_mmuNext, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs46 ?_
    refine calleesOk_bindQFns ICache.icacheNextFn_wf _ _ (by decide)
      ⟨fn47_icacheNext, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs47 ?_
    refine calleesOk_bindQFns DataCache.dcacheNextMod_wf _ _ (by decide)
      ⟨fn48_dcacheNext, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs48 ?_
    exact calleesOk_bindQFns_last DbusAxi.dbusAxiNext_wf _ (by decide)
      ⟨fn49_dbusAxiNext, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs49 trivial
  have hs54 := flattenModQFnsOpt_sound pkg 54 stepCpuAclkCallees Core.stepCpuAclk.body rfl
    Core.stepCpuAclk_wf hCal54
  have hCal55 : CalleesOk pkg 55 vexCoreCallees
      (Core.qVexRiscvCore.step QType.interp QType.interpFn) := by
    dsimp only [vexCoreCallees, Core.qVexRiscvCore, mkSeq]
    refine calleesOk_bindQFns Debug.debugAclkMooreOut_wf _ _ (by decide)
      ⟨fn50_debugAclkMoore, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs50 ?_
    refine calleesOk_bindQFns Core.stepCpuAclk_wf _ _ (by decide)
      ⟨fn54_stepCpuAclk, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs54 ?_
    refine calleesOk_bindQFns Debug.stepDebugAclk_wf _ _ (by decide)
      ⟨fn51_stepDebugAclk, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs51 ?_
    refine calleesOk_bindQFns Debug.stepJtagTckPos_wf _ _ (by decide)
      ⟨fn52_stepJtagTckPos, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs52 ?_
    exact calleesOk_bindQFns_last Debug.stepJtagTckNeg_wf _ (by decide)
      ⟨fn53_stepJtagTckNeg, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs53 trivial
  have hs55 := flattenModQFnsOpt_sound pkg 55 vexCoreCallees Core.qVexRiscvCore.step rfl
    Core.qVexRiscvCore_wf.1 hCal55
  have hs56 := flattenModQFnsOpt_sound pkg 56 [] qRam512x64.step rfl qRam512x64_wf.1 trivial
  have hs57 := flattenModQFnsOpt_sound pkg 57 [] qRam128x22.step rfl qRam128x22_wf.1 trivial
  have hs58 := flattenModQFnsOpt_sound pkg 58 [] qRam1024x32Mask4.step rfl
    qRam1024x32Mask4_wf.1 trivial
  have hCal59 : CalleesOk pkg 59 stepVexCacheSramsCallees
      (stepVexCacheSramsFn QType.interp QType.interpFn) := by
    dsimp only [stepVexCacheSramsCallees, stepVexCacheSramsFn]
    refine calleesOk_bindQFns qRam512x64_wf.1 _ _ (by decide)
      ⟨fn56_ram512x64, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs56 ?_
    refine calleesOk_bindQFns qRam128x22_wf.1 _ _ (by decide)
      ⟨fn57_ram128x22, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs57 ?_
    exact calleesOk_bindQFns_last qRam1024x32Mask4_wf.1 _ (by decide)
      ⟨fn58_ram1024x32Mask4, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs58 trivial
  have hs59 := flattenModQFnsOpt_sound pkg 59 stepVexCacheSramsCallees stepVexCacheSramsFn rfl
    stepVexCacheSramsFn_wf hCal59
  have hCal60 : CalleesOk pkg 60 baochip1xCoreStepCallees
      (baochip1xCoreStepFn QType.interp QType.interpFn) := by
    dsimp only [baochip1xCoreStepCallees, baochip1xCoreStepFn]
    refine calleesOk_bindQFns DbusAxi.dbusAxiFullOut_wf _ _ (by decide)
      ⟨fn19_dbusAxiFullOut, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs19 ?_
    refine calleesOk_bindQFns Debug.debugAclkMooreOut_wf _ _ (by decide)
      ⟨fn50_debugAclkMoore, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs50 ?_
    refine calleesOk_bindQFns qCramAxiSoc_wf.1 _ _ (by decide)
      ⟨fn18_cramAxiSoc, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs18 ?_
    refine calleesOk_bindQFns Core.qVexRiscvCore_wf.1 _ _ (by decide)
      ⟨fn55_vexRiscvCore, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs55 ?_
    exact calleesOk_bindQFns_last stepVexCacheSramsFn_wf _ (by decide)
      ⟨fn59_stepVexCacheSrams, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩
      hs59 trivial
  have hs60 := flattenModQFnsOpt_sound pkg 60 baochip1xCoreStepCallees baochip1xCoreStepFn rfl
    baochip1xCoreStepFn_wf hCal60
  have hCal61 : CalleesOk pkg 61 baochip1xSiliconWrapCallees
      (qBaochip1xSiliconWrap.step QType.interp QType.interpFn) := by
    dsimp only [baochip1xSiliconWrapCallees, qBaochip1xSiliconWrap, mkSeq]
    exact calleesOk_bindQFns_last baochip1xCoreStepFn_wf _ (by decide)
      ⟨fn60_baochip1xCoreStep, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩
      hs60 trivial
  have hs61 := flattenModQFnsOpt_sound pkg 61 baochip1xSiliconWrapCallees
    qBaochip1xSiliconWrap.step rfl qBaochip1xSiliconWrap_wf.1 hCal61
  refine ⟨?_, ?_, hCal61⟩
  · refine ModWordPkg.checkWf_of_forall pkg fun i hi => ?_
    have hi62 : i < 62 := hi
    have hAt : pkg.fns[i]'hi =
        (((socFns ++ vexCombFns) ++ vexSeqFns) ++ topFns)[i]'(by rwa [← pkg_fns_eq]) := by
      congr 1
    rw [hAt, getElem_append4]
    have hSz1 : socFns.size = 19 := rfl
    have hSz2 : vexCombFns.size = 20 := rfl
    have hSz3 : vexSeqFns.size = 15 := rfl
    by_cases h19 : i < 19
    · have h1 : i < socFns.size := by omega
      simp only [h1, ↓reduceDIte]
      exact hSocWf i h19
    · by_cases h39 : i < 39
      · have h1 : ¬(i < socFns.size) := by omega
        have h2 : i < socFns.size + vexCombFns.size := by omega
        simp only [h1, h2, ↓reduceDIte]
        have hIdx : 19 + (i - 19) = i := by omega
        have h := vexComb_checkWf pkg (i - 19) (by omega)
        rw [hIdx] at h
        exact h
      · by_cases h54 : i < 54
        · have h1 : ¬(i < socFns.size) := by omega
          have h2 : ¬(i < socFns.size + vexCombFns.size) := by omega
          have h3 : i < socFns.size + vexCombFns.size + vexSeqFns.size := by omega
          simp only [h1, h2, h3, ↓reduceDIte]
          have hIdx : 39 + (i - 39) = i := by omega
          have h := vexSeq_checkWf pkg (i - 39) (by omega)
          rw [hIdx] at h
          exact h
        · have h1 : ¬(i < socFns.size) := by omega
          have h2 : ¬(i < socFns.size + vexCombFns.size) := by omega
          have h3 : ¬(i < socFns.size + vexCombFns.size + vexSeqFns.size) := by omega
          simp only [h1, h2, h3, ↓reduceDIte]
          have hSz4 : topFns.size = 8 := rfl
          have hTop : ∀ (j : Nat) (hj : j < 8), (topFns[j]'hj).checkWf pkg (54 + j) = true := by
            intro j hj
            match j, hj with
            | 0, _ => exact flattenModQFnsOpt_checkWf pkg 54 stepCpuAclkCallees
                        Core.stepCpuAclk.body Core.stepCpuAclk_wf hCal54
            | 1, _ => exact flattenModQSeq_checkWf pkg 55 vexCoreCallees
                        Core.qVexRiscvCore Core.qVexRiscvCore_wf hCal55
            | 2, _ => exact flattenModQSeq_checkWf pkg 56 [] qRam512x64 qRam512x64_wf trivial
            | 3, _ => exact flattenModQSeq_checkWf pkg 57 [] qRam128x22 qRam128x22_wf trivial
            | 4, _ => exact flattenModQSeq_checkWf pkg 58 [] qRam1024x32Mask4
                        qRam1024x32Mask4_wf trivial
            | 5, _ => exact flattenModQFnsOpt_checkWf pkg 59 stepVexCacheSramsCallees
                        stepVexCacheSramsFn stepVexCacheSramsFn_wf hCal59
            | 6, _ => exact flattenModQFnsOpt_checkWf pkg 60 baochip1xCoreStepCallees
                        baochip1xCoreStepFn baochip1xCoreStepFn_wf hCal60
            | 7, _ => exact flattenModQSeq_checkWf pkg 61 baochip1xSiliconWrapCallees
                        qBaochip1xSiliconWrap qBaochip1xSiliconWrap_wf hCal61
            | _ + 8, _ => omega
          have hIdx : 54 + (i - 54) = i := by omega
          have h := hTop (i - 54) (by omega)
          rw [hIdx] at h
          exact h
  · intro st wInp
    exact ModWordPkg.evalFn_eq_of_evalFnW_defeq pkg 61
      ((QType.pair Baochip1xState Baochip1xSiliconWrapIn).pack (st, wInp))
      ((QType.pair Baochip1xState Baochip1xOut).pack (qBaochip1xSiliconWrap.stepFn st wInp))
      (hs61 (st, wInp))

/-- **Package Well-Formedness (`<= std3`, `0` `_native_obs`):** all `62` modular functions of
`baochip1xModWordPkg` pass `ModWordPkg.checkWf`. -/
theorem baochip1xModWordPkg_wf : baochip1xModWordPkg.checkWf = true :=
  baochip1x_callees_and_sound.1

/-- **Complete `11,548`-FF End-to-End Modular Word-Level Soundness (`<= std3`, `0` `_native_obs`):**
Evaluating the top entry of `baochip1xModWordPkg` agrees bit-for-bit with
`qBaochip1xSiliconWrap.stepFn` under `QType.pack` for EVERY `(st, wInp)`! -/
theorem baochip1xModWordPkg_sound (st : Baochip1xState.interp)
    (wInp : Baochip1xSiliconWrapIn.interp) :
    baochip1xModWordPkg.evalFn (baochip1xModWordPkg.fns.size - 1)
      ((QType.pair Baochip1xState Baochip1xSiliconWrapIn).pack (st, wInp)) =
    (QType.pair Baochip1xState Baochip1xOut).pack (qBaochip1xSiliconWrap.stepFn st wInp) :=
  baochip1x_callees_and_sound.2.1 st wInp

/-- Public `CalleesOk` witness for the top function `fn61_baochip1xSiliconWrap` of
`baochip1xModWordPkg`, feeding `SiliconMiterBridge.ModWordLeftBundle` directly (`<= std3`). -/
theorem baochip1xModWordPkg_calleesOk :
    CalleesOk baochip1xModWordPkg (baochip1xModWordPkg.fns.size - 1)
      baochip1xSiliconWrapCallees (qBaochip1xSiliconWrap.step QType.interp QType.interpFn) :=
  baochip1x_callees_and_sound.2.2

/-- Public root-function identity for `baochip1xModWordPkg` (`<= std3`). -/
theorem baochip1xModWordPkg_root :
    baochip1xModWordPkg.fns[baochip1xModWordPkg.fns.size - 1]? =
      some (flattenModQSeq baochip1xSiliconWrapCallees qBaochip1xSiliconWrap) :=
  rfl

/-- info: 'QuartzWordCerts.baochip1xModWordPkg_calleesOk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms baochip1xModWordPkg_calleesOk

/-- info: 'QuartzWordCerts.baochip1xModWordPkg_wf' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms baochip1xModWordPkg_wf

/-- info: 'QuartzWordCerts.baochip1xModWordPkg_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms baochip1xModWordPkg_sound

/-- info: 'QuartzWordCerts.baochip1xQuartzPkgSb_valid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms baochip1xQuartzPkgSb_valid

/-- info: 'QuartzWordCerts.baochip1xQuartzPkgSb_parse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms baochip1xQuartzPkgSb_parse

end

end QuartzWordCerts
