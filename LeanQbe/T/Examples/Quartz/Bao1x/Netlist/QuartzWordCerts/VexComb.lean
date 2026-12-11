/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.QuartzWordCerts.Codec
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.DbusAxi
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.CsrTrap
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Mmu
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.ICache
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.DataCache
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.AluBranchShift
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Lsu
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.RegFile
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.PipeArb
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Fetch

/-!
# Modular `W2AG` v1 Word-Level Certificates for `VexRiscv` Combinational Leaves (`19..38`)

Pure `<= std3` modular flattening of all `20` combinational leaf units invoked by `stepCpuAclk`
(compiling 100% in parallel with `QuartzWordCerts.Soc` and `QuartzWordCerts.VexSeq`).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace QuartzWordCerts.VexComb

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv

@[expose] public section

/-! ## 1. `20` Combinational `VexRiscv` `ModWordFn` Definitions (`19..38`) -/

def fn19_dbusAxiFullOut : ModWordFn := flattenModQFnsOpt [] DbusAxi.dbusAxiFullOut.body
def fn20_csrTrapEarly : ModWordFn := flattenModQFnsOpt [] CsrTrap.csrTrapEarlyMod.body
def fn21_mmuLookup : ModWordFn := flattenModQFnsOpt [] Mmu.mmuLookup.body
def fn22_icacheLookup : ModWordFn := flattenModQFnsOpt [] ICache.icacheLookupFn
def fn23_rvcDecomp : ModWordFn := flattenModQFnsOpt [] Decode.rvcDecomp.body
def fn24_rv32Decode : ModWordFn := flattenModQFnsOpt [] Decode.rv32Decode.body
def fn25_dcacheWbComb : ModWordFn := flattenModQFnsOpt [] DataCache.dcacheWbCombMod.body
def fn26_srcPlugin : ModWordFn := flattenModQFnsOpt [] AluBranchShift.srcPluginFn
def fn27_intAlu : ModWordFn := flattenModQFnsOpt [] AluBranchShift.intAluFn
def fn28_branchUnit : ModWordFn := flattenModQFnsOpt [] AluBranchShift.branchUnitFn
def fn29_shiftStage1 : ModWordFn := flattenModQFnsOpt [] AluBranchShift.shiftStage1Fn
def fn30_memResultMux : ModWordFn := flattenModQFnsOpt [] AluBranchShift.memResultMuxFn
def fn31_lsuStoreAlign : ModWordFn := flattenModQFnsOpt [] Lsu.lsuStoreAlignMod.body
def fn32_wbStageComb : ModWordFn := flattenModQFnsOpt [] RegFile.wbStageCombFn
def fn33_csrRmw : ModWordFn := flattenModQFnsOpt [] CsrTrap.csrRmwMod.body
def fn34_wbCommitEval : ModWordFn := flattenModQFnsOpt [] PipeArb.wbCommitEval.body
def fn35_resolveOperand : ModWordFn := flattenModQFnsOpt [] RegFile.resolveOperand.body
def fn36_fourStageArb : ModWordFn := flattenModQFnsOpt [] PipeArb.fourStageArb.body
def fn37_jumpArb : ModWordFn := flattenModQFnsOpt [] PipeArb.jumpArb.body
def fn38_nextPc : ModWordFn := flattenModQFnsOpt [] Fetch.nextPcFn

/-- All `20` combinational `VexRiscv` leaf functions (`19..38`). -/
def vexCombFns : Array ModWordFn :=
  #[ fn19_dbusAxiFullOut, fn20_csrTrapEarly, fn21_mmuLookup, fn22_icacheLookup
   , fn23_rvcDecomp, fn24_rv32Decode, fn25_dcacheWbComb, fn26_srcPlugin
   , fn27_intAlu, fn28_branchUnit, fn29_shiftStage1, fn30_memResultMux
   , fn31_lsuStoreAlign, fn32_wbStageComb, fn33_csrRmw, fn34_wbCommitEval
   , fn35_resolveOperand, fn36_fourStageArb, fn37_jumpArb, fn38_nextPc ]

end

public section

/-! ## 2. Per-Module `u32` Range Certificates (`<= std3`) -/

theorem fn19_u32 : modWordFnWordsU32 fn19_dbusAxiFullOut = true := rfl
theorem fn20_u32 : modWordFnWordsU32 fn20_csrTrapEarly = true := rfl
theorem fn21_u32 : modWordFnWordsU32 fn21_mmuLookup = true := rfl
theorem fn22_u32 : modWordFnWordsU32 fn22_icacheLookup = true := rfl
theorem fn23_u32 : modWordFnWordsU32 fn23_rvcDecomp = true := rfl
theorem fn24_u32 : modWordFnWordsU32 fn24_rv32Decode = true := rfl
theorem fn25_u32 : modWordFnWordsU32 fn25_dcacheWbComb = true := rfl
theorem fn26_u32 : modWordFnWordsU32 fn26_srcPlugin = true := rfl
theorem fn27_u32 : modWordFnWordsU32 fn27_intAlu = true := rfl
theorem fn28_u32 : modWordFnWordsU32 fn28_branchUnit = true := rfl
theorem fn29_u32 : modWordFnWordsU32 fn29_shiftStage1 = true := rfl
theorem fn30_u32 : modWordFnWordsU32 fn30_memResultMux = true := rfl
theorem fn31_u32 : modWordFnWordsU32 fn31_lsuStoreAlign = true := rfl
theorem fn32_u32 : modWordFnWordsU32 fn32_wbStageComb = true := rfl
theorem fn33_u32 : modWordFnWordsU32 fn33_csrRmw = true := rfl
theorem fn34_u32 : modWordFnWordsU32 fn34_wbCommitEval = true := rfl
theorem fn35_u32 : modWordFnWordsU32 fn35_resolveOperand = true := rfl
theorem fn36_u32 : modWordFnWordsU32 fn36_fourStageArb = true := rfl
theorem fn37_u32 : modWordFnWordsU32 fn37_jumpArb = true := rfl
theorem fn38_u32 : modWordFnWordsU32 fn38_nextPc = true := rfl

theorem vexCombFns_all_u32 : ∀ f ∈ vexCombFns.toList, modWordFnWordsU32 f = true := by
  intro f hf
  change f ∈
    [ fn19_dbusAxiFullOut, fn20_csrTrapEarly, fn21_mmuLookup, fn22_icacheLookup
    , fn23_rvcDecomp, fn24_rv32Decode, fn25_dcacheWbComb, fn26_srcPlugin
    , fn27_intAlu, fn28_branchUnit, fn29_shiftStage1, fn30_memResultMux
    , fn31_lsuStoreAlign, fn32_wbStageComb, fn33_csrRmw, fn34_wbCommitEval
    , fn35_resolveOperand, fn36_fourStageArb, fn37_jumpArb, fn38_nextPc ] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fn19_u32
  · exact fn20_u32
  · exact fn21_u32
  · exact fn22_u32
  · exact fn23_u32
  · exact fn24_u32
  · exact fn25_u32
  · exact fn26_u32
  · exact fn27_u32
  · exact fn28_u32
  · exact fn29_u32
  · exact fn30_u32
  · exact fn31_u32
  · exact fn32_u32
  · exact fn33_u32
  · exact fn34_u32
  · exact fn35_u32
  · exact fn36_u32
  · exact fn37_u32
  · exact fn38_u32

/-! ## 3. Parametric `checkWf` Lemma for Slots `19..38` -/

theorem vexComb_checkWf (pkg : ModWordPkg) :
    ∀ (j : Nat) (hj : j < 20), (vexCombFns[j]'hj).checkWf pkg (19 + j) = true := by
  intro j hj
  match j, hj with
  | 0, _  => exact flattenModQFnsOpt_checkWf pkg 19 [] _ DbusAxi.dbusAxiFullOut_wf trivial
  | 1, _  => exact flattenModQFnsOpt_checkWf pkg 20 [] _ CsrTrap.csrTrapEarlyMod_wf trivial
  | 2, _  => exact flattenModQFnsOpt_checkWf pkg 21 [] _ Mmu.mmuLookup_wf trivial
  | 3, _  => exact flattenModQFnsOpt_checkWf pkg 22 [] ICache.icacheLookupFn
               ICache.icacheLookupFn_wf trivial
  | 4, _  => exact flattenModQFnsOpt_checkWf pkg 23 [] _ Decode.rvcDecomp_wf trivial
  | 5, _  => exact flattenModQFnsOpt_checkWf pkg 24 [] _ Decode.rv32Decode_wf trivial
  | 6, _  => exact flattenModQFnsOpt_checkWf pkg 25 [] _ DataCache.dcacheWbCombMod_wf trivial
  | 7, _  => exact flattenModQFnsOpt_checkWf pkg 26 [] AluBranchShift.srcPluginFn
               AluBranchShift.srcPluginFn_wf trivial
  | 8, _  => exact flattenModQFnsOpt_checkWf pkg 27 [] AluBranchShift.intAluFn
               AluBranchShift.intAluFn_wf trivial
  | 9, _  => exact flattenModQFnsOpt_checkWf pkg 28 [] AluBranchShift.branchUnitFn
               AluBranchShift.branchUnitFn_wf trivial
  | 10, _ => exact flattenModQFnsOpt_checkWf pkg 29 [] AluBranchShift.shiftStage1Fn
               AluBranchShift.shiftStage1Fn_wf trivial
  | 11, _ => exact flattenModQFnsOpt_checkWf pkg 30 [] AluBranchShift.memResultMuxFn
               AluBranchShift.memResultMuxFn_wf trivial
  | 12, _ => exact flattenModQFnsOpt_checkWf pkg 31 [] _ Lsu.lsuStoreAlignMod_wf trivial
  | 13, _ => exact flattenModQFnsOpt_checkWf pkg 32 [] RegFile.wbStageCombFn
               RegFile.wbStageCombFn_wf trivial
  | 14, _ => exact flattenModQFnsOpt_checkWf pkg 33 [] _ CsrTrap.csrRmwMod_wf trivial
  | 15, _ => exact flattenModQFnsOpt_checkWf pkg 34 [] _ PipeArb.wbCommitEval_wf trivial
  | 16, _ => exact flattenModQFnsOpt_checkWf pkg 35 [] _ RegFile.resolveOperand_wf trivial
  | 17, _ => exact flattenModQFnsOpt_checkWf pkg 36 [] _ PipeArb.fourStageArb_wf trivial
  | 18, _ => exact flattenModQFnsOpt_checkWf pkg 37 [] _ PipeArb.jumpArb_wf trivial
  | 19, _ => exact flattenModQFnsOpt_checkWf pkg 38 [] Fetch.nextPcFn
               Fetch.nextPcFn_wf trivial
  | _ + 20, h => omega

end

end QuartzWordCerts.VexComb
