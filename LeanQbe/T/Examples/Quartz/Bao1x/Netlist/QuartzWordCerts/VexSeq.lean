/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.QuartzWordCerts.Codec
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Fetch
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.StageRegs
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.RegFile
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.MulDiv
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.AesZkn
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.CsrTrap
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Mmu
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.ICache
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.DataCache
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.DbusAxi
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Debug

/-!
# Modular `W2AG` v1 Word-Level Certificates for `VexRiscv` Sequential & Debug Leaves (`39..53`)

Pure `<= std3` modular flattening of the remaining `15` `VexRiscv` leaf units (`11` CPU next-state
steppers `39..49` + `4` Debug/JTAG domain units `50..53`, compiling 100% in parallel with
`QuartzWordCerts.Soc` and `QuartzWordCerts.VexComb`).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace QuartzWordCerts.VexSeq

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv

@[expose] public section

/-! ## 1. `15` Sequential & Debug `VexRiscv` `ModWordFn` Definitions (`39..53`) -/

def fn39_fetchStep : ModWordFn := flattenModQSeq [] Fetch.qFetchStep
def fn40_decompStep : ModWordFn := flattenModQSeq [] Fetch.qDecompStep
def fn41_stageRegsStep : ModWordFn := flattenModQSeq [] StageRegs.qStageRegsStep
def fn42_regFileNext : ModWordFn := flattenModQSeq [] RegFile.qRegFileNext
def fn43_mulDiv : ModWordFn := flattenModQSeq [] MulDiv.qMulDiv
def fn44_aesZkn : ModWordFn := flattenModQSeq [] AesZkn.qAesZkn
def fn45_csrTrapNext : ModWordFn := flattenModQFnsOpt [] CsrTrap.csrTrapNextMod.body
def fn46_mmuNext : ModWordFn := flattenModQFnsOpt [] Mmu.mmuNext.body
def fn47_icacheNext : ModWordFn := flattenModQFnsOpt [] ICache.icacheNextFn
def fn48_dcacheNext : ModWordFn := flattenModQFnsOpt [] DataCache.dcacheNextMod.body
def fn49_dbusAxiNext : ModWordFn := flattenModQFnsOpt [] DbusAxi.dbusAxiNext.body
def fn50_debugAclkMoore : ModWordFn := flattenModQFnsOpt [] Debug.debugAclkMooreOut.body
def fn51_stepDebugAclk : ModWordFn := flattenModQFnsOpt [] Debug.stepDebugAclk.body
def fn52_stepJtagTckPos : ModWordFn := flattenModQFnsOpt [] Debug.stepJtagTckPos.body
def fn53_stepJtagTckNeg : ModWordFn := flattenModQFnsOpt [] Debug.stepJtagTckNeg.body

/-- All `15` sequential/debug `VexRiscv` leaf functions (`39..53`). -/
def vexSeqFns : Array ModWordFn :=
  #[ fn39_fetchStep, fn40_decompStep, fn41_stageRegsStep, fn42_regFileNext
   , fn43_mulDiv, fn44_aesZkn, fn45_csrTrapNext, fn46_mmuNext
   , fn47_icacheNext, fn48_dcacheNext, fn49_dbusAxiNext
   , fn50_debugAclkMoore, fn51_stepDebugAclk, fn52_stepJtagTckPos, fn53_stepJtagTckNeg ]

end

public section

/-! ## 2. Per-Module `u32` Range Certificates (`<= std3`) -/

theorem fn39_u32 : modWordFnWordsU32 fn39_fetchStep = true := rfl
theorem fn40_u32 : modWordFnWordsU32 fn40_decompStep = true := rfl
theorem fn41_u32 : modWordFnWordsU32 fn41_stageRegsStep = true := rfl
theorem fn42_u32 : modWordFnWordsU32 fn42_regFileNext = true := rfl
theorem fn43_u32 : modWordFnWordsU32 fn43_mulDiv = true := rfl
theorem fn44_u32 : modWordFnWordsU32 fn44_aesZkn = true := rfl
theorem fn45_u32 : modWordFnWordsU32 fn45_csrTrapNext = true := rfl
theorem fn46_u32 : modWordFnWordsU32 fn46_mmuNext = true := rfl
theorem fn47_u32 : modWordFnWordsU32 fn47_icacheNext = true := rfl
theorem fn48_u32 : modWordFnWordsU32 fn48_dcacheNext = true := rfl
theorem fn49_u32 : modWordFnWordsU32 fn49_dbusAxiNext = true := rfl
theorem fn50_u32 : modWordFnWordsU32 fn50_debugAclkMoore = true := rfl
theorem fn51_u32 : modWordFnWordsU32 fn51_stepDebugAclk = true := rfl
theorem fn52_u32 : modWordFnWordsU32 fn52_stepJtagTckPos = true := rfl
theorem fn53_u32 : modWordFnWordsU32 fn53_stepJtagTckNeg = true := rfl

theorem vexSeqFns_all_u32 : ∀ f ∈ vexSeqFns.toList, modWordFnWordsU32 f = true := by
  intro f hf
  change f ∈
    [ fn39_fetchStep, fn40_decompStep, fn41_stageRegsStep, fn42_regFileNext
    , fn43_mulDiv, fn44_aesZkn, fn45_csrTrapNext, fn46_mmuNext
    , fn47_icacheNext, fn48_dcacheNext, fn49_dbusAxiNext
    , fn50_debugAclkMoore, fn51_stepDebugAclk, fn52_stepJtagTckPos, fn53_stepJtagTckNeg ] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact fn39_u32
  · exact fn40_u32
  · exact fn41_u32
  · exact fn42_u32
  · exact fn43_u32
  · exact fn44_u32
  · exact fn45_u32
  · exact fn46_u32
  · exact fn47_u32
  · exact fn48_u32
  · exact fn49_u32
  · exact fn50_u32
  · exact fn51_u32
  · exact fn52_u32
  · exact fn53_u32

/-! ## 3. Parametric `checkWf` Lemma for Slots `39..53` -/

theorem vexSeq_checkWf (pkg : ModWordPkg) :
    ∀ (j : Nat) (hj : j < 15), (vexSeqFns[j]'hj).checkWf pkg (39 + j) = true := by
  intro j hj
  match j, hj with
  | 0, _  => exact flattenModQSeq_checkWf pkg 39 [] _ Fetch.qFetchStep_wf trivial
  | 1, _  => exact flattenModQSeq_checkWf pkg 40 [] _ Fetch.qDecompStep_wf trivial
  | 2, _  => exact flattenModQSeq_checkWf pkg 41 [] _ StageRegs.qStageRegsStep_wf trivial
  | 3, _  => exact flattenModQSeq_checkWf pkg 42 [] _ RegFile.qRegFileNext_wf trivial
  | 4, _  => exact flattenModQSeq_checkWf pkg 43 [] _ MulDiv.qMulDiv_wf trivial
  | 5, _  => exact flattenModQSeq_checkWf pkg 44 [] _ AesZkn.qAesZkn_wf trivial
  | 6, _  => exact flattenModQFnsOpt_checkWf pkg 45 [] _ CsrTrap.csrTrapNextMod_wf trivial
  | 7, _  => exact flattenModQFnsOpt_checkWf pkg 46 [] _ Mmu.mmuNext_wf trivial
  | 8, _  => exact flattenModQFnsOpt_checkWf pkg 47 [] ICache.icacheNextFn
               ICache.icacheNextFn_wf trivial
  | 9, _  => exact flattenModQFnsOpt_checkWf pkg 48 [] _ DataCache.dcacheNextMod_wf trivial
  | 10, _ => exact flattenModQFnsOpt_checkWf pkg 49 [] _ DbusAxi.dbusAxiNext_wf trivial
  | 11, _ => exact flattenModQFnsOpt_checkWf pkg 50 [] _ Debug.debugAclkMooreOut_wf trivial
  | 12, _ => exact flattenModQFnsOpt_checkWf pkg 51 [] _ Debug.stepDebugAclk_wf trivial
  | 13, _ => exact flattenModQFnsOpt_checkWf pkg 52 [] _ Debug.stepJtagTckPos_wf trivial
  | 14, _ => exact flattenModQFnsOpt_checkWf pkg 53 [] _ Debug.stepJtagTckNeg_wf trivial
  | _ + 15, h => omega

end

end QuartzWordCerts.VexSeq
