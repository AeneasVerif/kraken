/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.QuartzWordCerts.Codec
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdma
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarRd
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarWr
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcRd
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcWr
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.DmaArbGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.FifoEventGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.GpioGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HostSyncGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Alu
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Decode
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Fsm
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.MemIf

/-!
# Kernel-Checked Modular `W2AG` v1 Flattening of `11,849`-FF `qBioBdmaSiliconWrap`
  (`BioWholeBlockShards`)

Complete, 100%-kernel-checked (`<= std3`, `0` `sorry`, `0` warnings, `0` netlist excerpts)
modular word-level `W2AG` v1 package for the entire `11,849`-FF Baochip-1x BIO subsystem
(`qBioBdma` & `qBioBdmaSiliconWrap`, zero child inlining!):

- **`59` modular functions** in bottom-up topological order:
  - `0..15`: `PicoRv32` (`wbComb`, `memComb`, `instrTrap`, `picoAlu`, `cpuregs`, `pcpi_mul`,
    `fsmFetch`/`fsmLdRs1`/`fsmExecMem`/`stepCpuFsm`, `decodeStage1`/`decodeStage2`/`stepDecode`,
    `expandRvcMem`/`stepMemIf`, `qPicoRv32`),
  - `16..29`: `BioSfrBank` (`16..21`, `aliasSfrBank` reused `4×`) & `SharedAclkGlue` (`22..29`),
  - `30..44`: leaves, async-reset overlays & `4×` array steppers (`qPioDivider`, `stepCoreSlice`,
    `qRegFifo`),
  - `45..58`: AXI-Lite fabric (`qPicoAxilAdapter`, `qCrossbar`, `qAxilCdc` reused `2×`,
    `qAxilFilter` reused `2×`, `qHclkGlue`, `stepHostAxilTail`), `qBioBdma` (`57`), and
    `qBioBdmaSiliconWrap` (`58`).
- **`bioBdmaModWordPkg_wf`**: `bioBdmaModWordPkg.checkWf = true` (`<= std3`).
- **`bioBdmaModWordPkg_sound`** & **`bioBdma_modWordPkg_sound`**: bit-exact agreement with
  `qBioBdmaSiliconWrap.stepFn` and `qBioBdma.stepFn` under `QType.pack` (`<= std3`).
- **`bioBdmaQuartzPkgSb_valid`** & **`bioBdmaQuartzPkgSb_parse`**: `W2AG` v1 `SizedBytes`
  validity and parser roundtrip (`<= std3`).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioWholeBlockShards

open LeanQbe.T.Native
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.RegFifo
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PioDivider
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.CdcBlinded
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoFastMul
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Adapter
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarWr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarRd
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Crossbar
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcWr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcRd
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Filter
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HostSyncGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.FifoEventGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.GpioGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.DmaArbGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.SharedAclkGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PclkGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HclkGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaWiring
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdma
open QuartzWordCerts

public section

/-! ## 1. `59` Modular `ModWordFn` Definitions (`0..58`) & `bioBdmaModWordPkg` -/

-- Group A (`0..15`): PicoRV32 (`1,202` FF, reused `4×` via `.call 15`)
@[expose] def fn0_wbComb : ModWordFn := flattenModQFnsOpt [] Fsm.wbCombFn
@[expose] def fn1_memComb : ModWordFn := flattenModQFnsOpt [] MemIf.memCombFn
@[expose] def fn2_instrTrap : ModWordFn := flattenModQFnsOpt [] Decode.instrTrapFn
@[expose] def fn3_picoAlu : ModWordFn := flattenModQFnsOpt [] Alu.picoAluFn
@[expose] def fn4_picoRegsBio : ModWordFn := flattenModQFnsOpt [] picoRegsBioStepFn
@[expose] def fn5_picoFastMul : ModWordFn := flattenModQFnsOpt [] picoFastMulStepFn
@[expose] def fn6_fsmFetch : ModWordFn := flattenModQFnsOpt [] Fsm.fsmFetchFn
@[expose] def fn7_fsmLdRs1 : ModWordFn := flattenModQFnsOpt [] Fsm.fsmLdRs1Fn
@[expose] def fn8_fsmExecMem : ModWordFn := flattenModQFnsOpt [] Fsm.fsmExecMemFn

@[expose] def stepCpuFsmCallees : List (Option Nat) :=
  bindCallee Fsm.fsmFetchFn 6 ++
  bindCallee Fsm.fsmLdRs1Fn 7 ++
  bindCallee Fsm.fsmExecMemFn 8

@[expose] def fn9_stepCpuFsm : ModWordFn :=
  flattenModQFnsOpt stepCpuFsmCallees Fsm.stepCpuFsmFn

@[expose] def fn10_decodeStage1 : ModWordFn := flattenModQFnsOpt [] Decode.decodeStage1Fn
@[expose] def fn11_decodeStage2 : ModWordFn := flattenModQFnsOpt [] Decode.decodeStage2Fn

@[expose] def stepDecodeCallees : List (Option Nat) :=
  bindCallee Decode.decodeStage1Fn 10 ++
  bindCallee Decode.decodeStage2Fn 11

@[expose] def fn12_stepDecode : ModWordFn :=
  flattenModQFnsOpt stepDecodeCallees Decode.stepDecodeFn

@[expose] def fn13_expandRvcMem : ModWordFn := flattenModQFnsOpt [] Decode.expandRvcMemFn

@[expose] def stepMemIfCallees : List (Option Nat) :=
  bindCallee Decode.expandRvcMemFn 13

@[expose] def fn14_stepMemIf : ModWordFn :=
  flattenModQFnsOpt stepMemIfCallees MemIf.stepMemIfFn

@[expose] def picoRv32Callees : List (Option Nat) :=
  bindCallee Fsm.wbCombFn 0 ++
  bindCallee MemIf.memCombFn 1 ++
  bindCallee Decode.instrTrapFn 2 ++
  bindCallee Alu.picoAluFn 3 ++
  bindCallee picoRegsBioStepFn 4 ++
  bindCallee picoFastMulStepFn 5 ++
  bindCallee Fsm.stepCpuFsmFn 9 ++
  bindCallee Decode.stepDecodeFn 12 ++
  bindCallee MemIf.stepMemIfFn 14

@[expose] def fn15_picoRv32 : ModWordFn := flattenModQSeq picoRv32Callees qPicoRv32

private def grpAFns : Array ModWordFn :=
  #[ fn0_wbComb, fn1_memComb, fn2_instrTrap, fn3_picoAlu, fn4_picoRegsBio, fn5_picoFastMul
   , fn6_fsmFetch, fn7_fsmLdRs1, fn8_fsmExecMem, fn9_stepCpuFsm
   , fn10_decodeStage1, fn11_decodeStage2, fn12_stepDecode
   , fn13_expandRvcMem, fn14_stepMemIf, fn15_picoRv32 ]

-- Group B (`16..29`): `BioSfrBank` (`2,278` FF) & `SharedAclkGlue` (`981` FF)
@[expose] def fn16_mainCoreFifo : ModWordFn := flattenModQFnsOpt [] mainGrpCoreFifoFn
@[expose] def fn17_mainQdivIoIrq : ModWordFn := flattenModQFnsOpt [] mainGrpQdivIoIrqFn
@[expose] def fn18_mainDmaFilter : ModWordFn := flattenModQFnsOpt [] mainGrpDmaFilterFn

@[expose] def mainSfrCallees : List (Option Nat) :=
  bindCallee mainGrpCoreFifoFn 16 ++
  bindCallee mainGrpQdivIoIrqFn 17 ++
  bindCallee mainGrpDmaFilterFn 18

@[expose] def fn19_mainSfrBank : ModWordFn := flattenModQFnsOpt mainSfrCallees mainSfrBankStepFn
@[expose] def fn20_aliasSfrBank : ModWordFn := flattenModQFnsOpt [] aliasSfrBankStepFn

@[expose] def bioSfrCallees : List (Option Nat) :=
  bindCallee mainSfrBankStepFn 19 ++
  bindCallee aliasSfrBankStepFn 20

@[expose] def fn21_bioSfrBank : ModWordFn := flattenModQSeq bioSfrCallees qBioSfrBank

@[expose] def fn22_hostAclkSync : ModWordFn := flattenModQSeq [] qHostAclkSync
@[expose] def fn23_dmaReqEvent : ModWordFn := flattenModQSeq [] qDmaReqEventGlue
@[expose] def fn24_hostMemRdata : ModWordFn := flattenModQSeq [] qHostMemRdataMux
@[expose] def fn25_fifoHub : ModWordFn := flattenModQFnsOpt [] qFifoHub.body
@[expose] def fn26_eventGlue : ModWordFn := flattenModQSeq [] qEventGlue
@[expose] def fn27_gpioGlue : ModWordFn := flattenModQSeq [] qGpioGlue
@[expose] def fn28_dmaArbGlue : ModWordFn := flattenModQSeq [] qDmaArbGlue

@[expose] def sharedAclkCallees : List (Option Nat) :=
  bindCallee qHostAclkSync.step 22 ++
  bindCallee qDmaReqEventGlue.step 23 ++
  bindCallee qHostMemRdataMux.step 24 ++
  bindCallee qFifoHub.body 25 ++
  bindCallee qEventGlue.step 26 ++
  bindCallee qGpioGlue.step 27 ++
  bindCallee qDmaArbGlue.step 28

@[expose] def fn29_sharedAclkGlue : ModWordFn := flattenModQSeq sharedAclkCallees qSharedAclkGlue

private def grpBFns : Array ModWordFn :=
  #[ fn16_mainCoreFifo, fn17_mainQdivIoIrq, fn18_mainDmaFilter
   , fn19_mainSfrBank, fn20_aliasSfrBank, fn21_bioSfrBank
   , fn22_hostAclkSync, fn23_dmaReqEvent, fn24_hostMemRdata, fn25_fifoHub
   , fn26_eventGlue, fn27_gpioGlue, fn28_dmaArbGlue, fn29_sharedAclkGlue ]

-- Group C (`30..44`): Leaves, async-reset overlays & `4×` array steppers
@[expose] def fn30_dmareqStat : ModWordFn := flattenModQFnsOpt [] bioDmareqStatFn
@[expose] def fn31_cdcL2pBank : ModWordFn := flattenModQSeq [] qCdcL2pBank
@[expose] def fn32_cdcBlinded : ModWordFn := flattenModQSeq [] qCdcBlinded
@[expose] def fn33_pclkGlue : ModWordFn := flattenModQSeq [] qPclkGlue
@[expose] def fn34_pclkAsync : ModWordFn := flattenModQFnsOpt [] pclkGlueAsyncRstFn
@[expose] def fn35_pioDivider : ModWordFn := flattenModQSeq [] qPioDivider

@[expose] def stepDividers4Callees : List (Option Nat) :=
  bindCallee qPioDivider.step 35

@[expose] def fn36_stepDividers4 : ModWordFn :=
  flattenModQFnsOpt stepDividers4Callees stepDividers4Fn

@[expose] def fn37_coreAsyncRst : ModWordFn := flattenModQFnsOpt [] coreAsyncRstFn
@[expose] def fn38_perCoreGlue : ModWordFn := flattenModQSeq [] qPerCoreGlue
@[expose] def fn39_imemRam : ModWordFn := flattenModQSeq [] qImemRam

@[expose] def stepCoreSliceCallees : List (Option Nat) :=
  bindCallee qPicoRv32.step 15 ++
  bindCallee coreAsyncRstFn 37 ++
  bindCallee qPerCoreGlue.step 38 ++
  bindCallee qImemRam.step 39

@[expose] def fn40_stepCoreSlice : ModWordFn :=
  flattenModQFnsOpt stepCoreSliceCallees stepCoreSliceFn

@[expose] def stepCoresAndGlue4Callees : List (Option Nat) :=
  bindCallee stepCoreSliceFn 40

@[expose] def fn41_stepCoresAndGlue4 : ModWordFn :=
  flattenModQFnsOpt stepCoresAndGlue4Callees stepCoresAndGlue4Fn

@[expose] def fn42_sharedAsync : ModWordFn := flattenModQFnsOpt [] sharedAclkAsyncRstFn
@[expose] def fn43_regFifo : ModWordFn := flattenModQSeq [] qRegFifo

@[expose] def stepFifos4Callees : List (Option Nat) :=
  bindCallee qRegFifo.step 43

@[expose] def fn44_stepFifos4 : ModWordFn :=
  flattenModQFnsOpt stepFifos4Callees stepFifos4Fn

private def grpCFns : Array ModWordFn :=
  #[ fn30_dmareqStat, fn31_cdcL2pBank, fn32_cdcBlinded, fn33_pclkGlue, fn34_pclkAsync
   , fn35_pioDivider, fn36_stepDividers4, fn37_coreAsyncRst, fn38_perCoreGlue, fn39_imemRam
   , fn40_stepCoreSlice, fn41_stepCoresAndGlue4, fn42_sharedAsync, fn43_regFifo
   , fn44_stepFifos4 ]

-- Group D (`45..58`): AXI-Lite fabric, host tail, `qBioBdma` & `qBioBdmaSiliconWrap`
@[expose] def fn45_crossbarMoore : ModWordFn := flattenModQFnsOpt [] crossbarMooreOutFn
@[expose] def fn46_picoAxilAdapter : ModWordFn := flattenModQSeq [] qPicoAxilAdapter
@[expose] def fn47_crossbarWr : ModWordFn := flattenModQSeq [] qCrossbarWr
@[expose] def fn48_crossbarRd : ModWordFn := flattenModQSeq [] qCrossbarRd

@[expose] def crossbarCallees : List (Option Nat) :=
  bindCallee qCrossbarWr.step 47 ++
  bindCallee qCrossbarRd.step 48

@[expose] def fn49_crossbar : ModWordFn := flattenModQSeq crossbarCallees qCrossbar
@[expose] def fn50_crossbarAsync : ModWordFn := flattenModQFnsOpt [] crossbarAsyncRstFn
@[expose] def fn51_axilCdcWr : ModWordFn := flattenModQSeq [] qAxilCdcWr
@[expose] def fn52_axilCdcRd : ModWordFn := flattenModQSeq [] qAxilCdcRd

@[expose] def axilCdcCallees : List (Option Nat) :=
  bindCallee qAxilCdcWr.step 51 ++
  bindCallee qAxilCdcRd.step 52

@[expose] def fn53_axilCdc : ModWordFn := flattenModQSeq axilCdcCallees qAxilCdc
@[expose] def fn54_axilFilter : ModWordFn := flattenModQFnsOpt [] qAxilFilter.body
@[expose] def fn55_hclkGlue : ModWordFn := flattenModQFnsOpt [] qHclkGlue.body

@[expose] def stepHostAxilTailCallees : List (Option Nat) :=
  bindCallee qAxilCdc.step 53 ++
  bindCallee qAxilFilter.body 54 ++
  bindCallee qHclkGlue.body 55

@[expose] def fn56_stepHostAxilTail : ModWordFn :=
  flattenModQFnsOpt stepHostAxilTailCallees stepHostAxilTailFn

@[expose] def bioBdmaCallees : List (Option Nat) :=
  bindCallee bioDmareqStatFn 30 ++
  bindCallee qBioSfrBank.step 21 ++
  bindCallee qCdcL2pBank.step 31 ++
  bindCallee qCdcBlinded.step 32 ++
  bindCallee qPclkGlue.step 33 ++
  bindCallee pclkGlueAsyncRstFn 34 ++
  bindCallee stepDividers4Fn 36 ++
  bindCallee stepCoresAndGlue4Fn 41 ++
  bindCallee qSharedAclkGlue.step 29 ++
  bindCallee sharedAclkAsyncRstFn 42 ++
  bindCallee stepFifos4Fn 44 ++
  bindCallee crossbarMooreOutFn 45 ++
  bindCallee qPicoAxilAdapter.step 46 ++
  bindCallee qCrossbar.step 49 ++
  bindCallee crossbarAsyncRstFn 50 ++
  bindCallee stepHostAxilTailFn 56

@[expose] def fn57_bioBdma : ModWordFn := flattenModQSeq bioBdmaCallees qBioBdma

@[expose] def bioBdmaSiliconWrapCallees : List (Option Nat) :=
  bindCallee qBioBdma.step 57

@[expose] def fn58_bioBdmaSiliconWrap : ModWordFn :=
  flattenModQSeq bioBdmaSiliconWrapCallees qBioBdmaSiliconWrap

private def grpDFns : Array ModWordFn :=
  #[ fn45_crossbarMoore, fn46_picoAxilAdapter
   , fn47_crossbarWr, fn48_crossbarRd, fn49_crossbar, fn50_crossbarAsync
   , fn51_axilCdcWr, fn52_axilCdcRd, fn53_axilCdc, fn54_axilFilter, fn55_hclkGlue
   , fn56_stepHostAxilTail, fn57_bioBdma, fn58_bioBdmaSiliconWrap ]

/-- **Complete `59`-module `W2AG` v1 `ModWordPkg` for `11,849`-FF `qBioBdmaSiliconWrap`**
(zero child inlining; index `57` is `qBioBdma`, index `58` is `qBioBdmaSiliconWrap`). -/
@[expose] def bioBdmaModWordPkg : ModWordPkg where
  fns :=
    #[ fn0_wbComb, fn1_memComb, fn2_instrTrap, fn3_picoAlu, fn4_picoRegsBio, fn5_picoFastMul
     , fn6_fsmFetch, fn7_fsmLdRs1, fn8_fsmExecMem, fn9_stepCpuFsm
     , fn10_decodeStage1, fn11_decodeStage2, fn12_stepDecode
     , fn13_expandRvcMem, fn14_stepMemIf, fn15_picoRv32
     , fn16_mainCoreFifo, fn17_mainQdivIoIrq, fn18_mainDmaFilter
     , fn19_mainSfrBank, fn20_aliasSfrBank, fn21_bioSfrBank
     , fn22_hostAclkSync, fn23_dmaReqEvent, fn24_hostMemRdata, fn25_fifoHub
     , fn26_eventGlue, fn27_gpioGlue, fn28_dmaArbGlue, fn29_sharedAclkGlue
     , fn30_dmareqStat, fn31_cdcL2pBank, fn32_cdcBlinded, fn33_pclkGlue, fn34_pclkAsync
     , fn35_pioDivider, fn36_stepDividers4, fn37_coreAsyncRst, fn38_perCoreGlue, fn39_imemRam
     , fn40_stepCoreSlice, fn41_stepCoresAndGlue4, fn42_sharedAsync, fn43_regFifo
     , fn44_stepFifos4, fn45_crossbarMoore, fn46_picoAxilAdapter
     , fn47_crossbarWr, fn48_crossbarRd, fn49_crossbar, fn50_crossbarAsync
     , fn51_axilCdcWr, fn52_axilCdcRd, fn53_axilCdc, fn54_axilFilter, fn55_hclkGlue
     , fn56_stepHostAxilTail, fn57_bioBdma, fn58_bioBdmaSiliconWrap ]

/-- `58`-module `W2AG` v1 `ModWordPkg` rooted directly at `qBioBdma` (`11,849` FF, `1,038` PIs,
without the outer `test_se` wrapper). -/
def bioBdmaInnerModWordPkg : ModWordPkg where
  fns := bioBdmaModWordPkg.fns.extract 0 58

/-- Canonical `W2AG` v1 `SizedBytes` encoding of `bioBdmaModWordPkg`. -/
@[expose] def bioBdmaQuartzPkgSb : SizedBytes :=
  encodeModWordPkgSized bioBdmaModWordPkg

/-! ## 2. Per-Module `u32` Range Proofs, `bioBdmaQuartzPkgSb_valid` & `parseModWordPkg` -/

private theorem fn0_u32 : modWordFnWordsU32 fn0_wbComb = true := rfl
private theorem fn1_u32 : modWordFnWordsU32 fn1_memComb = true := rfl
private theorem fn2_u32 : modWordFnWordsU32 fn2_instrTrap = true := rfl
private theorem fn3_u32 : modWordFnWordsU32 fn3_picoAlu = true := rfl
private theorem fn4_u32 : modWordFnWordsU32 fn4_picoRegsBio = true := rfl
private theorem fn5_u32 : modWordFnWordsU32 fn5_picoFastMul = true := rfl
private theorem fn6_u32 : modWordFnWordsU32 fn6_fsmFetch = true := rfl
private theorem fn7_u32 : modWordFnWordsU32 fn7_fsmLdRs1 = true := rfl
private theorem fn8_u32 : modWordFnWordsU32 fn8_fsmExecMem = true := rfl
private theorem fn9_u32 : modWordFnWordsU32 fn9_stepCpuFsm = true := rfl
private theorem fn10_u32 : modWordFnWordsU32 fn10_decodeStage1 = true := rfl
private theorem fn11_u32 : modWordFnWordsU32 fn11_decodeStage2 = true := rfl
private theorem fn12_u32 : modWordFnWordsU32 fn12_stepDecode = true := rfl
private theorem fn13_u32 : modWordFnWordsU32 fn13_expandRvcMem = true := rfl
private theorem fn14_u32 : modWordFnWordsU32 fn14_stepMemIf = true := rfl
private theorem fn15_u32 : modWordFnWordsU32 fn15_picoRv32 = true := rfl

private theorem grpAFns_all_u32 : ∀ f ∈ grpAFns.toList, modWordFnWordsU32 f = true := by
  intro f hf
  change f ∈ [fn0_wbComb, fn1_memComb, fn2_instrTrap, fn3_picoAlu, fn4_picoRegsBio,
    fn5_picoFastMul, fn6_fsmFetch, fn7_fsmLdRs1, fn8_fsmExecMem, fn9_stepCpuFsm,
    fn10_decodeStage1, fn11_decodeStage2, fn12_stepDecode, fn13_expandRvcMem,
    fn14_stepMemIf, fn15_picoRv32] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fn0_u32
  · exact fn1_u32
  · exact fn2_u32
  · exact fn3_u32
  · exact fn4_u32
  · exact fn5_u32
  · exact fn6_u32
  · exact fn7_u32
  · exact fn8_u32
  · exact fn9_u32
  · exact fn10_u32
  · exact fn11_u32
  · exact fn12_u32
  · exact fn13_u32
  · exact fn14_u32
  · exact fn15_u32

private theorem fn16_u32 : modWordFnWordsU32 fn16_mainCoreFifo = true := rfl
private theorem fn17_u32 : modWordFnWordsU32 fn17_mainQdivIoIrq = true := rfl
private theorem fn18_u32 : modWordFnWordsU32 fn18_mainDmaFilter = true := rfl
private theorem fn19_u32 : modWordFnWordsU32 fn19_mainSfrBank = true := rfl
private theorem fn20_u32 : modWordFnWordsU32 fn20_aliasSfrBank = true := rfl
private theorem fn21_u32 : modWordFnWordsU32 fn21_bioSfrBank = true := rfl
private theorem fn22_u32 : modWordFnWordsU32 fn22_hostAclkSync = true := rfl
private theorem fn23_u32 : modWordFnWordsU32 fn23_dmaReqEvent = true := rfl
private theorem fn24_u32 : modWordFnWordsU32 fn24_hostMemRdata = true := rfl
private theorem fn25_u32 : modWordFnWordsU32 fn25_fifoHub = true := rfl
private theorem fn26_u32 : modWordFnWordsU32 fn26_eventGlue = true := rfl
private theorem fn27_u32 : modWordFnWordsU32 fn27_gpioGlue = true := rfl
private theorem fn28_u32 : modWordFnWordsU32 fn28_dmaArbGlue = true := rfl
private theorem fn29_u32 : modWordFnWordsU32 fn29_sharedAclkGlue = true := rfl

private theorem grpBFns_all_u32 : ∀ f ∈ grpBFns.toList, modWordFnWordsU32 f = true := by
  intro f hf
  change f ∈ [fn16_mainCoreFifo, fn17_mainQdivIoIrq, fn18_mainDmaFilter, fn19_mainSfrBank,
    fn20_aliasSfrBank, fn21_bioSfrBank, fn22_hostAclkSync, fn23_dmaReqEvent,
    fn24_hostMemRdata, fn25_fifoHub, fn26_eventGlue, fn27_gpioGlue, fn28_dmaArbGlue,
    fn29_sharedAclkGlue] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fn16_u32
  · exact fn17_u32
  · exact fn18_u32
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

private theorem fn30_u32 : modWordFnWordsU32 fn30_dmareqStat = true := rfl
private theorem fn31_u32 : modWordFnWordsU32 fn31_cdcL2pBank = true := rfl
private theorem fn32_u32 : modWordFnWordsU32 fn32_cdcBlinded = true := rfl
private theorem fn33_u32 : modWordFnWordsU32 fn33_pclkGlue = true := rfl
private theorem fn34_u32 : modWordFnWordsU32 fn34_pclkAsync = true := rfl
private theorem fn35_u32 : modWordFnWordsU32 fn35_pioDivider = true := rfl
private theorem fn36_u32 : modWordFnWordsU32 fn36_stepDividers4 = true := rfl
private theorem fn37_u32 : modWordFnWordsU32 fn37_coreAsyncRst = true := rfl
private theorem fn38_u32 : modWordFnWordsU32 fn38_perCoreGlue = true := rfl
private theorem fn39_u32 : modWordFnWordsU32 fn39_imemRam = true := rfl
private theorem fn40_u32 : modWordFnWordsU32 fn40_stepCoreSlice = true := rfl
private theorem fn41_u32 : modWordFnWordsU32 fn41_stepCoresAndGlue4 = true := rfl
private theorem fn42_u32 : modWordFnWordsU32 fn42_sharedAsync = true := rfl
private theorem fn43_u32 : modWordFnWordsU32 fn43_regFifo = true := rfl
private theorem fn44_u32 : modWordFnWordsU32 fn44_stepFifos4 = true := rfl

private theorem grpCFns_all_u32 : ∀ f ∈ grpCFns.toList, modWordFnWordsU32 f = true := by
  intro f hf
  change f ∈ [fn30_dmareqStat, fn31_cdcL2pBank, fn32_cdcBlinded, fn33_pclkGlue, fn34_pclkAsync,
    fn35_pioDivider, fn36_stepDividers4, fn37_coreAsyncRst, fn38_perCoreGlue, fn39_imemRam,
    fn40_stepCoreSlice, fn41_stepCoresAndGlue4, fn42_sharedAsync, fn43_regFifo,
    fn44_stepFifos4] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fn30_u32
  · exact fn31_u32
  · exact fn32_u32
  · exact fn33_u32
  · exact fn34_u32
  · exact fn35_u32
  · exact fn36_u32
  · exact fn37_u32
  · exact fn38_u32
  · exact fn39_u32
  · exact fn40_u32
  · exact fn41_u32
  · exact fn42_u32
  · exact fn43_u32
  · exact fn44_u32

private theorem fn45_u32 : modWordFnWordsU32 fn45_crossbarMoore = true := rfl
private theorem fn46_u32 : modWordFnWordsU32 fn46_picoAxilAdapter = true := rfl
private theorem fn47_u32 : modWordFnWordsU32 fn47_crossbarWr = true := rfl
private theorem fn48_u32 : modWordFnWordsU32 fn48_crossbarRd = true := rfl
private theorem fn49_u32 : modWordFnWordsU32 fn49_crossbar = true := rfl
private theorem fn50_u32 : modWordFnWordsU32 fn50_crossbarAsync = true := rfl
private theorem fn51_u32 : modWordFnWordsU32 fn51_axilCdcWr = true := rfl
private theorem fn52_u32 : modWordFnWordsU32 fn52_axilCdcRd = true := rfl
private theorem fn53_u32 : modWordFnWordsU32 fn53_axilCdc = true := rfl
private theorem fn54_u32 : modWordFnWordsU32 fn54_axilFilter = true := rfl
private theorem fn55_u32 : modWordFnWordsU32 fn55_hclkGlue = true := rfl
private theorem fn56_u32 : modWordFnWordsU32 fn56_stepHostAxilTail = true := rfl
private theorem fn57_u32 : modWordFnWordsU32 fn57_bioBdma = true := rfl
private theorem fn58_u32 : modWordFnWordsU32 fn58_bioBdmaSiliconWrap = true := rfl

private theorem grpDFns_all_u32 : ∀ f ∈ grpDFns.toList, modWordFnWordsU32 f = true := by
  intro f hf
  change f ∈ [fn45_crossbarMoore, fn46_picoAxilAdapter, fn47_crossbarWr, fn48_crossbarRd,
    fn49_crossbar, fn50_crossbarAsync, fn51_axilCdcWr, fn52_axilCdcRd, fn53_axilCdc,
    fn54_axilFilter, fn55_hclkGlue, fn56_stepHostAxilTail, fn57_bioBdma,
    fn58_bioBdmaSiliconWrap] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fn45_u32
  · exact fn46_u32
  · exact fn47_u32
  · exact fn48_u32
  · exact fn49_u32
  · exact fn50_u32
  · exact fn51_u32
  · exact fn52_u32
  · exact fn53_u32
  · exact fn54_u32
  · exact fn55_u32
  · exact fn56_u32
  · exact fn57_u32
  · exact fn58_u32

private theorem bioBdmaModWordPkg_all_u32 :
    ∀ f ∈ bioBdmaModWordPkg.fns.toList, modWordFnWordsU32 f = true := by
  intro f hf
  have hSplit : bioBdmaModWordPkg.fns.toList =
      grpAFns.toList ++ grpBFns.toList ++ grpCFns.toList ++ grpDFns.toList := rfl
  rw [hSplit, List.mem_append, List.mem_append, List.mem_append] at hf
  rcases hf with ((h1 | h2) | h3) | h4
  · exact grpAFns_all_u32 f h1
  · exact grpBFns_all_u32 f h2
  · exact grpCFns_all_u32 f h3
  · exact grpDFns_all_u32 f h4

/-- `bioBdmaQuartzPkgSb` is a canonical valid `SizedBytes` (`<= std3`). -/
theorem bioBdmaQuartzPkgSb_valid : bioBdmaQuartzPkgSb.Valid :=
  encodeModWordPkgSized_valid bioBdmaModWordPkg (by decide) bioBdmaModWordPkg_all_u32

/-- Exact `W2AG` v1 parser roundtrip (`<= std3`, zero full-stream kernel parsing). -/
theorem bioBdmaQuartzPkgSb_parse :
    parseModWordPkg bioBdmaQuartzPkgSb.toList = some bioBdmaModWordPkg :=
  parseModWordPkg_encodeModWordPkgSized bioBdmaModWordPkg (by decide) bioBdmaModWordPkg_all_u32

/-! ## 3. Complete `59`-Module `checkWf` & `qBioBdmaSiliconWrap` Soundness (`<= std3`) -/

private theorem pkg_fns_eq :
    bioBdmaModWordPkg.fns = ((grpAFns ++ grpBFns) ++ grpCFns) ++ grpDFns := rfl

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

private theorem grpA_wf_and_sound :
    (∀ (i : Nat) (hi : i < grpAFns.size), (grpAFns[i]'hi).checkWf bioBdmaModWordPkg i = true) ∧
    (∀ v, bioBdmaModWordPkg.evalFnW 15
      (QType.pair PicoRv32State.qtype PicoRv32In.qtype).size
      (QType.pair PicoRv32State.qtype PicoRv32Out.qtype).size
      ((QType.pair PicoRv32State.qtype PicoRv32In.qtype).pack v) =
      (QType.pair PicoRv32State.qtype PicoRv32Out.qtype).pack
        ((qPicoRv32.step QType.interp QType.interpFn).interp v)) := by
  let pkg := bioBdmaModWordPkg
  have hs0  := flattenModQFnsOpt_sound pkg 0  [] Fsm.wbCombFn rfl Fsm.wbCombFn_wf trivial
  have hs1  := flattenModQFnsOpt_sound pkg 1  [] MemIf.memCombFn rfl MemIf.memCombFn_wf trivial
  have hs2 := flattenModQFnsOpt_sound pkg 2 [] Decode.instrTrapFn rfl
    Decode.instrTrapFn_wf trivial
  have hs3  := flattenModQFnsOpt_sound pkg 3  [] Alu.picoAluFn rfl Alu.picoAluFn_wf trivial
  have hs4  := flattenModQFnsOpt_sound pkg 4  [] picoRegsBioStepFn rfl picoRegsBioStepFn_wf trivial
  have hs5  := flattenModQFnsOpt_sound pkg 5  [] picoFastMulStepFn rfl picoFastMulStepFn_wf trivial
  have hs6  := flattenModQFnsOpt_sound pkg 6  [] Fsm.fsmFetchFn rfl Fsm.fsmFetchFn_wf trivial
  have hs7  := flattenModQFnsOpt_sound pkg 7  [] Fsm.fsmLdRs1Fn rfl Fsm.fsmLdRs1Fn_wf trivial
  have hs8  := flattenModQFnsOpt_sound pkg 8  [] Fsm.fsmExecMemFn rfl Fsm.fsmExecMemFn_wf trivial
  have hCal9 : CalleesOk pkg 9 stepCpuFsmCallees
      (Fsm.stepCpuFsmFn QType.interp QType.interpFn) := by
    dsimp only [stepCpuFsmCallees, Fsm.stepCpuFsmFn]
    refine calleesOk_bindQFns Fsm.fsmFetchFn_wf _ _ (by decide)
      ⟨fn6_fsmFetch, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs6 ?_
    refine calleesOk_bindQFns Fsm.fsmLdRs1Fn_wf _ _ (by decide)
      ⟨fn7_fsmLdRs1, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs7 ?_
    exact calleesOk_bindQFns_last Fsm.fsmExecMemFn_wf _ (by decide)
      ⟨fn8_fsmExecMem, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs8 trivial
  have hs9 := flattenModQFnsOpt_sound pkg 9 stepCpuFsmCallees Fsm.stepCpuFsmFn
    rfl Fsm.stepCpuFsmFn_wf hCal9
  have hs10 := flattenModQFnsOpt_sound pkg 10 [] Decode.decodeStage1Fn rfl
    Decode.decodeStage1Fn_wf trivial
  have hs11 := flattenModQFnsOpt_sound pkg 11 [] Decode.decodeStage2Fn rfl
    Decode.decodeStage2Fn_wf trivial
  have hCal12 : CalleesOk pkg 12 stepDecodeCallees
      (Decode.stepDecodeFn QType.interp QType.interpFn) := by
    dsimp only [stepDecodeCallees, Decode.stepDecodeFn]
    refine calleesOk_bindQFns Decode.decodeStage1Fn_wf _ _ (by decide)
      ⟨fn10_decodeStage1, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs10 ?_
    exact calleesOk_bindQFns_last Decode.decodeStage2Fn_wf _ (by decide)
      ⟨fn11_decodeStage2, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs11 trivial
  have hs12 := flattenModQFnsOpt_sound pkg 12 stepDecodeCallees Decode.stepDecodeFn
    rfl Decode.stepDecodeFn_wf hCal12
  have hs13 := flattenModQFnsOpt_sound pkg 13 [] Decode.expandRvcMemFn rfl
    Decode.expandRvcMemFn_wf trivial
  have hCal14 : CalleesOk pkg 14 stepMemIfCallees
      (MemIf.stepMemIfFn QType.interp QType.interpFn) := by
    dsimp only [stepMemIfCallees, MemIf.stepMemIfFn]
    exact calleesOk_bindQFns_last Decode.expandRvcMemFn_wf _ (by decide)
      ⟨fn13_expandRvcMem, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs13 trivial
  have hs14 := flattenModQFnsOpt_sound pkg 14 stepMemIfCallees MemIf.stepMemIfFn
    rfl MemIf.stepMemIfFn_wf hCal14
  have hCal15 : CalleesOk pkg 15 picoRv32Callees (qPicoRv32.step QType.interp QType.interpFn) := by
    dsimp only [picoRv32Callees, qPicoRv32, mkSeq, picoRv32StepFn]
    refine calleesOk_bindQFns Fsm.wbCombFn_wf _ _ (by decide)
      ⟨fn0_wbComb, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs0 ?_
    refine calleesOk_bindQFns MemIf.memCombFn_wf _ _ (by decide)
      ⟨fn1_memComb, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs1 ?_
    refine calleesOk_bindQFns Decode.instrTrapFn_wf _ _ (by decide)
      ⟨fn2_instrTrap, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs2 ?_
    refine calleesOk_bindQFns Alu.picoAluFn_wf _ _ (by decide)
      ⟨fn3_picoAlu, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs3 ?_
    refine calleesOk_bindQFns picoRegsBioStepFn_wf _ _ (by decide)
      ⟨fn4_picoRegsBio, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs4 ?_
    refine calleesOk_bindQFns picoFastMulStepFn_wf _ _ (by decide)
      ⟨fn5_picoFastMul, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs5 ?_
    refine calleesOk_bindQFns Fsm.stepCpuFsmFn_wf _ _ (by decide)
      ⟨fn9_stepCpuFsm, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs9 ?_
    refine calleesOk_bindQFns Decode.stepDecodeFn_wf _ _ (by decide)
      ⟨fn12_stepDecode, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs12 ?_
    exact calleesOk_bindQFns_last MemIf.stepMemIfFn_wf _ (by decide)
      ⟨fn14_stepMemIf, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs14 trivial
  have hs15 := flattenModQFnsOpt_sound pkg 15 picoRv32Callees qPicoRv32.step
    rfl qPicoRv32_wf.1 hCal15
  refine ⟨fun i hi => ?_, hs15⟩
  match i, hi with
  | 0,  _ => exact flattenModQFnsOpt_checkWf pkg 0  [] Fsm.wbCombFn Fsm.wbCombFn_wf trivial
  | 1,  _ => exact flattenModQFnsOpt_checkWf pkg 1  [] MemIf.memCombFn MemIf.memCombFn_wf trivial
  | 2,  _ => exact flattenModQFnsOpt_checkWf pkg 2  [] Decode.instrTrapFn
              Decode.instrTrapFn_wf trivial
  | 3,  _ => exact flattenModQFnsOpt_checkWf pkg 3  [] Alu.picoAluFn Alu.picoAluFn_wf trivial
  | 4,  _ => exact flattenModQFnsOpt_checkWf pkg 4  [] picoRegsBioStepFn
              picoRegsBioStepFn_wf trivial
  | 5,  _ => exact flattenModQFnsOpt_checkWf pkg 5  [] picoFastMulStepFn
              picoFastMulStepFn_wf trivial
  | 6,  _ => exact flattenModQFnsOpt_checkWf pkg 6  [] Fsm.fsmFetchFn Fsm.fsmFetchFn_wf trivial
  | 7,  _ => exact flattenModQFnsOpt_checkWf pkg 7  [] Fsm.fsmLdRs1Fn Fsm.fsmLdRs1Fn_wf trivial
  | 8,  _ => exact flattenModQFnsOpt_checkWf pkg 8  [] Fsm.fsmExecMemFn
              Fsm.fsmExecMemFn_wf trivial
  | 9,  _ => exact flattenModQFnsOpt_checkWf pkg 9  stepCpuFsmCallees Fsm.stepCpuFsmFn
              Fsm.stepCpuFsmFn_wf hCal9
  | 10, _ => exact flattenModQFnsOpt_checkWf pkg 10 [] Decode.decodeStage1Fn
              Decode.decodeStage1Fn_wf trivial
  | 11, _ => exact flattenModQFnsOpt_checkWf pkg 11 [] Decode.decodeStage2Fn
              Decode.decodeStage2Fn_wf trivial
  | 12, _ => exact flattenModQFnsOpt_checkWf pkg 12 stepDecodeCallees Decode.stepDecodeFn
              Decode.stepDecodeFn_wf hCal12
  | 13, _ => exact flattenModQFnsOpt_checkWf pkg 13 [] Decode.expandRvcMemFn
              Decode.expandRvcMemFn_wf trivial
  | 14, _ => exact flattenModQFnsOpt_checkWf pkg 14 stepMemIfCallees MemIf.stepMemIfFn
              MemIf.stepMemIfFn_wf hCal14
  | 15, _ => exact flattenModQSeq_checkWf pkg 15 picoRv32Callees qPicoRv32 qPicoRv32_wf hCal15
  | _ + 16, h => exact absurd h (by simp [grpAFns])

private theorem grpB_sfr_wf_and_sound :
    (∀ (i : Nat) (hi : i < 6),
      let hSz : i < grpBFns.size := by
        simp only [grpBFns, List.size_toArray, List.length_cons, List.length_nil]; omega
      (grpBFns[i]'hSz).checkWf bioBdmaModWordPkg (16 + i) = true) ∧
    (∀ v, bioBdmaModWordPkg.evalFnW 21
      (QType.pair BioSfrBankState.qtype BioSfrBankIn.qtype).size
      (QType.pair BioSfrBankState.qtype BioSfrBankOut.qtype).size
      ((QType.pair BioSfrBankState.qtype BioSfrBankIn.qtype).pack v) =
      (QType.pair BioSfrBankState.qtype BioSfrBankOut.qtype).pack
        ((qBioSfrBank.step QType.interp QType.interpFn).interp v)) := by
  let pkg := bioBdmaModWordPkg
  have hs16 := flattenModQFnsOpt_sound pkg 16 [] mainGrpCoreFifoFn rfl mainGrpCoreFifoFn_wf trivial
  have hs17 := flattenModQFnsOpt_sound pkg 17 [] mainGrpQdivIoIrqFn rfl
    mainGrpQdivIoIrqFn_wf trivial
  have hs18 := flattenModQFnsOpt_sound pkg 18 [] mainGrpDmaFilterFn rfl
    mainGrpDmaFilterFn_wf trivial
  have hCal19 : CalleesOk pkg 19 mainSfrCallees
      (mainSfrBankStepFn QType.interp QType.interpFn) := by
    dsimp only [mainSfrCallees, mainSfrBankStepFn]
    refine calleesOk_bindQFns mainGrpCoreFifoFn_wf _ _ (by decide)
      ⟨fn16_mainCoreFifo, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs16 ?_
    refine calleesOk_bindQFns mainGrpQdivIoIrqFn_wf _ _ (by decide)
      ⟨fn17_mainQdivIoIrq, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs17 ?_
    exact calleesOk_bindQFns_last mainGrpDmaFilterFn_wf _ (by decide)
      ⟨fn18_mainDmaFilter, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs18 trivial
  have hs19 := flattenModQFnsOpt_sound pkg 19 mainSfrCallees mainSfrBankStepFn
    rfl qBioMainSfrBank_wf.1 hCal19
  have hs20 := flattenModQFnsOpt_sound pkg 20 [] aliasSfrBankStepFn rfl
    aliasSfrBankStepFn_wf trivial
  have hCal21 : CalleesOk pkg 21 bioSfrCallees (qBioSfrBank.step QType.interp QType.interpFn) := by
    dsimp only [bioSfrCallees, qBioSfrBank, mkSeq, bioSfrBankStepFn]
    refine calleesOk_bindQFns qBioMainSfrBank_wf.1 _ _ (by decide)
      ⟨fn19_mainSfrBank, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs19 ?_
    exact calleesOk_bindQFns_last aliasSfrBankStepFn_wf _ (by decide)
      ⟨fn20_aliasSfrBank, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs20 trivial
  have hs21 := flattenModQFnsOpt_sound pkg 21 bioSfrCallees qBioSfrBank.step
    rfl qBioSfrBank_wf.1 hCal21
  refine ⟨fun i hi => ?_, hs21⟩
  dsimp only
  match i, hi with
  | 0, _ =>
    rw [show (16 + 0 : Nat) = 16 from rfl,
        show grpBFns[0]'(by decide) = fn16_mainCoreFifo from rfl]
    exact flattenModQFnsOpt_checkWf pkg 16 [] mainGrpCoreFifoFn mainGrpCoreFifoFn_wf trivial
  | 1, _ =>
    rw [show (16 + 1 : Nat) = 17 from rfl,
        show grpBFns[1]'(by decide) = fn17_mainQdivIoIrq from rfl]
    exact flattenModQFnsOpt_checkWf pkg 17 [] mainGrpQdivIoIrqFn mainGrpQdivIoIrqFn_wf trivial
  | 2, _ =>
    rw [show (16 + 2 : Nat) = 18 from rfl,
        show grpBFns[2]'(by decide) = fn18_mainDmaFilter from rfl]
    exact flattenModQFnsOpt_checkWf pkg 18 [] mainGrpDmaFilterFn mainGrpDmaFilterFn_wf trivial
  | 3, _ =>
    rw [show (16 + 3 : Nat) = 19 from rfl,
        show grpBFns[3]'(by decide) = fn19_mainSfrBank from rfl]
    exact flattenModQFnsOpt_checkWf pkg 19 mainSfrCallees mainSfrBankStepFn
      qBioMainSfrBank_wf.1 hCal19
  | 4, _ =>
    rw [show (16 + 4 : Nat) = 20 from rfl,
        show grpBFns[4]'(by decide) = fn20_aliasSfrBank from rfl]
    exact flattenModQFnsOpt_checkWf pkg 20 [] aliasSfrBankStepFn aliasSfrBankStepFn_wf trivial
  | 5, _ =>
    rw [show (16 + 5 : Nat) = 21 from rfl,
        show grpBFns[5]'(by decide) = fn21_bioSfrBank from rfl]
    exact flattenModQSeq_checkWf pkg 21 bioSfrCallees qBioSfrBank qBioSfrBank_wf hCal21
  | _ + 6, h => omega

private theorem grpB_shared_wf_and_sound :
    (∀ (i : Nat) (hi : i < 8),
      let hSz : 6 + i < grpBFns.size := by
        simp only [grpBFns, List.size_toArray, List.length_cons, List.length_nil]; omega
      (grpBFns[6 + i]'hSz).checkWf bioBdmaModWordPkg (22 + i) = true) ∧
    (∀ v, bioBdmaModWordPkg.evalFnW 29
      (QType.pair SharedAclkGlueState.qtype SharedAclkGlueIn.qtype).size
      (QType.pair SharedAclkGlueState.qtype SharedAclkGlueOut.qtype).size
      ((QType.pair SharedAclkGlueState.qtype SharedAclkGlueIn.qtype).pack v) =
      (QType.pair SharedAclkGlueState.qtype SharedAclkGlueOut.qtype).pack
        ((qSharedAclkGlue.step QType.interp QType.interpFn).interp v)) := by
  let pkg := bioBdmaModWordPkg
  have hs22 := flattenModQFnsOpt_sound pkg 22 [] qHostAclkSync.step rfl qHostAclkSync_wf.1 trivial
  have hs23 := flattenModQFnsOpt_sound pkg 23 [] qDmaReqEventGlue.step rfl
    qDmaReqEventGlue_wf.1 trivial
  have hs24 := flattenModQFnsOpt_sound pkg 24 [] qHostMemRdataMux.step rfl
    qHostMemRdataMux_wf.1 trivial
  have hs25 := flattenModQFnsOpt_sound pkg 25 [] qFifoHub.body rfl qFifoHub_wf trivial
  have hs26 := flattenModQFnsOpt_sound pkg 26 [] qEventGlue.step rfl qEventGlue_wf.1 trivial
  have hs27 := flattenModQFnsOpt_sound pkg 27 [] qGpioGlue.step rfl qGpioGlue_wf.1 trivial
  have hs28 := flattenModQFnsOpt_sound pkg 28 [] qDmaArbGlue.step rfl qDmaArbGlue_wf.1 trivial
  have hCal29 : CalleesOk pkg 29 sharedAclkCallees
      (qSharedAclkGlue.step QType.interp QType.interpFn) := by
    dsimp only [sharedAclkCallees, qSharedAclkGlue, mkSeq, sharedAclkGlueStepFn]
    refine calleesOk_bindQFns qHostAclkSync_wf.1 _ _ (by decide)
      ⟨fn22_hostAclkSync, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs22 ?_
    refine calleesOk_bindQFns qDmaReqEventGlue_wf.1 _ _ (by decide)
      ⟨fn23_dmaReqEvent, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs23 ?_
    refine calleesOk_bindQFns qHostMemRdataMux_wf.1 _ _ (by decide)
      ⟨fn24_hostMemRdata, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs24 ?_
    refine calleesOk_bindQFns qFifoHub_wf _ _ (by decide)
      ⟨fn25_fifoHub, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs25 ?_
    refine calleesOk_bindQFns qEventGlue_wf.1 _ _ (by decide)
      ⟨fn26_eventGlue, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs26 ?_
    refine calleesOk_bindQFns qGpioGlue_wf.1 _ _ (by decide)
      ⟨fn27_gpioGlue, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs27 ?_
    exact calleesOk_bindQFns_last qDmaArbGlue_wf.1 _ (by decide)
      ⟨fn28_dmaArbGlue, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs28 trivial
  have hs29 := flattenModQFnsOpt_sound pkg 29 sharedAclkCallees qSharedAclkGlue.step
    rfl qSharedAclkGlue_wf.1 hCal29
  refine ⟨fun i hi => ?_, hs29⟩
  match i, hi with
  | 0, _ => change fn22_hostAclkSync.checkWf pkg 22 = true
            exact flattenModQSeq_checkWf pkg 22 [] qHostAclkSync qHostAclkSync_wf trivial
  | 1, _ => change fn23_dmaReqEvent.checkWf pkg 23 = true
            exact flattenModQSeq_checkWf pkg 23 [] qDmaReqEventGlue qDmaReqEventGlue_wf trivial
  | 2, _ => change fn24_hostMemRdata.checkWf pkg 24 = true
            exact flattenModQSeq_checkWf pkg 24 [] qHostMemRdataMux qHostMemRdataMux_wf trivial
  | 3, _ => change fn25_fifoHub.checkWf pkg 25 = true
            exact flattenModQFnsOpt_checkWf pkg 25 [] qFifoHub.body qFifoHub_wf trivial
  | 4, _ => change fn26_eventGlue.checkWf pkg 26 = true
            exact flattenModQSeq_checkWf pkg 26 [] qEventGlue qEventGlue_wf trivial
  | 5, _ => change fn27_gpioGlue.checkWf pkg 27 = true
            exact flattenModQSeq_checkWf pkg 27 [] qGpioGlue qGpioGlue_wf trivial
  | 6, _ => change fn28_dmaArbGlue.checkWf pkg 28 = true
            exact flattenModQSeq_checkWf pkg 28 [] qDmaArbGlue qDmaArbGlue_wf trivial
  | 7, _ => change fn29_sharedAclkGlue.checkWf pkg 29 = true
            exact flattenModQSeq_checkWf pkg 29 sharedAclkCallees qSharedAclkGlue
              qSharedAclkGlue_wf hCal29
  | _ + 8, h => omega

private theorem grpB_wf_and_sound :
    (∀ (i : Nat) (hi : i < grpBFns.size),
      (grpBFns[i]'hi).checkWf bioBdmaModWordPkg (16 + i) = true) ∧
    (∀ v, bioBdmaModWordPkg.evalFnW 21
      (QType.pair BioSfrBankState.qtype BioSfrBankIn.qtype).size
      (QType.pair BioSfrBankState.qtype BioSfrBankOut.qtype).size
      ((QType.pair BioSfrBankState.qtype BioSfrBankIn.qtype).pack v) =
      (QType.pair BioSfrBankState.qtype BioSfrBankOut.qtype).pack
        ((qBioSfrBank.step QType.interp QType.interpFn).interp v)) ∧
    (∀ v, bioBdmaModWordPkg.evalFnW 29
      (QType.pair SharedAclkGlueState.qtype SharedAclkGlueIn.qtype).size
      (QType.pair SharedAclkGlueState.qtype SharedAclkGlueOut.qtype).size
      ((QType.pair SharedAclkGlueState.qtype SharedAclkGlueIn.qtype).pack v) =
      (QType.pair SharedAclkGlueState.qtype SharedAclkGlueOut.qtype).pack
        ((qSharedAclkGlue.step QType.interp QType.interpFn).interp v)) := by
  have ⟨hSfrWf, hs21⟩ := grpB_sfr_wf_and_sound
  have ⟨hShWf, hs29⟩ := grpB_shared_wf_and_sound
  refine ⟨fun i hi => ?_, hs21, hs29⟩
  by_cases h6 : i < 6
  · exact hSfrWf i h6
  · have hSz : grpBFns.size = 14 := rfl
    have h8 : i - 6 < 8 := by omega
    have hE1 : 6 + (i - 6) = i := by omega
    have hE2 : 22 + (i - 6) = 16 + i := by omega
    simpa [hE1, hE2] using hShWf (i - 6) h8

private theorem grpC_wf_and_sound :
    (∀ (i : Nat) (hi : i < grpCFns.size),
      (grpCFns[i]'hi).checkWf bioBdmaModWordPkg (30 + i) = true) ∧
    (∀ v, bioBdmaModWordPkg.evalFnW 30 _ _
      ((QType.pair (.bits 192) (.array (.bits 32) 6)).pack v) =
      (QType.array (.bits 32) 6).pack ((bioDmareqStatFn QType.interp QType.interpFn).interp v)) ∧
    (∀ v, bioBdmaModWordPkg.evalFnW 31 _ _
      ((QType.pair CdcL2pBankState.qtype CdcL2pBankIn.qtype).pack v) =
      (QType.pair CdcL2pBankState.qtype CdcL2pBankOut.qtype).pack
        ((qCdcL2pBank.step QType.interp QType.interpFn).interp v)) ∧
    (∀ v, bioBdmaModWordPkg.evalFnW 32 _ _
      ((QType.pair CdcBlindedState.qtype CdcBlindedIn.qtype).pack v) =
      (QType.pair CdcBlindedState.qtype CdcBlindedOut.qtype).pack
        ((qCdcBlinded.step QType.interp QType.interpFn).interp v)) ∧
    (∀ v, bioBdmaModWordPkg.evalFnW 33 _ _
      ((QType.pair PclkGlueState.qtype PclkGlueIn.qtype).pack v) =
      (QType.pair PclkGlueState.qtype PclkGlueOut.qtype).pack
        ((qPclkGlue.step QType.interp QType.interpFn).interp v)) ∧
    (∀ v, bioBdmaModWordPkg.evalFnW 34 _ _
      (PclkGlueState.qtype.pack v) =
      PclkGlueState.qtype.pack ((pclkGlueAsyncRstFn QType.interp QType.interpFn).interp v)) ∧
    (∀ v, bioBdmaModWordPkg.evalFnW 36 _ _
      (Dividers4In.qtype.pack v) =
      Dividers4Out.qtype.pack ((stepDividers4Fn QType.interp QType.interpFn).interp v)) ∧
    (∀ v, bioBdmaModWordPkg.evalFnW 41 _ _
      (CoresAndGlue4In.qtype.pack v) =
      CoresAndGlue4Out.qtype.pack ((stepCoresAndGlue4Fn QType.interp QType.interpFn).interp v)) ∧
    (∀ v, bioBdmaModWordPkg.evalFnW 42 _ _
      (SharedAclkGlueState.qtype.pack v) =
      SharedAclkGlueState.qtype.pack
        ((sharedAclkAsyncRstFn QType.interp QType.interpFn).interp v)) ∧
    (∀ v, bioBdmaModWordPkg.evalFnW 44 _ _
      (Fifos4In.qtype.pack v) =
      (QType.array RegFifoState.qtype 4).pack
        ((stepFifos4Fn QType.interp QType.interpFn).interp v)) := by
  let pkg := bioBdmaModWordPkg
  have hs15 := grpA_wf_and_sound.2
  have hs30 := flattenModQFnsOpt_sound pkg 30 [] bioDmareqStatFn rfl bioDmareqStatFn_wf trivial
  have hs31 := flattenModQFnsOpt_sound pkg 31 [] qCdcL2pBank.step rfl qCdcL2pBank_wf.1 trivial
  have hs32 := flattenModQFnsOpt_sound pkg 32 [] qCdcBlinded.step rfl qCdcBlinded_wf.1 trivial
  have hs33 := flattenModQFnsOpt_sound pkg 33 [] qPclkGlue.step rfl qPclkGlue_wf.1 trivial
  have hs34 := flattenModQFnsOpt_sound pkg 34 [] pclkGlueAsyncRstFn rfl
    pclkGlueAsyncRstFn_wf trivial
  have hs35 := flattenModQFnsOpt_sound pkg 35 [] qPioDivider.step rfl qPioDivider_wf.1 trivial
  have hCal36 : CalleesOk pkg 36 stepDividers4Callees
      (stepDividers4Fn QType.interp QType.interpFn) := by
    dsimp only [stepDividers4Callees, stepDividers4Fn]
    exact calleesOk_bindQFns_last qPioDivider_wf.1 _ (by decide)
      ⟨fn35_pioDivider, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs35 trivial
  have hs36 := flattenModQFnsOpt_sound pkg 36 stepDividers4Callees stepDividers4Fn
    rfl stepDividers4Fn_wf hCal36
  have hs37 := flattenModQFnsOpt_sound pkg 37 [] coreAsyncRstFn rfl coreAsyncRstFn_wf trivial
  have hs38 := flattenModQFnsOpt_sound pkg 38 [] qPerCoreGlue.step rfl qPerCoreGlue_wf.1 trivial
  have hs39 := flattenModQFnsOpt_sound pkg 39 [] qImemRam.step rfl qImemRam_wf.1 trivial
  have hCal40 : CalleesOk pkg 40 stepCoreSliceCallees
      (stepCoreSliceFn QType.interp QType.interpFn) := by
    dsimp only [stepCoreSliceCallees, stepCoreSliceFn]
    refine calleesOk_bindQFns qPicoRv32_wf.1 _ _ (by decide)
      ⟨fn15_picoRv32, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs15 ?_
    refine calleesOk_bindQFns coreAsyncRstFn_wf _ _ (by decide)
      ⟨fn37_coreAsyncRst, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs37 ?_
    refine calleesOk_bindQFns qPerCoreGlue_wf.1 _ _ (by decide)
      ⟨fn38_perCoreGlue, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs38 ?_
    exact calleesOk_bindQFns_last qImemRam_wf.1 _ (by decide)
      ⟨fn39_imemRam, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs39 trivial
  have hs40 := flattenModQFnsOpt_sound pkg 40 stepCoreSliceCallees stepCoreSliceFn
    rfl stepCoreSliceFn_wf hCal40
  have hCal41 : CalleesOk pkg 41 stepCoresAndGlue4Callees
      (stepCoresAndGlue4Fn QType.interp QType.interpFn) := by
    dsimp only [stepCoresAndGlue4Callees, stepCoresAndGlue4Fn]
    exact calleesOk_bindQFns_last stepCoreSliceFn_wf _ (by decide)
      ⟨fn40_stepCoreSlice, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs40 trivial
  have hs41 := flattenModQFnsOpt_sound pkg 41 stepCoresAndGlue4Callees stepCoresAndGlue4Fn
    rfl stepCoresAndGlue4Fn_wf hCal41
  have hs42 := flattenModQFnsOpt_sound pkg 42 [] sharedAclkAsyncRstFn rfl
    sharedAclkAsyncRstFn_wf trivial
  have hs43 := flattenModQFnsOpt_sound pkg 43 [] qRegFifo.step rfl qRegFifo_wf.1 trivial
  have hCal44 : CalleesOk pkg 44 stepFifos4Callees
      (stepFifos4Fn QType.interp QType.interpFn) := by
    dsimp only [stepFifos4Callees, stepFifos4Fn]
    exact calleesOk_bindQFns_last qRegFifo_wf.1 _ (by decide)
      ⟨fn43_regFifo, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs43 trivial
  have hs44 := flattenModQFnsOpt_sound pkg 44 stepFifos4Callees stepFifos4Fn
    rfl stepFifos4Fn_wf hCal44
  refine ⟨fun i hi => ?_, hs30, hs31, hs32, hs33, hs34, hs36, hs41, hs42, hs44⟩
  match i, hi with
  | 0,  _ => change fn30_dmareqStat.checkWf pkg 30 = true
             exact flattenModQFnsOpt_checkWf pkg 30 [] bioDmareqStatFn bioDmareqStatFn_wf trivial
  | 1,  _ => change fn31_cdcL2pBank.checkWf pkg 31 = true
             exact flattenModQSeq_checkWf pkg 31 [] qCdcL2pBank qCdcL2pBank_wf trivial
  | 2,  _ => change fn32_cdcBlinded.checkWf pkg 32 = true
             exact flattenModQSeq_checkWf pkg 32 [] qCdcBlinded qCdcBlinded_wf trivial
  | 3,  _ => change fn33_pclkGlue.checkWf pkg 33 = true
             exact flattenModQSeq_checkWf pkg 33 [] qPclkGlue qPclkGlue_wf trivial
  | 4,  _ => change fn34_pclkAsync.checkWf pkg 34 = true
             exact flattenModQFnsOpt_checkWf pkg 34 [] pclkGlueAsyncRstFn
               pclkGlueAsyncRstFn_wf trivial
  | 5,  _ => change fn35_pioDivider.checkWf pkg 35 = true
             exact flattenModQSeq_checkWf pkg 35 [] qPioDivider qPioDivider_wf trivial
  | 6,  _ => change fn36_stepDividers4.checkWf pkg 36 = true
             exact flattenModQFnsOpt_checkWf pkg 36 stepDividers4Callees stepDividers4Fn
               stepDividers4Fn_wf hCal36
  | 7,  _ => change fn37_coreAsyncRst.checkWf pkg 37 = true
             exact flattenModQFnsOpt_checkWf pkg 37 [] coreAsyncRstFn coreAsyncRstFn_wf trivial
  | 8,  _ => change fn38_perCoreGlue.checkWf pkg 38 = true
             exact flattenModQSeq_checkWf pkg 38 [] qPerCoreGlue qPerCoreGlue_wf trivial
  | 9,  _ => change fn39_imemRam.checkWf pkg 39 = true
             exact flattenModQSeq_checkWf pkg 39 [] qImemRam qImemRam_wf trivial
  | 10, _ => change fn40_stepCoreSlice.checkWf pkg 40 = true
             exact flattenModQFnsOpt_checkWf pkg 40 stepCoreSliceCallees stepCoreSliceFn
               stepCoreSliceFn_wf hCal40
  | 11, _ => change fn41_stepCoresAndGlue4.checkWf pkg 41 = true
             exact flattenModQFnsOpt_checkWf pkg 41 stepCoresAndGlue4Callees stepCoresAndGlue4Fn
               stepCoresAndGlue4Fn_wf hCal41
  | 12, _ => change fn42_sharedAsync.checkWf pkg 42 = true
             exact flattenModQFnsOpt_checkWf pkg 42 [] sharedAclkAsyncRstFn
               sharedAclkAsyncRstFn_wf trivial
  | 13, _ => change fn43_regFifo.checkWf pkg 43 = true
             exact flattenModQSeq_checkWf pkg 43 [] qRegFifo qRegFifo_wf trivial
  | 14, _ => change fn44_stepFifos4.checkWf pkg 44 = true
             exact flattenModQFnsOpt_checkWf pkg 44 stepFifos4Callees stepFifos4Fn
               stepFifos4Fn_wf hCal44
  | _ + 15, h => exact absurd h (by simp [grpCFns])

private theorem bioBdma_callees_and_sound :
    bioBdmaModWordPkg.checkWf = true ∧
    (∀ (st : BioBdmaState.qtype.interp) (inp : BioBdmaIn.qtype.interp),
      bioBdmaModWordPkg.evalFnW 57
        (QType.pair BioBdmaState.qtype BioBdmaIn.qtype).size
        (QType.pair BioBdmaState.qtype BioBdmaOut.qtype).size
        ((QType.pair BioBdmaState.qtype BioBdmaIn.qtype).pack (st, inp)) =
      (QType.pair BioBdmaState.qtype BioBdmaOut.qtype).pack (qBioBdma.stepFn st inp)) ∧
    (∀ (st : BioBdmaState.qtype.interp) (wInp : BioBdmaSiliconWrapIn.qtype.interp),
      bioBdmaModWordPkg.evalFnW 58
        (QType.pair BioBdmaState.qtype BioBdmaSiliconWrapIn.qtype).size
        (QType.pair BioBdmaState.qtype BioBdmaOut.qtype).size
        ((QType.pair BioBdmaState.qtype BioBdmaSiliconWrapIn.qtype).pack (st, wInp)) =
      (QType.pair BioBdmaState.qtype BioBdmaOut.qtype).pack
        (qBioBdmaSiliconWrap.stepFn st wInp)) ∧
    CalleesOk bioBdmaModWordPkg (bioBdmaModWordPkg.fns.size - 1)
      bioBdmaSiliconWrapCallees
      (qBioBdmaSiliconWrap.step QType.interp QType.interpFn) := by
  let pkg := bioBdmaModWordPkg
  have hAWf := grpA_wf_and_sound.1
  have ⟨hBWf, hs21, hs29⟩ := grpB_wf_and_sound
  have ⟨hCWf, hs30, hs31, hs32, hs33, hs34, hs36, hs41, hs42, hs44⟩ := grpC_wf_and_sound
  have hs45 := flattenModQFnsOpt_sound pkg 45 [] crossbarMooreOutFn rfl
    crossbarMooreOutFn_wf trivial
  have hs46 := flattenModQFnsOpt_sound pkg 46 [] qPicoAxilAdapter.step rfl
    qPicoAxilAdapter_wf.1 trivial
  have hs47 := flattenModQFnsOpt_sound pkg 47 [] qCrossbarWr.step rfl qCrossbarWr_wf.1 trivial
  have hs48 := flattenModQFnsOpt_sound pkg 48 [] qCrossbarRd.step rfl qCrossbarRd_wf.1 trivial
  have hCal49 : CalleesOk pkg 49 crossbarCallees (qCrossbar.step QType.interp QType.interpFn) := by
    dsimp only [crossbarCallees, qCrossbar, mkSeq]
    refine calleesOk_bindQFns qCrossbarWr_wf.1 _ _ (by decide)
      ⟨fn47_crossbarWr, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs47 ?_
    exact calleesOk_bindQFns_last qCrossbarRd_wf.1 _ (by decide)
      ⟨fn48_crossbarRd, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs48 trivial
  have hs49 := flattenModQFnsOpt_sound pkg 49 crossbarCallees qCrossbar.step
    rfl qCrossbar_wf.1 hCal49
  have hs50 := flattenModQFnsOpt_sound pkg 50 [] crossbarAsyncRstFn rfl
    crossbarAsyncRstFn_wf trivial
  have hs51 := flattenModQFnsOpt_sound pkg 51 [] qAxilCdcWr.step rfl qAxilCdcWr_wf.1 trivial
  have hs52 := flattenModQFnsOpt_sound pkg 52 [] qAxilCdcRd.step rfl qAxilCdcRd_wf.1 trivial
  have hCal53 : CalleesOk pkg 53 axilCdcCallees (qAxilCdc.step QType.interp QType.interpFn) := by
    dsimp only [axilCdcCallees, qAxilCdc, mkSeq, axilCdcStepFn]
    refine calleesOk_bindQFns qAxilCdcWr_wf.1 _ _ (by decide)
      ⟨fn51_axilCdcWr, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs51 ?_
    exact calleesOk_bindQFns_last qAxilCdcRd_wf.1 _ (by decide)
      ⟨fn52_axilCdcRd, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs52 trivial
  have hs53 := flattenModQFnsOpt_sound pkg 53 axilCdcCallees qAxilCdc.step
    rfl qAxilCdc_wf.1 hCal53
  have hs54 := flattenModQFnsOpt_sound pkg 54 [] qAxilFilter.body rfl qAxilFilter_wf trivial
  have hs55 := flattenModQFnsOpt_sound pkg 55 [] qHclkGlue.body rfl qHclkGlue_wf trivial
  have hCal56 : CalleesOk pkg 56 stepHostAxilTailCallees
      (stepHostAxilTailFn QType.interp QType.interpFn) := by
    dsimp only [stepHostAxilTailCallees, stepHostAxilTailFn]
    refine calleesOk_bindQFns qAxilCdc_wf.1 _ _ (by decide)
      ⟨fn53_axilCdc, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs53 ?_
    refine calleesOk_bindQFns qAxilFilter_wf _ _ (by decide)
      ⟨fn54_axilFilter, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs54 ?_
    exact calleesOk_bindQFns_last qHclkGlue_wf _ (by decide)
      ⟨fn55_hclkGlue, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs55 trivial
  have hs56 := flattenModQFnsOpt_sound pkg 56 stepHostAxilTailCallees stepHostAxilTailFn
    rfl stepHostAxilTailFn_wf hCal56
  have hCal57 : CalleesOk pkg 57 bioBdmaCallees (qBioBdma.step QType.interp QType.interpFn) := by
    dsimp only [bioBdmaCallees, qBioBdma, qBioBdmaOf, mkSeq, bioBdmaStepFnOf]
    refine calleesOk_bindQFns bioDmareqStatFn_wf _ _ (by decide)
      ⟨fn30_dmareqStat, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs30 ?_
    refine calleesOk_bindQFns qBioSfrBank_wf.1 _ _ (by decide)
      ⟨fn21_bioSfrBank, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs21 ?_
    refine calleesOk_bindQFns qCdcL2pBank_wf.1 _ _ (by decide)
      ⟨fn31_cdcL2pBank, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs31 ?_
    refine calleesOk_bindQFns qCdcBlinded_wf.1 _ _ (by decide)
      ⟨fn32_cdcBlinded, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs32 ?_
    refine calleesOk_bindQFns qPclkGlue_wf.1 _ _ (by decide)
      ⟨fn33_pclkGlue, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs33 ?_
    refine calleesOk_bindQFns pclkGlueAsyncRstFn_wf _ _ (by decide)
      ⟨fn34_pclkAsync, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs34 ?_
    refine calleesOk_bindQFns stepDividers4Fn_wf _ _ (by decide)
      ⟨fn36_stepDividers4, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs36 ?_
    refine calleesOk_bindQFns stepCoresAndGlue4Fn_wf _ _ (by decide)
      ⟨fn41_stepCoresAndGlue4, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs41 ?_
    refine calleesOk_bindQFns qSharedAclkGlue_wf.1 _ _ (by decide)
      ⟨fn29_sharedAclkGlue, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs29 ?_
    refine calleesOk_bindQFns sharedAclkAsyncRstFn_wf _ _ (by decide)
      ⟨fn42_sharedAsync, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs42 ?_
    refine calleesOk_bindQFns stepFifos4Fn_wf _ _ (by decide)
      ⟨fn44_stepFifos4, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs44 ?_
    refine calleesOk_bindQFns crossbarMooreOutFn_wf _ _ (by decide)
      ⟨fn45_crossbarMoore, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs45 ?_
    refine calleesOk_bindQFns qPicoAxilAdapter_wf.1 _ _ (by decide)
      ⟨fn46_picoAxilAdapter, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs46 ?_
    refine calleesOk_bindQFns qCrossbar_wf.1 _ _ (by decide)
      ⟨fn49_crossbar, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs49 ?_
    refine calleesOk_bindQFns crossbarAsyncRstFn_wf _ _ (by decide)
      ⟨fn50_crossbarAsync, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs50 ?_
    exact calleesOk_bindQFns_last stepHostAxilTailFn_wf _ (by decide)
      ⟨fn56_stepHostAxilTail, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs56
      trivial
  have hs57 := flattenModQFnsOpt_sound pkg 57 bioBdmaCallees qBioBdma.step
    rfl qBioBdma_wf.1 hCal57
  have hCal58 : CalleesOk pkg 58 bioBdmaSiliconWrapCallees
      (qBioBdmaSiliconWrap.step QType.interp QType.interpFn) := by
    dsimp only [bioBdmaSiliconWrapCallees, qBioBdmaSiliconWrap, qBioBdmaSiliconWrapOf, mkSeq]
    exact calleesOk_bindQFns_last qBioBdma_wf.1 _ (by decide)
      ⟨fn57_bioBdma, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs57 trivial
  have hs58 := flattenModQFnsOpt_sound pkg 58 bioBdmaSiliconWrapCallees qBioBdmaSiliconWrap.step
    rfl qBioBdmaSiliconWrap_wf.1 hCal58
  have hDWf : ∀ (j : Nat) (hj : j < grpDFns.size),
      (grpDFns[j]'hj).checkWf pkg (45 + j) = true := by
    intro j hj
    match j, hj with
    | 0,  _ => change fn45_crossbarMoore.checkWf pkg 45 = true
               exact flattenModQFnsOpt_checkWf pkg 45 [] crossbarMooreOutFn
                 crossbarMooreOutFn_wf trivial
    | 1,  _ => change fn46_picoAxilAdapter.checkWf pkg 46 = true
               exact flattenModQSeq_checkWf pkg 46 [] qPicoAxilAdapter qPicoAxilAdapter_wf trivial
    | 2,  _ => change fn47_crossbarWr.checkWf pkg 47 = true
               exact flattenModQSeq_checkWf pkg 47 [] qCrossbarWr qCrossbarWr_wf trivial
    | 3,  _ => change fn48_crossbarRd.checkWf pkg 48 = true
               exact flattenModQSeq_checkWf pkg 48 [] qCrossbarRd qCrossbarRd_wf trivial
    | 4,  _ => change fn49_crossbar.checkWf pkg 49 = true
               exact flattenModQSeq_checkWf pkg 49 crossbarCallees qCrossbar qCrossbar_wf hCal49
    | 5,  _ => change fn50_crossbarAsync.checkWf pkg 50 = true
               exact flattenModQFnsOpt_checkWf pkg 50 [] crossbarAsyncRstFn
                 crossbarAsyncRstFn_wf trivial
    | 6,  _ => change fn51_axilCdcWr.checkWf pkg 51 = true
               exact flattenModQSeq_checkWf pkg 51 [] qAxilCdcWr qAxilCdcWr_wf trivial
    | 7,  _ => change fn52_axilCdcRd.checkWf pkg 52 = true
               exact flattenModQSeq_checkWf pkg 52 [] qAxilCdcRd qAxilCdcRd_wf trivial
    | 8,  _ => change fn53_axilCdc.checkWf pkg 53 = true
               exact flattenModQSeq_checkWf pkg 53 axilCdcCallees qAxilCdc qAxilCdc_wf hCal53
    | 9,  _ => change fn54_axilFilter.checkWf pkg 54 = true
               exact flattenModQFnsOpt_checkWf pkg 54 [] qAxilFilter.body qAxilFilter_wf trivial
    | 10, _ => change fn55_hclkGlue.checkWf pkg 55 = true
               exact flattenModQFnsOpt_checkWf pkg 55 [] qHclkGlue.body qHclkGlue_wf trivial
    | 11, _ => change fn56_stepHostAxilTail.checkWf pkg 56 = true
               exact flattenModQFnsOpt_checkWf pkg 56 stepHostAxilTailCallees stepHostAxilTailFn
                 stepHostAxilTailFn_wf hCal56
    | 12, _ => change fn57_bioBdma.checkWf pkg 57 = true
               exact flattenModQSeq_checkWf pkg 57 bioBdmaCallees qBioBdma qBioBdma_wf hCal57
    | 13, _ => change fn58_bioBdmaSiliconWrap.checkWf pkg 58 = true
               exact flattenModQSeq_checkWf pkg 58 bioBdmaSiliconWrapCallees qBioBdmaSiliconWrap
                 qBioBdmaSiliconWrap_wf hCal58
    | _ + 14, h => exact absurd h (by simp [grpDFns])
  have hWf : pkg.checkWf = true := by
    refine ModWordPkg.checkWf_of_forall pkg fun i hi => ?_
    have hi' : i < (((grpAFns ++ grpBFns) ++ grpCFns) ++ grpDFns).size := by
      simpa [pkg, pkg_fns_eq] using hi
    have hEq : pkg.fns[i]'hi = (((grpAFns ++ grpBFns) ++ grpCFns) ++ grpDFns)[i]'hi' := by
      simp [pkg, pkg_fns_eq]
    rw [hEq, getElem_append4]
    by_cases h1 : i < grpAFns.size
    · simp only [h1, ↓reduceDIte]
      exact hAWf i h1
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : i < grpAFns.size + grpBFns.size
      · simp only [h2, ↓reduceDIte]
        have hIdx : 16 + (i - grpAFns.size) = i := by
          have : grpAFns.size = 16 := rfl; omega
        simpa [hIdx] using hBWf (i - grpAFns.size) (by have : grpAFns.size = 16 := rfl; omega)
      · simp only [h2, ↓reduceDIte]
        by_cases h3 : i < grpAFns.size + grpBFns.size + grpCFns.size
        · simp only [h3, ↓reduceDIte]
          have hIdx : 30 + (i - (grpAFns.size + grpBFns.size)) = i := by
            have : grpAFns.size = 16 := rfl; have : grpBFns.size = 14 := rfl; omega
          simpa [hIdx] using hCWf (i - (grpAFns.size + grpBFns.size))
            (by have : grpAFns.size = 16 := rfl; have : grpBFns.size = 14 := rfl; omega)
        · simp only [h3, ↓reduceDIte]
          have hIdx : 45 + (i - (grpAFns.size + grpBFns.size + grpCFns.size)) = i := by
            have : grpAFns.size = 16 := rfl; have : grpBFns.size = 14 := rfl
            have : grpCFns.size = 15 := rfl; omega
          simpa [hIdx] using hDWf (i - (grpAFns.size + grpBFns.size + grpCFns.size))
            (by have : grpAFns.size = 16 := rfl; have : grpBFns.size = 14 := rfl
                have : grpCFns.size = 15 := rfl; simp only [Array.size_append] at hi'; omega)
  exact ⟨hWf, fun st inp => hs57 (st, inp), fun st wInp => hs58 (st, wInp), hCal58⟩

/-- Exact function count (`59` modular functions) of `bioBdmaModWordPkg`. -/
theorem bioBdmaModWordPkg_size : bioBdmaModWordPkg.fns.size = 59 := by rfl

/-- Complete `59`-module well-formedness & acyclicity certificate for `bioBdmaModWordPkg`
(`<= std3`). -/
theorem bioBdmaModWordPkg_wf : bioBdmaModWordPkg.checkWf = true :=
  bioBdma_callees_and_sound.1

/-- Root-slot certificate matching `WordAigNative.modWordPkg_eq_origProb_left_of_post`
(`<= std3`). -/
theorem bioBdmaModWordPkg_root :
    bioBdmaModWordPkg.fns[bioBdmaModWordPkg.fns.size - 1]? =
      some (flattenModQSeq bioBdmaSiliconWrapCallees qBioBdmaSiliconWrap) := by rfl

/-- Root callee-agreement certificate matching `WordAigNative.modWordPkg_eq_origProb_left_of_post`
(`<= std3`). -/
theorem bioBdmaModWordPkg_calleesOk :
    CalleesOk bioBdmaModWordPkg (bioBdmaModWordPkg.fns.size - 1)
      bioBdmaSiliconWrapCallees (qBioBdmaSiliconWrap.step QType.interp QType.interpFn) :=
  bioBdma_callees_and_sound.2.2.2

/-- **Bit-Exact Whole-Block `W2AG` Soundness for `11,849`-FF `qBioBdmaSiliconWrap` (`<= std3`):**
evaluating root function `58` of `bioBdmaModWordPkg` equals `qBioBdmaSiliconWrap.stepFn`
bit-for-bit on every state and input! -/
theorem bioBdmaModWordPkg_sound
    (st : BioBdmaState.qtype.interp) (wInp : BioBdmaSiliconWrapIn.qtype.interp) :
    bioBdmaModWordPkg.evalFnW 58
      (QType.pair BioBdmaState.qtype BioBdmaSiliconWrapIn.qtype).size
      (QType.pair BioBdmaState.qtype BioBdmaOut.qtype).size
      ((QType.pair BioBdmaState.qtype BioBdmaSiliconWrapIn.qtype).pack (st, wInp)) =
    (QType.pair BioBdmaState.qtype BioBdmaOut.qtype).pack (qBioBdmaSiliconWrap.stepFn st wInp) :=
  bioBdma_callees_and_sound.2.2.1 st wInp

/-- **Bit-Exact Whole-Block `W2AG` Soundness for `11,849`-FF `qBioBdma` (`<= std3`):**
evaluating function `57` of `bioBdmaModWordPkg` equals `qBioBdma.stepFn` bit-for-bit on every
state and input! -/
theorem bioBdma_modWordPkg_sound
    (st : BioBdmaState.qtype.interp) (inp : BioBdmaIn.qtype.interp) :
    bioBdmaModWordPkg.evalFnW 57
      (QType.pair BioBdmaState.qtype BioBdmaIn.qtype).size
      (QType.pair BioBdmaState.qtype BioBdmaOut.qtype).size
      ((QType.pair BioBdmaState.qtype BioBdmaIn.qtype).pack (st, inp)) =
    (QType.pair BioBdmaState.qtype BioBdmaOut.qtype).pack (qBioBdma.stepFn st inp) :=
  bioBdma_callees_and_sound.2.1 st inp

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioWholeBlockShards
