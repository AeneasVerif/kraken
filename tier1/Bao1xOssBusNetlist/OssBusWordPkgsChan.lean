/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.QuartzWordCerts.Codec
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Ahb2Apb
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Axi2Ahb
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.BioChannel
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.DaricOssBridge
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Kernel-Checked Modular `W2AG` v1 Packages: Channel & Daric Bridges (`OssBusWordPkgsChan`)

Pure `<= std3` (`0` host images, `0` `MetaM`, `0` `sorry`, `0` warnings) modular `ModWordPkg`
certificates for the 4 Path 2 Daric OSS bridges (`qOssAhbToApb`, `qOssAhbToApbBioMux`,
`qOssAhbToAhbSyncB0`, `qOssAhbToAhbSync`) and 3 Channel modules (`qAxilCdc`, `qAxi2Ahb`,
`qBioChannel 0x124000#24`), plus inductive step-preservation proofs for `AxilCdcClkModeInv`
and `BioChanDeadBitsInv`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Bao1xOssBusNetlist.OssBusWordPkgs

open LeanQbe.T.Native
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcWr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcRd
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Ahb2Apb
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Axi2Ahb
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.BioChannel
open QuartzWordCerts

/-- Self-contained kernel-verified `W2AG` v1 `ModWordPkg` certificate for `m : QSeqModule`. -/
public structure OssModWordCert {In State Out : QType}
    (pkg : ModWordPkg) (m : QSeqModule In State Out) where
  callees   : List (Option Nat)
  hRoot     : pkg.fns[pkg.fns.size - 1]? = some (flattenModQSeq callees m)
  hCallees  : CalleesOk pkg (pkg.fns.size - 1) callees (m.step QType.interp QType.interpFn)
  hPkgParse : parseModWordPkg (encodeModWordPkgSized pkg).toList = some pkg

public section

/-! ## 1. Path 2 Daric OSS Bridges (`56`, `56`, `83`, `91` FF) -/

@[expose] def fnAhbToApb : ModWordFn := flattenModQSeq [] qOssAhbToApb
@[expose] def pkgAhbToApb : ModWordPkg := ⟨#[fnAhbToApb]⟩

private theorem fnAhbToApb_u32 : modWordFnWordsU32 fnAhbToApb = true := rfl

def ossAhbToApbCert : OssModWordCert pkgAhbToApb qOssAhbToApb where
  callees := []
  hRoot := rfl
  hCallees := trivial
  hPkgParse := parseModWordPkg_encodeModWordPkgSized pkgAhbToApb (by decide) fun f hf => by
    have : f = fnAhbToApb := by simpa [pkgAhbToApb] using hf
    subst this; exact fnAhbToApb_u32

@[expose] def fnApbMux16 : ModWordFn := flattenModQFnsOpt [] qApbMux16.body
@[expose] def bioMuxCallees : List (Option Nat) :=
  bindCallee qApbMux16.body 0 ++ bindCallee qOssAhbToApb.step 1
@[expose] def fnBioMux : ModWordFn := flattenModQSeq bioMuxCallees qOssAhbToApbBioMux
@[expose] def pkgBioMux : ModWordPkg := ⟨#[fnApbMux16, fnAhbToApb, fnBioMux]⟩

private theorem fnApbMux16_u32 : modWordFnWordsU32 fnApbMux16 = true := rfl
private theorem fnBioMux_u32 : modWordFnWordsU32 fnBioMux = true := rfl

private theorem bioMux_calleesOk :
    CalleesOk pkgBioMux 2 bioMuxCallees (qOssAhbToApbBioMux.step QType.interp QType.interpFn) := by
  have hs0 := flattenModQFnsOpt_sound pkgBioMux 0 [] qApbMux16.body rfl qApbMux16_wf trivial
  have hs1 := flattenModQFnsOpt_sound pkgBioMux 1 [] qOssAhbToApb.step rfl qOssAhbToApb_wf.1 trivial
  dsimp only [bioMuxCallees, qOssAhbToApbBioMux, mkSeq]
  refine calleesOk_bindQFns qApbMux16_wf _ _ (by decide)
    ⟨fnApbMux16, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs0 ?_
  exact calleesOk_bindQFns_last qOssAhbToApb_wf.1 _ (by decide)
    ⟨fnAhbToApb, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs1 trivial

def ossAhbToApbBioMuxCert : OssModWordCert pkgBioMux qOssAhbToApbBioMux where
  callees := bioMuxCallees
  hRoot := rfl
  hCallees := bioMux_calleesOk
  hPkgParse := parseModWordPkg_encodeModWordPkgSized pkgBioMux (by decide) fun f hf => by
    change f ∈ [fnApbMux16, fnAhbToApb, fnBioMux] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact fnApbMux16_u32
    · exact fnAhbToApb_u32
    · exact fnBioMux_u32

@[expose] def fnSyncB0 : ModWordFn := flattenModQSeq [] qOssAhbToAhbSyncB0
@[expose] def pkgSyncB0 : ModWordPkg := ⟨#[fnSyncB0]⟩
private theorem fnSyncB0_u32 : modWordFnWordsU32 fnSyncB0 = true := rfl

def ossAhbToAhbSyncB0Cert : OssModWordCert pkgSyncB0 qOssAhbToAhbSyncB0 where
  callees := []
  hRoot := rfl
  hCallees := trivial
  hPkgParse := parseModWordPkg_encodeModWordPkgSized pkgSyncB0 (by decide) fun f hf => by
    have : f = fnSyncB0 := by simpa [pkgSyncB0] using hf
    subst this; exact fnSyncB0_u32

@[expose] def fnSyncB1 : ModWordFn := flattenModQSeq [] qOssAhbToAhbSync
@[expose] def pkgSyncB1 : ModWordPkg := ⟨#[fnSyncB1]⟩
private theorem fnSyncB1_u32 : modWordFnWordsU32 fnSyncB1 = true := rfl

def ossAhbToAhbSyncB1Cert : OssModWordCert pkgSyncB1 qOssAhbToAhbSync where
  callees := []
  hRoot := rfl
  hCallees := trivial
  hPkgParse := parseModWordPkg_encodeModWordPkgSized pkgSyncB1 (by decide) fun f hf => by
    have : f = fnSyncB1 := by simpa [pkgSyncB1] using hf
    subst this; exact fnSyncB1_u32

/-! ## 2. Channel Modules (`qAxilCdc`, `qAxi2Ahb`, `qBioChannel 0x124000#24`) -/

@[expose] def fnCdcWr : ModWordFn := flattenModQSeq [] qAxilCdcWr
@[expose] def fnCdcRd : ModWordFn := flattenModQSeq [] qAxilCdcRd
@[expose] def cdcCallees : List (Option Nat) :=
  bindCallee qAxilCdcWr.step 0 ++ bindCallee qAxilCdcRd.step 1
@[expose] def fnAxilCdc : ModWordFn := flattenModQSeq cdcCallees qAxilCdc
@[expose] def pkgAxilCdc : ModWordPkg := ⟨#[fnCdcWr, fnCdcRd, fnAxilCdc]⟩

private theorem fnCdcWr_u32 : modWordFnWordsU32 fnCdcWr = true := rfl
private theorem fnCdcRd_u32 : modWordFnWordsU32 fnCdcRd = true := rfl
private theorem fnAxilCdc_u32 : modWordFnWordsU32 fnAxilCdc = true := rfl

private theorem axilCdc_calleesOk :
    CalleesOk pkgAxilCdc 2 cdcCallees (qAxilCdc.step QType.interp QType.interpFn) := by
  have hs0 := flattenModQFnsOpt_sound pkgAxilCdc 0 [] qAxilCdcWr.step rfl qAxilCdcWr_wf.1 trivial
  have hs1 := flattenModQFnsOpt_sound pkgAxilCdc 1 [] qAxilCdcRd.step rfl qAxilCdcRd_wf.1 trivial
  dsimp only [cdcCallees, qAxilCdc, mkSeq, axilCdcStepFn]
  refine calleesOk_bindQFns qAxilCdcWr_wf.1 _ _ (by decide)
    ⟨fnCdcWr, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs0 ?_
  exact calleesOk_bindQFns_last qAxilCdcRd_wf.1 _ (by decide)
    ⟨fnCdcRd, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs1 trivial

def axilCdcCert : OssModWordCert pkgAxilCdc qAxilCdc where
  callees := cdcCallees
  hRoot := rfl
  hCallees := axilCdc_calleesOk
  hPkgParse := parseModWordPkg_encodeModWordPkgSized pkgAxilCdc (by decide) fun f hf => by
    change f ∈ [fnCdcWr, fnCdcRd, fnAxilCdc] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact fnCdcWr_u32
    · exact fnCdcRd_u32
    · exact fnAxilCdc_u32

@[expose] def fnPrgen32 : ModWordFn := flattenModQFnsOpt [] qPrgenFifo32Next.body
@[expose] def fnPrgen38 : ModWordFn := flattenModQFnsOpt [] qPrgenFifo38Next.body
@[expose] def fnA2aCmd  : ModWordFn := flattenModQFnsOpt [] qAxi2AhbCmdNext.body
@[expose] def fnA2aCtrl : ModWordFn := flattenModQFnsOpt [] qAxi2AhbCtrlNext.body
@[expose] def a2aWrCallees : List (Option Nat) := bindCallee qPrgenFifo32Next.body 0
@[expose] def fnA2aWr   : ModWordFn := flattenModQFnsOpt a2aWrCallees qAxi2AhbWrFifoNext.body
@[expose] def a2aRdCallees : List (Option Nat) := bindCallee qPrgenFifo38Next.body 1
@[expose] def fnA2aRd   : ModWordFn := flattenModQFnsOpt a2aRdCallees qAxi2AhbRdFifoNext.body
@[expose] def a2aCallees : List (Option Nat) :=
  bindCallee qAxi2AhbCmdNext.body 2 ++ bindCallee qAxi2AhbCtrlNext.body 3 ++
  bindCallee qAxi2AhbWrFifoNext.body 4 ++ bindCallee qAxi2AhbRdFifoNext.body 5
@[expose] def fnAxi2Ahb : ModWordFn := flattenModQSeq a2aCallees qAxi2Ahb
@[expose] def pkgAxi2Ahb : ModWordPkg :=
  ⟨#[fnPrgen32, fnPrgen38, fnA2aCmd, fnA2aCtrl, fnA2aWr, fnA2aRd, fnAxi2Ahb]⟩

private theorem fnPrgen32_u32 : modWordFnWordsU32 fnPrgen32 = true := rfl
private theorem fnPrgen38_u32 : modWordFnWordsU32 fnPrgen38 = true := rfl
private theorem fnA2aCmd_u32  : modWordFnWordsU32 fnA2aCmd = true := rfl
private theorem fnA2aCtrl_u32 : modWordFnWordsU32 fnA2aCtrl = true := rfl
private theorem fnA2aWr_u32   : modWordFnWordsU32 fnA2aWr = true := rfl
private theorem fnA2aRd_u32   : modWordFnWordsU32 fnA2aRd = true := rfl
private theorem fnAxi2Ahb_u32 : modWordFnWordsU32 fnAxi2Ahb = true := rfl

private theorem axi2Ahb_calleesOk :
    CalleesOk pkgAxi2Ahb 6 a2aCallees (qAxi2Ahb.step QType.interp QType.interpFn) := by
  have hs0 := flattenModQFnsOpt_sound pkgAxi2Ahb 0 [] qPrgenFifo32Next.body rfl
    qPrgenFifo32Next_wf trivial
  have hs1 := flattenModQFnsOpt_sound pkgAxi2Ahb 1 [] qPrgenFifo38Next.body rfl
    qPrgenFifo38Next_wf trivial
  have hs2 := flattenModQFnsOpt_sound pkgAxi2Ahb 2 [] qAxi2AhbCmdNext.body rfl
    qAxi2AhbCmdNext_wf trivial
  have hs3 := flattenModQFnsOpt_sound pkgAxi2Ahb 3 [] qAxi2AhbCtrlNext.body rfl
    qAxi2AhbCtrlNext_wf trivial
  have hCal4 : CalleesOk pkgAxi2Ahb 4 a2aWrCallees
      (qAxi2AhbWrFifoNext.body QType.interp QType.interpFn) := by
    dsimp only [a2aWrCallees, qAxi2AhbWrFifoNext, mkComb]
    exact calleesOk_bindQFns_last qPrgenFifo32Next_wf _ (by decide)
      ⟨fnPrgen32, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs0 trivial
  have hs4 := flattenModQFnsOpt_sound pkgAxi2Ahb 4 a2aWrCallees qAxi2AhbWrFifoNext.body rfl
    qAxi2AhbWrFifoNext_wf hCal4
  have hCal5 : CalleesOk pkgAxi2Ahb 5 a2aRdCallees
      (qAxi2AhbRdFifoNext.body QType.interp QType.interpFn) := by
    dsimp only [a2aRdCallees, qAxi2AhbRdFifoNext, mkComb]
    exact calleesOk_bindQFns_last qPrgenFifo38Next_wf _ (by decide)
      ⟨fnPrgen38, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs1 trivial
  have hs5 := flattenModQFnsOpt_sound pkgAxi2Ahb 5 a2aRdCallees qAxi2AhbRdFifoNext.body rfl
    qAxi2AhbRdFifoNext_wf hCal5
  dsimp only [a2aCallees, qAxi2Ahb, mkSeq, axi2AhbStepFn]
  refine calleesOk_bindQFns qAxi2AhbCmdNext_wf _ _ (by decide)
    ⟨fnA2aCmd, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs2 ?_
  refine calleesOk_bindQFns qAxi2AhbCtrlNext_wf _ _ (by decide)
    ⟨fnA2aCtrl, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs3 ?_
  refine calleesOk_bindQFns qAxi2AhbWrFifoNext_wf _ _ (by decide)
    ⟨fnA2aWr, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs4 ?_
  exact calleesOk_bindQFns_last qAxi2AhbRdFifoNext_wf _ (by decide)
    ⟨fnA2aRd, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs5 trivial

def axi2AhbCert : OssModWordCert pkgAxi2Ahb qAxi2Ahb where
  callees := a2aCallees
  hRoot := rfl
  hCallees := axi2Ahb_calleesOk
  hPkgParse := parseModWordPkg_encodeModWordPkgSized pkgAxi2Ahb (by decide) fun f hf => by
    change f ∈ [fnPrgen32, fnPrgen38, fnA2aCmd, fnA2aCtrl, fnA2aWr, fnA2aRd, fnAxi2Ahb] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fnPrgen32_u32
    · exact fnPrgen38_u32
    · exact fnA2aCmd_u32
    · exact fnA2aCtrl_u32
    · exact fnA2aWr_u32
    · exact fnA2aRd_u32
    · exact fnAxi2Ahb_u32

@[expose] def fnCdcOut : ModWordFn := flattenModQFnsOpt [] qAxilCdcOut.body
@[expose] def fnA2aOut : ModWordFn := flattenModQFnsOpt [] qAxi2AhbOut.body
@[expose] def fnAhb2ApbSfr : ModWordFn := flattenModQSeq [] (qAhb2Apb 0x124000#24)
@[expose] def bioChanCdcCallees : List (Option Nat) :=
  bindCallee qAxilCdcWr.step 7 ++ bindCallee qAxilCdcRd.step 8
@[expose] def fnBioChanCdc : ModWordFn := flattenModQSeq bioChanCdcCallees qAxilCdc
@[expose] def bioChanCallees : List (Option Nat) :=
  bindCallee qAxilCdcOut.body 10 ++ bindCallee qAxi2AhbOut.body 11 ++
  bindCallee qAxilCdc.step 9 ++ bindCallee qAxi2Ahb.step 6 ++
  bindCallee (qAhb2Apb 0x124000#24).step 12
@[expose] def fnBioChan : ModWordFn := flattenModQSeq bioChanCallees (qBioChannel 0x124000#24)
@[expose] def pkgBioChan : ModWordPkg :=
  ⟨#[fnPrgen32, fnPrgen38, fnA2aCmd, fnA2aCtrl, fnA2aWr, fnA2aRd, fnAxi2Ahb,
     fnCdcWr, fnCdcRd, fnBioChanCdc, fnCdcOut, fnA2aOut, fnAhb2ApbSfr, fnBioChan]⟩

private theorem fnCdcOut_u32     : modWordFnWordsU32 fnCdcOut = true := rfl
private theorem fnA2aOut_u32     : modWordFnWordsU32 fnA2aOut = true := rfl
private theorem fnAhb2ApbSfr_u32 : modWordFnWordsU32 fnAhb2ApbSfr = true := rfl
private theorem fnBioChanCdc_u32 : modWordFnWordsU32 fnBioChanCdc = true := rfl
private theorem fnBioChan_u32    : modWordFnWordsU32 fnBioChan = true := rfl

private theorem bioChan_calleesOk :
    CalleesOk pkgBioChan 13 bioChanCallees
      ((qBioChannel 0x124000#24).step QType.interp QType.interpFn) := by
  have hs0 := flattenModQFnsOpt_sound pkgBioChan 0 [] qPrgenFifo32Next.body rfl
    qPrgenFifo32Next_wf trivial
  have hs1 := flattenModQFnsOpt_sound pkgBioChan 1 [] qPrgenFifo38Next.body rfl
    qPrgenFifo38Next_wf trivial
  have hs2 := flattenModQFnsOpt_sound pkgBioChan 2 [] qAxi2AhbCmdNext.body rfl
    qAxi2AhbCmdNext_wf trivial
  have hs3 := flattenModQFnsOpt_sound pkgBioChan 3 [] qAxi2AhbCtrlNext.body rfl
    qAxi2AhbCtrlNext_wf trivial
  have hCal4 : CalleesOk pkgBioChan 4 a2aWrCallees
      (qAxi2AhbWrFifoNext.body QType.interp QType.interpFn) := by
    dsimp only [a2aWrCallees, qAxi2AhbWrFifoNext, mkComb]
    exact calleesOk_bindQFns_last qPrgenFifo32Next_wf _ (by decide)
      ⟨fnPrgen32, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs0 trivial
  have hs4 := flattenModQFnsOpt_sound pkgBioChan 4 a2aWrCallees qAxi2AhbWrFifoNext.body rfl
    qAxi2AhbWrFifoNext_wf hCal4
  have hCal5 : CalleesOk pkgBioChan 5 a2aRdCallees
      (qAxi2AhbRdFifoNext.body QType.interp QType.interpFn) := by
    dsimp only [a2aRdCallees, qAxi2AhbRdFifoNext, mkComb]
    exact calleesOk_bindQFns_last qPrgenFifo38Next_wf _ (by decide)
      ⟨fnPrgen38, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs1 trivial
  have hs5 := flattenModQFnsOpt_sound pkgBioChan 5 a2aRdCallees qAxi2AhbRdFifoNext.body rfl
    qAxi2AhbRdFifoNext_wf hCal5
  have hCal6 : CalleesOk pkgBioChan 6 a2aCallees
      (qAxi2Ahb.step QType.interp QType.interpFn) := by
    dsimp only [a2aCallees, qAxi2Ahb, mkSeq, axi2AhbStepFn]
    refine calleesOk_bindQFns qAxi2AhbCmdNext_wf _ _ (by decide)
      ⟨fnA2aCmd, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs2 ?_
    refine calleesOk_bindQFns qAxi2AhbCtrlNext_wf _ _ (by decide)
      ⟨fnA2aCtrl, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs3 ?_
    refine calleesOk_bindQFns qAxi2AhbWrFifoNext_wf _ _ (by decide)
      ⟨fnA2aWr, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs4 ?_
    exact calleesOk_bindQFns_last qAxi2AhbRdFifoNext_wf _ (by decide)
      ⟨fnA2aRd, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs5 trivial
  have hs6 := flattenModQFnsOpt_sound pkgBioChan 6 a2aCallees qAxi2Ahb.step rfl
    qAxi2Ahb_wf.1 hCal6
  have hs7 := flattenModQFnsOpt_sound pkgBioChan 7 [] qAxilCdcWr.step rfl qAxilCdcWr_wf.1 trivial
  have hs8 := flattenModQFnsOpt_sound pkgBioChan 8 [] qAxilCdcRd.step rfl qAxilCdcRd_wf.1 trivial
  have hCal9 : CalleesOk pkgBioChan 9 bioChanCdcCallees
      (qAxilCdc.step QType.interp QType.interpFn) := by
    dsimp only [bioChanCdcCallees, qAxilCdc, mkSeq, axilCdcStepFn]
    refine calleesOk_bindQFns qAxilCdcWr_wf.1 _ _ (by decide)
      ⟨fnCdcWr, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs7 ?_
    exact calleesOk_bindQFns_last qAxilCdcRd_wf.1 _ (by decide)
      ⟨fnCdcRd, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs8 trivial
  have hs9 := flattenModQFnsOpt_sound pkgBioChan 9 bioChanCdcCallees qAxilCdc.step rfl
    qAxilCdc_wf.1 hCal9
  have hs10 := flattenModQFnsOpt_sound pkgBioChan 10 [] qAxilCdcOut.body rfl qAxilCdcOut_wf trivial
  have hs11 := flattenModQFnsOpt_sound pkgBioChan 11 [] qAxi2AhbOut.body rfl qAxi2AhbOut_wf trivial
  have hs12 := flattenModQFnsOpt_sound pkgBioChan 12 [] (qAhb2Apb 0x124000#24).step rfl
    (qAhb2Apb_wf 0x124000#24).1 trivial
  dsimp only [bioChanCallees, qBioChannel, mkSeq, bioChanStepFn]
  refine calleesOk_bindQFns qAxilCdcOut_wf _ _ (by decide)
    ⟨fnCdcOut, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs10 ?_
  refine calleesOk_bindQFns qAxi2AhbOut_wf _ _ (by decide)
    ⟨fnA2aOut, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs11 ?_
  refine calleesOk_bindQFns qAxilCdc_wf.1 _ _ (by decide)
    ⟨fnBioChanCdc, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs9 ?_
  refine calleesOk_bindQFns qAxi2Ahb_wf.1 _ _ (by decide)
    ⟨fnAxi2Ahb, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs6 ?_
  exact calleesOk_bindQFns_last (qAhb2Apb_wf 0x124000#24).1 _ (by decide)
    ⟨fnAhb2ApbSfr, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs12 trivial

def bioChanCert : OssModWordCert pkgBioChan (qBioChannel 0x124000#24) where
  callees := bioChanCallees
  hRoot := rfl
  hCallees := bioChan_calleesOk
  hPkgParse := parseModWordPkg_encodeModWordPkgSized pkgBioChan (by decide) fun f hf => by
    change f ∈ [fnPrgen32, fnPrgen38, fnA2aCmd, fnA2aCtrl, fnA2aWr, fnA2aRd, fnAxi2Ahb,
      fnCdcWr, fnCdcRd, fnBioChanCdc, fnCdcOut, fnA2aOut, fnAhb2ApbSfr, fnBioChan] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fnPrgen32_u32
    · exact fnPrgen38_u32
    · exact fnA2aCmd_u32
    · exact fnA2aCtrl_u32
    · exact fnA2aWr_u32
    · exact fnA2aRd_u32
    · exact fnAxi2Ahb_u32
    · exact fnCdcWr_u32
    · exact fnCdcRd_u32
    · exact fnBioChanCdc_u32
    · exact fnCdcOut_u32
    · exact fnA2aOut_u32
    · exact fnAhb2ApbSfr_u32
    · exact fnBioChan_u32

/-! ## 3. Inductive Preservation of Projected Netlist Invariants (`<= std3`) -/

/-- Exact 8-bit `clkmode` merge invariant capturing Yosys `0.65` `opt_merge` of
`axil_cdc_wr_inst.{m,s}_clkmode_{0,1}` with `axil_cdc_rd_inst.{m,s}_clkmode_{0,1}`. -/
@[expose] def AxilCdcClkModeInv (st : AxilCdcState) : Prop :=
  st.wr.sDom.m_clkmode_0 = st.rd.sDom.m_clkmode_0 ∧
  st.wr.sDom.m_clkmode_1 = st.rd.sDom.m_clkmode_1 ∧
  st.wr.mDom.s_clkmode_0 = st.rd.mDom.s_clkmode_0 ∧
  st.wr.mDom.s_clkmode_1 = st.rd.mDom.s_clkmode_1

private theorem axilCdcClkModeInv_step (st : AxilCdcState) (i : AxilCdcIn)
    (hInv : AxilCdcClkModeInv st) : AxilCdcClkModeInv (stepCdc st i).1 := by
  rw [stepCdc_split]
  rcases hInv with ⟨h1, h2, h3, h4⟩
  simp only [stepCdcWr_spec, stepCdcRd_spec, cdcWrInOf, cdcRdInOf, wrSNext, wrMNext,
    rdSNext, rdMNext, AxilCdcClkModeInv, h1, h2, h3, h4, and_self]

theorem axilCdcClkModeInv_preserved (q : AxilCdcState.qtype.interp) (inp : AxilCdcIn.qtype.interp)
    (hInv : AxilCdcClkModeInv (AxilCdcState.ofQ q)) :
    AxilCdcClkModeInv (AxilCdcState.ofQ (qAxilCdc.stepFn q inp).1) := by
  have hEq : AxilCdcState.ofQ (qAxilCdc.stepFn q inp).1 =
      (stepCdc (AxilCdcState.ofQ q) (AxilCdcIn.ofQ inp)).1 := by
    simp only [stepCdc, AxilCdcState.toQ_ofQ, AxilCdcIn.toQ_ofQ]
  rw [hEq]
  exact axilCdcClkModeInv_step _ _ hInv

private theorem bioChanDeadBitsInv_step (base : BitVec 24) (st : BioChanState) (i : BioChanIn)
    (hInv : BioChanDeadBitsInv st) : BioChanDeadBitsInv (stepBioChannel base st i).1 := by
  rw [stepBioChannel_split]
  rcases hInv with ⟨hCw, hCr, hAwpS, hAwpM, hArpS, hArpM, hBrS, hBrM, hRrS, hRrM,
    hCid, hClen, hCsz1, hAddrErr, hHbr, hHsz1, hBid, hPstrb2⟩
  have hCw' : CdcWr.ClkModeSettled 0#2 (stepCdc st.cdc (bioChanCdcIn st i)).1.wr := by
    rcases hCw with ⟨hw1, hw2, hw3, hw4⟩
    rw [stepCdc_split]
    simp only [stepCdcWr_spec, cdcWrInOf, bioChanCdcIn, wrSNext, wrMNext, CdcWr.ClkModeSettled,
      hw1, hw2, hw3, hw4, ite_self, and_self]
  have hCr' : CdcRd.ClkModeSettled 0#2 (stepCdc st.cdc (bioChanCdcIn st i)).1.rd := by
    rcases hCr with ⟨hr1, hr2, hr3, hr4⟩
    rw [stepCdc_split]
    simp only [stepCdcRd_spec, cdcRdInOf, bioChanCdcIn, rdSNext, rdMNext, CdcRd.ClkModeSettled,
      hr1, hr2, hr3, hr4, ite_self, and_self]
  have hCdcBits :
      (stepCdc st.cdc (bioChanCdcIn st i)).1.wr.sDom.s_axil_awprot_reg = 0#3 ∧
      (stepCdc st.cdc (bioChanCdcIn st i)).1.wr.mDom.m_axil_awprot_reg = 0#3 ∧
      (stepCdc st.cdc (bioChanCdcIn st i)).1.rd.sDom.s_axil_arprot_reg = 0#3 ∧
      (stepCdc st.cdc (bioChanCdcIn st i)).1.rd.mDom.m_axil_arprot_reg = 0#3 ∧
      (stepCdc st.cdc (bioChanCdcIn st i)).1.wr.sDom.s_axil_bresp_reg.extractLsb' 0 1 = 0#1 ∧
      (stepCdc st.cdc (bioChanCdcIn st i)).1.wr.mDom.m_axil_bresp_reg.extractLsb' 0 1 = 0#1 ∧
      (stepCdc st.cdc (bioChanCdcIn st i)).1.rd.sDom.s_axil_rresp_reg.extractLsb' 0 1 = 0#1 ∧
      (stepCdc st.cdc (bioChanCdcIn st i)).1.rd.mDom.m_axil_rresp_reg.extractLsb' 0 1 = 0#1 := by
    rw [stepCdc_split]
    simp only [stepCdcWr_spec, stepCdcRd_spec, cdcWrInOf, cdcRdInOf, bioChanCdcIn,
      wrSNext, wrMNext, rdSNext, rdMNext, hAwpS, hAwpM, hArpS, hArpM, ite_self]
    refine ⟨trivial, trivial, trivial, trivial, ?_, ?_, ?_, ?_⟩
    · split
      · decide
      · split
        · split
          · exact hBrM
          · exact hBrS
        · exact hBrS
    · split
      · decide
      · split
        · split
          · simp only [axi2AhbOutSpec]
            exact (show ∀ x : BitVec 1, (x ++ 0#1).extractLsb' 0 1 = 0#1 by decide) _
          · exact hBrM
        · exact hBrM
    · split
      · decide
      · split
        · split
          · exact hRrM
          · exact hRrS
        · exact hRrS
    · split
      · decide
      · split
        · split
          · simp only [axi2AhbOutSpec]
            exact (show ∀ x : BitVec 1, (x ++ 0#1).extractLsb' 0 1 = 0#1 by decide) _
          · exact hRrM
        · exact hRrM
  have hA2aBits :
      let a' := (if (i.ticks.tick_p_clk == 1#1 || i.p_rst == 1#1) = true then
        (stepAxi2Ahb st.a2a (bioChanA2aIn st i)).1 else st.a2a)
      a'.cmd.cmdId = 0#4 ∧ a'.cmd.cmdLen = 0#4 ∧
      a'.cmd.cmdSize.extractLsb' 1 1 = 0#1 ∧
      a'.cmd.cmdAddr.extractLsb' 0 1 = a'.cmd.cmdErr ∧
      a'.ctrl.hburst = 0#3 ∧ a'.ctrl.hsize.extractLsb' 1 1 = 0#1 ∧
      a'.wr.bid = 0#4 := by
    dsimp only
    split
    · rw [stepAxi2Ahb_eq_spec]
      simp only [axi2AhbSpecStep, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
        bioChanA2aIn, hCid, hClen, hHbr, hBid, ite_self]
      have hIte1 : ∀ (c : Bool) (a b : BitVec 2),
          a.extractLsb' 1 1 = 0#1 → b.extractLsb' 1 1 = 0#1 →
          (if c = true then a else b).extractLsb' 1 1 = 0#1 :=
        fun c a b ha hb => by cases c <;> assumption
      have hIteEq : ∀ (c : Bool) (a1 b1 : BitVec 32) (a2 b2 : BitVec 1),
          a1.extractLsb' 0 1 = a2 → b1.extractLsb' 0 1 = b2 →
          (if c = true then a1 else b1).extractLsb' 0 1 = (if c = true then a2 else b2) :=
        fun c _ _ _ _ ha hb => by cases c <;> assumption
      have hAl : ∀ (addr : BitVec 32),
          addr.extractLsb' 0 1 =
            BitVec.ofBool (((0#4 != 0#4) && (0#4 != 3#4) && (0#4 != 7#4) && (0#4 != 15#4)) ||
              (((1#2 == 1#2) && (addr.extractLsb' 0 1 != 0#1)) ||
               ((1#2 == 2#2) && (addr.extractLsb' 0 2 != 0#2)) ||
               ((1#2 == 3#2) && (addr.extractLsb' 0 3 != 0#3)))) := by
        intro addr
        rcases BitVec.eq_zero_or_eq_one (addr.extractLsb' 0 1) with h | h <;> simp [h]
      refine ⟨trivial, trivial, ?_, ?_, ?_, ?_, trivial⟩
      · exact hIte1 _ _ _ (by decide) (hIte1 _ _ _ (by decide) (hIte1 _ _ _ (by decide) hCsz1))
      · exact hIteEq _ _ _ _ _ (by decide)
          (hIteEq _ _ _ _ _ (hAl _) (hIteEq _ _ _ _ _ (by decide) hAddrErr))
      · simp only [show (0#4 == 3#4) = false from rfl, show (0#4 == 7#4) = false from rfl,
          show (0#4 == 15#4) = false from rfl, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          ite_self]
      · exact hIte1 _ _ _ (by decide) (hIte1 _ _ _ hCsz1 hHsz1)
    · exact ⟨hCid, hClen, hCsz1, hAddrErr, hHbr, hHsz1, hBid⟩
  have hApbBits :
      let p' := (if (i.ticks.tick_p_clk == 1#1) = true then
        (stepAhb2Apb base st.apb (bioChanApbIn st i)).1 else st.apb)
      p'.pstrbLo.extractLsb' 2 1 = 0#1 := by
    dsimp only
    split
    · rw [stepAhb2Apb_eq_spec]
      unfold ahb2ApbSpecStep
      dsimp only
      have hFin : ∀ x : BitVec 2, x.extractLsb' 1 1 = 0#1 →
          (ahb2ApbStrbLo (BitVec.zeroExtend 3 x)).extractLsb' 2 1 = 0#1 := by decide
      have hIte3 : ∀ (c : Bool) (a b : BitVec 3),
          a.extractLsb' 2 1 = 0#1 → b.extractLsb' 2 1 = 0#1 →
          (if c = true then a else b).extractLsb' 2 1 = 0#1 :=
        fun c a b ha hb => by cases c <;> assumption
      by_cases hR : ((bioChanApbIn st i).rst == 1#1) = true
      · simp only [hR, ↓reduceIte, ahb2ApbResetState]; decide
      · simp only [hR, Bool.false_eq_true, ↓reduceIte]
        exact hIte3 _ _ _ (hIte3 _ _ _ (hFin st.a2a.ctrl.hsize hHsz1) (by decide)) hPstrb2
    · exact hPstrb2
  exact ⟨hCw', hCr', hCdcBits.1, hCdcBits.2.1, hCdcBits.2.2.1, hCdcBits.2.2.2.1,
    hCdcBits.2.2.2.2.1, hCdcBits.2.2.2.2.2.1, hCdcBits.2.2.2.2.2.2.1, hCdcBits.2.2.2.2.2.2.2,
    hA2aBits.1, hA2aBits.2.1, hA2aBits.2.2.1, hA2aBits.2.2.2.1, hA2aBits.2.2.2.2.1,
    hA2aBits.2.2.2.2.2.1, hA2aBits.2.2.2.2.2.2, hApbBits⟩

theorem bioChanDeadBitsInv_preserved (base : BitVec 24)
    (q : BioChanState.qtype.interp) (inp : BioChanIn.qtype.interp)
    (hInv : BioChanDeadBitsInv (BioChanState.ofQ q)) :
    BioChanDeadBitsInv (BioChanState.ofQ ((qBioChannel base).stepFn q inp).1) := by
  have hEq : BioChanState.ofQ ((qBioChannel base).stepFn q inp).1 =
      (stepBioChannel base (BioChanState.ofQ q) (BioChanIn.ofQ inp)).1 := by
    simp only [stepBioChannel, BioChanState.toQ_ofQ, BioChanIn.toQ_ofQ]
  rw [hEq]
  exact bioChanDeadBitsInv_step base _ _ hInv

#assert_std3 ossAhbToApbCert
#assert_std3 ossAhbToApbBioMuxCert
#assert_std3 ossAhbToAhbSyncB0Cert
#assert_std3 ossAhbToAhbSyncB1Cert
#assert_std3 axilCdcCert
#assert_std3 axi2AhbCert
#assert_std3 bioChanCert
#assert_std3 axilCdcClkModeInv_preserved
#assert_std3 bioChanDeadBitsInv_preserved

end

end Bao1xOssBusNetlist.OssBusWordPkgs
