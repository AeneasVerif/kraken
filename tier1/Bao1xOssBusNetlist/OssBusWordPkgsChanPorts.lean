/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Bao1xOssBusNetlist.OssBusWordPkgsChan
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.AmbaBus
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Kernel-Checked Modular `W2AG` v1 Packages for All 9 BIO Channel Ports (`OssBusWordPkgsChanPorts`)

Pure `<= std3` (`0` host images, `0` `MetaM`, `0` `sorry`, `0` warnings) modular `ModWordPkg`
certificates for the remaining 8 per-port Path 1 BIO channels (`imem 0..3` at `0x125000..0x128000`,
`fifo 0..3` at `0x129000..0x12C000`), reusing the 12 shared `axil_cdc` + `axi2ahb` functions from
`OssBusWordPkgsChan`, plus `bioChanPortCert (port : BioPort)` covering all 9 ports uniformly.
-/

set_option autoImplicit false

namespace Bao1xOssBusNetlist.OssBusWordPkgs

open LeanQbe.T.Native
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcWr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcRd
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Ahb2Apb
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Axi2Ahb
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.BioChannel
open QuartzWordCerts

public section

private theorem fnPrgen32_u32P    : modWordFnWordsU32 fnPrgen32 = true := by decide +kernel
private theorem fnPrgen38_u32P    : modWordFnWordsU32 fnPrgen38 = true := by decide +kernel
private theorem fnA2aCmd_u32P     : modWordFnWordsU32 fnA2aCmd = true := by decide +kernel
private theorem fnA2aCtrl_u32P    : modWordFnWordsU32 fnA2aCtrl = true := by decide +kernel
private theorem fnA2aWr_u32P      : modWordFnWordsU32 fnA2aWr = true := by decide +kernel
private theorem fnA2aRd_u32P      : modWordFnWordsU32 fnA2aRd = true := by decide +kernel
private theorem fnAxi2Ahb_u32P    : modWordFnWordsU32 fnAxi2Ahb = true := by decide +kernel
private theorem fnCdcWr_u32P      : modWordFnWordsU32 fnCdcWr = true := by decide +kernel
private theorem fnCdcRd_u32P      : modWordFnWordsU32 fnCdcRd = true := by decide +kernel
private theorem fnBioChanCdc_u32P : modWordFnWordsU32 fnBioChanCdc = true := by decide +kernel
private theorem fnCdcOut_u32P     : modWordFnWordsU32 fnCdcOut = true := by decide +kernel
private theorem fnA2aOut_u32P     : modWordFnWordsU32 fnA2aOut = true := by decide +kernel

private theorem mkBioChanPortCalleesOk (base : BitVec 24)
    (fnApb fnTop : ModWordFn)
    (hApb : fnApb = flattenModQSeq [] (qAhb2Apb base))
    (cal : List (Option Nat))
    (hCal : cal =
      bindCallee qAxilCdcOut.body 10 ++ bindCallee qAxi2AhbOut.body 11 ++
      bindCallee qAxilCdc.step 9 ++ bindCallee qAxi2Ahb.step 6 ++
      bindCallee (qAhb2Apb base).step 12) :
    let pkg : ModWordPkg :=
      ⟨#[fnPrgen32, fnPrgen38, fnA2aCmd, fnA2aCtrl, fnA2aWr, fnA2aRd, fnAxi2Ahb,
         fnCdcWr, fnCdcRd, fnBioChanCdc, fnCdcOut, fnA2aOut, fnApb, fnTop]⟩
    CalleesOk pkg 13 cal ((qBioChannel base).step QType.interp QType.interpFn) := by
  intro pkg
  subst hApb hCal
  have hs0 := flattenModQFnsOpt_sound pkg 0 [] qPrgenFifo32Next.body rfl
    qPrgenFifo32Next_wf trivial
  have hs1 := flattenModQFnsOpt_sound pkg 1 [] qPrgenFifo38Next.body rfl
    qPrgenFifo38Next_wf trivial
  have hs2 := flattenModQFnsOpt_sound pkg 2 [] qAxi2AhbCmdNext.body rfl
    qAxi2AhbCmdNext_wf trivial
  have hs3 := flattenModQFnsOpt_sound pkg 3 [] qAxi2AhbCtrlNext.body rfl
    qAxi2AhbCtrlNext_wf trivial
  have hCal4 : CalleesOk pkg 4 a2aWrCallees
      (qAxi2AhbWrFifoNext.body QType.interp QType.interpFn) := by
    dsimp only [a2aWrCallees, qAxi2AhbWrFifoNext, mkComb]
    exact calleesOk_bindQFns_last qPrgenFifo32Next_wf _ (by decide)
      ⟨fnPrgen32, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs0 trivial
  have hs4 := flattenModQFnsOpt_sound pkg 4 a2aWrCallees qAxi2AhbWrFifoNext.body rfl
    qAxi2AhbWrFifoNext_wf hCal4
  have hCal5 : CalleesOk pkg 5 a2aRdCallees
      (qAxi2AhbRdFifoNext.body QType.interp QType.interpFn) := by
    dsimp only [a2aRdCallees, qAxi2AhbRdFifoNext, mkComb]
    exact calleesOk_bindQFns_last qPrgenFifo38Next_wf _ (by decide)
      ⟨fnPrgen38, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs1 trivial
  have hs5 := flattenModQFnsOpt_sound pkg 5 a2aRdCallees qAxi2AhbRdFifoNext.body rfl
    qAxi2AhbRdFifoNext_wf hCal5
  have hCal6 : CalleesOk pkg 6 a2aCallees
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
  have hs6 := flattenModQFnsOpt_sound pkg 6 a2aCallees qAxi2Ahb.step rfl
    qAxi2Ahb_wf.1 hCal6
  have hs7 := flattenModQFnsOpt_sound pkg 7 [] qAxilCdcWr.step rfl qAxilCdcWr_wf.1 trivial
  have hs8 := flattenModQFnsOpt_sound pkg 8 [] qAxilCdcRd.step rfl qAxilCdcRd_wf.1 trivial
  have hCal9 : CalleesOk pkg 9 bioChanCdcCallees
      (qAxilCdc.step QType.interp QType.interpFn) := by
    dsimp only [bioChanCdcCallees, qAxilCdc, mkSeq, axilCdcStepFn]
    refine calleesOk_bindQFns qAxilCdcWr_wf.1 _ _ (by decide)
      ⟨fnCdcWr, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs7 ?_
    exact calleesOk_bindQFns_last qAxilCdcRd_wf.1 _ (by decide)
      ⟨fnCdcRd, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs8 trivial
  have hs9 := flattenModQFnsOpt_sound pkg 9 bioChanCdcCallees qAxilCdc.step rfl
    qAxilCdc_wf.1 hCal9
  have hs10 := flattenModQFnsOpt_sound pkg 10 [] qAxilCdcOut.body rfl qAxilCdcOut_wf trivial
  have hs11 := flattenModQFnsOpt_sound pkg 11 [] qAxi2AhbOut.body rfl qAxi2AhbOut_wf trivial
  have hs12 := flattenModQFnsOpt_sound pkg 12 [] (qAhb2Apb base).step rfl
    (qAhb2Apb_wf base).1 trivial
  dsimp only [qBioChannel, mkSeq, bioChanStepFn]
  refine calleesOk_bindQFns qAxilCdcOut_wf _ _ (by decide)
    ⟨fnCdcOut, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs10 ?_
  refine calleesOk_bindQFns qAxi2AhbOut_wf _ _ (by decide)
    ⟨fnA2aOut, rfl, flattenModQFnsOpt_inW _ _, flattenModQFnsOpt_outW _ _⟩ hs11 ?_
  refine calleesOk_bindQFns qAxilCdc_wf.1 _ _ (by decide)
    ⟨fnBioChanCdc, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs9 ?_
  refine calleesOk_bindQFns qAxi2Ahb_wf.1 _ _ (by decide)
    ⟨fnAxi2Ahb, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs6 ?_
  exact calleesOk_bindQFns_last (qAhb2Apb_wf base).1 _ (by decide)
    ⟨flattenModQSeq [] (qAhb2Apb base), rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩
    hs12 trivial

private theorem mkBioChanPortParse (fnApb fnTop : ModWordFn)
    (h12 : modWordFnWordsU32 fnApb = true) (h13 : modWordFnWordsU32 fnTop = true) :
    let pkg : ModWordPkg :=
      ⟨#[fnPrgen32, fnPrgen38, fnA2aCmd, fnA2aCtrl, fnA2aWr, fnA2aRd, fnAxi2Ahb,
         fnCdcWr, fnCdcRd, fnBioChanCdc, fnCdcOut, fnA2aOut, fnApb, fnTop]⟩
    parseModWordPkg (encodeModWordPkgSized pkg).toList = some pkg := by
  intro pkg
  refine parseModWordPkg_encodeModWordPkgSized pkg (by change 14 < 2 ^ 32; decide)
    (List.forall_mem_cons.mpr ⟨fnPrgen32_u32P,
     List.forall_mem_cons.mpr ⟨fnPrgen38_u32P,
     List.forall_mem_cons.mpr ⟨fnA2aCmd_u32P,
     List.forall_mem_cons.mpr ⟨fnA2aCtrl_u32P,
     List.forall_mem_cons.mpr ⟨fnA2aWr_u32P,
     List.forall_mem_cons.mpr ⟨fnA2aRd_u32P,
     List.forall_mem_cons.mpr ⟨fnAxi2Ahb_u32P,
     List.forall_mem_cons.mpr ⟨fnCdcWr_u32P,
     List.forall_mem_cons.mpr ⟨fnCdcRd_u32P,
     List.forall_mem_cons.mpr ⟨fnBioChanCdc_u32P,
     List.forall_mem_cons.mpr ⟨fnCdcOut_u32P,
     List.forall_mem_cons.mpr ⟨fnA2aOut_u32P,
     List.forall_mem_cons.mpr ⟨h12,
     List.forall_mem_cons.mpr ⟨h13,
       List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)

/-! ## 1. Four IMEM Port Packages (`imem0..3`: `0x125000..0x128000`) -/

@[expose] def fnAhb2ApbImem0 : ModWordFn := flattenModQSeq [] (qAhb2Apb 0x125000#24)
@[expose] def bioChanCalleesImem0 : List (Option Nat) :=
  bindCallee qAxilCdcOut.body 10 ++ bindCallee qAxi2AhbOut.body 11 ++
  bindCallee qAxilCdc.step 9 ++ bindCallee qAxi2Ahb.step 6 ++
  bindCallee (qAhb2Apb 0x125000#24).step 12
@[expose] def fnBioChanImem0 : ModWordFn :=
  flattenModQSeq bioChanCalleesImem0 (qBioChannel 0x125000#24)
@[expose] def pkgBioChanImem0 : ModWordPkg :=
  ⟨#[fnPrgen32, fnPrgen38, fnA2aCmd, fnA2aCtrl, fnA2aWr, fnA2aRd, fnAxi2Ahb,
     fnCdcWr, fnCdcRd, fnBioChanCdc, fnCdcOut, fnA2aOut, fnAhb2ApbImem0, fnBioChanImem0]⟩

def bioChanImem0Cert : OssModWordCert pkgBioChanImem0 (qBioChannel 0x125000#24) where
  callees := bioChanCalleesImem0
  hRoot := rfl
  hCallees := mkBioChanPortCalleesOk 0x125000#24 fnAhb2ApbImem0 fnBioChanImem0 rfl
    bioChanCalleesImem0 rfl
  hPkgParse := mkBioChanPortParse fnAhb2ApbImem0 fnBioChanImem0
    (by decide +kernel) (by decide +kernel)

@[expose] def fnAhb2ApbImem1 : ModWordFn := flattenModQSeq [] (qAhb2Apb 0x126000#24)
@[expose] def bioChanCalleesImem1 : List (Option Nat) :=
  bindCallee qAxilCdcOut.body 10 ++ bindCallee qAxi2AhbOut.body 11 ++
  bindCallee qAxilCdc.step 9 ++ bindCallee qAxi2Ahb.step 6 ++
  bindCallee (qAhb2Apb 0x126000#24).step 12
@[expose] def fnBioChanImem1 : ModWordFn :=
  flattenModQSeq bioChanCalleesImem1 (qBioChannel 0x126000#24)
@[expose] def pkgBioChanImem1 : ModWordPkg :=
  ⟨#[fnPrgen32, fnPrgen38, fnA2aCmd, fnA2aCtrl, fnA2aWr, fnA2aRd, fnAxi2Ahb,
     fnCdcWr, fnCdcRd, fnBioChanCdc, fnCdcOut, fnA2aOut, fnAhb2ApbImem1, fnBioChanImem1]⟩

def bioChanImem1Cert : OssModWordCert pkgBioChanImem1 (qBioChannel 0x126000#24) where
  callees := bioChanCalleesImem1
  hRoot := rfl
  hCallees := mkBioChanPortCalleesOk 0x126000#24 fnAhb2ApbImem1 fnBioChanImem1 rfl
    bioChanCalleesImem1 rfl
  hPkgParse := mkBioChanPortParse fnAhb2ApbImem1 fnBioChanImem1
    (by decide +kernel) (by decide +kernel)

@[expose] def fnAhb2ApbImem2 : ModWordFn := flattenModQSeq [] (qAhb2Apb 0x127000#24)
@[expose] def bioChanCalleesImem2 : List (Option Nat) :=
  bindCallee qAxilCdcOut.body 10 ++ bindCallee qAxi2AhbOut.body 11 ++
  bindCallee qAxilCdc.step 9 ++ bindCallee qAxi2Ahb.step 6 ++
  bindCallee (qAhb2Apb 0x127000#24).step 12
@[expose] def fnBioChanImem2 : ModWordFn :=
  flattenModQSeq bioChanCalleesImem2 (qBioChannel 0x127000#24)
@[expose] def pkgBioChanImem2 : ModWordPkg :=
  ⟨#[fnPrgen32, fnPrgen38, fnA2aCmd, fnA2aCtrl, fnA2aWr, fnA2aRd, fnAxi2Ahb,
     fnCdcWr, fnCdcRd, fnBioChanCdc, fnCdcOut, fnA2aOut, fnAhb2ApbImem2, fnBioChanImem2]⟩

def bioChanImem2Cert : OssModWordCert pkgBioChanImem2 (qBioChannel 0x127000#24) where
  callees := bioChanCalleesImem2
  hRoot := rfl
  hCallees := mkBioChanPortCalleesOk 0x127000#24 fnAhb2ApbImem2 fnBioChanImem2 rfl
    bioChanCalleesImem2 rfl
  hPkgParse := mkBioChanPortParse fnAhb2ApbImem2 fnBioChanImem2
    (by decide +kernel) (by decide +kernel)

@[expose] def fnAhb2ApbImem3 : ModWordFn := flattenModQSeq [] (qAhb2Apb 0x128000#24)
@[expose] def bioChanCalleesImem3 : List (Option Nat) :=
  bindCallee qAxilCdcOut.body 10 ++ bindCallee qAxi2AhbOut.body 11 ++
  bindCallee qAxilCdc.step 9 ++ bindCallee qAxi2Ahb.step 6 ++
  bindCallee (qAhb2Apb 0x128000#24).step 12
@[expose] def fnBioChanImem3 : ModWordFn :=
  flattenModQSeq bioChanCalleesImem3 (qBioChannel 0x128000#24)
@[expose] def pkgBioChanImem3 : ModWordPkg :=
  ⟨#[fnPrgen32, fnPrgen38, fnA2aCmd, fnA2aCtrl, fnA2aWr, fnA2aRd, fnAxi2Ahb,
     fnCdcWr, fnCdcRd, fnBioChanCdc, fnCdcOut, fnA2aOut, fnAhb2ApbImem3, fnBioChanImem3]⟩

def bioChanImem3Cert : OssModWordCert pkgBioChanImem3 (qBioChannel 0x128000#24) where
  callees := bioChanCalleesImem3
  hRoot := rfl
  hCallees := mkBioChanPortCalleesOk 0x128000#24 fnAhb2ApbImem3 fnBioChanImem3 rfl
    bioChanCalleesImem3 rfl
  hPkgParse := mkBioChanPortParse fnAhb2ApbImem3 fnBioChanImem3
    (by decide +kernel) (by decide +kernel)

/-! ## 2. Four FIFO Port Packages (`fifo0..3`: `0x129000..0x12C000`) -/

@[expose] def fnAhb2ApbFifo0 : ModWordFn := flattenModQSeq [] (qAhb2Apb 0x129000#24)
@[expose] def bioChanCalleesFifo0 : List (Option Nat) :=
  bindCallee qAxilCdcOut.body 10 ++ bindCallee qAxi2AhbOut.body 11 ++
  bindCallee qAxilCdc.step 9 ++ bindCallee qAxi2Ahb.step 6 ++
  bindCallee (qAhb2Apb 0x129000#24).step 12
@[expose] def fnBioChanFifo0 : ModWordFn :=
  flattenModQSeq bioChanCalleesFifo0 (qBioChannel 0x129000#24)
@[expose] def pkgBioChanFifo0 : ModWordPkg :=
  ⟨#[fnPrgen32, fnPrgen38, fnA2aCmd, fnA2aCtrl, fnA2aWr, fnA2aRd, fnAxi2Ahb,
     fnCdcWr, fnCdcRd, fnBioChanCdc, fnCdcOut, fnA2aOut, fnAhb2ApbFifo0, fnBioChanFifo0]⟩

def bioChanFifo0Cert : OssModWordCert pkgBioChanFifo0 (qBioChannel 0x129000#24) where
  callees := bioChanCalleesFifo0
  hRoot := rfl
  hCallees := mkBioChanPortCalleesOk 0x129000#24 fnAhb2ApbFifo0 fnBioChanFifo0 rfl
    bioChanCalleesFifo0 rfl
  hPkgParse := mkBioChanPortParse fnAhb2ApbFifo0 fnBioChanFifo0
    (by decide +kernel) (by decide +kernel)

@[expose] def fnAhb2ApbFifo1 : ModWordFn := flattenModQSeq [] (qAhb2Apb 0x12A000#24)
@[expose] def bioChanCalleesFifo1 : List (Option Nat) :=
  bindCallee qAxilCdcOut.body 10 ++ bindCallee qAxi2AhbOut.body 11 ++
  bindCallee qAxilCdc.step 9 ++ bindCallee qAxi2Ahb.step 6 ++
  bindCallee (qAhb2Apb 0x12A000#24).step 12
@[expose] def fnBioChanFifo1 : ModWordFn :=
  flattenModQSeq bioChanCalleesFifo1 (qBioChannel 0x12A000#24)
@[expose] def pkgBioChanFifo1 : ModWordPkg :=
  ⟨#[fnPrgen32, fnPrgen38, fnA2aCmd, fnA2aCtrl, fnA2aWr, fnA2aRd, fnAxi2Ahb,
     fnCdcWr, fnCdcRd, fnBioChanCdc, fnCdcOut, fnA2aOut, fnAhb2ApbFifo1, fnBioChanFifo1]⟩

def bioChanFifo1Cert : OssModWordCert pkgBioChanFifo1 (qBioChannel 0x12A000#24) where
  callees := bioChanCalleesFifo1
  hRoot := rfl
  hCallees := mkBioChanPortCalleesOk 0x12A000#24 fnAhb2ApbFifo1 fnBioChanFifo1 rfl
    bioChanCalleesFifo1 rfl
  hPkgParse := mkBioChanPortParse fnAhb2ApbFifo1 fnBioChanFifo1
    (by decide +kernel) (by decide +kernel)

@[expose] def fnAhb2ApbFifo2 : ModWordFn := flattenModQSeq [] (qAhb2Apb 0x12B000#24)
@[expose] def bioChanCalleesFifo2 : List (Option Nat) :=
  bindCallee qAxilCdcOut.body 10 ++ bindCallee qAxi2AhbOut.body 11 ++
  bindCallee qAxilCdc.step 9 ++ bindCallee qAxi2Ahb.step 6 ++
  bindCallee (qAhb2Apb 0x12B000#24).step 12
@[expose] def fnBioChanFifo2 : ModWordFn :=
  flattenModQSeq bioChanCalleesFifo2 (qBioChannel 0x12B000#24)
@[expose] def pkgBioChanFifo2 : ModWordPkg :=
  ⟨#[fnPrgen32, fnPrgen38, fnA2aCmd, fnA2aCtrl, fnA2aWr, fnA2aRd, fnAxi2Ahb,
     fnCdcWr, fnCdcRd, fnBioChanCdc, fnCdcOut, fnA2aOut, fnAhb2ApbFifo2, fnBioChanFifo2]⟩

def bioChanFifo2Cert : OssModWordCert pkgBioChanFifo2 (qBioChannel 0x12B000#24) where
  callees := bioChanCalleesFifo2
  hRoot := rfl
  hCallees := mkBioChanPortCalleesOk 0x12B000#24 fnAhb2ApbFifo2 fnBioChanFifo2 rfl
    bioChanCalleesFifo2 rfl
  hPkgParse := mkBioChanPortParse fnAhb2ApbFifo2 fnBioChanFifo2
    (by decide +kernel) (by decide +kernel)

@[expose] def fnAhb2ApbFifo3 : ModWordFn := flattenModQSeq [] (qAhb2Apb 0x12C000#24)
@[expose] def bioChanCalleesFifo3 : List (Option Nat) :=
  bindCallee qAxilCdcOut.body 10 ++ bindCallee qAxi2AhbOut.body 11 ++
  bindCallee qAxilCdc.step 9 ++ bindCallee qAxi2Ahb.step 6 ++
  bindCallee (qAhb2Apb 0x12C000#24).step 12
@[expose] def fnBioChanFifo3 : ModWordFn :=
  flattenModQSeq bioChanCalleesFifo3 (qBioChannel 0x12C000#24)
@[expose] def pkgBioChanFifo3 : ModWordPkg :=
  ⟨#[fnPrgen32, fnPrgen38, fnA2aCmd, fnA2aCtrl, fnA2aWr, fnA2aRd, fnAxi2Ahb,
     fnCdcWr, fnCdcRd, fnBioChanCdc, fnCdcOut, fnA2aOut, fnAhb2ApbFifo3, fnBioChanFifo3]⟩

def bioChanFifo3Cert : OssModWordCert pkgBioChanFifo3 (qBioChannel 0x12C000#24) where
  callees := bioChanCalleesFifo3
  hRoot := rfl
  hCallees := mkBioChanPortCalleesOk 0x12C000#24 fnAhb2ApbFifo3 fnBioChanFifo3 rfl
    bioChanCalleesFifo3 rfl
  hPkgParse := mkBioChanPortParse fnAhb2ApbFifo3 fnBioChanFifo3
    (by decide +kernel) (by decide +kernel)

/-! ## 3. Uniform `BioPort`-Parameterized Dispatch (`<= std3`) -/

/-- Canonical `W2AG` v1 `ModWordPkg` for any of the 9 BIO ports (`0x124000..0x12C000`). -/
@[expose] def bioChanPortPkg : BioPort → ModWordPkg
  | .sfr         => pkgBioChan
  | .imem ⟨0, _⟩ => pkgBioChanImem0
  | .imem ⟨1, _⟩ => pkgBioChanImem1
  | .imem ⟨2, _⟩ => pkgBioChanImem2
  | .imem ⟨3, _⟩ => pkgBioChanImem3
  | .fifo ⟨0, _⟩ => pkgBioChanFifo0
  | .fifo ⟨1, _⟩ => pkgBioChanFifo1
  | .fifo ⟨2, _⟩ => pkgBioChanFifo2
  | .fifo ⟨3, _⟩ => pkgBioChanFifo3

private def castBioChanCert {pkg : ModWordPkg} {b1 b2 : BitVec 24} (hb : b1 = b2)
    (c : OssModWordCert pkg (qBioChannel b1)) : OssModWordCert pkg (qBioChannel b2) :=
  hb ▸ c

private theorem base_add_eq (base b : BitVec 24) (k n : Nat) (hn : n = k)
    (hb : b = base + BitVec.ofNat 24 (0x1000 * n)) :
    b = base + BitVec.ofNat 24 (0x1000 * k) :=
  hn ▸ hb

/-- Uniform `<= std3` `OssModWordCert` for `qBioChannel (bioPortBase24 port)` on all 9 BIO ports. -/
def bioChanPortCert : (port : BioPort) →
    OssModWordCert (bioChanPortPkg port) (qBioChannel (bioPortBase24 port))
  | .sfr         => bioChanCert
  | .imem ⟨0, _⟩ => bioChanImem0Cert
  | .imem ⟨1, _⟩ => bioChanImem1Cert
  | .imem ⟨2, _⟩ =>
    castBioChanCert (base_add_eq 0x125000#24 0x127000#24 2 2 rfl rfl) bioChanImem2Cert
  | .imem ⟨3, _⟩ =>
    castBioChanCert (base_add_eq 0x125000#24 0x128000#24 3 3 rfl rfl) bioChanImem3Cert
  | .fifo ⟨0, _⟩ => bioChanFifo0Cert
  | .fifo ⟨1, _⟩ => bioChanFifo1Cert
  | .fifo ⟨2, _⟩ =>
    castBioChanCert (base_add_eq 0x129000#24 0x12B000#24 2 2 rfl rfl) bioChanFifo2Cert
  | .fifo ⟨3, _⟩ =>
    castBioChanCert (base_add_eq 0x129000#24 0x12C000#24 3 3 rfl rfl) bioChanFifo3Cert

#assert_std3 bioChanImem0Cert
#assert_std3 bioChanImem1Cert
#assert_std3 bioChanImem2Cert
#assert_std3 bioChanImem3Cert
#assert_std3 bioChanFifo0Cert
#assert_std3 bioChanFifo1Cert
#assert_std3 bioChanFifo2Cert
#assert_std3 bioChanFifo3Cert
#assert_std3 bioChanPortCert

end

end Bao1xOssBusNetlist.OssBusWordPkgs
