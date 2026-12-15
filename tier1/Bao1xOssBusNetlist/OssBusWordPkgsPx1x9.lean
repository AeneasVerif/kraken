/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Bao1xOssBusNetlist.OssBusWordPkgsChan
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.PxbarCore
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Kernel-Checked Modular `W2AG` v1 Package: Shared `pxbar` Leaves & `1×9` (`OssBusWordPkgsPx1x9`)

Pure `<= std3` (`0` host images, `0` `MetaM`) shared `pxbar` leaf `ModWordFn` definitions and
`pxbar1x9Cert : OssModWordCert pkgPxbar1x9 qOssPxbar1x9Bio` (`2,158` FF).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Bao1xOssBusNetlist.OssBusWordPkgs

open LeanQbe.T.Native
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus
open QuartzWordCerts

public section

@[expose] def fnPxSFifo    : ModWordFn := flattenModQSeq [] qPxbarSlaveFifo
@[expose] def fnPxAddr9Rd  : ModWordFn := flattenModQSeq [] qPxbarAddr9Rd
@[expose] def fnPxAddr9Wr  : ModWordFn := flattenModQSeq [] qPxbarAddr9Wr
@[expose] def fnPxAddr15Rd : ModWordFn := flattenModQSeq [] qPxbarAddr15Rd
@[expose] def fnPxAddr15Wr : ModWordFn := flattenModQSeq [] qPxbarAddr15Wr
@[expose] def fnPxSRegRd   : ModWordFn := flattenModQSeq [] qPxbarSlaveRegRd
@[expose] def fnPxSRegWr   : ModWordFn := flattenModQSeq [] qPxbarSlaveRegWr
@[expose] def fnPxMRdS1    : ModWordFn := flattenModQSeq [] qPxbarMasterRdS1
@[expose] def fnPxMWrS1    : ModWordFn := flattenModQSeq [] qPxbarMasterWrS1
@[expose] def fnPxMRdS2    : ModWordFn := flattenModQSeq [] qPxbarMasterRdS2
@[expose] def fnPxMWrS2    : ModWordFn := flattenModQSeq [] qPxbarMasterWrS2

theorem fnPxSFifo_u32    : modWordFnWordsU32 fnPxSFifo = true := rfl
theorem fnPxAddr9Rd_u32  : modWordFnWordsU32 fnPxAddr9Rd = true := rfl
theorem fnPxAddr9Wr_u32  : modWordFnWordsU32 fnPxAddr9Wr = true := rfl
theorem fnPxAddr15Rd_u32 : modWordFnWordsU32 fnPxAddr15Rd = true := rfl
theorem fnPxAddr15Wr_u32 : modWordFnWordsU32 fnPxAddr15Wr = true := rfl
theorem fnPxSRegRd_u32   : modWordFnWordsU32 fnPxSRegRd = true := rfl
theorem fnPxSRegWr_u32   : modWordFnWordsU32 fnPxSRegWr = true := rfl
theorem fnPxMRdS1_u32    : modWordFnWordsU32 fnPxMRdS1 = true := rfl
theorem fnPxMWrS1_u32    : modWordFnWordsU32 fnPxMWrS1 = true := rfl
theorem fnPxMRdS2_u32    : modWordFnWordsU32 fnPxMRdS2 = true := rfl
theorem fnPxMWrS2_u32    : modWordFnWordsU32 fnPxMWrS2 = true := rfl

@[expose] def px1x9WrCallees : List (Option Nat) :=
  bindCallee qPxbarSlaveFifo.step 0 ++ bindCallee qPxbarAddr9Wr.step 2 ++
  bindCallee qPxbarSlaveRegWr.step 4 ++ bindCallee qPxbarMasterWrS1.step 6
@[expose] def px1x9RdCallees : List (Option Nat) :=
  bindCallee qPxbarSlaveFifo.step 0 ++ bindCallee qPxbarAddr9Rd.step 1 ++
  bindCallee qPxbarSlaveRegRd.step 3 ++ bindCallee qPxbarMasterRdS1.step 5
@[expose] def fnPx1x9Wr : ModWordFn := flattenModQSeq px1x9WrCallees qOssPxbar1x9BioWr
@[expose] def fnPx1x9Rd : ModWordFn := flattenModQSeq px1x9RdCallees qOssPxbar1x9BioRd
@[expose] def px1x9TopCallees : List (Option Nat) :=
  bindCallee qOssPxbar1x9BioWr.step 7 ++ bindCallee qOssPxbar1x9BioRd.step 8
@[expose] def fnPx1x9Top : ModWordFn := flattenModQSeq px1x9TopCallees qOssPxbar1x9Bio
@[expose] def pkgPxbar1x9 : ModWordPkg :=
  ⟨#[fnPxSFifo, fnPxAddr9Rd, fnPxAddr9Wr, fnPxSRegRd, fnPxSRegWr,
     fnPxMRdS1, fnPxMWrS1, fnPx1x9Wr, fnPx1x9Rd, fnPx1x9Top]⟩

set_option maxHeartbeats 700000 in
private theorem fnPx1x9Wr_u32 : modWordFnWordsU32 fnPx1x9Wr = true := rfl

set_option maxHeartbeats 700000 in
private theorem fnPx1x9Rd_u32 : modWordFnWordsU32 fnPx1x9Rd = true := rfl

set_option maxHeartbeats 700000 in
private theorem fnPx1x9Top_u32 : modWordFnWordsU32 fnPx1x9Top = true := rfl

private theorem px1x9_calleesOk :
    CalleesOk pkgPxbar1x9 9 px1x9TopCallees
      (qOssPxbar1x9Bio.step QType.interp QType.interpFn) := by
  have hs0 := flattenModQFnsOpt_sound pkgPxbar1x9 0 [] qPxbarSlaveFifo.step rfl
    qPxbarSlaveFifo_wf.1 trivial
  have hs1 := flattenModQFnsOpt_sound pkgPxbar1x9 1 [] qPxbarAddr9Rd.step rfl
    qPxbarAddr9Rd_wf.1 trivial
  have hs2 := flattenModQFnsOpt_sound pkgPxbar1x9 2 [] qPxbarAddr9Wr.step rfl
    qPxbarAddr9Wr_wf.1 trivial
  have hs3 := flattenModQFnsOpt_sound pkgPxbar1x9 3 [] qPxbarSlaveRegRd.step rfl
    qPxbarSlaveRegRd_wf.1 trivial
  have hs4 := flattenModQFnsOpt_sound pkgPxbar1x9 4 [] qPxbarSlaveRegWr.step rfl
    qPxbarSlaveRegWr_wf.1 trivial
  have hs5 := flattenModQFnsOpt_sound pkgPxbar1x9 5 [] qPxbarMasterRdS1.step rfl
    qPxbarMasterRdS1_wf.1 trivial
  have hs6 := flattenModQFnsOpt_sound pkgPxbar1x9 6 [] qPxbarMasterWrS1.step rfl
    qPxbarMasterWrS1_wf.1 trivial
  have hCal7 : CalleesOk pkgPxbar1x9 7 px1x9WrCallees
      (qOssPxbar1x9BioWr.step QType.interp QType.interpFn) := by
    dsimp only [px1x9WrCallees, qOssPxbar1x9BioWr, mkSeq]
    refine calleesOk_bindQFns qPxbarSlaveFifo_wf.1 _ _ (by decide)
      ⟨fnPxSFifo, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs0 ?_
    refine calleesOk_bindQFns qPxbarAddr9Wr_wf.1 _ _ (by decide)
      ⟨fnPxAddr9Wr, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs2 ?_
    refine calleesOk_bindQFns qPxbarSlaveRegWr_wf.1 _ _ (by decide)
      ⟨fnPxSRegWr, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs4 ?_
    exact calleesOk_bindQFns_last qPxbarMasterWrS1_wf.1 _ (by decide)
      ⟨fnPxMWrS1, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs6 trivial
  have hs7 := flattenModQFnsOpt_sound pkgPxbar1x9 7 px1x9WrCallees qOssPxbar1x9BioWr.step rfl
    qOssPxbar1x9BioWr_wf.1 hCal7
  have hCal8 : CalleesOk pkgPxbar1x9 8 px1x9RdCallees
      (qOssPxbar1x9BioRd.step QType.interp QType.interpFn) := by
    dsimp only [px1x9RdCallees, qOssPxbar1x9BioRd, mkSeq]
    refine calleesOk_bindQFns qPxbarSlaveFifo_wf.1 _ _ (by decide)
      ⟨fnPxSFifo, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs0 ?_
    refine calleesOk_bindQFns qPxbarAddr9Rd_wf.1 _ _ (by decide)
      ⟨fnPxAddr9Rd, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs1 ?_
    refine calleesOk_bindQFns qPxbarSlaveRegRd_wf.1 _ _ (by decide)
      ⟨fnPxSRegRd, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs3 ?_
    exact calleesOk_bindQFns_last qPxbarMasterRdS1_wf.1 _ (by decide)
      ⟨fnPxMRdS1, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs5 trivial
  have hs8 := flattenModQFnsOpt_sound pkgPxbar1x9 8 px1x9RdCallees qOssPxbar1x9BioRd.step rfl
    qOssPxbar1x9BioRd_wf.1 hCal8
  dsimp only [px1x9TopCallees, qOssPxbar1x9Bio, mkSeq]
  refine calleesOk_bindQFns qOssPxbar1x9BioWr_wf.1 _ _ (by decide)
    ⟨fnPx1x9Wr, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs7 ?_
  exact calleesOk_bindQFns_last qOssPxbar1x9BioRd_wf.1 _ (by decide)
    ⟨fnPx1x9Rd, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs8 trivial

def pxbar1x9Cert : OssModWordCert pkgPxbar1x9 qOssPxbar1x9Bio where
  callees := px1x9TopCallees
  hRoot := rfl
  hCallees := px1x9_calleesOk
  hPkgParse := parseModWordPkg_encodeModWordPkgSized pkgPxbar1x9 (by decide) fun f hf => by
    change f ∈ [fnPxSFifo, fnPxAddr9Rd, fnPxAddr9Wr, fnPxSRegRd, fnPxSRegWr,
      fnPxMRdS1, fnPxMWrS1, fnPx1x9Wr, fnPx1x9Rd, fnPx1x9Top] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fnPxSFifo_u32
    · exact fnPxAddr9Rd_u32
    · exact fnPxAddr9Wr_u32
    · exact fnPxSRegRd_u32
    · exact fnPxSRegWr_u32
    · exact fnPxMRdS1_u32
    · exact fnPxMWrS1_u32
    · exact fnPx1x9Wr_u32
    · exact fnPx1x9Rd_u32
    · exact fnPx1x9Top_u32

#assert_std3 pxbar1x9Cert

end

end Bao1xOssBusNetlist.OssBusWordPkgs
