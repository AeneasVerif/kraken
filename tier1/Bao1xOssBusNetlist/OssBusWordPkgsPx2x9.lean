/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Bao1xOssBusNetlist.OssBusWordPkgsPx1x9
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Kernel-Checked Modular `W2AG` v1 Package: `pxbar` `2×9` (`OssBusWordPkgsPx2x9`)

Pure `<= std3` (`0` host images, `0` `MetaM`) `pxbar2x9Cert`
(`OssModWordCert pkgPxbar2x9 qOssPxbar2x9Bio`, `3,416` FF).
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

@[expose] def px2x9WrCallees : List (Option Nat) :=
  bindCallee qPxbarSlaveFifo.step 0 ++ bindCallee qPxbarAddr9Wr.step 2 ++
  bindCallee qPxbarSlaveRegWr.step 4 ++ bindCallee qPxbarMasterWrS2.step 6
@[expose] def px2x9RdCallees : List (Option Nat) :=
  bindCallee qPxbarSlaveFifo.step 0 ++ bindCallee qPxbarAddr9Rd.step 1 ++
  bindCallee qPxbarSlaveRegRd.step 3 ++ bindCallee qPxbarMasterRdS2.step 5
@[expose] def fnPx2x9Wr : ModWordFn := flattenModQSeq px2x9WrCallees qOssPxbar2x9BioWr
@[expose] def fnPx2x9Rd : ModWordFn := flattenModQSeq px2x9RdCallees qOssPxbar2x9BioRd
@[expose] def px2x9TopCallees : List (Option Nat) :=
  bindCallee qOssPxbar2x9BioWr.step 7 ++ bindCallee qOssPxbar2x9BioRd.step 8
@[expose] def fnPx2x9Top : ModWordFn := flattenModQSeq px2x9TopCallees qOssPxbar2x9Bio
@[expose] def pkgPxbar2x9 : ModWordPkg :=
  ⟨#[fnPxSFifo, fnPxAddr9Rd, fnPxAddr9Wr, fnPxSRegRd, fnPxSRegWr,
     fnPxMRdS2, fnPxMWrS2, fnPx2x9Wr, fnPx2x9Rd, fnPx2x9Top]⟩

set_option maxHeartbeats 700000 in
private theorem fnPx2x9Wr_u32 : modWordFnWordsU32 fnPx2x9Wr = true := rfl

set_option maxHeartbeats 700000 in
private theorem fnPx2x9Rd_u32 : modWordFnWordsU32 fnPx2x9Rd = true := rfl

set_option maxHeartbeats 700000 in
private theorem fnPx2x9Top_u32 : modWordFnWordsU32 fnPx2x9Top = true := rfl

private theorem px2x9_calleesOk :
    CalleesOk pkgPxbar2x9 9 px2x9TopCallees
      (qOssPxbar2x9Bio.step QType.interp QType.interpFn) := by
  have hs0 := flattenModQFnsOpt_sound pkgPxbar2x9 0 [] qPxbarSlaveFifo.step rfl
    qPxbarSlaveFifo_wf.1 trivial
  have hs1 := flattenModQFnsOpt_sound pkgPxbar2x9 1 [] qPxbarAddr9Rd.step rfl
    qPxbarAddr9Rd_wf.1 trivial
  have hs2 := flattenModQFnsOpt_sound pkgPxbar2x9 2 [] qPxbarAddr9Wr.step rfl
    qPxbarAddr9Wr_wf.1 trivial
  have hs3 := flattenModQFnsOpt_sound pkgPxbar2x9 3 [] qPxbarSlaveRegRd.step rfl
    qPxbarSlaveRegRd_wf.1 trivial
  have hs4 := flattenModQFnsOpt_sound pkgPxbar2x9 4 [] qPxbarSlaveRegWr.step rfl
    qPxbarSlaveRegWr_wf.1 trivial
  have hs5 := flattenModQFnsOpt_sound pkgPxbar2x9 5 [] qPxbarMasterRdS2.step rfl
    qPxbarMasterRdS2_wf.1 trivial
  have hs6 := flattenModQFnsOpt_sound pkgPxbar2x9 6 [] qPxbarMasterWrS2.step rfl
    qPxbarMasterWrS2_wf.1 trivial
  have hCal7 : CalleesOk pkgPxbar2x9 7 px2x9WrCallees
      (qOssPxbar2x9BioWr.step QType.interp QType.interpFn) := by
    dsimp only [px2x9WrCallees, qOssPxbar2x9BioWr, mkSeq]
    refine calleesOk_bindQFns qPxbarSlaveFifo_wf.1 _ _ (by decide)
      ⟨fnPxSFifo, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs0 ?_
    refine calleesOk_bindQFns qPxbarAddr9Wr_wf.1 _ _ (by decide)
      ⟨fnPxAddr9Wr, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs2 ?_
    refine calleesOk_bindQFns qPxbarSlaveRegWr_wf.1 _ _ (by decide)
      ⟨fnPxSRegWr, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs4 ?_
    exact calleesOk_bindQFns_last qPxbarMasterWrS2_wf.1 _ (by decide)
      ⟨fnPxMWrS2, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs6 trivial
  have hs7 := flattenModQFnsOpt_sound pkgPxbar2x9 7 px2x9WrCallees qOssPxbar2x9BioWr.step rfl
    qOssPxbar2x9BioWr_wf.1 hCal7
  have hCal8 : CalleesOk pkgPxbar2x9 8 px2x9RdCallees
      (qOssPxbar2x9BioRd.step QType.interp QType.interpFn) := by
    dsimp only [px2x9RdCallees, qOssPxbar2x9BioRd, mkSeq]
    refine calleesOk_bindQFns qPxbarSlaveFifo_wf.1 _ _ (by decide)
      ⟨fnPxSFifo, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs0 ?_
    refine calleesOk_bindQFns qPxbarAddr9Rd_wf.1 _ _ (by decide)
      ⟨fnPxAddr9Rd, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs1 ?_
    refine calleesOk_bindQFns qPxbarSlaveRegRd_wf.1 _ _ (by decide)
      ⟨fnPxSRegRd, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs3 ?_
    exact calleesOk_bindQFns_last qPxbarMasterRdS2_wf.1 _ (by decide)
      ⟨fnPxMRdS2, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs5 trivial
  have hs8 := flattenModQFnsOpt_sound pkgPxbar2x9 8 px2x9RdCallees qOssPxbar2x9BioRd.step rfl
    qOssPxbar2x9BioRd_wf.1 hCal8
  dsimp only [px2x9TopCallees, qOssPxbar2x9Bio, mkSeq]
  refine calleesOk_bindQFns qOssPxbar2x9BioWr_wf.1 _ _ (by decide)
    ⟨fnPx2x9Wr, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs7 ?_
  exact calleesOk_bindQFns_last qOssPxbar2x9BioRd_wf.1 _ (by decide)
    ⟨fnPx2x9Rd, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs8 trivial

def pxbar2x9Cert : OssModWordCert pkgPxbar2x9 qOssPxbar2x9Bio where
  callees := px2x9TopCallees
  hRoot := rfl
  hCallees := px2x9_calleesOk
  hPkgParse := parseModWordPkg_encodeModWordPkgSized pkgPxbar2x9 (by decide) fun f hf => by
    change f ∈ [fnPxSFifo, fnPxAddr9Rd, fnPxAddr9Wr, fnPxSRegRd, fnPxSRegWr,
      fnPxMRdS2, fnPxMWrS2, fnPx2x9Wr, fnPx2x9Rd, fnPx2x9Top] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fnPxSFifo_u32
    · exact fnPxAddr9Rd_u32
    · exact fnPxAddr9Wr_u32
    · exact fnPxSRegRd_u32
    · exact fnPxSRegWr_u32
    · exact fnPxMRdS2_u32
    · exact fnPxMWrS2_u32
    · exact fnPx2x9Wr_u32
    · exact fnPx2x9Rd_u32
    · exact fnPx2x9Top_u32

#assert_std3 pxbar2x9Cert

end

end Bao1xOssBusNetlist.OssBusWordPkgs
