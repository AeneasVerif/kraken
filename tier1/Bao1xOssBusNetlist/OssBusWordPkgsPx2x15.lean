/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Bao1xOssBusNetlist.OssBusWordPkgsPx1x9
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Kernel-Checked Modular `W2AG` v1 Package: `pxbar` `2×15` Full (`OssBusWordPkgsPx2x15`)

Pure `<= std3` (`0` host images, `0` `MetaM`) `pxbar2x15Cert`
(`OssModWordCert pkgPxbar2x15 qOssPxbar2x15Full`, `4,892` FF).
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

@[expose] def px2x15WrCallees : List (Option Nat) :=
  bindCallee qPxbarSlaveFifo.step 0 ++ bindCallee qPxbarAddr15Wr.step 2 ++
  bindCallee qPxbarSlaveRegWr.step 4 ++ bindCallee qPxbarMasterWrS2.step 6
@[expose] def px2x15RdCallees : List (Option Nat) :=
  bindCallee qPxbarSlaveFifo.step 0 ++ bindCallee qPxbarAddr15Rd.step 1 ++
  bindCallee qPxbarSlaveRegRd.step 3 ++ bindCallee qPxbarMasterRdS2.step 5
@[expose] def fnPx2x15Wr : ModWordFn := flattenModQSeq px2x15WrCallees qOssPxbar2x15FullWr
@[expose] def fnPx2x15Rd : ModWordFn := flattenModQSeq px2x15RdCallees qOssPxbar2x15FullRd
@[expose] def px2x15TopCallees : List (Option Nat) :=
  bindCallee qOssPxbar2x15FullWr.step 7 ++ bindCallee qOssPxbar2x15FullRd.step 8
@[expose] def fnPx2x15Top : ModWordFn := flattenModQSeq px2x15TopCallees qOssPxbar2x15Full
@[expose] def pkgPxbar2x15 : ModWordPkg :=
  ⟨#[fnPxSFifo, fnPxAddr15Rd, fnPxAddr15Wr, fnPxSRegRd, fnPxSRegWr,
     fnPxMRdS2, fnPxMWrS2, fnPx2x15Wr, fnPx2x15Rd, fnPx2x15Top]⟩

set_option maxHeartbeats 700000 in
private theorem fnPx2x15Wr_u32 : modWordFnWordsU32 fnPx2x15Wr = true := rfl

set_option maxHeartbeats 700000 in
private theorem fnPx2x15Rd_u32 : modWordFnWordsU32 fnPx2x15Rd = true := rfl

set_option maxHeartbeats 700000 in
private theorem fnPx2x15Top_u32 : modWordFnWordsU32 fnPx2x15Top = true := rfl

private theorem px2x15_calleesOk :
    CalleesOk pkgPxbar2x15 9 px2x15TopCallees
      (qOssPxbar2x15Full.step QType.interp QType.interpFn) := by
  have hs0 := flattenModQFnsOpt_sound pkgPxbar2x15 0 [] qPxbarSlaveFifo.step rfl
    qPxbarSlaveFifo_wf.1 trivial
  have hs1 := flattenModQFnsOpt_sound pkgPxbar2x15 1 [] qPxbarAddr15Rd.step rfl
    qPxbarAddr15Rd_wf.1 trivial
  have hs2 := flattenModQFnsOpt_sound pkgPxbar2x15 2 [] qPxbarAddr15Wr.step rfl
    qPxbarAddr15Wr_wf.1 trivial
  have hs3 := flattenModQFnsOpt_sound pkgPxbar2x15 3 [] qPxbarSlaveRegRd.step rfl
    qPxbarSlaveRegRd_wf.1 trivial
  have hs4 := flattenModQFnsOpt_sound pkgPxbar2x15 4 [] qPxbarSlaveRegWr.step rfl
    qPxbarSlaveRegWr_wf.1 trivial
  have hs5 := flattenModQFnsOpt_sound pkgPxbar2x15 5 [] qPxbarMasterRdS2.step rfl
    qPxbarMasterRdS2_wf.1 trivial
  have hs6 := flattenModQFnsOpt_sound pkgPxbar2x15 6 [] qPxbarMasterWrS2.step rfl
    qPxbarMasterWrS2_wf.1 trivial
  have hCal7 : CalleesOk pkgPxbar2x15 7 px2x15WrCallees
      (qOssPxbar2x15FullWr.step QType.interp QType.interpFn) := by
    dsimp only [px2x15WrCallees, qOssPxbar2x15FullWr, mkSeq]
    refine calleesOk_bindQFns qPxbarSlaveFifo_wf.1 _ _ (by decide)
      ⟨fnPxSFifo, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs0 ?_
    refine calleesOk_bindQFns qPxbarAddr15Wr_wf.1 _ _ (by decide)
      ⟨fnPxAddr15Wr, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs2 ?_
    refine calleesOk_bindQFns qPxbarSlaveRegWr_wf.1 _ _ (by decide)
      ⟨fnPxSRegWr, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs4 ?_
    exact calleesOk_bindQFns_last qPxbarMasterWrS2_wf.1 _ (by decide)
      ⟨fnPxMWrS2, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs6 trivial
  have hs7 := flattenModQFnsOpt_sound pkgPxbar2x15 7 px2x15WrCallees qOssPxbar2x15FullWr.step rfl
    qOssPxbar2x15FullWr_wf.1 hCal7
  have hCal8 : CalleesOk pkgPxbar2x15 8 px2x15RdCallees
      (qOssPxbar2x15FullRd.step QType.interp QType.interpFn) := by
    dsimp only [px2x15RdCallees, qOssPxbar2x15FullRd, mkSeq]
    refine calleesOk_bindQFns qPxbarSlaveFifo_wf.1 _ _ (by decide)
      ⟨fnPxSFifo, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs0 ?_
    refine calleesOk_bindQFns qPxbarAddr15Rd_wf.1 _ _ (by decide)
      ⟨fnPxAddr15Rd, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs1 ?_
    refine calleesOk_bindQFns qPxbarSlaveRegRd_wf.1 _ _ (by decide)
      ⟨fnPxSRegRd, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs3 ?_
    exact calleesOk_bindQFns_last qPxbarMasterRdS2_wf.1 _ (by decide)
      ⟨fnPxMRdS2, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs5 trivial
  have hs8 := flattenModQFnsOpt_sound pkgPxbar2x15 8 px2x15RdCallees qOssPxbar2x15FullRd.step rfl
    qOssPxbar2x15FullRd_wf.1 hCal8
  dsimp only [px2x15TopCallees, qOssPxbar2x15Full, mkSeq]
  refine calleesOk_bindQFns qOssPxbar2x15FullWr_wf.1 _ _ (by decide)
    ⟨fnPx2x15Wr, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs7 ?_
  exact calleesOk_bindQFns_last qOssPxbar2x15FullRd_wf.1 _ (by decide)
    ⟨fnPx2x15Rd, rfl, flattenModQSeq_inW _ _, flattenModQSeq_outW _ _⟩ hs8 trivial

def pxbar2x15Cert : OssModWordCert pkgPxbar2x15 qOssPxbar2x15Full where
  callees := px2x15TopCallees
  hRoot := rfl
  hCallees := px2x15_calleesOk
  hPkgParse := parseModWordPkg_encodeModWordPkgSized pkgPxbar2x15 (by decide) fun f hf => by
    change f ∈ [fnPxSFifo, fnPxAddr15Rd, fnPxAddr15Wr, fnPxSRegRd, fnPxSRegWr,
      fnPxMRdS2, fnPxMWrS2, fnPx2x15Wr, fnPx2x15Rd, fnPx2x15Top] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fnPxSFifo_u32
    · exact fnPxAddr15Rd_u32
    · exact fnPxAddr15Wr_u32
    · exact fnPxSRegRd_u32
    · exact fnPxSRegWr_u32
    · exact fnPxMRdS2_u32
    · exact fnPxMWrS2_u32
    · exact fnPx2x15Wr_u32
    · exact fnPx2x15Rd_u32
    · exact fnPx2x15Top_u32

#assert_std3 pxbar2x15Cert

end

end Bao1xOssBusNetlist.OssBusWordPkgs
