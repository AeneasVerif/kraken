module

public import LeanQbe.T.MainLink
import LeanQbe.T.MainLinkSplice
public import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.MainSplice
public import LeanQbe.T.Logic.MemLemmas
public import LeanQbeTest.T.MainLinkFixtures
public import LeanQbeTest.T.MainLinkDualCommon
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbeTest.T.MainLinkFixtures
meta import LeanQbeTest.T.MainLinkDualCommon
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Compositional Multi-Chunk Linking Test on AAPCS64 Arm64 (`MainLink` + `MainLinkSplice`)

Tests literal-backed `LeanQbe.T.MainLink` end-to-end on `armTarget` (`armLegalTarget`,
`armLayout`, `armInit`):
1. Separately compiles `chunk1` (`bump`), `chunk2` (`doubleBump` calling `bump`), and `chunk3`
   (`top` calling `doubleBump`) via `splice_chunk_literals` + `t_kernel_rfl` (`compileCheckedLit`),
   plus a parallel-compiled `chunk2Par` taking a literal `ext` without referencing `chunk1Compiled`.
2. Links `chunk1` + `chunk2` via O(N) metadata-only `checkLink` (`t_kernel_rfl`), tests
   `checkLinkWithLabels` / `linkCompiledWithLabels` and `checkLinkListWithLabels` /
   `linkCompiledListWithLabels`, and links `[chunk1, chunk2Par, chunk3]` via `checkLinkList`.
3. Derives closed `armInit.run_ret1_sep` execution theorems over the linked hosts
   (`doubleBump(0x1000, 5) = 36`, `top(0x1000, 5) = 37`, updating `cell64 0x1000 21`).
4. Negative metadata checks: duplicate names, `.L` symbol names, and mismatched callee bounds.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.MainLinkArm64Test

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Arm64
open LeanQbeTest.T.MainLinkFixtures
open LeanQbeTest.T.MainLinkDualCommon

export LeanQbeTest.T.MainLinkFixtures (
  fnBump fnDoubleBump fnTop
  chunk1Fns chunk2Fns chunk3Fns
  twoChunkMod threeChunkMod
  twoChunkMod_acyclic threeChunkMod_acyclic
  fnBump_wf fnDoubleBump_wf fnTop_wf
  twoChunkMod_wf threeChunkMod_wf
  bumpSpec doubleBumpSpec topSpec linkΓ
  twoChunkMod_wp threeChunkMod_wp
  initMemBytes initMemBytes_len initMemBytes_cell
)
export LeanQbeTest.T.MainLinkDualCommon (parBumpExt dupChunkFns badBumpExt)

/-! ## 1. Target Support Theorems -/

theorem twoChunkMod_supp :
    ∀ f ∈ twoChunkMod.fns, (f.earlyOpt).body.supportsSource armLegalTarget = true :=
  twoChunkMod_supp_of armLegalTarget (by t_kernel_rfl)

theorem threeChunkMod_supp :
    ∀ f ∈ threeChunkMod.fns, (f.earlyOpt).body.supportsSource armLegalTarget = true :=
  threeChunkMod_supp_of armLegalTarget (by t_kernel_rfl)

/-! ## 2. Literal-backed per-chunk compilation (`splice_chunk_literals` + `compileCheckedLit`) -/

splice_module_hints chunk1Hints armIsa armLegalTarget chunk1Fns
splice_module_hints chunk2Hints armIsa armLegalTarget chunk2Fns
splice_module_hints chunk3Hints armIsa armLegalTarget chunk3Fns

splice_chunk_literals chunk1Code chunk1Bounds chunk1Sigs
  armIsa armLegalTarget armFrame.raBytes [] [] 0 chunk1Fns chunk1Hints

theorem chunk1_cm :
    compileModule armTarget.toIsa armLegalTarget armTarget.frame.raBytes
      [] [] 0 chunk1Fns chunk1Hints = .ok (chunk1Code, chunk1Bounds) := by
  t_kernel_rfl

theorem chunk1_meta :
    checkCompileLit armTarget.frame.label armLayout.progSmall
      chunk1Code chunk1Bounds (chunk1Fns.map Fn.name) [] 2048 = true := by
  t_kernel_rfl

def chunk1Compiled : Compiled armTarget armLegalTarget [] [] 0 chunk1Fns chunk1Hints 2048 :=
  compileCheckedLit armTarget armLayout armLegalTarget armLabelClean
    [] [] 0 chunk1Fns chunk1Hints 2048 chunk1Code chunk1Bounds chunk1_cm chunk1_meta

splice_chunk_literals chunk2Code chunk2Bounds chunk2Sigs
  armIsa armLegalTarget armFrame.raBytes
  (chunk1Sigs ++ []) [] 0 chunk2Fns chunk2Hints

theorem chunk2_cm :
    compileModule armTarget.toIsa armLegalTarget armTarget.frame.raBytes
      (chunk1Compiled.sigBounds ++ []) [] 0 chunk2Fns chunk2Hints =
      .ok (chunk2Code, chunk2Bounds) := by
  t_kernel_rfl

theorem chunk2_meta :
    checkCompileLit armTarget.frame.label armLayout.progSmall
      chunk2Code chunk2Bounds (chunk2Fns.map Fn.name) [] 2048 = true := by
  t_kernel_rfl

def chunk2Compiled :
    Compiled armTarget armLegalTarget (chunk1Compiled.sigBounds ++ []) [] 0
      chunk2Fns chunk2Hints 2048 :=
  compileCheckedLit armTarget armLayout armLegalTarget armLabelClean
    (chunk1Compiled.sigBounds ++ []) [] 0 chunk2Fns chunk2Hints 2048
    chunk2Code chunk2Bounds chunk2_cm chunk2_meta

splice_chunk_literals chunk2ParCode chunk2ParBounds chunk2ParSigs
  armIsa armLegalTarget armFrame.raBytes
  parBumpExt [] 0 chunk2Fns chunk2Hints

theorem chunk2Par_cm :
    compileModule armTarget.toIsa armLegalTarget armTarget.frame.raBytes
      parBumpExt [] 0 chunk2Fns chunk2Hints = .ok (chunk2ParCode, chunk2ParBounds) := by
  t_kernel_rfl

theorem chunk2Par_meta :
    checkCompileLit armTarget.frame.label armLayout.progSmall
      chunk2ParCode chunk2ParBounds (chunk2Fns.map Fn.name) [] 2048 = true := by
  t_kernel_rfl

def chunk2ParCompiled :
    Compiled armTarget armLegalTarget parBumpExt [] 0 chunk2Fns chunk2Hints 2048 :=
  compileCheckedLit armTarget armLayout armLegalTarget armLabelClean
    parBumpExt [] 0 chunk2Fns chunk2Hints 2048 chunk2ParCode chunk2ParBounds
    chunk2Par_cm chunk2Par_meta

splice_chunk_literals chunk3Code chunk3Bounds chunk3Sigs
  armIsa armLegalTarget armFrame.raBytes
  (chunk2ParSigs ++ chunk1Sigs) [] 0 chunk3Fns chunk3Hints

theorem chunk3_cm :
    compileModule armTarget.toIsa armLegalTarget armTarget.frame.raBytes
      (chunk2ParSigs ++ chunk1Sigs) [] 0 chunk3Fns chunk3Hints =
      .ok (chunk3Code, chunk3Bounds) := by
  t_kernel_rfl

theorem chunk3_meta :
    checkCompileLit armTarget.frame.label armLayout.progSmall
      chunk3Code chunk3Bounds (chunk3Fns.map Fn.name) [] 2048 = true := by
  t_kernel_rfl

def chunk3Compiled :
    Compiled armTarget armLegalTarget
      (chunk2ParSigs ++ chunk1Sigs) [] 0
      chunk3Fns chunk3Hints 2048 :=
  compileCheckedLit armTarget armLayout armLegalTarget armLabelClean
    (chunk2ParSigs ++ chunk1Sigs) [] 0
    chunk3Fns chunk3Hints 2048 chunk3Code chunk3Bounds chunk3_cm chunk3_meta

/-! ## 3. Metadata-only linking (`checkLink` / `checkLinkList`) & `run_ret1_sep` -/

theorem twoChunk_link_check : checkLink armLayout chunk1Compiled chunk2Compiled = true := by
  t_kernel_rfl

theorem link_labels_ok :
    checkLinkWithLabels armLayout chunk1Compiled chunk2Compiled = true := by
  t_kernel_rfl

def twoChunkLinked :
    Compiled armTarget armLegalTarget [] [] 0
      (chunk1Fns ++ chunk2Fns) (chunk1Hints ++ chunk2Hints) (Nat.max 2048 2048) :=
  linkCompiled armLayout armLabelClean chunk1Compiled chunk2Compiled twoChunk_link_check

def twoChunkLinkedWithLabels :
    Compiled armTarget armLegalTarget [] [] 0
      (chunk1Fns ++ chunk2Fns) (chunk1Hints ++ chunk2Hints) (Nat.max 2048 2048) :=
  linkCompiledWithLabels armLayout chunk1Compiled chunk2Compiled link_labels_ok

theorem twoChunk_doubleBump_fnSpec :
    armTarget.Defined twoChunkLinked.host "doubleBump" ∧
      armTarget.FnSpec twoChunkLinked.host "doubleBump" doubleBumpSpec
        (twoChunkLinked.bound "doubleBump") 0 :=
  twoChunk_doubleBump_fnSpec_of armLabelClean chunk1Compiled chunk2Compiled
    twoChunk_link_check twoChunkMod_supp

theorem twoChunk_run_ret1_sep : LinkedRunRet1Sep armInit twoChunkLinked "doubleBump" 36#64 :=
  twoChunk_run_ret1_sep_of armInit twoChunkLinked twoChunk_doubleBump_fnSpec.2 rfl (by decide)

def threeChunks : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  mkThreeChunks chunk1Compiled chunk2ParCompiled chunk3Compiled

theorem threeChunk_link_check : checkLinkList armLayout [] threeChunks = true := by
  t_kernel_rfl

theorem list_labels_ok :
    checkLinkListWithLabels armLayout [] threeChunks = true := by
  t_kernel_rfl

def threeChunkLinked :
    Compiled armTarget armLegalTarget [] [] 0
      (chunksFns threeChunks) (chunksHints threeChunks) (chunksMaxBound threeChunks) :=
  linkCompiledList armLayout armLabelClean [] threeChunks threeChunk_link_check

def threeChunkLinkedWithLabels :
    Compiled armTarget armLegalTarget [] [] 0
      (chunksFns threeChunks) (chunksHints threeChunks) (chunksMaxBound threeChunks) :=
  linkCompiledListWithLabels armLayout [] threeChunks list_labels_ok

theorem threeChunk_top_fnSpec :
    armTarget.Defined threeChunkLinked.host "top" ∧
      armTarget.FnSpec threeChunkLinked.host "top" topSpec (threeChunkLinked.bound "top") 0 :=
  threeChunk_top_fnSpec_of armLabelClean threeChunks threeChunk_link_check rfl threeChunkMod_supp

theorem threeChunk_run_ret1_sep : LinkedRunRet1Sep armInit threeChunkLinked "top" 37#64 :=
  threeChunk_run_ret1_sep_of armInit threeChunkLinked threeChunk_top_fnSpec.2 rfl
    (by simp [threeChunks, mkThreeChunks, chunksMaxBound])

/-! ## 4. Negative metadata checks (disjointness, `.L` hygiene, bound mismatch) -/

splice_module_hints dupChunkHints armIsa armLegalTarget dupChunkFns
splice_chunk_literals dupChunkCode dupChunkBounds dupChunkSigs
  armIsa armLegalTarget armFrame.raBytes
  (chunk1Sigs ++ []) [] 0 dupChunkFns dupChunkHints

def dupChunkCompiled :
    Compiled armTarget armLegalTarget (chunk1Compiled.sigBounds ++ []) [] 0
      dupChunkFns dupChunkHints 2048 :=
  compileCheckedLit armTarget armLayout armLegalTarget armLabelClean
    (chunk1Compiled.sigBounds ++ []) [] 0 dupChunkFns dupChunkHints 2048
    dupChunkCode dupChunkBounds (by t_kernel_rfl) (by t_kernel_rfl)

theorem link_dup_name_rejected :
    checkLink armLayout chunk1Compiled dupChunkCompiled = false := by
  t_kernel_rfl

def dotLChunkFns : List Fn := [{ fnDoubleBump with name := "bad.L0" }]
splice_module_hints dotLChunkHints armIsa armLegalTarget dotLChunkFns
splice_chunk_literals dotLChunkCode dotLChunkBounds dotLChunkSigs
  armIsa armLegalTarget armFrame.raBytes
  (chunk1Sigs ++ []) [] 0 dotLChunkFns dotLChunkHints

theorem dotLChunk_cm :
    compileModule armTarget.toIsa armLegalTarget armTarget.frame.raBytes
      (chunk1Compiled.sigBounds ++ []) [] 0 dotLChunkFns dotLChunkHints =
      .ok (dotLChunkCode, dotLChunkBounds) := by
  t_kernel_rfl

theorem dotLChunk_meta :
    checkCompileLitWithLabels armTarget.frame.label armLayout.labelsNodup armLayout.progSmall
      dotLChunkCode dotLChunkBounds (dotLChunkFns.map Fn.name) [] 2048 = true := by
  t_kernel_rfl

def dotLChunkCompiled :
    Compiled armTarget armLegalTarget (chunk1Compiled.sigBounds ++ []) [] 0
      dotLChunkFns dotLChunkHints 2048 :=
  compileCheckedLitWithLabels armTarget armLayout armLegalTarget
    (chunk1Compiled.sigBounds ++ []) [] 0 dotLChunkFns dotLChunkHints 2048
    dotLChunkCode dotLChunkBounds dotLChunk_cm dotLChunk_meta

theorem link_dotL_name_rejected :
    checkLink armLayout chunk1Compiled dotLChunkCompiled = false := by
  t_kernel_rfl

theorem link_bad_bound_rejected :
    checkLinkList armLayout []
      [ ⟨[], chunk1Fns, chunk1Hints, 2048, chunk1Compiled⟩,
        ⟨badBumpExt (chunk1Compiled.bound "bump"),
          chunk2Fns, chunk2Hints, 2048,
          compileChecked armTarget armLayout armLegalTarget armLabelClean
            (badBumpExt (chunk1Compiled.bound "bump")) [] 0
            chunk2Fns chunk2Hints 2048 (by t_kernel_rfl)⟩ ] = false := by
  t_kernel_rfl

/-! ## 5. Axiom Audit -/

#assert_std3 twoChunk_link_check
#assert_std3 link_labels_ok
#assert_std3 twoChunk_doubleBump_fnSpec
#assert_std3 threeChunk_link_check
#assert_std3 list_labels_ok
#assert_std3 threeChunk_top_fnSpec
#assert_std3 link_dup_name_rejected
#assert_std3 link_dotL_name_rejected
#assert_std3 link_bad_bound_rejected

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``twoChunk_run_ret1_sep, ``threeChunk_run_ret1_sep]
end LeanQbeTest.T.MainLinkArm64Test
