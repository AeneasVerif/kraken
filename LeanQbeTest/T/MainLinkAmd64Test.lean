module

public import LeanQbe.T.MainLink
import LeanQbe.T.MainLinkSplice
public import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.MainSplice
public import LeanQbe.T.Logic.MemLemmas
public import LeanQbeTest.T.MainLinkFixtures
public import LeanQbeTest.T.MainLinkDualCommon
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbeTest.T.MainLinkFixtures
meta import LeanQbeTest.T.MainLinkDualCommon
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Compositional Multi-Chunk Linking Test on SysV x64 (`MainLink` + `MainLinkSplice`)

Tests literal-backed `LeanQbe.T.MainLink` end-to-end on `x64Target` (`x64LegalTarget`,
`x64Layout`, `x64Init`):
1. Separately compiles `chunk1` (`bump`), `chunk2` (`doubleBump` calling `bump`), and `chunk3`
   (`top` calling `doubleBump`) via `splice_chunk_literals` + `t_kernel_rfl` (`compileCheckedLit`),
   plus a parallel-compiled `chunk2Par` taking a literal `ext` without referencing `chunk1Compiled`.
2. Links `chunk1` + `chunk2` via O(N) metadata-only `checkLink` (`t_kernel_rfl`, zero compiler
   re-evaluation on literal `code`/`bounds`) and `linkCompiled`, and links `[chunk1, chunk2Par,
   chunk3]` via `checkLinkList` (`t_kernel_rfl`) and `linkCompiledList`.
3. Derives closed `x64Init.run_ret1_sep` execution theorems over the linked hosts
   (`doubleBump(0x1000, 5) = 36`, `top(0x1000, 5) = 37`, updating `cell64 0x1000 21`) and verifies
   `linkCompiled_bound_right` / `linkCompiledList_bound`.
4. Negative metadata checks: duplicate chunk function names, exit-symbol collision, and mismatched
   callee stack bounds.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.MainLinkAmd64Test

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Amd64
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
    ∀ f ∈ twoChunkMod.fns, (f.earlyOpt).body.supportsSource x64LegalTarget = true :=
  twoChunkMod_supp_of x64LegalTarget (by t_kernel_rfl)

theorem threeChunkMod_supp :
    ∀ f ∈ threeChunkMod.fns, (f.earlyOpt).body.supportsSource x64LegalTarget = true :=
  threeChunkMod_supp_of x64LegalTarget (by t_kernel_rfl)

/-! ## 2. Literal-backed per-chunk compilation (`splice_chunk_literals` + `compileCheckedLit`) -/

splice_module_hints chunk1Hints x64Isa x64LegalTarget chunk1Fns
splice_module_hints chunk2Hints x64Isa x64LegalTarget chunk2Fns
splice_module_hints chunk3Hints x64Isa x64LegalTarget chunk3Fns

splice_chunk_literals chunk1Code chunk1Bounds chunk1Sigs
  x64Isa x64LegalTarget x64Frame.raBytes [] [] 0 chunk1Fns chunk1Hints

theorem chunk1_cm :
    compileModule x64Target.toIsa x64LegalTarget x64Target.frame.raBytes
      [] [] 0 chunk1Fns chunk1Hints = .ok (chunk1Code, chunk1Bounds) := by
  t_kernel_rfl

theorem chunk1_meta :
    checkCompileLit x64Target.frame.label x64Layout.progSmall
      chunk1Code chunk1Bounds (chunk1Fns.map Fn.name) [] 2048 = true := by
  t_kernel_rfl

@[expose]
def chunk1Compiled : Compiled x64Target x64LegalTarget [] [] 0 chunk1Fns chunk1Hints 2048 :=
  compileCheckedLit x64Target x64Layout x64LegalTarget x64LabelClean
    [] [] 0 chunk1Fns chunk1Hints 2048 chunk1Code chunk1Bounds chunk1_cm chunk1_meta

splice_chunk_literals chunk2Code chunk2Bounds chunk2Sigs
  x64Isa x64LegalTarget x64Frame.raBytes
  (chunk1Sigs ++ []) [] 0 chunk2Fns chunk2Hints

theorem chunk2_cm :
    compileModule x64Target.toIsa x64LegalTarget x64Target.frame.raBytes
      (chunk1Compiled.sigBounds ++ []) [] 0 chunk2Fns chunk2Hints =
      .ok (chunk2Code, chunk2Bounds) := by
  t_kernel_rfl

theorem chunk2_meta :
    checkCompileLit x64Target.frame.label x64Layout.progSmall
      chunk2Code chunk2Bounds (chunk2Fns.map Fn.name) [] 2048 = true := by
  t_kernel_rfl

@[expose] def chunk2Compiled :
    Compiled x64Target x64LegalTarget (chunk1Compiled.sigBounds ++ []) [] 0
      chunk2Fns chunk2Hints 2048 :=
  compileCheckedLit x64Target x64Layout x64LegalTarget x64LabelClean
    (chunk1Compiled.sigBounds ++ []) [] 0 chunk2Fns chunk2Hints 2048
    chunk2Code chunk2Bounds chunk2_cm chunk2_meta

splice_chunk_literals chunk2ParCode chunk2ParBounds chunk2ParSigs
  x64Isa x64LegalTarget x64Frame.raBytes
  parBumpExt [] 0 chunk2Fns chunk2Hints

theorem chunk2Par_cm :
    compileModule x64Target.toIsa x64LegalTarget x64Target.frame.raBytes
      parBumpExt [] 0 chunk2Fns chunk2Hints = .ok (chunk2ParCode, chunk2ParBounds) := by
  t_kernel_rfl

theorem chunk2Par_meta :
    checkCompileLit x64Target.frame.label x64Layout.progSmall
      chunk2ParCode chunk2ParBounds (chunk2Fns.map Fn.name) [] 2048 = true := by
  t_kernel_rfl

@[expose] def chunk2ParCompiled :
    Compiled x64Target x64LegalTarget parBumpExt [] 0 chunk2Fns chunk2Hints 2048 :=
  compileCheckedLit x64Target x64Layout x64LegalTarget x64LabelClean
    parBumpExt [] 0 chunk2Fns chunk2Hints 2048 chunk2ParCode chunk2ParBounds
    chunk2Par_cm chunk2Par_meta

splice_chunk_literals chunk3Code chunk3Bounds chunk3Sigs
  x64Isa x64LegalTarget x64Frame.raBytes
  (chunk2ParSigs ++ chunk1Sigs) [] 0 chunk3Fns chunk3Hints

theorem chunk3_cm :
    compileModule x64Target.toIsa x64LegalTarget x64Target.frame.raBytes
      (chunk2ParSigs ++ chunk1Sigs) [] 0 chunk3Fns chunk3Hints =
      .ok (chunk3Code, chunk3Bounds) := by
  t_kernel_rfl

theorem chunk3_meta :
    checkCompileLit x64Target.frame.label x64Layout.progSmall
      chunk3Code chunk3Bounds (chunk3Fns.map Fn.name) [] 2048 = true := by
  t_kernel_rfl

@[expose] def chunk3Compiled :
    Compiled x64Target x64LegalTarget
      (chunk2ParSigs ++ chunk1Sigs) [] 0
      chunk3Fns chunk3Hints 2048 :=
  compileCheckedLit x64Target x64Layout x64LegalTarget x64LabelClean
    (chunk2ParSigs ++ chunk1Sigs) [] 0
    chunk3Fns chunk3Hints 2048 chunk3Code chunk3Bounds chunk3_cm chunk3_meta

/-! ## 3. Metadata-only linking (`checkLink` / `checkLinkList`) & `run_ret1_sep` -/

theorem twoChunk_link_check : checkLink x64Layout chunk1Compiled chunk2Compiled = true := by
  t_kernel_rfl

def twoChunkLinked :
    Compiled x64Target x64LegalTarget [] [] 0
      (chunk1Fns ++ chunk2Fns) (chunk1Hints ++ chunk2Hints) (Nat.max 2048 2048) :=
  linkCompiled x64Layout x64LabelClean chunk1Compiled chunk2Compiled twoChunk_link_check

theorem twoChunk_bound_eq :
    twoChunkLinked.bound "bump" = chunk1Compiled.bound "bump" ∧
      twoChunkLinked.bound "doubleBump" = chunk2Compiled.bound "doubleBump" :=
  ⟨linkCompiled_bound_left chunk1Compiled chunk2Compiled twoChunk_link_check
    (by simp [chunk1Fns, fnBump]),
   linkCompiled_bound_right chunk1Compiled chunk2Compiled twoChunk_link_check
    (by simp [chunk2Fns, fnDoubleBump])⟩

theorem twoChunk_doubleBump_fnSpec :
    x64Target.Defined twoChunkLinked.host "doubleBump" ∧
      x64Target.FnSpec twoChunkLinked.host "doubleBump" doubleBumpSpec
        (twoChunkLinked.bound "doubleBump") 0 :=
  twoChunk_doubleBump_fnSpec_of x64LabelClean chunk1Compiled chunk2Compiled
    twoChunk_link_check twoChunkMod_supp

theorem twoChunk_run_ret1_sep : LinkedRunRet1Sep x64Init twoChunkLinked "doubleBump" 36#64 :=
  twoChunk_run_ret1_sep_of x64Init twoChunkLinked twoChunk_doubleBump_fnSpec.2 rfl (by decide)

def threeChunks : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  mkThreeChunks chunk1Compiled chunk2ParCompiled chunk3Compiled

theorem threeChunk_link_check : checkLinkList x64Layout [] threeChunks = true := by
  t_kernel_rfl

def threeChunkLinked :
    Compiled x64Target x64LegalTarget [] [] 0
      (chunksFns threeChunks) (chunksHints threeChunks) (chunksMaxBound threeChunks) :=
  linkCompiledList x64Layout x64LabelClean [] threeChunks threeChunk_link_check

theorem threeChunk_top_bound_eq :
    threeChunkLinked.bound "top" = chunk3Compiled.bound "top" :=
  linkCompiledList_bound threeChunk_link_check
    (c := ⟨chunk2ParSigs ++ chunk1Sigs, chunk3Fns, chunk3Hints, 2048, chunk3Compiled⟩)
    (by simp [threeChunks, mkThreeChunks]) (by simp [chunk3Fns, fnTop])

theorem threeChunk_top_fnSpec :
    x64Target.Defined threeChunkLinked.host "top" ∧
      x64Target.FnSpec threeChunkLinked.host "top" topSpec (threeChunkLinked.bound "top") 0 :=
  threeChunk_top_fnSpec_of x64LabelClean threeChunks threeChunk_link_check rfl threeChunkMod_supp

theorem threeChunk_run_ret1_sep : LinkedRunRet1Sep x64Init threeChunkLinked "top" 37#64 :=
  threeChunk_run_ret1_sep_of x64Init threeChunkLinked threeChunk_top_fnSpec.2 rfl
    (by simp [threeChunks, mkThreeChunks, chunksMaxBound])

/-! ## 4. Negative metadata checks (duplicate name, exit collision, bound mismatch) -/

splice_module_hints dupChunkHints x64Isa x64LegalTarget dupChunkFns
splice_chunk_literals dupChunkCode dupChunkBounds dupChunkSigs
  x64Isa x64LegalTarget x64Frame.raBytes
  (chunk1Sigs ++ []) [] 0 dupChunkFns dupChunkHints

def dupChunkCompiled :
    Compiled x64Target x64LegalTarget (chunk1Compiled.sigBounds ++ []) [] 0
      dupChunkFns dupChunkHints 2048 :=
  compileCheckedLit x64Target x64Layout x64LegalTarget x64LabelClean
    (chunk1Compiled.sigBounds ++ []) [] 0 dupChunkFns dupChunkHints 2048
    dupChunkCode dupChunkBounds (by t_kernel_rfl) (by t_kernel_rfl)

theorem link_dup_name_rejected :
    checkLink x64Layout chunk1Compiled dupChunkCompiled = false := by
  t_kernel_rfl

theorem exit_collision_rejected :
    checkCompileLit x64Target.frame.label x64Layout.progSmall
      chunk1Code chunk1Bounds (chunk1Fns.map Fn.name) ["bump"] 2048 = false := by
  t_kernel_rfl

theorem link_bad_bound_rejected :
    checkLinkList x64Layout []
      [ ⟨[], chunk1Fns, chunk1Hints, 2048, chunk1Compiled⟩,
        ⟨badBumpExt (chunk1Compiled.bound "bump"),
          chunk2Fns, chunk2Hints, 2048,
          compileChecked x64Target x64Layout x64LegalTarget x64LabelClean
            (badBumpExt (chunk1Compiled.bound "bump")) [] 0
            chunk2Fns chunk2Hints 2048 (by t_kernel_rfl)⟩ ] = false := by
  t_kernel_rfl

/-! ## 5. Axiom Audit -/

#assert_std3 LeanQbe.T.compileModule_mono_lookupBound
#assert_std3 LeanQbe.T.compileModule_append
#assert_std3 LeanQbe.T.compileCheckedLit
#assert_std3 LeanQbe.T.compileCheckedLitWithLabels
#assert_std3 LeanQbe.T.linkCompiled
#assert_std3 LeanQbe.T.linkCompiledList
#assert_std3 LeanQbe.T.linkCompiled_fnSpec
#assert_std3 LeanQbe.T.linkCompiledList_fnSpec
#assert_std3 twoChunk_link_check
#assert_std3 twoChunk_bound_eq
#assert_std3 twoChunk_doubleBump_fnSpec
#assert_std3 threeChunk_link_check
#assert_std3 threeChunk_top_bound_eq
#assert_std3 threeChunk_top_fnSpec
#assert_std3 link_dup_name_rejected
#assert_std3 exit_collision_rejected
#assert_std3 link_bad_bound_rejected

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``twoChunk_run_ret1_sep, ``threeChunk_run_ret1_sep]
end LeanQbeTest.T.MainLinkAmd64Test
