/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.HareCompileDualCommon
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainSplice
import LeanQbe.T.MainCertSeg
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.Native.RealizeElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.MainSplice
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.Native.RealizeElab
meta import LeanQbeTest.T.HareCompileFixture
meta import LeanQbeTest.T.HareCompileDualCommon
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbe.T.Native.Std3Guard

/-!
# SysV x86-64 Compilation & Host-Free `byteSem` Suite for Hare Compiler (`HareCompileX64Test`)

Single-architecture M6 leaf test (`0` Arm64/AArch64 imports, `<= std3`, `0` sorry, `0` unsafe).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.HareCompileX64Test

open LeanQbe.T.Native LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbeTest.T.HareCompileFixture LeanQbeTest.T.HareCompileDualCommon

#eval show Lean.CoreM Unit from do
  LeanQbeTest.T.Common.AxiomAudit.checkNoForbiddenMods "HareCompileX64Test"
    (← Lean.getEnv).allImportedModuleNames LeanQbeTest.T.Common.AxiomAudit.isForbiddenArmMod

splice_module_hints x64PipelineHints (x64Target.toIsa) x64LegalTarget harePipelineTMod.fns
splice_module_hints x64DeferNeverHints (x64Target.toIsa) x64LegalTarget deferNeverCallTMod.fns
splice_module_hints x64SliceStoreOobHints (x64Target.toIsa) x64LegalTarget
  sliceStoreOobBeforeRhsMod.fns
splice_module_hints x64RuneStoreHints (x64Target.toIsa) x64LegalTarget runeRoundTripStoreMod.fns
splice_module_hints x64UintptrToPtrHints (x64Target.toIsa) x64LegalTarget uintptrToPtrMod.fns
splice_module_hints x64SliceSumHints (x64Target.toIsa) x64LegalTarget sliceSumMod.fns
splice_module_hints x64DeferYieldHints (x64Target.toIsa) x64LegalTarget deferScopedYieldMod.fns
splice_module_hints x64ShlSignedHints (x64Target.toIsa) x64LegalTarget shlSignedMod.fns
splice_module_hints x64CheckedDivHints (x64Target.toIsa) x64LegalTarget checkedDivMod.fns
splice_module_hints x64IterHints (x64Target.toIsa) x64LegalTarget iterCountdownMod.fns

theorem x64_checkCompile_harePipeline :
    hareCheckCompile x64Target x64Layout x64LegalTarget harePipelineTMod.fns x64PipelineHints =
      true := by t_kernel_rfl
theorem x64_checkCompile_deferNeverCall :
    hareCheckCompile x64Target x64Layout x64LegalTarget deferNeverCallTMod.fns x64DeferNeverHints =
      true := by t_kernel_rfl
theorem x64_checkCompile_sliceStoreOobBeforeRhs :
    hareCheckCompile x64Target x64Layout x64LegalTarget
      sliceStoreOobBeforeRhsMod.fns x64SliceStoreOobHints = true := by t_kernel_rfl
theorem x64_checkCompile_runeRoundTripStore :
    hareCheckCompile x64Target x64Layout x64LegalTarget
      runeRoundTripStoreMod.fns x64RuneStoreHints = true := by t_kernel_rfl
theorem x64_checkCompile_uintptrToPtr :
    hareCheckCompile x64Target x64Layout x64LegalTarget uintptrToPtrMod.fns x64UintptrToPtrHints =
      true := by t_kernel_rfl
theorem x64_checkCompile_sliceSum :
    hareCheckCompile x64Target x64Layout x64LegalTarget sliceSumMod.fns x64SliceSumHints =
      true := by t_kernel_rfl
theorem x64_checkCompile_deferScopedYield :
    hareCheckCompile x64Target x64Layout x64LegalTarget
      deferScopedYieldMod.fns x64DeferYieldHints = true := by t_kernel_rfl
theorem x64_checkCompile_shlSigned :
    hareCheckCompile x64Target x64Layout x64LegalTarget shlSignedMod.fns x64ShlSignedHints =
      true := by t_kernel_rfl
theorem x64_checkCompile_checkedDiv :
    hareCheckCompile x64Target x64Layout x64LegalTarget checkedDivMod.fns x64CheckedDivHints =
      true := by t_kernel_rfl
theorem x64_checkCompile_iterCountdown :
    hareCheckCompile x64Target x64Layout x64LegalTarget iterCountdownMod.fns x64IterHints =
      true := by t_kernel_rfl

qbe_realize hareCount64Unit exports ["hare_count"] (name := hareCount64X64)

theorem hareCount64_x64_byteSem_spec_done :
    hareCount64X64Img.Spec byteSem (hareCount64Dom 3 99) "hare_count"
      (hareCount64Abi 3 99) (fun _ obs => obs.rc = 1006#64) :=
  hareCount64_byteSem_spec_done_of hareCount64X64Real List.mem_cons_self

theorem hareCount64_x64_byteSem_done :
    ∃ obs, hareCount64X64Img.Returns byteSem "hare_count"
      (hareCount64Abi 3 99) #[] obs ∧ obs.rc = 1006#64 :=
  hareCount64_byteSem_done_of hareCount64X64Real List.mem_cons_self

theorem hareCount64_x64_byteSem_break :
    ∃ obs, hareCount64X64Img.Returns byteSem "hare_count"
      (hareCount64Abi 3 2) #[] obs ∧ obs.rc = 3#64 :=
  hareCount64_byteSem_break_of hareCount64X64Real List.mem_cons_self

#assert_std3 x64_checkCompile_harePipeline
#assert_std3 x64_checkCompile_deferNeverCall
#assert_std3 x64_checkCompile_sliceStoreOobBeforeRhs
#assert_std3 x64_checkCompile_runeRoundTripStore
#assert_std3 x64_checkCompile_uintptrToPtr
#assert_std3 x64_checkCompile_sliceSum
#assert_std3 x64_checkCompile_deferScopedYield
#assert_std3 x64_checkCompile_shlSigned
#assert_std3 x64_checkCompile_checkedDiv
#assert_std3 x64_checkCompile_iterCountdown
#assert_std3 hareCount64_x64_byteSem_spec_done
#assert_std3 hareCount64_x64_byteSem_done
#assert_std3 hareCount64_x64_byteSem_break

end LeanQbeTest.T.HareCompileX64Test
