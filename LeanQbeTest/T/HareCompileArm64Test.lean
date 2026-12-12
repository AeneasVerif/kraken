/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.HareCompileDualCommon
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainSplice
import LeanQbe.T.MainCertSeg
import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.Native.RealizeElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.MainSplice
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.Native.RealizeElab
meta import LeanQbeTest.T.HareCompileFixture
meta import LeanQbeTest.T.HareCompileDualCommon
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbe.T.Native.Std3Guard

/-!
# AAPCS64 AArch64 Compilation & Host-Free `byteSem` Suite for Hare Compiler (`HareCompileArm64Test`)

Single-architecture M6 leaf test (`0` X64/Amd64 imports, `<= std3`, `0` sorry, `0` unsafe).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.HareCompileArm64Test

open LeanQbe.T.Native LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native
open LeanQbeTest.T.HareCompileFixture LeanQbeTest.T.HareCompileDualCommon

#eval show Lean.CoreM Unit from do
  LeanQbeTest.T.Common.AxiomAudit.checkNoForbiddenMods "HareCompileArm64Test"
    (← Lean.getEnv).allImportedModuleNames LeanQbeTest.T.Common.AxiomAudit.isForbiddenX64Mod

splice_module_hints armPipelineHints (armTarget.toIsa) armLegalTarget harePipelineTMod.fns
splice_module_hints armDeferNeverHints (armTarget.toIsa) armLegalTarget deferNeverCallTMod.fns
splice_module_hints armSliceStoreOobHints (armTarget.toIsa) armLegalTarget
  sliceStoreOobBeforeRhsMod.fns
splice_module_hints armRuneStoreHints (armTarget.toIsa) armLegalTarget runeRoundTripStoreMod.fns
splice_module_hints armUintptrToPtrHints (armTarget.toIsa) armLegalTarget uintptrToPtrMod.fns
splice_module_hints armSliceSumHints (armTarget.toIsa) armLegalTarget sliceSumMod.fns
splice_module_hints armDeferYieldHints (armTarget.toIsa) armLegalTarget deferScopedYieldMod.fns
splice_module_hints armShlSignedHints (armTarget.toIsa) armLegalTarget shlSignedMod.fns
splice_module_hints armCheckedDivHints (armTarget.toIsa) armLegalTarget checkedDivMod.fns
splice_module_hints armIterHints (armTarget.toIsa) armLegalTarget iterCountdownMod.fns

theorem arm64_checkCompile_harePipeline :
    hareCheckCompile armTarget armLayout armLegalTarget harePipelineTMod.fns armPipelineHints =
      true := by t_kernel_rfl
theorem arm64_checkCompile_deferNeverCall :
    hareCheckCompile armTarget armLayout armLegalTarget deferNeverCallTMod.fns armDeferNeverHints =
      true := by t_kernel_rfl
theorem arm64_checkCompile_sliceStoreOobBeforeRhs :
    hareCheckCompile armTarget armLayout armLegalTarget
      sliceStoreOobBeforeRhsMod.fns armSliceStoreOobHints = true := by t_kernel_rfl
theorem arm64_checkCompile_runeRoundTripStore :
    hareCheckCompile armTarget armLayout armLegalTarget
      runeRoundTripStoreMod.fns armRuneStoreHints = true := by t_kernel_rfl
theorem arm64_checkCompile_uintptrToPtr :
    hareCheckCompile armTarget armLayout armLegalTarget uintptrToPtrMod.fns armUintptrToPtrHints =
      true := by t_kernel_rfl
theorem arm64_checkCompile_sliceSum :
    hareCheckCompile armTarget armLayout armLegalTarget sliceSumMod.fns armSliceSumHints =
      true := by t_kernel_rfl
theorem arm64_checkCompile_deferScopedYield :
    hareCheckCompile armTarget armLayout armLegalTarget
      deferScopedYieldMod.fns armDeferYieldHints = true := by t_kernel_rfl
theorem arm64_checkCompile_shlSigned :
    hareCheckCompile armTarget armLayout armLegalTarget shlSignedMod.fns armShlSignedHints =
      true := by t_kernel_rfl
theorem arm64_checkCompile_checkedDiv :
    hareCheckCompile armTarget armLayout armLegalTarget checkedDivMod.fns armCheckedDivHints =
      true := by t_kernel_rfl
theorem arm64_checkCompile_iterCountdown :
    hareCheckCompile armTarget armLayout armLegalTarget iterCountdownMod.fns armIterHints =
      true := by t_kernel_rfl

qbe_realize hareCount64Unit exports ["hare_count"] (name := hareCount64Arm64)

theorem hareCount64_arm64_byteSem_spec_done :
    hareCount64Arm64Img.image.Spec byteSem (hareCount64Dom 3 99) "hare_count"
      (hareCount64Abi 3 99) (fun _ obs => obs.rc = 1006#64) :=
  hareCount64_byteSem_spec_done_of hareCount64Arm64Real List.mem_cons_self

theorem hareCount64_arm64_byteSem_done :
    ∃ obs, hareCount64Arm64Img.image.Returns byteSem "hare_count"
      (hareCount64Abi 3 99) #[] obs ∧ obs.rc = 1006#64 :=
  hareCount64_byteSem_done_of hareCount64Arm64Real List.mem_cons_self

theorem hareCount64_arm64_byteSem_break :
    ∃ obs, hareCount64Arm64Img.image.Returns byteSem "hare_count"
      (hareCount64Abi 3 2) #[] obs ∧ obs.rc = 3#64 :=
  hareCount64_byteSem_break_of hareCount64Arm64Real List.mem_cons_self

#assert_std3 arm64_checkCompile_harePipeline
#assert_std3 arm64_checkCompile_deferNeverCall
#assert_std3 arm64_checkCompile_sliceStoreOobBeforeRhs
#assert_std3 arm64_checkCompile_runeRoundTripStore
#assert_std3 arm64_checkCompile_uintptrToPtr
#assert_std3 arm64_checkCompile_sliceSum
#assert_std3 arm64_checkCompile_deferScopedYield
#assert_std3 arm64_checkCompile_shlSigned
#assert_std3 arm64_checkCompile_checkedDiv
#assert_std3 arm64_checkCompile_iterCountdown
#assert_std3 hareCount64_arm64_byteSem_spec_done
#assert_std3 hareCount64_arm64_byteSem_done
#assert_std3 hareCount64_arm64_byteSem_break

end LeanQbeTest.T.HareCompileArm64Test
