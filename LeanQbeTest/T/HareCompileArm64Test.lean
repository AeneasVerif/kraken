/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.HareCompileFixture
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainSplice
import LeanQbe.T.MainCertSeg
import LeanQbe.T.Native.ExecConfig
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
meta import LeanQbe.T.Native.Std3Guard

/-!
# AAPCS64 AArch64 Compilation & Host-Free `byteSem` Suite for Hare Compiler

Single-architecture M6 leaf test (`0` X64/Amd64 imports, `<= std3`, `0` sorry, `0` unsafe):
1. Architecture-isolation guard (`0` `Kraken.X64` / `LeanQbe.T.Amd64` imports).
2. Kernel-checked AAPCS64 AArch64 `checkCompile` via `splice_module_hints` on compiled Hare Core
   modules (including `exits := ["hare_abort"]`): 3-function `harePipelineMod.toT`, `sliceSumFn`,
   `deferScopedYieldFn`, `shlSignedFn`, `checkedDivFn`, and `iterCountdownFn`.
3. Closed, host-free AAPCS64 AArch64 `Arm64.Native.byteSem` `Realization` via `qbe_realize` on
   compiled Hare `hareCount64Fn` (`forIter` + `done` + `break` + `else`), proving
   `CodeImage.Returns` under `byteSem` for both normal `done → else` (`1006#64`) and early
   `break` (`3#64`).
4. `#assert_std3` on every headline AArch64 theorem.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.HareCompileArm64Test

open LeanQbe.T (checkCompile)
open LeanQbe.T.Native
open LeanQbe.T.Arm64
open LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Native
open LeanQbe.T.Frontend.Hare
open LeanQbeTest.T.HareCompileFixture

-- Arch-isolation guard: zero X64 / Amd64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let x64 := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64"
  if !x64.isEmpty then
    throwError "HareCompileArm64Test leaked X64 imports: {x64.toList}"

/-! ## 1. Spliced Literal Hints & AAPCS64 AArch64 `checkCompile` (`exits := ["hare_abort"]`) -/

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
    checkCompile armTarget armLayout armLegalTarget [] [hareAbortSym] 0
      harePipelineTMod.fns armPipelineHints 2048 = true := by
  t_kernel_rfl

theorem arm64_checkCompile_deferNeverCall :
    checkCompile armTarget armLayout armLegalTarget [] [hareAbortSym] 0
      deferNeverCallTMod.fns armDeferNeverHints 2048 = true := by
  t_kernel_rfl

theorem arm64_checkCompile_sliceStoreOobBeforeRhs :
    checkCompile armTarget armLayout armLegalTarget [] [hareAbortSym] 0
      sliceStoreOobBeforeRhsMod.fns armSliceStoreOobHints 2048 = true := by
  t_kernel_rfl

theorem arm64_checkCompile_runeRoundTripStore :
    checkCompile armTarget armLayout armLegalTarget [] [hareAbortSym] 0
      runeRoundTripStoreMod.fns armRuneStoreHints 2048 = true := by
  t_kernel_rfl

theorem arm64_checkCompile_uintptrToPtr :
    checkCompile armTarget armLayout armLegalTarget [] [hareAbortSym] 0
      uintptrToPtrMod.fns armUintptrToPtrHints 2048 = true := by
  t_kernel_rfl

theorem arm64_checkCompile_sliceSum :
    checkCompile armTarget armLayout armLegalTarget [] [hareAbortSym] 0
      sliceSumMod.fns armSliceSumHints 2048 = true := by
  t_kernel_rfl

theorem arm64_checkCompile_deferScopedYield :
    checkCompile armTarget armLayout armLegalTarget [] [hareAbortSym] 0
      deferScopedYieldMod.fns armDeferYieldHints 2048 = true := by
  t_kernel_rfl

theorem arm64_checkCompile_shlSigned :
    checkCompile armTarget armLayout armLegalTarget [] [hareAbortSym] 0
      shlSignedMod.fns armShlSignedHints 2048 = true := by
  t_kernel_rfl

theorem arm64_checkCompile_checkedDiv :
    checkCompile armTarget armLayout armLegalTarget [] [hareAbortSym] 0
      checkedDivMod.fns armCheckedDivHints 2048 = true := by
  t_kernel_rfl

theorem arm64_checkCompile_iterCountdown :
    checkCompile armTarget armLayout armLegalTarget [] [hareAbortSym] 0
      iterCountdownMod.fns armIterHints 2048 = true := by
  t_kernel_rfl

/-! ## 2. Closed Host-Free AAPCS64 AArch64 `byteSem` Realization of Compiled Hare Code -/

qbe_realize hareCount64Unit exports ["hare_count"] (name := hareCount64Arm64)

theorem hareCount64_arm64_byteSem_spec_done :
    hareCount64Arm64Img.image.Spec byteSem (hareCount64Dom 3 99) "hare_count"
      (hareCount64Abi 3 99) (fun _ obs => obs.rc = 1006#64) :=
  hareCount64Arm64Real.lift List.mem_cons_self (hareCount64_callSpec hareCount64Fn_done_wp)

theorem hareCount64_arm64_byteSem_done :
    ∃ obs, hareCount64Arm64Img.image.Returns byteSem "hare_count"
      (hareCount64Abi 3 99) #[] obs ∧ obs.rc = 1006#64 := by
  have hdom : hareCount64DoneProc.dom #[] = true := by decide
  obtain ⟨obs, hret, _, hpost⟩ :=
    hareCount64Arm64Real.exists_returns (P := hareCount64DoneProc) List.mem_cons_self hdom
  exact ⟨obs, hret, hpost⟩

theorem hareCount64_arm64_byteSem_break :
    ∃ obs, hareCount64Arm64Img.image.Returns byteSem "hare_count"
      (hareCount64Abi 3 2) #[] obs ∧ obs.rc = 3#64 := by
  have hdom : hareCount64BreakProc.dom #[] = true := by decide
  obtain ⟨obs, hret, _, hpost⟩ :=
    hareCount64Arm64Real.exists_returns (P := hareCount64BreakProc) List.mem_cons_self hdom
  exact ⟨obs, hret, hpost⟩

/-! ## 3. Kernel `#assert_std3` Axiom Audit (`<= std3`, `0` sorry, `0` unsafe) -/

#assert_std3 LeanQbeTest.T.HareCompileArm64Test.arm64_checkCompile_harePipeline
#assert_std3 LeanQbeTest.T.HareCompileArm64Test.arm64_checkCompile_deferNeverCall
#assert_std3 LeanQbeTest.T.HareCompileArm64Test.arm64_checkCompile_sliceStoreOobBeforeRhs
#assert_std3 LeanQbeTest.T.HareCompileArm64Test.arm64_checkCompile_runeRoundTripStore
#assert_std3 LeanQbeTest.T.HareCompileArm64Test.arm64_checkCompile_uintptrToPtr
#assert_std3 LeanQbeTest.T.HareCompileArm64Test.arm64_checkCompile_sliceSum
#assert_std3 LeanQbeTest.T.HareCompileArm64Test.arm64_checkCompile_deferScopedYield
#assert_std3 LeanQbeTest.T.HareCompileArm64Test.arm64_checkCompile_shlSigned
#assert_std3 LeanQbeTest.T.HareCompileArm64Test.arm64_checkCompile_checkedDiv
#assert_std3 LeanQbeTest.T.HareCompileArm64Test.arm64_checkCompile_iterCountdown
#assert_std3 LeanQbeTest.T.HareCompileArm64Test.hareCount64_arm64_byteSem_spec_done
#assert_std3 LeanQbeTest.T.HareCompileArm64Test.hareCount64_arm64_byteSem_done
#assert_std3 LeanQbeTest.T.HareCompileArm64Test.hareCount64_arm64_byteSem_break

end LeanQbeTest.T.HareCompileArm64Test
