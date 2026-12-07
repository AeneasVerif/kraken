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
meta import LeanQbe.T.Native.Std3Guard

/-!
# SysV x86-64 Compilation & Host-Free `byteSem` Suite for Hare Compiler

Single-architecture M6 leaf test (`0` Arm64/AArch64 imports, `<= std3`, `0` sorry, `0` unsafe):
1. Architecture-isolation guard (`0` `Kraken.AArch64` / `LeanQbe.T.Arm64` imports).
2. Kernel-checked SysV x86-64 `checkCompile` via `splice_module_hints` on compiled Hare Core
   modules (including `exits := ["hare_abort"]`): 3-function `harePipelineMod.toT`, `sliceSumFn`,
   `deferScopedYieldFn`, `shlSignedFn`, `checkedDivFn`, and `iterCountdownFn`.
3. Closed, host-free SysV x86-64 `Amd64.Native.byteSem` `Realization` via `qbe_realize` on
   compiled Hare `hareCount64Fn` (`forIter` + `done` + `break` + `else`), proving
   `CodeImage.Returns` under `byteSem` for both normal `done → else` (`1006#64`) and early
   `break` (`3#64`).
4. `#assert_std3` on every headline x86-64 theorem.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.HareCompileX64Test

open LeanQbe.T (checkCompile)
open LeanQbe.T.Native
open LeanQbe.T.Amd64
open LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Frontend.Hare
open LeanQbeTest.T.HareCompileFixture

-- Arch-isolation guard: zero AArch64 / Arm64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arm := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arm.isEmpty then
    throwError "HareCompileX64Test leaked Arm64 imports: {arm.toList}"

/-! ## 1. Spliced Literal Hints & SysV x86-64 `checkCompile` (`exits := ["hare_abort"]`) -/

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
    checkCompile x64Target x64Layout x64LegalTarget [] [hareAbortSym] 0
      harePipelineTMod.fns x64PipelineHints 2048 = true := by
  t_kernel_rfl

theorem x64_checkCompile_deferNeverCall :
    checkCompile x64Target x64Layout x64LegalTarget [] [hareAbortSym] 0
      deferNeverCallTMod.fns x64DeferNeverHints 2048 = true := by
  t_kernel_rfl

theorem x64_checkCompile_sliceStoreOobBeforeRhs :
    checkCompile x64Target x64Layout x64LegalTarget [] [hareAbortSym] 0
      sliceStoreOobBeforeRhsMod.fns x64SliceStoreOobHints 2048 = true := by
  t_kernel_rfl

theorem x64_checkCompile_runeRoundTripStore :
    checkCompile x64Target x64Layout x64LegalTarget [] [hareAbortSym] 0
      runeRoundTripStoreMod.fns x64RuneStoreHints 2048 = true := by
  t_kernel_rfl

theorem x64_checkCompile_uintptrToPtr :
    checkCompile x64Target x64Layout x64LegalTarget [] [hareAbortSym] 0
      uintptrToPtrMod.fns x64UintptrToPtrHints 2048 = true := by
  t_kernel_rfl

theorem x64_checkCompile_sliceSum :
    checkCompile x64Target x64Layout x64LegalTarget [] [hareAbortSym] 0
      sliceSumMod.fns x64SliceSumHints 2048 = true := by
  t_kernel_rfl

theorem x64_checkCompile_deferScopedYield :
    checkCompile x64Target x64Layout x64LegalTarget [] [hareAbortSym] 0
      deferScopedYieldMod.fns x64DeferYieldHints 2048 = true := by
  t_kernel_rfl

theorem x64_checkCompile_shlSigned :
    checkCompile x64Target x64Layout x64LegalTarget [] [hareAbortSym] 0
      shlSignedMod.fns x64ShlSignedHints 2048 = true := by
  t_kernel_rfl

theorem x64_checkCompile_checkedDiv :
    checkCompile x64Target x64Layout x64LegalTarget [] [hareAbortSym] 0
      checkedDivMod.fns x64CheckedDivHints 2048 = true := by
  t_kernel_rfl

theorem x64_checkCompile_iterCountdown :
    checkCompile x64Target x64Layout x64LegalTarget [] [hareAbortSym] 0
      iterCountdownMod.fns x64IterHints 2048 = true := by
  t_kernel_rfl

/-! ## 2. Closed Host-Free SysV x86-64 `byteSem` Realization of Compiled Hare Code -/

qbe_realize hareCount64Unit exports ["hare_count"] (name := hareCount64X64)

theorem hareCount64_x64_byteSem_spec_done :
    hareCount64X64Img.Spec byteSem (hareCount64Dom 3 99) "hare_count"
      (hareCount64Abi 3 99) (fun _ obs => obs.rc = 1006#64) :=
  hareCount64X64Real.lift List.mem_cons_self (hareCount64_callSpec hareCount64Fn_done_wp)

theorem hareCount64_x64_byteSem_done :
    ∃ obs, hareCount64X64Img.Returns byteSem "hare_count"
      (hareCount64Abi 3 99) #[] obs ∧ obs.rc = 1006#64 := by
  have hdom : hareCount64DoneProc.dom #[] = true := by decide
  obtain ⟨obs, hret, _, hpost⟩ :=
    hareCount64X64Real.exists_returns (P := hareCount64DoneProc) List.mem_cons_self hdom
  exact ⟨obs, hret, hpost⟩

theorem hareCount64_x64_byteSem_break :
    ∃ obs, hareCount64X64Img.Returns byteSem "hare_count"
      (hareCount64Abi 3 2) #[] obs ∧ obs.rc = 3#64 := by
  have hdom : hareCount64BreakProc.dom #[] = true := by decide
  obtain ⟨obs, hret, _, hpost⟩ :=
    hareCount64X64Real.exists_returns (P := hareCount64BreakProc) List.mem_cons_self hdom
  exact ⟨obs, hret, hpost⟩

/-! ## 3. Kernel `#assert_std3` Axiom Audit (`<= std3`, `0` sorry, `0` unsafe) -/

#assert_std3 LeanQbeTest.T.HareCompileX64Test.x64_checkCompile_harePipeline
#assert_std3 LeanQbeTest.T.HareCompileX64Test.x64_checkCompile_deferNeverCall
#assert_std3 LeanQbeTest.T.HareCompileX64Test.x64_checkCompile_sliceStoreOobBeforeRhs
#assert_std3 LeanQbeTest.T.HareCompileX64Test.x64_checkCompile_runeRoundTripStore
#assert_std3 LeanQbeTest.T.HareCompileX64Test.x64_checkCompile_uintptrToPtr
#assert_std3 LeanQbeTest.T.HareCompileX64Test.x64_checkCompile_sliceSum
#assert_std3 LeanQbeTest.T.HareCompileX64Test.x64_checkCompile_deferScopedYield
#assert_std3 LeanQbeTest.T.HareCompileX64Test.x64_checkCompile_shlSigned
#assert_std3 LeanQbeTest.T.HareCompileX64Test.x64_checkCompile_checkedDiv
#assert_std3 LeanQbeTest.T.HareCompileX64Test.x64_checkCompile_iterCountdown
#assert_std3 LeanQbeTest.T.HareCompileX64Test.hareCount64_x64_byteSem_spec_done
#assert_std3 LeanQbeTest.T.HareCompileX64Test.hareCount64_x64_byteSem_done
#assert_std3 LeanQbeTest.T.HareCompileX64Test.hareCount64_x64_byteSem_break

end LeanQbeTest.T.HareCompileX64Test
