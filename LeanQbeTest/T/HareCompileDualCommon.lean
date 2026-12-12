/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainLemmas
public import LeanQbe.T.Native.Portable
public import LeanQbeTest.T.HareCompileFixture
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared Arch-Free `checkCompile` & `Realization` Helpers (`HareCompileDualCommon`)

Architecture-neutral (`0` Amd64/Arm64/Kraken ISA imports, `<= std3`) `hareCheckCompile` helper and
generic `Realization` `Spec` / `Returns` corollaries shared by `HareCompile{X64,Arm64}Test`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.HareCompileDualCommon

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Frontend.Hare LeanQbeTest.T.HareCompileFixture

@[expose] public def hareCheckCompile (T : Target) (L : TargetLayout T) (lt : LegalTarget)
    (fs : List Fn) (hs : List T.toIsa.Hints) : Bool :=
  checkCompile T L lt [] [hareAbortSym] 0 fs hs 2048

public section

theorem hareCount64_doneDom_ok : hareCount64DoneProc.dom #[] = true := by decide
theorem hareCount64_breakDom_ok : hareCount64BreakProc.dom #[] = true := by decide

theorem hareCount64_byteSem_spec_done_of {sem : NativeSem}
    (R : Realization sem hareCount64Unit) (hExp : "hare_count" ∈ R.exports) :
    R.image.Spec sem (hareCount64Dom 3 99) "hare_count"
      (hareCount64Abi 3 99) (fun _ obs => obs.rc = 1006#64) :=
  R.lift hExp (hareCount64_callSpec hareCount64Fn_done_wp)

theorem hareCount64_byteSem_done_of {sem : NativeSem}
    (R : Realization sem hareCount64Unit) (hExp : "hare_count" ∈ R.exports) :
    ∃ obs, R.image.Returns sem "hare_count" (hareCount64Abi 3 99) #[] obs ∧ obs.rc = 1006#64 :=
  let ⟨obs, hret, _, hpost⟩ := R.exists_returns (P := hareCount64DoneProc) hExp
    hareCount64_doneDom_ok
  ⟨obs, hret, hpost⟩

theorem hareCount64_byteSem_break_of {sem : NativeSem}
    (R : Realization sem hareCount64Unit) (hExp : "hare_count" ∈ R.exports) :
    ∃ obs, R.image.Returns sem "hare_count" (hareCount64Abi 3 2) #[] obs ∧ obs.rc = 3#64 :=
  let ⟨obs, hret, _, hpost⟩ := R.exists_returns (P := hareCount64BreakProc) hExp
    hareCount64_breakDom_ok
  ⟨obs, hret, hpost⟩

#assert_std3 hareCount64_byteSem_spec_done_of
#assert_std3 hareCount64_byteSem_done_of
#assert_std3 hareCount64_byteSem_break_of

end
end LeanQbeTest.T.HareCompileDualCommon
