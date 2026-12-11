/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.Examples.NativeNumOptCheckerImg
public import LeanQbe.T.Examples.NumOpt.Proc
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free x86-64 `byteSem` Realization of `bwenCheckerUnit` (`39` fns)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0` `sorry`:
- `bwenCheckerReal : Realization byteSem bwenCheckerUnit` (`@[native_realization]`, auto-discovered
  by `LeanQbe.Attest.runExec` under `Tier1.Host.X64`).
- `bwenCheckerX64_spec` / `bwenCheckerOutX64_spec`: closed host-free x86-64 `CodeImage.Spec`
  under `byteSem`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOptChecker

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeNumOpt
open LeanQbe.T.Examples.NumOpt

public theorem bwenCheckerImg_ok : ImageOk bwenCheckerImg ["bwen_check_bytes"] :=
  ImageOk.of_checkValidNat bwenCheckerImg.valid

/-- Closed host-free x86-64 `byteSem` realization of `bwenCheckerUnit` (`39` fns, `abiClean`,
`<= std3`, `@[expose]` for `runExec` discovery). -/
@[expose, native_realization] public noncomputable def bwenCheckerReal :
    Realization byteSem bwenCheckerUnit :=
  realizeLinked_inlinePlan bwenCheckerUnit numOptInlPlan bwenCheckerCert (by decide)
    bwenCheckerImg ["bwen_check_bytes"] bwenCheckerImg_ok
    bwenCheckerImg.hostOf bwenCheckerImg.loaded bwenChecker_abiClean bwenChecker_noBareRelLabel

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for zero-copyback `bwen_check_bytes`. -/
public theorem bwenCheckerX64_spec (workLen : Nat) :
    bwenCheckerImg.Spec byteSem (bwenCheckerDom workLen) "bwen_check_bytes"
      (bwenCheckerAbi workLen) bwenCheckerPost :=
  bwenCheckerReal.lift List.mem_cons_self (bwenChecker_callSpec workLen)

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for header-readback `bwen_check_bytes`. -/
public theorem bwenCheckerOutX64_spec (workLen : Nat) (outLen : Nat := 64)
    (hout : outLen ≤ workLen := by omega) :
    bwenCheckerImg.Spec byteSem (bwenCheckerOutDom workLen outLen) "bwen_check_bytes"
      (bwenCheckerOutAbi workLen outLen) (bwenCheckerOutPost outLen) :=
  bwenCheckerReal.lift List.mem_cons_self (bwenCheckerOut_callSpec workLen outLen hout)

#assert_std3 bwenCheckerReal
#assert_std3 bwenCheckerX64_spec
#assert_std3 bwenCheckerOutX64_spec

end LeanQbe.T.Amd64.Examples.NativeNumOptChecker
