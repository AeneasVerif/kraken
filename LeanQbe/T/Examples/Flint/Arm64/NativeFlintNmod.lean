/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Native.Realize
public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.Flint.Proofs.Module
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Arm64.Native.RealizeElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Arm64.Native.RealizeElab
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Flint.Proofs.Module

/-!
# Closed AArch64 `byteSem` Realization of FLINT `ulong_extras + nmod + nmod_vec` (`NativeFlintNmod`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`:
* `flintNmodCert`: verified AAPCS64 compiler certificate for all `30` functions of
  `flintNmodUnit.mod`.
* `flintNmodImg`: kernel-validated `Nat`-literal relocation-free `CodeImage` exporting
  `["flint_nmod_exec"]`.
* `@[native_realization] flintNmodReal : Realization byteSem flintNmodUnit`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Arm64.NativeFlintNmod

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Native

qbe_realize flintNmodUnit exports ["flint_nmod_exec"] (name := flintNmod)

/-- Closed host-free AArch64 `CodeImage.Spec` for `flint_nmod_exec`. -/
public theorem flintNmod_arm64_spec (scrLen : Nat := 4096) :
    flintNmodImg.image.Spec byteSem (flintNmodDom scrLen) "flint_nmod_exec"
      (flintNmodAbi scrLen) flintNmodPost :=
  flintNmodReal.lift (by decide) (flintNmod_callSpec scrLen)

set_option maxHeartbeats 8000000 in
#assert_std3 flintNmodReal
set_option maxHeartbeats 8000000 in
#assert_std3 flintNmod_arm64_spec

end LeanQbe.T.Examples.Flint.Arm64.NativeFlintNmod
