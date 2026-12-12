/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Native.Realize
public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.Flint.Proofs.CaCertModule
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Arm64.Native.RealizeElab
meta import Lean
meta import LeanQbe.T.Arm64.Native.RealizeElab
meta import LeanQbe.T.Examples.Flint.Proofs.CaCertModule

/-!
# Closed AArch64 `byteSem` Realization of Verified Calcium Checker (`NativeFlintCaCert`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`:
* `flintCaCertCert`: verified AAPCS64 compiler certificate for all `49` functions of
  `flintCaCertUnit.mod` (`30` `Std.BigNum` + `19` `Flint.CaCert`).
* `flintCaCertImg`: kernel-validated `Nat`-literal relocation-free `CodeImage` exporting
  `["flint_ca_cert_exec"]`.
* `@[native_realization] flintCaCertReal : Realization byteSem flintCaCertUnit`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeFlintCaCert

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Native

set_option maxRecDepth 2048 in
qbe_realize flintCaCertUnit
  exports ["flint_ca_cert_exec"]
  (name := flintCaCert) (chunkSize := 1) (staged := true) (imageShards := 16)

/-- Closed host-free AArch64 `CodeImage.Spec` for `flint_ca_cert_exec`. -/
public theorem flintCaCert_arm64_spec (scrLen : Nat := 131072) :
    flintCaCertImg.image.Spec byteSem (flintCaCertDom scrLen) "flint_ca_cert_exec"
      (flintCaCertAbi scrLen) flintCaCertPost :=
  flintCaCertReal.lift (by decide) (flintCaCert_callSpec scrLen)

end LeanQbe.T.Arm64.Examples.NativeFlintCaCert
