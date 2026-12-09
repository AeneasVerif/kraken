/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.Cec.ElabAigNative.Cert
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Amd64.Native.RealizeElab
meta import Lean
meta import LeanQbe.T.Amd64.Native.RealizeElab
meta import LeanQbe.T.Examples.Cec.ElabAigNative.Cert

/-!
# Closed x86-64 Realization of `ELAG` v1 Lowering & `EMAP` v1 Miter-Linkage Checkers
(`LeanQbe.T.Amd64.Examples.NativeElabAig`)

Zero `hbuild` hypotheses, `0` Arm64 / `FastInterp` / `Kissat` imports, `<= std3`:
- `elabAigCert`: verified SysV x86-64 compiler certificate for all `17` functions of
  `elabAigUnit.mod`.
- `elabAigImg`: kernel-validated `Nat`-literal image exporting BOTH `elab_aig_check_bytes` and
  `elab_to_miter_check` in one single x86-64 image.
- `elabAigReal` (`elabAigRealX64`): closed host-free `@[native_realization]` serving both
  `elabAigCheckProc` and `elabToMiterCheckProc` directly via `LeanQbe.Attest.runExec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeElabAig

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Cec.ElabAigNative
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

qbe_realize elabAigUnit
  exports ["elab_aig_check_bytes", "elab_to_miter_check"]
  (name := elabAig) (chunkSize := 5) (imageShards := 2)

/-- Alias for `elabAigReal` matching the `*RealX64` naming convention. -/
public noncomputable abbrev elabAigRealX64 :
    Realization byteSem elabAigUnit :=
  elabAigReal

/-- Closed host-free x86-64 `CodeImage.Spec` for `elab_aig_check_bytes`. -/
public theorem elabAig_x64_spec :
    elabAigImg.Spec byteSem elabAigDom "elab_aig_check_bytes" elabAigAbi elabAigPost :=
  elabAigReal.lift (by decide) elabAig_callSpec

/-- Closed host-free x86-64 `CodeImage.Spec` for `elab_to_miter_check`. -/
public theorem elabToMiter_x64_spec :
    elabAigImg.Spec byteSem elabToMiterDom "elab_to_miter_check" elabToMiterAbi elabToMiterPost :=
  elabAigReal.lift (by decide) elabToMiter_callSpec

/-- Totality on x86-64: every admitted `ELAG` v1 buffer has a `byteSem` run satisfying
`elabAigPost`. -/
public theorem elabAig_x64_exists_returns {ins : NativeInputs}
    (hdom : elabAigDom ins = true) :
    ∃ obs, elabAigImg.Returns byteSem "elab_aig_check_bytes" elabAigAbi ins obs ∧
      elabAigCheckProc.Returns ins obs ∧ elabAigPost ins obs :=
  elabAigReal.exists_returns (P := elabAigCheckProc) (by decide) hdom

/-- Totality on x86-64: every admitted `(ELAG, CEC2, EMAP)` triple has a `byteSem` run satisfying
`elabToMiterPost`. -/
public theorem elabToMiter_x64_exists_returns {ins : NativeInputs}
    (hdom : elabToMiterDom ins = true) :
    ∃ obs, elabAigImg.Returns byteSem "elab_to_miter_check" elabToMiterAbi ins obs ∧
      elabToMiterCheckProc.Returns ins obs ∧ elabToMiterPost ins obs :=
  elabAigReal.exists_returns (P := elabToMiterCheckProc) (by decide) hdom

end LeanQbe.T.Amd64.Examples.NativeElabAig
