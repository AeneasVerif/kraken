/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.Cec.MulCutNative.Cert
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Amd64.Native.RealizeElab
meta import Lean
meta import LeanQbe.T.Amd64.Native.RealizeElab
meta import LeanQbe.T.Examples.Cec.MulCutNative.Cert

/-!
# Closed x86-64 Realization of `MulCutNative` (`LeanQbe.T.Amd64.Examples.NativeMulCut`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`:
- `mulCutCert`: verified SysV x86-64 compiler certificate for all `40` functions of
  `mulCutUnit.mod`.
- `mulCutImg`: kernel-validated `Nat`-literal image exporting `"mul_cut_check"` and
  `"mul_cut_link_check"`.
- `mulCutReal` (`mulCutRealX64`): closed host-free `@[native_realization]` serving both
  `aigCutSubstCheckProc` and `mulCutLinkCheckProc` directly via `LeanQbe.Attest.runExec` /
  `runExecBatch`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeMulCut

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Cec.MulCutNative
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

set_option maxHeartbeats 800000 in
qbe_realize mulCutUnit
  exports ["mul_cut_check", "mul_cut_link_check"]
  (name := mulCut) (chunkSize := 2) (imageShards := 16)

/-- Alias for `mulCutReal` matching the `*RealX64` naming convention. -/
public noncomputable abbrev mulCutRealX64 :
    Realization byteSem mulCutUnit :=
  mulCutReal

/-- Closed host-free x86-64 `CodeImage.Spec` for `mul_cut_check`. -/
public theorem mulCut_x64_spec :
    mulCutImg.Spec byteSem mulCutDom "mul_cut_check" mulCutAbi mulCutPost :=
  mulCutReal.lift List.mem_cons_self mulCut_callSpec

/-- Totality on x86-64: every admitted buffer has a `byteSem` run satisfying `mulCutPost`. -/
public theorem mulCut_x64_exists_returns {ins : NativeInputs}
    (hdom : mulCutDom ins = true) :
    ∃ obs, mulCutImg.Returns byteSem "mul_cut_check" mulCutAbi ins obs ∧
      aigCutSubstCheckProc.Returns ins obs ∧ mulCutPost ins obs :=
  mulCutReal.exists_returns (P := aigCutSubstCheckProc) List.mem_cons_self hdom

/-- Closed host-free x86-64 `CodeImage.Spec` for `mul_cut_link_check`. -/
public theorem mulCutLink_x64_spec :
    mulCutImg.Spec byteSem mulCutLinkDom "mul_cut_link_check" mulCutLinkAbi mulCutLinkPost :=
  mulCutReal.lift (List.mem_cons_of_mem _ List.mem_cons_self) mulCutLink_callSpec

/-- Totality on x86-64: every admitted 3-buffer input has a `byteSem` run satisfying
`mulCutLinkPost`. -/
public theorem mulCutLink_x64_exists_returns {ins : NativeInputs}
    (hdom : mulCutLinkDom ins = true) :
    ∃ obs, mulCutImg.Returns byteSem "mul_cut_link_check" mulCutLinkAbi ins obs ∧
      mulCutLinkCheckProc.Returns ins obs ∧ mulCutLinkPost ins obs :=
  mulCutReal.exists_returns (P := mulCutLinkCheckProc)
    (List.mem_cons_of_mem _ List.mem_cons_self) hdom

end LeanQbe.T.Amd64.Examples.NativeMulCut
