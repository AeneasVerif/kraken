/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.Cec.VerilogSpanNative.Cert
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Amd64.Native.RealizeElab
meta import Lean
meta import LeanQbe.T.Amd64.Native.RealizeElab
meta import LeanQbe.T.Examples.Cec.VerilogSpanNative.Cert

/-!
# Closed x86-64 Realization of `VSP1` v1 Verilog-Span Witness Checker
(`LeanQbe.T.Amd64.Examples.NativeVerilogSpan`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`:
- `verilogSpanCert`: verified SysV x86-64 compiler certificate for all `15` functions of
  `verilogSpanUnit.mod`.
- `verilogSpanImg`: kernel-validated `Nat`-literal image exporting `verilog_span_check`.
- `verilogSpanReal` (`verilogSpanRealX64`): closed host-free `@[native_realization]` serving
  `verilogSpanCheckProc` directly via `LeanQbe.Attest.runExec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeVerilogSpan

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Cec.VerilogSpanNative
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

qbe_realize verilogSpanUnit exports ["verilog_span_check"]
  (name := verilogSpan) (chunkSize := 4) (imageShards := 2)

/-- Alias for `verilogSpanReal` matching the `*RealX64` naming convention. -/
public noncomputable abbrev verilogSpanRealX64 :
    Realization byteSem verilogSpanUnit :=
  verilogSpanReal

/-- Closed host-free x86-64 `CodeImage.Spec` for `verilog_span_check`. -/
public theorem verilogSpan_x64_spec :
    verilogSpanImg.Spec byteSem verilogSpanDom "verilog_span_check"
      verilogSpanAbi verilogSpanPost :=
  verilogSpanReal.lift List.mem_cons_self verilogSpan_callSpec

/-- Totality on x86-64: every admitted `(nlBs, elagBs, witBs)` triple has a `byteSem` run
satisfying `verilogSpanPost`. -/
public theorem verilogSpan_x64_exists_returns {ins : NativeInputs}
    (hdom : verilogSpanDom ins = true) :
    ∃ obs, verilogSpanImg.Returns byteSem "verilog_span_check" verilogSpanAbi ins obs ∧
      verilogSpanCheckProc.Returns ins obs ∧ verilogSpanPost ins obs :=
  verilogSpanReal.exists_returns (P := verilogSpanCheckProc) List.mem_cons_self hdom

end LeanQbe.T.Amd64.Examples.NativeVerilogSpan
