module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.Native.Collatz
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Amd64.Native.RealizeElab
meta import Lean
meta import LeanQbe.T.Amd64.Native.RealizeElab
meta import LeanQbe.T.Examples.Native.Collatz

/-!
# Closed x86-64 Realization of `Collatz` (`LeanQbe.T.Amd64.Examples.NativeCollatz`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`:
- `collatzCert`: verified x86-64 compiler certificate for `collatzUnit.mod`.
- `collatzImg`: kernel-validated `Nat`-literal image (`x64_native_image`).
- `collatzReal : Realization byteSem collatzUnit`: closed host-free realization for
  `["collatz_check"]`, checked for `abiClean` (`DF`/`MXCSR`/raw-data cleanliness).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCollatz

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Native.Collatz
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

qbe_realize collatzUnit exports ["collatz_check"] (name := collatz)

/-- Closed host-free x86-64 `CodeImage.Spec` for `collatz_check(n, fuel)`. -/
public theorem collatz_x64_spec (n fuel : UInt64) :
    collatzImg.Spec byteSem (collatzDom n fuel) "collatz_check"
      (collatzAbi n fuel) (collatzPost n fuel) :=
  collatzReal.lift List.mem_cons_self (collatz_callSpec n fuel)

/-- Consistency: no contract of `collatz_check` is vacuous. -/
public theorem collatz_x64_consistent (n fuel : UInt64) :
    ¬ QbeCallSpec collatzUnit "collatz_check" (collatzAbi n fuel) (collatzDom n fuel)
        (fun _ _ => False) :=
  collatzReal.consistent (P := collatzProc n fuel) List.mem_cons_self (collatzDom_empty n fuel)

/-- Totality: every `(n, fuel)` has an x86-64 `byteSem` run satisfying `collatzPost`. -/
public theorem collatz_x64_exists_returns (n fuel : UInt64) :
    ∃ obs, collatzImg.Returns byteSem "collatz_check" (collatzAbi n fuel) #[] obs ∧
      (collatzProc n fuel).Returns #[] obs ∧ collatzPost n fuel #[] obs :=
  collatzReal.exists_returns (P := collatzProc n fuel) List.mem_cons_self
    (collatzDom_empty n fuel)

end LeanQbe.T.Amd64.Examples.NativeCollatz
