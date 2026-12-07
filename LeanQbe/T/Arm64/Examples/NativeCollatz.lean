module

public import LeanQbe.T.Arm64.Native.Realize
public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.Native.Collatz
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Arm64.Native.RealizeElab
meta import Lean
meta import LeanQbe.T.Arm64.Native.RealizeElab
meta import LeanQbe.T.Examples.Native.Collatz

/-!
# Closed AArch64 Realization of `Collatz` (`LeanQbe.T.Arm64.Examples.NativeCollatz`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`:
- `collatzCert`: verified AArch64 compiler certificate for `collatzUnit.mod`.
- `collatzImg`: kernel-validated `Nat`-literal image (`arm64_image_check`).
- `collatzReal : Realization byteSem collatzUnit`: closed host-free realization for
  `["collatz_check"]`, checked for `abiClean` (`x18`/`d8–d15`/raw-data cleanliness).
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCollatz

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Native.Collatz
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Native

qbe_realize collatzUnit exports ["collatz_check"] (name := collatz)

/-- Closed host-free AArch64 `CodeImage.Spec` (`byteSem`) for `collatz_check(n, fuel)`. -/
public theorem collatz_arm64_spec (n fuel : UInt64) :
    collatzImg.image.Spec byteSem (collatzDom n fuel) "collatz_check"
      (collatzAbi n fuel) (collatzPost n fuel) :=
  collatzReal.lift List.mem_cons_self (collatz_callSpec n fuel)

/-- Consistency: no contract of `collatz_check` is vacuous. -/
public theorem collatz_arm64_consistent (n fuel : UInt64) :
    ¬ QbeCallSpec collatzUnit "collatz_check" (collatzAbi n fuel) (collatzDom n fuel)
        (fun _ _ => False) :=
  collatzReal.consistent (P := collatzProc n fuel) List.mem_cons_self (collatzDom_empty n fuel)

/-- Totality: every `(n, fuel)` has an AArch64 `byteSem` run satisfying `collatzPost`. -/
public theorem collatz_arm64_exists_returns (n fuel : UInt64) :
    ∃ obs, collatzImg.image.Returns byteSem "collatz_check" (collatzAbi n fuel) #[] obs ∧
      (collatzProc n fuel).Returns #[] obs ∧ collatzPost n fuel #[] obs :=
  collatzReal.exists_returns (P := collatzProc n fuel) List.mem_cons_self
    (collatzDom_empty n fuel)

end LeanQbe.T.Arm64.Examples.NativeCollatz
