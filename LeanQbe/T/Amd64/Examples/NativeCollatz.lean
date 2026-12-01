module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Examples.Native.Collatz
meta import Lean
meta import LeanQbe.T.MainCertElab
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.Native.Collatz

/-!
# Closed x86-64 Realization of `Collatz` (`LeanQbe.T.Amd64.Examples.NativeCollatz`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`:
- `collatzCert`: verified x86-64 compiler certificate for `collatzUnit.mod`.
- `collatzImg`: kernel-validated `Nat`-literal image (`x64_native_image`).
- `collatzReal : Realization pinnedSem collatzUnit`: closed realization for `["collatz_check"]`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCollatz

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Native.Collatz
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

open scoped LeanQbe.T in
compile_linked_chunks! collatzCert
  x64Target x64Layout x64LegalTarget x64LabelClean collatzUnit.mod 1

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image collatzImg := collatzCert.code exports ["collatz_check"]

/-- Closed x86-64 realization of `collatzUnit` (`0` build hypotheses, `@[expose]` for
`runAttested`'s kernel reduction). -/
@[expose] public noncomputable def collatzReal : Realization pinnedSem collatzUnit :=
  realizeLinked collatzUnit collatzCert (Nat.le_refl _)
    collatzImg ["collatz_check"] (ImageOk.of_checkValidNat collatzImg.valid)
    collatzImg.hostOf collatzImg.loaded

/-- Closed x86-64 `CodeImage.Spec` for `collatz_check(n, fuel)`. -/
public theorem collatz_x64_spec (n fuel : UInt64) :
    collatzImg.Spec (pinnedSem collatzReal.host) (collatzDom n fuel) "collatz_check"
      (collatzAbi n fuel) (collatzPost n fuel) :=
  collatzReal.lift List.mem_cons_self (collatz_callSpec n fuel)

/-- Consistency: no contract of `collatz_check` is vacuous. -/
public theorem collatz_x64_consistent (n fuel : UInt64) :
    ¬ QbeCallSpec collatzUnit "collatz_check" (collatzAbi n fuel) (collatzDom n fuel)
        (fun _ _ => False) :=
  collatzReal.consistent (P := collatzProc n fuel) List.mem_cons_self (collatzDom_empty n fuel)

/-- Totality: every `(n, fuel)` has an x86-64 run satisfying `collatzPost`. -/
public theorem collatz_x64_exists_returns (n fuel : UInt64) :
    ∃ obs, collatzImg.Returns (pinnedSem collatzReal.host) "collatz_check"
        (collatzAbi n fuel) #[] obs ∧
      (collatzProc n fuel).Returns #[] obs ∧ collatzPost n fuel #[] obs :=
  collatzReal.exists_returns (P := collatzProc n fuel) List.mem_cons_self
    (collatzDom_empty n fuel)

end LeanQbe.T.Amd64.Examples.NativeCollatz
