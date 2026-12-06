module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Examples.Native.Collatz
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSeg
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.Native.Collatz
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.MainHints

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

open scoped LeanQbe.T in
linked_seg_cert! collatzCert
  x64Target x64Layout x64LegalTarget x64LabelClean collatzUnit.mod (hints := live) (chunkSize := 1)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image collatzImg := collatzCert.code exports ["collatz_check"]

public theorem collatz_abiClean : abiClean collatzCert.code = true := by
  t_kernel_rfl

public theorem collatz_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + collatzImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (collatzImg.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck collatzImg.check base).prog = true
  rw [(checkImage_loaded collatzImg.check base hfit).1]
  t_kernel_rfl

/-- Closed host-free x86-64 realization of `collatzUnit` (`0` build hypotheses, `abiClean`,
`@[expose]` for `runAttested`'s kernel reduction). -/
@[expose, native_realization] public noncomputable def collatzReal :
    Realization byteSem collatzUnit :=
  realizeLinked collatzUnit collatzCert (by decide)
    collatzImg ["collatz_check"] (ImageOk.of_checkValidNat collatzImg.valid)
    collatzImg.hostOf collatzImg.loaded collatz_abiClean collatz_noBareRelLabel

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
