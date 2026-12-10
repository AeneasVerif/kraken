/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Frontend.MiniRustSpec.Examples
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Amd64.Native.RealizeElab
meta import Lean
meta import LeanQbe.T.Amd64.Native.RealizeElab
meta import LeanQbe.T.Frontend.MiniRustSpec.Examples

/-!
# Closed x86-64 Realization of AeneasBelt-Convergent `MiniRustSpec` (`NativeMiniRustSpec`)

End-to-end verified compilation from curated `MiniRustSpec` (aligned with `minirust-lean/tcb/`)
through `MiniRustSpec.Compile` (`compileFunc_sound_basicMem` on `mrSpecGcd_funcWp`) and LeanQbe's
verified SysV x86-64 backend (`qbe_realize`) down to Kraken x86-64 `byteSem` machine code:
- Zero `hbuild` hypotheses, `0` Arm64 imports, `0` sorry, `0` axiom, strictly `<= std3`.
- `mrSpecGcdCert`: verified x86-64 compiler certificate for `mrSpecGcdUnit.mod`.
- `mrSpecGcdImg`: kernel-validated `Nat`-literal x86-64 machine-code image (`x64_native_image`).
- `mrSpecGcdReal : Realization byteSem mrSpecGcdUnit`: closed host-free Kraken realization
  for `["mr_spec_gcd"]`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeMiniRustSpec

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Frontend.MiniRustSpec.Examples
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

qbe_realize mrSpecGcdUnit exports ["mr_spec_gcd"] (name := mrSpecGcd)

/-- Closed host-free Kraken x86-64 `CodeImage.Spec` for `mr_spec_gcd(a, b)`:
the compiled x86-64 machine code returns `Nat.gcd a.toNat b.toNat` in `%rax`. -/
public theorem mrSpecGcd_x64_spec (a b : UInt64) :
    mrSpecGcdImg.Spec byteSem (mrSpecGcdDom a b) "mr_spec_gcd"
      (mrSpecGcdAbi a b) (mrSpecGcdPost a b) :=
  mrSpecGcdReal.lift List.mem_cons_self (mrSpecGcd_callSpec a b)

/-- Consistency: no contract of `mr_spec_gcd` is vacuous. -/
public theorem mrSpecGcd_x64_consistent (a b : UInt64) :
    ¬ QbeCallSpec mrSpecGcdUnit "mr_spec_gcd" (mrSpecGcdAbi a b) (mrSpecGcdDom a b)
        (fun _ _ => False) :=
  mrSpecGcdReal.consistent (P := mrSpecGcdProc a b) List.mem_cons_self (mrSpecGcdDom_empty a b)

/-- Totality on Kraken x86-64 `byteSem`: every `(a, b)` has a machine-code run returning
`Nat.gcd a.toNat b.toNat`. -/
public theorem mrSpecGcd_x64_exists_returns (a b : UInt64) :
    ∃ obs, mrSpecGcdImg.Returns byteSem "mr_spec_gcd" (mrSpecGcdAbi a b) #[] obs ∧
      (mrSpecGcdProc a b).Returns #[] obs ∧ mrSpecGcdPost a b #[] obs :=
  mrSpecGcdReal.exists_returns (P := mrSpecGcdProc a b) List.mem_cons_self
    (mrSpecGcdDom_empty a b)

end LeanQbe.T.Amd64.Examples.NativeMiniRustSpec
