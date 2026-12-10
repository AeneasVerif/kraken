/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Native.Realize
public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Frontend.MiniRustSpec.Examples
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Arm64.Native.RealizeElab
meta import Lean
meta import LeanQbe.T.Arm64.Native.RealizeElab
meta import LeanQbe.T.Frontend.MiniRustSpec.Examples

/-!
# Closed AArch64 Realization of AeneasBelt-Convergent `MiniRustSpec` (`NativeMiniRustSpec`)

End-to-end verified compilation from curated `MiniRustSpec` (aligned with `minirust-lean/tcb/`)
through `MiniRustSpec.Compile` (`compileFunc_sound_basicMem` on `mrSpecGcd_funcWp`) and LeanQbe's
verified AAPCS64 AArch64 backend (`qbe_realize`) down to Kraken AArch64 `byteSem` machine code:
- Zero `hbuild` hypotheses, `0` x86-64 imports, `0` sorry, `0` axiom, strictly `<= std3`.
- `mrSpecGcdCert`: verified AArch64 compiler certificate for `mrSpecGcdUnit.mod`.
- `mrSpecGcdImg`: kernel-validated `Nat`-literal AArch64 machine-code image (`arm64_image_check`).
- `mrSpecGcdReal : Realization byteSem mrSpecGcdUnit`: closed host-free Kraken realization
  for `["mr_spec_gcd"]`, checked for `abiClean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeMiniRustSpec

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Frontend.MiniRustSpec.Examples
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Native

qbe_realize mrSpecGcdUnit exports ["mr_spec_gcd"] (name := mrSpecGcd)

/-- Closed host-free Kraken AArch64 `CodeImage.Spec` for `mr_spec_gcd(a, b)`:
the compiled AArch64 machine code returns `Nat.gcd a.toNat b.toNat` in `x0`. -/
public theorem mrSpecGcd_arm64_spec (a b : UInt64) :
    mrSpecGcdImg.image.Spec byteSem (mrSpecGcdDom a b) "mr_spec_gcd"
      (mrSpecGcdAbi a b) (mrSpecGcdPost a b) :=
  mrSpecGcdReal.lift List.mem_cons_self (mrSpecGcd_callSpec a b)

/-- Consistency: no contract of `mr_spec_gcd` is vacuous. -/
public theorem mrSpecGcd_arm64_consistent (a b : UInt64) :
    ¬ QbeCallSpec mrSpecGcdUnit "mr_spec_gcd" (mrSpecGcdAbi a b) (mrSpecGcdDom a b)
        (fun _ _ => False) :=
  mrSpecGcdReal.consistent (P := mrSpecGcdProc a b) List.mem_cons_self (mrSpecGcdDom_empty a b)

/-- Totality on Kraken AArch64 `byteSem`: every `(a, b)` has a machine-code run returning
`Nat.gcd a.toNat b.toNat`. -/
public theorem mrSpecGcd_arm64_exists_returns (a b : UInt64) :
    ∃ obs, mrSpecGcdImg.image.Returns byteSem "mr_spec_gcd" (mrSpecGcdAbi a b) #[] obs ∧
      (mrSpecGcdProc a b).Returns #[] obs ∧ mrSpecGcdPost a b #[] obs :=
  mrSpecGcdReal.exists_returns (P := mrSpecGcdProc a b) List.mem_cons_self
    (mrSpecGcdDom_empty a b)

end LeanQbe.T.Arm64.Examples.NativeMiniRustSpec
