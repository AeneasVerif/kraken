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
# Closed AArch64 Realization of Verbatim AeneasBelt `MiniRust` (`Arm64.Examples.NativeMiniRustSpec`)

End-to-end verified compilation from **unmodified AeneasBelt `MiniRust` operational semantics**
(`MiniRust.Machine.new`, `MiniRust.Machine.step`, `Specr.SafeStepsIO`, `AeneasMachineCallWp`)
through `MiniRustSpec.Compile` and LeanQbe's verified AAPCS64 AArch64 backend (`qbe_realize`)
down to Kraken AArch64 `byteSem` machine code (`<= std3`, `0` x86-64 imports, `0` `hbuild`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeMiniRustSpec

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Frontend.MiniRustNativeCommon
open LeanQbe.T.Frontend.MiniRustSpec.Examples
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Native

qbe_realize mrSpecGcdUnit exports ["mr_spec_gcd"] (name := mrSpecGcd)

public theorem mrSpecGcd_arm64_spec (a b : UInt64) :
    mrSpecGcdImg.image.Spec byteSem (mrSpecGcdDom a b) "mr_spec_gcd"
      (mrSpecGcdAbi a b) (mrSpecGcdPost a b) :=
  Realization.spec_of_proc (mrSpecGcdProc a b) mrSpecGcdReal

public theorem mrSpecGcd_arm64_consistent (a b : UInt64) :
    ¬ QbeCallSpec mrSpecGcdUnit "mr_spec_gcd" (mrSpecGcdAbi a b) (mrSpecGcdDom a b)
        (fun _ _ => False) :=
  Realization.consistent_of_proc (mrSpecGcdProc a b) mrSpecGcdReal (ins := #[]) rfl

public theorem mrSpecGcd_arm64_exists_returns (a b : UInt64) :
    ∃ obs, mrSpecGcdImg.image.Returns byteSem "mr_spec_gcd" (mrSpecGcdAbi a b) #[] obs ∧
      (mrSpecGcdProc a b).Returns #[] obs ∧ mrSpecGcdPost a b #[] obs :=
  Realization.exists_returns_of_proc (mrSpecGcdProc a b) mrSpecGcdReal rfl

qbe_realize aeneasGcdUnit exports ["aeneas_gcd"] (name := aeneasGcd)

public theorem aeneasGcd_arm64_spec (a b : UInt64) :
    aeneasGcdImg.image.Spec byteSem (aeneasGcdDom a b) "aeneas_gcd"
      (aeneasGcdAbi a b) (aeneasGcdPost a b) :=
  Realization.spec_of_proc (aeneasGcdProc a b) aeneasGcdReal

public theorem aeneasGcd_arm64_consistent (a b : UInt64) :
    ¬ QbeCallSpec aeneasGcdUnit "aeneas_gcd" (aeneasGcdAbi a b) (aeneasGcdDom a b)
        (fun _ _ => False) :=
  Realization.consistent_of_proc (aeneasGcdProc a b) aeneasGcdReal (ins := #[]) rfl

public theorem aeneasGcd_arm64_exists_returns (a b : UInt64) :
    ∃ obs, aeneasGcdImg.image.Returns byteSem "aeneas_gcd" (aeneasGcdAbi a b) #[] obs ∧
      (aeneasGcdProc a b).Returns #[] obs ∧ aeneasGcdPost a b #[] obs :=
  Realization.exists_returns_of_proc (aeneasGcdProc a b) aeneasGcdReal rfl

/--
info: 'LeanQbe.T.Arm64.Examples.NativeMiniRustSpec.mrSpecGcd_arm64_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mrSpecGcd_arm64_spec

/--
info: 'LeanQbe.T.Arm64.Examples.NativeMiniRustSpec.aeneasGcd_arm64_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms aeneasGcd_arm64_spec

end LeanQbe.T.Arm64.Examples.NativeMiniRustSpec
