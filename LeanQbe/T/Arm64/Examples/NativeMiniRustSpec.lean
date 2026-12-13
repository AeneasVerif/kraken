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
import LeanQbe.T.Examples.Native.NativeRealizationCommon
meta import LeanQbe.T.Arm64.Native.RealizeElab
meta import LeanQbe.T.Examples.Native.NativeRealizationCommon
meta import LeanQbe.T.Frontend.MiniRustSpec.Examples

/-! # Closed AArch64 Realization of Verbatim AeneasBelt `MiniRust` (`NativeMiniRustSpec`) -/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeMiniRustSpec

open LeanQbe.T.Frontend.MiniRustSpec.Examples LeanQbe.T.Examples.Native.NativeRealizationCommon
open LeanQbe.T.Arm64.Native

qbe_realize mrSpecGcdUnit exports ["mr_spec_gcd"] (name := mrSpecGcd)

native_u64_2_suite! mrSpecGcd_arm64_spec mrSpecGcd_arm64_consistent mrSpecGcd_arm64_exists_returns
  a b mrSpecGcdUnit mrSpecGcdImg.image byteSem mrSpecGcdReal "mr_spec_gcd" mrSpecGcdDom mrSpecGcdAbi
  mrSpecGcdPost mrSpecGcdProc

qbe_realize aeneasGcdUnit exports ["aeneas_gcd"] (name := aeneasGcd)

native_u64_2_suite! aeneasGcd_arm64_spec aeneasGcd_arm64_consistent aeneasGcd_arm64_exists_returns
  a b aeneasGcdUnit aeneasGcdImg.image byteSem aeneasGcdReal "aeneas_gcd" aeneasGcdDom aeneasGcdAbi
  aeneasGcdPost aeneasGcdProc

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
