/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Frontend.MiniRust.Examples
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Amd64.Native.RealizeElab
import LeanQbe.T.Examples.Native.NativeRealizationCommon
meta import LeanQbe.T.Amd64.Native.RealizeElab
meta import LeanQbe.T.Examples.Native.NativeRealizationCommon
meta import LeanQbe.T.Frontend.MiniRust.Examples

/-! # Closed x86-64 Realization of Verified MiniRust (`LeanQbe.T.Amd64.Examples.NativeMiniRust`) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeMiniRust

open LeanQbe.T.Frontend.MiniRust LeanQbe.T.Examples.Native.NativeRealizationCommon
open LeanQbe.T.Amd64.Native

qbe_realize miniRustDemoUnit exports
  ["mr_checked_add", "mr_sum_array", "mr_mut_ref_swap", "mr_option_add"]
  (name := miniRustDemo)

native_minirust_demo_suite!
  mrCheckedAdd_x64_spec mrCheckedAdd_x64_consistent mrCheckedAdd_x64_exists_returns
  mrSumArray_x64_spec mrSumArray_x64_consistent mrSumArray_x64_exists_returns
  mrMutRefSwap_x64_spec mrMutRefSwap_x64_consistent mrMutRefSwap_x64_exists_returns
  mrOptionAdd_x64_spec mrOptionAdd_x64_consistent mrOptionAdd_x64_exists_returns
  miniRustDemoUnit miniRustDemoImg byteSem miniRustDemoReal
  mrCheckedAddDom mrCheckedAddAbi mrCheckedAddPost mrCheckedAddProc
  mrSumArrayDom mrSumArrayAbi mrSumArrayPost mrSumArrayProc
  mrMutRefSwapDom mrMutRefSwapAbi mrMutRefSwapPost mrMutRefSwapProc
  mrOptionAddDom mrOptionAddAbi mrOptionAddPost mrOptionAddProc

/--
info: 'LeanQbe.T.Amd64.Examples.NativeMiniRust.mrCheckedAdd_x64_spec' depends on axioms: [propext,
  Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mrCheckedAdd_x64_spec

/--
info: 'LeanQbe.T.Amd64.Examples.NativeMiniRust.mrSumArray_x64_spec' depends on axioms: [propext,
  Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mrSumArray_x64_spec

/--
info: 'LeanQbe.T.Amd64.Examples.NativeMiniRust.mrMutRefSwap_x64_spec' depends on axioms: [propext,
  Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mrMutRefSwap_x64_spec

/--
info: 'LeanQbe.T.Amd64.Examples.NativeMiniRust.mrOptionAdd_x64_spec' depends on axioms: [propext,
  Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mrOptionAdd_x64_spec

end LeanQbe.T.Amd64.Examples.NativeMiniRust
