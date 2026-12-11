/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Native.ByteSemDecode
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Cert
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Cert

/-! # Pass-1 Sketch, `abiClean`, & `noBareRelLabelProg` for `dsL0_0..dsL0_1` (`NativeNumOptL0`) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOptL0

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_sketch_shard skL0_0 := dsL0_0
public theorem abiClean_dsL0_0 : abiClean dsL0_0 = true := by t_kernel_rfl
public theorem noBareRel_dsL0_0 : noBareRelLabelProg dsL0_0 = true := by t_kernel_rfl

x64_sketch_shard skL0_1 := dsL0_1
public theorem abiClean_dsL0_1 : abiClean dsL0_1 = true := by t_kernel_rfl
public theorem noBareRel_dsL0_1 : noBareRelLabelProg dsL0_1 = true := by t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeNumOptL0
