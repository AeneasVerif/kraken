/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Native.ByteSemDecode
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.Cert
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.Cert

/-! # Pass-1 Sketch, `abiClean`, & `noBareRelLabelProg` for `dsL0c1V8_0..dsL0c1V8_2` -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_sketch_shard skL0c1V8_0 := dsL0c1V8_0
public theorem abiClean_dsL0c1V8_0 : abiClean dsL0c1V8_0 = true := by t_kernel_rfl
public theorem noBareRel_dsL0c1V8_0 : noBareRelLabelProg dsL0c1V8_0 = true := by t_kernel_rfl

x64_sketch_shard skL0c1V8_1 := dsL0c1V8_1
public theorem abiClean_dsL0c1V8_1 : abiClean dsL0c1V8_1 = true := by t_kernel_rfl
public theorem noBareRel_dsL0c1V8_1 : noBareRelLabelProg dsL0c1V8_1 = true := by t_kernel_rfl

x64_sketch_shard skL0c1V8_2 := dsL0c1V8_2
public theorem abiClean_dsL0c1V8_2 : abiClean dsL0c1V8_2 = true := by t_kernel_rfl
public theorem noBareRel_dsL0c1V8_2 : noBareRelLabelProg dsL0c1V8_2 = true := by t_kernel_rfl

end LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512
