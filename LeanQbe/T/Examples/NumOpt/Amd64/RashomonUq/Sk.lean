/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Native.ByteSemDecode
public import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.Cert
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.Cert

/-! # Pass-1 Sketch, `abiClean`, & `noBareRelLabelProg` for `dsRuq_0..dsRuq_1` -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_sketch_shard skRuq_0 := dsRuq_0
public theorem abiClean_dsRuq_0 : abiClean dsRuq_0 = true := by t_kernel_rfl
public theorem noBareRel_dsRuq_0 : noBareRelLabelProg dsRuq_0 = true := by t_kernel_rfl

x64_sketch_shard skRuq_1 := dsRuq_1
public theorem abiClean_dsRuq_1 : abiClean dsRuq_1 = true := by t_kernel_rfl
public theorem noBareRel_dsRuq_1 : noBareRelLabelProg dsRuq_1 = true := by t_kernel_rfl

end LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq
