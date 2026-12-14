/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Native.ByteSemDecode
public import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Cert
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Cert

/-! # Pass-1 Sketch, `abiClean`, & `noBareRelLabelProg` for `dsSc_0..dsSc_3` -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_sketch_shard skSc_0 := dsSc_0
public theorem abiClean_dsSc_0 : abiClean dsSc_0 = true := by t_kernel_rfl
public theorem noBareRel_dsSc_0 : noBareRelLabelProg dsSc_0 = true := by t_kernel_rfl

x64_sketch_shard skSc_1 := dsSc_1
public theorem abiClean_dsSc_1 : abiClean dsSc_1 = true := by t_kernel_rfl
public theorem noBareRel_dsSc_1 : noBareRelLabelProg dsSc_1 = true := by t_kernel_rfl

x64_sketch_shard skSc_2 := dsSc_2
public theorem abiClean_dsSc_2 : abiClean dsSc_2 = true := by t_kernel_rfl
public theorem noBareRel_dsSc_2 : noBareRelLabelProg dsSc_2 = true := by t_kernel_rfl

x64_sketch_shard skSc_3 := dsSc_3
public theorem abiClean_dsSc_3 : abiClean dsSc_3 = true := by t_kernel_rfl
public theorem noBareRel_dsSc_3 : noBareRelLabelProg dsSc_3 = true := by t_kernel_rfl

end LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond
