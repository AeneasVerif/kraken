/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Native.ByteSemDecode
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Cert
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Cert

/-! # Pass-1 Sketch, `abiClean`, & `noBareRelLabelProg` for `dsCard0..dsCard2` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOptL0Card

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_sketch_shard skCard0 := dsCard0
public theorem abiClean_dsCard0 : abiClean dsCard0 = true := by t_kernel_rfl
public theorem noBareRel_dsCard0 : noBareRelLabelProg dsCard0 = true := by t_kernel_rfl

x64_sketch_shard skCard1 := dsCard1
public theorem abiClean_dsCard1 : abiClean dsCard1 = true := by t_kernel_rfl
public theorem noBareRel_dsCard1 : noBareRelLabelProg dsCard1 = true := by t_kernel_rfl

x64_sketch_shard skCard2 := dsCard2
public theorem abiClean_dsCard2 : abiClean dsCard2 = true := by t_kernel_rfl
public theorem noBareRel_dsCard2 : noBareRelLabelProg dsCard2 = true := by t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeNumOptL0Card
