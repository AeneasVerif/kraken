/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Native.ByteSemDecode
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG0
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc2
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG0
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc2
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 2/40 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk8 := ds8 with enc8
  on shippedAriscaImg using shippedAriscaMeta at 8
public theorem abiClean_ds8 : abiClean ds8 = true := by t_kernel_rfl
public theorem noBareRel_ds8 : noBareRelLabelProg ds8 = true := by
  t_kernel_rfl

x64_check_shard_local chk9 := ds9 with enc9
  on shippedAriscaImg using shippedAriscaMeta at 9
public theorem abiClean_ds9 : abiClean ds9 = true := by t_kernel_rfl
public theorem noBareRel_ds9 : noBareRelLabelProg ds9 = true := by
  t_kernel_rfl

x64_check_shard_local chk10 := ds10 with enc10
  on shippedAriscaImg using shippedAriscaMeta at 10
public theorem abiClean_ds10 : abiClean ds10 = true := by t_kernel_rfl
public theorem noBareRel_ds10 : noBareRelLabelProg ds10 = true := by
  t_kernel_rfl

x64_check_shard_local chk11 := ds11 with enc11
  on shippedAriscaImg using shippedAriscaMeta at 11
public theorem abiClean_ds11 : abiClean ds11 = true := by t_kernel_rfl
public theorem noBareRel_ds11 : noBareRelLabelProg ds11 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
