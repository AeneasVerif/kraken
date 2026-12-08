/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Native.ByteSemDecode
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG2
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc25
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG2
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc25
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 25/40 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk95 := ds95 with enc95
  on shippedAriscaImg using shippedAriscaMeta at 95
public theorem abiClean_ds95 : abiClean ds95 = true := by t_kernel_rfl
public theorem noBareRel_ds95 : noBareRelLabelProg ds95 = true := by
  t_kernel_rfl

x64_check_shard_local chk96 := ds96 with enc96
  on shippedAriscaImg using shippedAriscaMeta at 96
public theorem abiClean_ds96 : abiClean ds96 = true := by t_kernel_rfl
public theorem noBareRel_ds96 : noBareRelLabelProg ds96 = true := by
  t_kernel_rfl

x64_check_shard_local chk97 := ds97 with enc97
  on shippedAriscaImg using shippedAriscaMeta at 97
public theorem abiClean_ds97 : abiClean ds97 = true := by t_kernel_rfl
public theorem noBareRel_ds97 : noBareRelLabelProg ds97 = true := by
  t_kernel_rfl

x64_check_shard_local chk98 := ds98 with enc98
  on shippedAriscaImg using shippedAriscaMeta at 98
public theorem abiClean_ds98 : abiClean ds98 = true := by t_kernel_rfl
public theorem noBareRel_ds98 : noBareRelLabelProg ds98 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
