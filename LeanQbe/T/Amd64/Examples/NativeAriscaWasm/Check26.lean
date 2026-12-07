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
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc26
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG2
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc26
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 26/40 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk99 := ds99 with enc99
  on shippedAriscaImg using shippedAriscaMeta at 99
public theorem abiClean_ds99 : abiClean ds99 = true := by t_kernel_rfl
public theorem noBareRel_ds99 : noBareRelLabelProg ds99 = true := by
  t_kernel_rfl

x64_check_shard_local chk100 := ds100 with enc100
  on shippedAriscaImg using shippedAriscaMeta at 100
public theorem abiClean_ds100 : abiClean ds100 = true := by t_kernel_rfl
public theorem noBareRel_ds100 : noBareRelLabelProg ds100 = true := by
  t_kernel_rfl

x64_check_shard_local chk101 := ds101 with enc101
  on shippedAriscaImg using shippedAriscaMeta at 101
public theorem abiClean_ds101 : abiClean ds101 = true := by t_kernel_rfl
public theorem noBareRel_ds101 : noBareRelLabelProg ds101 = true := by
  t_kernel_rfl

x64_check_shard_local chk102 := ds102 with enc102
  on shippedAriscaImg using shippedAriscaMeta at 102
public theorem abiClean_ds102 : abiClean ds102 = true := by t_kernel_rfl
public theorem noBareRel_ds102 : noBareRelLabelProg ds102 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
