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
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc24
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG2
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc24
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 24/40 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk91 := ds91 with enc91
  on shippedAriscaImg using shippedAriscaMeta at 91
public theorem abiClean_ds91 : abiClean ds91 = true := by t_kernel_rfl
public theorem noBareRel_ds91 : noBareRelLabelProg ds91 = true := by
  t_kernel_rfl

x64_check_shard_local chk92 := ds92 with enc92
  on shippedAriscaImg using shippedAriscaMeta at 92
public theorem abiClean_ds92 : abiClean ds92 = true := by t_kernel_rfl
public theorem noBareRel_ds92 : noBareRelLabelProg ds92 = true := by
  t_kernel_rfl

x64_check_shard_local chk93 := ds93 with enc93
  on shippedAriscaImg using shippedAriscaMeta at 93
public theorem abiClean_ds93 : abiClean ds93 = true := by t_kernel_rfl
public theorem noBareRel_ds93 : noBareRelLabelProg ds93 = true := by
  t_kernel_rfl

x64_check_shard_local chk94 := ds94 with enc94
  on shippedAriscaImg using shippedAriscaMeta at 94
public theorem abiClean_ds94 : abiClean ds94 = true := by t_kernel_rfl
public theorem noBareRel_ds94 : noBareRelLabelProg ds94 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
