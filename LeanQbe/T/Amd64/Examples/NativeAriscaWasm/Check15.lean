/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Native.ByteSemDecode
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG1
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc15
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG1
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc15
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 15/40 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk57 := ds57 with enc57
  on shippedAriscaImg using shippedAriscaMeta at 57
public theorem abiClean_ds57 : abiClean ds57 = true := by t_kernel_rfl
public theorem noBareRel_ds57 : noBareRelLabelProg ds57 = true := by
  t_kernel_rfl

x64_check_shard_local chk58 := ds58 with enc58
  on shippedAriscaImg using shippedAriscaMeta at 58
public theorem abiClean_ds58 : abiClean ds58 = true := by t_kernel_rfl
public theorem noBareRel_ds58 : noBareRelLabelProg ds58 = true := by
  t_kernel_rfl

x64_check_shard_local chk59 := ds59 with enc59
  on shippedAriscaImg using shippedAriscaMeta at 59
public theorem abiClean_ds59 : abiClean ds59 = true := by t_kernel_rfl
public theorem noBareRel_ds59 : noBareRelLabelProg ds59 = true := by
  t_kernel_rfl

x64_check_shard_local chk60 := ds60 with enc60
  on shippedAriscaImg using shippedAriscaMeta at 60
public theorem abiClean_ds60 : abiClean ds60 = true := by t_kernel_rfl
public theorem noBareRel_ds60 : noBareRelLabelProg ds60 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
