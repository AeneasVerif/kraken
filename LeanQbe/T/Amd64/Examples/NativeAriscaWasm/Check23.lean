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
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc23
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG2
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc23
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 23/40 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk87 := ds87 with enc87
  on shippedAriscaImg using shippedAriscaMeta at 87
public theorem abiClean_ds87 : abiClean ds87 = true := by t_kernel_rfl
public theorem noBareRel_ds87 : noBareRelLabelProg ds87 = true := by
  t_kernel_rfl

x64_check_shard_local chk88 := ds88 with enc88
  on shippedAriscaImg using shippedAriscaMeta at 88
public theorem abiClean_ds88 : abiClean ds88 = true := by t_kernel_rfl
public theorem noBareRel_ds88 : noBareRelLabelProg ds88 = true := by
  t_kernel_rfl

x64_check_shard_local chk89 := ds89 with enc89
  on shippedAriscaImg using shippedAriscaMeta at 89
public theorem abiClean_ds89 : abiClean ds89 = true := by t_kernel_rfl
public theorem noBareRel_ds89 : noBareRelLabelProg ds89 = true := by
  t_kernel_rfl

x64_check_shard_local chk90 := ds90 with enc90
  on shippedAriscaImg using shippedAriscaMeta at 90
public theorem abiClean_ds90 : abiClean ds90 = true := by t_kernel_rfl
public theorem noBareRel_ds90 : noBareRelLabelProg ds90 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
