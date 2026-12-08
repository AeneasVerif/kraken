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
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc11
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG1
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc11
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 11/40 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk41 := ds41 with enc41
  on shippedAriscaImg using shippedAriscaMeta at 41
public theorem abiClean_ds41 : abiClean ds41 = true := by t_kernel_rfl
public theorem noBareRel_ds41 : noBareRelLabelProg ds41 = true := by
  t_kernel_rfl

x64_check_shard_local chk42 := ds42 with enc42
  on shippedAriscaImg using shippedAriscaMeta at 42
public theorem abiClean_ds42 : abiClean ds42 = true := by t_kernel_rfl
public theorem noBareRel_ds42 : noBareRelLabelProg ds42 = true := by
  t_kernel_rfl

x64_check_shard_local chk43 := ds43 with enc43
  on shippedAriscaImg using shippedAriscaMeta at 43
public theorem abiClean_ds43 : abiClean ds43 = true := by t_kernel_rfl
public theorem noBareRel_ds43 : noBareRelLabelProg ds43 = true := by
  t_kernel_rfl

x64_check_shard_local chk44 := ds44 with enc44
  on shippedAriscaImg using shippedAriscaMeta at 44
public theorem abiClean_ds44 : abiClean ds44 = true := by t_kernel_rfl
public theorem noBareRel_ds44 : noBareRelLabelProg ds44 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
