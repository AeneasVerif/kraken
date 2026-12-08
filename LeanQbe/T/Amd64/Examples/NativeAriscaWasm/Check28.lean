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
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc28
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG2
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc28
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 28/40 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk107 := ds107 with enc107
  on shippedAriscaImg using shippedAriscaMeta at 107
public theorem abiClean_ds107 : abiClean ds107 = true := by t_kernel_rfl
public theorem noBareRel_ds107 : noBareRelLabelProg ds107 = true := by
  t_kernel_rfl

x64_check_shard_local chk108 := ds108 with enc108
  on shippedAriscaImg using shippedAriscaMeta at 108
public theorem abiClean_ds108 : abiClean ds108 = true := by t_kernel_rfl
public theorem noBareRel_ds108 : noBareRelLabelProg ds108 = true := by
  t_kernel_rfl

x64_check_shard_local chk109 := ds109 with enc109
  on shippedAriscaImg using shippedAriscaMeta at 109
public theorem abiClean_ds109 : abiClean ds109 = true := by t_kernel_rfl
public theorem noBareRel_ds109 : noBareRelLabelProg ds109 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
