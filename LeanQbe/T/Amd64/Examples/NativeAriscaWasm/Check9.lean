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
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc9
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG0
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc9
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 9/40 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk36 := ds36 with enc36
  on shippedAriscaImg using shippedAriscaMeta at 36
public theorem abiClean_ds36 : abiClean ds36 = true := by t_kernel_rfl
public theorem noBareRel_ds36 : noBareRelLabelProg ds36 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
