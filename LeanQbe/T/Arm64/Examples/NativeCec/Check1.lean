/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
public import LeanQbe.T.Arm64.Native.AbiClean
public import LeanQbe.T.Arm64.Native.ByteSemDecode
public import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
public import LeanQbe.T.Arm64.Examples.NativeCec.Meta
public import LeanQbe.T.Arm64.Examples.NativeCec.Enc1
public import LeanQbe.T.Arm64.Examples.NativeCec.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Arm64.Examples.NativeCec.Meta
meta import LeanQbe.T.Arm64.Examples.NativeCec.Enc1
meta import LeanQbe.T.Arm64.Examples.NativeCec.Lit

/-!
# Pass-3 Kernel Validation Shard 1/16 for Arm64 `NativeCec`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCec

open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

arm64_walk_shard wk4 := ds4 on cecImg using cecMeta at 4
public theorem abiClean_ds4 : abiClean ds4 = true := by t_kernel_rfl
public theorem noLitAddr_ds4 : noLitAddrProg ds4 = true := by t_kernel_rfl

arm64_walk_shard wk5 := ds5 on cecImg using cecMeta at 5
public theorem abiClean_ds5 : abiClean ds5 = true := by t_kernel_rfl
public theorem noLitAddr_ds5 : noLitAddrProg ds5 = true := by t_kernel_rfl

arm64_walk_shard wk6 := ds6 on cecImg using cecMeta at 6
public theorem abiClean_ds6 : abiClean ds6 = true := by t_kernel_rfl
public theorem noLitAddr_ds6 : noLitAddrProg ds6 = true := by t_kernel_rfl

arm64_walk_shard wk7 := ds7 on cecImg using cecMeta at 7
public theorem abiClean_ds7 : abiClean ds7 = true := by t_kernel_rfl
public theorem noLitAddr_ds7 : noLitAddrProg ds7 = true := by t_kernel_rfl

end LeanQbe.T.Arm64.Examples.NativeCec
