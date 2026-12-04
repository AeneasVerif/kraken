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
public import LeanQbe.T.Arm64.Examples.NativeCec.Enc9
public import LeanQbe.T.Arm64.Examples.NativeCec.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Arm64.Examples.NativeCec.Meta
meta import LeanQbe.T.Arm64.Examples.NativeCec.Enc9
meta import LeanQbe.T.Arm64.Examples.NativeCec.Lit

/-!
# Pass-3 Kernel Validation Shard 9/16 for Arm64 `NativeCec`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCec

open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

arm64_walk_shard wk29 := ds29 on cecImg using cecMeta at 29
public theorem abiClean_ds29 : abiClean ds29 = true := by t_kernel_rfl
public theorem noLitAddr_ds29 : noLitAddrProg ds29 = true := by t_kernel_rfl

arm64_walk_shard wk30 := ds30 on cecImg using cecMeta at 30
public theorem abiClean_ds30 : abiClean ds30 = true := by t_kernel_rfl
public theorem noLitAddr_ds30 : noLitAddrProg ds30 = true := by t_kernel_rfl

arm64_walk_shard wk31 := ds31 on cecImg using cecMeta at 31
public theorem abiClean_ds31 : abiClean ds31 = true := by t_kernel_rfl
public theorem noLitAddr_ds31 : noLitAddrProg ds31 = true := by t_kernel_rfl

end LeanQbe.T.Arm64.Examples.NativeCec
