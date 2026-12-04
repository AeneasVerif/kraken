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
public import LeanQbe.T.Arm64.Examples.NativeCec.Enc7
public import LeanQbe.T.Arm64.Examples.NativeCec.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Arm64.Examples.NativeCec.Meta
meta import LeanQbe.T.Arm64.Examples.NativeCec.Enc7
meta import LeanQbe.T.Arm64.Examples.NativeCec.Lit

/-!
# Pass-3 Kernel Validation Shard 7/16 for Arm64 `NativeCec`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCec

open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

arm64_walk_shard wk23 := ds23 on cecImg using cecMeta at 23
public theorem abiClean_ds23 : abiClean ds23 = true := by t_kernel_rfl
public theorem noLitAddr_ds23 : noLitAddrProg ds23 = true := by t_kernel_rfl

arm64_walk_shard wk24 := ds24 on cecImg using cecMeta at 24
public theorem abiClean_ds24 : abiClean ds24 = true := by t_kernel_rfl
public theorem noLitAddr_ds24 : noLitAddrProg ds24 = true := by t_kernel_rfl

arm64_walk_shard wk25 := ds25 on cecImg using cecMeta at 25
public theorem abiClean_ds25 : abiClean ds25 = true := by t_kernel_rfl
public theorem noLitAddr_ds25 : noLitAddrProg ds25 = true := by t_kernel_rfl

end LeanQbe.T.Arm64.Examples.NativeCec
