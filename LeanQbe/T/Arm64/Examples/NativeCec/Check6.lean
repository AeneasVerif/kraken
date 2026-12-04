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
public import LeanQbe.T.Arm64.Examples.NativeCec.Enc6
public import LeanQbe.T.Arm64.Examples.NativeCec.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Arm64.Examples.NativeCec.Meta
meta import LeanQbe.T.Arm64.Examples.NativeCec.Enc6
meta import LeanQbe.T.Arm64.Examples.NativeCec.Lit

/-!
# Pass-3 Kernel Validation Shard 6/16 for Arm64 `NativeCec`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCec

open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

arm64_walk_shard wk20 := ds20 on cecImg using cecMeta at 20
public theorem abiClean_ds20 : abiClean ds20 = true := by t_kernel_rfl
public theorem noLitAddr_ds20 : noLitAddrProg ds20 = true := by t_kernel_rfl

arm64_walk_shard wk21 := ds21 on cecImg using cecMeta at 21
public theorem abiClean_ds21 : abiClean ds21 = true := by t_kernel_rfl
public theorem noLitAddr_ds21 : noLitAddrProg ds21 = true := by t_kernel_rfl

arm64_walk_shard wk22 := ds22 on cecImg using cecMeta at 22
public theorem abiClean_ds22 : abiClean ds22 = true := by t_kernel_rfl
public theorem noLitAddr_ds22 : noLitAddrProg ds22 = true := by t_kernel_rfl

end LeanQbe.T.Arm64.Examples.NativeCec
