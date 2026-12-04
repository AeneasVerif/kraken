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
public import LeanQbe.T.Arm64.Examples.NativeCec.Enc14
public import LeanQbe.T.Arm64.Examples.NativeCec.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Arm64.Examples.NativeCec.Meta
meta import LeanQbe.T.Arm64.Examples.NativeCec.Enc14
meta import LeanQbe.T.Arm64.Examples.NativeCec.Lit

/-!
# Pass-3 Kernel Validation Shard 14/16 for Arm64 `NativeCec`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCec

open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

arm64_walk_shard wk44 := ds44 on cecImg using cecMeta at 44
public theorem abiClean_ds44 : abiClean ds44 = true := by t_kernel_rfl
public theorem noLitAddr_ds44 : noLitAddrProg ds44 = true := by t_kernel_rfl

arm64_walk_shard wk45 := ds45 on cecImg using cecMeta at 45
public theorem abiClean_ds45 : abiClean ds45 = true := by t_kernel_rfl
public theorem noLitAddr_ds45 : noLitAddrProg ds45 = true := by t_kernel_rfl

arm64_walk_shard wk46 := ds46 on cecImg using cecMeta at 46
public theorem abiClean_ds46 : abiClean ds46 = true := by t_kernel_rfl
public theorem noLitAddr_ds46 : noLitAddrProg ds46 = true := by t_kernel_rfl

end LeanQbe.T.Arm64.Examples.NativeCec
