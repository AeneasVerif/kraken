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
public import LeanQbe.T.Arm64.Examples.NativeCec.Enc12
public import LeanQbe.T.Arm64.Examples.NativeCec.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Arm64.Examples.NativeCec.Meta
meta import LeanQbe.T.Arm64.Examples.NativeCec.Enc12
meta import LeanQbe.T.Arm64.Examples.NativeCec.Lit

/-!
# Pass-3 Kernel Validation Shard 12/16 for Arm64 `NativeCec`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCec

open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

arm64_walk_shard wk38 := ds38 on cecImg using cecMeta at 38
public theorem abiClean_ds38 : abiClean ds38 = true := by t_kernel_rfl
public theorem noLitAddr_ds38 : noLitAddrProg ds38 = true := by t_kernel_rfl

arm64_walk_shard wk39 := ds39 on cecImg using cecMeta at 39
public theorem abiClean_ds39 : abiClean ds39 = true := by t_kernel_rfl
public theorem noLitAddr_ds39 : noLitAddrProg ds39 = true := by t_kernel_rfl

arm64_walk_shard wk40 := ds40 on cecImg using cecMeta at 40
public theorem abiClean_ds40 : abiClean ds40 = true := by t_kernel_rfl
public theorem noLitAddr_ds40 : noLitAddrProg ds40 = true := by t_kernel_rfl

end LeanQbe.T.Arm64.Examples.NativeCec
