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
public import LeanQbe.T.Arm64.Examples.NativeCec.Enc8
public import LeanQbe.T.Arm64.Examples.NativeCec.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Arm64.Examples.NativeCec.Meta
meta import LeanQbe.T.Arm64.Examples.NativeCec.Enc8
meta import LeanQbe.T.Arm64.Examples.NativeCec.Lit

/-!
# Pass-3 Kernel Validation Shard 8/16 for Arm64 `NativeCec`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCec

open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

arm64_walk_shard wk26 := ds26 on cecImg using cecMeta at 26
public theorem abiClean_ds26 : abiClean ds26 = true := by t_kernel_rfl
public theorem noLitAddr_ds26 : noLitAddrProg ds26 = true := by t_kernel_rfl

arm64_walk_shard wk27 := ds27 on cecImg using cecMeta at 27
public theorem abiClean_ds27 : abiClean ds27 = true := by t_kernel_rfl
public theorem noLitAddr_ds27 : noLitAddrProg ds27 = true := by t_kernel_rfl

arm64_walk_shard wk28 := ds28 on cecImg using cecMeta at 28
public theorem abiClean_ds28 : abiClean ds28 = true := by t_kernel_rfl
public theorem noLitAddr_ds28 : noLitAddrProg ds28 = true := by t_kernel_rfl

end LeanQbe.T.Arm64.Examples.NativeCec
