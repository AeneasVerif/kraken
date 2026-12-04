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
public import LeanQbe.T.Arm64.Examples.NativeCec.Enc5
public import LeanQbe.T.Arm64.Examples.NativeCec.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Arm64.Examples.NativeCec.Meta
meta import LeanQbe.T.Arm64.Examples.NativeCec.Enc5
meta import LeanQbe.T.Arm64.Examples.NativeCec.Lit

/-!
# Pass-3 Kernel Validation Shard 5/16 for Arm64 `NativeCec`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCec

open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

arm64_walk_shard wk17 := ds17 on cecImg using cecMeta at 17
public theorem abiClean_ds17 : abiClean ds17 = true := by t_kernel_rfl
public theorem noLitAddr_ds17 : noLitAddrProg ds17 = true := by t_kernel_rfl

arm64_walk_shard wk18 := ds18 on cecImg using cecMeta at 18
public theorem abiClean_ds18 : abiClean ds18 = true := by t_kernel_rfl
public theorem noLitAddr_ds18 : noLitAddrProg ds18 = true := by t_kernel_rfl

arm64_walk_shard wk19 := ds19 on cecImg using cecMeta at 19
public theorem abiClean_ds19 : abiClean ds19 = true := by t_kernel_rfl
public theorem noLitAddr_ds19 : noLitAddrProg ds19 = true := by t_kernel_rfl

end LeanQbe.T.Arm64.Examples.NativeCec
