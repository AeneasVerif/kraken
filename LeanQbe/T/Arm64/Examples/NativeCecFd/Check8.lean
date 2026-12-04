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
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Meta
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc8
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc8
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Lit

/-!
# Pass-3 Kernel Validation Shard 8/16 for Arm64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCecFd

open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

arm64_walk_shard wk28 := NativeCec.ds28 on cecFdImg using cecFdMeta at 28
public theorem abiClean_ds28 : abiClean NativeCec.ds28 = true := by t_kernel_rfl
public theorem noLitAddr_ds28 : noLitAddrProg NativeCec.ds28 = true := by t_kernel_rfl

arm64_walk_shard wk29 := NativeCec.ds29 on cecFdImg using cecFdMeta at 29
public theorem abiClean_ds29 : abiClean NativeCec.ds29 = true := by t_kernel_rfl
public theorem noLitAddr_ds29 : noLitAddrProg NativeCec.ds29 = true := by t_kernel_rfl

arm64_walk_shard wk30 := NativeCec.ds30 on cecFdImg using cecFdMeta at 30
public theorem abiClean_ds30 : abiClean NativeCec.ds30 = true := by t_kernel_rfl
public theorem noLitAddr_ds30 : noLitAddrProg NativeCec.ds30 = true := by t_kernel_rfl

end LeanQbe.T.Arm64.Examples.NativeCecFd
