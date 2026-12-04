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
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc3
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc3
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Lit

/-!
# Pass-3 Kernel Validation Shard 3/16 for Arm64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCecFd

open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

arm64_walk_shard wk12 := NativeCec.ds12 on cecFdImg using cecFdMeta at 12
public theorem abiClean_ds12 : abiClean NativeCec.ds12 = true := by t_kernel_rfl
public theorem noLitAddr_ds12 : noLitAddrProg NativeCec.ds12 = true := by t_kernel_rfl

arm64_walk_shard wk13 := NativeCec.ds13 on cecFdImg using cecFdMeta at 13
public theorem abiClean_ds13 : abiClean NativeCec.ds13 = true := by t_kernel_rfl
public theorem noLitAddr_ds13 : noLitAddrProg NativeCec.ds13 = true := by t_kernel_rfl

arm64_walk_shard wk14 := NativeCec.ds14 on cecFdImg using cecFdMeta at 14
public theorem abiClean_ds14 : abiClean NativeCec.ds14 = true := by t_kernel_rfl
public theorem noLitAddr_ds14 : noLitAddrProg NativeCec.ds14 = true := by t_kernel_rfl

arm64_walk_shard wk15 := NativeCec.ds15 on cecFdImg using cecFdMeta at 15
public theorem abiClean_ds15 : abiClean NativeCec.ds15 = true := by t_kernel_rfl
public theorem noLitAddr_ds15 : noLitAddrProg NativeCec.ds15 = true := by t_kernel_rfl

end LeanQbe.T.Arm64.Examples.NativeCecFd
