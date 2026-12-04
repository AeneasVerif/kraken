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
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc4
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc4
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Lit

/-!
# Pass-3 Kernel Validation Shard 4/16 for Arm64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCecFd

open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

arm64_walk_shard wk16 := NativeCec.ds16 on cecFdImg using cecFdMeta at 16
public theorem abiClean_ds16 : abiClean NativeCec.ds16 = true := by t_kernel_rfl
public theorem noLitAddr_ds16 : noLitAddrProg NativeCec.ds16 = true := by t_kernel_rfl

arm64_walk_shard wk17 := NativeCec.ds17 on cecFdImg using cecFdMeta at 17
public theorem abiClean_ds17 : abiClean NativeCec.ds17 = true := by t_kernel_rfl
public theorem noLitAddr_ds17 : noLitAddrProg NativeCec.ds17 = true := by t_kernel_rfl

arm64_walk_shard wk18 := NativeCec.ds18 on cecFdImg using cecFdMeta at 18
public theorem abiClean_ds18 : abiClean NativeCec.ds18 = true := by t_kernel_rfl
public theorem noLitAddr_ds18 : noLitAddrProg NativeCec.ds18 = true := by t_kernel_rfl

end LeanQbe.T.Arm64.Examples.NativeCecFd
