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
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc1
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc1
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Lit

/-!
# Pass-3 Kernel Validation Shard 1/26 for Arm64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCecFd

open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

arm64_walk_shard wk2 := NativeCec.ds2 on cecFdImg using cecFdMeta at 2
public theorem abiClean_ds2 : abiClean NativeCec.ds2 = true := by t_kernel_rfl
public theorem noLitAddr_ds2 : noLitAddrProg NativeCec.ds2 = true := by t_kernel_rfl

arm64_walk_shard wk3 := NativeCec.ds3 on cecFdImg using cecFdMeta at 3
public theorem abiClean_ds3 : abiClean NativeCec.ds3 = true := by t_kernel_rfl
public theorem noLitAddr_ds3 : noLitAddrProg NativeCec.ds3 = true := by t_kernel_rfl

end LeanQbe.T.Arm64.Examples.NativeCecFd
