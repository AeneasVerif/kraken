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
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc12
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc12
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Lit

/-!
# Pass-3 Kernel Validation Shard 12/16 for Arm64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCecFd

open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

arm64_walk_shard wk40 := NativeCec.ds40 on cecFdImg using cecFdMeta at 40
public theorem abiClean_ds40 : abiClean NativeCec.ds40 = true := by t_kernel_rfl
public theorem noLitAddr_ds40 : noLitAddrProg NativeCec.ds40 = true := by t_kernel_rfl

arm64_walk_shard wk41 := NativeCec.ds41 on cecFdImg using cecFdMeta at 41
public theorem abiClean_ds41 : abiClean NativeCec.ds41 = true := by t_kernel_rfl
public theorem noLitAddr_ds41 : noLitAddrProg NativeCec.ds41 = true := by t_kernel_rfl

arm64_walk_shard wk42 := NativeCec.ds42 on cecFdImg using cecFdMeta at 42
public theorem abiClean_ds42 : abiClean NativeCec.ds42 = true := by t_kernel_rfl
public theorem noLitAddr_ds42 : noLitAddrProg NativeCec.ds42 = true := by t_kernel_rfl

end LeanQbe.T.Arm64.Examples.NativeCecFd
