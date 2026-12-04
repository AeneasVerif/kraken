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
# Pass-3 Kernel Validation Shard 1/16 for Arm64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCecFd

open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

arm64_walk_shard wk4 := NativeCec.ds4 on cecFdImg using cecFdMeta at 4
public theorem abiClean_ds4 : abiClean NativeCec.ds4 = true := by t_kernel_rfl
public theorem noLitAddr_ds4 : noLitAddrProg NativeCec.ds4 = true := by t_kernel_rfl

arm64_walk_shard wk5 := NativeCec.ds5 on cecFdImg using cecFdMeta at 5
public theorem abiClean_ds5 : abiClean NativeCec.ds5 = true := by t_kernel_rfl
public theorem noLitAddr_ds5 : noLitAddrProg NativeCec.ds5 = true := by t_kernel_rfl

arm64_walk_shard wk6 := NativeCec.ds6 on cecFdImg using cecFdMeta at 6
public theorem abiClean_ds6 : abiClean NativeCec.ds6 = true := by t_kernel_rfl
public theorem noLitAddr_ds6 : noLitAddrProg NativeCec.ds6 = true := by t_kernel_rfl

arm64_walk_shard wk7 := NativeCec.ds7 on cecFdImg using cecFdMeta at 7
public theorem abiClean_ds7 : abiClean NativeCec.ds7 = true := by t_kernel_rfl
public theorem noLitAddr_ds7 : noLitAddrProg NativeCec.ds7 = true := by t_kernel_rfl

end LeanQbe.T.Arm64.Examples.NativeCecFd
