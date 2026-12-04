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
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc10
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc10
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Lit

/-!
# Pass-3 Kernel Validation Shard 10/16 for Arm64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCecFd

open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

arm64_walk_shard wk34 := NativeCec.ds34 on cecFdImg using cecFdMeta at 34
public theorem abiClean_ds34 : abiClean NativeCec.ds34 = true := by t_kernel_rfl
public theorem noLitAddr_ds34 : noLitAddrProg NativeCec.ds34 = true := by t_kernel_rfl

arm64_walk_shard wk35 := NativeCec.ds35 on cecFdImg using cecFdMeta at 35
public theorem abiClean_ds35 : abiClean NativeCec.ds35 = true := by t_kernel_rfl
public theorem noLitAddr_ds35 : noLitAddrProg NativeCec.ds35 = true := by t_kernel_rfl

arm64_walk_shard wk36 := NativeCec.ds36 on cecFdImg using cecFdMeta at 36
public theorem abiClean_ds36 : abiClean NativeCec.ds36 = true := by t_kernel_rfl
public theorem noLitAddr_ds36 : noLitAddrProg NativeCec.ds36 = true := by t_kernel_rfl

end LeanQbe.T.Arm64.Examples.NativeCecFd
