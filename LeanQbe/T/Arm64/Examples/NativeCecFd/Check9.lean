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
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc9
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc9
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Lit

/-!
# Pass-3 Kernel Validation Shard 9/16 for Arm64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCecFd

open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

arm64_walk_shard wk31 := NativeCec.ds31 on cecFdImg using cecFdMeta at 31
public theorem abiClean_ds31 : abiClean NativeCec.ds31 = true := by t_kernel_rfl
public theorem noLitAddr_ds31 : noLitAddrProg NativeCec.ds31 = true := by t_kernel_rfl

arm64_walk_shard wk32 := NativeCec.ds32 on cecFdImg using cecFdMeta at 32
public theorem abiClean_ds32 : abiClean NativeCec.ds32 = true := by t_kernel_rfl
public theorem noLitAddr_ds32 : noLitAddrProg NativeCec.ds32 = true := by t_kernel_rfl

arm64_walk_shard wk33 := NativeCec.ds33 on cecFdImg using cecFdMeta at 33
public theorem abiClean_ds33 : abiClean NativeCec.ds33 = true := by t_kernel_rfl
public theorem noLitAddr_ds33 : noLitAddrProg NativeCec.ds33 = true := by t_kernel_rfl

end LeanQbe.T.Arm64.Examples.NativeCecFd
