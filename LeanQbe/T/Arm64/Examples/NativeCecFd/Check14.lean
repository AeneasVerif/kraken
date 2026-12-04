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
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc14
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc14
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Lit

/-!
# Pass-3 Kernel Validation Shard 14/16 for Arm64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCecFd

open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

arm64_walk_shard wk46 := NativeCec.ds46 on cecFdImg using cecFdMeta at 46
public theorem abiClean_ds46 : abiClean NativeCec.ds46 = true := by t_kernel_rfl
public theorem noLitAddr_ds46 : noLitAddrProg NativeCec.ds46 = true := by t_kernel_rfl

arm64_walk_shard wk47 := NativeCec.ds47 on cecFdImg using cecFdMeta at 47
public theorem abiClean_ds47 : abiClean NativeCec.ds47 = true := by t_kernel_rfl
public theorem noLitAddr_ds47 : noLitAddrProg NativeCec.ds47 = true := by t_kernel_rfl

arm64_walk_shard wk48 := NativeCec.ds48 on cecFdImg using cecFdMeta at 48
public theorem abiClean_ds48 : abiClean NativeCec.ds48 = true := by t_kernel_rfl
public theorem noLitAddr_ds48 : noLitAddrProg NativeCec.ds48 = true := by t_kernel_rfl

end LeanQbe.T.Arm64.Examples.NativeCecFd
