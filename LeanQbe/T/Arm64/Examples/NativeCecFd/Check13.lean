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
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc13
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc13
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Lit

/-!
# Pass-3 Kernel Validation Shard 13/16 for Arm64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCecFd

open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

arm64_walk_shard wk43 := NativeCec.ds43 on cecFdImg using cecFdMeta at 43
public theorem abiClean_ds43 : abiClean NativeCec.ds43 = true := by t_kernel_rfl
public theorem noLitAddr_ds43 : noLitAddrProg NativeCec.ds43 = true := by t_kernel_rfl

arm64_walk_shard wk44 := NativeCec.ds44 on cecFdImg using cecFdMeta at 44
public theorem abiClean_ds44 : abiClean NativeCec.ds44 = true := by t_kernel_rfl
public theorem noLitAddr_ds44 : noLitAddrProg NativeCec.ds44 = true := by t_kernel_rfl

arm64_walk_shard wk45 := NativeCec.ds45 on cecFdImg using cecFdMeta at 45
public theorem abiClean_ds45 : abiClean NativeCec.ds45 = true := by t_kernel_rfl
public theorem noLitAddr_ds45 : noLitAddrProg NativeCec.ds45 = true := by t_kernel_rfl

end LeanQbe.T.Arm64.Examples.NativeCecFd
