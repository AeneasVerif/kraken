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
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc5
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc5
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Lit

/-!
# Pass-3 Kernel Validation Shard 5/16 for Arm64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCecFd

open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

arm64_walk_shard wk19 := NativeCec.ds19 on cecFdImg using cecFdMeta at 19
public theorem abiClean_ds19 : abiClean NativeCec.ds19 = true := by t_kernel_rfl
public theorem noLitAddr_ds19 : noLitAddrProg NativeCec.ds19 = true := by t_kernel_rfl

arm64_walk_shard wk20 := NativeCec.ds20 on cecFdImg using cecFdMeta at 20
public theorem abiClean_ds20 : abiClean NativeCec.ds20 = true := by t_kernel_rfl
public theorem noLitAddr_ds20 : noLitAddrProg NativeCec.ds20 = true := by t_kernel_rfl

arm64_walk_shard wk21 := NativeCec.ds21 on cecFdImg using cecFdMeta at 21
public theorem abiClean_ds21 : abiClean NativeCec.ds21 = true := by t_kernel_rfl
public theorem noLitAddr_ds21 : noLitAddrProg NativeCec.ds21 = true := by t_kernel_rfl

end LeanQbe.T.Arm64.Examples.NativeCecFd
