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
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc11
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc11
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Lit

/-!
# Pass-3 Kernel Validation Shard 11/16 for Arm64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCecFd

open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

arm64_walk_shard wk37 := NativeCec.ds37 on cecFdImg using cecFdMeta at 37
public theorem abiClean_ds37 : abiClean NativeCec.ds37 = true := by t_kernel_rfl
public theorem noLitAddr_ds37 : noLitAddrProg NativeCec.ds37 = true := by t_kernel_rfl

arm64_walk_shard wk38 := NativeCec.ds38 on cecFdImg using cecFdMeta at 38
public theorem abiClean_ds38 : abiClean NativeCec.ds38 = true := by t_kernel_rfl
public theorem noLitAddr_ds38 : noLitAddrProg NativeCec.ds38 = true := by t_kernel_rfl

arm64_walk_shard wk39 := NativeCec.ds39 on cecFdImg using cecFdMeta at 39
public theorem abiClean_ds39 : abiClean NativeCec.ds39 = true := by t_kernel_rfl
public theorem noLitAddr_ds39 : noLitAddrProg NativeCec.ds39 = true := by t_kernel_rfl

end LeanQbe.T.Arm64.Examples.NativeCecFd
