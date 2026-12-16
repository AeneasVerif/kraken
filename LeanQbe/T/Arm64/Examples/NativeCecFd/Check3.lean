/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
public import LeanQbe.T.Arm64.Native.AbiClean
public import LeanQbe.T.Arm64.Native.ByteSemDecode
public import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Chunks
import LeanQbe.T.Arm64.Examples.NativeCecFd.Meta
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Chunks
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Lit

/-!
# Pass-3 Kernel Validation Shard 3/4 (`wk42..wk55`) for Arm64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCecFd

open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

arm64_walk_shard wk42 := NativeCec.ds42 on cecFdImg using cecFdMeta at 42

arm64_walk_shard wk43 := NativeCec.ds43 on cecFdImg using cecFdMeta at 43

arm64_walk_shard wk44 := NativeCec.ds44 on cecFdImg using cecFdMeta at 44

arm64_walk_shard wk45 := NativeCec.ds45 on cecFdImg using cecFdMeta at 45

arm64_walk_shard wk46 := NativeCec.ds46 on cecFdImg using cecFdMeta at 46

arm64_walk_shard wk47 := NativeCec.ds47 on cecFdImg using cecFdMeta at 47

arm64_walk_shard wk48 := NativeCec.ds48 on cecFdImg using cecFdMeta at 48

arm64_walk_shard wk49 := NativeCec.ds49 on cecFdImg using cecFdMeta at 49

arm64_walk_shard wk50 := NativeCec.ds50 on cecFdImg using cecFdMeta at 50

arm64_walk_shard wk51 := NativeCec.ds51 on cecFdImg using cecFdMeta at 51

arm64_walk_shard wk52 := NativeCec.ds52 on cecFdImg using cecFdMeta at 52

arm64_walk_shard wk53 := NativeCec.ds53 on cecFdImg using cecFdMeta at 53

arm64_walk_shard wk54 := ds54 on cecFdImg using cecFdMeta at 54
public theorem abiClean_ds54 : abiClean ds54 = true := by t_kernel_rfl
public theorem noLitAddr_ds54 : noLitAddrProg ds54 = true := by t_kernel_rfl

arm64_walk_shard wk55 := ds55 on cecFdImg using cecFdMeta at 55
public theorem abiClean_ds55 : abiClean ds55 = true := by t_kernel_rfl
public theorem noLitAddr_ds55 : noLitAddrProg ds55 = true := by t_kernel_rfl

end LeanQbe.T.Arm64.Examples.NativeCecFd
