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
import LeanQbe.T.Arm64.Examples.NativeCec.Meta
public import LeanQbe.T.Arm64.Examples.NativeCec.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Arm64.Examples.NativeCec.Meta
meta import LeanQbe.T.Arm64.Examples.NativeCec.Lit

/-!
# Pass-3 Kernel Validation Shard 3/4 (`wk41..wk53`) for Arm64 `NativeCec`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCec

open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

arm64_walk_shard wk41 := ds41 on cecImg using cecMeta at 41
public theorem abiClean_ds41 : abiClean ds41 = true := by t_kernel_rfl
public theorem noLitAddr_ds41 : noLitAddrProg ds41 = true := by t_kernel_rfl

arm64_walk_shard wk42 := ds42 on cecImg using cecMeta at 42
public theorem abiClean_ds42 : abiClean ds42 = true := by t_kernel_rfl
public theorem noLitAddr_ds42 : noLitAddrProg ds42 = true := by t_kernel_rfl

arm64_walk_shard wk43 := ds43 on cecImg using cecMeta at 43
public theorem abiClean_ds43 : abiClean ds43 = true := by t_kernel_rfl
public theorem noLitAddr_ds43 : noLitAddrProg ds43 = true := by t_kernel_rfl

arm64_walk_shard wk44 := ds44 on cecImg using cecMeta at 44
public theorem abiClean_ds44 : abiClean ds44 = true := by t_kernel_rfl
public theorem noLitAddr_ds44 : noLitAddrProg ds44 = true := by t_kernel_rfl

arm64_walk_shard wk45 := ds45 on cecImg using cecMeta at 45
public theorem abiClean_ds45 : abiClean ds45 = true := by t_kernel_rfl
public theorem noLitAddr_ds45 : noLitAddrProg ds45 = true := by t_kernel_rfl

arm64_walk_shard wk46 := ds46 on cecImg using cecMeta at 46
public theorem abiClean_ds46 : abiClean ds46 = true := by t_kernel_rfl
public theorem noLitAddr_ds46 : noLitAddrProg ds46 = true := by t_kernel_rfl

arm64_walk_shard wk47 := ds47 on cecImg using cecMeta at 47
public theorem abiClean_ds47 : abiClean ds47 = true := by t_kernel_rfl
public theorem noLitAddr_ds47 : noLitAddrProg ds47 = true := by t_kernel_rfl

arm64_walk_shard wk48 := ds48 on cecImg using cecMeta at 48
public theorem abiClean_ds48 : abiClean ds48 = true := by t_kernel_rfl
public theorem noLitAddr_ds48 : noLitAddrProg ds48 = true := by t_kernel_rfl

arm64_walk_shard wk49 := ds49 on cecImg using cecMeta at 49
public theorem abiClean_ds49 : abiClean ds49 = true := by t_kernel_rfl
public theorem noLitAddr_ds49 : noLitAddrProg ds49 = true := by t_kernel_rfl

arm64_walk_shard wk50 := ds50 on cecImg using cecMeta at 50
public theorem abiClean_ds50 : abiClean ds50 = true := by t_kernel_rfl
public theorem noLitAddr_ds50 : noLitAddrProg ds50 = true := by t_kernel_rfl

arm64_walk_shard wk51 := ds51 on cecImg using cecMeta at 51
public theorem abiClean_ds51 : abiClean ds51 = true := by t_kernel_rfl
public theorem noLitAddr_ds51 : noLitAddrProg ds51 = true := by t_kernel_rfl

arm64_walk_shard wk52 := ds52 on cecImg using cecMeta at 52
public theorem abiClean_ds52 : abiClean ds52 = true := by t_kernel_rfl
public theorem noLitAddr_ds52 : noLitAddrProg ds52 = true := by t_kernel_rfl

arm64_walk_shard wk53 := ds53 on cecImg using cecMeta at 53
public theorem abiClean_ds53 : abiClean ds53 = true := by t_kernel_rfl
public theorem noLitAddr_ds53 : noLitAddrProg ds53 = true := by t_kernel_rfl

end LeanQbe.T.Arm64.Examples.NativeCec
