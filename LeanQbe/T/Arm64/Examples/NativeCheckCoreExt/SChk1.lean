/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Arm64.Native.AbiClean
public import LeanQbe.T.Arm64.Native.ByteSemDecode
public import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SCert
public import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SMeta
public import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SLit
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SCert
meta import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SMeta
meta import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SLit

/-!
# Pass-3 Kernel Validation, `abiClean`, & `noLitAddrProg` Shard 1/2 (Arm64 `NativeCheckCoreExt`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCheckCoreExt

open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

arm64_walk_shard wk12 := ds12 on cceImg using cceMeta at 12
public theorem abiClean_ds12 : abiClean ds12 = true := by t_kernel_rfl
public theorem noLitAddr_ds12 : noLitAddrProg ds12 = true := by t_kernel_rfl

arm64_walk_shard wk13 := ds13 on cceImg using cceMeta at 13
public theorem abiClean_ds13 : abiClean ds13 = true := by t_kernel_rfl
public theorem noLitAddr_ds13 : noLitAddrProg ds13 = true := by t_kernel_rfl

arm64_walk_shard wk14 := ds14 on cceImg using cceMeta at 14
public theorem abiClean_ds14 : abiClean ds14 = true := by t_kernel_rfl
public theorem noLitAddr_ds14 : noLitAddrProg ds14 = true := by t_kernel_rfl

arm64_walk_shard wk15 := ds15 on cceImg using cceMeta at 15
public theorem abiClean_ds15 : abiClean ds15 = true := by t_kernel_rfl
public theorem noLitAddr_ds15 : noLitAddrProg ds15 = true := by t_kernel_rfl

arm64_walk_shard wk16 := ds16 on cceImg using cceMeta at 16
public theorem abiClean_ds16 : abiClean ds16 = true := by t_kernel_rfl
public theorem noLitAddr_ds16 : noLitAddrProg ds16 = true := by t_kernel_rfl

arm64_walk_shard wk17 := ds17 on cceImg using cceMeta at 17
public theorem abiClean_ds17 : abiClean ds17 = true := by t_kernel_rfl
public theorem noLitAddr_ds17 : noLitAddrProg ds17 = true := by t_kernel_rfl

arm64_walk_shard wk18 := ds18 on cceImg using cceMeta at 18
public theorem abiClean_ds18 : abiClean ds18 = true := by t_kernel_rfl
public theorem noLitAddr_ds18 : noLitAddrProg ds18 = true := by t_kernel_rfl

arm64_walk_shard wk19 := ds19 on cceImg using cceMeta at 19
public theorem abiClean_ds19 : abiClean ds19 = true := by t_kernel_rfl
public theorem noLitAddr_ds19 : noLitAddrProg ds19 = true := by t_kernel_rfl

arm64_walk_shard wk20 := ds20 on cceImg using cceMeta at 20
public theorem abiClean_ds20 : abiClean ds20 = true := by t_kernel_rfl
public theorem noLitAddr_ds20 : noLitAddrProg ds20 = true := by t_kernel_rfl

arm64_walk_shard wk21 := ds21 on cceImg using cceMeta at 21
public theorem abiClean_ds21 : abiClean ds21 = true := by t_kernel_rfl
public theorem noLitAddr_ds21 : noLitAddrProg ds21 = true := by t_kernel_rfl

arm64_walk_shard wk22 := ds22 on cceImg using cceMeta at 22
public theorem abiClean_ds22 : abiClean ds22 = true := by t_kernel_rfl
public theorem noLitAddr_ds22 : noLitAddrProg ds22 = true := by t_kernel_rfl

end LeanQbe.T.Arm64.Examples.NativeCheckCoreExt
