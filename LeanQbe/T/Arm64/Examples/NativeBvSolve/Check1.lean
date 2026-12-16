/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
public import LeanQbe.T.Arm64.Native.AbiClean
public import LeanQbe.T.Arm64.Native.ByteSemDecode
public import LeanQbe.T.Arm64.Examples.NativeBvSolve.Chunks
import LeanQbe.T.Arm64.Examples.NativeBvSolve.Meta
public import LeanQbe.T.Arm64.Examples.NativeBvSolve.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeBvSolve.Chunks
meta import LeanQbe.T.Arm64.Examples.NativeBvSolve.Meta
meta import LeanQbe.T.Arm64.Examples.NativeBvSolve.Lit

/-!
# Pass-3 Kernel Validation Shard 1/4 (`wk14..wk27`) for Arm64 `NativeBvSolve`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeBvSolve

open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

arm64_walk_shard wk14 := ds14 on bvSolveImg using bvSolveMeta at 14
public theorem abiClean_ds14 : abiClean ds14 = true := by t_kernel_rfl
public theorem noLitAddr_ds14 : noLitAddrProg ds14 = true := by t_kernel_rfl

arm64_walk_shard wk15 := ds15 on bvSolveImg using bvSolveMeta at 15
public theorem abiClean_ds15 : abiClean ds15 = true := by t_kernel_rfl
public theorem noLitAddr_ds15 : noLitAddrProg ds15 = true := by t_kernel_rfl

arm64_walk_shard wk16 := ds16 on bvSolveImg using bvSolveMeta at 16
public theorem abiClean_ds16 : abiClean ds16 = true := by t_kernel_rfl
public theorem noLitAddr_ds16 : noLitAddrProg ds16 = true := by t_kernel_rfl

arm64_walk_shard wk17 := ds17 on bvSolveImg using bvSolveMeta at 17
public theorem abiClean_ds17 : abiClean ds17 = true := by t_kernel_rfl
public theorem noLitAddr_ds17 : noLitAddrProg ds17 = true := by t_kernel_rfl

arm64_walk_shard wk18 := ds18 on bvSolveImg using bvSolveMeta at 18
public theorem abiClean_ds18 : abiClean ds18 = true := by t_kernel_rfl
public theorem noLitAddr_ds18 : noLitAddrProg ds18 = true := by t_kernel_rfl

arm64_walk_shard wk19 := ds19 on bvSolveImg using bvSolveMeta at 19
public theorem abiClean_ds19 : abiClean ds19 = true := by t_kernel_rfl
public theorem noLitAddr_ds19 : noLitAddrProg ds19 = true := by t_kernel_rfl

arm64_walk_shard wk20 := ds20 on bvSolveImg using bvSolveMeta at 20
public theorem abiClean_ds20 : abiClean ds20 = true := by t_kernel_rfl
public theorem noLitAddr_ds20 : noLitAddrProg ds20 = true := by t_kernel_rfl

arm64_walk_shard wk21 := ds21 on bvSolveImg using bvSolveMeta at 21
public theorem abiClean_ds21 : abiClean ds21 = true := by t_kernel_rfl
public theorem noLitAddr_ds21 : noLitAddrProg ds21 = true := by t_kernel_rfl

arm64_walk_shard wk22 := ds22 on bvSolveImg using bvSolveMeta at 22
public theorem abiClean_ds22 : abiClean ds22 = true := by t_kernel_rfl
public theorem noLitAddr_ds22 : noLitAddrProg ds22 = true := by t_kernel_rfl

arm64_walk_shard wk23 := ds23 on bvSolveImg using bvSolveMeta at 23
public theorem abiClean_ds23 : abiClean ds23 = true := by t_kernel_rfl
public theorem noLitAddr_ds23 : noLitAddrProg ds23 = true := by t_kernel_rfl

arm64_walk_shard wk24 := ds24 on bvSolveImg using bvSolveMeta at 24
public theorem abiClean_ds24 : abiClean ds24 = true := by t_kernel_rfl
public theorem noLitAddr_ds24 : noLitAddrProg ds24 = true := by t_kernel_rfl

arm64_walk_shard wk25 := ds25 on bvSolveImg using bvSolveMeta at 25
public theorem abiClean_ds25 : abiClean ds25 = true := by t_kernel_rfl
public theorem noLitAddr_ds25 : noLitAddrProg ds25 = true := by t_kernel_rfl

arm64_walk_shard wk26 := ds26 on bvSolveImg using bvSolveMeta at 26
public theorem abiClean_ds26 : abiClean ds26 = true := by t_kernel_rfl
public theorem noLitAddr_ds26 : noLitAddrProg ds26 = true := by t_kernel_rfl

arm64_walk_shard wk27 := ds27 on bvSolveImg using bvSolveMeta at 27
public theorem abiClean_ds27 : abiClean ds27 = true := by t_kernel_rfl
public theorem noLitAddr_ds27 : noLitAddrProg ds27 = true := by t_kernel_rfl

end LeanQbe.T.Arm64.Examples.NativeBvSolve
