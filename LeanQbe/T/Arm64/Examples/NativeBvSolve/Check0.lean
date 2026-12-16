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
# Pass-3 Kernel Validation Shard 0/4 (`wk0..wk13`) for Arm64 `NativeBvSolve`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeBvSolve

open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

arm64_walk_shard wk0 := ds0 on bvSolveImg using bvSolveMeta at 0
public theorem abiClean_ds0 : abiClean ds0 = true := by t_kernel_rfl
public theorem noLitAddr_ds0 : noLitAddrProg ds0 = true := by t_kernel_rfl

arm64_walk_shard wk1 := ds1 on bvSolveImg using bvSolveMeta at 1
public theorem abiClean_ds1 : abiClean ds1 = true := by t_kernel_rfl
public theorem noLitAddr_ds1 : noLitAddrProg ds1 = true := by t_kernel_rfl

arm64_walk_shard wk2 := ds2 on bvSolveImg using bvSolveMeta at 2
public theorem abiClean_ds2 : abiClean ds2 = true := by t_kernel_rfl
public theorem noLitAddr_ds2 : noLitAddrProg ds2 = true := by t_kernel_rfl

arm64_walk_shard wk3 := ds3 on bvSolveImg using bvSolveMeta at 3
public theorem abiClean_ds3 : abiClean ds3 = true := by t_kernel_rfl
public theorem noLitAddr_ds3 : noLitAddrProg ds3 = true := by t_kernel_rfl

arm64_walk_shard wk4 := ds4 on bvSolveImg using bvSolveMeta at 4
public theorem abiClean_ds4 : abiClean ds4 = true := by t_kernel_rfl
public theorem noLitAddr_ds4 : noLitAddrProg ds4 = true := by t_kernel_rfl

arm64_walk_shard wk5 := ds5 on bvSolveImg using bvSolveMeta at 5
public theorem abiClean_ds5 : abiClean ds5 = true := by t_kernel_rfl
public theorem noLitAddr_ds5 : noLitAddrProg ds5 = true := by t_kernel_rfl

arm64_walk_shard wk6 := ds6 on bvSolveImg using bvSolveMeta at 6
public theorem abiClean_ds6 : abiClean ds6 = true := by t_kernel_rfl
public theorem noLitAddr_ds6 : noLitAddrProg ds6 = true := by t_kernel_rfl

arm64_walk_shard wk7 := ds7 on bvSolveImg using bvSolveMeta at 7
public theorem abiClean_ds7 : abiClean ds7 = true := by t_kernel_rfl
public theorem noLitAddr_ds7 : noLitAddrProg ds7 = true := by t_kernel_rfl

arm64_walk_shard wk8 := ds8 on bvSolveImg using bvSolveMeta at 8
public theorem abiClean_ds8 : abiClean ds8 = true := by t_kernel_rfl
public theorem noLitAddr_ds8 : noLitAddrProg ds8 = true := by t_kernel_rfl

arm64_walk_shard wk9 := ds9 on bvSolveImg using bvSolveMeta at 9
public theorem abiClean_ds9 : abiClean ds9 = true := by t_kernel_rfl
public theorem noLitAddr_ds9 : noLitAddrProg ds9 = true := by t_kernel_rfl

arm64_walk_shard wk10 := ds10 on bvSolveImg using bvSolveMeta at 10
public theorem abiClean_ds10 : abiClean ds10 = true := by t_kernel_rfl
public theorem noLitAddr_ds10 : noLitAddrProg ds10 = true := by t_kernel_rfl

arm64_walk_shard wk11 := ds11 on bvSolveImg using bvSolveMeta at 11
public theorem abiClean_ds11 : abiClean ds11 = true := by t_kernel_rfl
public theorem noLitAddr_ds11 : noLitAddrProg ds11 = true := by t_kernel_rfl

arm64_walk_shard wk12 := ds12 on bvSolveImg using bvSolveMeta at 12
public theorem abiClean_ds12 : abiClean ds12 = true := by t_kernel_rfl
public theorem noLitAddr_ds12 : noLitAddrProg ds12 = true := by t_kernel_rfl

arm64_walk_shard wk13 := ds13 on bvSolveImg using bvSolveMeta at 13
public theorem abiClean_ds13 : abiClean ds13 = true := by t_kernel_rfl
public theorem noLitAddr_ds13 : noLitAddrProg ds13 = true := by t_kernel_rfl

end LeanQbe.T.Arm64.Examples.NativeBvSolve
