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
# Pass-3 Kernel Validation Shard 2/4 (`wk28..wk40`) for Arm64 `NativeBvSolve`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeBvSolve

open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

arm64_walk_shard wk28 := ds28 on bvSolveImg using bvSolveMeta at 28
public theorem abiClean_ds28 : abiClean ds28 = true := by t_kernel_rfl
public theorem noLitAddr_ds28 : noLitAddrProg ds28 = true := by t_kernel_rfl

arm64_walk_shard wk29 := ds29 on bvSolveImg using bvSolveMeta at 29
public theorem abiClean_ds29 : abiClean ds29 = true := by t_kernel_rfl
public theorem noLitAddr_ds29 : noLitAddrProg ds29 = true := by t_kernel_rfl

arm64_walk_shard wk30 := ds30 on bvSolveImg using bvSolveMeta at 30
public theorem abiClean_ds30 : abiClean ds30 = true := by t_kernel_rfl
public theorem noLitAddr_ds30 : noLitAddrProg ds30 = true := by t_kernel_rfl

arm64_walk_shard wk31 := ds31 on bvSolveImg using bvSolveMeta at 31
public theorem abiClean_ds31 : abiClean ds31 = true := by t_kernel_rfl
public theorem noLitAddr_ds31 : noLitAddrProg ds31 = true := by t_kernel_rfl

arm64_walk_shard wk32 := ds32 on bvSolveImg using bvSolveMeta at 32
public theorem abiClean_ds32 : abiClean ds32 = true := by t_kernel_rfl
public theorem noLitAddr_ds32 : noLitAddrProg ds32 = true := by t_kernel_rfl

arm64_walk_shard wk33 := ds33 on bvSolveImg using bvSolveMeta at 33
public theorem abiClean_ds33 : abiClean ds33 = true := by t_kernel_rfl
public theorem noLitAddr_ds33 : noLitAddrProg ds33 = true := by t_kernel_rfl

arm64_walk_shard wk34 := ds34 on bvSolveImg using bvSolveMeta at 34
public theorem abiClean_ds34 : abiClean ds34 = true := by t_kernel_rfl
public theorem noLitAddr_ds34 : noLitAddrProg ds34 = true := by t_kernel_rfl

arm64_walk_shard wk35 := ds35 on bvSolveImg using bvSolveMeta at 35
public theorem abiClean_ds35 : abiClean ds35 = true := by t_kernel_rfl
public theorem noLitAddr_ds35 : noLitAddrProg ds35 = true := by t_kernel_rfl

arm64_walk_shard wk36 := ds36 on bvSolveImg using bvSolveMeta at 36
public theorem abiClean_ds36 : abiClean ds36 = true := by t_kernel_rfl
public theorem noLitAddr_ds36 : noLitAddrProg ds36 = true := by t_kernel_rfl

arm64_walk_shard wk37 := ds37 on bvSolveImg using bvSolveMeta at 37
public theorem abiClean_ds37 : abiClean ds37 = true := by t_kernel_rfl
public theorem noLitAddr_ds37 : noLitAddrProg ds37 = true := by t_kernel_rfl

arm64_walk_shard wk38 := ds38 on bvSolveImg using bvSolveMeta at 38
public theorem abiClean_ds38 : abiClean ds38 = true := by t_kernel_rfl
public theorem noLitAddr_ds38 : noLitAddrProg ds38 = true := by t_kernel_rfl

arm64_walk_shard wk39 := ds39 on bvSolveImg using bvSolveMeta at 39
public theorem abiClean_ds39 : abiClean ds39 = true := by t_kernel_rfl
public theorem noLitAddr_ds39 : noLitAddrProg ds39 = true := by t_kernel_rfl

arm64_walk_shard wk40 := ds40 on bvSolveImg using bvSolveMeta at 40
public theorem abiClean_ds40 : abiClean ds40 = true := by t_kernel_rfl
public theorem noLitAddr_ds40 : noLitAddrProg ds40 = true := by t_kernel_rfl

end LeanQbe.T.Arm64.Examples.NativeBvSolve
