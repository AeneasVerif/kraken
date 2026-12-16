/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Native.ByteSemDecode
public import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
public import LeanQbe.T.Amd64.Examples.NativeBvSolve.Chunks
public import LeanQbe.T.Amd64.Examples.NativeBvSolve.Meta
public import LeanQbe.T.Amd64.Examples.NativeBvSolve.Enc0
public import LeanQbe.T.Amd64.Examples.NativeBvSolve.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeBvSolve.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeBvSolve.Meta
meta import LeanQbe.T.Amd64.Examples.NativeBvSolve.Enc0
meta import LeanQbe.T.Amd64.Examples.NativeBvSolve.Lit

/-!
# Pass-3 Kernel Validation (`chk0..chk53`) for Amd64 `NativeBvSolve`

Reuses `NativeCec.abiClean_ds0..51` and `NativeCec.noBareRel_ds0..51` verbatim; validates only
`abiClean_ds52..53` and `noBareRel_ds52..53` alongside all `54` `x64_check_shard`s.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeBvSolve

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_check_shard chk0 := NativeCec.ds0 with enc0 on bvSolveImg using bvSolveMeta at 0
x64_check_shard chk1 := NativeCec.ds1 with enc1 on bvSolveImg using bvSolveMeta at 1
x64_check_shard chk2 := NativeCec.ds2 with enc2 on bvSolveImg using bvSolveMeta at 2
x64_check_shard chk3 := NativeCec.ds3 with enc3 on bvSolveImg using bvSolveMeta at 3
x64_check_shard chk4 := NativeCec.ds4 with enc4 on bvSolveImg using bvSolveMeta at 4
x64_check_shard chk5 := NativeCec.ds5 with enc5 on bvSolveImg using bvSolveMeta at 5
x64_check_shard chk6 := NativeCec.ds6 with enc6 on bvSolveImg using bvSolveMeta at 6
x64_check_shard chk7 := NativeCec.ds7 with enc7 on bvSolveImg using bvSolveMeta at 7
x64_check_shard chk8 := NativeCec.ds8 with enc8 on bvSolveImg using bvSolveMeta at 8
x64_check_shard chk9 := NativeCec.ds9 with enc9 on bvSolveImg using bvSolveMeta at 9
x64_check_shard chk10 := NativeCec.ds10 with enc10 on bvSolveImg using bvSolveMeta at 10
x64_check_shard chk11 := NativeCec.ds11 with enc11 on bvSolveImg using bvSolveMeta at 11
x64_check_shard chk12 := NativeCec.ds12 with enc12 on bvSolveImg using bvSolveMeta at 12
x64_check_shard chk13 := NativeCec.ds13 with enc13 on bvSolveImg using bvSolveMeta at 13
x64_check_shard chk14 := NativeCec.ds14 with enc14 on bvSolveImg using bvSolveMeta at 14
x64_check_shard chk15 := NativeCec.ds15 with enc15 on bvSolveImg using bvSolveMeta at 15
x64_check_shard chk16 := NativeCec.ds16 with enc16 on bvSolveImg using bvSolveMeta at 16
x64_check_shard chk17 := NativeCec.ds17 with enc17 on bvSolveImg using bvSolveMeta at 17
x64_check_shard chk18 := NativeCec.ds18 with enc18 on bvSolveImg using bvSolveMeta at 18
x64_check_shard chk19 := NativeCec.ds19 with enc19 on bvSolveImg using bvSolveMeta at 19
x64_check_shard chk20 := NativeCec.ds20 with enc20 on bvSolveImg using bvSolveMeta at 20
x64_check_shard chk21 := NativeCec.ds21 with enc21 on bvSolveImg using bvSolveMeta at 21
x64_check_shard chk22 := NativeCec.ds22 with enc22 on bvSolveImg using bvSolveMeta at 22
x64_check_shard chk23 := NativeCec.ds23 with enc23 on bvSolveImg using bvSolveMeta at 23
x64_check_shard chk24 := NativeCec.ds24 with enc24 on bvSolveImg using bvSolveMeta at 24
x64_check_shard chk25 := NativeCec.ds25 with enc25 on bvSolveImg using bvSolveMeta at 25
x64_check_shard chk26 := NativeCec.ds26 with enc26 on bvSolveImg using bvSolveMeta at 26
x64_check_shard chk27 := NativeCec.ds27 with enc27 on bvSolveImg using bvSolveMeta at 27
x64_check_shard chk28 := NativeCec.ds28 with enc28 on bvSolveImg using bvSolveMeta at 28
x64_check_shard chk29 := NativeCec.ds29 with enc29 on bvSolveImg using bvSolveMeta at 29
x64_check_shard chk30 := NativeCec.ds30 with enc30 on bvSolveImg using bvSolveMeta at 30
x64_check_shard chk31 := NativeCec.ds31 with enc31 on bvSolveImg using bvSolveMeta at 31
x64_check_shard chk32 := NativeCec.ds32 with enc32 on bvSolveImg using bvSolveMeta at 32
x64_check_shard chk33 := NativeCec.ds33 with enc33 on bvSolveImg using bvSolveMeta at 33
x64_check_shard chk34 := NativeCec.ds34 with enc34 on bvSolveImg using bvSolveMeta at 34
x64_check_shard chk35 := NativeCec.ds35 with enc35 on bvSolveImg using bvSolveMeta at 35
x64_check_shard chk36 := NativeCec.ds36 with enc36 on bvSolveImg using bvSolveMeta at 36
x64_check_shard chk37 := NativeCec.ds37 with enc37 on bvSolveImg using bvSolveMeta at 37
x64_check_shard chk38 := NativeCec.ds38 with enc38 on bvSolveImg using bvSolveMeta at 38
x64_check_shard chk39 := NativeCec.ds39 with enc39 on bvSolveImg using bvSolveMeta at 39
x64_check_shard chk40 := NativeCec.ds40 with enc40 on bvSolveImg using bvSolveMeta at 40
x64_check_shard chk41 := NativeCec.ds41 with enc41 on bvSolveImg using bvSolveMeta at 41
x64_check_shard chk42 := NativeCec.ds42 with enc42 on bvSolveImg using bvSolveMeta at 42
x64_check_shard chk43 := NativeCec.ds43 with enc43 on bvSolveImg using bvSolveMeta at 43
x64_check_shard chk44 := NativeCec.ds44 with enc44 on bvSolveImg using bvSolveMeta at 44
x64_check_shard chk45 := NativeCec.ds45 with enc45 on bvSolveImg using bvSolveMeta at 45
x64_check_shard chk46 := NativeCec.ds46 with enc46 on bvSolveImg using bvSolveMeta at 46
x64_check_shard chk47 := NativeCec.ds47 with enc47 on bvSolveImg using bvSolveMeta at 47
x64_check_shard chk48 := NativeCec.ds48 with enc48 on bvSolveImg using bvSolveMeta at 48
x64_check_shard chk49 := NativeCec.ds49 with enc49 on bvSolveImg using bvSolveMeta at 49
x64_check_shard chk50 := NativeCec.ds50 with enc50 on bvSolveImg using bvSolveMeta at 50
x64_check_shard chk51 := NativeCec.ds51 with enc51 on bvSolveImg using bvSolveMeta at 51

x64_check_shard chk52 := ds52 with enc52 on bvSolveImg using bvSolveMeta at 52
public theorem abiClean_ds52 : abiClean ds52 = true := by t_kernel_rfl
public theorem noBareRel_ds52 : noBareRelLabelProg ds52 = true := by t_kernel_rfl

x64_check_shard chk53 := ds53 with enc53 on bvSolveImg using bvSolveMeta at 53
public theorem abiClean_ds53 : abiClean ds53 = true := by t_kernel_rfl
public theorem noBareRel_ds53 : noBareRelLabelProg ds53 = true := by t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeBvSolve
