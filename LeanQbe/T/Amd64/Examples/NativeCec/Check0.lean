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
public import LeanQbe.T.Amd64.Examples.NativeCec.Meta
public import LeanQbe.T.Amd64.Examples.NativeCec.Enc0
public import LeanQbe.T.Amd64.Examples.NativeCec.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCec.Meta
meta import LeanQbe.T.Amd64.Examples.NativeCec.Enc0
meta import LeanQbe.T.Amd64.Examples.NativeCec.Lit

/-!
# Pass-3 Kernel Validation (`chk0..chk53`) for Amd64 `NativeCec`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCec

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_check_shard chk0 := ds0 with enc0 on cecImg using cecMeta at 0
public theorem abiClean_ds0 : abiClean ds0 = true := by t_kernel_rfl
public theorem noBareRel_ds0 : noBareRelLabelProg ds0 = true := by t_kernel_rfl

x64_check_shard chk1 := ds1 with enc1 on cecImg using cecMeta at 1
public theorem abiClean_ds1 : abiClean ds1 = true := by t_kernel_rfl
public theorem noBareRel_ds1 : noBareRelLabelProg ds1 = true := by t_kernel_rfl

x64_check_shard chk2 := ds2 with enc2 on cecImg using cecMeta at 2
public theorem abiClean_ds2 : abiClean ds2 = true := by t_kernel_rfl
public theorem noBareRel_ds2 : noBareRelLabelProg ds2 = true := by t_kernel_rfl

x64_check_shard chk3 := ds3 with enc3 on cecImg using cecMeta at 3
public theorem abiClean_ds3 : abiClean ds3 = true := by t_kernel_rfl
public theorem noBareRel_ds3 : noBareRelLabelProg ds3 = true := by t_kernel_rfl

x64_check_shard chk4 := ds4 with enc4 on cecImg using cecMeta at 4
public theorem abiClean_ds4 : abiClean ds4 = true := by t_kernel_rfl
public theorem noBareRel_ds4 : noBareRelLabelProg ds4 = true := by t_kernel_rfl

x64_check_shard chk5 := ds5 with enc5 on cecImg using cecMeta at 5
public theorem abiClean_ds5 : abiClean ds5 = true := by t_kernel_rfl
public theorem noBareRel_ds5 : noBareRelLabelProg ds5 = true := by t_kernel_rfl

x64_check_shard chk6 := ds6 with enc6 on cecImg using cecMeta at 6
public theorem abiClean_ds6 : abiClean ds6 = true := by t_kernel_rfl
public theorem noBareRel_ds6 : noBareRelLabelProg ds6 = true := by t_kernel_rfl

x64_check_shard chk7 := ds7 with enc7 on cecImg using cecMeta at 7
public theorem abiClean_ds7 : abiClean ds7 = true := by t_kernel_rfl
public theorem noBareRel_ds7 : noBareRelLabelProg ds7 = true := by t_kernel_rfl

x64_check_shard chk8 := ds8 with enc8 on cecImg using cecMeta at 8
public theorem abiClean_ds8 : abiClean ds8 = true := by t_kernel_rfl
public theorem noBareRel_ds8 : noBareRelLabelProg ds8 = true := by t_kernel_rfl

x64_check_shard chk9 := ds9 with enc9 on cecImg using cecMeta at 9
public theorem abiClean_ds9 : abiClean ds9 = true := by t_kernel_rfl
public theorem noBareRel_ds9 : noBareRelLabelProg ds9 = true := by t_kernel_rfl

x64_check_shard chk10 := ds10 with enc10 on cecImg using cecMeta at 10
public theorem abiClean_ds10 : abiClean ds10 = true := by t_kernel_rfl
public theorem noBareRel_ds10 : noBareRelLabelProg ds10 = true := by t_kernel_rfl

x64_check_shard chk11 := ds11 with enc11 on cecImg using cecMeta at 11
public theorem abiClean_ds11 : abiClean ds11 = true := by t_kernel_rfl
public theorem noBareRel_ds11 : noBareRelLabelProg ds11 = true := by t_kernel_rfl

x64_check_shard chk12 := ds12 with enc12 on cecImg using cecMeta at 12
public theorem abiClean_ds12 : abiClean ds12 = true := by t_kernel_rfl
public theorem noBareRel_ds12 : noBareRelLabelProg ds12 = true := by t_kernel_rfl

x64_check_shard chk13 := ds13 with enc13 on cecImg using cecMeta at 13
public theorem abiClean_ds13 : abiClean ds13 = true := by t_kernel_rfl
public theorem noBareRel_ds13 : noBareRelLabelProg ds13 = true := by t_kernel_rfl

x64_check_shard chk14 := ds14 with enc14 on cecImg using cecMeta at 14
public theorem abiClean_ds14 : abiClean ds14 = true := by t_kernel_rfl
public theorem noBareRel_ds14 : noBareRelLabelProg ds14 = true := by t_kernel_rfl

x64_check_shard chk15 := ds15 with enc15 on cecImg using cecMeta at 15
public theorem abiClean_ds15 : abiClean ds15 = true := by t_kernel_rfl
public theorem noBareRel_ds15 : noBareRelLabelProg ds15 = true := by t_kernel_rfl

x64_check_shard chk16 := ds16 with enc16 on cecImg using cecMeta at 16
public theorem abiClean_ds16 : abiClean ds16 = true := by t_kernel_rfl
public theorem noBareRel_ds16 : noBareRelLabelProg ds16 = true := by t_kernel_rfl

x64_check_shard chk17 := ds17 with enc17 on cecImg using cecMeta at 17
public theorem abiClean_ds17 : abiClean ds17 = true := by t_kernel_rfl
public theorem noBareRel_ds17 : noBareRelLabelProg ds17 = true := by t_kernel_rfl

x64_check_shard chk18 := ds18 with enc18 on cecImg using cecMeta at 18
public theorem abiClean_ds18 : abiClean ds18 = true := by t_kernel_rfl
public theorem noBareRel_ds18 : noBareRelLabelProg ds18 = true := by t_kernel_rfl

x64_check_shard chk19 := ds19 with enc19 on cecImg using cecMeta at 19
public theorem abiClean_ds19 : abiClean ds19 = true := by t_kernel_rfl
public theorem noBareRel_ds19 : noBareRelLabelProg ds19 = true := by t_kernel_rfl

x64_check_shard chk20 := ds20 with enc20 on cecImg using cecMeta at 20
public theorem abiClean_ds20 : abiClean ds20 = true := by t_kernel_rfl
public theorem noBareRel_ds20 : noBareRelLabelProg ds20 = true := by t_kernel_rfl

x64_check_shard chk21 := ds21 with enc21 on cecImg using cecMeta at 21
public theorem abiClean_ds21 : abiClean ds21 = true := by t_kernel_rfl
public theorem noBareRel_ds21 : noBareRelLabelProg ds21 = true := by t_kernel_rfl

x64_check_shard chk22 := ds22 with enc22 on cecImg using cecMeta at 22
public theorem abiClean_ds22 : abiClean ds22 = true := by t_kernel_rfl
public theorem noBareRel_ds22 : noBareRelLabelProg ds22 = true := by t_kernel_rfl

x64_check_shard chk23 := ds23 with enc23 on cecImg using cecMeta at 23
public theorem abiClean_ds23 : abiClean ds23 = true := by t_kernel_rfl
public theorem noBareRel_ds23 : noBareRelLabelProg ds23 = true := by t_kernel_rfl

x64_check_shard chk24 := ds24 with enc24 on cecImg using cecMeta at 24
public theorem abiClean_ds24 : abiClean ds24 = true := by t_kernel_rfl
public theorem noBareRel_ds24 : noBareRelLabelProg ds24 = true := by t_kernel_rfl

x64_check_shard chk25 := ds25 with enc25 on cecImg using cecMeta at 25
public theorem abiClean_ds25 : abiClean ds25 = true := by t_kernel_rfl
public theorem noBareRel_ds25 : noBareRelLabelProg ds25 = true := by t_kernel_rfl

x64_check_shard chk26 := ds26 with enc26 on cecImg using cecMeta at 26
public theorem abiClean_ds26 : abiClean ds26 = true := by t_kernel_rfl
public theorem noBareRel_ds26 : noBareRelLabelProg ds26 = true := by t_kernel_rfl

x64_check_shard chk27 := ds27 with enc27 on cecImg using cecMeta at 27
public theorem abiClean_ds27 : abiClean ds27 = true := by t_kernel_rfl
public theorem noBareRel_ds27 : noBareRelLabelProg ds27 = true := by t_kernel_rfl

x64_check_shard chk28 := ds28 with enc28 on cecImg using cecMeta at 28
public theorem abiClean_ds28 : abiClean ds28 = true := by t_kernel_rfl
public theorem noBareRel_ds28 : noBareRelLabelProg ds28 = true := by t_kernel_rfl

x64_check_shard chk29 := ds29 with enc29 on cecImg using cecMeta at 29
public theorem abiClean_ds29 : abiClean ds29 = true := by t_kernel_rfl
public theorem noBareRel_ds29 : noBareRelLabelProg ds29 = true := by t_kernel_rfl

x64_check_shard chk30 := ds30 with enc30 on cecImg using cecMeta at 30
public theorem abiClean_ds30 : abiClean ds30 = true := by t_kernel_rfl
public theorem noBareRel_ds30 : noBareRelLabelProg ds30 = true := by t_kernel_rfl

x64_check_shard chk31 := ds31 with enc31 on cecImg using cecMeta at 31
public theorem abiClean_ds31 : abiClean ds31 = true := by t_kernel_rfl
public theorem noBareRel_ds31 : noBareRelLabelProg ds31 = true := by t_kernel_rfl

x64_check_shard chk32 := ds32 with enc32 on cecImg using cecMeta at 32
public theorem abiClean_ds32 : abiClean ds32 = true := by t_kernel_rfl
public theorem noBareRel_ds32 : noBareRelLabelProg ds32 = true := by t_kernel_rfl

x64_check_shard chk33 := ds33 with enc33 on cecImg using cecMeta at 33
public theorem abiClean_ds33 : abiClean ds33 = true := by t_kernel_rfl
public theorem noBareRel_ds33 : noBareRelLabelProg ds33 = true := by t_kernel_rfl

x64_check_shard chk34 := ds34 with enc34 on cecImg using cecMeta at 34
public theorem abiClean_ds34 : abiClean ds34 = true := by t_kernel_rfl
public theorem noBareRel_ds34 : noBareRelLabelProg ds34 = true := by t_kernel_rfl

x64_check_shard chk35 := ds35 with enc35 on cecImg using cecMeta at 35
public theorem abiClean_ds35 : abiClean ds35 = true := by t_kernel_rfl
public theorem noBareRel_ds35 : noBareRelLabelProg ds35 = true := by t_kernel_rfl

x64_check_shard chk36 := ds36 with enc36 on cecImg using cecMeta at 36
public theorem abiClean_ds36 : abiClean ds36 = true := by t_kernel_rfl
public theorem noBareRel_ds36 : noBareRelLabelProg ds36 = true := by t_kernel_rfl

x64_check_shard chk37 := ds37 with enc37 on cecImg using cecMeta at 37
public theorem abiClean_ds37 : abiClean ds37 = true := by t_kernel_rfl
public theorem noBareRel_ds37 : noBareRelLabelProg ds37 = true := by t_kernel_rfl

x64_check_shard chk38 := ds38 with enc38 on cecImg using cecMeta at 38
public theorem abiClean_ds38 : abiClean ds38 = true := by t_kernel_rfl
public theorem noBareRel_ds38 : noBareRelLabelProg ds38 = true := by t_kernel_rfl

x64_check_shard chk39 := ds39 with enc39 on cecImg using cecMeta at 39
public theorem abiClean_ds39 : abiClean ds39 = true := by t_kernel_rfl
public theorem noBareRel_ds39 : noBareRelLabelProg ds39 = true := by t_kernel_rfl

x64_check_shard chk40 := ds40 with enc40 on cecImg using cecMeta at 40
public theorem abiClean_ds40 : abiClean ds40 = true := by t_kernel_rfl
public theorem noBareRel_ds40 : noBareRelLabelProg ds40 = true := by t_kernel_rfl

x64_check_shard chk41 := ds41 with enc41 on cecImg using cecMeta at 41
public theorem abiClean_ds41 : abiClean ds41 = true := by t_kernel_rfl
public theorem noBareRel_ds41 : noBareRelLabelProg ds41 = true := by t_kernel_rfl

x64_check_shard chk42 := ds42 with enc42 on cecImg using cecMeta at 42
public theorem abiClean_ds42 : abiClean ds42 = true := by t_kernel_rfl
public theorem noBareRel_ds42 : noBareRelLabelProg ds42 = true := by t_kernel_rfl

x64_check_shard chk43 := ds43 with enc43 on cecImg using cecMeta at 43
public theorem abiClean_ds43 : abiClean ds43 = true := by t_kernel_rfl
public theorem noBareRel_ds43 : noBareRelLabelProg ds43 = true := by t_kernel_rfl

x64_check_shard chk44 := ds44 with enc44 on cecImg using cecMeta at 44
public theorem abiClean_ds44 : abiClean ds44 = true := by t_kernel_rfl
public theorem noBareRel_ds44 : noBareRelLabelProg ds44 = true := by t_kernel_rfl

x64_check_shard chk45 := ds45 with enc45 on cecImg using cecMeta at 45
public theorem abiClean_ds45 : abiClean ds45 = true := by t_kernel_rfl
public theorem noBareRel_ds45 : noBareRelLabelProg ds45 = true := by t_kernel_rfl

x64_check_shard chk46 := ds46 with enc46 on cecImg using cecMeta at 46
public theorem abiClean_ds46 : abiClean ds46 = true := by t_kernel_rfl
public theorem noBareRel_ds46 : noBareRelLabelProg ds46 = true := by t_kernel_rfl

x64_check_shard chk47 := ds47 with enc47 on cecImg using cecMeta at 47
public theorem abiClean_ds47 : abiClean ds47 = true := by t_kernel_rfl
public theorem noBareRel_ds47 : noBareRelLabelProg ds47 = true := by t_kernel_rfl

x64_check_shard chk48 := ds48 with enc48 on cecImg using cecMeta at 48
public theorem abiClean_ds48 : abiClean ds48 = true := by t_kernel_rfl
public theorem noBareRel_ds48 : noBareRelLabelProg ds48 = true := by t_kernel_rfl

x64_check_shard chk49 := ds49 with enc49 on cecImg using cecMeta at 49
public theorem abiClean_ds49 : abiClean ds49 = true := by t_kernel_rfl
public theorem noBareRel_ds49 : noBareRelLabelProg ds49 = true := by t_kernel_rfl

x64_check_shard chk50 := ds50 with enc50 on cecImg using cecMeta at 50
public theorem abiClean_ds50 : abiClean ds50 = true := by t_kernel_rfl
public theorem noBareRel_ds50 : noBareRelLabelProg ds50 = true := by t_kernel_rfl

x64_check_shard chk51 := ds51 with enc51 on cecImg using cecMeta at 51
public theorem abiClean_ds51 : abiClean ds51 = true := by t_kernel_rfl
public theorem noBareRel_ds51 : noBareRelLabelProg ds51 = true := by t_kernel_rfl

x64_check_shard chk52 := ds52 with enc52 on cecImg using cecMeta at 52
public theorem abiClean_ds52 : abiClean ds52 = true := by t_kernel_rfl
public theorem noBareRel_ds52 : noBareRelLabelProg ds52 = true := by t_kernel_rfl

x64_check_shard chk53 := ds53 with enc53 on cecImg using cecMeta at 53
public theorem abiClean_ds53 : abiClean ds53 = true := by t_kernel_rfl
public theorem noBareRel_ds53 : noBareRelLabelProg ds53 = true := by t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeCec
