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
# Pass-3 Kernel Validation Shard 0/2 (`chk0..chk26`) for Amd64 `NativeCec`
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

end LeanQbe.T.Amd64.Examples.NativeCec
