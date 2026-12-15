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
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Meta
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc0
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc0
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit

/-!
# Pass-3 Kernel Validation Shard 0/3 (`chk0..chk18`) for Amd64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCecFd

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_check_shard chk0 := NativeCec.ds0 with enc0 on cecFdImg using cecFdMeta at 0
public theorem abiClean_ds0 : abiClean NativeCec.ds0 = true := by t_kernel_rfl
public theorem noBareRel_ds0 : noBareRelLabelProg NativeCec.ds0 = true := by t_kernel_rfl

x64_check_shard chk1 := NativeCec.ds1 with enc1 on cecFdImg using cecFdMeta at 1
public theorem abiClean_ds1 : abiClean NativeCec.ds1 = true := by t_kernel_rfl
public theorem noBareRel_ds1 : noBareRelLabelProg NativeCec.ds1 = true := by t_kernel_rfl

x64_check_shard chk2 := NativeCec.ds2 with enc2 on cecFdImg using cecFdMeta at 2
public theorem abiClean_ds2 : abiClean NativeCec.ds2 = true := by t_kernel_rfl
public theorem noBareRel_ds2 : noBareRelLabelProg NativeCec.ds2 = true := by t_kernel_rfl

x64_check_shard chk3 := NativeCec.ds3 with enc3 on cecFdImg using cecFdMeta at 3
public theorem abiClean_ds3 : abiClean NativeCec.ds3 = true := by t_kernel_rfl
public theorem noBareRel_ds3 : noBareRelLabelProg NativeCec.ds3 = true := by t_kernel_rfl

x64_check_shard chk4 := NativeCec.ds4 with enc4 on cecFdImg using cecFdMeta at 4
public theorem abiClean_ds4 : abiClean NativeCec.ds4 = true := by t_kernel_rfl
public theorem noBareRel_ds4 : noBareRelLabelProg NativeCec.ds4 = true := by t_kernel_rfl

x64_check_shard chk5 := NativeCec.ds5 with enc5 on cecFdImg using cecFdMeta at 5
public theorem abiClean_ds5 : abiClean NativeCec.ds5 = true := by t_kernel_rfl
public theorem noBareRel_ds5 : noBareRelLabelProg NativeCec.ds5 = true := by t_kernel_rfl

x64_check_shard chk6 := NativeCec.ds6 with enc6 on cecFdImg using cecFdMeta at 6
public theorem abiClean_ds6 : abiClean NativeCec.ds6 = true := by t_kernel_rfl
public theorem noBareRel_ds6 : noBareRelLabelProg NativeCec.ds6 = true := by t_kernel_rfl

x64_check_shard chk7 := NativeCec.ds7 with enc7 on cecFdImg using cecFdMeta at 7
public theorem abiClean_ds7 : abiClean NativeCec.ds7 = true := by t_kernel_rfl
public theorem noBareRel_ds7 : noBareRelLabelProg NativeCec.ds7 = true := by t_kernel_rfl

x64_check_shard chk8 := NativeCec.ds8 with enc8 on cecFdImg using cecFdMeta at 8
public theorem abiClean_ds8 : abiClean NativeCec.ds8 = true := by t_kernel_rfl
public theorem noBareRel_ds8 : noBareRelLabelProg NativeCec.ds8 = true := by t_kernel_rfl

x64_check_shard chk9 := NativeCec.ds9 with enc9 on cecFdImg using cecFdMeta at 9
public theorem abiClean_ds9 : abiClean NativeCec.ds9 = true := by t_kernel_rfl
public theorem noBareRel_ds9 : noBareRelLabelProg NativeCec.ds9 = true := by t_kernel_rfl

x64_check_shard chk10 := NativeCec.ds10 with enc10 on cecFdImg using cecFdMeta at 10
public theorem abiClean_ds10 : abiClean NativeCec.ds10 = true := by t_kernel_rfl
public theorem noBareRel_ds10 : noBareRelLabelProg NativeCec.ds10 = true := by t_kernel_rfl

x64_check_shard chk11 := NativeCec.ds11 with enc11 on cecFdImg using cecFdMeta at 11
public theorem abiClean_ds11 : abiClean NativeCec.ds11 = true := by t_kernel_rfl
public theorem noBareRel_ds11 : noBareRelLabelProg NativeCec.ds11 = true := by t_kernel_rfl

x64_check_shard chk12 := NativeCec.ds12 with enc12 on cecFdImg using cecFdMeta at 12
public theorem abiClean_ds12 : abiClean NativeCec.ds12 = true := by t_kernel_rfl
public theorem noBareRel_ds12 : noBareRelLabelProg NativeCec.ds12 = true := by t_kernel_rfl

x64_check_shard chk13 := NativeCec.ds13 with enc13 on cecFdImg using cecFdMeta at 13
public theorem abiClean_ds13 : abiClean NativeCec.ds13 = true := by t_kernel_rfl
public theorem noBareRel_ds13 : noBareRelLabelProg NativeCec.ds13 = true := by t_kernel_rfl

x64_check_shard chk14 := NativeCec.ds14 with enc14 on cecFdImg using cecFdMeta at 14
public theorem abiClean_ds14 : abiClean NativeCec.ds14 = true := by t_kernel_rfl
public theorem noBareRel_ds14 : noBareRelLabelProg NativeCec.ds14 = true := by t_kernel_rfl

x64_check_shard chk15 := NativeCec.ds15 with enc15 on cecFdImg using cecFdMeta at 15
public theorem abiClean_ds15 : abiClean NativeCec.ds15 = true := by t_kernel_rfl
public theorem noBareRel_ds15 : noBareRelLabelProg NativeCec.ds15 = true := by t_kernel_rfl

x64_check_shard chk16 := NativeCec.ds16 with enc16 on cecFdImg using cecFdMeta at 16
public theorem abiClean_ds16 : abiClean NativeCec.ds16 = true := by t_kernel_rfl
public theorem noBareRel_ds16 : noBareRelLabelProg NativeCec.ds16 = true := by t_kernel_rfl

x64_check_shard chk17 := NativeCec.ds17 with enc17 on cecFdImg using cecFdMeta at 17
public theorem abiClean_ds17 : abiClean NativeCec.ds17 = true := by t_kernel_rfl
public theorem noBareRel_ds17 : noBareRelLabelProg NativeCec.ds17 = true := by t_kernel_rfl

x64_check_shard chk18 := NativeCec.ds18 with enc18 on cecFdImg using cecFdMeta at 18
public theorem abiClean_ds18 : abiClean NativeCec.ds18 = true := by t_kernel_rfl
public theorem noBareRel_ds18 : noBareRelLabelProg NativeCec.ds18 = true := by t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeCecFd
