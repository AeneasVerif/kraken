/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Native.ByteSemDecode
public import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SCert
public import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SMeta
public import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SEnc
public import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SLit
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SCert
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SMeta
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SEnc
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SLit

/-!
# Pass-3 Kernel Validation, `abiClean`, & `noBareRelLabelProg` Shard 0/2
(Amd64 `NativeCheckCoreExt`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCheckCoreExt

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_check_shard chk0 := ds0 with enc0 on cceImg using cceMeta at 0
public theorem abiClean_ds0 : abiClean ds0 = true := by t_kernel_rfl
public theorem noBareRel_ds0 : noBareRelLabelProg ds0 = true := by t_kernel_rfl

x64_check_shard chk1 := ds1 with enc1 on cceImg using cceMeta at 1
public theorem abiClean_ds1 : abiClean ds1 = true := by t_kernel_rfl
public theorem noBareRel_ds1 : noBareRelLabelProg ds1 = true := by t_kernel_rfl

x64_check_shard chk2 := ds2 with enc2 on cceImg using cceMeta at 2
public theorem abiClean_ds2 : abiClean ds2 = true := by t_kernel_rfl
public theorem noBareRel_ds2 : noBareRelLabelProg ds2 = true := by t_kernel_rfl

x64_check_shard chk3 := ds3 with enc3 on cceImg using cceMeta at 3
public theorem abiClean_ds3 : abiClean ds3 = true := by t_kernel_rfl
public theorem noBareRel_ds3 : noBareRelLabelProg ds3 = true := by t_kernel_rfl

x64_check_shard chk4 := ds4 with enc4 on cceImg using cceMeta at 4
public theorem abiClean_ds4 : abiClean ds4 = true := by t_kernel_rfl
public theorem noBareRel_ds4 : noBareRelLabelProg ds4 = true := by t_kernel_rfl

x64_check_shard chk5 := ds5 with enc5 on cceImg using cceMeta at 5
public theorem abiClean_ds5 : abiClean ds5 = true := by t_kernel_rfl
public theorem noBareRel_ds5 : noBareRelLabelProg ds5 = true := by t_kernel_rfl

x64_check_shard chk6 := ds6 with enc6 on cceImg using cceMeta at 6
public theorem abiClean_ds6 : abiClean ds6 = true := by t_kernel_rfl
public theorem noBareRel_ds6 : noBareRelLabelProg ds6 = true := by t_kernel_rfl

x64_check_shard chk7 := ds7 with enc7 on cceImg using cceMeta at 7
public theorem abiClean_ds7 : abiClean ds7 = true := by t_kernel_rfl
public theorem noBareRel_ds7 : noBareRelLabelProg ds7 = true := by t_kernel_rfl

x64_check_shard chk8 := ds8 with enc8 on cceImg using cceMeta at 8
public theorem abiClean_ds8 : abiClean ds8 = true := by t_kernel_rfl
public theorem noBareRel_ds8 : noBareRelLabelProg ds8 = true := by t_kernel_rfl

x64_check_shard chk9 := ds9 with enc9 on cceImg using cceMeta at 9
public theorem abiClean_ds9 : abiClean ds9 = true := by t_kernel_rfl
public theorem noBareRel_ds9 : noBareRelLabelProg ds9 = true := by t_kernel_rfl

x64_check_shard chk10 := ds10 with enc10 on cceImg using cceMeta at 10
public theorem abiClean_ds10 : abiClean ds10 = true := by t_kernel_rfl
public theorem noBareRel_ds10 : noBareRelLabelProg ds10 = true := by t_kernel_rfl

x64_check_shard chk11 := ds11 with enc11 on cceImg using cceMeta at 11
public theorem abiClean_ds11 : abiClean ds11 = true := by t_kernel_rfl
public theorem noBareRel_ds11 : noBareRelLabelProg ds11 = true := by t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeCheckCoreExt
