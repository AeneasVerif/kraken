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
# Pass-3 Kernel Validation, `abiClean`, & `noBareRelLabelProg` Shard 1/2
(Amd64 `NativeCheckCoreExt`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCheckCoreExt

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_check_shard chk12 := ds12 with enc12 on cceImg using cceMeta at 12
public theorem abiClean_ds12 : abiClean ds12 = true := by t_kernel_rfl
public theorem noBareRel_ds12 : noBareRelLabelProg ds12 = true := by t_kernel_rfl

x64_check_shard chk13 := ds13 with enc13 on cceImg using cceMeta at 13
public theorem abiClean_ds13 : abiClean ds13 = true := by t_kernel_rfl
public theorem noBareRel_ds13 : noBareRelLabelProg ds13 = true := by t_kernel_rfl

x64_check_shard chk14 := ds14 with enc14 on cceImg using cceMeta at 14
public theorem abiClean_ds14 : abiClean ds14 = true := by t_kernel_rfl
public theorem noBareRel_ds14 : noBareRelLabelProg ds14 = true := by t_kernel_rfl

x64_check_shard chk15 := ds15 with enc15 on cceImg using cceMeta at 15
public theorem abiClean_ds15 : abiClean ds15 = true := by t_kernel_rfl
public theorem noBareRel_ds15 : noBareRelLabelProg ds15 = true := by t_kernel_rfl

x64_check_shard chk16 := ds16 with enc16 on cceImg using cceMeta at 16
public theorem abiClean_ds16 : abiClean ds16 = true := by t_kernel_rfl
public theorem noBareRel_ds16 : noBareRelLabelProg ds16 = true := by t_kernel_rfl

x64_check_shard chk17 := ds17 with enc17 on cceImg using cceMeta at 17
public theorem abiClean_ds17 : abiClean ds17 = true := by t_kernel_rfl
public theorem noBareRel_ds17 : noBareRelLabelProg ds17 = true := by t_kernel_rfl

x64_check_shard chk18 := ds18 with enc18 on cceImg using cceMeta at 18
public theorem abiClean_ds18 : abiClean ds18 = true := by t_kernel_rfl
public theorem noBareRel_ds18 : noBareRelLabelProg ds18 = true := by t_kernel_rfl

x64_check_shard chk19 := ds19 with enc19 on cceImg using cceMeta at 19
public theorem abiClean_ds19 : abiClean ds19 = true := by t_kernel_rfl
public theorem noBareRel_ds19 : noBareRelLabelProg ds19 = true := by t_kernel_rfl

x64_check_shard chk20 := ds20 with enc20 on cceImg using cceMeta at 20
public theorem abiClean_ds20 : abiClean ds20 = true := by t_kernel_rfl
public theorem noBareRel_ds20 : noBareRelLabelProg ds20 = true := by t_kernel_rfl

x64_check_shard chk21 := ds21 with enc21 on cceImg using cceMeta at 21
public theorem abiClean_ds21 : abiClean ds21 = true := by t_kernel_rfl
public theorem noBareRel_ds21 : noBareRelLabelProg ds21 = true := by t_kernel_rfl

x64_check_shard chk22 := ds22 with enc22 on cceImg using cceMeta at 22
public theorem abiClean_ds22 : abiClean ds22 = true := by t_kernel_rfl
public theorem noBareRel_ds22 : noBareRelLabelProg ds22 = true := by t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeCheckCoreExt
