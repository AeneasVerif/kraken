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
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc1
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc1
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit

/-!
# Pass-3 Kernel Validation Shard 1/3 (`chk19..chk37`) for Amd64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCecFd

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_check_shard chk19 := NativeCec.ds19 with enc19 on cecFdImg using cecFdMeta at 19
public theorem abiClean_ds19 : abiClean NativeCec.ds19 = true := by t_kernel_rfl
public theorem noBareRel_ds19 : noBareRelLabelProg NativeCec.ds19 = true := by t_kernel_rfl

x64_check_shard chk20 := NativeCec.ds20 with enc20 on cecFdImg using cecFdMeta at 20
public theorem abiClean_ds20 : abiClean NativeCec.ds20 = true := by t_kernel_rfl
public theorem noBareRel_ds20 : noBareRelLabelProg NativeCec.ds20 = true := by t_kernel_rfl

x64_check_shard chk21 := NativeCec.ds21 with enc21 on cecFdImg using cecFdMeta at 21
public theorem abiClean_ds21 : abiClean NativeCec.ds21 = true := by t_kernel_rfl
public theorem noBareRel_ds21 : noBareRelLabelProg NativeCec.ds21 = true := by t_kernel_rfl

x64_check_shard chk22 := NativeCec.ds22 with enc22 on cecFdImg using cecFdMeta at 22
public theorem abiClean_ds22 : abiClean NativeCec.ds22 = true := by t_kernel_rfl
public theorem noBareRel_ds22 : noBareRelLabelProg NativeCec.ds22 = true := by t_kernel_rfl

x64_check_shard chk23 := NativeCec.ds23 with enc23 on cecFdImg using cecFdMeta at 23
public theorem abiClean_ds23 : abiClean NativeCec.ds23 = true := by t_kernel_rfl
public theorem noBareRel_ds23 : noBareRelLabelProg NativeCec.ds23 = true := by t_kernel_rfl

x64_check_shard chk24 := NativeCec.ds24 with enc24 on cecFdImg using cecFdMeta at 24
public theorem abiClean_ds24 : abiClean NativeCec.ds24 = true := by t_kernel_rfl
public theorem noBareRel_ds24 : noBareRelLabelProg NativeCec.ds24 = true := by t_kernel_rfl

x64_check_shard chk25 := NativeCec.ds25 with enc25 on cecFdImg using cecFdMeta at 25
public theorem abiClean_ds25 : abiClean NativeCec.ds25 = true := by t_kernel_rfl
public theorem noBareRel_ds25 : noBareRelLabelProg NativeCec.ds25 = true := by t_kernel_rfl

x64_check_shard chk26 := NativeCec.ds26 with enc26 on cecFdImg using cecFdMeta at 26
public theorem abiClean_ds26 : abiClean NativeCec.ds26 = true := by t_kernel_rfl
public theorem noBareRel_ds26 : noBareRelLabelProg NativeCec.ds26 = true := by t_kernel_rfl

x64_check_shard chk27 := NativeCec.ds27 with enc27 on cecFdImg using cecFdMeta at 27
public theorem abiClean_ds27 : abiClean NativeCec.ds27 = true := by t_kernel_rfl
public theorem noBareRel_ds27 : noBareRelLabelProg NativeCec.ds27 = true := by t_kernel_rfl

x64_check_shard chk28 := NativeCec.ds28 with enc28 on cecFdImg using cecFdMeta at 28
public theorem abiClean_ds28 : abiClean NativeCec.ds28 = true := by t_kernel_rfl
public theorem noBareRel_ds28 : noBareRelLabelProg NativeCec.ds28 = true := by t_kernel_rfl

x64_check_shard chk29 := NativeCec.ds29 with enc29 on cecFdImg using cecFdMeta at 29
public theorem abiClean_ds29 : abiClean NativeCec.ds29 = true := by t_kernel_rfl
public theorem noBareRel_ds29 : noBareRelLabelProg NativeCec.ds29 = true := by t_kernel_rfl

x64_check_shard chk30 := NativeCec.ds30 with enc30 on cecFdImg using cecFdMeta at 30
public theorem abiClean_ds30 : abiClean NativeCec.ds30 = true := by t_kernel_rfl
public theorem noBareRel_ds30 : noBareRelLabelProg NativeCec.ds30 = true := by t_kernel_rfl

x64_check_shard chk31 := NativeCec.ds31 with enc31 on cecFdImg using cecFdMeta at 31
public theorem abiClean_ds31 : abiClean NativeCec.ds31 = true := by t_kernel_rfl
public theorem noBareRel_ds31 : noBareRelLabelProg NativeCec.ds31 = true := by t_kernel_rfl

x64_check_shard chk32 := NativeCec.ds32 with enc32 on cecFdImg using cecFdMeta at 32
public theorem abiClean_ds32 : abiClean NativeCec.ds32 = true := by t_kernel_rfl
public theorem noBareRel_ds32 : noBareRelLabelProg NativeCec.ds32 = true := by t_kernel_rfl

x64_check_shard chk33 := NativeCec.ds33 with enc33 on cecFdImg using cecFdMeta at 33
public theorem abiClean_ds33 : abiClean NativeCec.ds33 = true := by t_kernel_rfl
public theorem noBareRel_ds33 : noBareRelLabelProg NativeCec.ds33 = true := by t_kernel_rfl

x64_check_shard chk34 := NativeCec.ds34 with enc34 on cecFdImg using cecFdMeta at 34
public theorem abiClean_ds34 : abiClean NativeCec.ds34 = true := by t_kernel_rfl
public theorem noBareRel_ds34 : noBareRelLabelProg NativeCec.ds34 = true := by t_kernel_rfl

x64_check_shard chk35 := NativeCec.ds35 with enc35 on cecFdImg using cecFdMeta at 35
public theorem abiClean_ds35 : abiClean NativeCec.ds35 = true := by t_kernel_rfl
public theorem noBareRel_ds35 : noBareRelLabelProg NativeCec.ds35 = true := by t_kernel_rfl

x64_check_shard chk36 := NativeCec.ds36 with enc36 on cecFdImg using cecFdMeta at 36
public theorem abiClean_ds36 : abiClean NativeCec.ds36 = true := by t_kernel_rfl
public theorem noBareRel_ds36 : noBareRelLabelProg NativeCec.ds36 = true := by t_kernel_rfl

x64_check_shard chk37 := NativeCec.ds37 with enc37 on cecFdImg using cecFdMeta at 37
public theorem abiClean_ds37 : abiClean NativeCec.ds37 = true := by t_kernel_rfl
public theorem noBareRel_ds37 : noBareRelLabelProg NativeCec.ds37 = true := by t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeCecFd
