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
public import LeanQbe.T.Amd64.Examples.NativeCec.Enc1
public import LeanQbe.T.Amd64.Examples.NativeCec.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCec.Meta
meta import LeanQbe.T.Amd64.Examples.NativeCec.Enc1
meta import LeanQbe.T.Amd64.Examples.NativeCec.Lit

/-!
# Pass-3 Kernel Validation Shard 1/2 (`chk27..chk53`) for Amd64 `NativeCec`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCec

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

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
