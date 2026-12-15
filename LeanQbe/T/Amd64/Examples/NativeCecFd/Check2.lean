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
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Chunks
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Meta
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc2
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc2
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit

/-!
# Pass-3 Kernel Validation Shard 2/3 (`chk38..chk55`) for Amd64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCecFd

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_check_shard chk38 := NativeCec.ds38 with enc38 on cecFdImg using cecFdMeta at 38
public theorem abiClean_ds38 : abiClean NativeCec.ds38 = true := by t_kernel_rfl
public theorem noBareRel_ds38 : noBareRelLabelProg NativeCec.ds38 = true := by t_kernel_rfl

x64_check_shard chk39 := NativeCec.ds39 with enc39 on cecFdImg using cecFdMeta at 39
public theorem abiClean_ds39 : abiClean NativeCec.ds39 = true := by t_kernel_rfl
public theorem noBareRel_ds39 : noBareRelLabelProg NativeCec.ds39 = true := by t_kernel_rfl

x64_check_shard chk40 := NativeCec.ds40 with enc40 on cecFdImg using cecFdMeta at 40
public theorem abiClean_ds40 : abiClean NativeCec.ds40 = true := by t_kernel_rfl
public theorem noBareRel_ds40 : noBareRelLabelProg NativeCec.ds40 = true := by t_kernel_rfl

x64_check_shard chk41 := NativeCec.ds41 with enc41 on cecFdImg using cecFdMeta at 41
public theorem abiClean_ds41 : abiClean NativeCec.ds41 = true := by t_kernel_rfl
public theorem noBareRel_ds41 : noBareRelLabelProg NativeCec.ds41 = true := by t_kernel_rfl

x64_check_shard chk42 := NativeCec.ds42 with enc42 on cecFdImg using cecFdMeta at 42
public theorem abiClean_ds42 : abiClean NativeCec.ds42 = true := by t_kernel_rfl
public theorem noBareRel_ds42 : noBareRelLabelProg NativeCec.ds42 = true := by t_kernel_rfl

x64_check_shard chk43 := NativeCec.ds43 with enc43 on cecFdImg using cecFdMeta at 43
public theorem abiClean_ds43 : abiClean NativeCec.ds43 = true := by t_kernel_rfl
public theorem noBareRel_ds43 : noBareRelLabelProg NativeCec.ds43 = true := by t_kernel_rfl

x64_check_shard chk44 := NativeCec.ds44 with enc44 on cecFdImg using cecFdMeta at 44
public theorem abiClean_ds44 : abiClean NativeCec.ds44 = true := by t_kernel_rfl
public theorem noBareRel_ds44 : noBareRelLabelProg NativeCec.ds44 = true := by t_kernel_rfl

x64_check_shard chk45 := NativeCec.ds45 with enc45 on cecFdImg using cecFdMeta at 45
public theorem abiClean_ds45 : abiClean NativeCec.ds45 = true := by t_kernel_rfl
public theorem noBareRel_ds45 : noBareRelLabelProg NativeCec.ds45 = true := by t_kernel_rfl

x64_check_shard chk46 := NativeCec.ds46 with enc46 on cecFdImg using cecFdMeta at 46
public theorem abiClean_ds46 : abiClean NativeCec.ds46 = true := by t_kernel_rfl
public theorem noBareRel_ds46 : noBareRelLabelProg NativeCec.ds46 = true := by t_kernel_rfl

x64_check_shard chk47 := NativeCec.ds47 with enc47 on cecFdImg using cecFdMeta at 47
public theorem abiClean_ds47 : abiClean NativeCec.ds47 = true := by t_kernel_rfl
public theorem noBareRel_ds47 : noBareRelLabelProg NativeCec.ds47 = true := by t_kernel_rfl

x64_check_shard chk48 := NativeCec.ds48 with enc48 on cecFdImg using cecFdMeta at 48
public theorem abiClean_ds48 : abiClean NativeCec.ds48 = true := by t_kernel_rfl
public theorem noBareRel_ds48 : noBareRelLabelProg NativeCec.ds48 = true := by t_kernel_rfl

x64_check_shard chk49 := NativeCec.ds49 with enc49 on cecFdImg using cecFdMeta at 49
public theorem abiClean_ds49 : abiClean NativeCec.ds49 = true := by t_kernel_rfl
public theorem noBareRel_ds49 : noBareRelLabelProg NativeCec.ds49 = true := by t_kernel_rfl

x64_check_shard chk50 := NativeCec.ds50 with enc50 on cecFdImg using cecFdMeta at 50
public theorem abiClean_ds50 : abiClean NativeCec.ds50 = true := by t_kernel_rfl
public theorem noBareRel_ds50 : noBareRelLabelProg NativeCec.ds50 = true := by t_kernel_rfl

x64_check_shard chk51 := NativeCec.ds51 with enc51 on cecFdImg using cecFdMeta at 51
public theorem abiClean_ds51 : abiClean NativeCec.ds51 = true := by t_kernel_rfl
public theorem noBareRel_ds51 : noBareRelLabelProg NativeCec.ds51 = true := by t_kernel_rfl

x64_check_shard chk52 := NativeCec.ds52 with enc52 on cecFdImg using cecFdMeta at 52
public theorem abiClean_ds52 : abiClean NativeCec.ds52 = true := by t_kernel_rfl
public theorem noBareRel_ds52 : noBareRelLabelProg NativeCec.ds52 = true := by t_kernel_rfl

x64_check_shard chk53 := NativeCec.ds53 with enc53 on cecFdImg using cecFdMeta at 53
public theorem abiClean_ds53 : abiClean NativeCec.ds53 = true := by t_kernel_rfl
public theorem noBareRel_ds53 : noBareRelLabelProg NativeCec.ds53 = true := by t_kernel_rfl

x64_check_shard chk54 := ds54 with enc54 on cecFdImg using cecFdMeta at 54
public theorem abiClean_ds54 : abiClean ds54 = true := by t_kernel_rfl
public theorem noBareRel_ds54 : noBareRelLabelProg ds54 = true := by t_kernel_rfl

x64_check_shard chk55 := ds55 with enc55 on cecFdImg using cecFdMeta at 55
public theorem abiClean_ds55 : abiClean ds55 = true := by t_kernel_rfl
public theorem noBareRel_ds55 : noBareRelLabelProg ds55 = true := by t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeCecFd
