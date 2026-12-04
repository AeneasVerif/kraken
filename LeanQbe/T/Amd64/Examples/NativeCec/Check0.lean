/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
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
# Pass-3 Kernel Validation Shard 0/16 for Amd64 `NativeCec`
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

end LeanQbe.T.Amd64.Examples.NativeCec
