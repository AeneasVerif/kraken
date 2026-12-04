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
public import LeanQbe.T.Amd64.Examples.NativeCec.Enc15
public import LeanQbe.T.Amd64.Examples.NativeCec.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCec.Meta
meta import LeanQbe.T.Amd64.Examples.NativeCec.Enc15
meta import LeanQbe.T.Amd64.Examples.NativeCec.Lit

/-!
# Pass-3 Kernel Validation Shard 15/16 for Amd64 `NativeCec`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCec

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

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
