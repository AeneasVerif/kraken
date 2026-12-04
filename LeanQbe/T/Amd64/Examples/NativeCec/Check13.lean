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
public import LeanQbe.T.Amd64.Examples.NativeCec.Enc13
public import LeanQbe.T.Amd64.Examples.NativeCec.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCec.Meta
meta import LeanQbe.T.Amd64.Examples.NativeCec.Enc13
meta import LeanQbe.T.Amd64.Examples.NativeCec.Lit

/-!
# Pass-3 Kernel Validation Shard 13/16 for Amd64 `NativeCec`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCec

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_check_shard chk45 := ds45 with enc45 on cecImg using cecMeta at 45
public theorem abiClean_ds45 : abiClean ds45 = true := by t_kernel_rfl
public theorem noBareRel_ds45 : noBareRelLabelProg ds45 = true := by t_kernel_rfl

x64_check_shard chk46 := ds46 with enc46 on cecImg using cecMeta at 46
public theorem abiClean_ds46 : abiClean ds46 = true := by t_kernel_rfl
public theorem noBareRel_ds46 : noBareRelLabelProg ds46 = true := by t_kernel_rfl

x64_check_shard chk47 := ds47 with enc47 on cecImg using cecMeta at 47
public theorem abiClean_ds47 : abiClean ds47 = true := by t_kernel_rfl
public theorem noBareRel_ds47 : noBareRelLabelProg ds47 = true := by t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeCec
