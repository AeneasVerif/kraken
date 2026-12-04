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
public import LeanQbe.T.Amd64.Examples.NativeCec.Enc7
public import LeanQbe.T.Amd64.Examples.NativeCec.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCec.Meta
meta import LeanQbe.T.Amd64.Examples.NativeCec.Enc7
meta import LeanQbe.T.Amd64.Examples.NativeCec.Lit

/-!
# Pass-3 Kernel Validation Shard 7/16 for Amd64 `NativeCec`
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

end LeanQbe.T.Amd64.Examples.NativeCec
