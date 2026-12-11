/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Native.ByteSemDecode
public import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SCert
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SCert

/-!
# Pass-1 Sketch, `abiClean`, & `noBareRelLabelProg` Shard 5/6 (Amd64 `NativeCheckCoreExt`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCheckCoreExt

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_sketch_shard sk20 := ds20
public theorem abiClean_ds20 : abiClean ds20 = true := by t_kernel_rfl
public theorem noBareRel_ds20 : noBareRelLabelProg ds20 = true := by t_kernel_rfl

x64_sketch_shard sk21 := ds21
public theorem abiClean_ds21 : abiClean ds21 = true := by t_kernel_rfl
public theorem noBareRel_ds21 : noBareRelLabelProg ds21 = true := by t_kernel_rfl

x64_sketch_shard sk22 := ds22
public theorem abiClean_ds22 : abiClean ds22 = true := by t_kernel_rfl
public theorem noBareRel_ds22 : noBareRelLabelProg ds22 = true := by t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeCheckCoreExt
