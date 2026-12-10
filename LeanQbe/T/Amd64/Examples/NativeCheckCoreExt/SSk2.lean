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
# Pass-1 Sketch, `abiClean`, & `noBareRelLabelProg` Shard 2/6 (Amd64 `NativeCheckCoreExt`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCheckCoreExt

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_sketch_shard sk8 := ds8
public theorem abiClean_ds8 : abiClean ds8 = true := by t_kernel_rfl
public theorem noBareRel_ds8 : noBareRelLabelProg ds8 = true := by t_kernel_rfl

x64_sketch_shard sk9 := ds9
public theorem abiClean_ds9 : abiClean ds9 = true := by t_kernel_rfl
public theorem noBareRel_ds9 : noBareRelLabelProg ds9 = true := by t_kernel_rfl

x64_sketch_shard sk10 := ds10
public theorem abiClean_ds10 : abiClean ds10 = true := by t_kernel_rfl
public theorem noBareRel_ds10 : noBareRelLabelProg ds10 = true := by t_kernel_rfl

x64_sketch_shard sk11 := ds11
public theorem abiClean_ds11 : abiClean ds11 = true := by t_kernel_rfl
public theorem noBareRel_ds11 : noBareRelLabelProg ds11 = true := by t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeCheckCoreExt
