/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Arm64.Native.AbiClean
public import LeanQbe.T.Arm64.Native.ByteSemDecode
public import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SCert
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SCert

/-!
# Pass-1 Meta, `abiClean`, & `noLitAddrProg` Shard 2/6 (Arm64 `NativeCheckCoreExt`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCheckCoreExt

open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

arm64_meta_shard sk8 := ds8
public theorem abiClean_ds8 : abiClean ds8 = true := by t_kernel_rfl
public theorem noLitAddr_ds8 : noLitAddrProg ds8 = true := by t_kernel_rfl

arm64_meta_shard sk9 := ds9
public theorem abiClean_ds9 : abiClean ds9 = true := by t_kernel_rfl
public theorem noLitAddr_ds9 : noLitAddrProg ds9 = true := by t_kernel_rfl

arm64_meta_shard sk10 := ds10
public theorem abiClean_ds10 : abiClean ds10 = true := by t_kernel_rfl
public theorem noLitAddr_ds10 : noLitAddrProg ds10 = true := by t_kernel_rfl

arm64_meta_shard sk11 := ds11
public theorem abiClean_ds11 : abiClean ds11 = true := by t_kernel_rfl
public theorem noLitAddr_ds11 : noLitAddrProg ds11 = true := by t_kernel_rfl

end LeanQbe.T.Arm64.Examples.NativeCheckCoreExt
