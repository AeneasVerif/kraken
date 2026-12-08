/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Arm64.Native.AbiClean
public import LeanQbe.T.Arm64.Native.ByteSemDecode
public import LeanQbe.T.Arm64.Examples.NativeSundanceCheck.SCert
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeSundanceCheck.SCert

/-!
# Pass-1 Meta, `abiClean`, & `noLitAddrProg` Shard 1/2 (Arm64 `NativeSundanceCheck`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeSundanceCheck

open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

arm64_meta_shard sk4 := ds4
public theorem abiClean_ds4 : abiClean ds4 = true := by t_kernel_rfl
public theorem noLitAddr_ds4 : noLitAddrProg ds4 = true := by t_kernel_rfl

arm64_meta_shard sk5 := ds5
public theorem abiClean_ds5 : abiClean ds5 = true := by t_kernel_rfl
public theorem noLitAddr_ds5 : noLitAddrProg ds5 = true := by t_kernel_rfl

arm64_meta_shard sk6 := ds6
public theorem abiClean_ds6 : abiClean ds6 = true := by t_kernel_rfl
public theorem noLitAddr_ds6 : noLitAddrProg ds6 = true := by t_kernel_rfl

arm64_meta_shard sk7 := ds7
public theorem abiClean_ds7 : abiClean ds7 = true := by t_kernel_rfl
public theorem noLitAddr_ds7 : noLitAddrProg ds7 = true := by t_kernel_rfl

end LeanQbe.T.Arm64.Examples.NativeSundanceCheck
