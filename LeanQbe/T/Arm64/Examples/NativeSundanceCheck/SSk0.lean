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
# Pass-1 Meta, `abiClean`, & `noLitAddrProg` Shard 0/2 (Arm64 `NativeSundanceCheck`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeSundanceCheck

open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

arm64_meta_shard sk0 := ds0
public theorem abiClean_ds0 : abiClean ds0 = true := by t_kernel_rfl
public theorem noLitAddr_ds0 : noLitAddrProg ds0 = true := by t_kernel_rfl

arm64_meta_shard sk1 := ds1
public theorem abiClean_ds1 : abiClean ds1 = true := by t_kernel_rfl
public theorem noLitAddr_ds1 : noLitAddrProg ds1 = true := by t_kernel_rfl

arm64_meta_shard sk2 := ds2
public theorem abiClean_ds2 : abiClean ds2 = true := by t_kernel_rfl
public theorem noLitAddr_ds2 : noLitAddrProg ds2 = true := by t_kernel_rfl

arm64_meta_shard sk3 := ds3
public theorem abiClean_ds3 : abiClean ds3 = true := by t_kernel_rfl
public theorem noLitAddr_ds3 : noLitAddrProg ds3 = true := by t_kernel_rfl

end LeanQbe.T.Arm64.Examples.NativeSundanceCheck
