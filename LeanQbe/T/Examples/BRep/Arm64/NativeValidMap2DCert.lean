/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Native.Realize
public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.BRep.Query.Proofs.ValidMap2DCertWp
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Arm64.Native.RealizeElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Arm64.Native.RealizeElab
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.BRep.Query.Proofs.ValidMap2DCertWp

/-!
# Closed AArch64 `byteSem` Realization of `#validMap2D` Verifier (`Arm64/NativeValidMap2DCert.lean`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`, `0` `sorry`:
* `validMap2DCertCert`: verified AAPCS64 compiler certificate for all `3` pure-GPR functions of
  `validMap2DCertUnit.mod`.
* `validMap2DCertImg`: kernel-validated `Nat`-literal relocation-free `CodeImage` exporting
  `["bq_check_vm2d_cell_bounds", "bq_check_vm2d_fiber_partition", "bq_check_vm2d_cover_all"]`.
* `validMap2DCertImg_ok`: closed `ImageOk` proof over all `3` exported symbols.
* `@[native_realization] validMap2DCertReal : Realization byteSem validMap2DCertUnit`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Arm64.NativeValidMap2DCert

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.BRep.Query.Proofs
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Native

qbe_realize validMap2DCertUnit
  exports ["bq_check_vm2d_cell_bounds", "bq_check_vm2d_fiber_partition", "bq_check_vm2d_cover_all"]
  (name := validMap2DCert)

/-- Closed AAPCS64 AArch64 `ImageOk` exporting all `3` pure-GPR `#validMap2D` verifier symbols. -/
public theorem validMap2DCertImg_ok :
    ImageOk validMap2DCertImg.image
      ["bq_check_vm2d_cell_bounds", "bq_check_vm2d_fiber_partition", "bq_check_vm2d_cover_all"] :=
  ImageOk.of_checkValidNat (checkImageCore_validNat validMap2DCertImg.core)

set_option maxHeartbeats 8000000 in
#assert_std3 validMap2DCertImg_ok
set_option maxHeartbeats 8000000 in
#assert_std3 validMap2DCertReal

end LeanQbe.T.Examples.BRep.Arm64.NativeValidMap2DCert
