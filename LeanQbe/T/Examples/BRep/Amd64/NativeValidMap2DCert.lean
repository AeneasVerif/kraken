/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.BRep.Query.Proofs.ValidMap2DCertWp
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Amd64.Native.RealizeElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Native.RealizeElab
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.BRep.Query.Proofs.ValidMap2DCertWp

/-!
# Closed x86-64 `byteSem` Realization of `#validMap2D` Verifier (`Amd64/NativeValidMap2DCert.lean`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0` `sorry`:
* `validMap2DCertCert`: verified SysV x86-64 compiler certificate for all `3` pure-GPR functions of
  `validMap2DCertUnit.mod`.
* `validMap2DCertImg`: kernel-validated `Nat`-literal relocation-free `CodeImage` exporting
  `["bq_check_vm2d_cell_bounds", "bq_check_vm2d_fiber_partition", "bq_check_vm2d_cover_all"]`.
* `validMap2DCertImg_ok`: closed `ImageOk` proof over all `3` exported symbols.
* `@[native_realization] validMap2DCertReal : Realization byteSem validMap2DCertUnit`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Amd64.NativeValidMap2DCert

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.BRep.Query.Proofs
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

qbe_realize validMap2DCertUnit
  exports ["bq_check_vm2d_cell_bounds", "bq_check_vm2d_fiber_partition", "bq_check_vm2d_cover_all"]
  (name := validMap2DCert)

/-- Closed SysV x86-64 `ImageOk` exporting all `3` pure-GPR `#validMap2D` verifier symbols. -/
public theorem validMap2DCertImg_ok :
    ImageOk validMap2DCertImg
      ["bq_check_vm2d_cell_bounds", "bq_check_vm2d_fiber_partition", "bq_check_vm2d_cover_all"] :=
  ImageOk.of_checkValidNat validMap2DCertImg.valid

set_option maxHeartbeats 8000000 in
#assert_std3 validMap2DCertImg_ok
set_option maxHeartbeats 8000000 in
#assert_std3 validMap2DCertReal

end LeanQbe.T.Examples.BRep.Amd64.NativeValidMap2DCert
