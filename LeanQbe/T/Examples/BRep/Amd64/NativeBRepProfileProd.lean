/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.BRep.Proofs.ProfileProdWp
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Amd64.Native.RealizeElab
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Amd64.Native.RealizeElab
meta import LeanQbe.T.Examples.BRep.Proofs.ProfileProdWp
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free SysV x86-64 `byteSem` Realization (`NativeBRepProfileProd`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0` `sorry`, `0` `unsafe`:
* Compiles all `21` pure-GPR functions of `brepProfileProdUnit` (`14` exported public API symbols +
  `7` internal helpers) to relocation-free SysV x86-64 machine code (`brepProfileProdImg`) and
  proves `abiClean` + `noBareRelLabelProg`.
* Registers `@[native_realization] brepProfileProdReal : Realization byteSem brepProfileProdUnit`
  (guarded by `#assert_std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Amd64.NativeBRepProfileProd

open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Amd64.Native

qbe_realize brepProfileProdUnit exports
  [ "brep_prof_check_seg_2d"
  , "brep_prof_check_loop_2d"
  , "brep_prof_check_profile_2d"
  , "brep_prof_extrude_emit_loop"
  , "brep_prof_produce_extrude"
  , "brep_prof_check_revolve_params"
  , "brep_prof_revolve_station_xy"
  , "brep_prof_revolve_classify_seg"
  , "brep_prof_revolve_measure"
  , "brep_prof_revolve_emit_verts"
  , "brep_prof_revolve_emit_caps"
  , "brep_prof_revolve_emit_bands"
  , "brep_prof_produce_revolve"
  , "brep_prof_check_shell_watertight"
  ] (name := brepProfileProd)

#assert_std3 brepProfileProdReal

end LeanQbe.T.Examples.BRep.Amd64.NativeBRepProfileProd
