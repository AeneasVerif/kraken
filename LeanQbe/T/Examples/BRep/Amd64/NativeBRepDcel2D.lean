/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.BRep.Proofs.Dcel2DWp
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Amd64.Native.RealizeElab
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Amd64.Native.RealizeElab
meta import LeanQbe.T.Examples.BRep.Proofs.Dcel2DWp
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free SysV x86-64 `byteSem` Realization (`NativeBRepDcel2D`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0` `sorry`, `0` `unsafe`:
* Compiles all `11` pure-GPR functions of `brepDcel2DUnit` to relocation-free SysV x86-64
  machine code (`brepDcel2DImg`) and proves `abiClean` + `noBareRelLabelProg`.
* Registers `@[native_realization] brepDcel2DReal : Realization byteSem brepDcel2DUnit`
  (guarded by `#assert_std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Amd64.NativeBRepDcel2D

open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Amd64.Native

qbe_realize brepDcel2DUnit exports
  [ "brep_dcel2d_angle_lt"
  , "brep_dcel2d_check_one_cycle"
  , "brep_dcel2d_check_vertex_star"
  , "brep_dcel2d_check_twins"
  , "brep_dcel2d_check_cycles"
  , "brep_dcel2d_check_cyclic_order"
  , "brep_dcel2d_check_euler_components"
  , "brep_dcel2d_check_merge_seams"
  , "brep_dcel2d_check_coplanar_merge"
  , "brep_dcel2d_check_face_cycles"
  , "brep_dcel2d_check_all"
  ] (name := brepDcel2D)

#assert_std3 brepDcel2DReal

end LeanQbe.T.Examples.BRep.Amd64.NativeBRepDcel2D
