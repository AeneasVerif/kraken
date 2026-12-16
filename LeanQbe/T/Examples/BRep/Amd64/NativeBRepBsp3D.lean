/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.BRep.Proofs.Bsp3DWp
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Amd64.Native.RealizeElab
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Amd64.Native.RealizeElab
meta import LeanQbe.T.Examples.BRep.Proofs.Bsp3DWp
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free SysV x86-64 `byteSem` Realization (`NativeBRepBsp3D`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0` `sorry`, `0` `unsafe`:
* Compiles all `12` pure-GPR functions of `brepBsp3DUnit` (`10` exported public API symbols + `2`
  internal helpers `graft_part_b`, `classify_poly_sided`) to relocation-free SysV x86-64
  machine code (`brepBsp3DImg`) and proves `abiClean` + `noBareRelLabelProg`.
* Registers `@[native_realization] brepBsp3DReal : Realization byteSem brepBsp3DUnit`
  (guarded by `#assert_std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Amd64.NativeBRepBsp3D

open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Amd64.Native

qbe_realize brepBsp3DUnit exports
  [ "brep_bsp3d_eval_plane"
  , "brep_bsp3d_check_tree_wf"
  , "brep_bsp3d_point_in_tree"
  , "brep_bsp3d_complement"
  , "brep_bsp3d_prune_inplace"
  , "brep_bsp3d_boolean_merge"
  , "brep_bsp3d_classify_poly"
  , "brep_bsp3d_check_poly_wf"
  , "brep_bsp3d_classify_poly_in_tree"
  , "brep_bsp3d_filter_faces"
  ] (name := brepBsp3D)

#assert_std3 brepBsp3DReal

end LeanQbe.T.Examples.BRep.Amd64.NativeBRepBsp3D
