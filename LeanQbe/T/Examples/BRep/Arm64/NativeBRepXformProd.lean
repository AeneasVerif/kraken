/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Native.Realize
public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.BRep.Proofs.XformProdWp
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Arm64.Native.RealizeElab
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Arm64.Native.RealizeElab
meta import LeanQbe.T.Examples.BRep.Proofs.XformProdWp
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free AAPCS64 Arm64 `byteSem` Realization (`NativeBRepXformProd`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`, `0` `sorry`, `0` `unsafe`:
* Compiles all `17` pure-GPR functions of `brepXformProdUnit` to relocation-free AAPCS64
  machine code (`brepXformProdImg`) and proves `abiClean` + `noLitAddrProg`.
* Exports `brepXformProdImg_ok : ImageOk brepXformProdImg.image brepXformProdExports` (`11` public
  API symbols) and `@[native_realization] brepXformProdReal : Realization byteSem brepXformProdUnit`
  (all public declarations guarded by `#assert_std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Arm64.NativeBRepXformProd

open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Native
open LeanQbe.T.Arm64.Native

public abbrev brepXformProdExports : List String :=
  [ "brep_xform_check_ortho_mat"
  , "brep_xform_make_cayley_rot_z"
  , "brep_xform_make_cayley_quat"
  , "brep_xform_make_mirror_plane"
  , "brep_xform_compose_mat"
  , "brep_xform_apply_points"
  , "brep_xform_apply_planes"
  , "brep_xform_check_shell_watertight"
  , "brep_xform_produce_shell"
  , "brep_xform_produce_linear_array"
  , "brep_xform_produce_polar_array"
  ]

qbe_realize brepXformProdUnit exports
  [ "brep_xform_check_ortho_mat"
  , "brep_xform_make_cayley_rot_z"
  , "brep_xform_make_cayley_quat"
  , "brep_xform_make_mirror_plane"
  , "brep_xform_compose_mat"
  , "brep_xform_apply_points"
  , "brep_xform_apply_planes"
  , "brep_xform_check_shell_watertight"
  , "brep_xform_produce_shell"
  , "brep_xform_produce_linear_array"
  , "brep_xform_produce_polar_array"
  ] (name := brepXformProd)

private theorem brepXformProdImg_valid :
    CodeImage.checkValidNat brepXformProdImg.textNat brepXformProdImg.textLen
      brepXformProdImg.entries brepXformProdExports = true := by
  decide +kernel

/-- Closed AAPCS64 Arm64 `ImageOk` theorem exporting all `11` pure-GPR `XformProd` symbols. -/
public theorem brepXformProdImg_ok :
    ImageOk brepXformProdImg.image brepXformProdExports :=
  ImageOk.of_checkValidNat brepXformProdImg_valid

#assert_std3 brepXformProdExports
#assert_std3 brepXformProdImg_ok
#assert_std3 brepXformProdReal

end LeanQbe.T.Examples.BRep.Arm64.NativeBRepXformProd
