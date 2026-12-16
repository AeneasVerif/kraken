/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Native.Realize
public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.BRep.Proofs.MinkowskiProdWp
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Arm64.Native.RealizeElab
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Arm64.Native.RealizeElab
meta import LeanQbe.T.Examples.BRep.Proofs.MinkowskiProdWp
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free AAPCS64 Arm64 `byteSem` Realization (`NativeBRepMinkowskiProd`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`, `0` `sorry`, `0` `unsafe`:
* Compiles all `17` pure-GPR functions (`14` public API exports + `3` internal helpers) of
  `brepMinkowskiProdUnit` to relocation-free AAPCS64 machine code (`brepMinkowskiProdImg`)
  and proves `abiClean` + `noLitAddrProg`.
* Exports `brepMinkowskiProdImg_ok : ImageOk brepMinkowskiProdImg brepMinkowskiProdExports` and
  `@[native_realization] brepMinkowskiProdReal : Realization byteSem brepMinkowskiProdUnit`
  (all public declarations guarded by `#assert_std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Arm64.NativeBRepMinkowskiProd

open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Native
open LeanQbe.T.Arm64.Native

public abbrev brepMinkowskiProdExports : List String :=
  [ "brep_minkp_support_norm"
  , "brep_minkp_offset_plane_linf"
  , "brep_minkp_check_offset_planes"
  , "brep_minkp_check_hspace_bounds"
  , "brep_minkp_build_hspace_bsp"
  , "brep_minkp_produce_erode_bsp"
  , "brep_minkp_produce_dilate_box_bsp"
  , "brep_minkp_produce_dilate_conv_bsp"
  , "brep_minkp_make_edge_chamfer_plane"
  , "brep_minkp_make_corner_chamfer_plane"
  , "brep_minkp_produce_chamfer_bsp"
  , "brep_minkp_produce_shell_bsp"
  , "brep_minkp_check_pt_in_eroded"
  , "brep_minkp_check_shell_cavity_sep"
  ]

qbe_realize brepMinkowskiProdUnit exports
  [ "brep_minkp_support_norm"
  , "brep_minkp_offset_plane_linf"
  , "brep_minkp_check_offset_planes"
  , "brep_minkp_check_hspace_bounds"
  , "brep_minkp_build_hspace_bsp"
  , "brep_minkp_produce_erode_bsp"
  , "brep_minkp_produce_dilate_box_bsp"
  , "brep_minkp_produce_dilate_conv_bsp"
  , "brep_minkp_make_edge_chamfer_plane"
  , "brep_minkp_make_corner_chamfer_plane"
  , "brep_minkp_produce_chamfer_bsp"
  , "brep_minkp_produce_shell_bsp"
  , "brep_minkp_check_pt_in_eroded"
  , "brep_minkp_check_shell_cavity_sep"
  ] (name := brepMinkowskiProd)

private theorem brepMinkowskiProdImg_valid :
    CodeImage.checkValidNat brepMinkowskiProdImg.textNat brepMinkowskiProdImg.textLen
      brepMinkowskiProdImg.entries brepMinkowskiProdExports = true := by
  decide +kernel

/-- Closed AAPCS64 Arm64 `ImageOk` theorem exporting all `14` pure-GPR `MinkowskiProd` symbols. -/
public theorem brepMinkowskiProdImg_ok :
    ImageOk brepMinkowskiProdImg.image brepMinkowskiProdExports :=
  ImageOk.of_checkValidNat brepMinkowskiProdImg_valid

#assert_std3 brepMinkowskiProdExports
#assert_std3 brepMinkowskiProdImg_ok
#assert_std3 brepMinkowskiProdReal

end LeanQbe.T.Examples.BRep.Arm64.NativeBRepMinkowskiProd
