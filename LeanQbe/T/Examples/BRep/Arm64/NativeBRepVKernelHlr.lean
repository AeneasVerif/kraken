/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Native.Realize
public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.BRep.Proofs.VKernelHlrWp
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Arm64.Native.RealizeElab
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Arm64.Native.RealizeElab
meta import LeanQbe.T.Examples.BRep.Proofs.VKernelHlrWp
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free AAPCS64 Arm64 `byteSem` Realization (`NativeBRepVKernelHlr`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`, `0` `sorry`, `0` `unsafe`:
* Compiles all `17` pure-GPR functions of `brepVKernelHlrUnit` to relocation-free AAPCS64
  machine code (`brepVKernelHlrImg`) and proves `abiClean` + `noLitAddrProg`.
* Exports `brepVKernelHlrImg_ok : ImageOk brepVKernelHlrImg.image brepVKernelHlrExports` (`17`
  exported pure-GPR symbols) and `@[native_realization] brepVKernelHlrReal : Realization byteSem
  brepVKernelHlrUnit` (all public declarations guarded by `#assert_std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelHlr

open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Native
open LeanQbe.T.Arm64.Native

public abbrev brepVKernelHlrExports : List String :=
  [ "brep_vkhlr_cmp_mul_u64"
  , "brep_vkhlr_sign_lin2"
  , "brep_vkhlr_check_camera"
  , "brep_vkhlr_classify_face"
  , "brep_vkhlr_project_pt"
  , "brep_vkhlr_project_edge_seg"
  , "brep_vkhlr_project_front_tris"
  , "brep_vkhlr_emit_poly_silh_edges"
  , "brep_vkhlr_emit_cyl_silh"
  , "brep_vkhlr_emit_sphere_silh"
  , "brep_vkhlr_emit_cone_silh"
  , "brep_vkhlr_seg_cross_param"
  , "brep_vkhlr_sort_splits"
  , "brep_vkhlr_split_edge_by_occluders"
  , "brep_vkhlr_ray_hits_tri_front"
  , "brep_vkhlr_classify_segment_vis"
  , "brep_vkhlr_run_hlr"
  ]

qbe_realize brepVKernelHlrUnit exports
  [ "brep_vkhlr_cmp_mul_u64"
  , "brep_vkhlr_sign_lin2"
  , "brep_vkhlr_check_camera"
  , "brep_vkhlr_classify_face"
  , "brep_vkhlr_project_pt"
  , "brep_vkhlr_project_edge_seg"
  , "brep_vkhlr_project_front_tris"
  , "brep_vkhlr_emit_poly_silh_edges"
  , "brep_vkhlr_emit_cyl_silh"
  , "brep_vkhlr_emit_sphere_silh"
  , "brep_vkhlr_emit_cone_silh"
  , "brep_vkhlr_seg_cross_param"
  , "brep_vkhlr_sort_splits"
  , "brep_vkhlr_split_edge_by_occluders"
  , "brep_vkhlr_ray_hits_tri_front"
  , "brep_vkhlr_classify_segment_vis"
  , "brep_vkhlr_run_hlr"
  ] (name := brepVKernelHlr)

private theorem brepVKernelHlrImg_valid :
    CodeImage.checkValidNat brepVKernelHlrImg.textNat brepVKernelHlrImg.textLen
      brepVKernelHlrImg.entries brepVKernelHlrExports = true := by
  decide +kernel

/-- Closed AAPCS64 Arm64 `ImageOk` theorem exporting all `17` pure-GPR `VKernelHlr` symbols. -/
public theorem brepVKernelHlrImg_ok :
    ImageOk brepVKernelHlrImg.image brepVKernelHlrExports :=
  ImageOk.of_checkValidNat brepVKernelHlrImg_valid

#assert_std3 brepVKernelHlrExports
#assert_std3 brepVKernelHlrImg_ok
#assert_std3 brepVKernelHlrReal

end LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelHlr
