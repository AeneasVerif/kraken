/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Native.Realize
public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.BRep.Proofs.QuadricSsiWp
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Arm64.Native.RealizeElab
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Arm64.Native.RealizeElab
meta import LeanQbe.T.Examples.BRep.Proofs.QuadricSsiWp
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free AAPCS64 Arm64 `byteSem` Realization (`NativeBRepQuadricSsi`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`, `0` `sorry`, `0` `unsafe`:
* Compiles all `12` pure-GPR functions of `brepQuadricSsiUnit` to relocation-free AAPCS64
  machine code (`brepQuadricSsiImg`) and proves `abiClean` + `noLitAddrProg`.
* Exports `brepQuadricSsiImg_ok : ImageOk brepQuadricSsiImg.image brepQuadricSsiExports` and
  `@[native_realization] brepQuadricSsiReal : Realization byteSem brepQuadricSsiUnit`
  (all public declarations guarded by `#assert_std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Arm64.NativeBRepQuadricSsi

open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Native
open LeanQbe.T.Arm64.Native

public abbrev brepQuadricSsiExports : List String :=
  [ "brep_qssi_sector_jet_lt"
  , "brep_qssi_check_surfaces"
  , "brep_qssi_check_vert_deg"
  , "brep_qssi_check_verts"
  , "brep_qssi_check_branches"
  , "brep_qssi_check_one_branch_sectors"
  , "brep_qssi_check_edge_sectors"
  , "brep_qssi_check_cells"
  , "brep_qssi_check_cells_boundary"
  , "brep_qssi_check_branch_parity"
  , "brep_qssi_check_sector_face_parity"
  , "brep_qssi_check_all"
  ]

qbe_realize brepQuadricSsiUnit exports
  [ "brep_qssi_sector_jet_lt"
  , "brep_qssi_check_surfaces"
  , "brep_qssi_check_vert_deg"
  , "brep_qssi_check_verts"
  , "brep_qssi_check_branches"
  , "brep_qssi_check_one_branch_sectors"
  , "brep_qssi_check_edge_sectors"
  , "brep_qssi_check_cells"
  , "brep_qssi_check_cells_boundary"
  , "brep_qssi_check_branch_parity"
  , "brep_qssi_check_sector_face_parity"
  , "brep_qssi_check_all"
  ] (name := brepQuadricSsi)

private theorem brepQuadricSsiImg_valid :
    CodeImage.checkValidNat brepQuadricSsiImg.textNat brepQuadricSsiImg.textLen
      brepQuadricSsiImg.entries brepQuadricSsiExports = true := by
  decide +kernel

/-- Closed AAPCS64 Arm64 `ImageOk` theorem exporting all `12` pure-GPR `QuadricSsi` symbols. -/
public theorem brepQuadricSsiImg_ok :
    ImageOk brepQuadricSsiImg.image brepQuadricSsiExports :=
  ImageOk.of_checkValidNat brepQuadricSsiImg_valid

#assert_std3 brepQuadricSsiExports
#assert_std3 brepQuadricSsiImg_ok
#assert_std3 brepQuadricSsiReal

end LeanQbe.T.Examples.BRep.Arm64.NativeBRepQuadricSsi
