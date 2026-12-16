/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.BRep.Proofs.QuadricSsiWp
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Amd64.Native.RealizeElab
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Amd64.Native.RealizeElab
meta import LeanQbe.T.Examples.BRep.Proofs.QuadricSsiWp
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free SysV x86-64 `byteSem` Realization (`NativeBRepQuadricSsi`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0` `sorry`, `0` `unsafe`:
* Compiles all `12` pure-GPR functions of `brepQuadricSsiUnit` to relocation-free SysV x86-64
  machine code (`brepQuadricSsiImg`) and proves `abiClean` + `noBareRelLabelProg`.
* Exports `brepQuadricSsiImg_ok : ImageOk brepQuadricSsiImg brepQuadricSsiExports` and
  `@[native_realization] brepQuadricSsiReal : Realization byteSem brepQuadricSsiUnit`
  (all public declarations guarded by `#assert_std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Amd64.NativeBRepQuadricSsi

open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Native
open LeanQbe.T.Amd64.Native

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

/-- Closed SysV x86-64 `ImageOk` theorem exporting all `12` pure-GPR `QuadricSsi` symbols. -/
public theorem brepQuadricSsiImg_ok :
    ImageOk brepQuadricSsiImg brepQuadricSsiExports :=
  ImageOk.of_checkValidNat brepQuadricSsiImg.valid

#assert_std3 brepQuadricSsiExports
#assert_std3 brepQuadricSsiImg_ok
#assert_std3 brepQuadricSsiReal

end LeanQbe.T.Examples.BRep.Amd64.NativeBRepQuadricSsi
