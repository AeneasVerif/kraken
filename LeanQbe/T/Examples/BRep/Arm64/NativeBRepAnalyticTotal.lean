/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Native.Realize
public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.BRep.Proofs.AnalyticTotalWp
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Arm64.Native.RealizeElab
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Arm64.Native.RealizeElab
meta import LeanQbe.T.Examples.BRep.Proofs.AnalyticTotalWp
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free AAPCS64 Arm64 `byteSem` Realization (`NativeBRepAnalyticTotal`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`, `0` `sorry`, `0` `unsafe`:
* Compiles all `17` pure-GPR functions of `brepAnalyticTotalUnit` (`16` public API exports +
  internal leaf `brep_atotal_check_cell_signs`) to relocation-free AAPCS64 machine code
  (`brepAnalyticTotalImg`) and proves `abiClean` + `noLitAddrProg`.
* Exports `brepAnalyticTotalImg_ok : ImageOk brepAnalyticTotalImg.image brepAnalyticTotalExports`
  and `@[native_realization] brepAnalyticTotalReal : Realization byteSem brepAnalyticTotalUnit`
  (all public declarations guarded by `#assert_std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Arm64.NativeBRepAnalyticTotal

open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Native
open LeanQbe.T.Arm64.Native

public abbrev brepAnalyticTotalExports : List String :=
  [ "brep_atotal_jet_valid"
  , "brep_atotal_jet_lt"
  , "brep_atotal_swap_sectors"
  , "brep_atotal_sort_jet_sectors"
  , "brep_atotal_check_one_stack"
  , "brep_atotal_check_cad3d_wf"
  , "brep_atotal_classify_open_cells_3d"
  , "brep_atotal_propagate_closure_3d"
  , "brep_atotal_regularize_bool_3d"
  , "brep_atotal_extract_reg_boundary"
  , "brep_atotal_sort_all_branches"
  , "brep_atotal_decompose_branch_pinch"
  , "brep_atotal_decompose_cellular_pinches"
  , "brep_atotal_check_one_vertex_star"
  , "brep_atotal_check_triple_vertex_star"
  , "brep_atotal_run_boolean_pipeline"
  ]

qbe_realize brepAnalyticTotalUnit exports
  [ "brep_atotal_jet_valid"
  , "brep_atotal_jet_lt"
  , "brep_atotal_swap_sectors"
  , "brep_atotal_sort_jet_sectors"
  , "brep_atotal_check_one_stack"
  , "brep_atotal_check_cad3d_wf"
  , "brep_atotal_classify_open_cells_3d"
  , "brep_atotal_propagate_closure_3d"
  , "brep_atotal_regularize_bool_3d"
  , "brep_atotal_extract_reg_boundary"
  , "brep_atotal_sort_all_branches"
  , "brep_atotal_decompose_branch_pinch"
  , "brep_atotal_decompose_cellular_pinches"
  , "brep_atotal_check_one_vertex_star"
  , "brep_atotal_check_triple_vertex_star"
  , "brep_atotal_run_boolean_pipeline"
  ] (name := brepAnalyticTotal)

private theorem brepAnalyticTotalImg_valid :
    CodeImage.checkValidNat brepAnalyticTotalImg.textNat brepAnalyticTotalImg.textLen
      brepAnalyticTotalImg.entries brepAnalyticTotalExports = true := by
  decide +kernel

/-- Closed AAPCS64 Arm64 `ImageOk` theorem exporting all `16` pure-GPR `AnalyticTotal` symbols. -/
public theorem brepAnalyticTotalImg_ok :
    ImageOk brepAnalyticTotalImg.image brepAnalyticTotalExports :=
  ImageOk.of_checkValidNat brepAnalyticTotalImg_valid

#assert_std3 brepAnalyticTotalExports
#assert_std3 brepAnalyticTotalImg_ok
#assert_std3 brepAnalyticTotalReal

end LeanQbe.T.Examples.BRep.Arm64.NativeBRepAnalyticTotal
