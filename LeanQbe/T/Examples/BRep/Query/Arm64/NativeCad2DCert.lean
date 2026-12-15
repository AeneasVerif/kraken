/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Native.Realize
public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.BRep.Query.Proofs.Cad2DCertWp
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Arm64.Native.RealizeElab
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Arm64.Native.RealizeElab
meta import LeanQbe.T.Examples.BRep.Query.Proofs.Cad2DCertWp
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free AAPCS64 Arm64 `byteSem` Realization (`NativeCad2DCert`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`, `0` `sorry`, `0` `unsafe`:
* Compiles all `22` pure-GPR functions of `bqCad2DCertUnit` to relocation-free AAPCS64
  machine code (`bqCad2DCertImg`) and proves `abiClean` + `noLitAddrProg`.
* Registers `@[native_realization] bqCad2DCertReal : Realization byteSem bqCad2DCertUnit`
  (guarded by `#assert_std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Query.Arm64.NativeCad2DCert

open LeanQbe.T.Examples.BRep.Query.Proofs
open LeanQbe.T.Native
open LeanQbe.T.Arm64.Native

public abbrev bqCad2DCertExports : List String :=
  [ "bq_cad2d_div_floor_2s"
  , "bq_cad2d_div_ceil_2s"
  , "bq_cad2d_pow_nonneg_lo"
  , "bq_cad2d_pow_nonneg_hi"
  , "bq_cad2d_pow_lo"
  , "bq_cad2d_pow_hi"
  , "bq_cad2d_iv_mul_lo"
  , "bq_cad2d_iv_mul_hi"
  , "bq_cad2d_acc_lo_step"
  , "bq_cad2d_acc_hi_step"
  , "bq_cad2d_eval_biv_iv_core"
  , "bq_cad2d_eval_biv_iv"
  , "bq_cad2d_check_barriers"
  , "bq_cad2d_check_box_sign_inv"
  , "bq_cad2d_check_one_barrier_nz"
  , "bq_cad2d_check_root_span"
  , "bq_cad2d_check_one_fiber_span"
  , "bq_cad2d_check_fiber_lift"
  , "bq_cad2d_check_leaves_disjoint"
  , "bq_cad2d_check_invalid_leaf"
  , "bq_cad2d_check_quadtree_cover"
  , "bq_cad2d_check_all"
  ]

qbe_realize bqCad2DCertUnit exports
  [ "bq_cad2d_div_floor_2s"
  , "bq_cad2d_div_ceil_2s"
  , "bq_cad2d_pow_nonneg_lo"
  , "bq_cad2d_pow_nonneg_hi"
  , "bq_cad2d_pow_lo"
  , "bq_cad2d_pow_hi"
  , "bq_cad2d_iv_mul_lo"
  , "bq_cad2d_iv_mul_hi"
  , "bq_cad2d_acc_lo_step"
  , "bq_cad2d_acc_hi_step"
  , "bq_cad2d_eval_biv_iv_core"
  , "bq_cad2d_eval_biv_iv"
  , "bq_cad2d_check_barriers"
  , "bq_cad2d_check_box_sign_inv"
  , "bq_cad2d_check_one_barrier_nz"
  , "bq_cad2d_check_root_span"
  , "bq_cad2d_check_one_fiber_span"
  , "bq_cad2d_check_fiber_lift"
  , "bq_cad2d_check_leaves_disjoint"
  , "bq_cad2d_check_invalid_leaf"
  , "bq_cad2d_check_quadtree_cover"
  , "bq_cad2d_check_all"
  ] (name := bqCad2DCert)

private theorem bqCad2DCertImg_valid :
    CodeImage.checkValidNat bqCad2DCertImg.textNat bqCad2DCertImg.textLen
      bqCad2DCertImg.entries bqCad2DCertExports = true := by
  decide +kernel

/-- Closed AAPCS64 Arm64 `ImageOk` theorem exporting all `22` pure-GPR `Cad2DCert` symbols. -/
public theorem bqCad2DCertImg_ok :
    ImageOk bqCad2DCertImg.image bqCad2DCertExports :=
  ImageOk.of_checkValidNat bqCad2DCertImg_valid

#assert_std3 bqCad2DCertImg_ok
#assert_std3 bqCad2DCertReal

end LeanQbe.T.Examples.BRep.Query.Arm64.NativeCad2DCert
