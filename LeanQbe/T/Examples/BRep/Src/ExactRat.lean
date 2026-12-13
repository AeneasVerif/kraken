/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Std.BigNum.Src.BigRat
public import LeanQbe.T.Examples.BRep.Src.PoolTransfer
public import LeanQbe.T.Examples.BRep.Src.QuadricSurf
public import LeanQbe.T.Examples.BRep.Src.PointInFace

/-!
# Closed Arbitrary-Precision Exact-Rational B-Rep Geometry Module (`BRep/Src/ExactRat.lean`)

Composes `Std.BigNum.Src.BigRat.bigNumMod` (`40` arbitrary-precision `BigInt`/`BigRat`/`QDelta`
functions) together with the `7` `BigRat`-backed B-Rep geometry & pool-transfer functions that have
**zero symbol overlap** with the `43`-function `brepPureGprFullMod`:
1. `brep_bi_transfer`, `brep_br_transfer`, `brep_scr_reset` (`PoolTransfer`, `3` fns)
2. `brep_stereo_arc90_eval_rat`, `brep_plane_eval_rat`, `brep_torus_inv_rho_rat`
   (`QuadricSurf`, `3` fns)
3. `brep_ray_plane_exact` (`PointInFace`, `1` fn)

Total: **`47` functions**, `0` externs, `0` exits, `0` malloc — ready for Strategy-A dual-arch
(`Amd64` + `Arm64`) `Realization byteSem` (`NativeBRepExactRat`) and simultaneous native linking
alongside `NativeBRepPureGprFull` (`43 + 47 = 90` kernel-verified functions on live silicon!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.ExactRat

open LeanQbe.T
open LeanQbe.T.Std.BigNum.Src.BigRat
open LeanQbe.T.Examples.BRep.Src.PoolTransfer
open LeanQbe.T.Examples.BRep.Src.QuadricSurf
open LeanQbe.T.Examples.BRep.Src.PointInFace

public section

/-- The `7` arbitrary-precision `BigInt`/`BigRat` B-Rep geometry & pool-transfer functions
(disjoint in symbol names from the `43`-fn `brepPureGprFull_fns`). -/
@[expose] def brepExactRatLocal_fns : List Fn :=
  [ brep_bi_transfer
  , brep_br_transfer
  , brep_scr_reset
  , brep_stereo_arc90_eval_rat
  , brep_plane_eval_rat
  , brep_torus_inv_rho_rat
  , brep_ray_plane_exact
  ]

/-- Closed `47`-function self-contained `BigInt`/`BigRat` + exact B-Rep geometry QBE module
(`0` externs, `0` exits). -/
@[expose] def brepExactRatMod : Module :=
  { fns := bigNumMod.fns ++ brepExactRatLocal_fns
  , externs := []
  , exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.ExactRat
