/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.Tier0
public import LeanQbe.T.Examples.BRep.Src.CertCheck
public import LeanQbe.T.Examples.BRep.Src.CertCheckV2
public import LeanQbe.T.Examples.BRep.Src.PointInFace
public import LeanQbe.T.Examples.BRep.Src.QuadricSurf
public import LeanQbe.T.Examples.BRep.Src.TopoName

/-!
# Composed 32-Function Pure-GPR Dual-Arch B-Rep Stage-1 + Stage-3 Kernel Module
  (`BRep/Src/CertStage1.lean`)

Packages all `32` self-contained, zero-`malloc`, zero-`BiPool`, pure-GPR (`<= 6` GPR args/fn,
`0` externs, `0` exits) B-Rep kernel functions into one closed `Module` ready for dual-arch
`Amd64` + `Arm64` `Realization byteSem`:
* `Tier0` (`18` fns): IEEE-754 order keys, `BrepIvBox3`, `14-DOP`, full `BrepFb64` interval
  arithmetic & centered-form implicit disjointness, exact 128-bit `brep_orient2d_i128`.
* `CertCheck` (`3` fns): Cond1 closed-2-manifold topology + L0/L1/L2 disjointness checkers.
* `CertCheckV2` (`5` fns): RegOp truth table, BVH cover-tree lift, Cond3 disjoint sheet map,
  Cond5 ray-parity checker, Cond2/Cond3 dual-partition UV face cover.
* `PointInFace` pure-GPR (`1` fn): `brep_point_in_poly_uv_i128` (exact Dan Sunday winding).
* `QuadricSurf` pure-GPR (`1` fn): `brep_f64_ulp_within_2` (Mode B 2-ULP fingerprint guard).
* `TopoName` (`4` fns): Stage-3 TNP-immune `ElementMap` comparator, sortedness certifier,
  binary search, and Boolean lineage checker.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.CertStage1

open LeanQbe.T
open LeanQbe.T.Examples.BRep.Src.Tier0
open LeanQbe.T.Examples.BRep.Src.CertCheck
open LeanQbe.T.Examples.BRep.Src.CertCheckV2
open LeanQbe.T.Examples.BRep.Src.PointInFace
open LeanQbe.T.Examples.BRep.Src.QuadricSurf
open LeanQbe.T.Examples.BRep.Src.TopoName

@[expose] public section

def brepCertStage1_fns : List Fn :=
  brepTier0_fns ++
  brepCertCheck_fns ++
  brepCertCheckV2_fns ++
  [brep_point_in_poly_uv_i128, brep_f64_ulp_within_2] ++
  brepTopoName_fns

def brepCertStage1Mod : Module :=
  { fns := brepCertStage1_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.CertStage1
