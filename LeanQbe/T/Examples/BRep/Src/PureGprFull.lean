/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.CertStage1
public import LeanQbe.T.Examples.BRep.Src.UvArrange
public import LeanQbe.T.Examples.BRep.Src.ShellExport

/-!
# Composed 43-Function Pure-GPR Dual-Arch B-Rep Kernel Module (Stages 1 + 2a + 2b + 3)
  (`BRep/Src/PureGprFull.lean`)

Packages ALL `43` self-contained, zero-`malloc`, zero-`BiPool`, pure-GPR (`<= 6` GPR args/fn,
`0` externs, `0` exits) B-Rep kernel functions across Stages 1, 2a, 2b, and 3 into one closed
`Module` ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`:
* `CertStage1` (`32` fns): `Tier0` (`18`) + `CertCheck` (`3`) + `CertCheckV2` (`5`) +
  `brep_point_in_poly_uv_i128` (`1`) + `brep_f64_ulp_within_2` (`1`) + `TopoName` (`4`).
* `UvArrange` (`8` fns): Stage 2a 4-ULP outward box widening, 128-bit exact multiplication
  equality, arena-indirect DCEL twin/pole validation, collinear `LINE` merge, CW hole
  lowest-slab probe, loop nesting, and coplanar sub-face merge compatibility.
* `ShellExport` (`3` fns): Stage 2b SolveSpace `>= 2`-arc loop split guard, 0-naked-edge
  watertight triangle-mesh twin certifier, and exact 128-bit face-level Jacobian winding guard.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.PureGprFull

open LeanQbe.T
open LeanQbe.T.Examples.BRep.Src.CertStage1
open LeanQbe.T.Examples.BRep.Src.UvArrange
open LeanQbe.T.Examples.BRep.Src.ShellExport

@[expose] public section

def brepPureGprFull_fns : List Fn :=
  brepCertStage1_fns ++
  brepUvArrange_fns ++
  brepShellExport_fns

def brepPureGprFullMod : Module :=
  { fns := brepPureGprFull_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.PureGprFull
