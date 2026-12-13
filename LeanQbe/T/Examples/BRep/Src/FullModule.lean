/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Flint.Src.QqbarRoots
public import LeanQbe.T.Examples.Flint.Src.CalciumModule
public import LeanQbe.T.Examples.Flint.Src.Groebner
public import LeanQbe.T.Examples.BRep.Src.Tier0
public import LeanQbe.T.Examples.BRep.Src.PoolTransfer
public import LeanQbe.T.Examples.BRep.Src.NumField
public import LeanQbe.T.Examples.BRep.Src.CertCheck
public import LeanQbe.T.Examples.BRep.Src.CertCheckV2
public import LeanQbe.T.Examples.BRep.Src.PointInFace
public import LeanQbe.T.Examples.BRep.Src.QuadricSurf
public import LeanQbe.T.Examples.BRep.Src.BivPoly
public import LeanQbe.T.Examples.BRep.Src.UvArrange
public import LeanQbe.T.Examples.BRep.Src.ShellExport
public import LeanQbe.T.Examples.BRep.Src.TopoName

/-!
# Composed Full B-Rep Kernel Modules — Subset A (`404` Fns) & Full Subset B (`580` Fns)
  (`BRep/Src/FullModule.lean`)

Combines ALL `11` verified B-Rep Extended C0 modules (`78` distinct functions total:
`Tier0` `18` + `PoolTransfer` `10` + `NumField` `8` + `CertCheck` `3` + `CertCheckV2` `5` +
`PointInFace` `3` + `QuadricSurf` `4` + `BivPoly` `12` + `UvArrange` `8` + `ShellExport` `3` +
`TopoName` `4`) on top of the verified FLINT 3 / Arb / Acb / Qqbar / Calcium / Gröbner stacks:

* `brep78_fns`: all `78` distinct B-Rep Extended C0 functions in callees-first topological order.
* `brepSubsetAMod` (**`404` functions** = `326` `flintQqbarRootsMod` + `78` B-Rep; `0` externs,
  `0` exits, strictly acyclic): exact algebraic / `qqbar_roots` B-Rep stack (Subset A).
* `brepFullMod` (**`580` functions** = `491` `flintCalciumModule` + `11` `flintGroebner_fns` +
  `78` B-Rep; `0` externs, `0` exits, strictly acyclic): complete FLINT 3 + Calcium +
  Gröbner/Buchberger + B-Rep stack (Full Subset B).

Strictly data-pure (`0` proof/spec/lemma/ISA imports, `0` `meta import`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.FullModule

open LeanQbe.T
open LeanQbe.T.Examples.Flint.Src.QqbarRoots
open LeanQbe.T.Examples.Flint.Src.CalciumModule
open LeanQbe.T.Examples.Flint.Src.Groebner
open LeanQbe.T.Examples.BRep.Src.Tier0
open LeanQbe.T.Examples.BRep.Src.PoolTransfer
open LeanQbe.T.Examples.BRep.Src.NumField
open LeanQbe.T.Examples.BRep.Src.CertCheck
open LeanQbe.T.Examples.BRep.Src.CertCheckV2
open LeanQbe.T.Examples.BRep.Src.PointInFace
open LeanQbe.T.Examples.BRep.Src.QuadricSurf
open LeanQbe.T.Examples.BRep.Src.BivPoly
open LeanQbe.T.Examples.BRep.Src.UvArrange
open LeanQbe.T.Examples.BRep.Src.ShellExport
open LeanQbe.T.Examples.BRep.Src.TopoName

@[expose] public section

/-- All `78` distinct verified B-Rep Extended C0 functions across all `11` B-Rep modules in
callees-first order (`Tier0` `18` + `PoolTransfer` `10` + `NumField` `8` + `CertCheck` `3` +
`CertCheckV2` `5` + `PointInFace` `3` + `QuadricSurf` `4` + `BivPoly` `12` + `UvArrange` `8` +
`ShellExport` `3` + `TopoName` `4`). -/
def brep78_fns : List Fn :=
  brepTier0_fns ++
  brepPoolTransfer_fns ++
  brepNumField_fns ++
  brepCertCheck_fns ++
  brepCertCheckV2_fns ++
  brepPointInFace_fns ++
  brepQuadricSurf_fns ++
  brepBivPoly_fns ++
  brepUvArrange_fns ++
  brepShellExport_fns ++
  brepTopoName_fns

/-- Closed `404`-function Subset A function list (`326` `flintQqbarRootsMod` + `78` B-Rep). -/
def brepSubsetA_fns : List Fn :=
  flintQqbarRootsMod.fns ++ brep78_fns

/-- Closed self-contained `404`-function QBE `Module` for Subset A (`flintQqbarRootsMod` +
all `11` B-Rep modules; `0` externs, `0` exits, strictly acyclic). -/
def brepSubsetAMod : Module :=
  { fns := brepSubsetA_fns, externs := [], exits := [] }

/-- Closed `580`-function Full Subset B function list (`491` `flintCalciumModule` +
`11` `flintGroebner_fns` + `78` B-Rep). -/
def brepFull_fns : List Fn :=
  flintCalciumModule.fns ++ flintGroebner_fns ++ brep78_fns

/-- Closed self-contained `580`-function QBE `Module` for Full Subset B (`flintCalciumModule` +
`flintGroebner_fns` + all `11` B-Rep modules; `0` externs, `0` exits, strictly acyclic). -/
def brepFullMod : Module :=
  { fns := brepFull_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.FullModule
