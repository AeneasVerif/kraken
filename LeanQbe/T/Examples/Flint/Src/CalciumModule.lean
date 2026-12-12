/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Std.BigNum.Src.BigInt
public import LeanQbe.T.Std.BigNum.Src.BigRat
public import LeanQbe.T.Examples.Flint.Src.Mag
public import LeanQbe.T.Examples.Flint.Src.Arf
public import LeanQbe.T.Examples.Flint.Src.Arb
public import LeanQbe.T.Examples.Flint.Src.Acb
public import LeanQbe.T.Examples.Flint.Src.FmpzPoly
public import LeanQbe.T.Examples.Flint.Src.FmpqPoly
public import LeanQbe.T.Examples.Flint.Src.FmpqMat
public import LeanQbe.T.Examples.Flint.Src.FmpzMpoly
public import LeanQbe.T.Examples.Flint.Src.Qqbar
public import LeanQbe.T.Examples.Flint.Src.QqbarRoots
public import LeanQbe.T.Examples.Flint.Src.CaField
public import LeanQbe.T.Examples.Flint.Src.Ca
public import LeanQbe.T.Examples.Flint.Src.CaPoly
public import LeanQbe.T.Examples.Flint.Src.CaMat

/-!
# Closed Self-Contained FLINT 3 + Arb + Qqbar + Calcium QBE Module (`Flint/Src/CalciumModule.lean`)

Combines the entire verified-IR FLINT 3 / Arb / Qqbar / Calcium stack (`484` functions total,
`0` duplicate symbols, `0` unresolved externs, `0` exits, strictly acyclic callees-first order):
* `Std.BigNum` (`44` fns): `biLimbPrims ++ biCore_fns ++ brCore_fns`
* `Arb` (`138` fns): `Mag` (`30`) + `Arf` (`32`) + `Arb` (`44`) + `Acb` (`32`)
* `Poly/Mat/Mpoly` (`103` fns): `FmpzPoly` (`26`) + `FmpqPoly` (`22`) + `FmpqMat` (`12`) +
  `FmpzMpoly` (`43`)
* `Qqbar` (`92` fns): `Qqbar` (`77`) + `QqbarRoots` (`15`)
* `Calcium` (`107` fns): `CaField` (`29`) + `Ca` (`57`) + `CaPoly` (`8`) + `CaMat` (`13`).

Strictly data-pure (`0` proof/spec/lemma/ISA imports, `0` `public meta import`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Src.CalciumModule

open LeanQbe.T
open LeanQbe.T.Std.BigNum.Src.BigRat
open LeanQbe.T.Examples.Flint.Src.Mag
open LeanQbe.T.Examples.Flint.Src.Arf
open LeanQbe.T.Examples.Flint.Src.Arb
open LeanQbe.T.Examples.Flint.Src.Acb
open LeanQbe.T.Examples.Flint.Src.FmpzPoly
open LeanQbe.T.Examples.Flint.Src.FmpqPoly
open LeanQbe.T.Examples.Flint.Src.FmpqMat
open LeanQbe.T.Examples.Flint.Src.FmpzMpoly
open LeanQbe.T.Examples.Flint.Src.Qqbar
open LeanQbe.T.Examples.Flint.Src.QqbarRoots
open LeanQbe.T.Examples.Flint.Src.CaField
open LeanQbe.T.Examples.Flint.Src.Ca
open LeanQbe.T.Examples.Flint.Src.CaPoly
open LeanQbe.T.Examples.Flint.Src.CaMat

@[expose] public section

/-- Complete closed `484`-function FLINT 3 + Arb + Qqbar + Calcium function list
(`0` duplicate symbols, `0` unresolved externs, `0` exits, strictly acyclic). -/
def flintCalciumFns : List Fn :=
  bigNumMod.fns ++
  flintMag_fns ++ flintArf_fns ++ flintArb_fns ++ flintAcb_fns ++
  flintFmpzPoly_fns ++ flintFmpqPoly_fns ++ flintFmpqMat_fns ++ flintFmpzMpoly_fns ++
  flintQqbar_fns ++ flintQqbarRoots_fns ++
  flintCaField_fns ++ flintCa_fns ++ flintCaPoly_fns ++ flintCaMat_fns

/-- Closed self-contained QBE `Module` for the entire FLINT 3 / Arb / Qqbar / Calcium stack. -/
def flintCalciumModule : Module :=
  ⟨flintCalciumFns, [], [], []⟩

end

end LeanQbe.T.Examples.Flint.Src.CalciumModule
