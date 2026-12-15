/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Qqbar
public import LeanQbe.T.Examples.Flint.Src.FmpqPoly
public import LeanQbe.T.Examples.Flint.Src.QqbarRoots
public import LeanQbe.T.Examples.BRep.Query.Src.RurCheck
public import LeanQbe.T.Examples.BRep.Src.NumFieldPrim

/-!
# Proof-Free Closed `349`-Function Combined QBE Source Module (`BRep/Src/RurNfpMod.lean`)

Combines FLINT's already-verified `289`-function `flintQqbarMod` prefix with the `60`-function
tail (`FmpqPoly` + `QqbarRoots` + `13` `brepRurCheck_fns` + `10` `brepNumFieldPrim_fns`) into:
* `brepRurNfpTailFns` / `brepRurNfpTailMod`: `60`-function tail materialized for Prefix-Reuse
  Strategy-A+ dual-arch compilation (`NativeBRepRurNfp`).
* `brepRurNfpSrcMod`: closed `349`-function module (`0` externs, `0` exits, `0` `Proofs/` imports)
  definitionally equal to `brepRurNfpUnit.mod`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.RurNfpMod

open LeanQbe.T
open LeanQbe.T.Examples.Flint.Src.Qqbar
open LeanQbe.T.Examples.Flint.Src.FmpqPoly
open LeanQbe.T.Examples.Flint.Src.QqbarRoots
open LeanQbe.T.Examples.BRep.Query.Src.RurCheck
open LeanQbe.T.Examples.BRep.Src.NumFieldPrim

/-- `60`-function tail appended onto the `289`-fn `flintQqbarMod` prefix (`21` `fmpq_poly` +
`16` `qqbar_roots` + `13` `brepRurCheck` + `10` `brepNumFieldPrim`). -/
@[expose] public def brepRurNfpTailFns : List Fn :=
  flintFmpqPoly_fns ++ flintQqbarRoots_fns ++ brepRurCheck_fns ++ brepNumFieldPrim_fns

/-- Proof-free `60`-function tail `Module` wrapper for arch-free `TFlatFn` materialization. -/
@[expose] public def brepRurNfpTailMod : Module :=
  { fns := brepRurNfpTailFns, externs := [], exits := [] }

/-- Proof-free closed `349`-function QBE `Module` (`289` `flintQqbarMod` + `60` tail;
definitionally equal to `brepRurNfpUnit.mod`). -/
@[expose] public def brepRurNfpSrcMod : Module :=
  { fns := flintQqbarMod.fns ++ brepRurNfpTailFns, externs := [], exits := [] }

end LeanQbe.T.Examples.BRep.Src.RurNfpMod
