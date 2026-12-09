/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.BvPoly.Program
public import LeanQbe.T.Examples.GrindCheckers.BvPoly.ProofsParse
public import LeanQbe.T.Examples.GrindCheckers.BvPoly.ProofsOps
public import LeanQbe.T.Examples.GrindCheckers.BvPoly.ProofsTop

/-!
# `GrindCheckers.BvPoly.Proofs`: Full FrameCalc WP Soundness Proofs (`<= std3`)

Thin re-export facade over the split modules (`ProofsParse`, `ProofsOps`, `ProofsTop`), verifying
(`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings) all 16 C0 functions of
`bvpoly_module`, `& bvPolyModule_ok : ModuleOk bvPolyEnv bvpoly_module`.
-/
