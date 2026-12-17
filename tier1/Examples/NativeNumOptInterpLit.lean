/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proc
import LeanQbe.T.FlatLemmas
public meta import Lean
public meta import LeanQbe.T.Native.InterpCodec
public meta import LeanQbe.T.Examples.NumOpt.Proc
public meta import LeanQbe.T.Examples.NumOpt.Src.Convex.Checker
public meta import LeanQbe.T.Examples.NumOpt.Src.Convex.VerifiedSolver

/-!
# Pre-Encoded `InterpRealization` Literals for `Examples.NativeNumOpt` (`NativeNumOptInterpLit`)

Provides pre-reduced `encodeModuleToNat` `@[interp_realization]` literals for `bwenCheckerUnit`
(`39` fns) and `bwenVerifiedSolverUnit` (`58` fns) so upstream (`Host.None`) interpreter runs of
`Examples.NativeNumOpt` decode in `O(1)` while keeping `Examples/NativeNumOpt.lean` `< 2500` LOC.
-/

set_option autoImplicit false

namespace NumOptDemo

open LeanQbe.T.Native
open LeanQbe.T.Examples.NumOpt

elab "bwen_checker_flat_nat%" : term =>
  return Lean.mkRawNatLit
    (encodeModuleToNat LeanQbe.T.Examples.NumOpt.Src.Checker.bwenCheckerMod)

set_option maxRecDepth 200000 in
public theorem bwenCheckerFlatNat_eq :
    bwen_checker_flat_nat% = encodeModuleToNat bwenCheckerUnit.mod := by
  t_kernel_rfl

/-- Pre-reduced `InterpRealization` for `bwenCheckerUnit` (`39` fns, checked once by kernel). -/
@[expose, interp_realization] public noncomputable def bwenCheckerInterpRealLit :
    InterpRealization bwenCheckerUnit :=
  .ofEncodedNat bwenCheckerUnit bwen_checker_flat_nat% rfl bwenCheckerFlatNat_eq

elab "bwen_vsolv_flat_nat%" : term =>
  return Lean.mkRawNatLit
    (encodeModuleToNat LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver.bwenVerifiedSolverMod)

set_option maxRecDepth 200000 in
public theorem bwenVerifiedSolverFlatNat_eq :
    bwen_vsolv_flat_nat% = encodeModuleToNat bwenVerifiedSolverUnit.mod := by
  t_kernel_rfl

/-- Pre-reduced `InterpRealization` for `bwenVerifiedSolverUnit` (`58` fns, checked once). -/
@[expose, interp_realization] public noncomputable def bwenVerifiedSolverInterpRealLit :
    InterpRealization bwenVerifiedSolverUnit :=
  .ofEncodedNat bwenVerifiedSolverUnit bwen_vsolv_flat_nat% rfl bwenVerifiedSolverFlatNat_eq

end NumOptDemo
