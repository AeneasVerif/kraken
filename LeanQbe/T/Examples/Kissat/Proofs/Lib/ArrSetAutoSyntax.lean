/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAutoLemmas
public import LeanQbe.T.Logic.FrameCalc.Tactic
public meta import Lean.Elab.Command
public meta import Lean.Elab.Tactic
public meta import Lean.Elab.Tactic.Grind.Basic
public meta import LeanQbe.T.Logic.FrameCalc.Tactic
public meta import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAutoTactics

/-!
# Kissat `ArrSet` Auto-Carving Syntax & Entrypoints (`Proofs.Lib.ArrSetAutoSyntax`)

Scoped `@[framecalc]` equations, `fcarve` / `c0_arr_set_lens!` syntax declarations,
`@[frameproc]` / `@[tactic]` / `@[grind_tactic]` / `@[command_elab]` entrypoints, and
`FrameCalc` hook registrations delegating to `ArrSetAutoTactics`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

attribute [scoped framecalc]
  LeanQbe.T.Examples.Kissat.Spec.ArrSet.nil
  LeanQbe.T.Examples.Kissat.Spec.ArrSet.cons
  LeanQbe.T.Examples.Kissat.Spec.arrAtom_eq_array

public meta section

/-- Carve an explicit list of `ArrayFieldTag`s out of `ArrSet h as vs` (`by` mode). -/
syntax (name := tacFcarveList) "fcarve " "[" term,* "]" (" at " ident)? : tactic

/-- Carve tags required by `tgtSpec` out of `ArrSet h as vs` (`by` mode). -/
syntax (name := tacFcarveFor) "fcarve " "for " term (" at " ident)? : tactic

/-- Carve an explicit list of `ArrayFieldTag`s out of `ArrSet h as vs` (`sym =>` mode). -/
syntax (name := grindFcarveList) "fcarve " "[" term,* "]" (" at " ident)? : grind

/-- Carve tags required by `tgtSpec` out of `ArrSet h as vs` (`sym =>` mode). -/
syntax (name := grindFcarveFor) "fcarve " "for " term (" at " ident)? : grind

/-- Linear AC separation-logic permutation & `ArrSet` alignment tactic (`by` mode), replacing
`ac_rfl` on 13–41-array permutations, `P = Q`, `P m ↔ Q m`, `P m → Q m`, and `Q m` goals. -/
syntax (name := tacSepPerm) "sep_perm" (" [" ident,* "]")? (" using " term)? : tactic

/-- Linear AC separation-logic permutation & `ArrSet` alignment tactic (`sym =>` mode). -/
syntax (name := grindSepPerm) "sep_perm" (" [" ident,* "]")? (" using " term)? : grind

/-- Alias `fcarve_perm` invoking `sep_perm` (`by` and `sym =>` modes). -/
macro "fcarve_perm" : tactic => `(tactic| sep_perm)
macro "fcarve_perm" : grind => `(grind| sep_perm)

end

meta section

open Lean Elab Tactic

initialize
  FC.registerAddrCacheClearer clearTagListCache
  FC.postHeapMergeFallbackHookRef.set postHeapArrSetMergeFallbackImpl
  FC.postHeapLetExtractHookRef.set extractMergedArrValsTermsImpl
  FC.dischargeEqHookRef.set dischargeArrValsEqImpl
  FC.registerProtectedSpatialHead isArrSetProtectedHead

/-- Lazy goal-driven `@[frameproc]` for `Spec.ArrSet`. -/
@[frameproc LeanQbe.T.Examples.Kissat.Spec.ArrSet]
public def arrSetCarveProc : FC.FrameProc :=
  arrSetCarveProcImpl

@[tactic tacFcarveList] public def evalTacFcarveList : Tactic := fun stx => do
  let `(tactic| fcarve [$ts,*] $[at $h?]?) := stx | throwUnsupportedSyntax
  evalTacFcarveListImpl ts h?

@[tactic tacFcarveFor] public def evalTacFcarveFor : Tactic := fun stx => do
  let `(tactic| fcarve for $spec $[at $h?]?) := stx | throwUnsupportedSyntax
  evalTacFcarveForImpl spec h?

@[grind_tactic grindFcarveList] public def evalGrindFcarveList :
    Lean.Elab.Tactic.Grind.GrindTactic := fun stx => do
  let `(grind| fcarve [$ts,*] $[at $h?]?) := stx | throwUnsupportedSyntax
  evalGrindFcarveListImpl ts h?

@[grind_tactic grindFcarveFor] public def evalGrindFcarveFor :
    Lean.Elab.Tactic.Grind.GrindTactic := fun stx => do
  let `(grind| fcarve for $spec $[at $h?]?) := stx | throwUnsupportedSyntax
  evalGrindFcarveForImpl spec h?

@[tactic tacSepPerm] public def evalTacSepPerm : Tactic := fun stx => do
  let `(tactic| sep_perm $[[$ids,*]]? $[using $u]?) := stx | throwUnsupportedSyntax
  evalTacSepPermImpl ids u

@[grind_tactic grindSepPerm] public def evalGrindSepPerm :
    Lean.Elab.Tactic.Grind.GrindTactic := fun stx => do
  let `(grind| sep_perm $[[$ids,*]]? $[using $u]?) := stx | throwUnsupportedSyntax
  evalGrindSepPermImpl ids u

end

end LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

namespace LeanQbe.T.Examples.Kissat.Spec

public meta section

/-- Emit local `arrSetLens` (`SetLens ArrayFieldTag ArrVals`) and `Ws.At` ↔ `ArrSet` bridges in
any proof module that privately imports `LeanQbe.T.Logic.FrameCalcExt.StateLens` (kept private so
`StateLens`'s `"slice"` syntax token never pollutes unrelated downstream modules). -/
syntax (name := commandC0_arr_set_lens!) "c0_arr_set_lens!" : command

end

meta section

open Lean Elab Command

@[command_elab commandC0_arr_set_lens!]
public def elabC0ArrSetLens : CommandElab := fun _ => do
  let ns ← getCurrNamespace
  liftTermElabM (addArrSetLensDeclsImpl ns)

end

end LeanQbe.T.Examples.Kissat.Spec
