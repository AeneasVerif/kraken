/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proofs.Lib.ProofPrelude
public import LeanQbe.T.Logic.C0Grind
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import LeanQbe.T.Logic.FrameCalcExt.SubExpr
public import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
public import LeanQbe.T.Logic.FrameCalcExt.ListSimp
meta import Lean.Elab.Tactic
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# ARiSCA FrameCalc V2 Tactic Prelude (`Arisca.Proofs.Lib.TacticsPrelude`)

Private-import tactic stack for ARiSCA WP proof modules re-exporting `ProofPrelude` alongside
`FrameCalc`, `Std.C0`, `C0Stepper`, `FrameCalcExt.{SubExpr, LoopTactic, ListSimp}`, `C0Grind`, and
scoped `fast_omega`, `fast_bv_omega`, `fast_ptr_omega`, `subst_set_eqs`, and `c0_omega` tactics.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.Proofs.Lib

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Spec

public meta section

open Lean Elab Meta Tactic

private def isHeavyForOmega (ty : Lean.Expr) : Bool :=
  let t := ty.consumeMData
  (t.isForall && t.bindingBody!.hasLooseBVars) ||
  Option.isSome (t.find? fun e =>
    match e with
    | .const nm _ =>
      nm == ``Mem || nm == ``arCtxMem || nm == ``ArCtxState ||
      nm == ``ArCtxLengthsOk || nm == ``array || nm == ``array64 ||
      nm == ``bytes || nm == ``region ||
      nm == ``SigOk || nm == ``LeanQbe.T.wp || nm == ``LeanQbe.T.Func.wp ||
      nm.getString! == "MasksOk" || nm.getString! == "MergeProdInv" ||
      nm.getString! == "strictIncBelow" || nm.getString! == "arBytesDescMem" ||
      nm.getString! == "arAigDescMem" || nm.getString! == "WasmMemInv" ||
      nm.getString! == "AigRep" || nm.getString! == "AigArraysRep"
    | _ => false)

private def pruneHeavyForOmega : TacticM Unit := withMainContext do
  let mut g1 ← getMainGoal
  let ty ← instantiateMVars (← g1.getType)
  let lctx ← getLCtx
  for d in lctx.decls.toList.reverse do
    if let some d := d then
      if !d.isImplementationDetail then
        if (d.isLet && !ty.containsFVar d.fvarId) ||
            ((← isProp d.type) && isHeavyForOmega d.type) then
          if let some g2 ← observing? (g1.clear d.fvarId) then
            g1 := g2
  Lean.Elab.Tactic.replaceMainGoal [g1]

scoped elab "fast_omega" : tactic => do
  pruneHeavyForOmega
  evalTactic (← `(tactic| omega))

scoped elab "fast_bv_omega" : tactic => do
  pruneHeavyForOmega
  evalTactic (← `(tactic| wnf_omega))

scoped elab "fast_ptr_omega" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let mut g1 := g
  for d in (← getLCtx) do
    if !d.isImplementationDetail && !ty.containsFVar d.fvarId then
      if let some g2 ← observing? (g1.clear d.fvarId) then
        g1 := g2
  Lean.Elab.Tactic.replaceMainGoal [g1]
  evalTactic (← `(tactic| ((try dsimp only); try omega)))

scoped elab "subst_set_eqs" : tactic => do
  let mut progress := true
  while progress do
    progress := ← (← getMainGoal).withContext do
      for d in (← getLCtx) do
        if !d.isImplementationDetail then
          if let some (_, lhs, rhs) := (← instantiateMVars d.type).eq? then
            if lhs.isFVar && rhs.isAppOf ``List.set then
              if let some g' ← observing? (Lean.Meta.subst (← getMainGoal) d.fvarId) then
                replaceMainGoal [g']
                return true
      return false

end

scoped macro "c0_omega" : tactic =>
  `(tactic| c0_grind [FC.C0Stepper.normIdx_toNat_OfNat])

end LeanQbe.T.Examples.Arisca.Proofs.Lib
