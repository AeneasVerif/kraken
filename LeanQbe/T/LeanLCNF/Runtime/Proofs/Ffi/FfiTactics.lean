/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.Basic
public meta import Lean.Elab.Tactic
public meta import LeanQbe.T.Logic.FrameCalc.HeadCore
public meta import LeanQbe.T.Logic.FrameCalc.HeadExpr

/-!
# Tactic Helpers for `Runtime.Proofs.Ffi` (`Runtime.Proofs.Ffi.FfiTactics`)

`ffi_sep_hyp`, `ffi_addr_rfl`, `ffi_hstep_mem`, and `ffi_hsteps` factored out of `Ffi.Basic`
to preserve the `M3` `public meta import` firewall.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi

open Std Std.ExtHashMap
open LeanQbe.T

public meta section
private partial def ffiSepLeaves (e : Lean.Expr) : List Lean.Expr :=
  let e := e.consumeMData
  if e.isAppOf ``Std.ExtHashMap.sep && e.getAppNumArgs ≥ 2 then
    let n := e.getAppNumArgs
    ffiSepLeaves (e.getArg! (n - 2)) ++ ffiSepLeaves (e.getArg! (n - 1))
  else [e]

private def mkFfiSepTree (sepFn : Lean.Expr) : List Lean.Expr → Option Lean.Expr
  | [] => none
  | [x] => some x
  | x :: xs => (mkFfiSepTree sepFn xs).map (Lean.mkApp2 sepFn x ·)

private partial def abstractFfiSep (e : Lean.Expr) (xs : Array Lean.Expr) (i : Nat) :
    Lean.Expr × Nat :=
  let e' := e.consumeMData
  if e'.isAppOf ``Std.ExtHashMap.sep && e'.getAppNumArgs ≥ 2 then
    let n := e'.getAppNumArgs
    let fn := e'.appFn!.appFn!
    let (l, i1) := abstractFfiSep (e'.getArg! (n - 2)) xs i
    let (r, i2) := abstractFfiSep (e'.getArg! (n - 1)) xs i1
    (Lean.mkApp2 fn l r, i2)
  else
    (xs[i]!, i + 1)

elab "ffi_sep_hyp" : tactic => Lean.Elab.Tactic.focus <| Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  if ← g.isAssigned then return
  let s0 ← Lean.Elab.Tactic.saveState
  try Lean.Meta.withReducible g.assumption; return catch _ => s0.restore
  let ty := (← Lean.instantiateMVars (← g.getType)).consumeMData
  unless ty.isAppOf ``Std.ExtHashMap.sep && ty.getAppNumArgs ≥ 3 do
    Lean.throwError "ffi_sep_hyp: goal is not `(_ ⋆ _) _`"
  let n := ty.getAppNumArgs
  let P := ty.getArg! (n - 3)
  let R := ty.getArg! (n - 2)
  let m := ty.getArg! (n - 1)
  for d in (← Lean.getLCtx).decls.toArray.reverse do
    let some d := d | continue
    if d.isImplementationDetail then continue
    let dt := (← Lean.instantiateMVars d.type).consumeMData
    unless dt.isAppOf ``Std.ExtHashMap.sep && dt.getAppNumArgs ≥ 3 do continue
    let dn := dt.getAppNumArgs
    unless ← Lean.Meta.withReducible (Lean.Meta.isDefEq (dt.getArg! (dn - 1)) m) do continue
    let dtPred := dt.appFn!
    let sepFn := dtPred.appFn!.appFn!
    let leaves := ffiSepLeaves dtPred
    let pFn := P.getAppFn.consumeMData
    for idx in [:leaves.length] do
      let lFn := leaves[idx]!.getAppFn.consumeMData
      if lFn.isConst && pFn.isConst && lFn.constName! != pFn.constName! then continue
      let s ← Lean.Elab.Tactic.saveState
      try
        if ← Lean.Meta.withReducible (Lean.Meta.isDefEq leaves[idx]! P) then
          if let some R' := mkFfiSepTree sepFn (leaves.eraseIdx idx) then
            if ← Lean.Meta.withReducible (Lean.Meta.isDefEq R R') then
              let leavesArr := leaves.toArray
              let leafTys ← leavesArr.mapM fun e => (Lean.Meta.inferType e : Lean.Meta.MetaM _)
              let decls := leafTys.mapIdx fun i t =>
                (Lean.Name.mkSimple s!"_fsep{i}", fun _ => pure t)
              let eqProof? ← Lean.Meta.withLocalDeclsD decls fun xs => do
                let (absDt, _) := abstractFfiSep dtPred xs 0
                let some absR := mkFfiSepTree sepFn (xs.toList.eraseIdx idx) | return none
                let absTarget := Lean.mkApp2 sepFn xs[idx]! absR
                let eqGoal ← Lean.Meta.mkFreshExprMVar (← Lean.Meta.mkEq absDt absTarget)
                Lean.Elab.Tactic.setGoals [eqGoal.mvarId!]
                Lean.Elab.Tactic.evalTactic (← `(tactic| ac_rfl))
                if (← Lean.Elab.Tactic.getUnsolvedGoals).isEmpty then
                  let lam ← Lean.Meta.mkLambdaFVars xs (← Lean.instantiateMVars eqGoal)
                  return some (Lean.mkAppN lam leavesArr)
                return none
              if let some eqProof := eqProof? then
                let prf ← Lean.Meta.mkAppM ``LeanQbe.T.sep_cast #[Lean.mkFVar d.fvarId, eqProof]
                if ← Lean.Meta.isDefEq (← Lean.Meta.inferType prf) (← g.getType) then
                  g.assign prf
                  Lean.Elab.Tactic.setGoals []
                  return
      catch _ => pure ()
      s.restore
  Lean.throwError "ffi_sep_hyp: no matching separation conjunct"

macro "ffi_addr_rfl" : tactic =>
  `(tactic| (dsimp only [Arg.val, Prod.fst]; all_goals with_reducible rfl))

macro "ffi_hstep_mem" : tactic =>
  `(tactic| (first
    | (apply ffi_wp_load_rt_cur; (focus ffi_addr_rfl); (focus ffi_sep_hyp))
    | (apply ffi_wp_load_rt_end; (focus ffi_addr_rfl); (focus ffi_sep_hyp))
    | (apply ffi_wp_load_scratch; (focus ffi_addr_rfl); (focus ffi_sep_hyp))
    | (apply ffi_wp_load_scratch_cap; (focus ffi_addr_rfl); (focus ffi_sep_hyp))
    | (apply ffi_wp_load_ba_len; (focus ffi_sep_hyp); (focus assumption); (focus ffi_addr_rfl))
    | (apply ffi_wp_load_mpz_meta; (focus ffi_sep_hyp); (focus assumption); (focus ffi_addr_rfl))
    | (apply ffi_wp_store_array64_zero; (focus ffi_addr_rfl); (focus ffi_addr_rfl);
        (focus ffi_sep_hyp); (focus assumption); intro m' hm')))

private partial def ffiStepsLoop (fuel : Nat) : Lean.Elab.Tactic.TacticM Unit := do
  if fuel = 0 then return
  let mut out : Array Lean.MVarId := #[]
  for g in ← Lean.Elab.Tactic.getUnsolvedGoals do
    if ← g.isAssigned then continue
    Lean.Elab.Tactic.setGoals [g]
    match ← FC.HeadCore.headStepOnceRes {} with
    | .progressed =>
      ffiStepsLoop (fuel - 1)
      out := out ++ (← Lean.Elab.Tactic.getUnsolvedGoals)
    | .stuck => out := out.push (← FC.Head.normStoppedGoal g)
    | .memFailed _ =>
      let g ← FC.Head.normStoppedGoal g
      Lean.Elab.Tactic.setGoals [g]
      let s ← Lean.Elab.Tactic.saveState
      try
        Lean.Elab.Tactic.evalTactic (← `(tactic| ffi_hstep_mem))
        ffiStepsLoop (fuel - 1)
        out := out ++ (← Lean.Elab.Tactic.getUnsolvedGoals)
      catch _ =>
        s.restore
        out := out.push g
  Lean.Elab.Tactic.setGoals out.toList

elab "ffi_hsteps" : tactic => do
  Lean.Elab.Tactic.evalTactic (← `(tactic| try change LeanQbe.T.wp _ _ _ _ _))
  ffiStepsLoop 10000
end

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi
