/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.DbWf
public meta import Lean

/-!
# O(1)-Term `fast_quartz_wf` Tactic Syntax (`LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWfSyntax`)

Dedicated `*Syntax` leaf hosting the `fast_quartz_wf` / `fast_quartz_wf_fns` tactic elaborator
over `Quartz.DbWf` flat de Bruijn roundtrip proofs (`QFnsRel.of_roundtrip`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf

open LeanQbe.T.Examples.Quartz

meta section UnifiedFastWf
open Lean Meta Elab Tactic

private structure DbFnEntry where
  fa : Lean.Expr
  fb : Lean.Expr
  f1 : Lean.Expr
  f2 : Lean.Expr
  deriving Inhabited

private partial def parseDbFnCtx (γf : Lean.Expr) : MetaM (List DbFnEntry) := do
  let γ0 := (← whnf γf).consumeMData
  match γ0.getAppFnArgs with
  | (``List.cons, #[_, elem, tail]) =>
    let rest ← parseDbFnCtx tail
    let e0 := (← whnf elem).consumeMData
    match e0.getAppFnArgs with
    | (``Sigma.mk, #[_, _, sig, pr]) | (``PSigma.mk, #[_, _, sig, pr]) =>
      let sig0 := (← whnf sig).consumeMData
      let (fa, fb) :=
        match sig0.getAppFnArgs with
        | (``Prod.mk, #[_, _, fa, fb]) => (fa, fb)
        | _ => (mkApp3 (mkConst ``Prod.fst [Level.zero, Level.zero])
                  (mkConst ``QType) (mkConst ``QType) sig0,
                mkApp3 (mkConst ``Prod.snd [Level.zero, Level.zero])
                  (mkConst ``QType) (mkConst ``QType) sig0)
      let pr0 := (← whnf pr).consumeMData
      match pr0.getAppFnArgs with
      | (``Prod.mk, #[_, _, f1, f2]) =>
        return { fa, fb, f1 := f1.consumeMData, f2 := f2.consumeMData } :: rest
      | _ => throwError "fast_quartz_wf: expected Prod.mk in QFnCtx entry, got {pr0}"
    | _ => throwError "fast_quartz_wf: expected Sigma.mk in QFnCtx entry, got {e0}"
  | (``List.nil, _) => return []
  | _ => throwError "fast_quartz_wf: unexpected QFnCtx head {γ0}"

private def buildDbFnEnvRel (fn1 fn2 : Lean.Expr) (entries : List DbFnEntry) :
    MetaM (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let qtypeTy := mkConst ``QType
  let qpairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) qtypeTy qtypeTy
  let mkFam (fnE : Lean.Expr) : MetaM Lean.Expr :=
    withLocalDeclD `sig qpairTy fun sig => do
      let s1 := mkApp3 (mkConst ``Prod.fst [Level.zero, Level.zero]) qtypeTy qtypeTy sig
      let s2 := mkApp3 (mkConst ``Prod.snd [Level.zero, Level.zero]) qtypeTy qtypeTy sig
      mkLambdaFVars #[sig] (mkApp2 fnE s1 s2)
  let fam1 ← mkFam fn1
  let fam2 ← mkFam fn2
  let elem1Ty := mkApp2 (mkConst ``Sigma [Level.zero, Level.zero]) qpairTy fam1
  let elem2Ty := mkApp2 (mkConst ``Sigma [Level.zero, Level.zero]) qpairTy fam2
  let pairFam ← withLocalDeclD `sig qpairTy fun sig => do
    let s1 := mkApp3 (mkConst ``Prod.fst [Level.zero, Level.zero]) qtypeTy qtypeTy sig
    let s2 := mkApp3 (mkConst ``Prod.snd [Level.zero, Level.zero]) qtypeTy qtypeTy sig
    mkLambdaFVars #[sig] (mkApp2 (mkConst ``Prod [Level.zero, Level.zero])
      (mkApp2 fn1 s1 s2) (mkApp2 fn2 s1 s2))
  let pairElemTy := mkApp2 (mkConst ``Sigma [Level.zero, Level.zero]) qpairTy pairFam
  let nil1 := mkApp (mkConst ``List.nil [Level.zero]) elem1Ty
  let nil2 := mkApp (mkConst ``List.nil [Level.zero]) elem2Ty
  let nilG := mkApp (mkConst ``List.nil [Level.zero]) pairElemTy
  let nilRel := mkApp2 (mkConst ``FlatFnEnvRel.nil) fn1 fn2
  let rec go : List DbFnEntry → Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr
    | [] => (nil1, nil2, nilG, nilRel)
    | e :: rest =>
      let (l1, l2, g, hRel) := go rest
      let sig := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) qtypeTy qtypeTy e.fa e.fb
      let s1 := mkApp4 (mkConst ``Sigma.mk [Level.zero, Level.zero]) qpairTy fam1 sig e.f1
      let s2 := mkApp4 (mkConst ``Sigma.mk [Level.zero, Level.zero]) qpairTy fam2 sig e.f2
      let pr := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero])
        (mkApp2 fn1 e.fa e.fb) (mkApp2 fn2 e.fa e.fb) e.f1 e.f2
      let sg := mkApp4 (mkConst ``Sigma.mk [Level.zero, Level.zero]) qpairTy pairFam sig pr
      let l1' := mkApp3 (mkConst ``List.cons [Level.zero]) elem1Ty s1 l1
      let l2' := mkApp3 (mkConst ``List.cons [Level.zero]) elem2Ty s2 l2
      let g' := mkApp3 (mkConst ``List.cons [Level.zero]) pairElemTy sg g
      let hRel' := mkAppN (mkConst ``FlatFnEnvRel.cons)
        #[fn1, fn2, e.fa, e.fb, e.f1, e.f2, l1, l2, g, hRel]
      (l1', l2', g', hRel')
  let (e1, e2, _, hRel) := go entries
  return (e1, e2, hRel)

/-- Core elaborator for `fast_quartz_wf`: closes `QFns.Wf` and open `QFnsRel` goals in O(1)
proof-term size using `Quartz.DbWf` flat de Bruijn roundtrip (`QFnsRel.of_roundtrip`). -/
elab "fast_quartz_wf_fns" : tactic => do
  let mvar ← getMainGoal
  let ty0 ← mvar.withContext (whnf (← mvar.getType))
  let mvar' ←
    if ty0.isForall then
      let (_, m) ← mvar.introN 4
      pure m
    else
      pure mvar
  mvar'.withContext do
    let gBody ← whnf (← instantiateMVars (← mvar'.getType))
    unless gBody.isAppOfArity ``QFnsRel 9 do
      throwError "fast_quartz_wf_fns: expected QFnsRel goal, got {gBody}"
    let args := gBody.getAppArgs
    let var1 ← instantiateMVars args[0]!
    let var2 ← instantiateMVars args[1]!
    let fn1 ← instantiateMVars args[2]!
    let fn2 ← instantiateMVars args[3]!
    let γf ← instantiateMVars args[4]!
    let a ← instantiateMVars args[5]!
    let b ← instantiateMVars args[6]!
    let fs1 ← instantiateMVars args[7]!
    let fs2 ← instantiateMVars args[8]!
    let entries ← parseDbFnCtx γf
    let (f1Env, f2Env, hF) ← buildDbFnEnvRel fn1 fn2 entries
    let k := entries.length
    let fvar1Id := var1.consumeMData.fvarId!
    let ffn1Id := fn1.consumeMData.fvarId!
    let mut fnMap : Std.HashMap FVarId Nat := {}
    for idx in [:k] do
      let e := entries[idx]!
      let ef1 ← instantiateMVars e.f1
      if let .fvar fid := ef1.consumeMData then
        fnMap := fnMap.insert fid (k - 1 - idx)
    let fsNat := fs1.replace fun e =>
      match e with
      | .fvar fid =>
        if fid == fvar1Id then some (mkConst ``QLevelVar)
        else if fid == ffn1Id then some (mkConst ``QLevelFn)
        else (fnMap.get? fid).map mkNatLit
      | _ => none
    let qfnsTy1 := mkAppN (mkConst ``QFns) #[var1, fn1, a, b]
    let qfnsTy2 := mkAppN (mkConst ``QFns) #[var2, fn2, a, b]
    let rfl1 := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) qfnsTy1 fs1
    let rfl2 := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) qfnsTy2 fs2
    let prf := mkAppN (mkConst ``QFnsRel.of_roundtrip)
      #[var1, var2, fn1, fn2, f1Env, f2Env, γf, hF, a, b, fsNat, fs1, fs2, rfl1, rfl2]
    mvar'.assign prf

/-- O(1)-term PHOAS `.Wf` tactic via `Quartz.DbWf` flat de Bruijn roundtrip for `QSeqModule.Wf`,
`QCombModule.Wf`, `QFns.Wf`, and open `QFnsRel` goals. -/
macro "fast_quartz_wf" : tactic =>
  `(tactic| first
    | exact QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)
    | exact QFns.wf_of_roundtrip _ (fun _ _ => rfl)
    | refine ⟨by fast_quartz_wf_fns, QSeqModule.wf_bads_nil⟩
    | fast_quartz_wf_fns)

end UnifiedFastWf

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
