/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.Tactic
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
meta import Lean.Elab.Tactic

/-!
# Declarative `Env.Sat` & `SubsystemCert` Bundle Synthesis (`Kissat.Proofs.Lib.CertTactics`)

Provides O(1)-lookup / constructor-direct bundle-synthesis tactics (`sat_proj`, `sat_deps`,
`sat_cert_deps`) that discharge `Γ.Sat` projections, per-subsystem callee dependency tables, and
`∀ c ∈ certs, Γ.Sat c.deps` folds without manual `LeafSats` structures, `rcases` chains, or
repeated `simp [Spec.<Subsys>.specs]` unfolding.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Lib

open LeanQbe.T

public theorem allDepsSat_nil (Γ : Env) :
    ∀ c ∈ ([] : List SubsystemCert), Γ.Sat c.deps :=
  fun _ h => nomatch h

public theorem allDepsSat_cons (Γ : Env) (c : SubsystemCert) (cs : List SubsystemCert)
    (hc : Γ.Sat c.deps) (hcs : ∀ c' ∈ cs, Γ.Sat c'.deps) :
    ∀ c' ∈ c :: cs, Γ.Sat c'.deps :=
  fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hc) (hcs x)

public theorem allDepsSat_append (Γ : Env) (cs₁ cs₂ : List SubsystemCert)
    (h₁ : ∀ c ∈ cs₁, Γ.Sat c.deps) (h₂ : ∀ c ∈ cs₂, Γ.Sat c.deps) :
    ∀ c ∈ cs₁ ++ cs₂, Γ.Sat c.deps :=
  fun c hc => (List.mem_append.mp hc).elim (h₁ c) (h₂ c)

public theorem specMemHead (e : SpecEntry) (es : List SpecEntry) : e ∈ e :: es :=
  List.Mem.head es

public theorem specMemTail (y e : SpecEntry) (es : List SpecEntry) (h : e ∈ es) :
    e ∈ y :: es :=
  List.Mem.tail y h

public theorem satCons (Γ : Env) (e : SpecEntry) (es : List SpecEntry)
    (he : Γ.Has e.name e.eff) (hes : Γ.Sat es) : Γ.Sat (e :: es) :=
  fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ he) (hes x)

public theorem satHasDirect (Γ : Env) (tbl : List SpecEntry) (hTotal : Γ.Sat tbl)
    (e : SpecEntry) (hmem : e ∈ tbl) : Γ.Has e.name e.eff :=
  hTotal e hmem

public theorem satHasOfLe (Γ : Env) (tbl : List SpecEntry) (hTotal : Γ.Sat tbl)
    (name : Sym) (as rs : List Ty) (S_dep S_canon : Spec as rs) (b : Bool)
    (hmem : (⟨name, as, rs, S_canon, b⟩ : SpecEntry) ∈ tbl)
    (hle : S_dep.Le S_canon) :
    Γ.Has name (⟨name, as, rs, S_dep, b⟩ : SpecEntry).eff :=
  Env.Sat.has_of_le hTotal hmem hle

public theorem hasToEffTrue (Γ : Env) (name : Sym) (as rs : List Ty) (S : Spec as rs)
    (hX : S.XFree) (h : Γ.Has name S) :
    Γ.Has name (⟨name, as, rs, S, true⟩ : SpecEntry).eff :=
  fun xs m Q X hs => h xs m Q X (hX xs m Q _ X hs)

public theorem hasToEffFalse (Γ : Env) (name : Sym) (as rs : List Ty) (S : Spec as rs)
    (h : Γ.Has name S) :
    Γ.Has name (⟨name, as, rs, S, false⟩ : SpecEntry).eff :=
  h

public meta section

open Lean Elab Meta Tactic

private inductive ListShape where
  | nil
  | cons (hd tl : Lean.Expr)
  | append (lhs rhs : Lean.Expr)
  | opaque

private partial def inspectListShape (e : Lean.Expr) (fuel : Nat := 16) : MetaM ListShape := do
  let cur := e.consumeMData
  if let .letE _ _ val body _ := cur then
    return ← inspectListShape (body.instantiate1 val) fuel
  if cur.isAppOfArity ``List.nil 1 then
    return .nil
  if cur.isAppOfArity ``List.cons 3 then
    return .cons (cur.getArg! 1) (cur.getArg! 2)
  if cur.isAppOfArity ``HAppend.hAppend 6 then
    return .append (cur.getArg! 4) (cur.getArg! 5)
  if cur.isAppOfArity ``List.append 3 then
    return .append (cur.getArg! 1) (cur.getArg! 2)
  if fuel == 0 then
    return .opaque
  if let some u ← withDefault (unfoldDefinition? cur) then
    inspectListShape u (fuel - 1)
  else
    return .opaque

private partial def unpackSpecEntry? (e : Lean.Expr) (fuel : Nat := 8) :
    MetaM (Option (Lean.Expr × String × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let cur := e.consumeMData
  if let .letE _ _ val body _ := cur then
    return ← unpackSpecEntry? (body.instantiate1 val) fuel
  if cur.isAppOfArity ``SpecEntry.mk 5 then
    let nameE := cur.getArg! 0
    let nameW ← whnf nameE
    let some fnStr := match nameW with | .lit (.strVal s) => some s | _ => none
      | return none
    return some (nameE, fnStr, cur.getArg! 1, cur.getArg! 2, cur.getArg! 3, cur.getArg! 4)
  if fuel == 0 then return none
  if let some u ← withDefault (unfoldDefinition? cur) then
    unpackSpecEntry? u (fuel - 1)
  else
    return none

private structure CanonRow where
  hLeaf   : Lean.Expr
  leafTbl : Lean.Expr
  entry   : Lean.Expr
  spec    : Lean.Expr
  noExit  : Lean.Expr
  memPf   : Lean.Expr

private structure DirectHas where
  fnStr : String
  asE   : Lean.Expr
  rsE   : Lean.Expr
  spec  : Lean.Expr
  pf    : Lean.Expr

private structure AdapterRule where
  thm  : Lean.Expr
  sDep : Lean.Expr
  sCan : Lean.Expr

private structure SatCtx where
  nodes    : Array (Lean.Expr × Lean.Expr)
  rowsByFn : Std.HashMap String (Array CanonRow)
  hasByFn  : Std.HashMap String (Array DirectHas)
  adapters : Array AdapterRule

private partial def collectConsRows (hLeaf leafTbl curTbl : Lean.Expr)
    (wrapMem : Lean.Expr → Lean.Expr → Lean.Expr)
    (rowsByFn : Std.HashMap String (Array CanonRow)) (fuel : Nat := 512) :
    MetaM (Std.HashMap String (Array CanonRow)) := do
  if fuel == 0 then return rowsByFn
  match ← inspectListShape curTbl with
  | .nil => return rowsByFn
  | .cons hd tl =>
    let mut map := rowsByFn
    if let some (_, fnStr, _, _, sCan, bCan) ← unpackSpecEntry? hd then
      let headPf := mkApp2 (mkConst ``specMemHead) hd tl
      let memPf := wrapMem hd headPf
      let row : CanonRow :=
        { hLeaf := hLeaf, leafTbl := leafTbl, entry := hd, spec := sCan,
          noExit := bCan, memPf := memPf }
      map := map.insert fnStr ((map.getD fnStr #[]).push row)
    let wrapNext := fun target subPf =>
      wrapMem target (mkApp4 (mkConst ``specMemTail) hd target tl subPf)
    collectConsRows hLeaf leafTbl tl wrapNext map (fuel - 1)
  | _ => return rowsByFn

private partial def collectSatSource (Γ h tbl : Lean.Expr)
    (nodes : Array (Lean.Expr × Lean.Expr))
    (rowsByFn : Std.HashMap String (Array CanonRow)) (fuel : Nat := 128) :
    MetaM (Array (Lean.Expr × Lean.Expr) × Std.HashMap String (Array CanonRow)) := do
  let nodes := nodes.push (h, tbl)
  if fuel == 0 then return (nodes, rowsByFn)
  match ← inspectListShape tbl with
  | .append a b =>
    let ha := mkApp4 (mkConst ``Env.Sat.left) Γ a b h
    let hb := mkApp4 (mkConst ``Env.Sat.right) Γ a b h
    let (nodes, rowsByFn) ← collectSatSource Γ ha a nodes rowsByFn (fuel - 1)
    collectSatSource Γ hb b nodes rowsByFn (fuel - 1)
  | .cons _ _ =>
    let rowsByFn ← collectConsRows h tbl tbl (fun _ pf => pf) rowsByFn
    return (nodes, rowsByFn)
  | _ => return (nodes, rowsByFn)

private def isPureDefEq (a b : Lean.Expr) : MetaM Bool := do
  if a == b then return true
  withoutModifyingState (withDefault (isDefEq a b))

private def isFastTableEq (a b : Lean.Expr) : MetaM Bool := do
  if a == b then return true
  withoutModifyingState (withReducible (isDefEq a b))

private def mkXFreeProofClean (asE rsE specE : Lean.Expr) : MetaM Lean.Expr := do
  let tupTy := mkApp3 (mkConst ``Tup) (mkConst ``Ty) (mkConst ``Val) asE
  let memTy := mkApp (mkConst ``Mem) (mkNatLit 64)
  let postTy := mkApp (mkConst ``Post) rsE
  let xpostTy := mkConst ``XPost
  withLocalDeclD `xs tupTy fun xs =>
  withLocalDeclD `m memTy fun m =>
  withLocalDeclD `Q postTy fun Q =>
  withLocalDeclD `X xpostTy fun X =>
  withLocalDeclD `X' xpostTy fun X' => do
    let sApp := mkApp4 specE xs m Q X
    withLocalDeclD `h sApp fun h =>
      mkLambdaFVars #[xs, m, Q, X, X', h] h

private def solveEntryHas (ctx : SatCtx) (Γ entry : Lean.Expr) : MetaM Lean.Expr := do
  let some (nameE, fnStr, asE, rsE, sDep, bDep) ← unpackSpecEntry? entry
    | throwError "sat_deps: could not unpack SpecEntry `{entry}`"
  let bWhnf ← whnf bDep
  let isTrue := bWhnf.isConstOf ``Bool.true
  for dh in ctx.hasByFn.getD fnStr #[] do
    if ← isPureDefEq sDep dh.spec then
      if isTrue then
        let hX ← mkXFreeProofClean asE rsE sDep
        return mkAppN (mkConst ``hasToEffTrue) #[Γ, nameE, asE, rsE, sDep, hX, dh.pf]
      else
        return mkAppN (mkConst ``hasToEffFalse) #[Γ, nameE, asE, rsE, sDep, dh.pf]
  let cands := ctx.rowsByFn.getD fnStr #[]
  for row in cands do
    if ← isPureDefEq bDep row.noExit then
      if ← isPureDefEq sDep row.spec then
        return mkApp5 (mkConst ``satHasDirect) Γ row.leafTbl row.hLeaf entry row.memPf
  let depHead := sDep.consumeMData.getAppFn.constName?
  for ad in ctx.adapters do
    let adHead := ad.sDep.consumeMData.getAppFn.constName?
    if depHead.isSome && adHead.isSome && depHead != adHead then
      continue
    if ← isPureDefEq sDep ad.sDep then
      for row in cands do
        if ← isPureDefEq bDep row.noExit then
          if ← isPureDefEq ad.sCan row.spec then
            return mkAppN (mkConst ``satHasOfLe)
              #[Γ, row.leafTbl, row.hLeaf, nameE, asE, rsE, sDep, row.spec, bDep, row.memPf, ad.thm]
  throwError "sat_deps: could not discharge SpecEntry `{fnStr}` with spec:{indentExpr sDep}"

private partial def solveSatGoal (ctx : SatCtx) (Γ goalTbl : Lean.Expr) (fuel : Nat := 512) :
    MetaM Lean.Expr := do
  for (hNode, nodeTbl) in ctx.nodes do
    if ← isFastTableEq goalTbl nodeTbl then
      return hNode
  if fuel == 0 then
    throwError "sat_deps: recursion fuel exhausted on `{goalTbl}`"
  match ← inspectListShape goalTbl with
  | .nil => return mkApp (mkConst ``Env.Sat.nil) Γ
  | .append a b =>
    let pa ← solveSatGoal ctx Γ a (fuel - 1)
    let pb ← solveSatGoal ctx Γ b (fuel - 1)
    return mkApp5 (mkConst ``Env.Sat.append) Γ a b pa pb
  | .cons e es =>
    let pe ← solveEntryHas ctx Γ e
    let pes ← solveSatGoal ctx Γ es (fuel - 1)
    return mkApp5 (mkConst ``satCons) Γ e es pe pes
  | .opaque =>
    for (hNode, nodeTbl) in ctx.nodes do
      if ← isPureDefEq goalTbl nodeTbl then
        return hNode
    throwError "sat_deps: cannot decompose opaque spec table `{goalTbl}`"

private partial def unpackCertDeps? (c : Lean.Expr) (fuel : Nat := 8) :
    MetaM (Option Lean.Expr) := do
  let cur := c.consumeMData
  if let .letE _ _ val body _ := cur then
    return ← unpackCertDeps? (body.instantiate1 val) fuel
  if cur.isAppOfArity ``SubsystemCert.mk 6 then
    return some (cur.getArg! 2)
  if fuel == 0 then return none
  if let some u ← withDefault (unfoldDefinition? cur) then
    unpackCertDeps? u (fuel - 1)
  else
    return none

private partial def solveCertDepsGoal (ctx : SatCtx) (Γ certsE : Lean.Expr) (fuel : Nat := 128) :
    MetaM Lean.Expr := do
  if fuel == 0 then
    throwError "sat_cert_deps: recursion fuel exhausted on `{certsE}`"
  match ← inspectListShape certsE with
  | .nil => return mkApp (mkConst ``allDepsSat_nil) Γ
  | .append cs₁ cs₂ =>
    let p₁ ← solveCertDepsGoal ctx Γ cs₁ (fuel - 1)
    let p₂ ← solveCertDepsGoal ctx Γ cs₂ (fuel - 1)
    return mkApp5 (mkConst ``allDepsSat_append) Γ cs₁ cs₂ p₁ p₂
  | .cons c cs =>
    let some depsE ← unpackCertDeps? c
      | throwError "sat_cert_deps: could not unpack SubsystemCert `{c}`"
    let pc ← solveSatGoal ctx Γ depsE
    let pcs ← solveCertDepsGoal ctx Γ cs (fuel - 1)
    return mkApp5 (mkConst ``allDepsSat_cons) Γ c cs pc pcs
  | .opaque =>
    throwError "sat_cert_deps: cannot decompose certificate list `{certsE}`"

private def buildSatCtx (Γ : Lean.Expr) (srcStxs adStxs : Array Term) :
    TacticM SatCtx := do
  let mut nodes : Array (Lean.Expr × Lean.Expr) := #[]
  let mut rowsByFn : Std.HashMap String (Array CanonRow) := {}
  let mut hasByFn : Std.HashMap String (Array DirectHas) := {}
  for stx in srcStxs do
    let pf ← elabTerm stx none
    let ty ← instantiateMVars (← inferType pf)
    let tyClean := ty.consumeMData
    if tyClean.isAppOfArity ``Env.Sat 2 then
      let tbl := tyClean.getArg! 1
      let (ns, rs) ← collectSatSource Γ pf tbl nodes rowsByFn
      nodes := ns
      rowsByFn := rs
    else if tyClean.isAppOfArity ``Env.Has 5 then
      let nameW ← whnf (tyClean.getArg! 1)
      let some fnStr := match nameW with | .lit (.strVal s) => some s | _ => none
        | throwError "sat_deps: expected literal function name in `{ty}`"
      let dh : DirectHas :=
        { fnStr := fnStr, asE := tyClean.getArg! 2, rsE := tyClean.getArg! 3,
          spec := tyClean.getArg! 4, pf := pf }
      hasByFn := hasByFn.insert fnStr ((hasByFn.getD fnStr #[]).push dh)
    else
      throwError "sat_deps: expected `Γ.Sat tbl` or `Γ.Has fn spec`, got `{ty}`"
  let mut adapters : Array AdapterRule := #[]
  for astx in adStxs do
    let thm ← elabTerm astx none
    let aty ← instantiateMVars (← inferType thm)
    let mut cur := aty.consumeMData
    unless cur.isAppOfArity ``Spec.Le 4 do
      cur ← whnf cur
    unless cur.isAppOfArity ``Spec.Le 4 do
      throwError "sat_deps: adapter `{astx}` must have type `S_dep.Le S_canon`, got `{aty}`"
    adapters := adapters.push { thm := thm, sDep := cur.getArg! 2, sCan := cur.getArg! 3 }
  return { nodes := nodes, rowsByFn := rowsByFn, hasByFn := hasByFn, adapters := adapters }

/-- Project `Γ.Sat sub` from a compound `Γ.Sat (t₁ ++ ... ++ tₙ)` hypothesis via
`Env.Sat.left`/`right`. -/
syntax (name := tacSatProj) "sat_proj " term : tactic

/-- Discharge `Γ.Sat deps` from `Γ.Sat` / `Γ.Has` sources and `Spec.Le` adapters without `simp` or
manual `rcases`. -/
syntax (name := tacSatDeps) "sat_deps " "[" term,* "]" (" using " "[" term,* "]")? : tactic

/-- Discharge `∀ c ∈ certs, Γ.Sat c.deps` across a `List SubsystemCert` using `sat_deps`. -/
syntax (name := tacSatCertDeps)
  "sat_cert_deps " "[" term,* "]" (" using " "[" term,* "]")? : tactic

@[tactic tacSatProj] def evalSatProj : Tactic
  | `(tactic| sat_proj $src:term) => withMainContext do
    let g ← getMainGoal
    let gTy ← instantiateMVars (← g.getType)
    let gClean := gTy.consumeMData
    unless gClean.isAppOfArity ``Env.Sat 2 do
      throwError "sat_proj: expected goal `Γ.Sat tbl`, got `{gTy}`"
    let Γ := gClean.getArg! 0
    let goalTbl := gClean.getArg! 1
    let ctx ← buildSatCtx Γ #[src] #[]
    let pf ← solveSatGoal ctx Γ goalTbl
    g.assign pf
  | _ => throwUnsupportedSyntax

@[tactic tacSatDeps] def evalSatDeps : Tactic
  | `(tactic| sat_deps [$[$srcs],*] $[using [$[$ads],*]]?) => withMainContext do
    let g ← getMainGoal
    let gTy ← instantiateMVars (← g.getType)
    let gClean := gTy.consumeMData
    unless gClean.isAppOfArity ``Env.Sat 2 do
      throwError "sat_deps: expected goal `Γ.Sat tbl`, got `{gTy}`"
    let Γ := gClean.getArg! 0
    let goalTbl := gClean.getArg! 1
    let adArr : Array Term := match ads with | some xs => xs | none => #[]
    let ctx ← buildSatCtx Γ srcs adArr
    let pf ← solveSatGoal ctx Γ goalTbl
    g.assign pf
  | _ => throwUnsupportedSyntax

@[tactic tacSatCertDeps] def evalSatCertDeps : Tactic
  | `(tactic| sat_cert_deps [$[$srcs],*] $[using [$[$ads],*]]?) => withMainContext do
    let g ← getMainGoal
    let gTy ← instantiateMVars (← g.getType)
    let .forallE _ _ (.forallE _ memP body _) _ := gTy.consumeMData
      | throwError "sat_cert_deps: expected `∀ c ∈ certs, Γ.Sat c.deps`, got `{gTy}`"
    unless memP.consumeMData.isAppOfArity ``Membership.mem 5 do
      throwError "sat_cert_deps: expected membership premise, got `{memP}`"
    let certsE := memP.consumeMData.getArg! 3
    let bodyClean := body.consumeMData
    unless bodyClean.isAppOfArity ``Env.Sat 2 do
      throwError "sat_cert_deps: expected body `Γ.Sat c.deps`, got `{body}`"
    let Γ := bodyClean.getArg! 0
    let adArr : Array Term := match ads with | some xs => xs | none => #[]
    let ctx ← buildSatCtx Γ srcs adArr
    let pf ← solveCertDepsGoal ctx Γ certsE
    g.assign pf
  | _ => throwUnsupportedSyntax

end

end LeanQbe.T.Examples.Kissat.Proofs.Lib
