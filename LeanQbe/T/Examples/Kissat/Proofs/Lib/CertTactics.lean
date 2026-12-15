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
set_option compiler.extract_closed false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false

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

/-- Project `Γ.Sat sub` from a compound `Γ.Sat (t₁ ++ ... ++ tₙ)` hypothesis via
`Env.Sat.left`/`right`. -/
syntax (name := tacSatProj) "sat_proj " term : tactic

/-- Discharge `Γ.Sat deps` from `Γ.Sat` / `Γ.Has` sources and `Spec.Le` adapters without `simp` or
manual `rcases`. -/
syntax (name := tacSatDeps) "sat_deps " "[" term,* "]" (" using " "[" term,* "]")? : tactic

/-- Discharge `∀ c ∈ certs, Γ.Sat c.deps` across a `List SubsystemCert` using `sat_deps`. -/
syntax (name := tacSatCertDeps)
  "sat_cert_deps " "[" term,* "]" (" using " "[" term,* "]")? : tactic

end

meta section

open Lean Elab Meta Tactic

-- Tuple aliases avoid structure recursors/projections/noConfusion decls in .olean.private
private abbrev CanonRow := String × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr
private abbrev DirectHas := String × Lean.Expr × Lean.Expr
private abbrev AdapterRule := Lean.Expr × Lean.Expr × Lean.Expr
private abbrev RowTable := Array (List CanonRow)
private abbrev SatCtx :=
  List (Lean.Expr × Lean.Expr) × RowTable × List DirectHas × List AdapterRule

@[noinline] private def failExpr (pfx : String) (e : Lean.Expr) : MetaM Empty := do
  throw (.error (← getRef)
    (MessageData.ofFormat (pfx ++ " `") ++ MessageData.ofExpr e ++ MessageData.ofFormat "`"))

@[noinline] private def argAt (e : Lean.Expr) (i : Nat) : Lean.Expr :=
  e.getArg! i

@[noinline] private def kConst (isSat : Bool) (s : String) : Lean.Expr :=
  let base := if isSat then `LeanQbe ++ `T ++ `Env ++ `Sat
              else `LeanQbe ++ `T ++ `Examples ++ `Kissat ++ `Proofs ++ `Lib
  mkConst (Name.str base s)

@[noinline] private def instM (e : Lean.Expr) : MetaM Lean.Expr := do
  if !e.hasMVar then return e
  modifyGet fun s =>
    let (r, mctx) := Lean.instantiateMVarsCore s.mctx e
    (r, { s with mctx })

@[noinline, nospecialize] private def withTransp {α : Type} (m : TransparencyMode)
    (act : MetaM α) : MetaM α :=
  withTransparency m act

@[noinline] private def isDefEqCore (reducible : Bool) (a b : Lean.Expr) : MetaM Bool := do
  if a == b then return true
  let s ← Meta.saveState
  try
    withTransp (if reducible then .reducible else .default) (isDefEq a b)
  finally
    s.restore

-- Tag encoding: 0 = opaque, 1 = nil, 2 = cons (hd, tl), 3 = append (lhs, rhs)
private def inspectListShape (e : Lean.Expr) (fuel : Nat) :
    MetaM (UInt8 × Lean.Expr × Lean.Expr) := do
  let cur := e.consumeMData
  let d := Lean.Expr.bvar 0
  if cur.isAppOfArity ``List.nil 1 then return (1, d, d)
  if cur.isAppOfArity ``List.cons 3 then return (2, argAt cur 1, argAt cur 2)
  if cur.isAppOfArity ``HAppend.hAppend 6 then return (3, argAt cur 4, argAt cur 5)
  if cur.isAppOfArity ``List.append 3 then return (3, argAt cur 1, argAt cur 2)
  match fuel with
  | 0 => return (0, d, d)
  | fuel + 1 =>
    if let .letE _ _ val body _ := cur then
      inspectListShape (body.instantiate1 val) fuel
    else if let some u ← withTransp .default (unfoldDefinition? cur) then
      inspectListShape u fuel
    else return (0, d, d)

private def unfoldToApp (ctor : Name) (arity : Nat) (e : Lean.Expr) (fuel : Nat) :
    MetaM (Option Lean.Expr) := do
  let cur := e.consumeMData
  if cur.isAppOfArity ctor arity then return some cur
  match fuel with
  | 0 => return none
  | fuel + 1 =>
    if let .letE _ _ val body _ := cur then
      unfoldToApp ctor arity (body.instantiate1 val) fuel
    else if let some u ← withTransp .default (unfoldDefinition? cur) then
      unfoldToApp ctor arity u fuel
    else return none

private def unpackSpecEntry? (e : Lean.Expr) : MetaM (Option (Lean.Expr × String)) := do
  let some cur ← unfoldToApp ``SpecEntry.mk 5 e 16 | return none
  let .lit (.strVal fnStr) ← whnf (argAt cur 0) | return none
  return some (cur, fnStr)

private def collectConsRows (hLeaf leafTbl curTbl : Lean.Expr)
    (wrapMem : Lean.Expr → Lean.Expr → Lean.Expr)
    (rowsByFn : RowTable) : Nat → MetaM RowTable
  | 0 => return rowsByFn
  | fuel + 1 => do
    let (tag, hd, tl) ← inspectListShape curTbl 32
    if tag != 2 then return rowsByFn
    let mut rows' := rowsByFn
    if let some (cur, fnStr) ← unpackSpecEntry? hd then
      let memPf := wrapMem hd (mkApp2 (kConst false "specMemHead") hd tl)
      let row : CanonRow := (fnStr, hLeaf, leafTbl, argAt cur 3, argAt cur 4, memPf)
      rows' := rows'.modify ((hash fnStr).toNat &&& 127) (row :: ·)
    let wrapNext := fun target subPf =>
      wrapMem target (mkApp4 (kConst false "specMemTail") hd target tl subPf)
    collectConsRows hLeaf leafTbl tl wrapNext rows' fuel

private def collectSatSource (Γ h tbl : Lean.Expr)
    (nodes : List (Lean.Expr × Lean.Expr)) (rowsByFn : RowTable) :
    Nat → MetaM (List (Lean.Expr × Lean.Expr) × RowTable)
  | 0 => return ((h, tbl) :: nodes, rowsByFn)
  | fuel + 1 => do
    let nodes := (h, tbl) :: nodes
    let (tag, a, b) ← inspectListShape tbl 32
    if tag == 3 then
      let ha := mkApp4 (kConst true "left") Γ a b h
      let hb := mkApp4 (kConst true "right") Γ a b h
      let (nodes, rowsByFn) ← collectSatSource Γ ha a nodes rowsByFn fuel
      collectSatSource Γ hb b nodes rowsByFn fuel
    else if tag == 2 then
      return (nodes, ← collectConsRows h tbl tbl (fun _ pf => pf) rowsByFn 512)
    else return (nodes, rowsByFn)

private def findDirectHas (sDep : Lean.Expr) (fnStr : String) :
    List DirectHas → MetaM (Option Lean.Expr)
  | [] => return none
  | (dhFn, dhSpec, dhPf) :: rest => do
    if dhFn == fnStr then
      if ← isDefEqCore false sDep dhSpec then return some dhPf
    findDirectHas sDep fnStr rest

private def findMatchingRow (bDep targetSpec : Lean.Expr) (fnStr : String) :
    List CanonRow → MetaM (Option CanonRow)
  | [] => return none
  | row :: rest => do
    let (rFn, _, _, rSpec, rNoExit, _) := row
    if rFn == fnStr then
      if ← isDefEqCore false bDep rNoExit then
        if ← isDefEqCore false targetSpec rSpec then return some row
    findMatchingRow bDep targetSpec fnStr rest

private def findAdapter (sDep bDep : Lean.Expr) (fnStr : String)
    (depHead : Option Name) (cands : List CanonRow) :
    List AdapterRule → MetaM (Option (Lean.Expr × CanonRow))
  | [] => return none
  | (thm, adDep, adCan) :: rest => do
    let adHead := adDep.consumeMData.getAppFn.constName?
    if !(depHead.isSome && adHead.isSome && depHead != adHead) then
      if ← isDefEqCore false sDep adDep then
        if let some row ← findMatchingRow bDep adCan fnStr cands then
          return some (thm, row)
    findAdapter sDep bDep fnStr depHead cands rest

@[noinline] private def solveEntryHas (ctx : SatCtx) (Γ entry : Lean.Expr) : MetaM Lean.Expr := do
  let (_, rowsByFn, directs, adapters) := ctx
  let some (cur, fnStr) ← unpackSpecEntry? entry
    | nomatch (← failExpr "sat_deps: could not unpack SpecEntry" entry)
  let sDep := argAt cur 3
  let bDep := argAt cur 4
  if let some dhPf ← findDirectHas sDep fnStr directs then
    let nameE := argAt cur 0; let asE := argAt cur 1; let rsE := argAt cur 2
    if (← whnf bDep).isConstOf ``Bool.true then
      let tupTy := mkApp3 (mkConst ``Tup) (mkConst ``Ty) (mkConst ``Val) asE
      let memTy := mkApp (mkConst ``Mem) (mkNatLit 64)
      let postTy := mkApp (mkConst ``Post) rsE
      let xpostTy := mkConst ``XPost
      let sApp := mkApp4 sDep (.bvar 4) (.bvar 3) (.bvar 2) (.bvar 1)
      let hX := .lam `xs tupTy (.lam `m memTy (.lam `Q postTy (.lam `X xpostTy
        (.lam `X' xpostTy (.lam `h sApp (.bvar 0) .default) .default)
        .default) .default) .default) .default
      return mkApp (mkApp6 (kConst false "hasToEffTrue") Γ nameE asE rsE sDep hX) dhPf
    return mkApp6 (kConst false "hasToEffFalse") Γ nameE asE rsE sDep dhPf
  let cands := rowsByFn.getD ((hash fnStr).toNat &&& 127) []
  if let some (_, hLeaf, leafTbl, _, _, memPf) ← findMatchingRow bDep sDep fnStr cands then
    return mkApp5 (kConst false "satHasDirect") Γ leafTbl hLeaf entry memPf
  let depHead := sDep.consumeMData.getAppFn.constName?
  if let some (thm, (_, hLeaf, leafTbl, rSpec, _, memPf)) ←
      findAdapter sDep bDep fnStr depHead cands adapters then
    return mkApp5
      (mkApp6 (kConst false "satHasOfLe") Γ leafTbl hLeaf
        (argAt cur 0) (argAt cur 1) (argAt cur 2))
      sDep rSpec bDep memPf thm
  nomatch (← failExpr ("sat_deps: could not discharge SpecEntry `" ++ fnStr ++ "` with spec:") sDep)

private def findNode (fast : Bool) (goalTbl : Lean.Expr) :
    List (Lean.Expr × Lean.Expr) → MetaM (Option Lean.Expr)
  | [] => return none
  | (hNode, nodeTbl) :: rest => do
    if ← isDefEqCore fast goalTbl nodeTbl then return some hNode
    findNode fast goalTbl rest

private def solveListGoal (isCert : Bool) (ctx : SatCtx) (Γ goalE : Lean.Expr) (fuel : Nat) :
    MetaM Lean.Expr := do
  if !isCert then
    if let some hNode ← findNode true goalE ctx.1 then return hNode
  match fuel with
  | 0 =>
    let msg := if isCert then "sat_cert_deps: recursion fuel exhausted on"
               else "sat_deps: recursion fuel exhausted on"
    nomatch (← failExpr msg goalE)
  | fuel + 1 =>
    let (tag, a, b) ← inspectListShape goalE 32
    if tag == 1 then
      return mkApp (kConst (!isCert) (if isCert then "allDepsSat_nil" else "nil")) Γ
    if tag == 3 then
      let pa ← solveListGoal isCert ctx Γ a fuel
      let pb ← solveListGoal isCert ctx Γ b fuel
      let appC := kConst (!isCert) (if isCert then "allDepsSat_append" else "append")
      return mkApp5 appC Γ a b pa pb
    if tag == 2 then
      let pe ←
        if isCert then
          let some certCur ← unfoldToApp ``SubsystemCert.mk 6 a 16
            | nomatch (← failExpr "sat_cert_deps: could not unpack SubsystemCert" a)
          solveListGoal false ctx Γ (argAt certCur 2) fuel
        else
          solveEntryHas ctx Γ a
      let pes ← solveListGoal isCert ctx Γ b fuel
      let consC := kConst false (if isCert then "allDepsSat_cons" else "satCons")
      return mkApp5 consC Γ a b pe pes
    if !isCert then
      if let some hNode ← findNode false goalE ctx.1 then return hNode
    let msg := if isCert then "sat_cert_deps: cannot decompose certificate list"
               else "sat_deps: cannot decompose opaque spec table"
    nomatch (← failExpr msg goalE)

private def collectSrcStxs (Γ : Lean.Expr) (nodes : List (Lean.Expr × Lean.Expr))
    (rowsByFn : RowTable) (directs : List DirectHas) :
    List Syntax → TermElabM (List (Lean.Expr × Lean.Expr) × RowTable × List DirectHas)
  | [] => return (nodes, rowsByFn, directs)
  | stx :: rest => do
    let pf ← Term.elabTerm stx none
    let ty ← instM (← inferType pf)
    let tyClean := ty.consumeMData
    if tyClean.isAppOfArity ``Env.Sat 2 then
      let (ns, rs) ← collectSatSource Γ pf (argAt tyClean 1) nodes rowsByFn 128
      collectSrcStxs Γ ns rs directs rest
    else if tyClean.isAppOfArity ``Env.Has 5 then
      let .lit (.strVal fnStr) ← whnf (argAt tyClean 1)
        | nomatch (← failExpr "sat_deps: expected literal function name in" ty)
      collectSrcStxs Γ nodes rowsByFn ((fnStr, argAt tyClean 4, pf) :: directs) rest
    else nomatch (← failExpr "sat_deps: expected `Γ.Sat tbl` or `Γ.Has fn spec`, got" ty)

private def collectAdStxs (acc : List AdapterRule) : List Syntax → TermElabM (List AdapterRule)
  | [] => return acc
  | astx :: rest => do
    let thm ← Term.elabTerm astx none
    let aty ← instM (← inferType thm)
    let cur0 := aty.consumeMData
    let cur ← if cur0.isAppOfArity ``Spec.Le 4 then pure cur0 else whnf cur0
    unless cur.isAppOfArity ``Spec.Le 4 do
      nomatch (← failExpr "sat_deps: adapter must have type `S_dep.Le S_canon`, got" aty)
    collectAdStxs ((thm, argAt cur 2, argAt cur 3) :: acc) rest

private def parseSatGoal (isCert : Bool) (tag : String) (gTy : Lean.Expr) :
    Except (String × Lean.Expr) (Lean.Expr × Lean.Expr) :=
  let gClean := gTy.consumeMData
  if isCert then
    match gClean with
    | .forallE _ _ (.forallE _ memP body _) _ =>
      let memClean := memP.consumeMData
      if !memClean.isAppOfArity ``Membership.mem 5 then
        .error ("sat_cert_deps: expected membership premise, got", memP)
      else
        let bodyClean := body.consumeMData
        if !bodyClean.isAppOfArity ``Env.Sat 2 then
          .error ("sat_cert_deps: expected body `Γ.Sat c.deps`, got", body)
        else .ok (argAt bodyClean 0, argAt memClean 3)
    | _ => .error ("sat_cert_deps: expected `∀ c ∈ certs, Γ.Sat c.deps`, got", gTy)
  else if gClean.isAppOfArity ``Env.Sat 2 then
    .ok (argAt gClean 0, argAt gClean 1)
  else .error (tag ++ ": expected goal `Γ.Sat tbl`, got", gTy)

@[noinline] private def runSatStx (mode : UInt8) (stx : Syntax) : TacticM Unit := do
  let isProj := mode == 0
  let isCert := mode == 2
  let k := if isProj then ``tacSatProj else if isCert then ``tacSatCertDeps else ``tacSatDeps
  unless stx.isOfKind k && stx.getNumArgs == (if isProj then 2 else 5) do
    throw (.internal unsupportedSyntaxExceptionId)
  let srcs := if isProj then [stx.getArg 1] else (stx.getArg 2).getSepArgs.toList
  let ads :=
    if isProj then []
    else let o := stx.getArg 4; if o.isNone then [] else (o.getArg 2).getSepArgs.toList
  let tag := if isProj then "sat_proj" else if isCert then "sat_cert_deps" else "sat_deps"
  withMainContext do
    let g ← getMainGoal
    let gTy ← instM (← g.getType)
    let (Γ, targetE) ← match parseSatGoal isCert tag gTy with
      | .ok r => pure r
      | .error (msg, e) => nomatch (← failExpr msg e)
    let (nodes, rowsByFn, directs) ← collectSrcStxs Γ [] (Array.replicate 128 []) [] srcs
    let adapters ← collectAdStxs [] ads
    let pf ← solveListGoal isCert (nodes, rowsByFn, directs, adapters) Γ targetE
      (if isCert then 640 else 512)
    let _ ← g.checkedAssign pf

@[tactic tacSatProj] public def evalSatProj : Tactic := runSatStx 0

@[tactic tacSatDeps] public def evalSatDeps : Tactic := runSatStx 1

@[tactic tacSatCertDeps] public def evalSatCertDeps : Tactic := runSatStx 2

end

end LeanQbe.T.Examples.Kissat.Proofs.Lib
