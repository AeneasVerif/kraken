/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Agate.Dsl
public meta import Lean
public meta import LeanQbe.T.Examples.Quartz.Agate.Dsl
meta import LeanQbe.T.Native.Std3Guard

/-!
# Agate Surface DSL Elaborator (`Agate.DslElab`)

Meta-level elaborator for `(agate| ...)`, `agate_compile`, `agate_lower`, and `agate_lower_fast`,
separated from `Agate.Dsl` (runtime + syntax) to satisfy the `[M3]` meta-import firewall.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false

namespace LeanQbe.T.Examples.Quartz.Agate

open LeanQbe.T.Examples.Quartz

/-! ## 3. Meta Elaborator Implementation -/

meta section

open Lean Meta Elab Term Command

/-- Lightweight elaborated Agate type descriptor used inside `TermElabM`. -/
private inductive TyDesc where
  | base (qTy : Expr)
  | nat
  | int
  | any (aTy : Expr)
  deriving Inhabited

private def TyDesc.toATypeExpr : TyDesc → Expr
  | .base q => Lean.mkApp (Lean.mkConst ``AType.base) q
  | .nat    => Lean.mkConst ``AType.nat
  | .int    => Lean.mkConst ``AType.int
  | .any a  => a

private def mkQBits (w : Expr) : Expr := mkApp (mkConst ``QType.bits) w
private def mkQPair (a b : Expr) : Expr := mkApp2 (mkConst ``QType.pair) a b
private def qBoolE : Expr := mkConst ``QType.bool
private def qUnitE : Expr := mkConst ``QType.unit
private def qHoleE : Expr := mkConst ``QPath.hole
private def qTypeE : Expr := mkConst ``QType
private def natTyE : Expr := mkConst ``Nat

private def aTag (k : SyntaxNodeKind) : String :=
  match k with
  | .str _ s => s
  | _ => k.toString

private def unwrapAChoice (stx : Syntax) : Syntax :=
  if stx.isOfKind choiceKind then
    let args := stx.getArgs.toList
    (args.find? (fun a => aTag a.getKind == "aIndex")).getD <|
      (args.find? (fun a => aTag a.getKind == "aCallArgTerm")).getD <|
        args.headD stx
  else stx

private def evalNatStatic (ref : Syntax) (e : Expr) : MetaM Nat := do
  let e ← whnf (← instantiateMVars e)
  match_expr e with
  | OfNat.ofNat _ n _ =>
    if let some k := n.rawNatLit? then return k
  | _ =>
    if let some k := e.rawNatLit? then return k
  throwErrorAt ref "agate: expected compile-time `Nat` constant, got `{e}`"

private def tryEvalNat? (e : Expr) : MetaM (Option Nat) := do
  let e ← whnf (← instantiateMVars e)
  match_expr e with
  | OfNat.ofNat _ n _ => return n.rawNatLit?
  | _ => return e.rawNatLit?

private def elabNatTerm (stx : Syntax) : TermElabM Expr :=
  withRef stx do
    let e ← elabTerm stx (some natTyE)
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e

private def elabBvWidth (wStx : Syntax) : TermElabM Expr :=
  withRef wStx do
    match aTag wStx.getKind with
    | "aBvWidthNum"   => return mkNatLit (⟨wStx[0]⟩ : TSyntax `num).getNat
    | "aBvWidthIdent" => elabNatTerm wStx[0]
    | "aBvWidthParen" => elabNatTerm wStx[1]
    | _ => throwErrorAt wStx "agate: invalid bitvector width `{wStx}`"

private def findEnvName? (env : Environment) (nm : Name) : Option Name :=
  if env.contains nm then some nm
  else
    let priv := mkPrivateName env nm
    if env.contains priv then some priv else none

private def tryRunClean {α : Type} (act : TermElabM (Option α)) : TermElabM (Option α) := do
  let saved ← saveState
  try
    let res? ← act
    if res?.isNone then restoreState saved
    return res?
  catch _ =>
    restoreState saved
    return none

private def tryResolveStructQType (e : Expr) : TermElabM (Option Expr) := do
  if let .const typeName _ := e.getAppFn then
    if let some qtypeNm := findEnvName? (← getEnv) (Name.str typeName "qtype") then
      let res := mkAppN (mkConst qtypeNm) e.getAppArgs
      if ← isDefEq (← inferType res) qTypeE then return some res
  return none

private def resolveQType (stx : Term) : TermElabM Expr :=
  withRef stx do
    if let some e ← tryRunClean do
      let e ← elabTerm stx (some qTypeE)
      synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      return if e.hasSorry then none else some e
    then return e
    if let some e ← tryRunClean do
      let tyE ← elabTerm stx none
      synthesizeSyntheticMVarsNoPostponing
      let tyE ← instantiateMVars tyE
      if tyE.hasSorry then return none
      match ← tryResolveStructQType tyE with
      | some r => return some r
      | none => tryResolveStructQType (← whnf tyE)
    then return e
    let e ← elabTerm stx (some qTypeE)
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e

private def resolveAType (stx : Term) : TermElabM TyDesc :=
  withRef stx do
    if stx.raw.isIdent then
      let s := stx.raw.getId.eraseMacroScopes.toString
      if s == "Nat" then return .nat
      if s == "Int" then return .int
    return .base (← resolveQType stx)

/-! ### Struct Field Path Helpers (matching `Quartz.Syntax.QPath.struct`) -/

private def qFieldElemTy : Expr :=
  mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``String) qTypeE

private def mkQStructListExpr : List (Expr × Expr) → Expr
  | [] => mkApp (mkConst ``List.nil [.zero]) qFieldElemTy
  | (nmE, tyE) :: rest =>
    let pairE := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``String) qTypeE nmE tyE
    mkApp3 (mkConst ``List.cons [.zero]) qFieldElemTy pairE (mkQStructListExpr rest)

private partial def unpackQStructFields (ref : Syntax) (e : Expr) :
    MetaM (List (String × Expr × Expr)) := do
  let e ← whnf e
  match_expr e with
  | List.nil _ => return []
  | List.cons _ hd tl =>
    let hd ← whnf hd
    match_expr hd with
    | Prod.mk _ _ nmE tyE =>
      let nmE ← whnf nmE
      let .lit (.strVal nm) := nmE
        | throwErrorAt ref "agate: expected string literal field name, got `{nmE}`"
      return (nm, nmE, tyE) :: (← unpackQStructFields ref tl)
    | _ => throwErrorAt ref "agate: invalid struct field entry `{hd}`"
  | _ => throwErrorAt ref "agate: expected concrete `QStruct` field list, got `{e}`"

private def getStructFieldPath (ref : Syntax) (structTy : Expr) (fname : String) :
    MetaM (Expr × Expr) := do
  let oldExp := (← getEnv).isExporting
  if oldExp then modifyEnv (·.setExporting false)
  try
    let tyW ← whnf (← instantiateMVars structTy)
    match_expr tyW with
    | QType.struct snExpr fieldsExpr =>
      let fields ← unpackQStructFields ref fieldsExpr
      let rec go (pfx : List (Expr × Expr)) : List (String × Expr × Expr) →
          MetaM (List (Expr × Expr) × Expr × Expr × List (Expr × Expr))
        | [] =>
          let avail := ", ".intercalate (fields.map (·.1))
          throwErrorAt ref "agate: struct has no field `{fname}` (available: {avail})"
        | (nm, nmE, fTy) :: tail =>
          if nm == fname then return (pfx.reverse, nmE, fTy, tail.map fun (_, n, t) => (n, t))
          else go ((nmE, fTy) :: pfx) tail
      let (pfx, nmE, fTy, sfx) ← go [] fields
      let path := mkApp5 (mkConst ``QPath.struct) snExpr (mkQStructListExpr pfx) nmE qHoleE
        (mkQStructListExpr sfx)
      return (path, fTy)
    | _ => throwErrorAt ref "agate: cannot access field `.{fname}` on non-struct `{tyW}`"
  finally
    if oldExp then modifyEnv (·.setExporting true)

private def getStructFieldsMeta (ref : Syntax) (structTy : Expr) :
    MetaM (List (String × Expr)) := do
  let oldExp := (← getEnv).isExporting
  if oldExp then modifyEnv (·.setExporting false)
  try
    let tyW ← whnf (← instantiateMVars structTy)
    match_expr tyW with
    | QType.struct _ fieldsExpr =>
      let fs ← unpackQStructFields ref fieldsExpr
      return fs.map fun (n, _, t) => (n, t)
    | _ => throwErrorAt ref "agate: expected struct `QType`, got `{tyW}`"
  finally
    if oldExp then modifyEnv (·.setExporting true)

/-! ### AST Constructors for `AExpr` & `AEExpr` -/

private def mkAConst (qTy c : Expr) : Expr := mkApp2 (mkConst ``AExpr.const) qTy c
private def mkANatLit (n : Nat) : Expr := mkApp (mkConst ``AExpr.natLit) (mkNatLit n)
private def mkAIntLit (z : Int) : Expr :=
  let zE := if z ≥ 0 then mkApp (mkConst ``Int.ofNat) (mkNatLit z.toNat)
            else mkApp (mkConst ``Int.negSucc) (mkNatLit ((-z - 1).toNat))
  mkApp (mkConst ``AExpr.intLit) zE
private def mkAVar (ty : TyDesc) (idx : Nat) : Expr :=
  mkApp2 (mkConst ``AExpr.var) ty.toATypeExpr (mkNatLit idx)
private def mkABvConst (wE nE : Expr) : Expr :=
  mkAConst (mkQBits wE) (mkApp2 (mkConst ``BitVec.ofNat) wE nE)
private def mkABTrue : Expr := mkABvConst (mkNatLit 1) (mkNatLit 1)
private def mkABFalse : Expr := mkABvConst (mkNatLit 1) (mkNatLit 0)
private def mkAUnit : Expr := mkABvConst (mkNatLit 0) (mkNatLit 0)
private def mkAShift (delta : Nat) (ty : TyDesc) (e : Expr) : Expr :=
  if delta == 0 then e
  else mkApp4 (mkConst ``AExpr.shift) (mkNatLit delta) (mkNatLit 0) ty.toATypeExpr e
private def mkAEShift (delta : Nat) (ty : TyDesc) (e : Expr) : Expr :=
  if delta == 0 then e
  else mkApp4 (mkConst ``AEExpr.shift) (mkNatLit delta) (mkNatLit 0) ty.toATypeExpr e
private def mkAQUnop (t1 t2 op e : Expr) : Expr :=
  mkApp4 (mkConst ``AExpr.qUnop) t1 t2 op e
private def mkAQBinop (t1 t2 t3 op a b : Expr) : Expr :=
  mkApp6 (mkConst ``AExpr.qBinop) t1 t2 t3 op a b
private def mkARet (ty : TyDesc) (e : Expr) : Expr :=
  mkApp2 (mkConst ``AEExpr.ret) ty.toATypeExpr e
private def mkALetE (hint : String) (tx t : TyDesc) (a body : Expr) : Expr :=
  mkApp5 (mkConst ``AEExpr.letE) (mkStrLit hint) tx.toATypeExpr t.toATypeExpr a body
private def mkABind (hint : String) (tx t : TyDesc) (a body : Expr) : Expr :=
  mkApp5 (mkConst ``AEExpr.bind) (mkStrLit hint) tx.toATypeExpr t.toATypeExpr a body
private def mkAIteExpr (t : TyDesc) (c a b : Expr) : Expr :=
  mkApp4 (mkConst ``AExpr.ite) t.toATypeExpr c a b
private def mkAIteEExpr (t : TyDesc) (c a b : Expr) : Expr :=
  mkApp4 (mkConst ``AEExpr.ite) t.toATypeExpr c a b

private def mkQCompare (signed : Bool) (cmp : QCompare) (w : Expr) : Expr :=
  let sE := Lean.mkConst (if signed then ``Bool.true else ``Bool.false)
  let cE := Lean.mkConst <| match cmp with
    | .lt => ``QCompare.lt | .le => ``QCompare.le | .gt => ``QCompare.gt | .ge => ``QCompare.ge
  mkApp3 (Lean.mkConst ``QBinop.compare) sE cE w

/-! ### Scoped Elaboration Context & ANF Result -/

private structure AScope where
  vars : List (Name × TyDesc) := []        -- index 0 = innermost variable
  fns  : List (Name × Expr × Expr) := []   -- fidx 0 = innermost function `(name, argQTy, retQTy)`

private def AScope.pushVar (sc : AScope) (nm : Name) (ty : TyDesc) : AScope :=
  { sc with vars := (nm, ty) :: sc.vars }

private def AScope.lookupVar? (sc : AScope) (nm : Name) : Option (Nat × TyDesc) :=
  let rec go (i : Nat) : List (Name × TyDesc) → Option (Nat × TyDesc)
    | [] => none
    | (n, t) :: tl => if n == nm then some (i, t) else go (i + 1) tl
  go 0 sc.vars

private def AScope.lookupFn? (sc : AScope) (nm : Name) : Option (Nat × Expr × Expr) :=
  let rec go (i : Nat) : List (Name × Expr × Expr) → Option (Nat × Expr × Expr)
    | [] => none
    | (n, a, b) :: tl => if n == nm then some (i, a, b) else go (i + 1) tl
  go 0 sc.fns

/-- Result of elaborating an `aterm`: either pure `AExpr` (`isExt = false`) or `AEExpr` (`isExt =
true`). -/
private structure ElabRes where
  isExt : Bool
  ty    : TyDesc
  expr  : Expr

private def ElabRes.toEExpr (r : ElabRes) : Expr :=
  if r.isExt then r.expr else mkARet r.ty r.expr

private def expectBaseTy (ref : Syntax) (ctx : String) : TyDesc → TermElabM Expr
  | .base q => return q
  | .nat =>
    throwErrorAt ref
    "agate: {ctx} expects hardware `QType`, got `Nat` (use `.toBv w` or `fitU(w, ...)`)"
  | .int =>
    throwErrorAt ref
    "agate: {ctx} expects hardware `QType`, got `Int` (use `.toBv w` or `fitS(w, ...)`)"
  | .any a =>
    throwErrorAt ref "agate: {ctx} expects concrete hardware `QType`, got polymorphic `{a}`"

private def expectBitsWidth (ref : Syntax) (ctx : String) (td : TyDesc) : TermElabM Expr := do
  let q ← expectBaseTy ref ctx td
  let qW ← whnf (← instantiateMVars q)
  match_expr qW with
  | QType.bits w => return w
  | _ => throwErrorAt ref "agate: {ctx} expects `BitVec w`, got `{qW}`"

private def expectBoolTy (ref : Syntax) (ctx : String) (td : TyDesc) : TermElabM Unit := do
  let q ← expectBaseTy ref ctx td
  unless ← isDefEq q qBoolE do
    throwErrorAt ref "agate: {ctx} expects `BitVec 1` (bool), got `{q}`"

private def ensureTyDescEq (ref : Syntax) (ctx : String) (t1 t2 : TyDesc) : TermElabM Unit := do
  match t1, t2 with
  | .nat, .nat => return ()
  | .int, .int => return ()
  | .base q1, .base q2 =>
    unless ← isDefEq q1 q2 do
      throwErrorAt ref "agate: {ctx}: type mismatch `{q1}` vs `{q2}`"
  | _, _ =>
    unless ← isDefEq t1.toATypeExpr t2.toATypeExpr do
      throwErrorAt ref
        "agate: {ctx}: incompatible Agate types `{t1.toATypeExpr}` vs `{t2.toATypeExpr}`"

private def tryResolveEnumLit? (identStx : Syntax) : TermElabM (Option (Expr × Expr)) := do
  if !identStx.isIdent then return none
  let rawId := identStx.getId
  let .str enumPrefix ctorStr := rawId | return none
  let valNm := Name.str enumPrefix ("val_" ++ ctorStr)
  let qtypeNm := Name.str enumPrefix "qtype"
  tryRunClean do
    let valResolved ← resolveGlobalConstNoOverload (mkIdent valNm)
    let qtResolved ← resolveGlobalConstNoOverload (mkIdent qtypeNm)
    let qtE := Lean.mkConst qtResolved
    let valE := Lean.mkConst valResolved
    if ← isDefEq (← inferType qtE) qTypeE then
      return some (qtE, mkAConst qtE valE)
    return none

/-- Coerce a pure `ElabRes` (`AExpr`) to match expected type (promotes `Nat`→`Int` when needed). -/
private def coerceExprTo (ref : Syntax) (ctx : String) (exp : TyDesc) (r : ElabRes) :
    TermElabM ElabRes := do
  match exp, r.ty with
  | .int, .nat =>
    if r.isExt then
      return ⟨true, .int,
        mkABind "_i" .nat .int r.expr (mkARet .int (mkApp (mkConst ``AExpr.natToInt) (mkAVar .nat
        0)))⟩
    else
      return ⟨false, .int, mkApp (mkConst ``AExpr.natToInt) r.expr⟩
  | _, _ =>
    ensureTyDescEq ref ctx exp r.ty
    return r

/-- Lift an `ElabRes` into pure `AExpr` inside a continuation `k`, shifting any `bind` cleanly. -/
private def withPure (extMode : Bool) (sc : AScope) (r : ElabRes)
    (k : AScope → Nat → Expr → TermElabM ElabRes) : TermElabM ElabRes := do
  if !r.isExt then
    k sc 0 r.expr
  else
    if !extMode then
      throwError
        "agate: extended expression (`let`, struct update, etc.) used in pure `AExpr` context"
    let sc' := sc.pushVar `_anf r.ty
    let bodyRes ← k sc' 1 (mkAVar r.ty 0)
    return ⟨true, bodyRes.ty, mkABind "_anf" r.ty bodyRes.ty r.expr bodyRes.toEExpr⟩

/-- Lift two `ElabRes`s in sequence into pure `AExpr`s (shifting the first if the second binds!). -/
private def withPure2 (extMode : Bool) (sc : AScope) (r1 r2 : ElabRes)
    (k : AScope → Expr → Expr → TermElabM ElabRes) : TermElabM ElabRes := do
  withPure extMode sc r1 fun sc1 _ e1 =>
    withPure extMode sc1 r2 fun sc2 d2 e2 =>
      k sc2 (mkAShift d2 r1.ty e1) e2

/-- Lift three `ElabRes`s in sequence into pure `AExpr`s. -/
private def withPure3 (extMode : Bool) (sc : AScope) (r1 r2 r3 : ElabRes)
    (k : AScope → Expr → Expr → Expr → TermElabM ElabRes) : TermElabM ElabRes := do
  withPure extMode sc r1 fun sc1 _ e1 =>
    withPure extMode sc1 r2 fun sc2 d2 e2 =>
      withPure extMode sc2 r3 fun sc3 d3 e3 =>
        k sc3 (mkAShift (d2 + d3) r1.ty e1) (mkAShift d3 r2.ty e2) e3

/-- Infer whether a syntax node is an unannotated numeric literal (`aNumLit`). -/
private def isBareNum? (stx : Syntax) : Option Nat :=
  let stx := unwrapAChoice stx
  if aTag stx.getKind == "aNumLit" then some (⟨stx[0]⟩ : TSyntax `num).getNat
  else none

/-- Whether a syntax node benefits from top-down expected-type propagation (used to flip
elaboration order in `if`/`match` branches so `: StructType.qtype` annotations are unnecessary). -/
private partial def needsExpTy (stx : Syntax) : Bool :=
  let stx := unwrapAChoice stx
  match aTag stx.getKind with
  | "aNumLit" | "aDefault" | "aConst"
  | "aZext1" | "aSext1" | "aFitU1" | "aFitS1" | "aWrap1" | "aClampU1" | "aClampS1" => true
  | "aStructLit" => stx[2].isNone
  | "aParen" => needsExpTy stx[1]
  | "aIte" => needsExpTy stx[3] && needsExpTy stx[5]
  | "aCtIf" => needsExpTy stx[4] && needsExpTy stx[6]
  | "aLet" => needsExpTy stx[6]
  | _ => false

/-- Extract expected bitvector width from `expTy?` for 1-argument target-width coercions. -/
private def expectWidthFromExp (ref : Syntax) (op : String) (expTy? : Option TyDesc) :
    TermElabM Expr := do
  match expTy? with
  | some td => expectBitsWidth ref s!"1-arg `{op}(...)`" td
  | none =>
    throwErrorAt ref
      "agate: 1-arg `{op}(...)` requires an expected `BitVec w` type; use `{op}(w, ...)`"

/-- Emit a numeric literal typed according to `expTy?` (defaults to `Nat`). -/
private def mkBareNumRes (ref : Syntax) (n : Nat) (expTy? : Option TyDesc) : TermElabM ElabRes := do
  match expTy? with
  | some (.base q) =>
    let qW ← whnf (← instantiateMVars q)
    match_expr qW with
    | QType.bits w => return ⟨false, .base qW, mkABvConst w (mkNatLit n)⟩
    | _ => throwErrorAt ref
      "agate: bare integer literal `{n}` cannot have non-bitvector type `{qW}`"
  | some .int => return ⟨false, .int, mkAIntLit (n : Int)⟩
  | some .nat | some (.any _) | none => return ⟨false, .nat, mkANatLit n⟩

/-- Extract `(isExt, TyDesc)` from a Lean `AExpr t` or `AEExpr t` type. -/
private def matchAgateExprTy? (ty : Expr) : MetaM (Option (Bool × TyDesc)) := do
  let tyW ← whnf (← instantiateMVars ty)
  let parseATy (atE : Expr) : MetaM TyDesc := do
    let atW ← whnf (← instantiateMVars atE)
    match_expr atW with
    | AType.base q => return .base q
    | AType.nat    => return .nat
    | AType.int    => return .int
    | _ => return .any atW
  match_expr tyW with
  | AExpr atE => return some (false, ← parseATy atE)
  | AEExpr atE => return some (true, ← parseATy atE)
  | _ => return none

/-- Elaborate a bare Lean splice `$(term)` or `$ident`, auto-shifting by `sc.vars.length`! -/
private def elabSplice (ref : Syntax) (tStx : Syntax) (sc : AScope) (expTy? : Option TyDesc) :
    TermElabM ElabRes := do
  let expLean? : Option Expr := expTy?.map fun td => mkApp (mkConst ``AExpr) td.toATypeExpr
  let e ← withRef tStx do
    let raw ← match expLean? with
      | some et =>
        if let some ok ← tryRunClean do
          let r ← elabTerm tStx (some et)
          synthesizeSyntheticMVarsNoPostponing
          let r ← instantiateMVars r
          return if r.hasSorry then none else some r
        then pure ok
        else do
          let r ← elabTerm tStx none
          synthesizeSyntheticMVarsNoPostponing
          instantiateMVars r
      | none =>
        let r ← elabTerm tStx none
        synthesizeSyntheticMVarsNoPostponing
        instantiateMVars r
    pure raw
  let ty ← inferType e
  if let some (isExt, td) ← matchAgateExprTy? ty then
    let shifted :=
      if isExt then mkAEShift sc.vars.length td e
      else mkAShift sc.vars.length td e
    return ⟨isExt, td, shifted⟩
  throwErrorAt ref "agate: spliced term has type `{ty}`, expected `AExpr _` or `AEExpr _`"

/-- Build `QPath` pair projection `.1` or `.2`. -/
private def mkPairProj (ref : Syntax) (idx : Nat) (pairQTy : Expr) : TermElabM (Expr × Expr) := do
  let tyW ← whnf (← instantiateMVars pairQTy)
  match_expr tyW with
  | QType.pair a b =>
    if idx == 1 then return (mkApp2 (mkConst ``QPath.pairL) qHoleE b, a)
    else if idx == 2 then return (mkApp2 (mkConst ``QPath.pairR) a qHoleE, b)
    else throwErrorAt ref "agate: pair projection must be `.1` or `.2`, got `.{idx}`"
  | _ => throwErrorAt ref "agate: cannot project `.{idx}` from non-pair `{tyW}`"

/-- Elaborate a single `apat` against scrutinee pure expression `(scrutE, scrutTy)`. -/
private def elabPatCond (patStx : Syntax) (scrutE : Expr) (scrutTy : TyDesc) :
    TermElabM (Option Expr) := do
  let patStx := unwrapAChoice patStx
  match aTag patStx.getKind with
  | "aPatWild" => return none
  | "aPatTrue" =>
    expectBoolTy patStx "`true` pattern" scrutTy
    return some scrutE
  | "aPatFalse" =>
    expectBoolTy patStx "`false` pattern" scrutTy
    return some (mkAQUnop qBoolE qBoolE (mkApp (mkConst ``QUnop.not) (mkNatLit 1)) scrutE)
  | "aPatBv" =>
    let n := (⟨patStx[0]⟩ : TSyntax `num).getNat
    let wE ← elabBvWidth patStx[2]
    let sw ← expectBitsWidth patStx "bitvector pattern" scrutTy
    unless ← isDefEq sw wE do
      throwErrorAt patStx "agate: pattern width `{wE}` does not match scrutinee width `{sw}`"
    let litE := mkABvConst wE (mkNatLit n)
    return some (mkAQBinop (mkQBits sw) (mkQBits sw) qBoolE (mkApp (mkConst ``QBinop.eqBits) sw)
      scrutE litE)
  | "aPatNum" =>
    let n := (⟨patStx[0]⟩ : TSyntax `num).getNat
    match scrutTy with
    | .nat => return some (mkApp2 (mkConst ``AExpr.natEq) scrutE (mkANatLit n))
    | .int => return some (mkApp2 (mkConst ``AExpr.intEq) scrutE (mkAIntLit (n : Int)))
    | .base _ | .any _ =>
      let sw ← expectBitsWidth patStx "numeric pattern" scrutTy
      let litE := mkABvConst sw (mkNatLit n)
      return some (mkAQBinop (mkQBits sw) (mkQBits sw) qBoolE (mkApp (mkConst ``QBinop.eqBits) sw)
        scrutE litE)
  | "aPatEnum" =>
    if let some (eQTy, eVal) ← tryResolveEnumLit? patStx[0] then
      let sw ← expectBitsWidth patStx "enum pattern" scrutTy
      let ew ← expectBitsWidth patStx "enum variant" (.base eQTy)
      unless ← isDefEq sw ew do
        throwErrorAt patStx "agate: enum pattern width `{ew}` does not match scrutinee `{sw}`"
      return some (mkAQBinop (mkQBits sw) (mkQBits sw) qBoolE (mkApp (mkConst ``QBinop.eqBits) sw)
        scrutE eVal)
    throwErrorAt patStx "agate: unknown enum variant pattern `{patStx}`"
  | k => throwErrorAt patStx "agate: unsupported pattern `{k}`"

/-- Bind a tuple destructuring `aletPat` against a pure `AExpr` of type `pairTy`. -/
private partial def bindLetPat (patStx : Syntax) (sc : AScope) (valE : Expr) (valTy : TyDesc)
    (k : AScope → TermElabM ElabRes) : TermElabM ElabRes := do
  let patStx := unwrapAChoice patStx
  match aTag patStx.getKind with
  | "aLetPatWild" => k sc
  | "aLetPatParen" => bindLetPat patStx[1] sc valE valTy k
  | "aLetPatIdent" =>
    let nm := patStx[0].getId.eraseMacroScopes
    let sc' := sc.pushVar nm valTy
    let bodyRes ← k sc'
    return ⟨true, bodyRes.ty, mkALetE nm.toString valTy bodyRes.ty valE bodyRes.toEExpr⟩
  | "aLetPatTuple" =>
    let p0 := patStx[1]
    let rest := patStx[3].getSepArgs.toList
    let rec goTuple (curSc : AScope) (curE : Expr) (curTy : TyDesc) : List Syntax →
      TermElabM ElabRes
      | [] => throwErrorAt patStx "agate: empty tuple pattern"
      | [lastP] => bindLetPat lastP curSc curE curTy k
      | hdP :: tl => do
        let qTy ← expectBaseTy patStx "tuple destructuring" curTy
        let (pL, tyL) ← mkPairProj patStx 1 qTy
        let (pR, tyR) ← mkPairProj patStx 2 qTy
        let eL := mkApp4 (mkConst ``AExpr.get) tyL pL curE mkAUnit
        let eR := mkApp4 (mkConst ``AExpr.get) tyR pR curE mkAUnit
        -- Bind right remainder first only if needed? Bind left, shift right!
        let oldLen := curSc.vars.length
        bindLetPat hdP curSc eL (.base tyL) fun scAfterL => do
          let delta := scAfterL.vars.length - oldLen
          goTuple scAfterL (mkAShift delta (.base tyR) eR) (.base tyR) tl
    goTuple sc valE valTy (p0 :: rest)
  | k => throwErrorAt patStx "agate: unsupported `let` pattern `{k}`"

private def extractSplice? (stx : Syntax) : Option Syntax :=
  let stx := unwrapAChoice stx
  if stx.isAntiquot then some stx.getAntiquotTerm
  else match aTag stx.getKind with
    | "aSpliceTerm"  => some stx[2]
    | "aSpliceIdent" => some stx[1]
    | _ => none

private def splitCompoundName : Name → Option (Name × List String)
  | .str .anonymous _ => none
  | .str p f =>
    match splitCompoundName p with
    | some (root, fs) => some (root, fs ++ [f])
    | none => some (p, [f])
  | _ => none

private def applyFieldChain (ref : Syntax) (r : ElabRes) : List String → TermElabM ElabRes
  | [] => return r
  | fname :: rest => do
    if fname == "toNat" then
      let r' ← match r.ty with
        | .nat => pure r
        | .base _ | .any _ =>
          let w ← expectBitsWidth ref "`.toNat`" r.ty
          pure ⟨false, .nat, mkApp2 (Lean.mkConst ``AExpr.toNat) w r.expr⟩
        | .int => throwErrorAt ref "agate: cannot apply `.toNat` to `Int` (use `natAbs(e)`)"
      applyFieldChain ref r' rest
    else if fname == "toInt" then
      let r' ← match r.ty with
        | .int => pure r
        | .nat => pure ⟨false, .int, mkApp (Lean.mkConst ``AExpr.natToInt) r.expr⟩
        | .base _ | .any _ =>
          let w ← expectBitsWidth ref "`.toInt`" r.ty
          pure ⟨false, .int, mkApp2 (Lean.mkConst ``AExpr.toInt) w r.expr⟩
      applyFieldChain ref r' rest
    else
      let qTy ← expectBaseTy ref s!"`.{fname}`" r.ty
      let (path, leafTy) ← getStructFieldPath ref qTy fname
      let nextE := mkApp4 (Lean.mkConst ``AExpr.get) leafTy path r.expr mkAUnit
      applyFieldChain ref ⟨false, .base leafTy, nextE⟩ rest

private def inferQFnsSig (ref : Syntax) (modStx : Term) : TermElabM (Expr × Expr) :=
  withRef modStx do
    let e ← elabTerm modStx none
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let ty ← inferType e
    forallTelescopeReducing ty fun _ body => do
      let tW ← whnf (← instantiateMVars body)
      match_expr tW with
      | QFns _ _ a b => return (← instantiateMVars a, ← instantiateMVars b)
      | AFns a b => return (← instantiateMVars a, ← instantiateMVars b)
      | _ => throwErrorAt ref
        "agate: `use` target `{modStx}` has type `{tW}`, expected `QFns` or `AFns`"

mutual

/-- Main recursive Agate term elaborator (`AExpr` / `AEExpr`). -/
private partial def elabA (extMode : Bool) (sc : AScope) (stx : Syntax)
    (expTy? : Option TyDesc) : TermElabM ElabRes :=
  withRef stx do
    let stx := unwrapAChoice stx
    if let some spliceInner := extractSplice? stx then
      return ← elabSplice stx spliceInner sc expTy?
    match aTag stx.getKind with
    | "aUnit" => return ⟨false, .base qUnitE, mkAUnit⟩
    | "aParen" => elabA extMode sc stx[1] expTy?
    | "aTrue" => return ⟨false, .base qBoolE, mkABTrue⟩
    | "aFalse" => return ⟨false, .base qBoolE, mkABFalse⟩
    | "aNumLit" =>
      mkBareNumRes stx (⟨stx[0]⟩ : TSyntax `num).getNat expTy?
    | "aBvLit" =>
      let n := (⟨stx[0]⟩ : TSyntax `num).getNat
      let wE ← elabBvWidth stx[2]
      return ⟨false, .base (mkQBits wE), mkABvConst wE (mkNatLit n)⟩
    | "aConst" =>
      let qTy ← match expTy? with
        | some (.base q) => pure q
        | _ =>
          let raw ← elabTerm stx[2] none
          synthesizeSyntheticMVarsNoPostponing
          let raw ← instantiateMVars raw
          let rawTy ← whnf (← inferType raw)
          match_expr rawTy with
          | BitVec w => return ⟨false, .base (mkQBits w), mkAConst (mkQBits w) raw⟩
          | _ => throwErrorAt stx
            "agate: `const(...)` requires an expected `QType` (or `BitVec w` argument)"
      let valE ← elabTerm stx[2] (some (mkApp (mkConst ``QType.interp) qTy))
      synthesizeSyntheticMVarsNoPostponing
      return ⟨false, .base qTy, mkAConst qTy (← instantiateMVars valE)⟩
    | "aDefaultTy" =>
      let qTy ← resolveQType ⟨stx[2]⟩
      return ⟨false, .base qTy, mkAConst qTy (mkApp (mkConst ``QType.default) qTy)⟩
    | "aDefault" =>
      match expTy? with
      | some (.base qTy) => return ⟨false, .base qTy,
        mkAConst qTy (mkApp (mkConst ``QType.default) qTy)⟩
      | some .nat => return ⟨false, .nat, mkANatLit 0⟩
      | some .int => return ⟨false, .int, mkAIntLit 0⟩
      | some (.any _) | none =>
        throwErrorAt stx "agate: `default` requires an expected type; use `default(T)`"
    | "aCtIf" =>
      let cE ← elabTerm stx[2] (some (Lean.mkConst ``Bool))
      synthesizeSyntheticMVarsNoPostponing
      let cW ← whnf (← instantiateMVars cE)
      if cW.isConstOf ``Bool.true then
        elabA extMode sc stx[4] expTy?
      else if cW.isConstOf ``Bool.false then
        elabA extMode sc stx[6] expTy?
      else
        -- Symbolic `fastMem : Bool`! Build a Lean `if cE then t else f` over `AExpr`/`AEExpr`!
        let rT ← elabA extMode sc stx[4] expTy?
        let rF ← elabA extMode sc stx[6] (expTy?.orElse fun _ => some rT.ty)
        ensureTyDescEq stx "`ct_if` branches" rT.ty rF.ty
        if rT.isExt || rF.isExt then
          let tyE := mkApp (Lean.mkConst ``AEExpr) rT.ty.toATypeExpr
          let iteE := mkApp4 (Lean.mkConst ``Bool.casesOn [.succ .zero])
            (mkLambda `_ .default (Lean.mkConst ``Bool) tyE) cE rF.toEExpr rT.toEExpr
          return ⟨true, rT.ty, iteE⟩
        else
          let tyE := mkApp (Lean.mkConst ``AExpr) rT.ty.toATypeExpr
          let iteE := mkApp4 (Lean.mkConst ``Bool.casesOn [.succ .zero])
            (mkLambda `_ .default (Lean.mkConst ``Bool) tyE) cE rF.expr rT.expr
          return ⟨false, rT.ty, iteE⟩
    | "aCtWhen" =>
      let cE ← elabTerm stx[2] (some (Lean.mkConst ``Bool))
      synthesizeSyntheticMVarsNoPostponing
      let cW ← whnf (← instantiateMVars cE)
      if cW.isConstOf ``Bool.true then
        elabA extMode sc stx[4] (some (.base qBoolE))
      else if cW.isConstOf ``Bool.false then
        return ⟨false, .base qBoolE, mkABFalse⟩
      else
        let rT ← elabA extMode sc stx[4] (some (.base qBoolE))
        expectBoolTy stx[4] "`ct_when`" rT.ty
        if rT.isExt then
          let tyE := mkApp (Lean.mkConst ``AEExpr) (TyDesc.base qBoolE).toATypeExpr
          let iteE := mkApp4 (Lean.mkConst ``Bool.casesOn [.succ .zero])
            (mkLambda `_ .default (Lean.mkConst ``Bool) tyE) cE (mkARet (.base qBoolE) mkABFalse)
              rT.toEExpr
          return ⟨true, .base qBoolE, iteE⟩
        else
          let tyE := mkApp (Lean.mkConst ``AExpr) (TyDesc.base qBoolE).toATypeExpr
          let iteE := mkApp4 (Lean.mkConst ``Bool.casesOn [.succ .zero])
            (mkLambda `_ .default (Lean.mkConst ``Bool) tyE) cE mkABFalse rT.expr
          return ⟨false, .base qBoolE, iteE⟩
    | "aSpliceTerm" => elabSplice stx stx[2] sc expTy?
    | "aSpliceIdent" => elabSplice stx stx[1] sc expTy?
    | "aIdent" =>
      let idStx := stx[0]
      let nm := idStx.getId.eraseMacroScopes
      if let some (idx, td) := sc.lookupVar? nm then
        return ⟨false, td, mkAVar td idx⟩
      if let some (eQTy, eVal) ← tryResolveEnumLit? idStx then
        return ⟨false, .base eQTy, eVal⟩
      if let some (root, fchain) := splitCompoundName nm then
        if let some (idx, td) := sc.lookupVar? root then
          return ← applyFieldChain idStx ⟨false, td, mkAVar td idx⟩ fchain
      -- Fall back to Lean local Nat/Int/BitVec variable if in scope!
      if let some res ← tryRunClean do
        let e ← elabTerm idStx none
        synthesizeSyntheticMVarsNoPostponing
        let e ← instantiateMVars e
        if e.hasSorry then return none
        let ty ← whnf (← inferType e)
        match_expr ty with
        | Nat => return some ⟨false, .nat, mkApp (mkConst ``AExpr.natLit) e⟩
        | Int => return some ⟨false, .int, mkApp (mkConst ``AExpr.intLit) e⟩
        | BitVec w => return some ⟨false, .base (mkQBits w), mkAConst (mkQBits w) e⟩
        | _ => return none
      then return res
      throwErrorAt idStx "agate: unknown identifier `{nm}`"
    | "aTuple" =>
      let e0 := stx[1]
      let rest := stx[3].getSepArgs.toList
      let elems := e0 :: rest
      let rec splitExp (n : Nat) (exp? : Option TyDesc) : MetaM (List (Option TyDesc)) := do
        if n ≤ 1 then return [exp?]
        match exp? with
        | some (.base q) =>
          let qW ← whnf (← instantiateMVars q)
          match_expr qW with
          | QType.pair a b => return some (.base a) :: (← splitExp (n - 1) (some (.base b)))
          | _ => return List.replicate n none
        | _ => return List.replicate n none
      let exps ← splitExp elems.length expTy?
      let rec goTuple (curSc : AScope) : List (Syntax × Option TyDesc) → TermElabM ElabRes
        | [] => throwErrorAt stx "agate: empty tuple"
        | [(s, e?)] => elabA extMode curSc s e?
        | (s, e?) :: tl => do
          let r1 ← elabA extMode curSc s e?
          withPure extMode curSc r1 fun sc1 _ v1 => do
            let r2 ← goTuple sc1 tl
            withPure extMode sc1 r2 fun _ d2 v2 => do
              let v1' := mkAShift d2 r1.ty v1
              let q1 ← expectBaseTy s "tuple element" r1.ty
              let q2 ← expectBaseTy stx "tuple tail" r2.ty
              let pairOp := mkApp2 (mkConst ``QBinop.mkPair) q1 q2
              return ⟨false, .base (mkQPair q1 q2), mkAQBinop q1 q2 (mkQPair q1 q2) pairOp v1' v2⟩
      goTuple sc (elems.zip exps)
    | "aZext" | "aZext1" | "aSext" | "aSext1" | "aFitU" | "aFitU1" | "aFitS" | "aFitS1"
    | "aWrap" | "aWrap1" | "aToBv" | "aClampU" | "aClampU1" | "aClampS" | "aClampS1"
    | "aMinFn" | "aMaxFn" | "aNatAbsFn" | "aProjNum" | "aProjField" | "aSliceRange"
    | "aIndex" | "aArrayUpd" =>
      elabCoerce extMode sc stx expTy?
    | "aStructLit" | "aStructUpd" | "aCallExpr" =>
      elabStructOrCall extMode sc stx expTy?
    | "aNeg" =>
      let r ← elabA extMode sc stx[1] expTy?
      withPure extMode sc r fun _ _ e => do
        match r.ty with
        | .int => return ⟨false, .int, mkApp (mkConst ``AExpr.intNeg) e⟩
        | .nat => return ⟨false, .int,
          mkApp (mkConst ``AExpr.intNeg) (mkApp (mkConst ``AExpr.natToInt) e)⟩
        | .base _ | .any _ =>
          let w ← expectBitsWidth stx[1] "unary `-`" r.ty
          return ⟨false, .base (mkQBits w),
            mkAQUnop (mkQBits w) (mkQBits w) (mkApp (mkConst ``QUnop.opp) w) e⟩
    | "aBitNot" =>
      let r ← elabA extMode sc stx[1] expTy?
      withPure extMode sc r fun _ _ e => do
        let w ← expectBitsWidth stx[1] "`~~~`" r.ty
        return ⟨false, .base (mkQBits w),
          mkAQUnop (mkQBits w) (mkQBits w) (mkApp (mkConst ``QUnop.not) w) e⟩
    | "aBoolNot" =>
      let r ← elabA extMode sc stx[1] (some (.base qBoolE))
      withPure extMode sc r fun _ _ e => do
        expectBoolTy stx[1] "`!`" r.ty
        return ⟨false, .base qBoolE,
          mkAQUnop qBoolE qBoolE (mkApp (mkConst ``QUnop.not) (mkNatLit 1)) e⟩
    -- Shifts (`<<<`, `>>>`, `.>>>`)
    | "aShl" | "aShr" | "aSrs" | "aDiv" | "aMod" | "aAdd" | "aSub" | "aMul" | "aAppend"
    | "aBitAnd" | "aBitOr" | "aBitXor" | "aBoolAnd" | "aBoolOr"
    | "aEq" | "aNe" | "aLt" | "aLe" | "aGt" | "aGe" | "aSlt" | "aSle" | "aSgt" | "aSge" =>
      elabBinOp extMode sc stx expTy?
    -- Control flow: `if`, `match`, `let`, `let (a, b)`
    | "aIte" =>
      let rc ← elabA extMode sc stx[1] (some (.base qBoolE))
      withPure extMode sc rc fun sc1 _ ec => do
        expectBoolTy stx[1] "`if` condition" rc.ty
        -- Infer branch type from the informative branch if `expTy?` is none!
        let (ra, rb) ←
          if expTy?.isNone && needsExpTy stx[3] && !needsExpTy stx[5] then
            let rb ← elabA extMode sc1 stx[5] none
            let ra ← elabA extMode sc1 stx[3] (some rb.ty)
            pure (ra, rb)
          else
            let ra ← elabA extMode sc1 stx[3] expTy?
            let rb ← elabA extMode sc1 stx[5] (expTy?.orElse fun _ => some ra.ty)
            pure (ra, rb)
        let resTy ← match ra.ty, rb.ty with
          | .int, .nat | .nat, .int => pure .int
          | _, _ => do ensureTyDescEq stx "`if` branches" ra.ty rb.ty; pure ra.ty
        let ra' ← coerceExprTo stx[3] "`if` then-branch" resTy ra
        let rb' ← coerceExprTo stx[5] "`if` else-branch" resTy rb
        if ra'.isExt || rb'.isExt then
          return ⟨true, resTy, mkAIteEExpr resTy ec ra'.toEExpr rb'.toEExpr⟩
        else
          return ⟨false, resTy, mkAIteExpr resTy ec ra'.expr rb'.expr⟩
    | "aMatch" =>
      let rScrut ← elabA extMode sc stx[1] none
      let arms := stx[3].getArgs.toList
      if arms.isEmpty then throwErrorAt stx "agate: `match` must have at least one arm"
      withPure extMode sc rScrut fun sc1 _ eScrut => do
        -- Elaborate arms right-to-left (last arm must be wildcard or fallback!)
        let rec goArms (curExp? : Option TyDesc) : List Syntax → TermElabM ElabRes
          | [] => throwErrorAt stx "agate: empty match"
          | [arm] => elabA extMode sc1 arm[3] curExp?
          | arm :: rest => do
            let pats := arm[1].getSepArgs.toList
            let mut cond? : Option Expr := none
            let mut hasWild := false
            for p in pats do
              match ← elabPatCond p eScrut rScrut.ty with
              | none => hasWild := true
              | some c =>
                cond? := match cond? with
                  | none => some c
                  | some prev =>
                    some (mkAQBinop qBoolE qBoolE qBoolE (mkApp (mkConst ``QBinop.or) (mkNatLit 1))
                    prev c)
            if hasWild then
              elabA extMode sc1 arm[3] curExp?
            else
              let some cE := cond? | throwErrorAt arm "agate: empty pattern list"
              let (ra, rb) ←
                if curExp?.isNone && needsExpTy arm[3] then
                  let rb ← goArms none rest
                  let ra ← elabA extMode sc1 arm[3] (some rb.ty)
                  pure (ra, rb)
                else
                  let ra ← elabA extMode sc1 arm[3] curExp?
                  let rb ← goArms (curExp?.orElse fun _ => some ra.ty) rest
                  pure (ra, rb)
              let resTy ← match ra.ty, rb.ty with
                | .int, .nat | .nat, .int => pure .int
                | _, _ => do ensureTyDescEq arm "`match` arms" ra.ty rb.ty; pure ra.ty
              let ra' ← coerceExprTo arm[3] "`match` arm" resTy ra
              let rb' ← coerceExprTo arm "`match` tail" resTy rb
              if ra'.isExt || rb'.isExt then
                return ⟨true, resTy, mkAIteEExpr resTy cE ra'.toEExpr rb'.toEExpr⟩
              else
                return ⟨false, resTy, mkAIteExpr resTy cE ra'.expr rb'.expr⟩
        goArms expTy? arms
    | "aLet" =>
      if !extMode then throwErrorAt stx "agate: `let` requires `AEExpr` context"
      let nm := stx[1].getId.eraseMacroScopes
      let tyOpt := stx[2]
      let annTy? ← if tyOpt.isNone then pure none else some <$> resolveAType ⟨tyOpt[1]⟩
      let rVal ← elabA true sc stx[4] annTy?
      let rVal ← match annTy? with
        | some t => coerceExprTo stx[4] s!"`let {nm}`" t rVal
        | none => pure rVal
      let sc' := sc.pushVar nm rVal.ty
      let rBody ← elabA true sc' stx[6] expTy?
      if rVal.isExt then
        return ⟨true, rBody.ty, mkABind nm.toString rVal.ty rBody.ty rVal.expr rBody.toEExpr⟩
      else
        return ⟨true, rBody.ty, mkALetE nm.toString rVal.ty rBody.ty rVal.expr rBody.toEExpr⟩
    | "aLetPat" =>
      if !extMode then throwErrorAt stx "agate: `let (...)` requires `AEExpr` context"
      let patStx := Syntax.node .none ``aLetPatTuple #[stx[1], stx[2], stx[3], stx[4], stx[5]]
      let tyOpt := stx[6]
      let annTy? ← if tyOpt.isNone then pure none else some <$> resolveAType ⟨tyOpt[1]⟩
      let rVal ← elabA true sc stx[8] annTy?
      withPure true sc rVal fun sc1 _ vE =>
        bindLetPat patStx sc1 vE rVal.ty fun sc2 => elabA true sc2 stx[10] expTy?
    | "aExternFn" =>
      let fnNm := stx[1].getId.eraseMacroScopes
      let aQTy ← resolveQType ⟨stx[3]⟩
      let bQTy ← resolveQType ⟨stx[5]⟩
      let sc' := { sc with fns := (fnNm, aQTy, bQTy) :: sc.fns }
      elabA extMode sc' stx[7] expTy?
    | "aUseExtern" =>
      let fnNm := stx[1].getId.eraseMacroScopes
      let (aQTy, bQTy) ← inferQFnsSig stx ⟨stx[3]⟩
      let sc' := { sc with fns := (fnNm, aQTy, bQTy) :: sc.fns }
      elabA extMode sc' stx[5] expTy?
    | "aArgBind" =>
      let argNm := stx[1].getId.eraseMacroScopes
      let aQTy ← resolveQType ⟨stx[3]⟩
      let sc' := sc.pushVar argNm (.base aQTy)
      elabA extMode sc' stx[5] expTy?
    | k => throwErrorAt stx "agate: unsupported syntax `{k}`"

/-- Elaborate coercions, `min`/`max`/`natAbs`, projections, slicing, and array indexing/updates. -/
private partial def elabCoerce (extMode : Bool) (sc : AScope) (stx : Syntax)
    (expTy? : Option TyDesc) : TermElabM ElabRes :=
  withRef stx do
    match aTag stx.getKind with
    | "aZext" | "aZext1" =>
      let is1 := aTag stx.getKind == "aZext1"
      let wE ← if is1 then expectWidthFromExp stx "zext" expTy? else elabNatTerm stx[2]
      let argStx := if is1 then stx[2] else stx[4]
      let r ← elabA extMode sc argStx none
      withPure extMode sc r fun _ _ e => do
        let w1 ← expectBitsWidth argStx "`zext`" r.ty
        let op := mkApp3 (mkConst ``QUnop.resize) (mkConst ``Bool.false) w1 wE
        return ⟨false, .base (mkQBits wE), mkAQUnop (mkQBits w1) (mkQBits wE) op e⟩
    | "aSext" | "aSext1" =>
      let is1 := aTag stx.getKind == "aSext1"
      let wE ← if is1 then expectWidthFromExp stx "sext" expTy? else elabNatTerm stx[2]
      let argStx := if is1 then stx[2] else stx[4]
      let r ← elabA extMode sc argStx none
      withPure extMode sc r fun _ _ e => do
        let w1 ← expectBitsWidth argStx "`sext`" r.ty
        let op := mkApp3 (mkConst ``QUnop.resize) (mkConst ``Bool.true) w1 wE
        return ⟨false, .base (mkQBits wE), mkAQUnop (mkQBits w1) (mkQBits wE) op e⟩
    | "aFitU" | "aFitU1" =>
      let is1 := aTag stx.getKind == "aFitU1"
      let wE ← if is1 then expectWidthFromExp stx "fitU" expTy? else elabNatTerm stx[2]
      let argStx := if is1 then stx[2] else stx[4]
      let r ← elabA extMode sc argStx (some .nat)
      withPure extMode sc r fun _ _ e => do
        ensureTyDescEq argStx "`fitU`" .nat r.ty
        return ⟨false, .base (mkQBits wE), mkApp2 (mkConst ``AExpr.fitU) wE e⟩
    | "aFitS" | "aFitS1" =>
      let is1 := aTag stx.getKind == "aFitS1"
      let wE ← if is1 then expectWidthFromExp stx "fitS" expTy? else elabNatTerm stx[2]
      let argStx := if is1 then stx[2] else stx[4]
      let r ← elabA extMode sc argStx (some .int)
      let r ← coerceExprTo argStx "`fitS`" .int r
      withPure extMode sc r fun _ _ e =>
        return ⟨false, .base (mkQBits wE), mkApp2 (mkConst ``AExpr.fitS) wE e⟩
    | "aWrap" | "aWrap1" =>
      let is1 := aTag stx.getKind == "aWrap1"
      let wE ← if is1 then expectWidthFromExp stx "wrap" expTy? else elabNatTerm stx[2]
      let argStx := if is1 then stx[2] else stx[4]
      let r ← elabA extMode sc argStx none
      withPure extMode sc r fun _ _ e => do
        match r.ty with
        | .nat => return ⟨false, .base (mkQBits wE), mkApp2 (mkConst ``AExpr.ofNat) wE e⟩
        | .int => return ⟨false, .base (mkQBits wE), mkApp2 (mkConst ``AExpr.ofInt) wE e⟩
        | .base _ | .any _ =>
          let w1 ← expectBitsWidth argStx "`wrap`" r.ty
          let op := mkApp3 (mkConst ``QUnop.resize) (mkConst ``Bool.false) w1 wE
          return ⟨false, .base (mkQBits wE), mkAQUnop (mkQBits w1) (mkQBits wE) op e⟩
    | "aToBv" =>
      let wE ← elabNatTerm stx[3]
      let r ← elabA extMode sc stx[0] none
      withPure extMode sc r fun _ _ e => do
        match r.ty with
        | .nat => return ⟨false, .base (mkQBits wE), mkApp2 (mkConst ``AExpr.ofNat) wE e⟩
        | .int => return ⟨false, .base (mkQBits wE), mkApp2 (mkConst ``AExpr.ofInt) wE e⟩
        | .base _ | .any _ =>
          let w1 ← expectBitsWidth stx[0] "`.toBv`" r.ty
          let op := mkApp3 (mkConst ``QUnop.resize) (mkConst ``Bool.false) w1 wE
          return ⟨false, .base (mkQBits wE), mkAQUnop (mkQBits w1) (mkQBits wE) op e⟩
    | "aClampU" | "aClampU1" =>
      let is1 := aTag stx.getKind == "aClampU1"
      let wE ← if is1 then expectWidthFromExp stx "clampU" expTy? else elabNatTerm stx[2]
      let argStx := if is1 then stx[2] else stx[4]
      let r ← elabA extMode sc argStx (some .nat)
      withPure extMode sc r fun _ _ e => do
        ensureTyDescEq argStx "`clampU`" .nat r.ty
        return ⟨false, .base (mkQBits wE), mkApp2 (mkConst ``AExpr.clampU) wE e⟩
    | "aClampS" | "aClampS1" =>
      let is1 := aTag stx.getKind == "aClampS1"
      let wE ← if is1 then expectWidthFromExp stx "clampS" expTy? else elabNatTerm stx[2]
      let argStx := if is1 then stx[2] else stx[4]
      let r ← elabA extMode sc argStx (some .int)
      let r ← coerceExprTo argStx "`clampS`" .int r
      withPure extMode sc r fun _ _ e =>
        return ⟨false, .base (mkQBits wE), mkApp2 (mkConst ``AExpr.clampS) wE e⟩
    | "aMinFn" | "aMaxFn" =>
      let isMax := aTag stx.getKind == "aMaxFn"
      let r1 ← elabA extMode sc stx[2] none
      let r2 ← elabA extMode sc stx[4] (some r1.ty)
      match r1.ty, r2.ty with
      | .nat, .nat =>
        withPure2 extMode sc r1 r2 fun _ e1 e2 =>
          return ⟨false, .nat, mkApp2 (mkConst (if isMax then ``AExpr.natMax
            else ``AExpr.natMin)) e1 e2⟩
      | .int, .int | .int, .nat | .nat, .int =>
        let r1' ← coerceExprTo stx[2] "min/max" .int r1
        let r2' ← coerceExprTo stx[4] "min/max" .int r2
        withPure2 extMode sc r1' r2' fun _ e1 e2 =>
          return ⟨false, .int, mkApp2 (mkConst (if isMax then ``AExpr.intMax
            else ``AExpr.intMin)) e1 e2⟩
      | _, _ => throwErrorAt stx "agate: `min`/`max` expect `Nat` or `Int` operands"
    | "aNatAbsFn" =>
      let r ← elabA extMode sc stx[2] (some .int)
      let r ← coerceExprTo stx[2] "`natAbs`" .int r
      withPure extMode sc r fun _ _ e =>
        return ⟨false, .nat, mkApp (mkConst ``AExpr.intNatAbs) e⟩
    | "aProjNum" =>
      let idx := (⟨stx[2]⟩ : TSyntax `num).getNat
      let r ← elabA extMode sc stx[0] none
      withPure extMode sc r fun _ _ e => do
        let qTy ← expectBaseTy stx[0] s!"`.{idx}`" r.ty
        let (path, leafTy) ← mkPairProj stx idx qTy
        return ⟨false, .base leafTy, mkApp4 (mkConst ``AExpr.get) leafTy path e mkAUnit⟩
    | "aProjField" =>
      let fname := stx[2].getId.eraseMacroScopes.toString
      let r ← elabA extMode sc stx[0] none
      if fname == "toNat" then
        withPure extMode sc r fun _ _ e => do
          match r.ty with
          | .nat => return ⟨false, .nat, e⟩
          | .base _ | .any _ =>
            let w ← expectBitsWidth stx[0] "`.toNat`" r.ty
            return ⟨false, .nat, mkApp2 (mkConst ``AExpr.toNat) w e⟩
          | .int => throwErrorAt stx "agate: cannot apply `.toNat` to `Int` (use `natAbs(e)`)"
      else if fname == "toInt" then
        withPure extMode sc r fun _ _ e => do
          match r.ty with
          | .int => return ⟨false, .int, e⟩
          | .nat => return ⟨false, .int, mkApp (mkConst ``AExpr.natToInt) e⟩
          | .base _ | .any _ =>
            let w ← expectBitsWidth stx[0] "`.toInt`" r.ty
            return ⟨false, .int, mkApp2 (mkConst ``AExpr.toInt) w e⟩
      else
        withPure extMode sc r fun _ _ e => do
          let qTy ← expectBaseTy stx[0] s!"`.{fname}`" r.ty
          let (path, leafTy) ← getStructFieldPath stx qTy fname
          return ⟨false, .base leafTy, mkApp4 (mkConst ``AExpr.get) leafTy path e mkAUnit⟩
    | "aSliceRange" =>
      let r ← elabA extMode sc stx[0] none
      let hiE ← elabNatTerm stx[2]
      let loE ← elabNatTerm stx[4]
      let hi ← evalNatStatic stx[2] hiE
      let lo ← evalNatStatic stx[4] loE
      if hi < lo then throwErrorAt stx "agate: slice range `[{hi}:{lo}]` has hi < lo"
      let len := hi - lo + 1
      withPure extMode sc r fun _ _ e => do
        let w ← expectBitsWidth stx[0] "bit-slice" r.ty
        let op := mkApp3 (mkConst ``QUnop.slice) w (mkNatLit lo) (mkNatLit len)
        return ⟨false, .base (mkQBits (mkNatLit len)),
          mkAQUnop (mkQBits w) (mkQBits (mkNatLit len)) op e⟩
    | "aIndex" =>
      let r ← elabA extMode sc stx[0] none
      withPure extMode sc r fun sc1 _ e => do
        let qTy ← expectBaseTy stx[0] "indexing" r.ty
        let qW ← whnf (← instantiateMVars qTy)
        match_expr qW with
        | QType.bits w =>
          let i ← match isBareNum? stx[2] with
            | some k => pure k
            | none =>
              if let some sp := extractSplice? stx[2] then evalNatStatic stx[2] (← elabNatTerm sp)
              else evalNatStatic stx[2] (← elabNatTerm stx[2])
          let op := mkApp3 (Lean.mkConst ``QUnop.slice) w (mkNatLit i) (mkNatLit 1)
          return ⟨false, .base qBoolE, mkAQUnop (mkQBits w) qBoolE op e⟩
        | QType.array elemTy lenE =>
          let ri ← elabA extMode sc1 stx[2] none
          withPure extMode sc1 ri fun _ d2 ei => do
            let e' := mkAShift d2 r.ty e
            match ri.ty with
            | .nat =>
              return ⟨false, .base elemTy, mkApp4 (mkConst ``AExpr.getNat) elemTy lenE e' ei⟩
            | .base _ | .any _ =>
              let iw ← expectBitsWidth stx[2] "array index" ri.ty
              let path := mkApp3 (mkConst ``QPath.array) lenE qHoleE iw
              let idxPair := mkAQBinop (mkQBits iw) qUnitE (mkQPair (mkQBits iw) qUnitE)
                (mkApp2 (mkConst ``QBinop.mkPair) (mkQBits iw) qUnitE) ei mkAUnit
              return ⟨false, .base elemTy, mkApp4 (mkConst ``AExpr.get) elemTy path e' idxPair⟩
            | .int => throwErrorAt stx[2] "agate: array index must be `Nat` or `BitVec`, got `Int`"
        | _ => throwErrorAt stx[0] "agate: cannot index into `{qW}`"
    | "aArrayUpd" =>
      if !extMode
        then throwErrorAt stx "agate: array update `arr[i := v]` requires `AEExpr` context"
      let rArr ← elabA true sc stx[0] none
      withPure true sc rArr fun sc1 _ eArr => do
        let qTy ← expectBaseTy stx[0] "array update" rArr.ty
        let qW ← whnf (← instantiateMVars qTy)
        match_expr qW with
        | QType.array elemTy lenE =>
          let ri ← elabA true sc1 stx[2] none
          withPure true sc1 ri fun sc2 d2 ei => do
            let rv ← elabA true sc2 stx[4] (some (.base elemTy))
            withPure true sc2 rv fun _ d3 ev => do
              ensureTyDescEq stx[4] "array update value" (.base elemTy) rv.ty
              let eArr' := mkAShift (d2 + d3) rArr.ty eArr
              let ei' := mkAShift d3 ri.ty ei
              match ri.ty with
              | .nat =>
                return ⟨true, .base qW, mkApp5 (mkConst ``AEExpr.updNat) elemTy lenE ei' eArr' ev⟩
              | .base _ | .any _ =>
                let iw ← expectBitsWidth stx[2] "array update index" ri.ty
                let path := mkApp3 (mkConst ``QPath.array) lenE qHoleE iw
                let idxPair := mkAQBinop (mkQBits iw) qUnitE (mkQPair (mkQBits iw) qUnitE)
                  (mkApp2 (mkConst ``QBinop.mkPair) (mkQBits iw) qUnitE) ei' mkAUnit
                return ⟨true, .base qW, mkApp5 (mkConst ``AEExpr.upd) elemTy path idxPair eArr' ev⟩
              | .int =>
                throwErrorAt stx[2] "agate: array update index must be `Nat` or `BitVec`, got `Int`"
        | _ => throwErrorAt stx[0] "agate: array update target must be `QType.array`, got `{qW}`"
    | k => throwErrorAt stx "agate: internal unexpected coercion syntax `{k}`"

/-- Elaborate struct literals, struct updates, extern calls, and spliced Lean helpers. -/
private partial def elabStructOrCall (extMode : Bool) (sc : AScope) (stx : Syntax)
    (expTy? : Option TyDesc) : TermElabM ElabRes :=
  withRef stx do
    match aTag stx.getKind with
    | "aStructLit" =>
      if !extMode then throwErrorAt stx "agate: struct literal requires `AEExpr` context"
      let tyOpt := stx[2]
      let qTy ← if tyOpt.isNone then
          match expTy? with
          | some (.base q) => pure q
          | _ => throwErrorAt stx
            "agate: struct literal requires `: StructType` annotation or expected type"
        else resolveQType ⟨tyOpt[1]⟩
      let fields ← getStructFieldsMeta stx qTy
      let assigns := stx[1].getSepArgs.toList
      let baseRes : ElabRes := ⟨false, .base qTy,
        mkAConst qTy (mkApp (mkConst ``QType.default) qTy)⟩
      let rec applyAssigns (curSc : AScope) (curRes : ElabRes) : List Syntax → TermElabM ElabRes
        | [] => return curRes
        | aStx :: rest => do
          let fnm := aStx[0].getId.eraseMacroScopes.toString
          let fTy ← match fields.find? (fun p => p.1 == fnm) with
            | some (_, t) => pure t
            | none => throwErrorAt aStx "agate: unknown field `{fnm}`"
          let (path, leafTy) ← getStructFieldPath aStx qTy fnm
          withPure true curSc curRes fun sc1 _ sE => do
            let rv ← elabA true sc1 aStx[2] (some (.base fTy))
            withPure true sc1 rv fun sc2 d2 vE => do
              ensureTyDescEq aStx[2] s!"field `{fnm}`" (.base leafTy) rv.ty
              let sE' := mkAShift d2 (.base qTy) sE
              let updE := mkApp5 (mkConst ``AEExpr.upd) leafTy path mkAUnit sE' vE
              applyAssigns sc2 ⟨true, .base qTy, updE⟩ rest
      applyAssigns sc baseRes assigns
    | "aStructUpd" =>
      if !extMode then throwErrorAt stx "agate: struct update requires `AEExpr` context"
      let baseRes ← elabA true sc stx[1] expTy?
      let qTy ← expectBaseTy stx[1] "struct update" baseRes.ty
      let fields ← getStructFieldsMeta stx qTy
      let assigns := stx[3].getSepArgs.toList
      let rec applyUpdAssigns (curSc : AScope) (curRes : ElabRes) : List Syntax → TermElabM ElabRes
        | [] => return curRes
        | aStx :: rest => do
          let fnm := aStx[0].getId.eraseMacroScopes.toString
          let fTy ← match fields.find? (fun p => p.1 == fnm) with
            | some (_, t) => pure t
            | none => throwErrorAt aStx "agate: unknown field `{fnm}`"
          let (path, leafTy) ← getStructFieldPath aStx qTy fnm
          withPure true curSc curRes fun sc1 _ sE => do
            let rv ← elabA true sc1 aStx[2] (some (.base fTy))
            withPure true sc1 rv fun sc2 d2 vE => do
              ensureTyDescEq aStx[2] s!"field `{fnm}`" (.base leafTy) rv.ty
              let sE' := mkAShift d2 (.base qTy) sE
              let updE := mkApp5 (mkConst ``AEExpr.upd) leafTy path mkAUnit sE' vE
              applyUpdAssigns sc2 ⟨true, .base qTy, updE⟩ rest
      applyUpdAssigns sc baseRes assigns
    | "aCallExpr" =>
      let fnStx := unwrapAChoice stx[0]
      let argStxs := stx[2].getSepArgs.toList.map fun a =>
        if aTag a.getKind == "aCallArgTerm" then a[0] else a
      -- Case 1: `x.toBv(w)` parsed as `aCallExpr (aIdent x.toBv) [w]` OR extern function call
      if aTag fnStx.getKind == "aIdent" then
        let fnNm := fnStx[0].getId.eraseMacroScopes
        if let .str p "toBv" := fnNm then
          if p != .anonymous && argStxs.length == 1 then
            let wE ← match isBareNum? argStxs.head! with
              | some k => pure (mkNatLit k)
              | none => elabNatTerm argStxs.head!
            let baseStx := Syntax.node .none ``aIdent #[mkIdent p]
            let r ← elabA extMode sc baseStx none
            return ← withPure extMode sc r fun _ _ e => do
              match r.ty with
              | .nat => return ⟨false, .base (mkQBits wE), mkApp2 (Lean.mkConst ``AExpr.ofNat) wE e⟩
              | .int => return ⟨false, .base (mkQBits wE), mkApp2 (Lean.mkConst ``AExpr.ofInt) wE e⟩
              | .base _ | .any _ =>
                let w1 ← expectBitsWidth fnStx "`.toBv`" r.ty
                let op := mkApp3 (Lean.mkConst ``QUnop.resize) (Lean.mkConst ``Bool.false) w1 wE
                return ⟨false, .base (mkQBits wE), mkAQUnop (mkQBits w1) (mkQBits wE) op e⟩
        if let some (fidx, argQTy, retQTy) := sc.lookupFn? fnNm then
          -- Pack multiple arguments as nested right-associated tuple if `argStxs.length > 1`
          let argRes ←
            if argStxs.length == 1 then
              elabA extMode sc argStxs.head! (some (.base argQTy))
            else
              let rec splitCallExp (n : Nat) (q : Expr) : MetaM (List (Option TyDesc)) := do
                if n ≤ 1 then return [some (.base q)]
                let qW ← whnf (← instantiateMVars q)
                match_expr qW with
                | QType.pair a b => return some (.base a) :: (← splitCallExp (n - 1) b)
                | _ => return List.replicate n none
              let exps ← splitCallExp argStxs.length argQTy
              let rec goPack (curSc : AScope) : List (Syntax × Option TyDesc) → TermElabM ElabRes
                | [] => throwErrorAt stx "agate: empty call args"
                | [(s, e?)] => elabA extMode curSc s e?
                | (s, e?) :: tl => do
                  let r1 ← elabA extMode curSc s e?
                  withPure extMode curSc r1 fun sc1 _ v1 => do
                    let r2 ← goPack sc1 tl
                    withPure extMode sc1 r2 fun _ d2 v2 => do
                      let v1' := mkAShift d2 r1.ty v1
                      let q1 ← expectBaseTy s "call arg" r1.ty
                      let q2 ← expectBaseTy stx "call arg" r2.ty
                      let pairOp := mkApp2 (mkConst ``QBinop.mkPair) q1 q2
                      return ⟨false, .base (mkQPair q1 q2),
                        mkAQBinop q1 q2 (mkQPair q1 q2) pairOp v1' v2⟩
              goPack sc (argStxs.zip exps)
          return ← withPure extMode sc argRes fun _ _ argE => do
            ensureTyDescEq stx s!"call to `{fnNm}`" (.base argQTy) argRes.ty
            return ⟨false, .base retQTy,
              mkApp4 (mkConst ``AExpr.call) argQTy retQTy (mkNatLit fidx) argE⟩
      -- Case 2: Spliced Lean helper combinator `$helper(a, b, ...)`
      if let some helperStx := extractSplice? fnStx then
        let helperE ← withRef helperStx do
          let e ← elabTerm helperStx none
          synthesizeSyntheticMVarsNoPostponing
          instantiateMVars e
        let rec applyArgs (curSc : AScope) (curFn : Expr) (curFnTy : Expr) :
            List Syntax → TermElabM ElabRes
          | [] => do
            if let some (isExt, td) ← matchAgateExprTy? curFnTy then
              return ⟨isExt, td, curFn⟩
            throwErrorAt stx
              "agate: helper result has type `{curFnTy}`, expected `AExpr _` or `AEExpr _`"
          | aStx :: rest => do
            let fnTyW ← whnf curFnTy
            let .forallE _ dom body _ := fnTyW
              | throwErrorAt aStx "agate: helper does not accept more arguments (`{fnTyW}`)"
            if let some (argIsExt, argTd) ← matchAgateExprTy? dom then
              let ra ← elabA extMode curSc aStx (some argTd)
              let ra ← coerceExprTo aStx "helper arg" argTd ra
              if argIsExt then
                let appE := mkApp curFn ra.toEExpr
                applyArgs curSc appE (body.instantiate1 ra.toEExpr) rest
              else
                withPure extMode curSc ra fun sc1 d1 e1 => do
                  -- Shift any already-applied AExpr args inside curFn? Wait: since helpers are
                  -- closed
                  -- terms applied to pure args, shifting `curFn` isn't needed if all args are
                  -- lifted BEFORE app!
                  let _ := d1
                  let appE := mkApp curFn e1
                  applyArgs sc1 appE (body.instantiate1 e1) rest
            else
              let leanArg ← elabTerm aStx (some dom)
              synthesizeSyntheticMVarsNoPostponing
              let leanArg ← instantiateMVars leanArg
              let appE := mkApp curFn leanArg
              applyArgs curSc appE (body.instantiate1 leanArg) rest
        -- Cleanly lift ALL pure AExpr arguments first so every arg sees the exact same final depth!
        let rec collectAndApply (curSc : AScope) (curFnTy : Expr) (accArgs : List (Option ElabRes ×
          Expr))
            (depthAtArg : List Nat) : List Syntax → TermElabM ElabRes
          | [] => do
            let finalDepth := curSc.vars.length
            let mut fnApp := helperE
            for ((rOpt, rawE), dArg) in accArgs.reverse.zip depthAtArg.reverse do
              let argFinal := match rOpt with
                | some r =>
                  let delta := finalDepth - dArg
                  if r.isExt then mkAEShift delta r.ty rawE else mkAShift delta r.ty rawE
                | none => rawE
              fnApp := mkApp fnApp argFinal
            let resTy ← inferType fnApp
            if let some (isExt, td) ← matchAgateExprTy? resTy then
              return ⟨isExt, td, fnApp⟩
            throwErrorAt stx
              "agate: helper result has type `{resTy}`, expected `AExpr _` or `AEExpr _`"
          | aStx :: rest => do
            let fnTyW ← whnf curFnTy
            let .forallE _ dom body _ := fnTyW
              | throwErrorAt aStx "agate: helper does not accept more arguments (`{fnTyW}`)"
            if let some (argIsExt, argTd) ← matchAgateExprTy? dom then
              let ra ← elabA extMode curSc aStx (some argTd)
              let ra ← coerceExprTo aStx "helper arg" argTd ra
              if argIsExt then
                let ae := ra.toEExpr
                collectAndApply curSc (body.instantiate1 ae) ((some ⟨true, ra.ty, ae⟩,
                  ae) :: accArgs)
                  (curSc.vars.length :: depthAtArg) rest
              else
                withPure extMode curSc ra fun sc1 _ e1 =>
                  collectAndApply sc1 (body.instantiate1 e1) ((some ⟨false, ra.ty, e1⟩,
                    e1) :: accArgs)
                    (sc1.vars.length :: depthAtArg) rest
            else
              let aU := unwrapAChoice aStx
              let leanStx : Syntax := match extractSplice? aU with
                | some sp => sp
                | none => match aTag aU.getKind with
                  | "aIdent"  => aU[0]
                  | "aNumLit" => aU[0]
                  | "aTrue"   => mkIdent ``Bool.true
                  | "aFalse"  => mkIdent ``Bool.false
                  | _         => aU
              let leanArg ← elabTerm leanStx (some dom)
              synthesizeSyntheticMVarsNoPostponing
              let leanArg ← instantiateMVars leanArg
              collectAndApply curSc (body.instantiate1 leanArg) ((none, leanArg) :: accArgs)
                (curSc.vars.length :: depthAtArg) rest
        let _ := applyArgs
        return ← collectAndApply sc (← inferType helperE) [] [] argStxs
      throwErrorAt fnStx
        "agate: unknown callable `{fnStx}` (use `$helper(...)` or declare `extern`)"
    -- Prefix unary
    | k => throwErrorAt stx "agate: internal unexpected struct/call syntax `{k}`"

/-- Elaborate shifts, power-of-two div/mod, arithmetic, concatenation, bitwise, bool, and cmp ops.
-/
private partial def elabBinOp (extMode : Bool) (sc : AScope) (stx : Syntax)
    (expTy? : Option TyDesc) : TermElabM ElabRes :=
  withRef stx do
    match aTag stx.getKind with
    | "aShl" | "aShr" | "aSrs" =>
      let tag := aTag stx.getKind
      let kindNm := if tag == "aShl" then ``AShiftKind.shl else if tag == "aShr"
        then ``AShiftKind.lshr else ``AShiftKind.ashr
      let qopNm  := if tag == "aShl" then ``QBinop.slu     else if tag == "aShr" then ``QBinop.sru
        else ``QBinop.srs
      let r1 ← elabA extMode sc stx[0] expTy?
      let r2 ← elabA extMode sc stx[2] none
      withPure2 extMode sc r1 r2 fun _ e1 e2 => do
        match r1.ty, r2.ty with
        | .nat, .nat =>
          throwErrorAt stx "agate: use `2^k * x` for `Nat` scaling (or `.toBv w` first)"
        | .base _, .nat =>
          let w ← expectBitsWidth stx[0] "shift LHS" r1.ty
          return ⟨false, .base (mkQBits w), mkApp4 (mkConst ``AExpr.shNat) (mkConst kindNm) w e1 e2⟩
        | .base _, .base _ =>
          let w1 ← expectBitsWidth stx[0] "shift LHS" r1.ty
          let w2 ← expectBitsWidth stx[2] "shift RHS" r2.ty
          if ← isDefEq w1 w2 then
            return ⟨false, .base (mkQBits w1),
              mkAQBinop (mkQBits w1) (mkQBits w1) (mkQBits w1) (mkApp (mkConst qopNm) w1) e1 e2⟩
          else
            -- Automatic shift-amount conversion via `.toNat` (`shNat` handles any width cleanly!)
            let shN := mkApp2 (mkConst ``AExpr.toNat) w2 e2
            return ⟨false, .base (mkQBits w1),
              mkApp4 (mkConst ``AExpr.shNat) (mkConst kindNm) w1 e1 shN⟩
        | _, _ => throwErrorAt stx "agate: invalid shift operand types"
    -- Power-of-two `/` and `%`
    | "aDiv" | "aMod" =>
      let isDiv := aTag stx.getKind == "aDiv"
      let r1 ← elabA extMode sc stx[0] none
      let dE ← elabNatTerm stx[2]
      let d ← evalNatStatic stx[2] dE
      let some k := exactPow2? d
        | throwErrorAt stx[2] "agate: divisor `{d}` must be a positive power of two (2, 4, 8, ...)"
      withPure extMode sc r1 fun _ _ e1 => do
        match r1.ty with
        | .nat =>
          let cNm := if isDiv then ``AExpr.natDivPow2 else ``AExpr.natModPow2
          return ⟨false, .nat, mkApp2 (mkConst cNm) (mkNatLit k) e1⟩
        | .int =>
          if isDiv then
            return ⟨false, .int, mkApp2 (mkConst ``AExpr.intEdivPow2) (mkNatLit k) e1⟩
          else
            return ⟨false, .nat, mkApp2 (mkConst ``AExpr.intEmodPow2) (mkNatLit k) e1⟩
        | .base _ | .any _ =>
          throwErrorAt stx[0] "agate: `/` and `%` operate on `Nat`/`Int` (add `.toNat` or `.toInt`)"
    -- Arithmetic `+`, `-`, `*`
    | "aAdd" | "aSub" | "aMul" =>
      let tag := aTag stx.getKind
      -- If one side is a bare numeral, infer its type from the other side!
      let (r1, r2) ←
        if let some n1 := isBareNum? stx[0] then
          let r2 ← elabA extMode sc stx[2] expTy?
          let r1 ← mkBareNumRes stx[0] n1 (some r2.ty)
          pure (r1, r2)
        else if let some n2 := isBareNum? stx[2] then
          let r1 ← elabA extMode sc stx[0] expTy?
          let r2 ← mkBareNumRes stx[2] n2 (some r1.ty)
          pure (r1, r2)
        else do
          let r1 ← elabA extMode sc stx[0] expTy?
          let r2 ← elabA extMode sc stx[2] expTy?
          pure (r1, r2)
      match r1.ty, r2.ty with
      | .nat, .nat =>
        let cNm := if tag == "aAdd" then ``AExpr.natAdd else if tag == "aSub" then ``AExpr.natSub
          else ``AExpr.natMul
        withPure2 extMode sc r1 r2 fun _ e1 e2 => return ⟨false, .nat, mkApp2 (mkConst cNm) e1 e2⟩
      | .int, .int | .int, .nat | .nat, .int =>
        let r1' ← coerceExprTo stx[0] tag .int r1
        let r2' ← coerceExprTo stx[2] tag .int r2
        let cNm := if tag == "aAdd" then ``AExpr.intAdd else if tag == "aSub" then ``AExpr.intSub
          else ``AExpr.intMul
        withPure2 extMode sc r1' r2' fun _ e1 e2 => return ⟨false, .int, mkApp2 (mkConst cNm) e1 e2⟩
      | .base _, .base _ =>
        withPure2 extMode sc r1 r2 fun _ e1 e2 => do
          let w1 ← expectBitsWidth stx[0] tag r1.ty
          let w2 ← expectBitsWidth stx[2] tag r2.ty
          unless ← isDefEq w1 w2 do
            throwErrorAt stx
              "agate: bitvector `{tag}` width mismatch `{w1}` vs `{w2}` (use `.toNat`)"
          let op := if tag == "aAdd" then mkApp (mkConst ``QBinop.add) w1
                    else if tag == "aSub" then mkApp (mkConst ``QBinop.sub) w1
                    else mkApp3 (mkConst ``QBinop.mul) w1 w1 w1
          return ⟨false, .base (mkQBits w1),
            mkAQBinop (mkQBits w1) (mkQBits w1) (mkQBits w1) op e1 e2⟩
      | _, _ =>
        throwErrorAt stx
        "agate: cannot mix `BitVec` and `Nat`/`Int` directly (add `.toNat` or `.toInt`)"
    -- Concatenation `++` (high ++ low, matching Quartz's `(quartz| hi ++ lo)` -> `QBinop.app lo
    -- hi`!)
    | "aAppend" =>
      let rHi ← elabA extMode sc stx[0] none
      let rLo ← elabA extMode sc stx[2] none
      withPure2 extMode sc rHi rLo fun _ eHi eLo => do
        let wHi ← expectBitsWidth stx[0] "`++` high operand" rHi.ty
        let wLo ← expectBitsWidth stx[2] "`++` low operand" rLo.ty
        -- Note: QBinop.app {n m} takes LOW first, HIGH second, returning .bits (n + m)!
        let sumW := mkApp2 (mkConst ``Nat.add) wLo wHi
        let op := mkApp2 (mkConst ``QBinop.app) wLo wHi
        return ⟨false, .base (mkQBits sumW),
          mkAQBinop (mkQBits wLo) (mkQBits wHi) (mkQBits sumW) op eLo eHi⟩
    -- Bitwise `&&&`, `|||`, `^^^`
    | "aBitAnd" | "aBitOr" | "aBitXor" =>
      let tag := aTag stx.getKind
      let qopNm := if tag == "aBitAnd" then ``QBinop.and else if tag == "aBitOr" then ``QBinop.or
        else ``QBinop.xor
      let (r1, r2) ←
        if let some n1 := isBareNum? stx[0] then
          let r2 ← elabA extMode sc stx[2] expTy?
          pure (← mkBareNumRes stx[0] n1 (some r2.ty), r2)
        else if let some n2 := isBareNum? stx[2] then
          let r1 ← elabA extMode sc stx[0] expTy?
          pure (r1, ← mkBareNumRes stx[2] n2 (some r1.ty))
        else pure (← elabA extMode sc stx[0] expTy?, ← elabA extMode sc stx[2] expTy?)
      withPure2 extMode sc r1 r2 fun _ e1 e2 => do
        let w1 ← expectBitsWidth stx[0] tag r1.ty
        let w2 ← expectBitsWidth stx[2] tag r2.ty
        unless ← isDefEq w1 w2 do
          throwErrorAt stx "agate: bitwise width mismatch `{w1}` vs `{w2}`"
        return ⟨false, .base (mkQBits w1),
          mkAQBinop (mkQBits w1) (mkQBits w1) (mkQBits w1) (mkApp (mkConst qopNm) w1) e1 e2⟩
    -- Boolean `&&`, `||`
    | "aBoolAnd" | "aBoolOr" =>
      let qopNm := if aTag stx.getKind == "aBoolAnd" then ``QBinop.and else ``QBinop.or
      let r1 ← elabA extMode sc stx[0] (some (.base qBoolE))
      let r2 ← elabA extMode sc stx[2] (some (.base qBoolE))
      withPure2 extMode sc r1 r2 fun _ e1 e2 => do
        expectBoolTy stx[0] "boolean op" r1.ty
        expectBoolTy stx[2] "boolean op" r2.ty
        return ⟨false, .base qBoolE,
          mkAQBinop qBoolE qBoolE qBoolE (mkApp (mkConst qopNm) (mkNatLit 1)) e1 e2⟩
    -- Comparisons
    | "aEq" | "aNe" | "aLt" | "aLe" | "aGt" | "aGe" | "aSlt" | "aSle" | "aSgt" | "aSge" =>
      let tag := aTag stx.getKind
      let (r1, r2) ←
        if let some n1 := isBareNum? stx[0] then
          let r2 ← elabA extMode sc stx[2] none
          pure (← mkBareNumRes stx[0] n1 (some r2.ty), r2)
        else if let some n2 := isBareNum? stx[2] then
          let r1 ← elabA extMode sc stx[0] none
          pure (r1, ← mkBareNumRes stx[2] n2 (some r1.ty))
        else pure (← elabA extMode sc stx[0] none, ← elabA extMode sc stx[2] none)
      match r1.ty, r2.ty with
      | .nat, .nat =>
        withPure2 extMode sc r1 r2 fun _ e1 e2 => do
          let resE := match tag with
            | "aEq" => mkApp2 (mkConst ``AExpr.natEq) e1 e2
            | "aNe" =>
              mkAQUnop qBoolE qBoolE (mkApp (mkConst ``QUnop.not) (mkNatLit 1)) (mkApp2 (mkConst
              ``AExpr.natEq) e1 e2)
            | "aLt" => mkApp2 (mkConst ``AExpr.natLt) e1 e2
            | "aLe" => mkApp2 (mkConst ``AExpr.natLe) e1 e2
            | "aGt" => mkApp2 (mkConst ``AExpr.natLt) e2 e1
            | "aGe" => mkApp2 (mkConst ``AExpr.natLe) e2 e1
            | _ => mkApp2 (mkConst ``AExpr.natLt) e1 e2
          return ⟨false, .base qBoolE, resE⟩
      | .int, .int | .int, .nat | .nat, .int =>
        let r1' ← coerceExprTo stx[0] tag .int r1
        let r2' ← coerceExprTo stx[2] tag .int r2
        withPure2 extMode sc r1' r2' fun _ e1 e2 => do
          let resE := match tag with
            | "aEq" => mkApp2 (mkConst ``AExpr.intEq) e1 e2
            | "aNe" =>
              mkAQUnop qBoolE qBoolE (mkApp (mkConst ``QUnop.not) (mkNatLit 1)) (mkApp2 (mkConst
              ``AExpr.intEq) e1 e2)
            | "aLt" | "aSlt" => mkApp2 (mkConst ``AExpr.intLt) e1 e2
            | "aLe" | "aSle" => mkApp2 (mkConst ``AExpr.intLe) e1 e2
            | "aGt" | "aSgt" => mkApp2 (mkConst ``AExpr.intLt) e2 e1
            | "aGe" | "aSge" => mkApp2 (mkConst ``AExpr.intLe) e2 e1
            | _ => mkApp2 (mkConst ``AExpr.intLt) e1 e2
          return ⟨false, .base qBoolE, resE⟩
      | .base _, .base _ =>
        withPure2 extMode sc r1 r2 fun _ e1 e2 => do
          let w1 ← expectBitsWidth stx[0] tag r1.ty
          let w2 ← expectBitsWidth stx[2] tag r2.ty
          unless ← isDefEq w1 w2 do
            throwErrorAt stx
              "agate: comparison width mismatch `{w1}` vs `{w2}` (use `.toNat`)"
          let resE := match tag with
            | "aEq"  =>
              mkAQBinop (mkQBits w1) (mkQBits w1) qBoolE (mkApp (mkConst ``QBinop.eqBits) w1) e1 e2
            | "aNe"  => mkAQUnop qBoolE qBoolE (mkApp (mkConst ``QUnop.not) (mkNatLit 1))
                          (mkAQBinop (mkQBits w1) (mkQBits w1) qBoolE (mkApp (mkConst
                            ``QBinop.eqBits) w1) e1 e2)
            | "aLt"  => mkAQBinop (mkQBits w1) (mkQBits w1) qBoolE (mkQCompare false .lt w1) e1 e2
            | "aLe"  => mkAQBinop (mkQBits w1) (mkQBits w1) qBoolE (mkQCompare false .le w1) e1 e2
            | "aGt"  => mkAQBinop (mkQBits w1) (mkQBits w1) qBoolE (mkQCompare false .gt w1) e1 e2
            | "aGe"  => mkAQBinop (mkQBits w1) (mkQBits w1) qBoolE (mkQCompare false .ge w1) e1 e2
            | "aSlt" => mkAQBinop (mkQBits w1) (mkQBits w1) qBoolE (mkQCompare true  .lt w1) e1 e2
            | "aSle" => mkAQBinop (mkQBits w1) (mkQBits w1) qBoolE (mkQCompare true  .le w1) e1 e2
            | "aSgt" => mkAQBinop (mkQBits w1) (mkQBits w1) qBoolE (mkQCompare true  .gt w1) e1 e2
            | _      => mkAQBinop (mkQBits w1) (mkQBits w1) qBoolE (mkQCompare true  .ge w1) e1 e2
          return ⟨false, .base qBoolE, resE⟩
      | _, _ => throwErrorAt stx "agate: cannot compare `BitVec` and `Nat`/`Int` directly"
    | k => throwErrorAt stx "agate: internal unexpected binary op syntax `{k}`"

end

/-! ### Top-Level `AFns` & `(agate| ...)` Elaborator -/

private partial def elabARetFn (sc : AScope) (stx : Syntax) (expAB? : Option (Expr × Expr)) :
    TermElabM (Expr × Expr × Expr) := do
  let stx := unwrapAChoice stx
  match aTag stx.getKind with
  | "aExternFn" =>
    let fnNm := stx[1].getId.eraseMacroScopes
    let aQTy ← resolveQType ⟨stx[3]⟩
    let bQTy ← resolveQType ⟨stx[5]⟩
    let sc' := { sc with fns := (fnNm, aQTy, bQTy) :: sc.fns }
    elabARetFn sc' stx[7] expAB?
  | "aUseExtern" =>
    let fnNm := stx[1].getId.eraseMacroScopes
    let (aQTy, bQTy) ← inferQFnsSig stx ⟨stx[3]⟩
    let sc' := { sc with fns := (fnNm, aQTy, bQTy) :: sc.fns }
    elabARetFn sc' stx[5] expAB?
  | "aRetFn" =>
    let fnNm := stx[1].getId.eraseMacroScopes.toString
    let argNm := stx[3].getId.eraseMacroScopes
    let argTyOpt := stx[4]
    let retTyOpt := stx[6]
    let aQTy ←
      if argTyOpt.isNone then
        match expAB? with
        | some (a, _) => pure a
        | none =>
          throwErrorAt stx[3]
          "agate: `fn` parameter needs type annotation or expected `AFns a b` type"
      else resolveQType ⟨argTyOpt[1]⟩
    let bExp? ←
      if retTyOpt.isNone then pure (expAB?.map fun p => TyDesc.base p.2)
      else pure (some (.base (← resolveQType ⟨retTyOpt[1]⟩)))
    let sc' := sc.pushVar argNm (.base aQTy)
    let rBody ← elabA true sc' stx[8] bExp?
    let bQTy ← expectBaseTy stx[8] "`fn` body return type" rBody.ty
    let res :=
      mkApp5 (mkConst ``AFns.retFn) aQTy bQTy (mkStrLit fnNm) (mkStrLit argNm.toString)
      rBody.toEExpr
    return (res, aQTy, bQTy)
  | _ => throwErrorAt stx "agate: expected `fn name (arg) := body` for `AFns`"

@[term_elab agateTerm]
public def elabAgateTerm : TermElab := fun stx expectedType? => do
  match stx with
  | `(agateTerm| (agate| $body:aterm )) =>
    let bodyU := unwrapAChoice body.raw
    let expTyW? ← expectedType?.mapM fun t => do whnf (← instantiateMVars t)
    -- Check if expected type is `AFns a b` or syntax starts with `fn`
    if let some expW := expTyW? then
      match_expr expW with
      | AFns a b =>
        let (e, _, _) ← elabARetFn {} bodyU (some (a, b))
        return e
      | AEExpr atE =>
        let atW ← whnf (← instantiateMVars atE)
        let td : TyDesc ← match_expr atW with
          | AType.base q => pure (.base q)
          | AType.nat => pure .nat
          | AType.int => pure .int
          | _ => pure (.any atW)
        let r ← elabA true {} bodyU (some td)
        let r ← coerceExprTo body "agate body" td r
        return r.toEExpr
      | AExpr atE =>
        let atW ← whnf (← instantiateMVars atE)
        let td : TyDesc ← match_expr atW with
          | AType.base q => pure (.base q)
          | AType.nat => pure .nat
          | AType.int => pure .int
          | _ => pure (.any atW)
        let r ← elabA false {} bodyU (some td)
        let r ← coerceExprTo body "agate expr" td r
        return r.expr
      | _ => pure ()
    let tag := aTag bodyU.getKind
    if tag == "aRetFn" then
      let (e, _, _) ← elabARetFn {} bodyU none
      return e
    let r ← elabA true {} bodyU none
    return r.toEExpr
  | _ => throwUnsupportedSyntax

/-! ## 4. Verified Compile-Time Commands (`agate_compile`, `agate_compile_fast`) -/

private def compileAndDefine (nm : Ident) (highTerm : Term) : CommandElabM Unit := do
  let baseName := nm.getId
  let highNm := mkIdent (Name.str baseName.getPrefix (baseName.getString! ++ "_high"))
  let flatNm := mkIdent (Name.str baseName.getPrefix (baseName.getString! ++ "_flat"))
  let soundNm := mkIdent (Name.str baseName.getPrefix (baseName.getString! ++ "_sound"))
  let wfNm := mkIdent (Name.str baseName.getPrefix (baseName.getString! ++ "_wf"))
  elabCommand (← `(command| def $highNm := $highTerm))
  let fullHighNm := (← getCurrNamespace) ++ highNm.getId
  let fullFlatNm := (← getCurrNamespace) ++ flatNm.getId
  let (aQTy, bQTy, flatVal) ← liftTermElabM do
    let info ← getConstInfo fullHighNm
    let tyW ← whnf info.type
    match_expr tyW with
    | AFns a b =>
      let compileCall :=
        mkApp4 (mkConst ``compileAgate) (mkConst ``defaultMaxWidth) a b (mkConst fullHighNm)
      let reduced ← reduce compileCall
      match_expr reduced with
      | Except.error _ _ errE =>
        let msgW ← reduce (mkApp (mkConst ``AgateErr.toMessage) errE)
        let msg := match msgW with | .lit (.strVal s) => s | _ => toString errE
        throwErrorAt highTerm "{msg}"
      | Except.ok _ _ flatE => return (a, b, flatE)
      | _ => throwErrorAt highTerm
        "agate_compile: `compileAgate` did not reduce to `.ok` (got `{reduced}`)"
    | _ => throwErrorAt highTerm "agate_compile: expected `AFns a b`, got `{tyW}`"
  let flatTy := mkApp2 (mkConst ``FlatQFns) aQTy bQTy
  liftCoreM <| addDecl <| .defnDecl {
    name := fullFlatNm
    levelParams := []
    type := flatTy
    value := flatVal
    hints := .abbrev
    safety := .safe
  }
  elabCommand (← `(command|
    def $nm {var fn} := ($flatNm).toPhoas (var := var) (fn := fn) []
  ))
  elabCommand (← `(command|
    theorem $soundNm (x) :
        ($nm (var := QType.interp) (fn := QType.interpFn)).interp x = ($highNm).interp [] x :=
      compileAgate_sound $highNm $flatNm rfl x
  ))
  elabCommand (← `(command|
    theorem $wfNm : QFns.Wf (fun var fn => $nm (var := var) (fn := fn)) :=
      compileAgate_wf $highNm $flatNm rfl
  ))

@[command_elab agateCompileCmd]
public def elabAgateCompile : CommandElab
  | `(agateCompileCmd| agate_compile $nm := $t) => compileAndDefine nm t
  | _ => throwUnsupportedSyntax

@[command_elab agateLowerCmd]
public def elabAgateLower : CommandElab
  | `(agateLowerCmd| agate_lower $nm := $t) => do
    let baseName := nm.getId
    let soundNm := mkIdent (Name.str baseName.getPrefix (baseName.getString! ++ "_sound"))
    let wfNm := mkIdent (Name.str baseName.getPrefix (baseName.getString! ++ "_wf"))
    let varId := mkIdent `var
    let fnId := mkIdent `fn
    elabCommand (← `(command|
      @[expose] public def $nm {$varId $fnId} := toQuartzQFns $t (var := $varId) (fn := $fnId)
    ))
    elabCommand (← `(command|
      set_option maxRecDepth 4096 in set_option maxHeartbeats 750000 in
      public theorem $soundNm (x) :
          ($nm ($varId := QType.interp) ($fnId := QType.interpFn)).interp x = ($t).interp [] x :=
        toQuartzQFns_sound $t rfl x
    ))
    elabCommand (← `(command|
      set_option maxRecDepth 4096 in
      public theorem $wfNm : QFns.Wf (fun $varId $fnId => $nm ($varId := $varId) ($fnId :=
        $fnId)) :=
        toQuartzQFns_wf $t rfl
    ))
    elabCommand (← `(command| #assert_std3 $soundNm))
    elabCommand (← `(command| #assert_std3 $wfNm))
  | _ => throwUnsupportedSyntax

@[command_elab agateLowerFastCmd]
public def elabAgateLowerFast : CommandElab
  | `(agateLowerFastCmd| agate_lower_fast $nm := $t) => do
    let baseName := nm.getId
    let soundNm := mkIdent (Name.str baseName.getPrefix (baseName.getString! ++ "_sound"))
    let wfNm := mkIdent (Name.str baseName.getPrefix (baseName.getString! ++ "_wf"))
    let varId := mkIdent `var
    let fnId := mkIdent `fn
    elabCommand (← `(command|
      @[expose] public def $nm (fastMem : Bool) {$varId $fnId} :=
        toQuartzQFns ($t fastMem) (var := $varId) (fn := $fnId)
    ))
    elabCommand (← `(command|
      set_option maxRecDepth 4096 in set_option maxHeartbeats 750000 in
      public theorem $soundNm (fastMem : Bool) (x) :
          ($nm fastMem ($varId := QType.interp) ($fnId := QType.interpFn)).interp x =
          ($t fastMem).interp [] x := by
        cases fastMem <;> exact toQuartzQFns_sound _ rfl x
    ))
    elabCommand (← `(command|
      set_option maxRecDepth 4096 in
      public theorem $wfNm (fastMem : Bool) :
          QFns.Wf (fun $varId $fnId => $nm fastMem ($varId := $varId) ($fnId := $fnId)) := by
        cases fastMem <;> exact toQuartzQFns_wf _ rfl
    ))
    elabCommand (← `(command| #assert_std3 $soundNm))
    elabCommand (← `(command| #assert_std3 $wfNm))
  | _ => throwUnsupportedSyntax

end

end LeanQbe.T.Examples.Quartz.Agate
