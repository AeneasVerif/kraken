/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Elab.QuartzTermSyntax
public meta import Lean
public meta import LeanQbe.T.Examples.Quartz.Syntax
public meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermSyntax

/-!
# Lean-like Surface Elaborator for Quartz (`(quartz| ...)`)

Elaborates `qterm` syntax (defined in `QuartzTermSyntax.lean`) into:
- First-order (`QExpr`, `QEExpr`, `QFns`),
- Higher-order (`QFnExpr`, `QFnEExpr`, `QFn`),
guided by expected type or local context, with:
- Tuple destructuring in `let` (`let (a, b) := e; body` and nested patterns with `_`).
- ANF auto-lifting of extended subterms (`{ ... }`, `{ s with ... }`, `arr[i := v]`, `let`,
  sum `match`) inside tuples, struct fields/updates, `if`, `match`, operators, and calls in
  extended (`QEExpr`/`QFnEExpr`) mode.
- Parametric-value and parametric-width bitvector literals (`$v#w`, `$(e)#w`, `1#w`, `0#(n+1)`).
- Combinator call ergonomics (`$f(a, b, 1)` auto-elaborating `QExpr`/`QEExpr` vs Lean arguments).
- OR-patterns (`| 0#3 | 1#3 => ...`) and don't-care bitmask patterns (`| b"10??" => ...`).
- First-class `QFns` surface syntax (`let fn f(x : T) : U := ...; fn top(arg) := ...`).
- Exact localized source-span diagnostics (`withRef` / `throwErrorAt`) on every subterm.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option genInjectivity false
set_option genSizeOf false

meta section

namespace LeanQbe.T.Examples.Quartz.Elab

open Lean Meta Elab Term

/-! ## 1. Flavor, Compact AST & TermElabM Helpers -/

private inductive QFlavor where
  | firstOrder (var fn : Expr)
  | higherOrder (var : Expr)

private inductive QMode where
  | expr
  | eexpr
  | fn
  | fns
  deriving BEq

private abbrev QRec := Bool → QFlavor → Syntax → Option Expr → TermElabM (Expr × Expr)

@[noinline] private def natTyE : Expr := Lean.mkConst ``Nat
@[noinline] private def qTypeE : Expr := Lean.mkConst ``QType
@[noinline] private def qBoolE : Expr := Lean.mkConst ``QType.bool
@[noinline] private def qUnitE : Expr := Lean.mkConst ``QType.unit
@[noinline] private def qHoleE : Expr := Lean.mkConst ``QPath.hole
@[noinline] private def qBitsE (w : Expr) : Expr := mkApp (Lean.mkConst ``QType.bits) w
@[noinline] private def qPairE (a b : Expr) : Expr := mkApp2 (Lean.mkConst ``QType.pair) a b
@[noinline] private def qEitherE (l r : Expr) : Expr := mkApp2 (Lean.mkConst ``QType.either) l r
@[noinline] private def qArrE (e n : Expr) : Expr := mkApp2 (Lean.mkConst ``QType.array) e n
@[noinline] private def mkBitVecLitExpr (wExpr vExpr : Expr) : Expr :=
  mkApp2 (Lean.mkConst ``BitVec.ofNat) wExpr vExpr

@[noinline] private def QFlavor.var : QFlavor → Expr
  | .firstOrder v _ => v
  | .higherOrder v => v

@[noinline] private def QFlavor.mkFO (fl : QFlavor) (nmFO nmHO : Name) (args : List Expr) : Expr :=
  match fl with
  | .firstOrder v f => args.foldl mkApp (mkApp2 (Lean.mkConst nmFO) v f)
  | .higherOrder v => args.foldl mkApp (mkApp (Lean.mkConst nmHO) v)

@[noinline] private def QFlavor.exprTy (fl : QFlavor) (t : Expr) : Expr :=
  fl.mkFO ``QExpr ``QFnExpr [t]
@[noinline] private def QFlavor.eexprTy (fl : QFlavor) (t : Expr) : Expr :=
  fl.mkFO ``QEExpr ``QFnEExpr [t]
@[noinline] private def QFlavor.fnTy (fl : QFlavor) (a b : Expr) : Expr :=
  match fl with
  | .firstOrder _ f => mkApp2 f a b
  | .higherOrder v => mkApp3 (Lean.mkConst ``QFn) v a b
@[noinline] private def QFlavor.mkConst (fl : QFlavor) (t c : Expr) : Expr :=
  fl.mkFO ``QExpr.const ``QFnExpr.const [t, c]
@[noinline] private def QFlavor.mkVar (fl : QFlavor) (t x : Expr) : Expr :=
  fl.mkFO ``QExpr.var ``QFnExpr.var [t, x]
@[noinline] private def QFlavor.mkGet (fl : QFlavor) (t p r idx : Expr) : Expr :=
  fl.mkFO ``QExpr.get ``QFnExpr.get [t, p, r, idx]
@[noinline] private def QFlavor.mkUnop (fl : QFlavor) (t1 t op e1 : Expr) : Expr :=
  fl.mkFO ``QExpr.unop ``QFnExpr.unop [t1, t, op, e1]
@[noinline] private def QFlavor.mkBinop (fl : QFlavor) (t1 t2 t op e1 e2 : Expr) : Expr :=
  fl.mkFO ``QExpr.binop ``QFnExpr.binop [t1, t2, t, op, e1, e2]
@[noinline] private def QFlavor.mkIteExpr (fl : QFlavor) (t c a b : Expr) : Expr :=
  fl.mkFO ``QExpr.ite ``QFnExpr.ite [t, c, a, b]
@[noinline] private def QFlavor.mkCall (fl : QFlavor) (a t f arg : Expr) : Expr :=
  fl.mkFO ``QExpr.call ``QFnExpr.call [a, t, f, arg]
@[noinline] private def QFlavor.mkTt (fl : QFlavor) : Expr :=
  fl.mkFO ``QExpr.tt ``QFnExpr.tt []
@[noinline] private def QFlavor.mkBTrue (fl : QFlavor) : Expr :=
  fl.mkFO ``QExpr.btrue ``QFnExpr.btrue []
@[noinline] private def QFlavor.mkBFalse (fl : QFlavor) : Expr :=
  fl.mkFO ``QExpr.bfalse ``QFnExpr.bfalse []
@[noinline] private def QFlavor.mkRet (fl : QFlavor) (t e : Expr) : Expr :=
  fl.mkFO ``QEExpr.ret ``QFnEExpr.ret [t, e]
@[noinline] private def QFlavor.mkLetE (fl : QFlavor) (hint tx t a body : Expr) : Expr :=
  fl.mkFO ``QEExpr.letE ``QFnEExpr.letE [hint, tx, t, a, body]
@[noinline] private def QFlavor.mkBind (fl : QFlavor) (hint tx t a body : Expr) : Expr :=
  fl.mkFO ``QEExpr.bind ``QFnEExpr.bind [hint, tx, t, a, body]
@[noinline] private def QFlavor.mkIteEExpr (fl : QFlavor) (t c a b : Expr) : Expr :=
  fl.mkFO ``QEExpr.ite ``QFnEExpr.ite [t, c, a, b]
@[noinline] private def QFlavor.mkCase (fl : QFlavor) (l r t scrut onL onR : Expr) : Expr :=
  fl.mkFO ``QEExpr.case ``QFnEExpr.case [l, r, t, scrut, onL, onR]
@[noinline] private def QFlavor.mkUpd (fl : QFlavor) (t p idx s v : Expr) : Expr :=
  fl.mkFO ``QEExpr.upd ``QFnEExpr.upd [t, p, idx, s, v]
@[noinline] private def QFlavor.isVarExpr (fl : QFlavor) (e : Expr) : Bool :=
  match fl with
  | .firstOrder _ _ => e.isAppOfArity ``QExpr.var 4
  | .higherOrder _ => e.isAppOfArity ``QFnExpr.var 3
@[noinline] private def QFlavor.finish (fl : QFlavor) (isExt : Bool) (e ty : Expr) :
    TermElabM (Expr × Expr) :=
  return (if isExt then fl.mkRet ty e else e, ty)

@[noinline] private def errAt {α : Type} (ref : Syntax) (msg : MessageData) : TermElabM α :=
  throwErrorAt ref msg

@[noinline] private def qElabNs : Name := `LeanQbe.T.Examples.Quartz.Elab

@[noinline] private def qKindTag (k : SyntaxNodeKind) : String :=
  match k with
  | .str p s => if p == qElabNs then s else ""
  | _ => ""

@[noinline] private def elabTermSynced (stx : Syntax) (ty : Expr) : TermElabM Expr :=
  withRef stx do
    let e ← elabTermEnsuringType stx ty
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e

@[noinline] private def elabNatTerm (stx : Syntax) : TermElabM Expr :=
  elabTermSynced stx natTyE

@[noinline] private def freshQTypeMVar (exp? : Option Expr) : TermElabM Expr :=
  exp?.getDM (mkFreshExprMVar (some qTypeE))

@[noinline] private def tryRunClean {α : Type} (act : TermElabM (Option α)) :
    TermElabM (Option α) := do
  let saved ← saveState
  let initMsgs ← Core.getMessageLog
  Core.setMessageLog {}
  try
    let res? ← act
    let newMsgs ← Core.getMessageLog
    if newMsgs.hasErrors || res?.isNone then
      restoreState saved
      return none
    Core.setMessageLog (initMsgs ++ newMsgs)
    return res?
  catch _ =>
    restoreState saved
    return none

@[noinline] private def withBoundQVar (fl : QFlavor) (nm : Name) (id? : Option Ident) (ty : Expr)
    (k : Expr → TermElabM (Expr × Expr)) : TermElabM (Expr × Expr) :=
  withLocalDeclD nm (mkApp fl.var ty) fun vFVar => do
    if let some id := id? then addTermInfo' id vFVar
    let (bE, bTy) ← k vFVar
    return (← mkLambdaFVars #[vFVar] bE, bTy)

@[noinline] private def mkArrayIdxPathPair (fl : QFlavor) (lenE idxWE idxE : Expr) : Expr × Expr :=
  let path := mkApp3 (Lean.mkConst ``QPath.array) lenE qHoleE idxWE
  let bitsW := qBitsE idxWE
  let idxPair := fl.mkBinop bitsW qUnitE (qPairE bitsW qUnitE)
    (mkApp2 (Lean.mkConst ``QBinop.mkPair) bitsW qUnitE) idxE fl.mkTt
  (path, idxPair)

@[noinline] private def unwrapRet? (res : Expr) : Option Expr :=
  if res.isAppOfArity ``QEExpr.ret 4 then some (res.getArg! 3)
  else if res.isAppOfArity ``QFnEExpr.ret 3 then some (res.getArg! 2)
  else none

/-! ## 2. Type & Struct Path Helpers with Exact Spans -/

private def qFieldElemTyExpr : Expr :=
  mkApp2 (Lean.mkConst ``Prod [Level.zero, Level.zero]) (Lean.mkConst ``String) qTypeE

private def mkQStructListExprQ : List (Expr × Expr) → Expr
  | [] => mkApp (Lean.mkConst ``List.nil [Level.zero]) qFieldElemTyExpr
  | (nmE, tyE) :: rest =>
    let pairE := mkApp4 (Lean.mkConst ``Prod.mk [Level.zero, Level.zero])
      (Lean.mkConst ``String) qTypeE nmE tyE
    mkApp3 (Lean.mkConst ``List.cons [Level.zero]) qFieldElemTyExpr pairE (mkQStructListExprQ rest)

private partial def unpackQStructListAt (ref : Syntax) (e : Expr) :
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
        | throwErrorAt ref "quartz: expected string literal struct field name, got `{nmE}`"
      return (nm, nmE, tyE) :: (← unpackQStructListAt ref tl)
    | _ => throwErrorAt ref "quartz: expected `(String × QType)` struct field entry, got `{hd}`"
  | _ => throwErrorAt ref "quartz: expected concrete `QStruct` field list, got `{e}`"

private partial def buildStructPathAt (ref : Syntax) (structTy : Expr)
    (fieldNames : List String) : MetaM (Expr × Expr) := do
  let oldExp := (← getEnv).isExporting
  if oldExp then modifyEnv (·.setExporting false)
  try
    match fieldNames with
    | [] => return (qHoleE, structTy)
    | fname :: rest =>
      let tyW ← whnf (← instantiateMVars structTy)
      match_expr tyW with
      | QType.struct snExpr fieldsExpr =>
        let fields ← unpackQStructListAt ref fieldsExpr
        let rec splitFields (pfx : List (Expr × Expr)) :
            List (String × Expr × Expr) →
            MetaM (List (Expr × Expr) × Expr × Expr × List (Expr × Expr))
          | [] =>
            let avail := ", ".intercalate (fields.map fun (n, _, _) => n)
            let snStr := match snExpr with | .lit (.strVal s) => s | _ => toString snExpr
            throwErrorAt ref "quartz: struct `{snStr}` has no field `{fname}` (available: {avail})"
          | (nm, nmE, fTy) :: tail =>
            if nm == fname then return (pfx.reverse, nmE, fTy, tail.map fun (_, n, t) => (n, t))
            else splitFields ((nmE, fTy) :: pfx) tail
        let (pfxList, nmE, fieldTy, sfxList) ← splitFields [] fields
        let (innerPath, leafTy) ← buildStructPathAt ref fieldTy rest
        let pathExpr := mkApp5 (Lean.mkConst ``QPath.struct)
          snExpr (mkQStructListExprQ pfxList) nmE innerPath (mkQStructListExprQ sfxList)
        return (pathExpr, leafTy)
      | _ =>
        throwErrorAt ref "quartz: cannot access field `{fname}` on non-struct Quartz type `{tyW}`"
  finally
    if oldExp then modifyEnv (·.setExporting true)

@[noinline] private def ensureQTypeEq (ref : Syntax) (ctx : String) (expected actual : Expr) :
    TermElabM Unit := do
  unless ← isDefEq expected actual do
    let exp ← instantiateMVars expected
    let act ← instantiateMVars actual
    throwErrorAt ref "quartz: {ctx}: expected `{exp}`, got `{act}`"

@[noinline] private def checkExpQTy (ref : Syntax) (ctx : String)
    (expectedQTy? : Option Expr) (actual : Expr) : TermElabM Unit := do
  if let some exp := expectedQTy? then ensureQTypeEq ref ctx exp actual

@[noinline] private def expectBitsType (ref : Syntax) (ctx : String) (ty : Expr) :
    TermElabM Expr := do
  let tyW ← whnf (← instantiateMVars ty)
  match_expr tyW with
  | QType.bits n => return n
  | _ =>
    if tyW.isMVar then
      let n ← mkFreshExprMVar (some natTyE)
      let _ ← isDefEq tyW (qBitsE n)
      return n
    throwErrorAt ref "quartz: {ctx} expects bitvector type `QType.bits _`, got `{tyW}`"

@[noinline] private def expectBoolType (ref : Syntax) (ctx : String) (ty : Expr) : TermElabM Unit :=
  ensureQTypeEq ref ctx qBoolE ty

private def evalStaticNat? (e : Expr) : MetaM (Option Nat) := do
  let e ← whnf (← instantiateMVars e)
  match_expr e with
  | OfNat.ofNat _ n _ => return n.rawNatLit?
  | _ => return e.rawNatLit?

private def arrayIdxWidthMeta (n : Nat) : Nat :=
  if n ≤ 1 then 1 else Nat.log2 (n - 1) + 1

private def findEnvName? (env : Environment) (nm : Name) : Option Name :=
  if env.contains nm then some nm
  else
    let priv := mkPrivateName env nm
    if env.contains priv then some priv else none

private def tryResolveStructQType (e : Expr) : TermElabM (Option Expr) := do
  if let .const typeName _ := e.getAppFn then
    if let some qtypeNm := findEnvName? (← getEnv) (Name.str typeName "qtype") then
      let res := mkAppN (Lean.mkConst qtypeNm) e.getAppArgs
      if ← isDefEq (← inferType res) qTypeE then return some res
  return none

private def resolveQType (stx : Term) : TermElabM Expr :=
  withRef stx do
    if let some e ← tryRunClean do
      let e ← elabTermSynced stx qTypeE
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
    elabTermSynced stx qTypeE

private def checkSameLineMissingSemi (valStx semiOpt bodyStx : Syntax) : TermElabM Unit := do
  if semiOpt.isNone then
    let fm ← getFileMap
    if let (some endPos, some startPos) := (valStx.getTailPos?, bodyStx.getPos?) then
      if (fm.toPosition endPos).line == (fm.toPosition startPos).line then
        throwErrorAt bodyStx "quartz: expected `;` or newline after `let` binding value"

private def unwrapQChoice (stx : Syntax) : Syntax :=
  if stx.isOfKind choiceKind then
    let args := stx.getArgs.toList
    (args.find? (fun a => qKindTag a.getKind == "qIndex")).getD <|
      (args.find? (fun a => qKindTag a.getKind == "qCallArgQTerm")).getD <|
        (args.find? (fun a => qKindTag a.getKind != "qIndexNum")).getD stx[0]
  else stx

private def extractSpliceTerm? (stx : Syntax) : Option (Bool × Syntax) :=
  let stx := unwrapQChoice stx
  if stx.isAntiquot then
    let inner := stx.getAntiquotTerm
    some (inner.isIdent, inner)
  else match qKindTag stx.getKind with
    | "qSpliceIdent" | "qPatSpliceIdent" => some (true, stx[1])
    | "qSpliceTerm" | "qPatSpliceTerm" => some (false, stx[2])
    | _ => none

private partial def hasSpliceSubterm (stx : Syntax) : Bool :=
  let stx := unwrapQChoice stx
  if (extractSpliceTerm? stx).isSome then true
  else match qKindTag stx.getKind with
    | "qBvLit" | "qBvLitSplice" | "qConst" => false
    | _ => stx.getArgs.toList.any hasSpliceSubterm

private def isSumPatKind (k : SyntaxNodeKind) : Bool :=
  match qKindTag k with
  | "qPatInl" | "qPatDotInl" | "qPatLeft" | "qPatInr" | "qPatDotInr" | "qPatRight" => true
  | _ => false

private def isInlPatKind (k : SyntaxNodeKind) : Bool :=
  match qKindTag k with
  | "qPatInl" | "qPatDotInl" | "qPatLeft" => true
  | _ => false

private def mkBinopMeta (k : SyntaxNodeKind) : Option (String × Name × Bool × Option QCompare) :=
  match qKindTag k with
  | "qAdd" => some ("+", ``QBinop.add, false, none)
  | "qSub" => some ("-", ``QBinop.sub, false, none)
  | "qBitAnd" => some ("&&&", ``QBinop.and, false, none)
  | "qBitXor" => some ("^^^", ``QBinop.xor, false, none)
  | "qBitOr" => some ("|||", ``QBinop.or, false, none)
  | "qShl" => some ("<<<", ``QBinop.slu, false, none)
  | "qShr" => some (">>>", ``QBinop.sru, false, none)
  | "qSrs" => some (".>>>", ``QBinop.srs, false, none)
  | "qEq" => some ("==", ``QBinop.eqBits, false, none)
  | "qLt" => some ("<", ``QBinop.compare, false, some .lt)
  | "qLe" => some ("<=", ``QBinop.compare, false, some .le)
  | "qGt" => some (">", ``QBinop.compare, false, some .gt)
  | "qGe" => some (">=", ``QBinop.compare, false, some .ge)
  | "qSlt" => some (".<", ``QBinop.compare, true, some .lt)
  | "qSle" => some (".<=", ``QBinop.compare, true, some .le)
  | "qSgt" => some (".>", ``QBinop.compare, true, some .gt)
  | "qSge" => some (".>=", ``QBinop.compare, true, some .ge)
  | _ => none

private partial def hasExtendedSubterm (stx : Syntax) : Bool :=
  let stx := unwrapQChoice stx
  if (extractSpliceTerm? stx).isSome then false
  else
    let k := stx.getKind
    if (mkBinopMeta k).isSome then
      hasExtendedSubterm stx[0] || hasExtendedSubterm stx[2]
    else
      match qKindTag k with
      | "qLet" | "qLetPat" | "qStructUpd" | "qStructLit"
      | "qArrayUpd" | "qArrayUpdNum" | "qArrayLit" => true
      | "qParen" => hasExtendedSubterm stx[1]
      | "qTuple" => hasExtendedSubterm stx[1] || stx[3].getSepArgs.toList.any hasExtendedSubterm
      | "qIte" =>
        hasExtendedSubterm stx[1] || hasExtendedSubterm stx[3] || hasExtendedSubterm stx[5]
      | "qMatch" =>
        hasExtendedSubterm stx[1] ||
        stx[3].getArgs.toList.any fun arm =>
          arm[1].getSepArgs.toList.any (fun p => isSumPatKind p.getKind) ||
          hasExtendedSubterm arm[3]
      | "qNeg" | "qBitNot" | "qBoolNot" | "qInl" | "qInr" => hasExtendedSubterm stx[1]
      | "qZext" | "qSext" => hasExtendedSubterm stx[4]
      | "qSliceFn" => hasExtendedSubterm stx[2]
      | "qMulFn" => hasExtendedSubterm stx[4] || hasExtendedSubterm stx[6]
      | "qMul" | "qAppend" | "qNe" | "qBoolAnd" | "qBoolOr" =>
        hasExtendedSubterm stx[0] || hasExtendedSubterm stx[2]
      | "qProjNum" | "qProjSci" | "qProjField" | "qSliceRange" | "qIndexNum" =>
        hasExtendedSubterm stx[0]
      | "qIndex" => hasExtendedSubterm stx[0] || hasExtendedSubterm stx[2]
      | "qCallExpr" =>
        stx[2].getSepArgs.toList.any fun a =>
          let a := unwrapQChoice a
          qKindTag a.getKind == "qCallArgQTerm" && hasExtendedSubterm a[0]
      | _ => false

private def findLocalVarDecl? (nameStr : String) : TermElabM (Option LocalDecl) := do
  let decls := (← getLCtx).decls.toList
  return decls.foldl (init := none) fun found decl? =>
    match decl? with
    | some ldecl =>
      if !ldecl.isImplementationDetail && ldecl.userName.eraseMacroScopes.toString == nameStr then
        some ldecl
      else found
    | none => found

private def matchVarApp? (varExpr ty : Expr) : MetaM (Option Expr) := do
  match ← instantiateMVars ty with
  | .app fn arg => if ← isDefEq fn varExpr then return some arg else return none
  | _ => return none

private def findEnumConst? (id : Ident) : TermElabM (Option (Expr × Expr)) := do
  let env ← getEnv
  let cs : List Name ← match id.raw with
    | .ident _ _ n pre =>
      let pre := pre.filterMap fun | .decl nm [] => some nm | _ => none
      if !pre.isEmpty then pure pre
      else
        let rs := Lean.ResolveName.resolveGlobalName env (← getOptions) (← getCurrNamespace)
          (← getOpenDecls) n
        pure (rs.filterMap fun (nm, fl) => if fl.isEmpty then some nm else none)
    | _ => pure []
  let [ctorName] := cs | return none
  let .str typeName _ := ctorName | return none
  let (some qt, some tq) :=
    (findEnvName? env (Name.str typeName "qtype"), findEnvName? env (Name.str typeName "toQ"))
    | return none
  return some (Lean.mkConst qt, mkApp (Lean.mkConst tq) (Lean.mkConst ctorName))

private def detectFlavorFromLCtx : TermElabM QFlavor := do
  let varSort := Expr.forallE `t qTypeE (.sort 1) .default
  let fnSort := Expr.forallE `a qTypeE (Expr.forallE `b qTypeE (.sort 1) .default) .default
  let rec go : List (Option LocalDecl) → Option Expr → Option Expr → TermElabM QFlavor
    | [], some v, some f => return .firstOrder v f
    | [], some v, none => return .higherOrder v
    | [], none, _ => return .higherOrder (← mkFreshExprMVar (some varSort))
    | none :: rest, vc, fc => go rest vc fc
    | some ldecl :: rest, vc, fc => do
      if ldecl.isImplementationDetail then return ← go rest vc fc
      let tyW ← whnf (← instantiateMVars ldecl.type)
      match_expr tyW with
      | QExpr v f _ => return .firstOrder v f
      | QEExpr v f _ => return .firstOrder v f
      | QFns v f _ _ => return .firstOrder v f
      | QFnExpr v _ => go rest (some v) fc
      | QFnEExpr v _ => go rest (some v) fc
      | QFn v _ _ => go rest (some v) fc
      | _ =>
        if tyW.isForall then
          if ← isDefEq tyW varSort then go rest (some (Expr.fvar ldecl.fvarId)) fc
          else if ← isDefEq tyW fnSort then go rest vc (some (Expr.fvar ldecl.fvarId))
          else go rest vc fc
        else if let .app v arg := tyW then
          let argTy ← try inferType arg catch _ => pure (Lean.mkConst ``Unit)
          if argTy.isConstOf ``QType then go rest (some v) fc
          else go rest vc fc
        else go rest vc fc
  go (← getLCtx).decls.toList none none

private def ensureFirstOrderFlavor (fl : QFlavor) : TermElabM (Expr × Expr) := do
  match fl with
  | .firstOrder v f => return (v, f)
  | .higherOrder v =>
    let fnSort := Expr.forallE `a qTypeE (Expr.forallE `b qTypeE (.sort 1) .default) .default
    return (v, ← mkFreshExprMVar (some fnSort))

private def detectTarget (bodyStx : Syntax) (expectedType? : Option Expr) :
    TermElabM (QFlavor × QMode × Option Expr × Option (Expr × Expr)) := do
  if let some exp := expectedType? then
    let expW ← whnf (← instantiateMVars exp)
    match_expr expW with
    | QExpr v f t => return (.firstOrder v f, .expr, some t, none)
    | QEExpr v f t => return (.firstOrder v f, .eexpr, some t, none)
    | QFnExpr v t => return (.higherOrder v, .expr, some t, none)
    | QFnEExpr v t => return (.higherOrder v, .eexpr, some t, none)
    | QFn v a b => return (.higherOrder v, .fn, none, some (a, b))
    | QFns v f a b => return (.firstOrder v f, .fns, none, some (a, b))
    | _ => pure ()
  let fl ← detectFlavorFromLCtx
  match qKindTag (unwrapQChoice bodyStx).getKind with
  | "qUseFn" | "qLetFn" | "qRetFn" | "qRetFnDyn" =>
    let (v, f) ← ensureFirstOrderFlavor fl
    return (.firstOrder v f, .fns, none, none)
  | "qFun" | "qFunTyped" =>
    return (.higherOrder fl.var, .fn, none, none)
  | _ => return (fl, if hasExtendedSubterm bodyStx then .eexpr else .expr, none, none)

private def isQuartzExprType? (ty : Expr) : MetaM (Option (Bool × Expr)) := do
  let tyW ← whnf (← instantiateMVars ty)
  match_expr tyW with
  | QExpr _ _ t => return some (false, t)
  | QFnExpr _ t => return some (false, t)
  | QEExpr _ _ t => return some (true, t)
  | QFnEExpr _ t => return some (true, t)
  | _ => return none

private def matchFlavorExprType? (fl : QFlavor) (ty : Expr) : MetaM (Option (Bool × Expr)) := do
  let tyW ← whnf (← instantiateMVars ty)
  match fl with
  | .firstOrder flV flF =>
    match_expr tyW with
    | QExpr v f t =>
      if (← isDefEq v flV) && (← isDefEq f flF) then return some (false, t) else return none
    | QEExpr v f t =>
      if (← isDefEq v flV) && (← isDefEq f flF) then return some (true, t) else return none
    | _ => return none
  | .higherOrder flV =>
    match_expr tyW with
    | QFnExpr v t => if ← isDefEq v flV then return some (false, t) else return none
    | QFnEExpr v t => if ← isDefEq v flV then return some (true, t) else return none
    | _ => return none

private def isQuartzFnType (fl : QFlavor) (ty : Expr) : MetaM Bool := do
  let ty ← instantiateMVars ty
  match fl with
  | .firstOrder _ flF =>
    match ty with
    | .app (.app fHead _) _ => withTransparency .instances (isDefEq fHead flF)
    | _ => return false
  | .higherOrder flV =>
    let tyW ← whnf ty
    match_expr tyW with
    | QFn v _ _ => isDefEq v flV
    | _ => return false

/-! ## 3. Bitvector Width/Value, Bitmask Pattern & Splice Helpers -/

private def tryElabSpliceAs (tStx : Syntax) (expLeanTy : Expr) : TermElabM (Option Expr) :=
  tryRunClean do
    let e ← elabTermSynced tStx expLeanTy
    return if e.hasSorry then none else some e

private def tryElabBitVecConst? (tStx : Syntax) : TermElabM (Option (Expr × Expr)) :=
  tryRunClean do
    let bvE ← elabTerm tStx none
    synthesizeSyntheticMVarsNoPostponing
    let bvE ← instantiateMVars bvE
    if bvE.hasSorry then return none
    let bvTy ← whnf (← instantiateMVars (← inferType bvE))
    match_expr bvTy with
    | BitVec w => return some (bvE, qBitsE w)
    | _ => return none

private def elabQBvWidth (wStx : Syntax) : TermElabM Expr :=
  withRef wStx do
    match qKindTag wStx.getKind with
    | "qBvWidthNum" =>
      let nLit : TSyntax `num := ⟨wStx[0]⟩
      return mkNatLit nLit.getNat
    | "qBvWidthIdent" => elabNatTerm wStx[0]
    | "qBvWidthParen" => elabNatTerm wStx[1]
    | _ => errAt wStx m!"quartz: invalid bitvector width `{wStx}`"

private def elabQBvSpliceValue (vStx : Syntax) (wE : Expr) : TermElabM Expr := do
  if let some nE ← tryElabSpliceAs vStx natTyE then return mkBitVecLitExpr wE nE
  if let some bvE ← tryElabSpliceAs vStx (mkApp (Lean.mkConst ``BitVec) wE) then return bvE
  return mkBitVecLitExpr wE (← elabNatTerm vStx)

private def parseBitMaskStr (ref : Syntax) (s : String) : TermElabM (Nat × Nat × Nat) := do
  let rec go (w m v : Nat) : List Char → Except Char (Nat × Nat × Nat)
    | [] => .ok (w, m, v)
    | '_' :: rest => go w m v rest
    | '0' :: rest => go (w + 1) (m * 2 + 1) (v * 2) rest
    | '1' :: rest => go (w + 1) (m * 2 + 1) (v * 2 + 1) rest
    | '?' :: rest | 'x' :: rest | 'X' :: rest => go (w + 1) (m * 2) (v * 2) rest
    | c :: _ => .error c
  match go 0 0 0 s.toList with
  | .error c =>
    errAt ref
      m!"quartz: invalid character '{c}' in bitmask pattern (expected '0', '1', '?', 'x', or '_')"
  | .ok (0, _, _) => errAt ref "quartz: bitmask pattern must contain at least one bit"
  | .ok res => return res

private def mkPairPath (ref : Syntax) (idx : Nat) (pairTy : Expr) : TermElabM (Expr × Expr) := do
  let mkProj (a b : Expr) : TermElabM (Expr × Expr) := do
    if idx == 1 then return (mkApp2 (Lean.mkConst ``QPath.pairL) qHoleE b, a)
    else if idx == 2 then return (mkApp2 (Lean.mkConst ``QPath.pairR) a qHoleE, b)
    else throwErrorAt ref "quartz: pair projection must be `.1` or `.2`, got `.{idx}`"
  let tyW ← whnf (← instantiateMVars pairTy)
  match_expr tyW with
  | QType.pair a b => mkProj a b
  | _ =>
    if tyW.isMVar then
      let a ← mkFreshExprMVar (some qTypeE)
      let b ← mkFreshExprMVar (some qTypeE)
      let _ ← isDefEq tyW (qPairE a b)
      return ← mkProj a b
    throwErrorAt ref "quartz: cannot project `.{idx}` from non-pair Quartz type `{tyW}`"

private def projectStructChain (fl : QFlavor) (ref : Syntax) (base baseTy : Expr) :
    List String → TermElabM (Expr × Expr)
  | [] => return (base, baseTy)
  | fname :: rest => do
    let (path, leafTy) ← buildStructPathAt ref baseTy [fname]
    projectStructChain fl ref (fl.mkGet leafTy path base fl.mkTt) leafTy rest

private partial def needsExpectedQTy (stx : Syntax) : Bool :=
  let stx := unwrapQChoice stx
  if (extractSpliceTerm? stx).isSome then true
  else
    match qKindTag stx.getKind with
    | "qConst" | "qDefault" | "qStructLit" | "qInl" | "qInr" | "qMul" => true
    | "qParen" => needsExpectedQTy stx[1]
    | _ => false

private def mkCompareExpr (signed : Bool) (cmp : QCompare) (w : Expr) : Expr :=
  let sE := Lean.mkConst (if signed then ``Bool.true else ``Bool.false)
  let cE := Lean.mkConst <| match cmp with
    | .lt => ``QCompare.lt | .le => ``QCompare.le | .gt => ``QCompare.gt | .ge => ``QCompare.ge
  mkApp3 (Lean.mkConst ``QBinop.compare) sE cE w

private def elabPatternCond (fl : QFlavor) (pat : Syntax) (scrutE scrutW : Expr) :
    TermElabM (Option Expr) := do
  let bitsW := qBitsE scrutW
  let mkEq (valE : Expr) : Expr :=
    fl.mkBinop bitsW bitsW qBoolE (mkApp (Lean.mkConst ``QBinop.eqBits) scrutW)
      scrutE (fl.mkConst bitsW valE)
  match qKindTag pat.getKind with
  | "qPatWild" => return none
  | "qPatTrue" =>
    ensureQTypeEq pat "pattern `true`" qBoolE bitsW
    return some (mkEq (mkBitVecLitExpr (mkNatLit 1) (mkNatLit 1)))
  | "qPatFalse" =>
    ensureQTypeEq pat "pattern `false`" qBoolE bitsW
    return some (mkEq (mkBitVecLitExpr (mkNatLit 1) (mkNatLit 0)))
  | "qPatBv" =>
    let vLit : TSyntax `num := ⟨pat[0]⟩
    let wE ← elabQBvWidth pat[2]
    ensureQTypeEq pat "bitvector pattern width mismatch" bitsW (qBitsE wE)
    return some (mkEq (mkBitVecLitExpr wE (mkNatLit vLit.getNat)))
  | "qPatBvSplice" =>
    let some (_, vStx) := extractSpliceTerm? pat[0]
      | errAt pat[0] "quartz: expected `$v` or `$(e)` before `#` in bitvector pattern"
    let wE ← elabQBvWidth pat[2]
    ensureQTypeEq pat "bitvector pattern width mismatch" bitsW (qBitsE wE)
    return some (mkEq (← elabQBvSpliceValue vStx wE))
  | "qPatMask" =>
    let sLit : TSyntax `str := ⟨pat[1]⟩
    let (w, mask, val) ← parseBitMaskStr pat sLit.getString
    let wE := mkNatLit w
    ensureQTypeEq pat "bitmask pattern width mismatch" bitsW (qBitsE wE)
    if mask == (1 <<< w) - 1 then return some (mkEq (mkBitVecLitExpr wE (mkNatLit val)))
    else if mask == 0 then return some fl.mkBTrue
    else
      let masked := fl.mkBinop bitsW bitsW bitsW (mkApp (Lean.mkConst ``QBinop.and) scrutW)
        scrutE (fl.mkConst bitsW (mkBitVecLitExpr wE (mkNatLit mask)))
      return some (fl.mkBinop bitsW bitsW qBoolE (mkApp (Lean.mkConst ``QBinop.eqBits) scrutW)
        masked (fl.mkConst bitsW (mkBitVecLitExpr wE (mkNatLit val))))
  | "qPatEnum" =>
    let id : Ident := ⟨pat[0]⟩
    let some (eQTy, eVal) ← findEnumConst? id
      | errAt id m!"quartz: unknown enum pattern `{id.getId}`"
    ensureQTypeEq id "enum pattern width mismatch" bitsW eQTy
    return some (mkEq eVal)
  | _ => errAt pat "quartz: invalid bitvector match pattern"

private def unwrapQCallArgAsQTerm (argStx : Syntax) : TermElabM Syntax := do
  let argStx := unwrapQChoice argStx
  if (extractSpliceTerm? argStx).isSome then return argStx
  match qKindTag argStx.getKind with
  | "qCallArgQTerm" => return argStx[0]
  | "qCallArgNat" =>
    let nLit : TSyntax `num := ⟨argStx[0]⟩
    errAt argStx
      m!"quartz: bare Nat literal `{nLit.getNat}` is only valid for a spliced combinator"
  | _ => return argStx

private def elabCallArgAsLeanTerm (argStx : Syntax) (domTy : Expr) : TermElabM Expr := do
  let argStx := unwrapQChoice argStx
  withRef argStx do
    if let some (_, inner) := extractSpliceTerm? argStx then return ← elabTermSynced inner domTy
    match qKindTag argStx.getKind with
    | "qCallArgNat" => elabTermSynced argStx[0] domTy
    | "qCallArgQTerm" =>
      let q := unwrapQChoice argStx[0]
      if let some (_, inner) := extractSpliceTerm? q then return ← elabTermSynced inner domTy
      match qKindTag q.getKind with
      | "qIdent" => elabTermSynced q[0] domTy
      | "qTrue" => elabTermSynced (mkIdent ``Bool.true) domTy
      | "qFalse" => elabTermSynced (mkIdent ``Bool.false) domTy
      | "qBvLit" =>
        let vLit : TSyntax `num := ⟨q[0]⟩
        let wE ← elabQBvWidth q[2]
        let bvE := mkBitVecLitExpr wE (mkNatLit vLit.getNat)
        unless ← isDefEq (mkApp (Lean.mkConst ``BitVec) wE) domTy do
          errAt q
            m!"quartz: combinator arg type mismatch: expected `{domTy}`, got `BitVec {wE}`"
        return bvE
      | "qBvLitSplice" =>
        let some (_, vStx) := extractSpliceTerm? q[0]
          | errAt q[0] "quartz: expected `$v` or `$(e)` before `#` in bitvector literal"
        let wE ← elabQBvWidth q[2]
        let bvE ← elabQBvSpliceValue vStx wE
        unless ← isDefEq (mkApp (Lean.mkConst ``BitVec) wE) domTy do
          errAt q
            m!"quartz: combinator arg type mismatch: expected `{domTy}`, got `BitVec {wE}`"
        return bvE
      | _ =>
        errAt q
          m!"quartz: expected Lean term of type `{domTy}` (use `$(...)` for compound terms)"
    | _ => errAt argStx m!"quartz: invalid combinator argument `{argStx}`"

/-! ## 4. Non-Mutual Core `TermElabM` Recursive Elaborator (`elabQ`, `elabQFn`, `elabQFns`) -/

private def withLiftedQExpr (go : QRec) (fl : QFlavor) (stx : Syntax)
    (expectedQTy? : Option Expr) (hint : String)
    (k : Expr → Expr → TermElabM (Expr × Expr)) : TermElabM (Expr × Expr) := do
  let stx := unwrapQChoice stx
  let liftBind (extE extTy : Expr) : TermElabM (Expr × Expr) := do
    let (bodyLam, bodyTy) ← withBoundQVar fl (Name.mkSimple hint) none extTy fun vFVar =>
      k (fl.mkVar extTy vFVar) extTy
    return (fl.mkBind (mkStrLit hint) extTy bodyTy extE bodyLam, bodyTy)
  if hasExtendedSubterm stx then
    let (extE, extTy) ← go true fl stx expectedQTy?
    return ← liftBind extE extTy
  if let some (_, tStx) := extractSpliceTerm? stx then
    let expTy1 ← freshQTypeMVar expectedQTy?
    if let some e ← tryElabSpliceAs tStx (fl.exprTy expTy1) then
      return ← k e (← instantiateMVars expTy1)
    let expTy2 ← freshQTypeMVar expectedQTy?
    if let some extE ← tryElabSpliceAs tStx (fl.eexprTy expTy2) then
      return ← liftBind extE (← instantiateMVars expTy2)
  let (e, ty) ← go false fl stx expectedQTy?
  k e ty

private def withSubQExpr (go : QRec) (fl : QFlavor) (isExt : Bool) (stx : Syntax)
    (expectedQTy? : Option Expr) (hint : String)
    (k : Expr → Expr → TermElabM (Expr × Expr)) : TermElabM (Expr × Expr) :=
  if isExt then withLiftedQExpr go fl stx expectedQTy? hint k
  else do
    let (e, ty) ← go false fl stx expectedQTy?
    k e ty

private partial def instImplicitBinders (f ty : Expr) : TermElabM (Expr × Expr) := do
  let ty ← whnf (← instantiateMVars ty)
  if ty.isForall && !ty.binderInfo.isExplicit then
    let dom := ty.bindingDomain!
    let arg ←
      if ty.binderInfo.isInstImplicit then
        match ← trySynthInstance dom with
        | .some inst => pure inst
        | _ => mkFreshExprMVar (some dom) .synthetic
      else mkFreshExprMVar (some dom)
    instImplicitBinders (mkApp f arg) (ty.bindingBody!.instantiate1 arg)
  else return (f, ty)

private partial def elabCombinatorArgs (go : QRec) (fl : QFlavor) (isExt : Bool)
    (callRef fRef : Syntax) (curFn curTy : Expr) (args : List Syntax)
    (expectedQTy? : Option Expr) : TermElabM (Expr × Expr) := do
  let (f, ty) ← instImplicitBinders curFn curTy
  match args with
  | [] =>
    synthesizeSyntheticMVarsNoPostponing
    let fInst ← instantiateMVars f
    let finalTy ← instantiateMVars (← inferType fInst)
    let some (resIsExt, resQTy) ← matchFlavorExprType? fl finalTy
      | throwErrorAt callRef
          "quartz: combinator `{fRef}` returned `{finalTy}`, expected a Quartz expression"
    if resIsExt && !isExt then
      throwErrorAt callRef
        "quartz: combinator `{fRef}` returns extended `QEExpr`/`QFnEExpr` in pure position"
    checkExpQTy callRef "combinator call result type mismatch" expectedQTy? resQTy
    let resQTy ← instantiateMVars resQTy
    if isExt && !resIsExt then return (fl.mkRet resQTy fInst, resQTy)
    else return (fInst, resQTy)
  | argStx :: rest =>
    unless ty.isForall do
      throwErrorAt argStx "quartz: too many arguments supplied to combinator `{fRef}`"
    let dom := ty.bindingDomain!
    let body := ty.bindingBody!
    let stepNext (valE : Expr) : TermElabM (Expr × Expr) := do
      let nextTy ← instantiateMVars (body.instantiate1 valE)
      elabCombinatorArgs go fl isExt callRef fRef (mkApp f valE) nextTy rest expectedQTy?
    if let some (paramIsExt, paramQTy) ← matchFlavorExprType? fl dom then
      let qArgStx ← unwrapQCallArgAsQTerm argStx
      if paramIsExt then
        let (valE, valQTy) ← go true fl qArgStx (some paramQTy)
        ensureQTypeEq qArgStx "combinator argument type mismatch" paramQTy valQTy
        stepNext valE
      else
        withSubQExpr go fl isExt qArgStx (some paramQTy) "anf_arg" fun valE valQTy => do
          ensureQTypeEq qArgStx "combinator argument type mismatch" paramQTy valQTy
          stepNext valE
    else
      stepNext (← elabCallArgAsLeanTerm argStx dom)

private partial def elabQTuple (go : QRec) (fl : QFlavor) (isExt : Bool) (elems : List Syntax)
    (expectedQTy? : Option Expr) (k : Expr → Expr → TermElabM (Expr × Expr)) :
    TermElabM (Expr × Expr) := do
  match elems with
  | [] => k fl.mkTt qUnitE
  | [e] => withSubQExpr go fl isExt e expectedQTy? "anf_elem" k
  | e :: rest =>
    let (expA?, expB?) ← match expectedQTy? with
      | some exp =>
        let expW ← whnf (← instantiateMVars exp)
        match_expr expW with
        | QType.pair a b => pure (some a, some b)
        | _ => pure (none, none)
      | none => pure (none, none)
    withSubQExpr go fl isExt e expA? "anf_fst" fun aExpr aTy =>
      elabQTuple go fl isExt rest expB? fun bExpr bTy => do
        let pairTy := qPairE aTy bTy
        let res := fl.mkBinop aTy bTy pairTy (mkApp2 (Lean.mkConst ``QBinop.mkPair) aTy bTy)
          aExpr bExpr
        checkExpQTy e "tuple type mismatch" expectedQTy? pairTy
        k res pairTy

private def extractQuartzFnDom? (fl : QFlavor) (fTy : Expr) (checkHead : Bool) :
    MetaM (Option Expr) := do
  let fTyI ← instantiateMVars fTy
  match fl with
  | .firstOrder _ flF =>
    match fTyI with
    | .app (.app fHead a) _ =>
      if !checkHead || (← withTransparency .instances (isDefEq fHead flF)) then
        return some (← instantiateMVars a)
      else return none
    | _ => return none
  | .higherOrder flV =>
    let fTyW ← whnf fTyI
    match_expr fTyW with
    | QFn v a _ =>
      if !checkHead || (← isDefEq v flV) then return some (← instantiateMVars a)
      else return none
    | _ => return none

private def elabQCall (go : QRec) (fl : QFlavor) (isExt : Bool) (stx : Syntax)
    (expectedQTy? : Option Expr) : TermElabM (Expr × Expr) := do
  let callee := unwrapQChoice stx[0]
  let argsArr := stx[2].getSepArgs
  let finishIdentCall (fStx : Syntax) (argE argTy : Expr) : TermElabM (Expr × Expr) := do
    let retTy ← freshQTypeMVar expectedQTy?
    let fE ← elabTermSynced fStx (fl.fnTy argTy retTy)
    let retTy ← instantiateMVars retTy
    fl.finish isExt (fl.mkCall argTy retTy fE argE) retTy
  if let some (_, fStx) := extractSpliceTerm? callee then
    let anyNatArg := argsArr.any fun a => (unwrapQChoice a).getKind == ``qCallArgNat
    let fE ← withRef fStx (elabTerm fStx none)
    let fTy ← instantiateMVars (← inferType fE)
    if !anyNatArg && (← isQuartzFnType fl fTy) then
      let expectedDom? ← extractQuartzFnDom? fl fTy false
      let qArgs ← argsArr.toList.mapM unwrapQCallArgAsQTerm
      return ← elabQTuple go fl isExt qArgs expectedDom? fun argE argTy => do
        let retTy ← freshQTypeMVar expectedQTy?
        let fnExpTy := fl.fnTy argTy retTy
        unless ← isDefEq fTy fnExpTy do
          throwErrorAt fStx "quartz: function type mismatch: expected `{fnExpTy}`, got `{fTy}`"
        synthesizeSyntheticMVarsNoPostponing
        let fE ← instantiateMVars fE
        let retTy ← instantiateMVars retTy
        fl.finish isExt (fl.mkCall argTy retTy fE argE) retTy
    if (← whnf fTy).isForall then
      return ← elabCombinatorArgs go fl isExt stx fStx fE fTy argsArr.toList expectedQTy?
    let qArgs ← argsArr.toList.mapM unwrapQCallArgAsQTerm
    return ← elabQTuple go fl false qArgs none (finishIdentCall fStx)
  else if callee.getKind == ``qIdent then
    let fStx := callee[0]
    let qArgs ← argsArr.toList.mapM unwrapQCallArgAsQTerm
    let expectedDom? : Option Expr ← do
      let saved ← saveState
      try
        let fPre ← elabTerm fStx none
        let dom? ← extractQuartzFnDom? fl (← inferType fPre) true
        restoreState saved
        pure dom?
      catch _ =>
        restoreState saved
        pure none
    elabQTuple go fl isExt qArgs expectedDom? (finishIdentCall fStx)
  else
    throwErrorAt callee "quartz: call target must be a function name or `$f` / `$(f)`"

private def elabQMatchSum (go : QRec) (fl : QFlavor) (stx scrutStx : Syntax)
    (scrutE scrutTyW : Expr) (arms : Array Syntax) (expectedQTy? : Option Expr) (isExt : Bool) :
    TermElabM (Expr × Expr) := do
  if !isExt then
    throwErrorAt stx
      "quartz: `match` on `inl`/`inr` requires an extended Quartz type (`QEExpr`/`QFnEExpr`)"
  match_expr scrutTyW with
  | QType.either lTy rTy =>
    let rec collectArms : List Syntax → Option (Ident × Syntax) → Option (Ident × Syntax) →
        TermElabM (Option (Ident × Syntax) × Option (Ident × Syntax))
      | [], onL?, onR? => return (onL?, onR?)
      | arm :: rest, onL?, onR? => do
        let pats := arm[1].getSepArgs
        if pats.size != 1 then
          throwErrorAt arm[1] "quartz: OR-patterns are not supported for `inl`/`inr` sum match"
        let pat := pats[0]!
        if isInlPatKind pat.getKind then
          if onL?.isSome then throwErrorAt pat "quartz: duplicate `inl` match arm"
          collectArms rest (some (⟨pat[1]⟩, arm[3])) onR?
        else if isSumPatKind pat.getKind then
          if onR?.isSome then throwErrorAt pat "quartz: duplicate `inr` match arm"
          collectArms rest onL? (some (⟨pat[1]⟩, arm[3]))
        else
          throwErrorAt pat "quartz: expected `inl` or `inr` pattern when matching `QType.either`"
    let (some (lId, lBodyStx), some (rId, rBodyStx)) ← collectArms arms.toList none none
      | throwErrorAt stx "quartz: `QType.either` match requires both `inl` and `inr` arms"
    let (lLam, resTy) ← withBoundQVar fl lId.getId (some lId) lTy fun _ =>
      go true fl lBodyStx expectedQTy?
    let (rLam, _) ← withBoundQVar fl rId.getId (some rId) rTy fun _ => do
      let (bE, bTy) ← go true fl rBodyStx (some resTy)
      ensureQTypeEq rBodyStx "`match` branch type mismatch" resTy bTy
      return (bE, resTy)
    return (fl.mkCase lTy rTy resTy scrutE lLam rLam, resTy)
  | _ =>
    throwErrorAt scrutStx
      "quartz: `inl`/`inr` match requires `QType.either _ _`, got `{scrutTyW}`"

private def elabQMatchWithScrut (go : QRec) (fl : QFlavor) (stx scrutStx : Syntax)
    (scrutE scrutTy : Expr) (expectedQTy? : Option Expr) (isExt : Bool) :
    TermElabM (Expr × Expr) := do
  let arms := stx[3].getArgs
  let scrutTyW ← whnf (← instantiateMVars scrutTy)
  if arms.any fun arm => arm[1].getSepArgs.any (fun p => isSumPatKind p.getKind) then
    return ← elabQMatchSum go fl stx scrutStx scrutE scrutTyW arms expectedQTy? isExt
  let scrutW ← match_expr scrutTyW with
    | QType.bits w => pure w
    | _ =>
      throwErrorAt scrutStx
        "quartz: `match` scrutinee must be `QType.either _ _` or `QType.bits _`, got `{scrutTyW}`"
  let mkIteBranch (ty c t f : Expr) : Expr :=
    if isExt then fl.mkIteEExpr ty c t f else fl.mkIteExpr ty c t f
  if arms.size == 2 then
    let ps0 := arms[0]![1].getSepArgs
    let ps1 := arms[1]![1].getSepArgs
    if ps0.size == 1 && ps1.size == 1 then
      let k0 := ps0[0]!.getKind
      let k1 := ps1[0]!.getKind
      if (k0 == ``qPatTrue && k1 == ``qPatFalse) || (k0 == ``qPatFalse && k1 == ``qPatTrue) then
        expectBoolType scrutStx "boolean `match`" scrutTyW
        let (tStx, fStx) := if k0 == ``qPatTrue then (arms[0]![3], arms[1]![3])
          else (arms[1]![3], arms[0]![3])
        let (tE, tTy) ← go isExt fl tStx expectedQTy?
        let (fE, fTy) ← go isExt fl fStx (some tTy)
        ensureQTypeEq fStx "`match` branch type mismatch" tTy fTy
        return (mkIteBranch tTy scrutE tE fE, tTy)
  let lastArm := arms.back!
  let lastPats := lastArm[1].getSepArgs
  if !(lastPats.size == 1 && lastPats[0]!.getKind == ``qPatWild) then
    throwErrorAt stx "quartz: bit-pattern `match` requires a final wildcard arm `| _ => ...`"
  let (defE, resTy) ← go isExt fl lastArm[3] expectedQTy?
  let orBoolOp := mkApp (Lean.mkConst ``QBinop.or) (mkNatLit 1)
  let rec collectPats (nPats : Nat) : List Syntax → TermElabM (List Expr)
    | [] => return []
    | pat :: rest => do
      if pat.getKind == ``qPatWild then
        if nPats > 1 then
          throwErrorAt pat "quartz: wildcard `_` cannot be combined in an OR-pattern"
        else throwErrorAt pat "quartz: wildcard `_` arm must be the last arm in `match`"
      let some c ← elabPatternCond fl pat scrutE scrutW
        | throwErrorAt pat "quartz: unexpected wildcard pattern"
      return c :: (← collectPats nPats rest)
  let rec foldArms : List Syntax → Expr → TermElabM Expr
    | [], acc => return acc
    | arm :: rest, acc => do
      let pats := arm[1].getSepArgs
      let conds ← collectPats pats.size pats.toList
      let (armE, armTy) ← go isExt fl arm[3] (some resTy)
      ensureQTypeEq arm[3] "`match` branch type mismatch" resTy armTy
      let armCond := match conds.reverse with
        | [] => fl.mkBFalse
        | cLast :: cRest =>
          cRest.foldl (fun a c => fl.mkBinop qBoolE qBoolE qBoolE orBoolOp c a) cLast
      foldArms rest (mkIteBranch resTy armCond armE acc)
  let nonLast := (arms.extract 0 (arms.size - 1)).toList.reverse
  return (← foldArms nonLast defE, resTy)

private def elabQMatchBits (go : QRec) (fl : QFlavor) (stx : Syntax)
    (expectedQTy? : Option Expr) (isExt : Bool) : TermElabM (Expr × Expr) := do
  if stx[3].getArgs.isEmpty then throwErrorAt stx "quartz: `match` must have at least one arm"
  let scrutStx := stx[1]
  withSubQExpr go fl isExt scrutStx none "anf_scrut" fun scrutE scrutTy =>
    elabQMatchWithScrut go fl stx scrutStx scrutE scrutTy expectedQTy? isExt

private partial def elabQStructUpdChain (go : QRec) (fl : QFlavor) (ref : Syntax)
    (baseE baseTy : Expr) (assigns : List (Ident × Syntax)) : TermElabM (Expr × Expr) := do
  match assigns with
  | [] => return (fl.mkRet baseTy baseE, baseTy)
  | (fId, valStx) :: rest =>
    let fields := fId.getId.eraseMacroScopes.components.map Name.toString
    let (path, leafTy) ← buildStructPathAt fId baseTy fields
    let suffix := "_".intercalate fields
    withLiftedQExpr go fl valStx (some leafTy) ("anf_" ++ suffix) fun vE vTy => do
      ensureQTypeEq valStx "struct field update type mismatch" leafTy vTy
      let stepE := fl.mkUpd leafTy path fl.mkTt baseE vE
      match rest with
      | [] => return (stepE, baseTy)
      | _ =>
        let hintStr := "upd_" ++ suffix
        let (contLam, resTy) ← withBoundQVar fl (Name.mkSimple hintStr) none baseTy fun uVar =>
          elabQStructUpdChain go fl ref (fl.mkVar baseTy uVar) baseTy rest
        return (fl.mkBind (mkStrLit hintStr) baseTy resTy stepE contLam, resTy)

private def elabQStructLit (go : QRec) (fl : QFlavor) (stx : Syntax)
    (expectedQTy? : Option Expr) : TermElabM (Expr × Expr) := do
  let tyOpt := stx[2]
  let structTy ← if tyOpt.isNone then
    match expectedQTy? with
    | some t => instantiateMVars t
    | none =>
      throwErrorAt stx
        "quartz: struct literal requires an expected `QType.struct` type or explicit `: QType`"
  else resolveQType ⟨tyOpt[1]⟩
  checkExpQTy stx "struct literal type mismatch" expectedQTy? structTy
  let tyW ← whnf structTy
  match_expr tyW with
  | QType.struct snExpr fieldsExpr =>
    let fields ← unpackQStructListAt stx fieldsExpr
    let snStr := match snExpr with | .lit (.strVal s) => s | _ => toString snExpr
    let avail := ", ".intercalate (fields.map fun (n, _, _) => n)
    let rec checkAssigns (seen : List String) (pairs : List (Ident × Syntax)) :
        List Syntax → TermElabM (List String × List (Ident × Syntax))
      | [] => return (seen, pairs.reverse)
      | a :: rest => do
        let fId : Ident := ⟨a[0]⟩
        let fname := fId.getId.eraseMacroScopes.toString
        if seen.contains fname then
          errAt fId m!"quartz: duplicate field `{fname}` in struct literal for `{snStr}`"
        if !fields.any (fun (n, _, _) => n == fname) then
          errAt fId m!"quartz: struct `{snStr}` has no field `{fname}` (available: {avail})"
        checkAssigns (fname :: seen) ((fId, a[2]) :: pairs) rest
    let (seen, pairs) ← checkAssigns [] [] stx[1].getSepArgs.toList
    let missing := fields.filterMap fun (n, _, _) => if seen.contains n then none else some n
    unless missing.isEmpty do
      let missStr := ", ".intercalate missing
      throwErrorAt stx "quartz: struct literal for `{snStr}` is missing field(s): {missStr}"
    let initConst := fl.mkConst structTy (mkApp (Lean.mkConst ``QType.default) structTy)
    elabQStructUpdChain go fl stx initConst structTy pairs
  | _ => throwErrorAt stx "quartz: struct literal expects `QType.struct`, got `{tyW}`"

private partial def elabLetPatTuple
    (recSingle : Syntax → Expr → Expr → TermElabM (Expr × Expr) → TermElabM (Expr × Expr))
    (fl : QFlavor) (patRef : Syntax) (pats : List Syntax) (baseE baseTy : Expr)
    (k : TermElabM (Expr × Expr)) : TermElabM (Expr × Expr) := do
  match pats with
  | [] => k
  | [p] => recSingle p baseE baseTy k
  | p1 :: rest =>
    let tyW ← whnf (← instantiateMVars baseTy)
    let (aTy, bTy) ← match_expr tyW with
      | QType.pair a b => pure (a, b)
      | _ =>
        throwErrorAt patRef
          "quartz: cannot destructure non-pair Quartz type `{tyW}` with tuple pattern"
    let fstE := fl.mkGet aTy (mkApp2 (Lean.mkConst ``QPath.pairL) qHoleE bTy) baseE fl.mkTt
    let sndE := fl.mkGet bTy (mkApp2 (Lean.mkConst ``QPath.pairR) aTy qHoleE) baseE fl.mkTt
    recSingle p1 fstE aTy (elabLetPatTuple recSingle fl patRef rest sndE bTy k)

private partial def elabLetPatSingle (fl : QFlavor) (pat : Syntax) (valE valTy : Expr)
    (k : TermElabM (Expr × Expr)) : TermElabM (Expr × Expr) := do
  match qKindTag pat.getKind with
  | "qLetPatWild" => k
  | "qLetPatParen" => elabLetPatSingle fl pat[1] valE valTy k
  | "qLetPatIdent" =>
    let xId : Ident := ⟨pat[0]⟩
    let hint := mkStrLit xId.getId.eraseMacroScopes.toString
    let (bodyLam, bodyTy) ← withBoundQVar fl xId.getId (some xId) valTy fun _ => k
    return (fl.mkLetE hint valTy bodyTy valE bodyLam, bodyTy)
  | "qLetPatTuple" =>
    elabLetPatTuple (elabLetPatSingle fl) fl pat (pat[1] :: pat[3].getSepArgs.toList) valE valTy k
  | _ => errAt pat "quartz: invalid `let` destructuring pattern"

private def elabLetRhs (go : QRec) (fl : QFlavor) (valStx : Syntax) (tx? : Option Expr) :
    TermElabM (Bool × Expr × Expr) := do
  let valStx := unwrapQChoice valStx
  if hasExtendedSubterm valStx then
    let (e, t) ← go true fl valStx tx?
    return (true, e, t)
  if let some (_, tStx) := extractSpliceTerm? valStx then
    let expTx1 ← freshQTypeMVar tx?
    if let some e ← tryElabSpliceAs tStx (fl.exprTy expTx1) then
      return (false, e, ← instantiateMVars expTx1)
    let expTx2 ← freshQTypeMVar tx?
    if let some e ← tryElabSpliceAs tStx (fl.eexprTy expTx2) then
      return (true, e, ← instantiateMVars expTx2)
    let (e, t) ← go false fl valStx tx?
    return (false, e, t)
  if (valStx.getKind == ``qCallExpr && (extractSpliceTerm? (unwrapQChoice valStx[0])).isSome) ||
      hasSpliceSubterm valStx then
    let (res, t) ←
      if valStx.getKind == ``qCallExpr && (extractSpliceTerm? (unwrapQChoice valStx[0])).isSome then
        elabQCall go fl true valStx tx?
      else go true fl valStx tx?
    match unwrapRet? res with
    | some pureE => return (false, pureE, t)
    | none => return (true, res, t)
  let (e, t) ← go false fl valStx tx?
  return (false, e, t)

private def elabPureBinop (go : QRec) (fl : QFlavor) (isExt : Bool) (stx : Syntax)
    (expectedQTy? : Option Expr) (sym : String) (opName : Name) (signed : Bool)
    (cmp? : Option QCompare) : TermElabM (Expr × Expr) := do
  let lhsStx := stx[0]
  let rhsStx := stx[2]
  let lhsExp? :=
    if needsExpectedQTy lhsStx then
      match cmp?, opName with
      | none, ``QBinop.eqBits => none
      | none, _ => expectedQTy?
      | some _, _ => none
    else none
  withSubQExpr go fl isExt lhsStx lhsExp? "anf_lhs" fun aExpr aTy => do
    let w ← expectBitsType lhsStx s!"operator `{sym}`" aTy
    let bitsW := qBitsE w
    let rhsExp? := if needsExpectedQTy rhsStx then some bitsW else none
    withSubQExpr go fl isExt rhsStx rhsExp? "anf_rhs" fun bExpr bTy => do
      ensureQTypeEq rhsStx s!"width mismatch in `{sym}`" bitsW bTy
      let (opExpr, retTy) := match cmp? with
        | some cmp => (mkCompareExpr signed cmp w, qBoolE)
        | none =>
          if opName == ``QBinop.eqBits then (mkApp (Lean.mkConst ``QBinop.eqBits) w, qBoolE)
          else (mkApp (Lean.mkConst opName) w, bitsW)
      checkExpQTy stx s!"result type of `{sym}`" expectedQTy? retTy
      fl.finish isExt (fl.mkBinop bitsW bitsW retTy opExpr aExpr bExpr) retTy

private def elabPureIndex (go : QRec) (fl : QFlavor) (isExt : Bool) (stx : Syntax)
    (expectedQTy? : Option Expr) : TermElabM (Expr × Expr) := do
  match qKindTag stx.getKind with
  | "qIndexNum" =>
    withSubQExpr go fl isExt stx[0] none "anf_idx" fun baseE baseTy => do
      let idxLit : TSyntax `num := ⟨stx[2]⟩
      let baseTyW ← whnf (← instantiateMVars baseTy)
      match_expr baseTyW with
      | QType.bits n =>
        checkExpQTy stx "bit extract `[i]`" expectedQTy? qBoolE
        let op := mkApp3 (Lean.mkConst ``QUnop.slice) n (mkNatLit idxLit.getNat) (mkNatLit 1)
        fl.finish isExt (fl.mkUnop baseTyW qBoolE op baseE) qBoolE
      | QType.array elemTy lenE =>
        let some n ← evalStaticNat? lenE
          | throwErrorAt stx[2]
              "quartz: bare `Nat` array index requires static array length (got `{lenE}`)"
        let k := idxLit.getNat
        if k ≥ n then
          throwErrorAt stx[2] "quartz: array index `{k}` out of bounds for length `{n}`"
        let idxWE := mkNatLit (arrayIdxWidthMeta n)
        let idxE := fl.mkConst (qBitsE idxWE) (mkBitVecLitExpr idxWE (mkNatLit k))
        checkExpQTy stx "array element" expectedQTy? elemTy
        let (path, idxPair) := mkArrayIdxPathPair fl lenE idxWE idxE
        fl.finish isExt (fl.mkGet elemTy path baseE idxPair) elemTy
      | _ =>
        throwErrorAt stx[0] "quartz: bit extract `[i]` expects `QType.bits _`, got `{baseTyW}`"
  | _ =>
    withSubQExpr go fl isExt stx[0] none "anf_arr" fun baseE baseTy => do
      let baseTyW ← whnf (← instantiateMVars baseTy)
      match_expr baseTyW with
      | QType.array elemTy lenE =>
        withSubQExpr go fl isExt stx[2] none "anf_idx" fun idxE idxTy => do
          let idxW ← expectBitsType stx[2] "array index" idxTy
          checkExpQTy stx "array element" expectedQTy? elemTy
          let (path, idxPair) := mkArrayIdxPathPair fl lenE idxW idxE
          fl.finish isExt (fl.mkGet elemTy path baseE idxPair) elemTy
      | QType.bits n =>
        if let some (_, natStx) := extractSpliceTerm? stx[2] then
          let idxE ← elabNatTerm natStx
          checkExpQTy stx "bit extract `[i]`" expectedQTy? qBoolE
          let op := mkApp3 (Lean.mkConst ``QUnop.slice) n idxE (mkNatLit 1)
          return ← fl.finish isExt (fl.mkUnop baseTyW qBoolE op baseE) qBoolE
        throwErrorAt stx[2]
          "quartz: bit extract index on `QType.bits _` must be a `Nat` literal or `$k` (`k : Nat`)"
      | _ =>
        throwErrorAt stx[0]
          "quartz: indexing `e[i]` expects `QType.array _ _` or `QType.bits _`, got `{baseTyW}`"

private def elabPureArithOrProj (go : QRec) (fl : QFlavor) (isExt : Bool) (stx : Syntax)
    (expectedQTy? : Option Expr) : TermElabM (Option (Expr × Expr)) := do
  let tag := qKindTag stx.getKind
  match tag with
  | "qMulFn" =>
    let zE ← elabNatTerm stx[2]
    some <$> withSubQExpr go fl isExt stx[4] none "anf_lhs" fun aE aTy =>
      withSubQExpr go fl isExt stx[6] none "anf_rhs" fun bE bTy => do
        let n ← expectBitsType stx[4] "`mul`" aTy
        let m ← expectBitsType stx[6] "`mul`" bTy
        let retTy := qBitsE zE
        checkExpQTy stx "`mul`" expectedQTy? retTy
        let op := mkApp3 (Lean.mkConst ``QBinop.mul) n m zE
        fl.finish isExt (fl.mkBinop (qBitsE n) (qBitsE m) retTy op aE bE) retTy
  | "qMul" =>
    some <$> withSubQExpr go fl isExt stx[0] none "anf_lhs" fun aE aTy => do
      let n ← expectBitsType stx[0] "operator `*`" aTy
      let bitsN := qBitsE n
      withSubQExpr go fl isExt stx[2] (some bitsN) "anf_rhs" fun bE bTy => do
        let m ← expectBitsType stx[2] "operator `*`" bTy
        let zE ← match expectedQTy? with
          | some exp =>
            let expW ← whnf (← instantiateMVars exp)
            match_expr expW with | QType.bits z => pure z | _ => pure n
          | none => pure n
        let retTy := qBitsE zE
        checkExpQTy stx "operator `*`" expectedQTy? retTy
        let op := mkApp3 (Lean.mkConst ``QBinop.mul) n m zE
        fl.finish isExt (fl.mkBinop bitsN (qBitsE m) retTy op aE bE) retTy
  | "qAppend" =>
    some <$> withSubQExpr go fl isExt stx[0] none "anf_hi" fun hiE hiTy =>
      withSubQExpr go fl isExt stx[2] none "anf_lo" fun loE loTy => do
        let m ← expectBitsType stx[0] "operator `++`" hiTy
        let n ← expectBitsType stx[2] "operator `++`" loTy
        let retTy := qBitsE (mkApp2 (Lean.mkConst ``Nat.add) n m)
        checkExpQTy stx "operator `++`" expectedQTy? retTy
        let op := mkApp2 (Lean.mkConst ``QBinop.app) n m
        fl.finish isExt (fl.mkBinop (qBitsE n) (qBitsE m) retTy op loE hiE) retTy
  | "qNe" =>
    some <$> withSubQExpr go fl isExt stx[0] none "anf_lhs" fun aE aTy => do
      let w ← expectBitsType stx[0] "operator `!=`" aTy
      let bitsW := qBitsE w
      withSubQExpr go fl isExt stx[2] (some bitsW) "anf_rhs" fun bE bTy => do
        ensureQTypeEq stx[2] "width mismatch in `!=`" bitsW bTy
        let eqE := fl.mkBinop bitsW bitsW qBoolE (mkApp (Lean.mkConst ``QBinop.eqBits) w) aE bE
        let notOp := mkApp (Lean.mkConst ``QUnop.isZero) (mkNatLit 1)
        checkExpQTy stx "operator `!=`" expectedQTy? qBoolE
        fl.finish isExt (fl.mkUnop qBoolE qBoolE notOp eqE) qBoolE
  | "qBoolAnd" | "qBoolOr" =>
    let sym := if tag == "qBoolAnd" then "&&" else "||"
    some <$> withSubQExpr go fl isExt stx[0]
      (if needsExpectedQTy stx[0] then some qBoolE else none) "anf_lhs" fun aE aTy => do
        expectBoolType stx[0] s!"boolean operator `{sym}`" aTy
        withSubQExpr go fl isExt stx[2]
          (if needsExpectedQTy stx[2] then some qBoolE else none) "anf_rhs" fun bE bTy => do
            expectBoolType stx[2] s!"boolean operator `{sym}`" bTy
            checkExpQTy stx s!"operator `{sym}`" expectedQTy? qBoolE
            let op := mkApp (Lean.mkConst (if tag == "qBoolAnd" then ``QBinop.and else ``QBinop.or))
              (mkNatLit 1)
            fl.finish isExt (fl.mkBinop qBoolE qBoolE qBoolE op aE bE) qBoolE
  | "qNeg" | "qBitNot" =>
    let isNeg := tag == "qNeg"
    let lbl := if isNeg then "unary `-`" else "unary `~~~`"
    some <$> withSubQExpr go fl isExt stx[1] expectedQTy? "anf_arg" fun e1 ty1 => do
      let w ← expectBitsType stx[1] lbl ty1
      let bitsW := qBitsE w
      checkExpQTy stx lbl expectedQTy? bitsW
      let op := mkApp (Lean.mkConst (if isNeg then ``QUnop.opp else ``QUnop.not)) w
      fl.finish isExt (fl.mkUnop bitsW bitsW op e1) bitsW
  | "qBoolNot" =>
    some <$> withSubQExpr go fl isExt stx[1] none "anf_arg" fun e1 ty1 => do
      let w ← expectBitsType stx[1] "unary `!`" ty1
      checkExpQTy stx "unary `!`" expectedQTy? qBoolE
      let op := mkApp (Lean.mkConst ``QUnop.isZero) w
      fl.finish isExt (fl.mkUnop (qBitsE w) qBoolE op e1) qBoolE
  | "qInl" | "qInr" =>
    let isLeft := tag == "qInl"
    let (expL?, expR?) ← match expectedQTy? with
      | some exp =>
        let expW ← whnf (← instantiateMVars exp)
        match_expr expW with | QType.either l r => pure (some l, some r) | _ => pure (none, none)
      | none => pure (none, none)
    some <$> withSubQExpr go fl isExt stx[1] (if isLeft then expL? else expR?) "anf_arg"
      fun argE argTy => do
        let lTy ← if isLeft then pure argTy else freshQTypeMVar expL?
        let rTy ← if isLeft then freshQTypeMVar expR? else pure argTy
        let retTy := qEitherE lTy rTy
        checkExpQTy stx (if isLeft then "`inl`" else "`inr`") expectedQTy? retTy
        let op := mkApp2 (Lean.mkConst (if isLeft then ``QUnop.left else ``QUnop.right)) lTy rTy
        fl.finish isExt (fl.mkUnop argTy retTy op argE) retTy
  | "qProjNum" =>
    some <$> withSubQExpr go fl isExt stx[0] none "anf_proj" fun baseE baseTy => do
      let nLit : TSyntax `num := ⟨stx[2]⟩
      let (path, leafTy) ← mkPairPath stx[2] nLit.getNat baseTy
      checkExpQTy stx "pair projection" expectedQTy? leafTy
      fl.finish isExt (fl.mkGet leafTy path baseE fl.mkTt) leafTy
  | "qProjSci" =>
    some <$> withSubQExpr go fl isExt stx[0] none "anf_proj" fun baseE baseTy => do
      let sLit : TSyntax `scientific := ⟨stx[2]⟩
      let some (m, true, 1) := sLit.raw.isScientificLit?
        | errAt sLit m!"quartz: invalid chained pair projection `{sLit}`"
      let (p1, t1) ← mkPairPath sLit (m / 10) baseTy
      let e1 := fl.mkGet t1 p1 baseE fl.mkTt
      let (p2, t2) ← mkPairPath sLit (m % 10) t1
      checkExpQTy stx "pair projection" expectedQTy? t2
      fl.finish isExt (fl.mkGet t2 p2 e1 fl.mkTt) t2
  | "qProjField" =>
    some <$> withSubQExpr go fl isExt stx[0] none "anf_proj" fun baseE baseTy => do
      let fId : Ident := ⟨stx[2]⟩
      let fields := fId.getId.eraseMacroScopes.components.map Name.toString
      let (res, leafTy) ← projectStructChain fl fId baseE baseTy fields
      checkExpQTy stx "struct field projection" expectedQTy? leafTy
      fl.finish isExt res leafTy
  | "qSliceRange" =>
    let hiE ← elabNatTerm stx[2]
    let loE ← elabNatTerm stx[4]
    some <$> withSubQExpr go fl isExt stx[0] none "anf_slice" fun baseE baseTy => do
      let n ← expectBitsType stx[0] "bit slice `[hi:lo]`" baseTy
      let lenE ← match (← evalStaticNat? hiE), (← evalStaticNat? loE) with
        | some hi, some lo =>
          if hi < lo then
            errAt stx m!"quartz: bit slice `[hi:lo]` requires `hi >= lo` (got `{hi} < {lo}`)"
          pure (mkNatLit (hi - lo + 1))
        | _, _ =>
          pure (mkApp2 (Lean.mkConst ``Nat.add)
            (mkApp2 (Lean.mkConst ``Nat.sub) hiE loE) (mkNatLit 1))
      let retTy := qBitsE lenE
      checkExpQTy stx "bit slice `[hi:lo]`" expectedQTy? retTy
      let op := mkApp3 (Lean.mkConst ``QUnop.slice) n loE lenE
      fl.finish isExt (fl.mkUnop (qBitsE n) retTy op baseE) retTy
  | "qIndexNum" | "qIndex" => some <$> elabPureIndex go fl isExt stx expectedQTy?
  | _ => return none

private def elabPureOrLifted (go : QRec) (fl : QFlavor) (isExt : Bool) (stx : Syntax)
    (expectedQTy? : Option Expr) : TermElabM (Expr × Expr) := do
  let k := stx.getKind
  if let some (sym, opName, signed, cmp?) := mkBinopMeta k then
    return ← elabPureBinop go fl isExt stx expectedQTy? sym opName signed cmp?
  if let some res ← elabPureArithOrProj go fl isExt stx expectedQTy? then return res
  let tag := qKindTag k
  match tag with
  | "qParen" => go isExt fl stx[1] expectedQTy?
  | "qUnit" =>
    checkExpQTy stx "unit literal `()`" expectedQTy? qUnitE
    fl.finish isExt fl.mkTt qUnitE
  | "qTuple" =>
    elabQTuple go fl isExt (stx[1] :: stx[3].getSepArgs.toList) expectedQTy? (fl.finish isExt)
  | "qTrue" =>
    checkExpQTy stx "boolean literal `true`" expectedQTy? qBoolE
    fl.finish isExt fl.mkBTrue qBoolE
  | "qFalse" =>
    checkExpQTy stx "boolean literal `false`" expectedQTy? qBoolE
    fl.finish isExt fl.mkBFalse qBoolE
  | "qBvLit" =>
    let vLit : TSyntax `num := ⟨stx[0]⟩
    let wE ← elabQBvWidth stx[2]
    let ty := qBitsE wE
    checkExpQTy stx "bitvector literal" expectedQTy? ty
    fl.finish isExt (fl.mkConst ty (mkBitVecLitExpr wE (mkNatLit vLit.getNat))) ty
  | "qBvLitSplice" =>
    let some (_, vStx) := extractSpliceTerm? stx[0]
      | errAt stx[0] "quartz: expected `$v` or `$(e)` before `#` in bitvector literal"
    let wE ← elabQBvWidth stx[2]
    let ty := qBitsE wE
    checkExpQTy stx "bitvector literal" expectedQTy? ty
    fl.finish isExt (fl.mkConst ty (← elabQBvSpliceValue vStx wE)) ty
  | "qConst" =>
    let ty ← freshQTypeMVar expectedQTy?
    let cExpr ← elabTermSynced stx[2] (mkApp (Lean.mkConst ``QType.interp) ty)
    let ty ← instantiateMVars ty
    fl.finish isExt (fl.mkConst ty cExpr) ty
  | "qDefaultTy" =>
    let ty ← resolveQType ⟨stx[2]⟩
    checkExpQTy stx "`default(...)`" expectedQTy? ty
    fl.finish isExt (fl.mkConst ty (mkApp (Lean.mkConst ``QType.default) ty)) ty
  | "qDefault" =>
    let some ty := expectedQTy?
      | errAt stx "quartz: `default` requires an expected `QType` (or write `default(T)`)"
    let ty ← instantiateMVars ty
    fl.finish isExt (fl.mkConst ty (mkApp (Lean.mkConst ``QType.default) ty)) ty
  | "qZext" | "qSext" =>
    let signed := tag == "qSext"
    let lbl := if signed then "`sext`" else "`zext`"
    let mE ← elabNatTerm stx[2]
    withSubQExpr go fl isExt stx[4] none "anf_arg" fun argE argTy => do
      let n ← expectBitsType stx[4] lbl argTy
      let retTy := qBitsE mE
      checkExpQTy stx lbl expectedQTy? retTy
      let sE := Lean.mkConst (if signed then ``Bool.true else ``Bool.false)
      let op := mkApp3 (Lean.mkConst ``QUnop.resize) sE n mE
      fl.finish isExt (fl.mkUnop (qBitsE n) retTy op argE) retTy
  | "qSliceFn" =>
    let startE ← elabNatTerm stx[4]
    let lenE ← elabNatTerm stx[6]
    withSubQExpr go fl isExt stx[2] none "anf_arg" fun argE argTy => do
      let n ← expectBitsType stx[2] "`slice`" argTy
      let retTy := qBitsE lenE
      checkExpQTy stx "`slice`" expectedQTy? retTy
      let op := mkApp3 (Lean.mkConst ``QUnop.slice) n startE lenE
      fl.finish isExt (fl.mkUnop (qBitsE n) retTy op argE) retTy
  | "qCallExpr" => elabQCall go fl isExt stx expectedQTy?
  | "qIdent" =>
    let id : Ident := ⟨stx[0]⟩
    let raw := id.getId.eraseMacroScopes
    let comps := raw.components.map Name.toString
    if let some ldecl ← findLocalVarDecl? comps.head! then
      if let some baseTy ← matchVarApp? fl.var ldecl.type then
        addTermInfo' id (Expr.fvar ldecl.fvarId)
        let (res, leafTy) ←
          projectStructChain fl id (fl.mkVar baseTy (Expr.fvar ldecl.fvarId)) baseTy comps.tail!
        checkExpQTy id "variable type mismatch" expectedQTy? leafTy
        return ← fl.finish isExt res leafTy
      else if comps.length == 1 then
        if (← isQuartzExprType? ldecl.type).isSome then
          errAt id
            m!"quartz: `{raw}` has type `{ldecl.type}`, not `var _`; use `${raw}` to splice it"
        else
          errAt id
            m!"quartz: `{raw}` has type `{ldecl.type}`, which is not a Quartz variable `var _`"
    if let some (eQTy, eVal) ← findEnumConst? id then
      checkExpQTy id "enum constant" expectedQTy? eQTy
      return ← fl.finish isExt (fl.mkConst eQTy eVal) eQTy
    errAt id m!"quartz: unknown Quartz variable `{raw}`"
  | "qIte" =>
    let (cE, cTy) ← go false fl stx[1] (if needsExpectedQTy stx[1] then some qBoolE else none)
    expectBoolType stx[1] "`if` condition" cTy
    let (tE, tTy) ← go false fl stx[3] expectedQTy?
    let (fE, fTy) ← go false fl stx[5] (if needsExpectedQTy stx[5] then some tTy else none)
    ensureQTypeEq stx[5] "`if` branch type mismatch" tTy fTy
    fl.finish isExt (fl.mkIteExpr tTy cE tE fE) tTy
  | "qMatch" => elabQMatchBits go fl stx expectedQTy? false
  | _ => errAt stx m!"quartz: unsupported syntax `{stx}` in pure expression position"

private def elabQExprCore (go : QRec) (fl : QFlavor) (stx : Syntax)
    (expectedQTy? : Option Expr) : TermElabM (Expr × Expr) := do
  let stx := unwrapQChoice stx
  if let some (isId, innerStx) := extractSpliceTerm? stx then
    let expTy ← freshQTypeMVar expectedQTy?
    if isId then
      let id : Ident := ⟨innerStx⟩
      let comps := id.getId.eraseMacroScopes.components.map Name.toString
      if comps.length ≥ 2 then
        if let some ldecl ← findLocalVarDecl? comps.head! then
          if let some (false, structTy) ← isQuartzExprType? ldecl.type then
            let (res, leafTy) ←
              projectStructChain fl id (Expr.fvar ldecl.fvarId) structTy comps.tail!
            checkExpQTy id "spliced field projection" expectedQTy? leafTy
            return (res, leafTy)
    if let some e ← tryElabSpliceAs innerStx (fl.exprTy expTy) then
      return (e, ← instantiateMVars expTy)
    if let some (bvE, bitsW) ← tryElabBitVecConst? innerStx then
      checkExpQTy innerStx "spliced BitVec constant" expectedQTy? bitsW
      return (fl.mkConst bitsW bvE, bitsW)
    return (← elabTermSynced innerStx (fl.exprTy expTy), ← instantiateMVars expTy)
  match qKindTag stx.getKind with
  | "qLet" | "qLetPat" =>
    errAt stx[0] "quartz: `let` requires an extended Quartz expression (`QEExpr` or `QFnEExpr`)"
  | "qUseFn" | "qLetFn" | "qRetFn" | "qRetFnDyn" =>
    errAt stx[0] "quartz: `use` / `let fn` / `fn` requires a `QFns` target type"
  | "qStructUpd" =>
    errAt stx
      "quartz: struct update requires an extended Quartz expression (`QEExpr` or `QFnEExpr`)"
  | "qStructLit" =>
    errAt stx
      "quartz: struct literal requires an extended Quartz expression (`QEExpr` or `QFnEExpr`)"
  | "qArrayUpd" | "qArrayUpdNum" =>
    errAt stx
      "quartz: array update requires an extended Quartz expression (`QEExpr` or `QFnEExpr`)"
  | "qArrayLit" =>
    errAt stx
      "quartz: array literal requires an extended Quartz expression (`QEExpr` or `QFnEExpr`)"
  | "qFun" | "qFunTyped" =>
    errAt stx[0] "quartz: `fun` requires a Quartz function type (`QFn`), not `QExpr`/`QFnExpr`"
  | _ => elabPureOrLifted go fl false stx expectedQTy?

private def elabQArrayUpd (go : QRec) (fl : QFlavor) (stx : Syntax) (isNum : Bool)
    (expectedQTy? : Option Expr) : TermElabM (Expr × Expr) :=
  withLiftedQExpr go fl stx[0] expectedQTy? "anf_arr" fun arrE arrTy => do
    let arrTyW ← whnf (← instantiateMVars arrTy)
    match_expr arrTyW with
    | QType.array elemTy lenE =>
      let finishUpd (idxWE idxE : Expr) : TermElabM (Expr × Expr) :=
        withLiftedQExpr go fl stx[4] (some elemTy) "anf_val" fun valE valTy => do
          ensureQTypeEq stx[4] "array update value type mismatch" elemTy valTy
          checkExpQTy stx "array update" expectedQTy? arrTyW
          let (path, idxPair) := mkArrayIdxPathPair fl lenE idxWE idxE
          return (fl.mkUpd elemTy path idxPair arrE valE, arrTyW)
      if isNum then
        let idxLit : TSyntax `num := ⟨stx[2]⟩
        let some n ← evalStaticNat? lenE
          | throwErrorAt stx[2]
              "quartz: bare `Nat` array update index requires static array length (got `{lenE}`)"
        let k := idxLit.getNat
        if k ≥ n then
          throwErrorAt stx[2] "quartz: array update index `{k}` out of bounds for length `{n}`"
        let idxWE := mkNatLit (arrayIdxWidthMeta n)
        finishUpd idxWE (fl.mkConst (qBitsE idxWE) (mkBitVecLitExpr idxWE (mkNatLit k)))
      else
        withLiftedQExpr go fl stx[2] none "anf_idx" fun idxE idxTy => do
          finishUpd (← expectBitsType stx[2] "array update index" idxTy) idxE
    | _ => throwErrorAt stx[0] "quartz: array update expects `QType.array _ _`, got `{arrTyW}`"

private def elabQArrayLit (go : QRec) (fl : QFlavor) (stx : Syntax)
    (expectedQTy? : Option Expr) : TermElabM (Expr × Expr) := do
  let elemStxs := stx[1].getSepArgs.toList
  let n := elemStxs.length
  let expElemTy? ← match expectedQTy? with
    | some exp =>
      let expW ← whnf (← instantiateMVars exp)
      match_expr expW with
      | QType.array eTy lenE =>
        if let some expN ← evalStaticNat? lenE then
          if expN != n then
            throwErrorAt stx "quartz: array literal has {n} elements, expected `{expN}`"
        pure (some eTy)
      | _ => pure none
    | none => pure none
  let rec liftElems (idx : Nat) (curElemTy? : Option Expr) (acc : List Expr) :
      List Syntax → TermElabM (Expr × Expr)
    | [] => do
      let some elemTy := curElemTy?
        | throwErrorAt stx "quartz: empty array literal is not supported"
      let lenE := mkNatLit n
      let arrTy := qArrE elemTy lenE
      checkExpQTy stx "array literal" expectedQTy? arrTy
      let idxWE := mkNatLit (arrayIdxWidthMeta n)
      let bitsW := qBitsE idxWE
      let initConst := fl.mkConst arrTy (mkApp (Lean.mkConst ``QType.default) arrTy)
      let rec buildUpdChain (curArr : Expr) (i : Nat) : List Expr → TermElabM (Expr × Expr)
        | [] => return (fl.mkRet arrTy curArr, arrTy)
        | vE :: rest => do
          let idxE := fl.mkConst bitsW (mkBitVecLitExpr idxWE (mkNatLit i))
          let (path, idxPair) := mkArrayIdxPathPair fl lenE idxWE idxE
          let stepE := fl.mkUpd elemTy path idxPair curArr vE
          match rest with
          | [] => return (stepE, arrTy)
          | _ =>
            let hintStr := s!"arr_{i}"
            let (contLam, resTy) ← withBoundQVar fl (Name.mkSimple hintStr) none arrTy fun aVar =>
              buildUpdChain (fl.mkVar arrTy aVar) (i + 1) rest
            return (fl.mkBind (mkStrLit hintStr) arrTy resTy stepE contLam, resTy)
      buildUpdChain initConst 0 acc.reverse
    | eStx :: rest =>
      withLiftedQExpr go fl eStx curElemTy? s!"anf_elem_{idx}" fun eE eTy => do
        let elemTy ← match curElemTy? with
          | some t => ensureQTypeEq eStx "array literal element type mismatch" t eTy; pure t
          | none => pure eTy
        liftElems (idx + 1) (some elemTy) (eE :: acc) rest
  liftElems 0 expElemTy? [] elemStxs

private def elabQEExprCore (go : QRec) (fl : QFlavor) (stx : Syntax)
    (expectedQTy? : Option Expr) : TermElabM (Expr × Expr) := do
  let stx := unwrapQChoice stx
  if let some (_, tStx) := extractSpliceTerm? stx then
    let expTy ← freshQTypeMVar expectedQTy?
    if let some e ← tryElabSpliceAs tStx (fl.eexprTy expTy) then
      return (e, ← instantiateMVars expTy)
    let expTy2 ← freshQTypeMVar expectedQTy?
    if let some e ← tryElabSpliceAs tStx (fl.exprTy expTy2) then
      let actualTy ← instantiateMVars expTy2
      return (fl.mkRet actualTy e, actualTy)
    if let some (bvE, bitsW) ← tryElabBitVecConst? tStx then
      checkExpQTy tStx "spliced BitVec constant" expectedQTy? bitsW
      return (fl.mkRet bitsW (fl.mkConst bitsW bvE), bitsW)
    return (← elabTermSynced tStx (fl.eexprTy expTy), ← instantiateMVars expTy)
  match qKindTag stx.getKind with
  | "qParen" => go true fl stx[1] expectedQTy?
  | "qLet" =>
    let xId : Ident := ⟨stx[1]⟩
    let (tyOpt, valStx, semiOpt, bodyStx) := (stx[2], stx[4], stx[5], stx[6])
    checkSameLineMissingSemi valStx semiOpt bodyStx
    let tx? ← if tyOpt.isNone then pure none else some <$> resolveQType ⟨tyOpt[1]⟩
    let (isBind, rhsE, tx) ← elabLetRhs go fl valStx tx?
    let hint := mkStrLit xId.getId.eraseMacroScopes.toString
    let (bodyLam, bodyTy) ← withBoundQVar fl xId.getId (some xId) tx fun _ =>
      go true fl bodyStx expectedQTy?
    return (if isBind then fl.mkBind hint tx bodyTy rhsE bodyLam
      else fl.mkLetE hint tx bodyTy rhsE bodyLam, bodyTy)
  | "qLetPat" =>
    let allPats := stx[2] :: stx[4].getSepArgs.toList
    let (tyOpt, valStx, semiOpt, bodyStx) := (stx[6], stx[8], stx[9], stx[10])
    checkSameLineMissingSemi valStx semiOpt bodyStx
    let tx? ← if tyOpt.isNone then pure none else some <$> resolveQType ⟨tyOpt[1]⟩
    let (isBind, rhsE, tx) ← elabLetRhs go fl valStx tx?
    let patRef := stx[1]
    if !isBind && fl.isVarExpr rhsE then
      elabLetPatTuple (elabLetPatSingle fl) fl patRef allPats rhsE tx
        (go true fl bodyStx expectedQTy?)
    else
      let (bodyLam, bodyTy) ← withBoundQVar fl `tup none tx fun tupFVar =>
        elabLetPatTuple (elabLetPatSingle fl) fl patRef allPats (fl.mkVar tx tupFVar) tx
          (go true fl bodyStx expectedQTy?)
      let hint := mkStrLit "tup"
      return (if isBind then fl.mkBind hint tx bodyTy rhsE bodyLam
        else fl.mkLetE hint tx bodyTy rhsE bodyLam, bodyTy)
  | "qIte" =>
    withLiftedQExpr go fl stx[1] (if needsExpectedQTy stx[1] then some qBoolE else none) "anf_cond"
      fun cE cTy => do
        expectBoolType stx[1] "`if` condition" cTy
        let (tE, tTy) ← go true fl stx[3] expectedQTy?
        let (fE, fTy) ← go true fl stx[5] (if needsExpectedQTy stx[5] then some tTy else none)
        ensureQTypeEq stx[5] "`if` branch type mismatch" tTy fTy
        return (fl.mkIteEExpr tTy cE tE fE, tTy)
  | "qMatch" => elabQMatchBits go fl stx expectedQTy? true
  | "qStructUpd" =>
    withLiftedQExpr go fl stx[1] expectedQTy? "anf_struct" fun baseE baseTy => do
      let assigns := stx[3].getSepArgs.toList.map fun a => (⟨a[0]⟩, a[2])
      let (res, resTy) ← elabQStructUpdChain go fl stx baseE baseTy assigns
      checkExpQTy stx "struct update" expectedQTy? resTy
      return (res, resTy)
  | "qStructLit" => elabQStructLit go fl stx expectedQTy?
  | "qArrayUpdNum" => elabQArrayUpd go fl stx true expectedQTy?
  | "qArrayUpd" => elabQArrayUpd go fl stx false expectedQTy?
  | "qArrayLit" => elabQArrayLit go fl stx expectedQTy?
  | "qTuple" =>
    let elems := stx[1] :: stx[3].getSepArgs.toList
    if hasExtendedSubterm stx || elems.any fun el => (extractSpliceTerm? el).isSome then
      elabQTuple go fl true elems expectedQTy? (fl.finish true)
    else
      let (e, t) ← go false fl stx expectedQTy?
      return (fl.mkRet t e, t)
  | "qCallExpr" => elabQCall go fl true stx expectedQTy?
  | "qFun" | "qFunTyped" =>
    errAt stx[0] "quartz: `fun` requires a Quartz function type (`QFn`), not `QEExpr`/`QFnEExpr`"
  | "qUseFn" | "qLetFn" | "qRetFn" | "qRetFnDyn" =>
    errAt stx[0] "quartz: `use` / `let fn` / `fn` requires a `QFns` target type"
  | _ =>
    if hasExtendedSubterm stx then elabPureOrLifted go fl true stx expectedQTy?
    else
      let (e, t) ← go false fl stx expectedQTy?
      return (fl.mkRet t e, t)

private partial def elabQ (isExt : Bool) (fl : QFlavor) (stx : Syntax)
    (expectedQTy? : Option Expr) : TermElabM (Expr × Expr) :=
  withRef stx do
    let (res, ty) ←
      if isExt then elabQEExprCore elabQ fl stx expectedQTy?
      else elabQExprCore elabQ fl stx expectedQTy?
    addTermInfo' stx res
    return (res, ty)

private def parseFunHead (stx : Syntax) (expectedAB? : Option (Expr × Expr)) :
    TermElabM (Ident × Expr × Syntax) := do
  match qKindTag stx.getKind with
  | "qFun" =>
    let aTy ← freshQTypeMVar (expectedAB?.map (·.1))
    return (⟨stx[1]⟩, aTy, stx[3])
  | "qFunTyped" =>
    let aTy ← resolveQType ⟨stx[4]⟩
    checkExpQTy stx[4] "`fun` parameter type mismatch" (expectedAB?.map (·.1)) aTy
    return (⟨stx[2]⟩, aTy, stx[7])
  | _ => errAt stx "quartz: expected `fun x => ...` for `QFn`"

private def elabQFn (varExpr : Expr) (stx : Syntax) (expectedFn? : Option (Expr × Expr)) :
    TermElabM Expr :=
  withRef stx do
    let fl := QFlavor.higherOrder varExpr
    let (xId, argTy, bodyStx) ← parseFunHead stx expectedFn?
    let (bodyLam, retTy) ← withBoundQVar fl xId.getId (some xId) argTy fun _ =>
      elabQ true fl bodyStx (expectedFn?.map (·.2))
    let res := mkApp4 (Lean.mkConst ``QFn.mk) varExpr (← instantiateMVars argTy)
      (← instantiateMVars retTy) bodyLam
    addTermInfo' stx res
    return res

private def resolveUseModSubE (varExpr fnExpr : Expr) (modStx : Term) :
    TermElabM (Expr × Expr × Expr) := do
  let modE ← withRef modStx do
    let e ← elabTerm modStx none
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let modTy ← whnf (← instantiateMVars (← inferType modE))
  let subE : Expr ← do
    match_expr modTy with
    | QFns _ _ _ _ => pure modE
    | QSeqModule inTy stTy outTy =>
      pure (mkApp2 (mkAppN (Lean.mkConst ``QSeqModule.step) #[inTy, stTy, outTy, modE])
        varExpr fnExpr)
    | _ =>
      if modTy.isForall then pure (mkApp2 modE varExpr fnExpr)
      else if let .const structName _ := modTy.getAppFn then
        let bodyNm := Name.str structName "body"
        if (← getEnv).contains bodyNm then
          pure (mkApp2 (mkAppN (Lean.mkConst bodyNm) (modTy.getAppArgs.push modE)) varExpr fnExpr)
        else
          throwErrorAt modStx
            "quartz: `use` target `{modStx}` has type `{modTy}` (need QFns/QComb/QSeq)"
      else
        throwErrorAt modStx
          "quartz: `use` target `{modStx}` has type `{modTy}` (need QFns/QComb/QSeq)"
  let subTy ← whnf (← instantiateMVars (← inferType subE))
  match_expr subTy with
  | QFns v f a b =>
    unless (← isDefEq v varExpr) && (← isDefEq f fnExpr) do
      throwErrorAt modStx
        "quartz: `use` target `{modStx}` has incompatible `var`/`fn` parameters (`{subTy}`)"
    return (subE, ← instantiateMVars a, ← instantiateMVars b)
  | _ =>
    throwErrorAt modStx
      "quartz: `use` target `{modStx}` resolved to `{subTy}`, expected `QFns var fn _ _`"

private def elabQRetFnAux (fl : QFlavor) (varExpr fnExpr : Expr) (stx : Syntax)
    (expectedAB? : Option (Expr × Expr)) : TermElabM (Expr × Expr × Expr) := do
  let tag := qKindTag stx.getKind
  let (fnNameE, xId, aTy, bExp?, bodyStx) : Expr × Ident × Expr × Option Expr × Syntax ←
    if tag == "qFun" || tag == "qFunTyped" then
      let (xId, aTy, bodyStx) ← parseFunHead stx expectedAB?
      pure (mkStrLit "main", xId, aTy, expectedAB?.map (·.2), bodyStx)
    else
      let (fnNameE, xId, argTyOpt, retTyOpt, bodyStx) ←
        if tag == "qRetFnDyn" then
          pure (← elabTermSynced stx[3] (Lean.mkConst ``String),
            ⟨stx[6]⟩, stx[7], stx[9], stx[11])
        else
          let fnId : Ident := ⟨stx[1]⟩
          pure (mkStrLit fnId.getId.eraseMacroScopes.toString,
            ⟨stx[3]⟩, stx[4], stx[6], stx[8])
      let aTy ← if argTyOpt.isNone then freshQTypeMVar (expectedAB?.map (·.1))
        else
          let t ← resolveQType ⟨argTyOpt[1]⟩
          checkExpQTy argTyOpt[1] "`fn` parameter type mismatch" (expectedAB?.map (·.1)) t
          pure t
      let bExp? ← if retTyOpt.isNone then pure (expectedAB?.map (·.2))
        else
          let t ← resolveQType ⟨retTyOpt[1]⟩
          checkExpQTy retTyOpt[1] "`fn` return type mismatch" (expectedAB?.map (·.2)) t
          pure (some t)
      pure (fnNameE, xId, aTy, bExp?, bodyStx)
  let (bodyLam, bTy) ← withBoundQVar fl xId.getId (some xId) aTy fun _ =>
    elabQ true fl bodyStx bExp?
  let aTy ← instantiateMVars aTy
  let bTy ← instantiateMVars bTy
  let argHint := mkStrLit xId.getId.eraseMacroScopes.toString
  let res := mkApp7 (Lean.mkConst ``QFns.retFn) varExpr fnExpr aTy bTy fnNameE argHint bodyLam
  addTermInfo' stx res
  return (res, aTy, bTy)

private partial def elabQFns (varExpr fnExpr : Expr) (stx : Syntax)
    (expectedAB? : Option (Expr × Expr)) : TermElabM (Expr × Expr × Expr) :=
  withRef stx do
    let fl := QFlavor.firstOrder varExpr fnExpr
    let stx := unwrapQChoice stx
    if let some (_, innerStx) := extractSpliceTerm? stx then
      let aTy ← freshQTypeMVar (expectedAB?.map (·.1))
      let bTy ← freshQTypeMVar (expectedAB?.map (·.2))
      let e ← elabTermSynced innerStx (mkApp4 (Lean.mkConst ``QFns) varExpr fnExpr aTy bTy)
      return (e, ← instantiateMVars aTy, ← instantiateMVars bTy)
    match qKindTag stx.getKind with
    | "qParen" => elabQFns varExpr fnExpr stx[1] expectedAB?
    | "qUseFn" =>
      let (fId, modStx, semiOpt, contStx) : Ident × Term × Syntax × Syntax :=
        (⟨stx[1]⟩, ⟨stx[3]⟩, stx[4], stx[5])
      checkSameLineMissingSemi modStx semiOpt contStx
      let (subE, fa, fb) ← resolveUseModSubE varExpr fnExpr modStx
      let (contLam, aTy, bTy) ← withLocalDeclD fId.getId (mkApp2 fnExpr fa fb) fun fFVar => do
        addTermInfo' fId fFVar
        let (cE, aT, bT) ← elabQFns varExpr fnExpr contStx expectedAB?
        return (← mkLambdaFVars #[fFVar] cE, aT, bT)
      let res := mkApp8 (Lean.mkConst ``bindQFns) varExpr fnExpr fa fb aTy bTy subE contLam
      addTermInfo' stx res
      return (res, aTy, bTy)
    | "qLetFn" =>
      let (fId, xId, faStx) : Ident × Ident × Term := (⟨stx[2]⟩, ⟨stx[4]⟩, ⟨stx[6]⟩)
      let (fbOpt, bodyStx, semiOpt, contStx) := (stx[8], stx[10], stx[11], stx[12])
      checkSameLineMissingSemi bodyStx semiOpt contStx
      let fa ← resolveQType faStx
      let fbExp? ← if fbOpt.isNone then pure none else some <$> resolveQType ⟨fbOpt[1]⟩
      let (bodyLam, fb) ← withBoundQVar fl xId.getId (some xId) fa fun _ =>
        elabQ true fl bodyStx fbExp?
      let fb ← instantiateMVars fb
      let (contLam, aTy, bTy) ← withLocalDeclD fId.getId (mkApp2 fnExpr fa fb) fun fFVar => do
        addTermInfo' fId fFVar
        let (cE, aT, bT) ← elabQFns varExpr fnExpr contStx expectedAB?
        return (← mkLambdaFVars #[fFVar] cE, aT, bT)
      let fnHint := mkStrLit fId.getId.eraseMacroScopes.toString
      let argHint := mkStrLit xId.getId.eraseMacroScopes.toString
      let res := mkApp10 (Lean.mkConst ``QFns.letFn) varExpr fnExpr aTy bTy fa fb fnHint argHint
        bodyLam contLam
      addTermInfo' stx res
      return (res, aTy, bTy)
    | "qRetFn" | "qRetFnDyn" | "qFun" | "qFunTyped" =>
      elabQRetFnAux fl varExpr fnExpr stx expectedAB?
    | _ =>
      errAt stx
        "quartz: expected `let fn ...`, `fn name(x) := ...`, `fun x => ...`, or `$k` for `QFns`"

@[term_elab quartzTerm]
public def elabQuartzTerm : TermElab := fun stx expectedType? => do
  match stx with
  | `(quartzTerm| (quartz| $body:qterm )) =>
    Term.synthesizeSyntheticMVars (postpone := .yes)
    let (fl, mode, expQTy?, expFn?) ← detectTarget body expectedType?
    Term.synthesizeSyntheticMVars (postpone := .yes)
    let res ← match mode with
      | .fn => elabQFn fl.var body expFn?
      | .fns =>
        let (v, f) ← ensureFirstOrderFlavor fl
        pure (← elabQFns v f body expFn?).1
      | .expr => return (← elabQ false fl body expQTy?).1
      | .eexpr => return (← elabQ true fl body expQTy?).1
    if let some exp := expectedType? then
      let _ ← isDefEq (← inferType res) exp
    return res
  | _ => throwUnsupportedSyntax

end LeanQbe.T.Examples.Quartz.Elab

end
