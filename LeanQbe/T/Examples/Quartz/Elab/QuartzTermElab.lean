/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public meta import Lean
public meta import LeanQbe.T.Examples.Quartz.Syntax
import Lean.Data.Options

/-!
# Lean-like Surface Syntax, Elaborator & Delaborator for Quartz (`(quartz| ...)`)

Provides an idiomatic Lean-like syntax category `qterm` embedded under `(quartz| ...)` with:
- Unified elaboration into first-order (`QExpr`/`QEExpr`), higher-order (`QFnExpr`/`QFnEExpr`),
  and modular function (`QFn`) Quartz AST terms, guided by expected type or local context.
- Lean-matching constructs: `let x := e1; e2` (also layout/newline and optional `: T`),
  `if c then t else f` (and `else if` chains), `match s with | ... => ...` (sum `inl`/`inr`,
  booleans, bit-patterns, and `quartz_enum!` variants), tuples `(e1, e2, ...)` and projections
  `.1`/`.2`/`.2.1`, struct field access `s.f`, struct updates `{ s with f := v, ... }`,
  struct literals `{ f1 := e1, ... }`, array indexing `arr[i]` and updates `arr[i := v]`,
  bit slicing `e[hi:lo]` and extraction `e[i]`, Lean BitVec/Bool operators (`+`, `-`, `*`,
  `&&&`, `|||`, `^^^`, `<<<`, `>>>`, `.>>>`, `~~~`, `&&`, `||`, `!`, `==`, `!=`, `<`, `<=`,
  `>`, `>=`, `.<`, `.<=`, `.>`, `.>=`, MSB-first `++` matching `BitVec.append`), function calls,
  and lambdas `fun x => ...`.
- Quasi-quoting splicing via `$e` and `$(e)` (including nested `(quartz| ... $(...) ...)`).
- Localized source-span diagnostics (`withRef` / `throwErrorAt`) on every subterm.
- Round-tripping delaborators (`@[app_delab ...]`) controlled by `pp.quartz` (default `true`),
  falling back cleanly to `$e` / `$(e)` for opaque Lean variables and expressions.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Quartz.Elab

register_option pp.quartz : Bool := {
  defValue := true
  descr := "(pretty printer) display Quartz AST terms in `(quartz| ...)` notation"
}

/-- Unified Lean-like surface syntax category for Quartz expressions and bodies. -/
declare_syntax_cat qterm (behavior := both)

/-- Pattern syntax for `match` arms inside `(quartz| ...)`. -/
declare_syntax_cat qpat (behavior := both)

/-- Field assignment `f := e` or `f1.f2 := e` inside Quartz struct literals and updates. -/
declare_syntax_cat qfieldAssign

/-- Single `match` arm `| pat => body` inside `(quartz| ...)`. -/
declare_syntax_cat qmatchArm

/-- Entry point for Lean-like Quartz terms (both `(quartz|let ...)` and `(quartz| ...)`). -/
syntax:max (name := quartzTerm) "(quartz|" ppHardSpace qterm ")" : term

/-! ### `qpat`, `qfieldAssign`, and `qmatchArm` Rules -/

syntax (name := qPatWild) "_" : qpat
syntax (name := qPatTrue) (priority := high) &"true" : qpat
syntax (name := qPatFalse) (priority := high) &"false" : qpat
syntax (name := qPatBv) num noWs "#" noWs num : qpat
syntax (name := qPatInl) (priority := high) &"inl" ppSpace ident : qpat
syntax (name := qPatDotInl) (priority := high) ".inl" ppSpace ident : qpat
syntax (name := qPatLeft) (priority := high) &"left" ppSpace ident : qpat
syntax (name := qPatInr) (priority := high) &"inr" ppSpace ident : qpat
syntax (name := qPatDotInr) (priority := high) ".inr" ppSpace ident : qpat
syntax (name := qPatRight) (priority := high) &"right" ppSpace ident : qpat
syntax (name := qPatEnum) (priority := low) ident : qpat

syntax (name := qFieldAssignStx) ident ppHardSpace ":=" ppHardSpace qterm : qfieldAssign

syntax (name := qMatchArmStx) "| " qpat " => " qterm:10 : qmatchArm

/-! ### `qterm` Atomic & Compound Primary Rules (`max`) -/

syntax:max (name := qUnit) "(" ")" : qterm
syntax:max (name := qParen) ppGroup("(" qterm ")") : qterm
syntax:max (name := qTuple) ppGroup("(" qterm ", " sepBy1(qterm, ", ") ")") : qterm
syntax:max (name := qTrue) (priority := high) &"true" : qterm
syntax:max (name := qFalse) (priority := high) &"false" : qterm
syntax:max (name := qBvLit) num noWs "#" noWs num : qterm
syntax:max (name := qBvLitIdent) num noWs "#" noWs ident : qterm
syntax:max (name := qBvLitParen) num noWs "#" noWs "(" term ")" : qterm
syntax:max (name := qConst) (priority := high) &"const" noWs "(" term ")" : qterm
syntax:max (name := qZext) (priority := high) &"zext" noWs "(" term ", " qterm ")" : qterm
syntax:max (name := qSext) (priority := high) &"sext" noWs "(" term ", " qterm ")" : qterm
syntax:max (name := qSliceFn) (priority := high)
  &"slice" noWs "(" qterm ", " term ", " term ")" : qterm
syntax:max (name := qMulFn) (priority := high)
  &"mul" noWs "(" term ", " qterm ", " qterm ")" : qterm
syntax:max (name := qSpliceTerm) ppGroup("$" noWs "(" term ")") : qterm
syntax:max (name := qSpliceIdent) "$" noWs ident : qterm
syntax:max (name := qStructUpd)
  ppGroup("{" ppHardSpace qterm ppHardSpace "with" ppHardSpace
    sepBy1(qfieldAssign, ", ") ppHardSpace "}") : qterm
syntax:max (name := qStructLit)
  ppGroup("{" sepBy(qfieldAssign, ", ") (" : " term)? "}") : qterm
syntax:max (name := qIdent) (priority := low) ident : qterm

/-! ### Postfix Rules (`90`) -/

syntax:90 (name := qCallExpr) qterm:90 noWs "(" sepBy1(qterm, ", ") ")" : qterm
syntax:90 (name := qProjNum) qterm:90 "." noWs num : qterm
syntax:90 (name := qProjSci) qterm:90 "." noWs scientific : qterm
syntax:90 (name := qProjField) qterm:90 "." noWs ident : qterm
syntax:90 (name := qSliceRange) qterm:90 "[" term ":" term "]" : qterm
syntax:90 (name := qIndexNum) qterm:90 "[" num "]" : qterm
syntax:90 (name := qArrayUpd) qterm:90 "[" qterm " := " qterm "]" : qterm
syntax:90 (name := qIndex) qterm:90 "[" qterm "]" : qterm

/-! ### Prefix Unary Rules (`85`) -/

syntax:85 (name := qNeg) "-" qterm:85 : qterm
syntax:85 (name := qBitNot) "~~~" qterm:85 : qterm
syntax:85 (name := qBoolNot) "!" qterm:85 : qterm
syntax:85 (name := qInl) (priority := high) &"inl" ppSpace qterm:85 : qterm
syntax:85 (name := qInr) (priority := high) &"inr" ppSpace qterm:85 : qterm

/-! ### Binary Operators (Lean-Matching Precedences) -/

syntax:75 (name := qShl) qterm:75 ppHardSpace "<<<" ppHardSpace qterm:76 : qterm
syntax:75 (name := qShr) qterm:75 ppHardSpace ">>>" ppHardSpace qterm:76 : qterm
syntax:75 (name := qSrs) qterm:75 ppHardSpace ".>>>" ppHardSpace qterm:76 : qterm

syntax:70 (name := qMul) qterm:70 ppHardSpace "*" ppHardSpace qterm:71 : qterm

syntax:65 (name := qAdd) qterm:65 ppHardSpace "+" ppHardSpace qterm:66 : qterm
syntax:65 (name := qSub) qterm:65 ppHardSpace "-" ppHardSpace qterm:66 : qterm
syntax:65 (name := qAppend) qterm:66 ppHardSpace "++" ppHardSpace qterm:65 : qterm

syntax:60 (name := qBitAnd) qterm:60 ppHardSpace "&&&" ppHardSpace qterm:61 : qterm
syntax:58 (name := qBitXor) qterm:58 ppHardSpace "^^^" ppHardSpace qterm:59 : qterm
syntax:55 (name := qBitOr) qterm:55 ppHardSpace "|||" ppHardSpace qterm:56 : qterm

syntax:50 (name := qEq) qterm:51 ppHardSpace "==" ppHardSpace qterm:51 : qterm
syntax:50 (name := qNe) qterm:51 ppHardSpace "!=" ppHardSpace qterm:51 : qterm
syntax:50 (name := qLt) qterm:51 ppHardSpace "<" ppHardSpace qterm:51 : qterm
syntax:50 (name := qLe) qterm:51 ppHardSpace "<=" ppHardSpace qterm:51 : qterm
syntax:50 (name := qGt) qterm:51 ppHardSpace ">" ppHardSpace qterm:51 : qterm
syntax:50 (name := qGe) qterm:51 ppHardSpace ">=" ppHardSpace qterm:51 : qterm
syntax:50 (name := qSlt) qterm:51 ppHardSpace ".<" ppHardSpace qterm:51 : qterm
syntax:50 (name := qSle) qterm:51 ppHardSpace ".<=" ppHardSpace qterm:51 : qterm
syntax:50 (name := qSgt) qterm:51 ppHardSpace ".>" ppHardSpace qterm:51 : qterm
syntax:50 (name := qSge) qterm:51 ppHardSpace ".>=" ppHardSpace qterm:51 : qterm

syntax:35 (name := qBoolAnd) qterm:36 ppHardSpace "&&" ppHardSpace qterm:35 : qterm
syntax:30 (name := qBoolOr) qterm:31 ppHardSpace "||" ppHardSpace qterm:30 : qterm

/-! ### Control Flow & Binders (`10`) -/

syntax:10 (name := qIte)
  ppGroup("if" ppHardSpace qterm ppHardSpace "then" ppHardSpace qterm ppSpace
    "else" ppHardSpace qterm:10) : qterm

syntax:10 (name := qLet)
  ppAllowUngrouped "let" ppHardSpace ident (" : " term)? ppHardSpace ":=" ppHardSpace qterm ";"?
    ppLine qterm:10 : qterm

syntax:10 (name := qFun)
  ppGroup("fun" ppHardSpace ident ppHardSpace "=>" ppSpace qterm:10) : qterm

syntax:10 (name := qFunTyped)
  ppGroup("fun" ppHardSpace "(" ident " : " term ")" ppHardSpace "=>" ppSpace qterm:10) : qterm

syntax:10 (name := qMatch)
  ppGroup("match " qterm " with" (ppLine qmatchArm)+) : qterm

end LeanQbe.T.Examples.Quartz.Elab

end

public meta section

namespace LeanQbe.T.Examples.Quartz.Elab

open Lean Meta Elab Term PrettyPrinter Delaborator SubExpr

/-! ## 1. Flavor & AST Builder Helpers -/

private inductive QFlavor where
  | firstOrder (var fn : Expr)
  | higherOrder (var : Expr)

private inductive QMode where
  | expr
  | eexpr
  | fn
  deriving BEq

private def QFlavor.var : QFlavor → Expr
  | .firstOrder v _ => v
  | .higherOrder v => v

private def QFlavor.exprTy (fl : QFlavor) (t : Expr) : Expr :=
  match fl with
  | .firstOrder v f => mkApp3 (mkConst ``QExpr) v f t
  | .higherOrder v => mkApp2 (mkConst ``QFnExpr) v t

private def QFlavor.eexprTy (fl : QFlavor) (t : Expr) : Expr :=
  match fl with
  | .firstOrder v f => mkApp3 (mkConst ``QEExpr) v f t
  | .higherOrder v => mkApp2 (mkConst ``QFnEExpr) v t

private def QFlavor.fnTy (fl : QFlavor) (a b : Expr) : Expr :=
  match fl with
  | .firstOrder _ f => mkApp2 f a b
  | .higherOrder v => mkApp3 (mkConst ``QFn) v a b

private def QFlavor.mkConst (fl : QFlavor) (t c : Expr) : Expr :=
  match fl with
  | .firstOrder v f => mkApp4 (Lean.mkConst ``QExpr.const) v f t c
  | .higherOrder v => mkApp3 (Lean.mkConst ``QFnExpr.const) v t c

private def QFlavor.mkVar (fl : QFlavor) (t x : Expr) : Expr :=
  match fl with
  | .firstOrder v f => mkApp4 (Lean.mkConst ``QExpr.var) v f t x
  | .higherOrder v => mkApp3 (Lean.mkConst ``QFnExpr.var) v t x

private def QFlavor.mkGet (fl : QFlavor) (t p r idx : Expr) : Expr :=
  match fl with
  | .firstOrder v f => mkApp6 (Lean.mkConst ``QExpr.get) v f t p r idx
  | .higherOrder v => mkApp5 (Lean.mkConst ``QFnExpr.get) v t p r idx

private def QFlavor.mkUnop (fl : QFlavor) (t1 t op e1 : Expr) : Expr :=
  match fl with
  | .firstOrder v f => mkApp6 (Lean.mkConst ``QExpr.unop) v f t1 t op e1
  | .higherOrder v => mkApp5 (Lean.mkConst ``QFnExpr.unop) v t1 t op e1

private def QFlavor.mkBinop (fl : QFlavor) (t1 t2 t op e1 e2 : Expr) : Expr :=
  match fl with
  | .firstOrder v f => mkApp8 (Lean.mkConst ``QExpr.binop) v f t1 t2 t op e1 e2
  | .higherOrder v => mkApp7 (Lean.mkConst ``QFnExpr.binop) v t1 t2 t op e1 e2

private def QFlavor.mkIteExpr (fl : QFlavor) (t c a b : Expr) : Expr :=
  match fl with
  | .firstOrder v f => mkApp6 (Lean.mkConst ``QExpr.ite) v f t c a b
  | .higherOrder v => mkApp5 (Lean.mkConst ``QFnExpr.ite) v t c a b

private def QFlavor.mkCall (fl : QFlavor) (a t f arg : Expr) : Expr :=
  match fl with
  | .firstOrder v fn => mkApp6 (Lean.mkConst ``QExpr.call) v fn a t f arg
  | .higherOrder v => mkApp5 (Lean.mkConst ``QFnExpr.call) v a t f arg

private def QFlavor.mkTt (fl : QFlavor) : Expr :=
  match fl with
  | .firstOrder v f => mkApp2 (Lean.mkConst ``QExpr.tt) v f
  | .higherOrder v => mkApp (Lean.mkConst ``QFnExpr.tt) v

private def QFlavor.mkBTrue (fl : QFlavor) : Expr :=
  match fl with
  | .firstOrder v f => mkApp2 (Lean.mkConst ``QExpr.btrue) v f
  | .higherOrder v => mkApp (Lean.mkConst ``QFnExpr.btrue) v

private def QFlavor.mkBFalse (fl : QFlavor) : Expr :=
  match fl with
  | .firstOrder v f => mkApp2 (Lean.mkConst ``QExpr.bfalse) v f
  | .higherOrder v => mkApp (Lean.mkConst ``QFnExpr.bfalse) v

private def QFlavor.mkRet (fl : QFlavor) (t e : Expr) : Expr :=
  match fl with
  | .firstOrder v f => mkApp4 (Lean.mkConst ``QEExpr.ret) v f t e
  | .higherOrder v => mkApp3 (Lean.mkConst ``QFnEExpr.ret) v t e

private def QFlavor.mkLetE (fl : QFlavor) (hint tx t a body : Expr) : Expr :=
  match fl with
  | .firstOrder v f => mkApp7 (Lean.mkConst ``QEExpr.letE) v f hint tx t a body
  | .higherOrder v => mkApp6 (Lean.mkConst ``QFnEExpr.letE) v hint tx t a body

private def QFlavor.mkBind (fl : QFlavor) (hint tx t a body : Expr) : Expr :=
  match fl with
  | .firstOrder v f => mkApp7 (Lean.mkConst ``QEExpr.bind) v f hint tx t a body
  | .higherOrder v => mkApp6 (Lean.mkConst ``QFnEExpr.bind) v hint tx t a body

private def QFlavor.mkIteEExpr (fl : QFlavor) (t c a b : Expr) : Expr :=
  match fl with
  | .firstOrder v f => mkApp6 (Lean.mkConst ``QEExpr.ite) v f t c a b
  | .higherOrder v => mkApp5 (Lean.mkConst ``QFnEExpr.ite) v t c a b

private def QFlavor.mkCase (fl : QFlavor) (l r t scrut onL onR : Expr) : Expr :=
  match fl with
  | .firstOrder v f => mkApp8 (Lean.mkConst ``QEExpr.case) v f l r t scrut onL onR
  | .higherOrder v => mkApp7 (Lean.mkConst ``QFnEExpr.case) v l r t scrut onL onR

private def QFlavor.mkUpd (fl : QFlavor) (t p idx s v : Expr) : Expr :=
  match fl with
  | .firstOrder var fn => mkApp7 (Lean.mkConst ``QEExpr.upd) var fn t p idx s v
  | .higherOrder var => mkApp6 (Lean.mkConst ``QFnEExpr.upd) var t p idx s v

/-! ## 2. Type & Struct Path Helpers with Exact Spans -/

private def qFieldElemTyExpr : Expr :=
  mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``String) (mkConst ``QType)

private def mkQStructListExprQ (elems : List (Expr × Expr)) : Expr :=
  elems.foldr
    (fun (nmE, tyE) acc =>
      let pairE := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero])
        (mkConst ``String) (mkConst ``QType) nmE tyE
      mkApp3 (mkConst ``List.cons [Level.zero]) qFieldElemTyExpr pairE acc)
    (mkApp (mkConst ``List.nil [Level.zero]) qFieldElemTyExpr)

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
      let rest ← unpackQStructListAt ref tl
      return (nm, nmE, tyE) :: rest
    | _ => throwErrorAt ref "quartz: expected `(String × QType)` struct field entry, got `{hd}`"
  | _ => throwErrorAt ref "quartz: expected concrete `QStruct` field list, got `{e}`"

private partial def buildStructPathAt (ref : Syntax) (structTy : Expr)
    (fieldNames : List String) : MetaM (Expr × Expr) := withoutExporting do
  match fieldNames with
  | [] => return (mkConst ``QPath.hole, structTy)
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
          let snStr := match snExpr with
            | .lit (.strVal s) => s
            | _ => toString snExpr
          throwErrorAt ref
            "quartz: struct `{snStr}` has no field `{fname}` (available: {avail})"
        | (nm, nmE, fTy) :: tail =>
          if nm == fname then
            return (pfx.reverse, nmE, fTy, tail.map fun (_, n, t) => (n, t))
          else
            splitFields ((nmE, fTy) :: pfx) tail
      let (pfxList, nmE, fieldTy, sfxList) ← splitFields [] fields
      let (innerPath, leafTy) ← buildStructPathAt ref fieldTy rest
      let pathExpr := mkApp5 (mkConst ``QPath.struct)
        snExpr (mkQStructListExprQ pfxList) nmE innerPath (mkQStructListExprQ sfxList)
      return (pathExpr, leafTy)
    | _ =>
      throwErrorAt ref
        "quartz: cannot access field `{fname}` on non-struct Quartz type `{tyW}`"

private def ensureQTypeEq (ref : Syntax) (ctx : String) (expected actual : Expr) :
    TermElabM Unit := do
  unless ← isDefEq expected actual do
    let exp ← instantiateMVars expected
    let act ← instantiateMVars actual
    throwErrorAt ref "quartz: {ctx}: expected `{exp}`, got `{act}`"

private def expectBitsType (ref : Syntax) (ctx : String) (ty : Expr) : TermElabM Expr := do
  let tyW ← whnf (← instantiateMVars ty)
  match_expr tyW with
  | QType.bits n => return n
  | _ =>
    if tyW.isMVar then
      let n ← mkFreshExprMVar (some (mkConst ``Nat))
      let _ ← isDefEq tyW (mkApp (mkConst ``QType.bits) n)
      return n
    throwErrorAt ref "quartz: {ctx} expects bitvector type `QType.bits _`, got `{tyW}`"

private def expectBoolType (ref : Syntax) (ctx : String) (ty : Expr) : TermElabM Unit :=
  ensureQTypeEq ref ctx (mkConst ``QType.bool) ty

private def evalStaticNat? (e : Expr) : MetaM (Option Nat) := do
  let e ← whnf (← instantiateMVars e)
  match_expr e with
  | OfNat.ofNat _ n _ => return n.rawNatLit?
  | _ => return e.rawNatLit?

private def mkBitVecLitExpr (wExpr vExpr : Expr) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) wExpr vExpr

private def resolveQType (stx : Term) : TermElabM Expr :=
  withRef stx do
    let e ← elabTermEnsuringType stx (mkConst ``QType)
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e

private def checkSameLineMissingSemi (valStx semiOpt bodyStx : Syntax) : TermElabM Unit := do
  if semiOpt.isNone then
    let fm ← getFileMap
    if let (some endPos, some startPos) := (valStx.getTailPos?, bodyStx.getPos?) then
      if (fm.toPosition endPos).line == (fm.toPosition startPos).line then
        throwErrorAt bodyStx "quartz: expected `;` or newline after `let` binding value"

private partial def isExtendedStx (stx : Syntax) : Bool :=
  match stx.getKind with
  | ``qLet | ``qStructUpd | ``qStructLit | ``qArrayUpd => true
  | ``qParen => isExtendedStx stx[1]
  | ``qIte => isExtendedStx stx[3] || isExtendedStx stx[5]
  | ``qMatch =>
    let arms := stx[3].getArgs
    arms.any fun arm =>
      let patKind := arm[1].getKind
      patKind == ``qPatInl || patKind == ``qPatDotInl || patKind == ``qPatLeft ||
      patKind == ``qPatInr || patKind == ``qPatDotInr || patKind == ``qPatRight ||
      isExtendedStx arm[3]
  | _ => false

private def findLocalVarDecl? (nameStr : String) : TermElabM (Option LocalDecl) := do
  let lctx ← getLCtx
  let mut found : Option LocalDecl := none
  for ldecl in lctx do
    if !ldecl.isImplementationDetail then
      if ldecl.userName.eraseMacroScopes.toString == nameStr then
        found := some ldecl
  return found

private def matchVarApp? (varExpr ty : Expr) : MetaM (Option Expr) := do
  let ty ← instantiateMVars ty
  match ty with
  | .app fn arg =>
    if ← isDefEq fn varExpr then return some arg
    else return none
  | _ => return none

private def findEnumConst? (id : Ident) : TermElabM (Option (Expr × Expr)) := do
  let env ← getEnv
  let raw := id.getId.eraseMacroScopes
  let resolved? ←
    try
      let nm ← resolveGlobalConstNoOverload id
      pure (some nm)
    catch _ => pure none
  let some ctorName := resolved? | return none
  let .str typeName _ := ctorName | return none
  let qtypeNm := Name.str typeName "qtype"
  let toQNm := Name.str typeName "toQ"
  let findNm (nm : Name) : Option Name :=
    if env.contains nm then some nm
    else
      let priv := mkPrivateName env nm
      if env.contains priv then some priv else none
  let (some qt, some tq) := (findNm qtypeNm, findNm toQNm) | return none
  let _ := raw
  return some (mkConst qt, mkApp (mkConst tq) (mkConst ctorName))

private def unwrapQChoice (stx : Syntax) : Syntax :=
  if stx.isOfKind choiceKind then
    match stx.getArgs.find? (fun a => a.getKind == ``qIndex) with
    | some idx => idx
    | none =>
      match stx.getArgs.find? (fun a => a.getKind != ``qIndexNum) with
      | some alt => alt
      | none => stx[0]
  else stx

private def extractSpliceTerm? (stx : Syntax) : Option (Bool × Syntax) :=
  let stx := unwrapQChoice stx
  if stx.isAntiquot then
    let inner := stx.getAntiquotTerm
    some (inner.isIdent, inner)
  else if stx.getKind == ``qSpliceIdent then
    some (true, stx[1])
  else if stx.getKind == ``qSpliceTerm then
    some (false, stx[2])
  else none

private def detectFlavorFromLCtx : TermElabM QFlavor := do
  let varSort := Expr.forallE `t (Lean.mkConst ``QType) (.sort 1) .default
  let fnSort := Expr.forallE `a (Lean.mkConst ``QType)
    (Expr.forallE `b (Lean.mkConst ``QType) (.sort 1) .default) .default
  let lctx ← getLCtx
  let mut varCand? : Option Expr := none
  let mut fnCand? : Option Expr := none
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    let tyW ← whnf ty
    match_expr tyW with
    | QExpr v f _ => return .firstOrder v f
    | QEExpr v f _ => return .firstOrder v f
    | QFnExpr v _ => varCand? := some v
    | QFnEExpr v _ => varCand? := some v
    | QFn v _ _ => varCand? := some v
    | _ =>
      if tyW.isForall then
        if ← isDefEq tyW varSort then
          varCand? := some (Expr.fvar ldecl.fvarId)
        else if ← isDefEq tyW fnSort then
          fnCand? := some (Expr.fvar ldecl.fvarId)
      else if let .app v arg := tyW then
        let argTy ← try inferType arg catch _ => pure (Lean.mkConst ``Unit)
        if argTy.isConstOf ``QType then
          varCand? := some v
  match varCand?, fnCand? with
  | some v, some f => return .firstOrder v f
  | some v, none => return .higherOrder v
  | none, _ =>
    let v ← mkFreshExprMVar (some varSort)
    return .higherOrder v

private def detectTarget (bodyStx : Syntax) (expectedType? : Option Expr) :
    TermElabM (QFlavor × QMode × Option Expr × Option (Expr × Expr)) := do
  if let some exp := expectedType? then
    let exp ← instantiateMVars exp
    let expW ← whnf exp
    match_expr expW with
    | QExpr v f t => return (.firstOrder v f, .expr, some t, none)
    | QEExpr v f t => return (.firstOrder v f, .eexpr, some t, none)
    | QFnExpr v t => return (.higherOrder v, .expr, some t, none)
    | QFnEExpr v t => return (.higherOrder v, .eexpr, some t, none)
    | QFn v a b => return (.higherOrder v, .fn, none, some (a, b))
    | _ => pure ()
  let fl ← detectFlavorFromLCtx
  let k := bodyStx.getKind
  if k == ``qFun || k == ``qFunTyped then
    return (.higherOrder fl.var, .fn, none, none)
  let mode := if isExtendedStx bodyStx then .eexpr else .expr
  return (fl, mode, none, none)

private def isQuartzExprType? (ty : Expr) : MetaM (Option (Bool × Expr)) := do
  let tyW ← whnf (← instantiateMVars ty)
  match_expr tyW with
  | QExpr _ _ t => return some (false, t)
  | QFnExpr _ t => return some (false, t)
  | QEExpr _ _ t => return some (true, t)
  | QFnEExpr _ t => return some (true, t)
  | _ => return none

/-! ## 3. Core `TermElabM` Recursive Elaborator (`elabQExpr`, `elabQEExpr`, `elabQFn`) -/

private def mkPairPath (ref : Syntax) (idx : Nat) (pairTy : Expr) :
    TermElabM (Expr × Expr) := do
  let tyW ← whnf (← instantiateMVars pairTy)
  match_expr tyW with
  | QType.pair a b =>
    if idx == 1 then
      return (mkApp2 (mkConst ``QPath.pairL) (mkConst ``QPath.hole) b, a)
    else if idx == 2 then
      return (mkApp2 (mkConst ``QPath.pairR) a (mkConst ``QPath.hole), b)
    else
      throwErrorAt ref "quartz: pair projection must be `.1` or `.2`, got `.{idx}`"
  | _ =>
    if tyW.isMVar then
      let a ← mkFreshExprMVar (some (mkConst ``QType))
      let b ← mkFreshExprMVar (some (mkConst ``QType))
      let _ ← isDefEq tyW (mkApp2 (mkConst ``QType.pair) a b)
      if idx == 1 then
        return (mkApp2 (mkConst ``QPath.pairL) (mkConst ``QPath.hole) b, a)
      else if idx == 2 then
        return (mkApp2 (mkConst ``QPath.pairR) a (mkConst ``QPath.hole), b)
      else
        throwErrorAt ref "quartz: pair projection must be `.1` or `.2`, got `.{idx}`"
    throwErrorAt ref "quartz: cannot project `.{idx}` from non-pair Quartz type `{tyW}`"

private def projectStructChain (fl : QFlavor) (ref : Syntax) (base : Expr) (baseTy : Expr)
    (fields : List String) : TermElabM (Expr × Expr) := do
  let mut cur := base
  let mut curTy := baseTy
  for fname in fields do
    let (path, leafTy) ← buildStructPathAt ref curTy [fname]
    cur := fl.mkGet leafTy path cur fl.mkTt
    curTy := leafTy
  return (cur, curTy)

private partial def needsExpectedQTy (stx : Syntax) : Bool :=
  let stx := unwrapQChoice stx
  if (extractSpliceTerm? stx).isSome then true
  else
    match stx.getKind with
    | ``qConst | ``qStructLit | ``qInl | ``qInr | ``qMul => true
    | ``qParen => needsExpectedQTy stx[1]
    | _ => false

private def mkBinopMeta (k : SyntaxNodeKind) : Option (String × Name × Bool × Option QCompare) :=
  match k with
  | ``qAdd => some ("+", ``QBinop.add, false, none)
  | ``qSub => some ("-", ``QBinop.sub, false, none)
  | ``qBitAnd => some ("&&&", ``QBinop.and, false, none)
  | ``qBitXor => some ("^^^", ``QBinop.xor, false, none)
  | ``qBitOr => some ("|||", ``QBinop.or, false, none)
  | ``qShl => some ("<<<", ``QBinop.slu, false, none)
  | ``qShr => some (">>>", ``QBinop.sru, false, none)
  | ``qSrs => some (".>>>", ``QBinop.srs, false, none)
  | ``qEq => some ("==", ``QBinop.eqBits, false, none)
  | ``qLt => some ("<", ``QBinop.compare, false, some .lt)
  | ``qLe => some ("<=", ``QBinop.compare, false, some .le)
  | ``qGt => some (">", ``QBinop.compare, false, some .gt)
  | ``qGe => some (">=", ``QBinop.compare, false, some .ge)
  | ``qSlt => some (".<", ``QBinop.compare, true, some .lt)
  | ``qSle => some (".<=", ``QBinop.compare, true, some .le)
  | ``qSgt => some (".>", ``QBinop.compare, true, some .gt)
  | ``qSge => some (".>=", ``QBinop.compare, true, some .ge)
  | _ => none

private def mkCompareExpr (signed : Bool) (cmp : QCompare) (w : Expr) : Expr :=
  let sE := Lean.mkConst (if signed then ``Bool.true else ``Bool.false)
  let cE := Lean.mkConst <| match cmp with
    | .lt => ``QCompare.lt
    | .le => ``QCompare.le
    | .gt => ``QCompare.gt
    | .ge => ``QCompare.ge
  mkApp3 (Lean.mkConst ``QBinop.compare) sE cE w

private def elabPatternBits (pat : Syntax) (scrutW : Expr) : TermElabM (Option Expr) := do
  match pat.getKind with
  | ``qPatWild => return none
  | ``qPatTrue =>
    ensureQTypeEq pat "pattern `true`" (mkConst ``QType.bool) (mkApp (mkConst ``QType.bits) scrutW)
    return some (mkBitVecLitExpr (mkNatLit 1) (mkNatLit 1))
  | ``qPatFalse =>
    ensureQTypeEq pat "pattern `false`" (mkConst ``QType.bool) (mkApp (mkConst ``QType.bits) scrutW)
    return some (mkBitVecLitExpr (mkNatLit 1) (mkNatLit 0))
  | ``qPatBv =>
    let vLit : TSyntax `num := ⟨pat[0]⟩
    let wLit : TSyntax `num := ⟨pat[2]⟩
    let wE := mkNatLit wLit.getNat
    ensureQTypeEq pat "bitvector pattern width mismatch"
      (mkApp (mkConst ``QType.bits) scrutW) (mkApp (mkConst ``QType.bits) wE)
    return some (mkBitVecLitExpr wE (mkNatLit vLit.getNat))
  | ``qPatEnum =>
    let id : Ident := ⟨pat[0]⟩
    let some (eQTy, eVal) ← findEnumConst? id
      | throwErrorAt id "quartz: unknown enum pattern `{id.getId}`"
    ensureQTypeEq id "enum pattern width mismatch" (mkApp (mkConst ``QType.bits) scrutW) eQTy
    return some eVal
  | _ =>
    throwErrorAt pat "quartz: invalid bitvector match pattern"

private def isSumPatKind (k : SyntaxNodeKind) : Bool :=
  k == ``qPatInl || k == ``qPatDotInl || k == ``qPatLeft ||
  k == ``qPatInr || k == ``qPatDotInr || k == ``qPatRight

private def isInlPatKind (k : SyntaxNodeKind) : Bool :=
  k == ``qPatInl || k == ``qPatDotInl || k == ``qPatLeft

private def tryElabSpliceAs (tStx : Syntax) (expLeanTy : Expr) : TermElabM (Option Expr) := do
  let saved ← saveState
  let initMsgs ← Core.getMessageLog
  Core.setMessageLog {}
  try
    let e ← withRef tStx do
      let e ← elabTermEnsuringType tStx expLeanTy
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    let newMsgs ← Core.getMessageLog
    if newMsgs.hasErrors || e.hasSorry then
      restoreState saved
      return none
    Core.setMessageLog (initMsgs ++ newMsgs)
    return some e
  catch _ =>
    restoreState saved
    return none

mutual

private partial def elabQTupleElems (fl : QFlavor) (elems : List Syntax)
    (expectedQTy? : Option Expr) : TermElabM (Expr × Expr) := do
  match elems with
  | [] => return (fl.mkTt, mkConst ``QType.unit)
  | [e] => elabQExpr fl e expectedQTy?
  | e :: rest =>
    let (expA?, expB?) ← match expectedQTy? with
      | some exp =>
        let expW ← whnf (← instantiateMVars exp)
        match_expr expW with
        | QType.pair a b => pure (some a, some b)
        | _ => pure (none, none)
      | none => pure (none, none)
    let (aExpr, aTy) ← elabQExpr fl e expA?
    let (bExpr, bTy) ← elabQTupleElems fl rest expB?
    let pairTy := mkApp2 (mkConst ``QType.pair) aTy bTy
    let op := mkApp2 (mkConst ``QBinop.mkPair) aTy bTy
    let res := fl.mkBinop aTy bTy pairTy op aExpr bExpr
    if let some exp := expectedQTy? then
      ensureQTypeEq e "tuple type mismatch" exp pairTy
    return (res, pairTy)

private partial def elabQExpr (fl : QFlavor) (stx : Syntax)
    (expectedQTy? : Option Expr) : TermElabM (Expr × Expr) :=
  withRef stx do
    let (res, ty) ← elabQExprCore fl stx expectedQTy?
    addTermInfo' stx res
    return (res, ty)

private partial def elabQExprCore (fl : QFlavor) (stx : Syntax)
    (expectedQTy? : Option Expr) : TermElabM (Expr × Expr) := do
  let stx := unwrapQChoice stx
  if let some (isId, innerStx) := extractSpliceTerm? stx then
    let expTy ← expectedQTy?.getDM (mkFreshExprMVar (some (Lean.mkConst ``QType)))
    if isId then
      let id : Ident := ⟨innerStx⟩
      let raw := id.getId.eraseMacroScopes
      let comps := raw.components.map Name.toString
      if comps.length ≥ 2 then
        if let some ldecl ← findLocalVarDecl? comps.head! then
          if let some (false, structTy) ← isQuartzExprType? ldecl.type then
            let (res, leafTy) ←
              projectStructChain fl id (Expr.fvar ldecl.fvarId) structTy comps.tail!
            if let some exp := expectedQTy? then
              ensureQTypeEq id "spliced field projection" exp leafTy
            return (res, leafTy)
    let e ← withRef innerStx do
      let e ← elabTermEnsuringType innerStx (fl.exprTy expTy)
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    return (e, ← instantiateMVars expTy)
  let k := stx.getKind
  -- Reject extended-only constructs with crisp localized messages
  if k == ``qLet then
    throwErrorAt stx[0]
      "quartz: `let` requires an extended Quartz expression (`QEExpr` or `QFnEExpr`)"
  if k == ``qStructUpd then
    throwErrorAt stx
      "quartz: struct update requires an extended Quartz expression (`QEExpr` or `QFnEExpr`)"
  if k == ``qStructLit then
    throwErrorAt stx
      "quartz: struct literal requires an extended Quartz expression (`QEExpr` or `QFnEExpr`)"
  if k == ``qArrayUpd then
    throwErrorAt stx
      "quartz: array update requires an extended Quartz expression (`QEExpr` or `QFnEExpr`)"
  if k == ``qFun || k == ``qFunTyped then
    throwErrorAt stx[0]
      "quartz: `fun` requires a Quartz function type (`QFn`), not `QExpr`/`QFnExpr`"
  -- Uniform bitvector binary operators
  if let some (sym, opName, signed, cmp?) := mkBinopMeta k then
    let lhsStx := stx[0]
    let rhsStx := stx[2]
    let lhsExp? :=
      if needsExpectedQTy lhsStx then
        match cmp?, opName with
        | none, ``QBinop.eqBits => none
        | none, _ => expectedQTy?
        | some _, _ => none
      else none
    let (aExpr, aTy) ← elabQExpr fl lhsStx lhsExp?
    let w ← expectBitsType lhsStx s!"operator `{sym}`" aTy
    let bitsW := mkApp (Lean.mkConst ``QType.bits) w
    let rhsExp? := if needsExpectedQTy rhsStx then some bitsW else none
    let (bExpr, bTy) ← elabQExpr fl rhsStx rhsExp?
    ensureQTypeEq rhsStx s!"width mismatch in `{sym}`" bitsW bTy
    let (opExpr, retTy) := match cmp? with
      | some cmp => (mkCompareExpr signed cmp w, mkConst ``QType.bool)
      | none =>
        if opName == ``QBinop.eqBits then
          (mkApp (mkConst ``QBinop.eqBits) w, mkConst ``QType.bool)
        else
          (mkApp (mkConst opName) w, bitsW)
    if let some exp := expectedQTy? then
      ensureQTypeEq stx s!"result type of `{sym}`" exp retTy
    return (fl.mkBinop bitsW bitsW retTy opExpr aExpr bExpr, retTy)
  match k with
  | ``qParen => elabQExpr fl stx[1] expectedQTy?
  | ``qUnit =>
    let ty := Lean.mkConst ``QType.unit
    if let some exp := expectedQTy? then ensureQTypeEq stx "unit literal `()`" exp ty
    return (fl.mkTt, ty)
  | ``qTuple =>
    let rest := stx[3].getSepArgs.toList
    elabQTupleElems fl (stx[1] :: rest) expectedQTy?
  | ``qTrue =>
    let ty := Lean.mkConst ``QType.bool
    if let some exp := expectedQTy? then ensureQTypeEq stx "boolean literal `true`" exp ty
    return (fl.mkBTrue, ty)
  | ``qFalse =>
    let ty := Lean.mkConst ``QType.bool
    if let some exp := expectedQTy? then ensureQTypeEq stx "boolean literal `false`" exp ty
    return (fl.mkBFalse, ty)
  | ``qBvLit =>
    let vLit : TSyntax `num := ⟨stx[0]⟩
    let wLit : TSyntax `num := ⟨stx[2]⟩
    let wE := mkNatLit wLit.getNat
    let ty := mkApp (mkConst ``QType.bits) wE
    if let some exp := expectedQTy? then ensureQTypeEq stx "bitvector literal" exp ty
    return (fl.mkConst ty (mkBitVecLitExpr wE (mkNatLit vLit.getNat)), ty)
  | ``qBvLitIdent =>
    let vLit : TSyntax `num := ⟨stx[0]⟩
    let wId : Term := ⟨stx[2]⟩
    let wE ← withRef wId do
      let e ← elabTermEnsuringType wId (mkConst ``Nat)
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    let ty := mkApp (mkConst ``QType.bits) wE
    if let some exp := expectedQTy? then ensureQTypeEq stx "bitvector literal" exp ty
    return (fl.mkConst ty (mkBitVecLitExpr wE (mkNatLit vLit.getNat)), ty)
  | ``qBvLitParen =>
    let vLit : TSyntax `num := ⟨stx[0]⟩
    let wTerm : Term := ⟨stx[3]⟩
    let wE ← withRef wTerm do
      let e ← elabTermEnsuringType wTerm (mkConst ``Nat)
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    let ty := mkApp (mkConst ``QType.bits) wE
    if let some exp := expectedQTy? then ensureQTypeEq stx "bitvector literal" exp ty
    return (fl.mkConst ty (mkBitVecLitExpr wE (mkNatLit vLit.getNat)), ty)
  | ``qConst =>
    let cStx : Term := ⟨stx[2]⟩
    let ty ← match expectedQTy? with
      | some t => pure t
      | none => mkFreshExprMVar (some (mkConst ``QType))
    let cExpr ← withRef cStx do
      let e ← elabTermEnsuringType cStx (mkApp (mkConst ``QType.interp) ty)
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    let ty ← instantiateMVars ty
    return (fl.mkConst ty cExpr, ty)
  | ``qZext | ``qSext =>
    let signed := k == ``qSext
    let mStx : Term := ⟨stx[2]⟩
    let mE ← withRef mStx do
      let e ← elabTermEnsuringType mStx (mkConst ``Nat)
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    let (argE, argTy) ← elabQExpr fl stx[4] none
    let n ← expectBitsType stx[4] (if signed then "`sext`" else "`zext`") argTy
    let retTy := mkApp (mkConst ``QType.bits) mE
    if let some exp := expectedQTy? then
      ensureQTypeEq stx (if signed then "`sext`" else "`zext`") exp retTy
    let sE := Lean.mkConst (if signed then ``Bool.true else ``Bool.false)
    let op := mkApp3 (Lean.mkConst ``QUnop.resize) sE n mE
    return (fl.mkUnop (mkApp (Lean.mkConst ``QType.bits) n) retTy op argE, retTy)
  | ``qSliceFn =>
    let (argE, argTy) ← elabQExpr fl stx[2] none
    let n ← expectBitsType stx[2] "`slice`" argTy
    let startE ← withRef stx[4] do
      let e ← elabTermEnsuringType stx[4] (Lean.mkConst ``Nat)
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    let lenE ← withRef stx[6] do
      let e ← elabTermEnsuringType stx[6] (Lean.mkConst ``Nat)
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    let retTy := mkApp (Lean.mkConst ``QType.bits) lenE
    if let some exp := expectedQTy? then ensureQTypeEq stx "`slice`" exp retTy
    let op := mkApp3 (Lean.mkConst ``QUnop.slice) n startE lenE
    return (fl.mkUnop (mkApp (Lean.mkConst ``QType.bits) n) retTy op argE, retTy)
  | ``qMulFn =>
    let zE ← withRef stx[2] do
      let e ← elabTermEnsuringType stx[2] (Lean.mkConst ``Nat)
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    let (aE, aTy) ← elabQExpr fl stx[4] none
    let n ← expectBitsType stx[4] "`mul`" aTy
    let (bE, bTy) ← elabQExpr fl stx[6] none
    let m ← expectBitsType stx[6] "`mul`" bTy
    let retTy := mkApp (mkConst ``QType.bits) zE
    if let some exp := expectedQTy? then ensureQTypeEq stx "`mul`" exp retTy
    let op := mkApp3 (mkConst ``QBinop.mul) n m zE
    return (fl.mkBinop (mkApp (mkConst ``QType.bits) n) (mkApp (mkConst ``QType.bits) m)
      retTy op aE bE, retTy)
  | ``qMul =>
    let (aE, aTy) ← elabQExpr fl stx[0] none
    let n ← expectBitsType stx[0] "operator `*`" aTy
    let bitsN := mkApp (mkConst ``QType.bits) n
    let (bE, bTy) ← elabQExpr fl stx[2] (some bitsN)
    let m ← expectBitsType stx[2] "operator `*`" bTy
    let zE ← match expectedQTy? with
      | some exp =>
        let expW ← whnf (← instantiateMVars exp)
        match_expr expW with
        | QType.bits z => pure z
        | _ => pure n
      | none => pure n
    let retTy := mkApp (mkConst ``QType.bits) zE
    if let some exp := expectedQTy? then ensureQTypeEq stx "operator `*`" exp retTy
    let op := mkApp3 (mkConst ``QBinop.mul) n m zE
    return (fl.mkBinop bitsN (mkApp (mkConst ``QType.bits) m) retTy op aE bE, retTy)
  | ``qAppend =>
    -- MSB-first `hi ++ lo` matching Lean `BitVec.append` (`QBinop.app lo hi`)
    let (hiE, hiTy) ← elabQExpr fl stx[0] none
    let m ← expectBitsType stx[0] "operator `++`" hiTy
    let (loE, loTy) ← elabQExpr fl stx[2] none
    let n ← expectBitsType stx[2] "operator `++`" loTy
    let retTy := mkApp (mkConst ``QType.bits) (mkApp2 (mkConst ``Nat.add) n m)
    if let some exp := expectedQTy? then ensureQTypeEq stx "operator `++`" exp retTy
    let op := mkApp2 (mkConst ``QBinop.app) n m
    return (fl.mkBinop (mkApp (mkConst ``QType.bits) n) (mkApp (mkConst ``QType.bits) m)
      retTy op loE hiE, retTy)
  | ``qNe =>
    let (aE, aTy) ← elabQExpr fl stx[0] none
    let w ← expectBitsType stx[0] "operator `!=`" aTy
    let bitsW := mkApp (mkConst ``QType.bits) w
    let (bE, bTy) ← elabQExpr fl stx[2] (some bitsW)
    ensureQTypeEq stx[2] "width mismatch in `!=`" bitsW bTy
    let eqOp := mkApp (mkConst ``QBinop.eqBits) w
    let eqE := fl.mkBinop bitsW bitsW (mkConst ``QType.bool) eqOp aE bE
    let notOp := mkApp (Lean.mkConst ``QUnop.isZero) (mkNatLit 1)
    let retTy := Lean.mkConst ``QType.bool
    if let some exp := expectedQTy? then ensureQTypeEq stx "operator `!=`" exp retTy
    return (fl.mkUnop (Lean.mkConst ``QType.bool) retTy notOp eqE, retTy)
  | ``qBoolAnd | ``qBoolOr =>
    let sym := if k == ``qBoolAnd then "&&" else "||"
    let boolTy := Lean.mkConst ``QType.bool
    let (aE, aTy) ← elabQExpr fl stx[0] (if needsExpectedQTy stx[0] then some boolTy else none)
    expectBoolType stx[0] s!"boolean operator `{sym}`" aTy
    let (bE, bTy) ← elabQExpr fl stx[2] (if needsExpectedQTy stx[2] then some boolTy else none)
    expectBoolType stx[2] s!"boolean operator `{sym}`" bTy
    if let some exp := expectedQTy? then ensureQTypeEq stx s!"operator `{sym}`" exp boolTy
    let op := mkApp (Lean.mkConst (if k == ``qBoolAnd then ``QBinop.and else ``QBinop.or))
      (mkNatLit 1)
    return (fl.mkBinop boolTy boolTy boolTy op aE bE, boolTy)
  | ``qNeg =>
    let (e1, ty1) ← elabQExpr fl stx[1] expectedQTy?
    let w ← expectBitsType stx[1] "unary `-`" ty1
    let bitsW := mkApp (Lean.mkConst ``QType.bits) w
    if let some exp := expectedQTy? then ensureQTypeEq stx "unary `-`" exp bitsW
    return (fl.mkUnop bitsW bitsW (mkApp (Lean.mkConst ``QUnop.opp) w) e1, bitsW)
  | ``qBitNot =>
    let (e1, ty1) ← elabQExpr fl stx[1] expectedQTy?
    let w ← expectBitsType stx[1] "unary `~~~`" ty1
    let bitsW := mkApp (Lean.mkConst ``QType.bits) w
    if let some exp := expectedQTy? then ensureQTypeEq stx "unary `~~~`" exp bitsW
    return (fl.mkUnop bitsW bitsW (mkApp (Lean.mkConst ``QUnop.not) w) e1, bitsW)
  | ``qBoolNot =>
    let (e1, ty1) ← elabQExpr fl stx[1] none
    let w ← expectBitsType stx[1] "unary `!`" ty1
    let bitsW := mkApp (Lean.mkConst ``QType.bits) w
    let boolTy := Lean.mkConst ``QType.bool
    if let some exp := expectedQTy? then ensureQTypeEq stx "unary `!`" exp boolTy
    return (fl.mkUnop bitsW boolTy (mkApp (mkConst ``QUnop.isZero) w) e1, boolTy)
  | ``qInl | ``qInr =>
    let isLeft := k == ``qInl
    let (expL?, expR?) ← match expectedQTy? with
      | some exp =>
        let expW ← whnf (← instantiateMVars exp)
        match_expr expW with
        | QType.either l r => pure (some l, some r)
        | _ => pure (none, none)
      | none => pure (none, none)
    let (argE, argTy) ← elabQExpr fl stx[1] (if isLeft then expL? else expR?)
    let lTy ← if isLeft then pure argTy
      else expL?.getDM (mkFreshExprMVar (some (mkConst ``QType)))
    let rTy ← if isLeft then expR?.getDM (mkFreshExprMVar (some (mkConst ``QType)))
      else pure argTy
    let retTy := mkApp2 (mkConst ``QType.either) lTy rTy
    if let some exp := expectedQTy? then
      ensureQTypeEq stx (if isLeft then "`inl`" else "`inr`") exp retTy
    let op := mkApp2 (mkConst (if isLeft then ``QUnop.left else ``QUnop.right)) lTy rTy
    return (fl.mkUnop argTy retTy op argE, retTy)
  | ``qProjNum =>
    let (baseE, baseTy) ← elabQExpr fl stx[0] none
    let nLit : TSyntax `num := ⟨stx[2]⟩
    let (path, leafTy) ← mkPairPath stx[2] nLit.getNat baseTy
    if let some exp := expectedQTy? then ensureQTypeEq stx "pair projection" exp leafTy
    return (fl.mkGet leafTy path baseE fl.mkTt, leafTy)
  | ``qProjSci =>
    let (baseE, baseTy) ← elabQExpr fl stx[0] none
    let sLit : TSyntax `scientific := ⟨stx[2]⟩
    let some (m, true, 1) := sLit.raw.isScientificLit?
      | throwErrorAt sLit "quartz: invalid chained pair projection `{sLit}`"
    let a := m / 10
    let b := m % 10
    let (p1, t1) ← mkPairPath sLit a baseTy
    let e1 := fl.mkGet t1 p1 baseE fl.mkTt
    let (p2, t2) ← mkPairPath sLit b t1
    if let some exp := expectedQTy? then ensureQTypeEq stx "pair projection" exp t2
    return (fl.mkGet t2 p2 e1 fl.mkTt, t2)
  | ``qProjField =>
    let (baseE, baseTy) ← elabQExpr fl stx[0] none
    let fId : Ident := ⟨stx[2]⟩
    let fields := fId.getId.eraseMacroScopes.components.map Name.toString
    let (res, leafTy) ← projectStructChain fl fId baseE baseTy fields
    if let some exp := expectedQTy? then ensureQTypeEq stx "struct field projection" exp leafTy
    return (res, leafTy)
  | ``qSliceRange =>
    let (baseE, baseTy) ← elabQExpr fl stx[0] none
    let n ← expectBitsType stx[0] "bit slice `[hi:lo]`" baseTy
    let hiE ← withRef stx[2] do
      let e ← elabTermEnsuringType stx[2] (Lean.mkConst ``Nat)
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    let loE ← withRef stx[4] do
      let e ← elabTermEnsuringType stx[4] (Lean.mkConst ``Nat)
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    let lenE ← match (← evalStaticNat? hiE), (← evalStaticNat? loE) with
      | some hi, some lo =>
        if hi < lo then
          throwErrorAt stx
            "quartz: bit slice `[hi:lo]` requires `hi >= lo` (got `{hi} < {lo}`)"
        pure (mkNatLit (hi - lo + 1))
      | _, _ =>
        pure (mkApp2 (mkConst ``Nat.add) (mkApp2 (mkConst ``Nat.sub) hiE loE) (mkNatLit 1))
    let retTy := mkApp (mkConst ``QType.bits) lenE
    if let some exp := expectedQTy? then ensureQTypeEq stx "bit slice `[hi:lo]`" exp retTy
    let op := mkApp3 (mkConst ``QUnop.slice) n loE lenE
    return (fl.mkUnop (mkApp (mkConst ``QType.bits) n) retTy op baseE, retTy)
  | ``qIndexNum =>
    let (baseE, baseTy) ← elabQExpr fl stx[0] none
    let idxLit : TSyntax `num := ⟨stx[2]⟩
    let baseTyW ← whnf (← instantiateMVars baseTy)
    match_expr baseTyW with
    | QType.bits n =>
      let retTy := Lean.mkConst ``QType.bool
      if let some exp := expectedQTy? then ensureQTypeEq stx "bit extract `[i]`" exp retTy
      let op := mkApp3 (Lean.mkConst ``QUnop.slice) n (mkNatLit idxLit.getNat) (mkNatLit 1)
      return (fl.mkUnop baseTyW retTy op baseE, retTy)
    | QType.array _ _ =>
      throwErrorAt stx[2]
        "quartz: array index must be a bitvector expression (e.g. `0#4`), not a bare `Nat` literal"
    | _ =>
      throwErrorAt stx[0]
        "quartz: bit extract `[i]` expects `QType.bits _`, got `{baseTyW}`"
  | ``qIndex =>
    let (baseE, baseTy) ← elabQExpr fl stx[0] none
    let baseTyW ← whnf (← instantiateMVars baseTy)
    match_expr baseTyW with
    | QType.array elemTy lenE =>
      let (idxE, idxTy) ← elabQExpr fl stx[2] none
      let idxW ← expectBitsType stx[2] "array index" idxTy
      if let some exp := expectedQTy? then ensureQTypeEq stx "array element" exp elemTy
      let path := mkApp3 (Lean.mkConst ``QPath.array) lenE (Lean.mkConst ``QPath.hole) idxW
      let unitTy := Lean.mkConst ``QType.unit
      let idxPairOp := mkApp2 (Lean.mkConst ``QBinop.mkPair)
        (mkApp (Lean.mkConst ``QType.bits) idxW) unitTy
      let idxPair := fl.mkBinop (mkApp (Lean.mkConst ``QType.bits) idxW) unitTy
        (mkApp2 (Lean.mkConst ``QType.pair) (mkApp (Lean.mkConst ``QType.bits) idxW) unitTy)
        idxPairOp idxE fl.mkTt
      return (fl.mkGet elemTy path baseE idxPair, elemTy)
    | QType.bits n =>
      -- Support dynamic-index splice `e[$k]` where `k : Nat`
      if let some (_, natStx) := extractSpliceTerm? stx[2] then
        let idxE ← withRef natStx do
          let e ← elabTermEnsuringType natStx (Lean.mkConst ``Nat)
          synthesizeSyntheticMVarsNoPostponing
          instantiateMVars e
        let retTy := Lean.mkConst ``QType.bool
        if let some exp := expectedQTy? then ensureQTypeEq stx "bit extract `[i]`" exp retTy
        let op := mkApp3 (Lean.mkConst ``QUnop.slice) n idxE (mkNatLit 1)
        return (fl.mkUnop baseTyW retTy op baseE, retTy)
      throwErrorAt stx[2]
        "quartz: bit extract index on `QType.bits _` must be a `Nat` literal or `$k` (`k : Nat`)"
    | _ =>
      throwErrorAt stx[0]
        "quartz: indexing `e[i]` expects `QType.array _ _` or `QType.bits _`, got `{baseTyW}`"
  | ``qCallExpr =>
    let callee := unwrapQChoice stx[0]
    let fStx : Syntax ←
      if callee.getKind == ``qIdent then pure callee[0]
      else if let some (_, inner) := extractSpliceTerm? callee then pure inner
      else throwErrorAt callee "quartz: call target must be a function name or `$f` / `$(f)`"
    let argsArr := stx[2].getSepArgs
    let (argE, argTy) ← elabQTupleElems fl argsArr.toList none
    let retTy ← expectedQTy?.getDM (mkFreshExprMVar (some (Lean.mkConst ``QType)))
    let fnExpTy := fl.fnTy argTy retTy
    let fE ← withRef fStx do
      let e ← elabTermEnsuringType fStx fnExpTy
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    let retTy ← instantiateMVars retTy
    return (fl.mkCall argTy retTy fE argE, retTy)
  | ``qIdent =>
    let id : Ident := ⟨stx[0]⟩
    let raw := id.getId.eraseMacroScopes
    let comps := raw.components.map Name.toString
    if let some ldecl ← findLocalVarDecl? comps.head! then
      if let some baseTy ← matchVarApp? fl.var ldecl.type then
        addTermInfo' id (Expr.fvar ldecl.fvarId)
        let baseE := fl.mkVar baseTy (Expr.fvar ldecl.fvarId)
        let (res, leafTy) ← projectStructChain fl id baseE baseTy comps.tail!
        if let some exp := expectedQTy? then ensureQTypeEq id "variable type mismatch" exp leafTy
        return (res, leafTy)
      else if comps.length == 1 then
        if (← isQuartzExprType? ldecl.type).isSome then
          throwErrorAt id
            "quartz: `{raw}` has type `{ldecl.type}`, not `var _`; use `${raw}` to splice it"
        else
          throwErrorAt id
            "quartz: `{raw}` has type `{ldecl.type}`, which is not a Quartz variable `var _`"
    -- Check `quartz_enum!` variant constants like `AluOp.add`
    if let some (eQTy, eVal) ← findEnumConst? id then
      if let some exp := expectedQTy? then ensureQTypeEq id "enum constant" exp eQTy
      return (fl.mkConst eQTy eVal, eQTy)
    throwErrorAt id "quartz: unknown Quartz variable `{raw}`"
  | ``qIte =>
    let boolTy := Lean.mkConst ``QType.bool
    let (cE, cTy) ← elabQExpr fl stx[1] (if needsExpectedQTy stx[1] then some boolTy else none)
    expectBoolType stx[1] "`if` condition" cTy
    let (tE, tTy) ← elabQExpr fl stx[3] expectedQTy?
    let (fE, fTy) ← elabQExpr fl stx[5] (if needsExpectedQTy stx[5] then some tTy else none)
    ensureQTypeEq stx[5] "`if` branch type mismatch" tTy fTy
    return (fl.mkIteExpr tTy cE tE fE, tTy)
  | ``qMatch =>
    elabQMatchBits fl stx expectedQTy? false
  | _ => throwErrorAt stx "quartz: unsupported syntax `{stx}` in pure expression position"

private partial def elabQMatchBits (fl : QFlavor) (stx : Syntax)
    (expectedQTy? : Option Expr) (isExt : Bool) : TermElabM (Expr × Expr) := do
  let scrutStx := stx[1]
  let arms := stx[3].getArgs
  if arms.isEmpty then
    throwErrorAt stx "quartz: `match` must have at least one arm"
  let (scrutE, scrutTy) ← elabQExpr fl scrutStx none
  let scrutTyW ← whnf (← instantiateMVars scrutTy)
  let anySumPat := arms.any fun arm => isSumPatKind arm[1].getKind
  if anySumPat then
    if !isExt then
      throwErrorAt stx
        "quartz: `match` on `inl`/`inr` requires an extended Quartz type (`QEExpr`/`QFnEExpr`)"
    match_expr scrutTyW with
    | QType.either lTy rTy =>
      let mut onL? : Option (Ident × Syntax) := none
      let mut onR? : Option (Ident × Syntax) := none
      for arm in arms do
        let pat := arm[1]
        let body := arm[3]
        if isInlPatKind pat.getKind then
          if onL?.isSome then throwErrorAt pat "quartz: duplicate `inl` match arm"
          onL? := some (⟨pat[1]⟩, body)
        else if isSumPatKind pat.getKind then
          if onR?.isSome then throwErrorAt pat "quartz: duplicate `inr` match arm"
          onR? := some (⟨pat[1]⟩, body)
        else
          throwErrorAt pat "quartz: expected `inl` or `inr` pattern when matching `QType.either`"
      let (some (lId, lBodyStx), some (rId, rBodyStx)) := (onL?, onR?)
        | throwErrorAt stx "quartz: `QType.either` match requires both `inl` and `inr` arms"
      let (lLam, resTy) ← withLocalDeclD lId.getId (mkApp fl.var lTy) fun lv => do
        addTermInfo' lId lv
        let (bE, bTy) ← elabQEExpr fl lBodyStx expectedQTy?
        return (← mkLambdaFVars #[lv] bE, bTy)
      let rLam ← withLocalDeclD rId.getId (mkApp fl.var rTy) fun rv => do
        addTermInfo' rId rv
        let (bE, bTy) ← elabQEExpr fl rBodyStx (some resTy)
        ensureQTypeEq rBodyStx "`match` branch type mismatch" resTy bTy
        mkLambdaFVars #[rv] bE
      return (fl.mkCase lTy rTy resTy scrutE lLam rLam, resTy)
    | _ =>
      throwErrorAt scrutStx
        "quartz: `inl`/`inr` match requires `QType.either _ _`, got `{scrutTyW}`"
  -- Bit-pattern / boolean / enum match
  let scrutW ← match_expr scrutTyW with
    | QType.bits w => pure w
    | _ =>
      throwErrorAt scrutStx
        "quartz: `match` scrutinee must be `QType.either _ _` or `QType.bits _`, got `{scrutTyW}`"
  let elabArmBody (bodyStx : Syntax) (exp? : Option Expr) : TermElabM (Expr × Expr) :=
    if isExt then elabQEExpr fl bodyStx exp? else elabQExpr fl bodyStx exp?
  let mkIteBranch (ty c t f : Expr) : Expr :=
    if isExt then fl.mkIteEExpr ty c t f else fl.mkIteExpr ty c t f
  -- Exhaustive 2-arm bool match: `| true => t | false => f` (or swapped)
  if arms.size == 2 then
    let k0 := arms[0]![1].getKind
    let k1 := arms[1]![1].getKind
    if (k0 == ``qPatTrue && k1 == ``qPatFalse) || (k0 == ``qPatFalse && k1 == ``qPatTrue) then
      expectBoolType scrutStx "boolean `match`" scrutTyW
      let (tStx, fStx) := if k0 == ``qPatTrue then (arms[0]![3], arms[1]![3])
                          else (arms[1]![3], arms[0]![3])
      let (tE, tTy) ← elabArmBody tStx expectedQTy?
      let (fE, fTy) ← elabArmBody fStx (some tTy)
      ensureQTypeEq fStx "`match` branch type mismatch" tTy fTy
      return (mkIteBranch tTy scrutE tE fE, tTy)
  -- General bit-pattern mux chain: requires final wildcard `_`
  let lastArm := arms.back!
  if lastArm[1].getKind != ``qPatWild then
    throwErrorAt stx
      "quartz: bit-pattern `match` requires a final wildcard arm `| _ => ...`"
  let (defE, resTy) ← elabArmBody lastArm[3] expectedQTy?
  let mut acc := defE
  let mut i := arms.size - 1
  while i > 0 do
    i := i - 1
    let arm := arms[i]!
    let pat := arm[1]
    if pat.getKind == ``qPatWild then
      throwErrorAt pat "quartz: wildcard `_` arm must be the last arm in `match`"
    let some patVal ← elabPatternBits pat scrutW
      | throwErrorAt pat "quartz: unexpected wildcard pattern"
    let (armE, armTy) ← elabArmBody arm[3] (some resTy)
    ensureQTypeEq arm[3] "`match` branch type mismatch" resTy armTy
    let bitsW := mkApp (mkConst ``QType.bits) scrutW
    let cond := fl.mkBinop bitsW bitsW (mkConst ``QType.bool)
      (mkApp (mkConst ``QBinop.eqBits) scrutW) scrutE (fl.mkConst bitsW patVal)
    acc := mkIteBranch resTy cond armE acc
  return (acc, resTy)

private partial def elabQStructUpdChain (fl : QFlavor) (ref : Syntax) (baseE baseTy : Expr)
    (assigns : List (Ident × Syntax)) : TermElabM (Expr × Expr) := do
  match assigns with
  | [] => return (fl.mkRet baseTy baseE, baseTy)
  | [(fId, valStx)] =>
    let fields := fId.getId.eraseMacroScopes.components.map Name.toString
    let (path, leafTy) ← buildStructPathAt fId baseTy fields
    let (vE, vTy) ← elabQExpr fl valStx (some leafTy)
    ensureQTypeEq valStx "struct field update type mismatch" leafTy vTy
    return (fl.mkUpd leafTy path fl.mkTt baseE vE, baseTy)
  | (fId, valStx) :: rest =>
    let fields := fId.getId.eraseMacroScopes.components.map Name.toString
    let (path, leafTy) ← buildStructPathAt fId baseTy fields
    let (vE, vTy) ← elabQExpr fl valStx (some leafTy)
    ensureQTypeEq valStx "struct field update type mismatch" leafTy vTy
    let stepE := fl.mkUpd leafTy path fl.mkTt baseE vE
    let hintStr := "upd_" ++ "_".intercalate fields
    let (contLam, resTy) ←
      withLocalDeclD (Name.mkSimple hintStr) (mkApp fl.var baseTy) fun uVar => do
      let (tailE, tailTy) ← elabQStructUpdChain fl ref (fl.mkVar baseTy uVar) baseTy rest
      return (← mkLambdaFVars #[uVar] tailE, tailTy)
    return (fl.mkBind (mkStrLit hintStr) baseTy resTy stepE contLam, resTy)

private partial def elabQStructLit (fl : QFlavor) (stx : Syntax)
    (expectedQTy? : Option Expr) : TermElabM (Expr × Expr) := do
  let assignsRaw := stx[1].getSepArgs
  let tyOpt := stx[2]
  let structTy ← if tyOpt.isNone then
    match expectedQTy? with
    | some t => instantiateMVars t
    | none =>
      throwErrorAt stx
        "quartz: struct literal requires an expected `QType.struct` type or explicit `: QType`"
  else
    resolveQType ⟨tyOpt[1]⟩
  if let some exp := expectedQTy? then
    ensureQTypeEq stx "struct literal type mismatch" exp structTy
  let tyW ← whnf structTy
  match_expr tyW with
  | QType.struct snExpr fieldsExpr =>
    let fields ← unpackQStructListAt stx fieldsExpr
    let snStr := match snExpr with
      | .lit (.strVal s) => s
      | _ => toString snExpr
    let avail := ", ".intercalate (fields.map fun (n, _, _) => n)
    let mut seen : Std.HashSet String := {}
    let mut pairs : Array (Ident × Syntax) := #[]
    for a in assignsRaw do
      let fId : Ident := ⟨a[0]⟩
      let fname := fId.getId.eraseMacroScopes.toString
      if seen.contains fname then
        throwErrorAt fId "quartz: duplicate field `{fname}` in struct literal for `{snStr}`"
      if !fields.any (fun (n, _, _) => n == fname) then
        throwErrorAt fId
          "quartz: struct `{snStr}` has no field `{fname}` (available: {avail})"
      seen := seen.insert fname
      pairs := pairs.push (fId, a[2])
    let missing := fields.filterMap fun (n, _, _) => if seen.contains n then none else some n
    unless missing.isEmpty do
      let missStr := ", ".intercalate missing
      throwErrorAt stx "quartz: struct literal for `{snStr}` is missing field(s): {missStr}"
    let initConst := fl.mkConst structTy (mkApp (Lean.mkConst ``QType.default) structTy)
    elabQStructUpdChain fl stx initConst structTy pairs.toList
  | _ =>
    throwErrorAt stx "quartz: struct literal expects `QType.struct`, got `{tyW}`"

private partial def elabQEExpr (fl : QFlavor) (stx : Syntax)
    (expectedQTy? : Option Expr) : TermElabM (Expr × Expr) :=
  withRef stx do
    let (res, ty) ← elabQEExprCore fl stx expectedQTy?
    addTermInfo' stx res
    return (res, ty)

private partial def elabQEExprCore (fl : QFlavor) (stx : Syntax)
    (expectedQTy? : Option Expr) : TermElabM (Expr × Expr) := do
  let stx := unwrapQChoice stx
  if let some (_, tStx) := extractSpliceTerm? stx then
    let expTy ← expectedQTy?.getDM (mkFreshExprMVar (some (Lean.mkConst ``QType)))
    if let some e ← tryElabSpliceAs tStx (fl.eexprTy expTy) then
      return (e, ← instantiateMVars expTy)
    let expTy2 ← expectedQTy?.getDM (mkFreshExprMVar (some (Lean.mkConst ``QType)))
    if let some e ← tryElabSpliceAs tStx (fl.exprTy expTy2) then
      let actualTy ← instantiateMVars expTy2
      return (fl.mkRet actualTy e, actualTy)
    let e ← withRef tStx do
      let e ← elabTermEnsuringType tStx (fl.eexprTy expTy)
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    return (e, ← instantiateMVars expTy)
  let k := stx.getKind
  match k with
  | ``qParen => elabQEExpr fl stx[1] expectedQTy?
  | ``qLet =>
    let xId : Ident := ⟨stx[1]⟩
    let tyOpt := stx[2]
    let valStx := stx[4]
    let semiOpt := stx[5]
    let bodyStx := stx[6]
    checkSameLineMissingSemi valStx semiOpt bodyStx
    let tx? ← if tyOpt.isNone then pure none
      else pure (some (← resolveQType ⟨tyOpt[1]⟩))
    let (isBind, rhsE, tx) ←
      if isExtendedStx valStx then
        let (e, t) ← elabQEExpr fl valStx tx?
        pure (true, e, t)
      else if let some (_, tStx) := extractSpliceTerm? valStx then
        let expTx1 ← tx?.getDM (mkFreshExprMVar (some (Lean.mkConst ``QType)))
        if let some e ← tryElabSpliceAs tStx (fl.exprTy expTx1) then
          pure (false, e, ← instantiateMVars expTx1)
        else
          let expTx2 ← tx?.getDM (mkFreshExprMVar (some (Lean.mkConst ``QType)))
          if let some e ← tryElabSpliceAs tStx (fl.eexprTy expTx2) then
            pure (true, e, ← instantiateMVars expTx2)
          else
            let (e, t) ← elabQExpr fl valStx tx?
            pure (false, e, t)
      else
        let (e, t) ← elabQExpr fl valStx tx?
        pure (false, e, t)
    let hint := mkStrLit xId.getId.eraseMacroScopes.toString
    let (bodyLam, bodyTy) ← withLocalDeclD xId.getId (mkApp fl.var tx) fun xFVar => do
      addTermInfo' xId xFVar
      let (bE, bTy) ← elabQEExpr fl bodyStx expectedQTy?
      return (← mkLambdaFVars #[xFVar] bE, bTy)
    if isBind then
      return (fl.mkBind hint tx bodyTy rhsE bodyLam, bodyTy)
    else
      return (fl.mkLetE hint tx bodyTy rhsE bodyLam, bodyTy)
  | ``qIte =>
    let boolTy := Lean.mkConst ``QType.bool
    let (cE, cTy) ← elabQExpr fl stx[1] (if needsExpectedQTy stx[1] then some boolTy else none)
    expectBoolType stx[1] "`if` condition" cTy
    let (tE, tTy) ← elabQEExpr fl stx[3] expectedQTy?
    let (fE, fTy) ← elabQEExpr fl stx[5] (if needsExpectedQTy stx[5] then some tTy else none)
    ensureQTypeEq stx[5] "`if` branch type mismatch" tTy fTy
    return (fl.mkIteEExpr tTy cE tE fE, tTy)
  | ``qMatch =>
    elabQMatchBits fl stx expectedQTy? true
  | ``qStructUpd =>
    let (baseE, baseTy) ← elabQExpr fl stx[1] expectedQTy?
    let assigns := stx[3].getSepArgs.toList.map fun a => (⟨a[0]⟩, a[2])
    let (res, resTy) ← elabQStructUpdChain fl stx baseE baseTy assigns
    if let some exp := expectedQTy? then ensureQTypeEq stx "struct update" exp resTy
    return (res, resTy)
  | ``qStructLit =>
    elabQStructLit fl stx expectedQTy?
  | ``qArrayUpd =>
    let (arrE, arrTy) ← elabQExpr fl stx[0] expectedQTy?
    let arrTyW ← whnf (← instantiateMVars arrTy)
    match_expr arrTyW with
    | QType.array elemTy lenE =>
      let (idxE, idxTy) ← elabQExpr fl stx[2] none
      let idxW ← expectBitsType stx[2] "array update index" idxTy
      let (valE, valTy) ← elabQExpr fl stx[4] (some elemTy)
      ensureQTypeEq stx[4] "array update value type mismatch" elemTy valTy
      if let some exp := expectedQTy? then ensureQTypeEq stx "array update" exp arrTyW
      let path := mkApp3 (Lean.mkConst ``QPath.array) lenE (Lean.mkConst ``QPath.hole) idxW
      let unitTy := Lean.mkConst ``QType.unit
      let bitsW := mkApp (mkConst ``QType.bits) idxW
      let idxPair := fl.mkBinop bitsW unitTy (mkApp2 (mkConst ``QType.pair) bitsW unitTy)
        (mkApp2 (mkConst ``QBinop.mkPair) bitsW unitTy) idxE fl.mkTt
      return (fl.mkUpd elemTy path idxPair arrE valE, arrTyW)
    | _ =>
      throwErrorAt stx[0] "quartz: array update expects `QType.array _ _`, got `{arrTyW}`"
  | ``qFun | ``qFunTyped =>
    throwErrorAt stx[0]
      "quartz: `fun` requires a Quartz function type (`QFn`), not `QEExpr`/`QFnEExpr`"
  | _ =>
    let (e, t) ← elabQExpr fl stx expectedQTy?
    return (fl.mkRet t e, t)

end

private def elabQFn (varExpr : Expr) (stx : Syntax) (expectedFn? : Option (Expr × Expr)) :
    TermElabM Expr :=
  withRef stx do
    let fl := QFlavor.higherOrder varExpr
    let (xId, argTy, bodyStx) : Ident × Expr × Syntax ← match stx.getKind with
      | ``qFun =>
        let aTy ← match expectedFn? with
          | some (a, _) => pure a
          | none => mkFreshExprMVar (some (Lean.mkConst ``QType))
        pure (⟨stx[1]⟩, aTy, stx[3])
      | ``qFunTyped =>
        let aTy ← resolveQType ⟨stx[4]⟩
        if let some (expA, _) := expectedFn? then
          ensureQTypeEq stx[4] "`fun` parameter type mismatch" expA aTy
        pure (⟨stx[2]⟩, aTy, stx[7])
      | _ => throwErrorAt stx "quartz: expected `fun x => ...` for `QFn`"
    let expRet? := expectedFn?.map (·.2)
    let (bodyLam, retTy) ← withLocalDeclD xId.getId (mkApp varExpr argTy) fun xFVar => do
      addTermInfo' xId xFVar
      let (bE, bTy) ← elabQEExpr fl bodyStx expRet?
      return (← mkLambdaFVars #[xFVar] bE, bTy)
    let argTy ← instantiateMVars argTy
    let retTy ← instantiateMVars retTy
    let res := mkApp4 (mkConst ``QFn.mk) varExpr argTy retTy bodyLam
    addTermInfo' stx res
    return res

@[term_elab quartzTerm]
def elabQuartzTerm : TermElab := fun stx expectedType? => do
  match stx with
  | `(quartzTerm| (quartz| $body:qterm )) =>
    Term.synthesizeSyntheticMVars (postpone := .yes)
    let (fl, mode, expQTy?, expFn?) ← detectTarget body expectedType?
    Term.synthesizeSyntheticMVars (postpone := .yes)
    let res ← match mode with
      | .fn => elabQFn fl.var body expFn?
      | .expr => return (← elabQExpr fl body expQTy?).1
      | .eexpr => return (← elabQEExpr fl body expQTy?).1
    if let some exp := expectedType? then
      let _ ← isDefEq (← inferType res) exp
    return res
  | _ => throwUnsupportedSyntax

/-! ## 4. Delaborators (`@[app_delab ...]`) for Round-Tripping to `(quartz| ...)` -/

private def ppQuartzEnabled : DelabM Bool := do
  if ← getPPOption getPPExplicit then return false
  return (← getOptions).getBool `pp.quartz true

private def mkQSpliceIdent (id : Ident) : TSyntax `qterm :=
  ⟨Syntax.node .none ``qSpliceIdent #[mkAtom "$", id]⟩

private def mkQSpliceTerm (t : Term) : TSyntax `qterm :=
  ⟨Syntax.node .none ``qSpliceTerm #[mkAtom "$", mkAtom "(", t, mkAtom ")"]⟩

private def mkQSpliceCall (f : Term) (args : Array (TSyntax `qterm)) : TSyntax `qterm :=
  let argsNode := mkNullNode (mkSepArray (args.map (·.raw)) (mkAtom ","))
  ⟨Syntax.node .none ``qCallExpr
    #[(mkQSpliceTerm f).raw, mkAtom "(", argsNode, mkAtom ")"]⟩

private def qtermPrec (s : TSyntax `qterm) : Nat :=
  match s.raw.getKind with
  | ``qLet | ``qIte | ``qFun | ``qFunTyped | ``qMatch => 10
  | ``qBoolOr => 30
  | ``qBoolAnd => 35
  | ``qEq | ``qNe | ``qLt | ``qLe | ``qGt | ``qGe
  | ``qSlt | ``qSle | ``qSgt | ``qSge => 50
  | ``qBitOr => 55
  | ``qBitXor => 58
  | ``qBitAnd => 60
  | ``qAdd | ``qSub | ``qAppend => 65
  | ``qMul => 70
  | ``qShl | ``qShr | ``qSrs => 75
  | ``qNeg | ``qBitNot | ``qBoolNot | ``qInl | ``qInr => 85
  | ``qProjNum | ``qProjSci | ``qProjField | ``qSliceRange
  | ``qIndexNum | ``qArrayUpd | ``qIndex => 90
  | _ => 1024

private def qParenIf (cond : Bool) (s : TSyntax `qterm) : DelabM (TSyntax `qterm) :=
  if cond then `(qterm| ($s)) else pure s

private def delabNatLit? (e : Expr) : Option Nat :=
  match_expr e with
  | OfNat.ofNat _ n _ => n.rawNatLit?
  | _ => e.rawNatLit?

private def isZeroBitVec0 (e : Expr) : Bool :=
  match_expr e with
  | QExpr.tt _ _ => true
  | QFnExpr.tt _ => true
  | QExpr.const _ _ t _ =>
    match_expr t with
    | QType.unit => true
    | QType.bits n => delabNatLit? n == some 0
    | _ => false
  | QFnExpr.const _ t _ =>
    match_expr t with
    | QType.unit => true
    | QType.bits n => delabNatLit? n == some 0
    | _ => false
  | _ => false

private def isBitsWidthOne (t : Expr) : Bool :=
  match_expr t with
  | QType.bool => true
  | QType.bits n => delabNatLit? n == some 1
  | _ => false

private def extractBitVecConst? (c : Expr) : Option (Nat × Nat) :=
  match_expr c with
  | BitVec.ofNat w v =>
    match delabNatLit? w, delabNatLit? v with
    | some wn, some vn => some (vn, wn)
    | _, _ => none
  | OfNat.ofNat ty v _ =>
    match_expr ty with
    | BitVec w =>
      match delabNatLit? w, delabNatLit? v with
      | some wn, some vn => some (vn, wn)
      | _, _ => none
    | _ => none
  | _ => none

private def isSimpleIdentStr (s : String) : Bool :=
  !s.isEmpty && s != "_" &&
  match s.toList with
  | c :: cs =>
    (c.isAlpha || c == '_') && cs.all (fun ch => ch.isAlphanum || ch == '_' || ch == '\'')
  | [] => false

private partial def extractStructPathFields? (p : Expr) : Option (List String) :=
  match_expr p with
  | QPath.hole => some []
  | QPath.struct _ _ fname inner _ =>
    match fname with
    | .lit (.strVal s) =>
      if isSimpleIdentStr s then
        (extractStructPathFields? inner).map (s :: ·)
      else none
    | _ => none
  | _ => none

private def mkDottedIdent (parts : List String) : Ident :=
  let nm := parts.foldl (fun acc s => Name.str acc s) Name.anonymous
  mkIdent nm

private def delabFallbackSplice (disableQuartzAtRoot : Bool) : DelabM (TSyntax `qterm) := do
  let t ←
    if disableQuartzAtRoot then
      withOptions (·.setBool `pp.quartz false) delab
    else
      delab
  if t.raw.isIdent then
    return mkQSpliceIdent ⟨t.raw⟩
  else
    return mkQSpliceTerm t

private def delabBinderWithName (argIdx : Nat) (hintStr? : Option String)
    (delabBody : DelabM (TSyntax `qterm)) : DelabM (Ident × TSyntax `qterm) :=
  withNaryArg argIdx do
    let e ← getExpr
    let .lam nm _ _ _ := e | failure
    let baseName :=
      let clean := nm.eraseMacroScopes
      if clean.isAnonymous || clean == `_ then
        match hintStr? with
        | some s => if isSimpleIdentStr s then Name.mkSimple s else `x
        | none => `x
      else clean
    withBindingBodyUnusedName fun stx => do
      let _ := baseName
      let body ← delabBody
      return (⟨stx⟩, body)

private def isQuartzExprHead (e : Expr) : Bool :=
  let fn := e.getAppFn
  match fn with
  | .const nm _ =>
    nm == ``QExpr.const || nm == ``QExpr.var || nm == ``QExpr.get ||
    nm == ``QExpr.unop || nm == ``QExpr.binop || nm == ``QExpr.ite ||
    nm == ``QExpr.call || nm == ``QExpr.tt || nm == ``QExpr.btrue ||
    nm == ``QExpr.bfalse || nm == ``QExpr.zero ||
    nm == ``QFnExpr.const || nm == ``QFnExpr.var || nm == ``QFnExpr.get ||
    nm == ``QFnExpr.unop || nm == ``QFnExpr.binop || nm == ``QFnExpr.ite ||
    nm == ``QFnExpr.call || nm == ``QFnExpr.tt || nm == ``QFnExpr.btrue ||
    nm == ``QFnExpr.bfalse || nm == ``QFnExpr.zero ||
    nm == ``QEExpr.ret || nm == ``QEExpr.letE || nm == ``QEExpr.bind ||
    nm == ``QEExpr.ite || nm == ``QEExpr.case || nm == ``QEExpr.upd ||
    nm == ``QFnEExpr.ret || nm == ``QFnEExpr.letE || nm == ``QFnEExpr.bind ||
    nm == ``QFnEExpr.ite || nm == ``QFnEExpr.case || nm == ``QFnEExpr.upd ||
    nm == ``QFn.mk
  | _ => false

mutual

private partial def delabQExprAt : DelabM (TSyntax `qterm) := do
  try delabQExprCore catch _ =>
    delabFallbackSplice (isQuartzExprHead (← getExpr))

private partial def delabQTupleTail (off : Nat) : DelabM (Array (TSyntax `qterm)) := do
  let e ← getExpr
  let isPair :=
    (off == 1 && e.isAppOfArity ``QExpr.binop 8 &&
      (e.getArg! 5).isAppOf ``QBinop.mkPair) ||
    (off == 0 && e.isAppOfArity ``QFnExpr.binop 7 &&
      (e.getArg! 4).isAppOf ``QBinop.mkPair)
  if isPair then
    let a ← withNaryArg (5 + off) delabQExprAt
    let bs ← withNaryArg (6 + off) (delabQTupleTail off)
    return #[a] ++ bs
  else
    return #[← delabQExprAt]

private partial def delabQExprCore : DelabM (TSyntax `qterm) := do
  let e ← getExpr
  -- Shorthand constant helpers
  if e.isAppOfArity ``QExpr.tt 2 || e.isAppOfArity ``QFnExpr.tt 1 then
    return ← `(qterm| ())
  if e.isAppOfArity ``QExpr.btrue 2 || e.isAppOfArity ``QFnExpr.btrue 1 then
    return ← `(qterm| true)
  if e.isAppOfArity ``QExpr.bfalse 2 || e.isAppOfArity ``QFnExpr.bfalse 1 then
    return ← `(qterm| false)
  if e.isAppOfArity ``QExpr.zero 3 || e.isAppOfArity ``QFnExpr.zero 2 then
    let wArg := if e.isAppOfArity ``QExpr.zero 3 then e.getArg! 2 else e.getArg! 1
    if let some w := delabNatLit? wArg then
      return ← `(qterm| $(Syntax.mkNumLit "0"):num#$(Syntax.mkNumLit (toString w)):num)
    failure
  -- Determine `off`: `1` for `QExpr` (has `fn`), `0` for `QFnExpr`
  let fnName := e.getAppFn.constName?
  let some nm := fnName | failure
  match nm with
  | ``QExpr.const | ``QFnExpr.const =>
    let off := if nm == ``QExpr.const then 1 else 0
    unless e.getAppNumArgs == 3 + off do failure
    let tExpr := e.getArg! (1 + off)
    let cExpr := e.getArg! (2 + off)
    if isZeroBitVec0 e then
      return ← `(qterm| ())
    if isBitsWidthOne tExpr then
      if let some (v, 1) := extractBitVecConst? cExpr then
        if v == 1 then return ← `(qterm| true)
        if v == 0 then return ← `(qterm| false)
    if let some (v, w) := extractBitVecConst? cExpr then
      return ← `(qterm| $(Syntax.mkNumLit (toString v)):num#$(Syntax.mkNumLit (toString w)):num)
    let cStx ← withNaryArg (2 + off) (withOptions (·.setBool `pp.quartz false) delab)
    `(qterm| const($cStx))
  | ``QExpr.var | ``QFnExpr.var =>
    let off := if nm == ``QExpr.var then 1 else 0
    unless e.getAppNumArgs == 3 + off do failure
    let xStx ← withNaryArg (2 + off) delab
    if xStx.raw.isIdent then
      let id : Ident := ⟨xStx.raw⟩
      if id.getId != `_ then
        return ← `(qterm| $id:ident)
    failure
  | ``QExpr.get | ``QFnExpr.get =>
    let off := if nm == ``QExpr.get then 1 else 0
    unless e.getAppNumArgs == 5 + off do failure
    let pExpr := e.getArg! (2 + off)
    let idxExpr := e.getArg! (4 + off)
    match_expr pExpr with
    | QPath.pairL inner _ =>
      unless inner.isConstOf ``QPath.hole && isZeroBitVec0 idxExpr do failure
      let rRaw ← withNaryArg (3 + off) delabQExprAt
      let r ← qParenIf (qtermPrec rRaw < 90) rRaw
      `(qterm| $r.$(Syntax.mkNumLit "1"):num)
    | QPath.pairR _ inner =>
      unless inner.isConstOf ``QPath.hole && isZeroBitVec0 idxExpr do failure
      let rRaw ← withNaryArg (3 + off) delabQExprAt
      let r ← qParenIf (qtermPrec rRaw < 90) rRaw
      `(qterm| $r.$(Syntax.mkNumLit "2"):num)
    | QPath.struct _ _ fname inner _ =>
      unless inner.isConstOf ``QPath.hole && isZeroBitVec0 idxExpr do failure
      let .lit (.strVal s) := fname | failure
      unless isSimpleIdentStr s do failure
      let rRaw ← withNaryArg (3 + off) delabQExprAt
      let r ← qParenIf (qtermPrec rRaw < 90) rRaw
      let fId := mkIdent (Name.mkSimple s)
      `(qterm| $r.$fId:ident)
    | QPath.array _ inner _ =>
      unless inner.isConstOf ``QPath.hole do failure
      let idxOk :=
        (off == 1 && idxExpr.isAppOfArity ``QExpr.binop 8 &&
          (idxExpr.getArg! 5).isAppOf ``QBinop.mkPair && isZeroBitVec0 (idxExpr.getArg! 7)) ||
        (off == 0 && idxExpr.isAppOfArity ``QFnExpr.binop 7 &&
          (idxExpr.getArg! 4).isAppOf ``QBinop.mkPair && isZeroBitVec0 (idxExpr.getArg! 6))
      unless idxOk do failure
      let rRaw ← withNaryArg (3 + off) delabQExprAt
      let r ← qParenIf (qtermPrec rRaw < 90) rRaw
      let iStx ← withNaryArg (4 + off) (withNaryArg (5 + off) delabQExprAt)
      `(qterm| $r[$iStx:qterm])
    | _ => failure
  | ``QExpr.unop | ``QFnExpr.unop =>
    let off := if nm == ``QExpr.unop then 1 else 0
    unless e.getAppNumArgs == 5 + off do failure
    let opExpr := e.getArg! (3 + off)
    let argExpr := e.getArg! (4 + off)
    match_expr opExpr with
    | QUnop.isZero _ =>
      -- Sugar `!(a == b)` → `a != b`
      let isEqBits :=
        (off == 1 && argExpr.isAppOfArity ``QExpr.binop 8 &&
          (argExpr.getArg! 5).isAppOf ``QBinop.eqBits) ||
        (off == 0 && argExpr.isAppOfArity ``QFnExpr.binop 7 &&
          (argExpr.getArg! 4).isAppOf ``QBinop.eqBits)
      if isEqBits then
        let aRaw ← withNaryArg (4 + off) (withNaryArg (5 + off) delabQExprAt)
        let bRaw ← withNaryArg (4 + off) (withNaryArg (6 + off) delabQExprAt)
        let a ← qParenIf (qtermPrec aRaw ≤ 50) aRaw
        let b ← qParenIf (qtermPrec bRaw ≤ 50) bRaw
        return ← `(qterm| $a != $b)
      let aRaw ← withNaryArg (4 + off) delabQExprAt
      let a ← qParenIf (qtermPrec aRaw < 85) aRaw
      `(qterm| !$a)
    | QUnop.not _ =>
      let aRaw ← withNaryArg (4 + off) delabQExprAt
      let a ← qParenIf (qtermPrec aRaw < 85) aRaw
      `(qterm| ~~~$a)
    | QUnop.opp _ =>
      let aRaw ← withNaryArg (4 + off) delabQExprAt
      let a ← qParenIf (qtermPrec aRaw < 85) aRaw
      `(qterm| -$a)
    | QUnop.left _ _ =>
      let aRaw ← withNaryArg (4 + off) delabQExprAt
      let a ← qParenIf (qtermPrec aRaw < 85) aRaw
      `(qterm| inl $a)
    | QUnop.right _ _ =>
      let aRaw ← withNaryArg (4 + off) delabQExprAt
      let a ← qParenIf (qtermPrec aRaw < 85) aRaw
      `(qterm| inr $a)
    | QUnop.resize signedE _ _ =>
      let mStx ← withNaryArg (3 + off) (withNaryArg 2 delab)
      let a ← withNaryArg (4 + off) delabQExprAt
      if signedE.isConstOf ``Bool.true then `(qterm| sext($mStx, $a))
      else if signedE.isConstOf ``Bool.false then `(qterm| zext($mStx, $a))
      else failure
    | QUnop.slice _ startE lenE =>
      let aRaw ← withNaryArg (4 + off) delabQExprAt
      match delabNatLit? startE, delabNatLit? lenE with
      | some s, some 1 =>
        let a ← qParenIf (qtermPrec aRaw < 90) aRaw
        `(qterm| $a[$(Syntax.mkNumLit (toString s)):num])
      | some s, some l =>
        if l > 1 then
          let a ← qParenIf (qtermPrec aRaw < 90) aRaw
          let hi : Term := Syntax.mkNumLit (toString (s + l - 1))
          let lo : Term := Syntax.mkNumLit (toString s)
          `(qterm| $a[$hi:term : $lo:term])
        else
          let sStx : Term := Syntax.mkNumLit (toString s)
          let lStx : Term := Syntax.mkNumLit "0"
          `(qterm| slice($aRaw, $sStx, $lStx))
      | _, _ =>
        let sStx ← withNaryArg (3 + off) (withNaryArg 1 delab)
        let lStx ← withNaryArg (3 + off) (withNaryArg 2 delab)
        `(qterm| slice($aRaw, $sStx, $lStx))
    | _ => failure
  | ``QExpr.binop | ``QFnExpr.binop =>
    let off := if nm == ``QExpr.binop then 1 else 0
    unless e.getAppNumArgs == 7 + off do failure
    let opExpr := e.getArg! (4 + off)
    let aRaw ← withNaryArg (5 + off) delabQExprAt
    let bRaw ← withNaryArg (6 + off) delabQExprAt
    match_expr opExpr with
    | QBinop.mkPair _ _ =>
      let rest ← withNaryArg (6 + off) (delabQTupleTail off)
      `(qterm| ($aRaw, $[$rest],*))
    | QBinop.app _ _ =>
      -- MSB-first: `.binop .app lo hi` prints `hi ++ lo` (right-assoc prec 65)
      let hi ← qParenIf (qtermPrec bRaw ≤ 65) bRaw
      let lo ← qParenIf (qtermPrec aRaw < 65) aRaw
      `(qterm| $hi ++ $lo)
    | QBinop.add _ =>
      let a ← qParenIf (qtermPrec aRaw < 65) aRaw
      let b ← qParenIf (qtermPrec bRaw ≤ 65) bRaw
      `(qterm| $a + $b)
    | QBinop.sub _ =>
      let a ← qParenIf (qtermPrec aRaw < 65) aRaw
      let b ← qParenIf (qtermPrec bRaw ≤ 65) bRaw
      `(qterm| $a - $b)
    | QBinop.mul nE mE zE =>
      if (← isDefEq nE mE) && (← isDefEq mE zE) then
        let a ← qParenIf (qtermPrec aRaw < 70) aRaw
        let b ← qParenIf (qtermPrec bRaw ≤ 70) bRaw
        `(qterm| $a * $b)
      else
        let zStx ← withNaryArg (4 + off) (withNaryArg 2 delab)
        `(qterm| mul($zStx, $aRaw, $bRaw))
    | QBinop.and wE =>
      if delabNatLit? wE == some 1 then
        let a ← qParenIf (qtermPrec aRaw ≤ 35) aRaw
        let b ← qParenIf (qtermPrec bRaw < 35) bRaw
        `(qterm| $a && $b)
      else
        let a ← qParenIf (qtermPrec aRaw < 60) aRaw
        let b ← qParenIf (qtermPrec bRaw ≤ 60) bRaw
        `(qterm| $a &&& $b)
    | QBinop.or wE =>
      if delabNatLit? wE == some 1 then
        let a ← qParenIf (qtermPrec aRaw ≤ 30) aRaw
        let b ← qParenIf (qtermPrec bRaw < 30) bRaw
        `(qterm| $a || $b)
      else
        let a ← qParenIf (qtermPrec aRaw < 55) aRaw
        let b ← qParenIf (qtermPrec bRaw ≤ 55) bRaw
        `(qterm| $a ||| $b)
    | QBinop.xor _ =>
      let a ← qParenIf (qtermPrec aRaw < 58) aRaw
      let b ← qParenIf (qtermPrec bRaw ≤ 58) bRaw
      `(qterm| $a ^^^ $b)
    | QBinop.slu _ =>
      let a ← qParenIf (qtermPrec aRaw < 75) aRaw
      let b ← qParenIf (qtermPrec bRaw ≤ 75) bRaw
      `(qterm| $a <<< $b)
    | QBinop.sru _ =>
      let a ← qParenIf (qtermPrec aRaw < 75) aRaw
      let b ← qParenIf (qtermPrec bRaw ≤ 75) bRaw
      `(qterm| $a >>> $b)
    | QBinop.srs _ =>
      let a ← qParenIf (qtermPrec aRaw < 75) aRaw
      let b ← qParenIf (qtermPrec bRaw ≤ 75) bRaw
      `(qterm| $a .>>> $b)
    | QBinop.eqBits _ =>
      let a ← qParenIf (qtermPrec aRaw ≤ 50) aRaw
      let b ← qParenIf (qtermPrec bRaw ≤ 50) bRaw
      `(qterm| $a == $b)
    | QBinop.compare signedE cmpE _ =>
      let a ← qParenIf (qtermPrec aRaw ≤ 50) aRaw
      let b ← qParenIf (qtermPrec bRaw ≤ 50) bRaw
      let signed := signedE.isConstOf ``Bool.true
      match cmpE.constName? with
      | some ``QCompare.lt => if signed then `(qterm| $a .< $b) else `(qterm| $a < $b)
      | some ``QCompare.le => if signed then `(qterm| $a .<= $b) else `(qterm| $a <= $b)
      | some ``QCompare.gt => if signed then `(qterm| $a .> $b) else `(qterm| $a > $b)
      | some ``QCompare.ge => if signed then `(qterm| $a .>= $b) else `(qterm| $a >= $b)
      | _ => failure
    | _ => failure
  | ``QExpr.ite | ``QFnExpr.ite =>
    let off := if nm == ``QExpr.ite then 1 else 0
    unless e.getAppNumArgs == 5 + off do failure
    let c ← withNaryArg (2 + off) delabQExprAt
    let t ← withNaryArg (3 + off) delabQExprAt
    let f ← withNaryArg (4 + off) delabQExprAt
    `(qterm| if $c then $t else $f)
  | ``QExpr.call | ``QFnExpr.call =>
    let off := if nm == ``QExpr.call then 1 else 0
    unless e.getAppNumArgs == 5 + off do failure
    let fStx ← withNaryArg (3 + off) (withOptions (·.setBool `pp.quartz false) delab)
    let argStx ← withNaryArg (4 + off) delabQExprAt
    if fStx.raw.isIdent then
      let fId : Ident := ⟨fStx.raw⟩
      `(qterm| $fId:ident($argStx))
    else
      return mkQSpliceCall fStx #[argStx]
  | _ => failure

private partial def delabQEExprAt : DelabM (TSyntax `qterm) := do
  try delabQEExprCore catch _ =>
    delabFallbackSplice (isQuartzExprHead (← getExpr))

private partial def delabQEExprCore : DelabM (TSyntax `qterm) := do
  let e ← getExpr
  let some nm := e.getAppFn.constName? | failure
  match nm with
  | ``QEExpr.ret | ``QFnEExpr.ret =>
    let off := if nm == ``QEExpr.ret then 1 else 0
    unless e.getAppNumArgs == 3 + off do failure
    withNaryArg (2 + off) delabQExprAt
  | ``QEExpr.letE | ``QFnEExpr.letE | ``QEExpr.bind | ``QFnEExpr.bind =>
    let off := if nm == ``QEExpr.letE || nm == ``QEExpr.bind then 1 else 0
    let isBind := nm == ``QEExpr.bind || nm == ``QFnEExpr.bind
    unless e.getAppNumArgs == 6 + off do failure
    let hintStr? := match e.getArg! (1 + off) with
      | .lit (.strVal s) => some s
      | _ => none
    let rhs ← withNaryArg (4 + off) (if isBind then delabQEExprAt else delabQExprAt)
    let (xId, body) ← delabBinderWithName (5 + off) hintStr? delabQEExprAt
    `(qterm| let $xId:ident := $rhs; $body)
  | ``QEExpr.ite | ``QFnEExpr.ite =>
    let off := if nm == ``QEExpr.ite then 1 else 0
    unless e.getAppNumArgs == 5 + off do failure
    let c ← withNaryArg (2 + off) delabQExprAt
    let t ← withNaryArg (3 + off) delabQEExprAt
    let f ← withNaryArg (4 + off) delabQEExprAt
    `(qterm| if $c then $t else $f)
  | ``QEExpr.case | ``QFnEExpr.case =>
    let off := if nm == ``QEExpr.case then 1 else 0
    unless e.getAppNumArgs == 7 + off do failure
    let scrut ← withNaryArg (4 + off) delabQExprAt
    let (lId, lBody) ← delabBinderWithName (5 + off) (some "l") delabQEExprAt
    let (rId, rBody) ← delabBinderWithName (6 + off) (some "r") delabQEExprAt
    let armL ← `(qmatchArm| | inl $lId:ident => $lBody)
    let armR ← `(qmatchArm| | inr $rId:ident => $rBody)
    `(qterm| match $scrut with $armL $armR)
  | ``QEExpr.upd | ``QFnEExpr.upd =>
    let off := if nm == ``QEExpr.upd then 1 else 0
    unless e.getAppNumArgs == 6 + off do failure
    let pExpr := e.getArg! (2 + off)
    let idxExpr := e.getArg! (3 + off)
    if let some fields := extractStructPathFields? pExpr then
      unless !fields.isEmpty && isZeroBitVec0 idxExpr do failure
      let s ← withNaryArg (4 + off) delabQExprAt
      let v ← withNaryArg (5 + off) delabQExprAt
      let fId := mkDottedIdent fields
      return ← `(qterm| { $s with $fId:ident := $v })
    match_expr pExpr with
    | QPath.array _ inner _ =>
      unless inner.isConstOf ``QPath.hole do failure
      let idxOk :=
        (off == 1 && idxExpr.isAppOfArity ``QExpr.binop 8 &&
          (idxExpr.getArg! 5).isAppOf ``QBinop.mkPair && isZeroBitVec0 (idxExpr.getArg! 7)) ||
        (off == 0 && idxExpr.isAppOfArity ``QFnExpr.binop 7 &&
          (idxExpr.getArg! 4).isAppOf ``QBinop.mkPair && isZeroBitVec0 (idxExpr.getArg! 6))
      unless idxOk do failure
      let sRaw ← withNaryArg (4 + off) delabQExprAt
      let s ← qParenIf (qtermPrec sRaw < 90) sRaw
      let i ← withNaryArg (3 + off) (withNaryArg (5 + off) delabQExprAt)
      let v ← withNaryArg (5 + off) delabQExprAt
      `(qterm| $s[$i := $v])
    | _ => failure
  | _ => failure

end

@[app_delab QExpr.const, app_delab QExpr.var, app_delab QExpr.get,
  app_delab QExpr.unop, app_delab QExpr.binop, app_delab QExpr.ite,
  app_delab QExpr.call, app_delab QExpr.tt, app_delab QExpr.btrue,
  app_delab QExpr.bfalse, app_delab QExpr.zero,
  app_delab QFnExpr.const, app_delab QFnExpr.var, app_delab QFnExpr.get,
  app_delab QFnExpr.unop, app_delab QFnExpr.binop, app_delab QFnExpr.ite,
  app_delab QFnExpr.call, app_delab QFnExpr.tt, app_delab QFnExpr.btrue,
  app_delab QFnExpr.bfalse, app_delab QFnExpr.zero]
def delabQExprTerm : Delab := do
  unless ← ppQuartzEnabled do failure
  let s ← delabQExprCore
  let qt ← `(quartzTerm| (quartz| $s))
  annotateTermInfo ⟨qt.raw⟩

@[app_delab QEExpr.ret, app_delab QEExpr.letE, app_delab QEExpr.bind,
  app_delab QEExpr.ite, app_delab QEExpr.case, app_delab QEExpr.upd,
  app_delab QFnEExpr.ret, app_delab QFnEExpr.letE, app_delab QFnEExpr.bind,
  app_delab QFnEExpr.ite, app_delab QFnEExpr.case, app_delab QFnEExpr.upd]
def delabQEExprTerm : Delab := do
  unless ← ppQuartzEnabled do failure
  let s ← delabQEExprCore
  let qt ← `(quartzTerm| (quartz| $s))
  annotateTermInfo ⟨qt.raw⟩

@[app_delab QFn.mk]
def delabQFnTerm : Delab := do
  unless ← ppQuartzEnabled do failure
  let e ← getExpr
  unless e.isAppOfArity ``QFn.mk 4 do failure
  let (xId, body) ← delabBinderWithName 3 (some "x") delabQEExprAt
  let fnStx ← `(qterm| fun $xId:ident => $body)
  let qt ← `(quartzTerm| (quartz| $fnStx))
  annotateTermInfo ⟨qt.raw⟩

end LeanQbe.T.Examples.Quartz.Elab

end
