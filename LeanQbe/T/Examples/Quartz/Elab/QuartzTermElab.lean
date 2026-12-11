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

public meta section

namespace LeanQbe.T.Examples.Quartz.Elab

open Lean Meta Elab Term

/-! ## 1. Flavor & AST Builder Helpers -/

private inductive QFlavor where
  | firstOrder (var fn : Expr)
  | higherOrder (var : Expr)

private inductive QMode where
  | expr
  | eexpr
  | fn
  | fns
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

private def QFlavor.isVarExpr (fl : QFlavor) (e : Expr) : Bool :=
  match fl with
  | .firstOrder _ _ => e.isAppOfArity ``QExpr.var 4
  | .higherOrder _ => e.isAppOfArity ``QFnExpr.var 3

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

private def arrayIdxWidthMeta (n : Nat) : Nat :=
  if n ≤ 1 then 1 else Nat.log2 (n - 1) + 1

private def mkBitVecLitExpr (wExpr vExpr : Expr) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) wExpr vExpr

private def resolveQType (stx : Term) : TermElabM Expr :=
  withRef stx do
    -- Fast path: direct `QType` expression (checking MessageLog since `elabTermEnsuringType`
    -- logs errors instead of throwing)
    let saved ← saveState
    let initMsgs ← Core.getMessageLog
    Core.setMessageLog {}
    let direct? : Option Expr ← try
      let e ← elabTermEnsuringType stx (mkConst ``QType)
      synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      let newMsgs ← Core.getMessageLog
      if newMsgs.hasErrors || e.hasSorry then
        restoreState saved
        pure none
      else
        Core.setMessageLog (initMsgs ++ newMsgs)
        pure (some e)
    catch _ =>
      restoreState saved
      pure none
    if let some e := direct? then
      return e
    -- Fallback: auto-resolve `quartz_struct!` / `quartz_enum!` Lean types `S args...` to `S.qtype`
    let saved2 ← saveState
    let initMsgs2 ← Core.getMessageLog
    Core.setMessageLog {}
    let fallback? : Option Expr ← try
      let tyE ← elabTerm stx none
      synthesizeSyntheticMVarsNoPostponing
      let tyE ← instantiateMVars tyE
      let newMsgs ← Core.getMessageLog
      if newMsgs.hasErrors || tyE.hasSorry then
        restoreState saved2
        pure none
      else
        let tryResolveStructQType (e : Expr) : TermElabM (Option Expr) := do
          let head := e.getAppFn
          let args := e.getAppArgs
          if let .const typeName _ := head then
            let env ← getEnv
            let qtypeNm? :=
              let cand := Name.str typeName "qtype"
              if env.contains cand then some cand
              else
                let priv := mkPrivateName env cand
                if env.contains priv then some priv else none
            if let some qtypeNm := qtypeNm? then
              let res := mkAppN (mkConst qtypeNm) args
              if ← isDefEq (← inferType res) (mkConst ``QType) then
                return some res
          return none
        let resolved? ← match ← tryResolveStructQType tyE with
          | some r => pure (some r)
          | none => tryResolveStructQType (← whnf tyE)
        if let some res := resolved? then
          Core.setMessageLog (initMsgs2 ++ newMsgs)
          pure (some res)
        else
          restoreState saved2
          pure none
    catch _ =>
      restoreState saved2
      pure none
    if let some e := fallback? then
      return e
    -- Re-run with `QType` to emit the canonical Lean error at `stx`
    let e ← elabTermEnsuringType stx (mkConst ``QType)
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e

private def checkSameLineMissingSemi (valStx semiOpt bodyStx : Syntax) : TermElabM Unit := do
  if semiOpt.isNone then
    let fm ← getFileMap
    if let (some endPos, some startPos) := (valStx.getTailPos?, bodyStx.getPos?) then
      if (fm.toPosition endPos).line == (fm.toPosition startPos).line then
        throwErrorAt bodyStx "quartz: expected `;` or newline after `let` binding value"

private def unwrapQChoice (stx : Syntax) : Syntax :=
  if stx.isOfKind choiceKind then
    match stx.getArgs.find? (fun a => a.getKind == ``qIndex) with
    | some idx => idx
    | none =>
      match stx.getArgs.find? (fun a => a.getKind == ``qCallArgQTerm) with
      | some qa => qa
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
  else if stx.getKind == ``qSpliceIdent || stx.getKind == ``qPatSpliceIdent then
    some (true, stx[1])
  else if stx.getKind == ``qSpliceTerm || stx.getKind == ``qPatSpliceTerm then
    some (false, stx[2])
  else none

/-- Returns `true` if `stx` contains any `$x`/`$(e)` splice anywhere inside its `qterm` subtree. -/
private partial def hasSpliceSubterm (stx : Syntax) : Bool :=
  let stx := unwrapQChoice stx
  if (extractSpliceTerm? stx).isSome then true
  else
    let k := stx.getKind
    if k == ``qBvLit || k == ``qBvLitSplice || k == ``qConst then false
    else stx.getArgs.any hasSpliceSubterm

private def isSumPatKind (k : SyntaxNodeKind) : Bool :=
  k == ``qPatInl || k == ``qPatDotInl || k == ``qPatLeft ||
  k == ``qPatInr || k == ``qPatDotInr || k == ``qPatRight

private def isInlPatKind (k : SyntaxNodeKind) : Bool :=
  k == ``qPatInl || k == ``qPatDotInl || k == ``qPatLeft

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

/-- Syntactic check: does `stx` contain any extended-only Quartz construct (`let`, struct
literal/update, array update, or sum `match`) anywhere in its `qterm` sub-tree?
Intentionally returns `false` on opaque splices `$e`/`$(e)` so `(quartz| $e + 1#8)` keeps
pure `QExpr` inference when no expected type is provided. -/
private partial def hasExtendedSubterm (stx : Syntax) : Bool :=
  let stx := unwrapQChoice stx
  if (extractSpliceTerm? stx).isSome then false
  else
    let k := stx.getKind
    if (mkBinopMeta k).isSome then
      hasExtendedSubterm stx[0] || hasExtendedSubterm stx[2]
    else
      match k with
      | ``qLet | ``qLetPat | ``qStructUpd | ``qStructLit
      | ``qArrayUpd | ``qArrayUpdNum | ``qArrayLit => true
      | ``qParen => hasExtendedSubterm stx[1]
      | ``qTuple =>
        hasExtendedSubterm stx[1] || stx[3].getSepArgs.any hasExtendedSubterm
      | ``qIte =>
        hasExtendedSubterm stx[1] || hasExtendedSubterm stx[3] || hasExtendedSubterm stx[5]
      | ``qMatch =>
        hasExtendedSubterm stx[1] ||
        stx[3].getArgs.any fun arm =>
          arm[1].getSepArgs.any (fun p => isSumPatKind p.getKind) ||
          hasExtendedSubterm arm[3]
      | ``qNeg | ``qBitNot | ``qBoolNot | ``qInl | ``qInr => hasExtendedSubterm stx[1]
      | ``qZext | ``qSext => hasExtendedSubterm stx[4]
      | ``qSliceFn => hasExtendedSubterm stx[2]
      | ``qMulFn => hasExtendedSubterm stx[4] || hasExtendedSubterm stx[6]
      | ``qMul | ``qAppend | ``qNe | ``qBoolAnd | ``qBoolOr =>
        hasExtendedSubterm stx[0] || hasExtendedSubterm stx[2]
      | ``qProjNum | ``qProjSci | ``qProjField | ``qSliceRange | ``qIndexNum =>
        hasExtendedSubterm stx[0]
      | ``qIndex => hasExtendedSubterm stx[0] || hasExtendedSubterm stx[2]
      | ``qCallExpr =>
        stx[2].getSepArgs.any fun a =>
          let a := unwrapQChoice a
          a.getKind == ``qCallArgQTerm && hasExtendedSubterm a[0]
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
  return some (mkConst qt, mkApp (mkConst tq) (mkConst ctorName))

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
    | QFns v f _ _ => return .firstOrder v f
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

private def ensureFirstOrderFlavor (fl : QFlavor) : TermElabM (Expr × Expr) := do
  match fl with
  | .firstOrder v f => return (v, f)
  | .higherOrder v =>
    let fnSort := Expr.forallE `a (Lean.mkConst ``QType)
      (Expr.forallE `b (Lean.mkConst ``QType) (.sort 1) .default) .default
    let f ← mkFreshExprMVar (some fnSort)
    return (v, f)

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
    | QFns v f a b => return (.firstOrder v f, .fns, none, some (a, b))
    | _ => pure ()
  let fl ← detectFlavorFromLCtx
  let k := (unwrapQChoice bodyStx).getKind
  if k == ``qUseFn || k == ``qLetFn || k == ``qRetFn || k == ``qRetFnDyn then
    let (v, f) ← ensureFirstOrderFlavor fl
    return (.firstOrder v f, .fns, none, none)
  if k == ``qFun || k == ``qFunTyped then
    return (.higherOrder fl.var, .fn, none, none)
  let mode := if hasExtendedSubterm bodyStx then .eexpr else .expr
  return (fl, mode, none, none)

private def isQuartzExprType? (ty : Expr) : MetaM (Option (Bool × Expr)) := do
  let tyW ← whnf (← instantiateMVars ty)
  match_expr tyW with
  | QExpr _ _ t => return some (false, t)
  | QFnExpr _ t => return some (false, t)
  | QEExpr _ _ t => return some (true, t)
  | QFnEExpr _ t => return some (true, t)
  | _ => return none

/-- Check whether `ty` matches a Quartz expression type for `fl`, unifying `var`/`fn` params.
Returns `some (isExtended, qTy)`. -/
private def matchFlavorExprType? (fl : QFlavor) (ty : Expr) : MetaM (Option (Bool × Expr)) := do
  let tyW ← whnf (← instantiateMVars ty)
  match fl with
  | .firstOrder flV flF =>
    match_expr tyW with
    | QExpr v f t =>
      if (← isDefEq v flV) && (← isDefEq f flF) then return some (false, t)
      else return none
    | QEExpr v f t =>
      if (← isDefEq v flV) && (← isDefEq f flF) then return some (true, t)
      else return none
    | _ => return none
  | .higherOrder flV =>
    match_expr tyW with
    | QFnExpr v t =>
      if ← isDefEq v flV then return some (false, t) else return none
    | QFnEExpr v t =>
      if ← isDefEq v flV then return some (true, t) else return none
    | _ => return none

/-- Check whether `ty` is already a Quartz function type (`fn a b` or `QFn var a b`) WITHOUT
unfolding `fn` (so `QType.interpFn` is not mistakenly unfolded to a Pi-type). -/
private def isQuartzFnType (fl : QFlavor) (ty : Expr) : MetaM Bool := do
  let ty ← instantiateMVars ty
  match fl with
  | .firstOrder _ flF =>
    match ty with
    | .app (.app fHead _) _ =>
      withTransparency .instances (isDefEq fHead flF)
    | _ => return false
  | .higherOrder flV =>
    let tyW ← whnf ty
    match_expr tyW with
    | QFn v _ _ => isDefEq v flV
    | _ => return false

/-! ## 3. Bitvector Width/Value, Bitmask Pattern & Splice Helpers -/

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

private def elabQBvWidth (wStx : Syntax) : TermElabM Expr :=
  withRef wStx do
    match wStx.getKind with
    | ``qBvWidthNum =>
      let nLit : TSyntax `num := ⟨wStx[0]⟩
      return mkNatLit nLit.getNat
    | ``qBvWidthIdent =>
      let e ← elabTermEnsuringType wStx[0] (mkConst ``Nat)
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    | ``qBvWidthParen =>
      let e ← elabTermEnsuringType wStx[1] (mkConst ``Nat)
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    | _ => throwErrorAt wStx "quartz: invalid bitvector width `{wStx}`"

/-- Elaborate a spliced bitvector value `$v` / `$(e)` at width `wE`.
Accepts either `Nat` (wrapping with `BitVec.ofNat wE`) or `BitVec wE` directly. -/
private def elabQBvSpliceValue (vStx : Syntax) (wE : Expr) : TermElabM Expr := do
  if let some nE ← tryElabSpliceAs vStx (mkConst ``Nat) then
    return mkBitVecLitExpr wE nE
  let bvTy := mkApp (mkConst ``BitVec) wE
  if let some bvE ← tryElabSpliceAs vStx bvTy then
    return bvE
  -- Re-run with `Nat` to emit a crisp Lean type error anchored at `vStx`
  withRef vStx do
    let nE ← elabTermEnsuringType vStx (mkConst ``Nat)
    synthesizeSyntheticMVarsNoPostponing
    return mkBitVecLitExpr wE (← instantiateMVars nE)

/-- Parse a `b"10??"` bitmask string into `(width, mask, value)` (MSB first).
Accepts `0`, `1`, `?`, `x`, `X`, and `_` (visual separator). -/
private def parseBitMaskStr (ref : Syntax) (s : String) : TermElabM (Nat × Nat × Nat) := do
  let mut width := 0
  let mut mask := 0
  let mut val := 0
  for ch in s.toList do
    match ch with
    | '_' => pure ()
    | '0' =>
      width := width + 1
      mask := mask * 2 + 1
      val := val * 2
    | '1' =>
      width := width + 1
      mask := mask * 2 + 1
      val := val * 2 + 1
    | '?' | 'x' | 'X' =>
      width := width + 1
      mask := mask * 2
      val := val * 2
    | c =>
      throwErrorAt ref
        "quartz: invalid character '{c}' in bitmask pattern (expected '0', '1', '?', 'x', or '_')"
  if width == 0 then
    throwErrorAt ref "quartz: bitmask pattern must contain at least one bit"
  return (width, mask, val)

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
    | ``qConst | ``qDefault | ``qStructLit | ``qInl | ``qInr | ``qMul => true
    | ``qParen => needsExpectedQTy stx[1]
    | _ => false

private def mkCompareExpr (signed : Bool) (cmp : QCompare) (w : Expr) : Expr :=
  let sE := Lean.mkConst (if signed then ``Bool.true else ``Bool.false)
  let cE := Lean.mkConst <| match cmp with
    | .lt => ``QCompare.lt
    | .le => ``QCompare.le
    | .gt => ``QCompare.gt
    | .ge => ``QCompare.ge
  mkApp3 (Lean.mkConst ``QBinop.compare) sE cE w

/-- Elaborate a single bitvector/bool/enum/bitmask pattern into a boolean condition on `scrutE`.
Returns `none` for wildcard `_`. -/
private def elabPatternCond (fl : QFlavor) (pat : Syntax) (scrutE scrutW : Expr) :
    TermElabM (Option Expr) := do
  let bitsW := mkApp (mkConst ``QType.bits) scrutW
  let mkEq (valE : Expr) : Expr :=
    fl.mkBinop bitsW bitsW (mkConst ``QType.bool)
      (mkApp (mkConst ``QBinop.eqBits) scrutW) scrutE (fl.mkConst bitsW valE)
  match pat.getKind with
  | ``qPatWild => return none
  | ``qPatTrue =>
    ensureQTypeEq pat "pattern `true`" (mkConst ``QType.bool) bitsW
    return some (mkEq (mkBitVecLitExpr (mkNatLit 1) (mkNatLit 1)))
  | ``qPatFalse =>
    ensureQTypeEq pat "pattern `false`" (mkConst ``QType.bool) bitsW
    return some (mkEq (mkBitVecLitExpr (mkNatLit 1) (mkNatLit 0)))
  | ``qPatBv =>
    let vLit : TSyntax `num := ⟨pat[0]⟩
    let wE ← elabQBvWidth pat[2]
    ensureQTypeEq pat "bitvector pattern width mismatch" bitsW (mkApp (mkConst ``QType.bits) wE)
    return some (mkEq (mkBitVecLitExpr wE (mkNatLit vLit.getNat)))
  | ``qPatBvSplice =>
    let some (_, vStx) := extractSpliceTerm? pat[0]
      | throwErrorAt pat[0] "quartz: expected `$v` or `$(e)` before `#` in bitvector pattern"
    let wE ← elabQBvWidth pat[2]
    ensureQTypeEq pat "bitvector pattern width mismatch" bitsW (mkApp (mkConst ``QType.bits) wE)
    let vE ← elabQBvSpliceValue vStx wE
    return some (mkEq vE)
  | ``qPatMask =>
    let sLit : TSyntax `str := ⟨pat[1]⟩
    let (w, mask, val) ← parseBitMaskStr pat sLit.getString
    let wE := mkNatLit w
    ensureQTypeEq pat "bitmask pattern width mismatch" bitsW (mkApp (mkConst ``QType.bits) wE)
    if mask == (1 <<< w) - 1 then
      return some (mkEq (mkBitVecLitExpr wE (mkNatLit val)))
    else if mask == 0 then
      return some fl.mkBTrue
    else
      let masked := fl.mkBinop bitsW bitsW bitsW (mkApp (mkConst ``QBinop.and) scrutW)
        scrutE (fl.mkConst bitsW (mkBitVecLitExpr wE (mkNatLit mask)))
      return some (fl.mkBinop bitsW bitsW (mkConst ``QType.bool)
        (mkApp (mkConst ``QBinop.eqBits) scrutW) masked
        (fl.mkConst bitsW (mkBitVecLitExpr wE (mkNatLit val))))
  | ``qPatEnum =>
    let id : Ident := ⟨pat[0]⟩
    let some (eQTy, eVal) ← findEnumConst? id
      | throwErrorAt id "quartz: unknown enum pattern `{id.getId}`"
    ensureQTypeEq id "enum pattern width mismatch" bitsW eQTy
    return some (mkEq eVal)
  | _ =>
    throwErrorAt pat "quartz: invalid bitvector match pattern"

private def unwrapQCallArgAsQTerm (argStx : Syntax) : TermElabM Syntax := do
  let argStx := unwrapQChoice argStx
  if (extractSpliceTerm? argStx).isSome then
    return argStx
  match argStx.getKind with
  | ``qCallArgQTerm => return argStx[0]
  | ``qCallArgNat =>
    let nLit : TSyntax `num := ⟨argStx[0]⟩
    throwErrorAt argStx
      "quartz: bare Nat literal `{nLit.getNat}` is only valid for a spliced combinator"
  | _ => return argStx

/-- Elaborate a `qcallArg` as an ordinary Lean term of expected type `domTy` (for non-Quartz
parameters of a spliced combinator like `$rotl8(x, 1)` or `$csrWrHit(we, adr, bank, 0)`). -/
private def elabCallArgAsLeanTerm (argStx : Syntax) (domTy : Expr) : TermElabM Expr := do
  let argStx := unwrapQChoice argStx
  withRef argStx do
    if let some (_, inner) := extractSpliceTerm? argStx then
      let e ← elabTermEnsuringType inner domTy
      synthesizeSyntheticMVarsNoPostponing
      return ← instantiateMVars e
    match argStx.getKind with
    | ``qCallArgNat =>
      let e ← elabTermEnsuringType argStx[0] domTy
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    | ``qCallArgQTerm =>
      let q := unwrapQChoice argStx[0]
      if let some (_, inner) := extractSpliceTerm? q then
        let e ← elabTermEnsuringType inner domTy
        synthesizeSyntheticMVarsNoPostponing
        return ← instantiateMVars e
      match q.getKind with
      | ``qIdent =>
        let e ← elabTermEnsuringType q[0] domTy
        synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
      | ``qTrue =>
        let e ← elabTermEnsuringType (mkIdent ``Bool.true) domTy
        synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
      | ``qFalse =>
        let e ← elabTermEnsuringType (mkIdent ``Bool.false) domTy
        synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
      | ``qBvLit =>
        let vLit : TSyntax `num := ⟨q[0]⟩
        let wE ← elabQBvWidth q[2]
        let bvE := mkBitVecLitExpr wE (mkNatLit vLit.getNat)
        unless ← isDefEq (mkApp (mkConst ``BitVec) wE) domTy do
          throwErrorAt q
            "quartz: combinator arg type mismatch: expected `{domTy}`, got `BitVec {wE}`"
        return bvE
      | ``qBvLitSplice =>
        let some (_, vStx) := extractSpliceTerm? q[0]
          | throwErrorAt q[0] "quartz: expected `$v` or `$(e)` before `#` in bitvector literal"
        let wE ← elabQBvWidth q[2]
        let bvE ← elabQBvSpliceValue vStx wE
        unless ← isDefEq (mkApp (mkConst ``BitVec) wE) domTy do
          throwErrorAt q
            "quartz: combinator arg type mismatch: expected `{domTy}`, got `BitVec {wE}`"
        return bvE
      | _ =>
        throwErrorAt q
          "quartz: expected Lean term of type `{domTy}` (use `$(...)` for compound terms)"
    | _ =>
      throwErrorAt argStx "quartz: invalid combinator argument `{argStx}`"

/-! ## 4. Core `TermElabM` Recursive Elaborator (`elabQExpr`, `elabQEExpr`, `elabQFn`, `QFns`) -/

mutual

/-- CPS ANF auto-lifter for extended (`QEExpr`/`QFnEExpr`) mode:
- If `stx` is pure, elaborates directly with `elabQExpr` (zero extra `.bind`).
- If `stx` contains an extended subterm (or is an extended splice), elaborates with `elabQEExpr`,
  binds the result via `.bind`, and invokes `k` with the bound variable. -/
private partial def withLiftedQExpr (fl : QFlavor) (stx : Syntax)
    (expectedQTy? : Option Expr) (hint : String)
    (k : Expr → Expr → TermElabM (Expr × Expr)) : TermElabM (Expr × Expr) := do
  let stx := unwrapQChoice stx
  if hasExtendedSubterm stx then
    let (extE, extTy) ← elabQEExpr fl stx expectedQTy?
    let (bodyLam, bodyTy) ←
      withLocalDeclD (Name.mkSimple hint) (mkApp fl.var extTy) fun vFVar => do
        let (bE, bTy) ← k (fl.mkVar extTy vFVar) extTy
        return (← mkLambdaFVars #[vFVar] bE, bTy)
    return (fl.mkBind (mkStrLit hint) extTy bodyTy extE bodyLam, bodyTy)
  if let some (_, tStx) := extractSpliceTerm? stx then
    let expTy1 ← expectedQTy?.getDM (mkFreshExprMVar (some (Lean.mkConst ``QType)))
    if let some e ← tryElabSpliceAs tStx (fl.exprTy expTy1) then
      return ← k e (← instantiateMVars expTy1)
    let expTy2 ← expectedQTy?.getDM (mkFreshExprMVar (some (Lean.mkConst ``QType)))
    if let some extE ← tryElabSpliceAs tStx (fl.eexprTy expTy2) then
      let extTy ← instantiateMVars expTy2
      let (bodyLam, bodyTy) ←
        withLocalDeclD (Name.mkSimple hint) (mkApp fl.var extTy) fun vFVar => do
          let (bE, bTy) ← k (fl.mkVar extTy vFVar) extTy
          return (← mkLambdaFVars #[vFVar] bE, bTy)
      return (fl.mkBind (mkStrLit hint) extTy bodyTy extE bodyLam, bodyTy)
  let (e, ty) ← elabQExpr fl stx expectedQTy?
  k e ty

/-- CPS combinator application: steps through explicit binders of `curFn`, auto-elaborating
`QExpr`/`QFnExpr` args (lifting extended subterms when `isExt = true`), `QEExpr`/`QFnEExpr` args,
and ordinary Lean args (`Nat`, `Bool`, `BitVec`, `$(...)`). -/
private partial def elabCombinatorArgs (fl : QFlavor) (isExt : Bool) (callRef fRef : Syntax)
    (curFn curTy : Expr) (args : List Syntax) (expectedQTy? : Option Expr) :
    TermElabM (Expr × Expr) := do
  -- Instantiate leading implicit / instance binders before matching the next explicit arg
  let mut f := curFn
  let mut ty ← whnf (← instantiateMVars curTy)
  while ty.isForall && !ty.binderInfo.isExplicit do
    let dom := ty.bindingDomain!
    let arg ←
      if ty.binderInfo.isInstImplicit then
        match ← trySynthInstance dom with
        | .some inst => pure inst
        | _ => mkFreshExprMVar (some dom) .synthetic
      else
        mkFreshExprMVar (some dom)
    f := mkApp f arg
    ty ← whnf (← instantiateMVars (ty.bindingBody!.instantiate1 arg))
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
    if let some exp := expectedQTy? then
      ensureQTypeEq callRef "combinator call result type mismatch" exp resQTy
    let resQTy ← instantiateMVars resQTy
    if isExt && !resIsExt then
      return (fl.mkRet resQTy fInst, resQTy)
    else
      return (fInst, resQTy)
  | argStx :: rest =>
    unless ty.isForall do
      throwErrorAt argStx "quartz: too many arguments supplied to combinator `{fRef}`"
    let dom := ty.bindingDomain!
    let body := ty.bindingBody!
    if let some (paramIsExt, paramQTy) ← matchFlavorExprType? fl dom then
      let qArgStx ← unwrapQCallArgAsQTerm argStx
      if paramIsExt then
        let (valE, valQTy) ← elabQEExpr fl qArgStx (some paramQTy)
        ensureQTypeEq qArgStx "combinator argument type mismatch" paramQTy valQTy
        let nextFn := mkApp f valE
        let nextTy ← instantiateMVars (body.instantiate1 valE)
        elabCombinatorArgs fl isExt callRef fRef nextFn nextTy rest expectedQTy?
      else if isExt then
        withLiftedQExpr fl qArgStx (some paramQTy) "anf_arg" fun valE valQTy => do
          ensureQTypeEq qArgStx "combinator argument type mismatch" paramQTy valQTy
          let nextFn := mkApp f valE
          let nextTy ← instantiateMVars (body.instantiate1 valE)
          elabCombinatorArgs fl isExt callRef fRef nextFn nextTy rest expectedQTy?
      else
        let (valE, valQTy) ← elabQExpr fl qArgStx (some paramQTy)
        ensureQTypeEq qArgStx "combinator argument type mismatch" paramQTy valQTy
        let nextFn := mkApp f valE
        let nextTy ← instantiateMVars (body.instantiate1 valE)
        elabCombinatorArgs fl isExt callRef fRef nextFn nextTy rest expectedQTy?
    else
      let valE ← elabCallArgAsLeanTerm argStx dom
      let nextFn := mkApp f valE
      let nextTy ← instantiateMVars (body.instantiate1 valE)
      elabCombinatorArgs fl isExt callRef fRef nextFn nextTy rest expectedQTy?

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

/-- CPS tuple elaboration in extended mode: auto-lifts any extended element via `.bind`
while propagating expected `QType.pair` component types down into struct literals. -/
private partial def withLiftedTupleElems (fl : QFlavor) (elems : List Syntax)
    (expectedQTy? : Option Expr)
    (k : Expr → Expr → TermElabM (Expr × Expr)) : TermElabM (Expr × Expr) := do
  match elems with
  | [] => k fl.mkTt (mkConst ``QType.unit)
  | [e] => withLiftedQExpr fl e expectedQTy? "anf_elem" k
  | e :: rest =>
    let (expA?, expB?) ← match expectedQTy? with
      | some exp =>
        let expW ← whnf (← instantiateMVars exp)
        match_expr expW with
        | QType.pair a b => pure (some a, some b)
        | _ => pure (none, none)
      | none => pure (none, none)
    withLiftedQExpr fl e expA? "anf_fst" fun aExpr aTy =>
      withLiftedTupleElems fl rest expB? fun bExpr bTy => do
        let pairTy := mkApp2 (mkConst ``QType.pair) aTy bTy
        let op := mkApp2 (mkConst ``QBinop.mkPair) aTy bTy
        let res := fl.mkBinop aTy bTy pairTy op aExpr bExpr
        if let some exp := expectedQTy? then
          ensureQTypeEq e "tuple type mismatch" exp pairTy
        k res pairTy

private partial def elabQCall (fl : QFlavor) (isExt : Bool) (stx : Syntax)
    (expectedQTy? : Option Expr) : TermElabM (Expr × Expr) := do
  let callee := unwrapQChoice stx[0]
  let argsArr := stx[2].getSepArgs
  if let some (_, fStx) := extractSpliceTerm? callee then
    let anyNatArg := argsArr.any fun a => (unwrapQChoice a).getKind == ``qCallArgNat
    let fE ← withRef fStx do
      elabTerm fStx none
    let fTy ← instantiateMVars (← inferType fE)
    if !anyNatArg && (← isQuartzFnType fl fTy) then
      -- Spliced Quartz `fn` / `QFn` (e.g. `$(parametricAdder 8)(x, 1#8)`)
      let expectedDom? : Option Expr ← do
        let fTyI ← instantiateMVars fTy
        match fl with
        | .firstOrder _ _ =>
          match fTyI with
          | .app (.app _ a) _ => pure (some (← instantiateMVars a))
          | _ => pure none
        | .higherOrder _ =>
          let fTyW ← whnf fTyI
          match_expr fTyW with
          | QFn _ a _ => pure (some (← instantiateMVars a))
          | _ => pure none
      let qArgs ← argsArr.toList.mapM unwrapQCallArgAsQTerm
      let finishCall (argE argTy : Expr) : TermElabM (Expr × Expr) := do
        let retTy ← expectedQTy?.getDM (mkFreshExprMVar (some (Lean.mkConst ``QType)))
        let fnExpTy := fl.fnTy argTy retTy
        unless ← isDefEq fTy fnExpTy do
          throwErrorAt fStx
            "quartz: function type mismatch: expected `{fnExpTy}`, got `{fTy}`"
        synthesizeSyntheticMVarsNoPostponing
        let fE ← instantiateMVars fE
        let retTy ← instantiateMVars retTy
        let callE := fl.mkCall argTy retTy fE argE
        return (if isExt then fl.mkRet retTy callE else callE, retTy)
      if isExt then
        return ← withLiftedTupleElems fl qArgs expectedDom? finishCall
      else
        let (argE, argTy) ← elabQTupleElems fl qArgs expectedDom?
        return ← finishCall argE argTy
    let fTyW ← whnf fTy
    if fTyW.isForall then
      return ← elabCombinatorArgs fl isExt stx fStx fE fTy argsArr.toList expectedQTy?
    -- Fall back to enforcing `fl.fnTy` for a crisp error message
    let qArgs ← argsArr.toList.mapM unwrapQCallArgAsQTerm
    let (argE, argTy) ← elabQTupleElems fl qArgs none
    let retTy ← expectedQTy?.getDM (mkFreshExprMVar (some (Lean.mkConst ``QType)))
    let fnExpTy := fl.fnTy argTy retTy
    let fE2 ← withRef fStx do
      let e ← elabTermEnsuringType fStx fnExpTy
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    let retTy ← instantiateMVars retTy
    let callE := fl.mkCall argTy retTy fE2 argE
    return (if isExt then fl.mkRet retTy callE else callE, retTy)
  else if callee.getKind == ``qIdent then
    let fStx := callee[0]
    let qArgs ← argsArr.toList.mapM unwrapQCallArgAsQTerm
    -- Pre-inspect `fStx`'s domain type so struct literals & tuples in call args infer their `QType`
    let expectedDom? : Option Expr ← do
      let saved ← saveState
      try
        let fPre ← elabTerm fStx none
        let fPreTy ← instantiateMVars (← inferType fPre)
        let dom? ← match fl with
          | .firstOrder _ flF =>
            match fPreTy with
            | .app (.app fHead a) _ =>
              if ← withTransparency .instances (isDefEq fHead flF) then
                pure (some (← instantiateMVars a))
              else pure none
            | _ => pure none
          | .higherOrder flV =>
            let fPreTyW ← whnf fPreTy
            match_expr fPreTyW with
            | QFn v a _ =>
              if ← isDefEq v flV then pure (some (← instantiateMVars a)) else pure none
            | _ => pure none
        restoreState saved
        pure dom?
      catch _ =>
        restoreState saved
        pure none
    let finishCall (argE argTy : Expr) : TermElabM (Expr × Expr) := do
      let retTy ← expectedQTy?.getDM (mkFreshExprMVar (some (Lean.mkConst ``QType)))
      let fnExpTy := fl.fnTy argTy retTy
      let fE ← withRef fStx do
        let e ← elabTermEnsuringType fStx fnExpTy
        synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
      let retTy ← instantiateMVars retTy
      let callE := fl.mkCall argTy retTy fE argE
      return (if isExt then fl.mkRet retTy callE else callE, retTy)
    if isExt then
      withLiftedTupleElems fl qArgs expectedDom? finishCall
    else
      let (argE, argTy) ← elabQTupleElems fl qArgs expectedDom?
      finishCall argE argTy
  else
    throwErrorAt callee "quartz: call target must be a function name or `$f` / `$(f)`"

private partial def withSubQExpr (fl : QFlavor) (isExt : Bool) (stx : Syntax)
    (expectedQTy? : Option Expr) (hint : String)
    (k : Expr → Expr → TermElabM (Expr × Expr)) : TermElabM (Expr × Expr) :=
  if isExt then withLiftedQExpr fl stx expectedQTy? hint k
  else do
    let (e, ty) ← elabQExpr fl stx expectedQTy?
    k e ty

private partial def elabQExpr (fl : QFlavor) (stx : Syntax)
    (expectedQTy? : Option Expr) : TermElabM (Expr × Expr) :=
  withRef stx do
    let (res, ty) ← elabQExprCore fl stx expectedQTy?
    addTermInfo' stx res
    return (res, ty)

/-- Shared elaborator for pure-shape `qterm` nodes. When `isExt = false`, elaborates
subexpressions strictly as `QExpr`/`QFnExpr` and returns `(e, ty)`. When `isExt = true`,
ANF-lifts any extended subterms via `.bind` and wraps the resulting expression in `.ret`. -/
private partial def elabPureOrLifted (fl : QFlavor) (isExt : Bool) (stx : Syntax)
    (expectedQTy? : Option Expr) : TermElabM (Expr × Expr) := do
  let finish (e ty : Expr) : TermElabM (Expr × Expr) :=
    return (if isExt then fl.mkRet ty e else e, ty)
  let k := stx.getKind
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
    return ← withSubQExpr fl isExt lhsStx lhsExp? "anf_lhs" fun aExpr aTy => do
      let w ← expectBitsType lhsStx s!"operator `{sym}`" aTy
      let bitsW := mkApp (Lean.mkConst ``QType.bits) w
      let rhsExp? := if needsExpectedQTy rhsStx then some bitsW else none
      withSubQExpr fl isExt rhsStx rhsExp? "anf_rhs" fun bExpr bTy => do
        ensureQTypeEq rhsStx s!"width mismatch in `{sym}`" bitsW bTy
        let (opExpr, retTy) := match cmp? with
          | some cmp => (mkCompareExpr signed cmp w, Lean.mkConst ``QType.bool)
          | none =>
            if opName == ``QBinop.eqBits then
              (mkApp (Lean.mkConst ``QBinop.eqBits) w, Lean.mkConst ``QType.bool)
            else
              (mkApp (Lean.mkConst opName) w, bitsW)
        if let some exp := expectedQTy? then
          ensureQTypeEq stx s!"result type of `{sym}`" exp retTy
        finish (fl.mkBinop bitsW bitsW retTy opExpr aExpr bExpr) retTy
  match k with
  | ``qParen =>
    if isExt then elabQEExpr fl stx[1] expectedQTy? else elabQExpr fl stx[1] expectedQTy?
  | ``qUnit =>
    let ty := Lean.mkConst ``QType.unit
    if let some exp := expectedQTy? then ensureQTypeEq stx "unit literal `()`" exp ty
    finish fl.mkTt ty
  | ``qTuple =>
    let rest := stx[3].getSepArgs.toList
    if isExt then
      withLiftedTupleElems fl (stx[1] :: rest) expectedQTy? finish
    else
      elabQTupleElems fl (stx[1] :: rest) expectedQTy?
  | ``qTrue =>
    let ty := Lean.mkConst ``QType.bool
    if let some exp := expectedQTy? then ensureQTypeEq stx "boolean literal `true`" exp ty
    finish fl.mkBTrue ty
  | ``qFalse =>
    let ty := Lean.mkConst ``QType.bool
    if let some exp := expectedQTy? then ensureQTypeEq stx "boolean literal `false`" exp ty
    finish fl.mkBFalse ty
  | ``qBvLit =>
    let vLit : TSyntax `num := ⟨stx[0]⟩
    let wE ← elabQBvWidth stx[2]
    let ty := mkApp (Lean.mkConst ``QType.bits) wE
    if let some exp := expectedQTy? then ensureQTypeEq stx "bitvector literal" exp ty
    finish (fl.mkConst ty (mkBitVecLitExpr wE (mkNatLit vLit.getNat))) ty
  | ``qBvLitSplice =>
    let some (_, vStx) := extractSpliceTerm? stx[0]
      | throwErrorAt stx[0] "quartz: expected `$v` or `$(e)` before `#` in bitvector literal"
    let wE ← elabQBvWidth stx[2]
    let ty := mkApp (Lean.mkConst ``QType.bits) wE
    if let some exp := expectedQTy? then ensureQTypeEq stx "bitvector literal" exp ty
    let bvE ← elabQBvSpliceValue vStx wE
    finish (fl.mkConst ty bvE) ty
  | ``qConst =>
    let cStx : Term := ⟨stx[2]⟩
    let ty ← match expectedQTy? with
      | some t => pure t
      | none => mkFreshExprMVar (some (Lean.mkConst ``QType))
    let cExpr ← withRef cStx do
      let e ← elabTermEnsuringType cStx (mkApp (Lean.mkConst ``QType.interp) ty)
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    let ty ← instantiateMVars ty
    finish (fl.mkConst ty cExpr) ty
  | ``qDefaultTy =>
    let ty ← resolveQType ⟨stx[2]⟩
    if let some exp := expectedQTy? then ensureQTypeEq stx "`default(...)`" exp ty
    finish (fl.mkConst ty (mkApp (Lean.mkConst ``QType.default) ty)) ty
  | ``qDefault =>
    let some ty := expectedQTy?
      | throwErrorAt stx "quartz: `default` requires an expected `QType` (or write `default(T)`)"
    let ty ← instantiateMVars ty
    finish (fl.mkConst ty (mkApp (Lean.mkConst ``QType.default) ty)) ty
  | ``qZext | ``qSext =>
    let signed := k == ``qSext
    let mStx : Term := ⟨stx[2]⟩
    let mE ← withRef mStx do
      let e ← elabTermEnsuringType mStx (Lean.mkConst ``Nat)
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    withSubQExpr fl isExt stx[4] none "anf_arg" fun argE argTy => do
      let n ← expectBitsType stx[4] (if signed then "`sext`" else "`zext`") argTy
      let retTy := mkApp (Lean.mkConst ``QType.bits) mE
      if let some exp := expectedQTy? then
        ensureQTypeEq stx (if signed then "`sext`" else "`zext`") exp retTy
      let sE := Lean.mkConst (if signed then ``Bool.true else ``Bool.false)
      let op := mkApp3 (Lean.mkConst ``QUnop.resize) sE n mE
      finish (fl.mkUnop (mkApp (Lean.mkConst ``QType.bits) n) retTy op argE) retTy
  | ``qSliceFn =>
    let startE ← withRef stx[4] do
      let e ← elabTermEnsuringType stx[4] (Lean.mkConst ``Nat)
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    let lenE ← withRef stx[6] do
      let e ← elabTermEnsuringType stx[6] (Lean.mkConst ``Nat)
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    withSubQExpr fl isExt stx[2] none "anf_arg" fun argE argTy => do
      let n ← expectBitsType stx[2] "`slice`" argTy
      let retTy := mkApp (Lean.mkConst ``QType.bits) lenE
      if let some exp := expectedQTy? then ensureQTypeEq stx "`slice`" exp retTy
      let op := mkApp3 (Lean.mkConst ``QUnop.slice) n startE lenE
      finish (fl.mkUnop (mkApp (Lean.mkConst ``QType.bits) n) retTy op argE) retTy
  | ``qMulFn =>
    let zE ← withRef stx[2] do
      let e ← elabTermEnsuringType stx[2] (Lean.mkConst ``Nat)
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    withSubQExpr fl isExt stx[4] none "anf_lhs" fun aE aTy =>
      withSubQExpr fl isExt stx[6] none "anf_rhs" fun bE bTy => do
        let n ← expectBitsType stx[4] "`mul`" aTy
        let m ← expectBitsType stx[6] "`mul`" bTy
        let retTy := mkApp (Lean.mkConst ``QType.bits) zE
        if let some exp := expectedQTy? then ensureQTypeEq stx "`mul`" exp retTy
        let op := mkApp3 (Lean.mkConst ``QBinop.mul) n m zE
        finish (fl.mkBinop (mkApp (Lean.mkConst ``QType.bits) n)
          (mkApp (Lean.mkConst ``QType.bits) m) retTy op aE bE) retTy
  | ``qMul =>
    withSubQExpr fl isExt stx[0] none "anf_lhs" fun aE aTy => do
      let n ← expectBitsType stx[0] "operator `*`" aTy
      let bitsN := mkApp (Lean.mkConst ``QType.bits) n
      withSubQExpr fl isExt stx[2] (some bitsN) "anf_rhs" fun bE bTy => do
        let m ← expectBitsType stx[2] "operator `*`" bTy
        let zE ← match expectedQTy? with
          | some exp =>
            let expW ← whnf (← instantiateMVars exp)
            match_expr expW with
            | QType.bits z => pure z
            | _ => pure n
          | none => pure n
        let retTy := mkApp (Lean.mkConst ``QType.bits) zE
        if let some exp := expectedQTy? then ensureQTypeEq stx "operator `*`" exp retTy
        let op := mkApp3 (Lean.mkConst ``QBinop.mul) n m zE
        finish (fl.mkBinop bitsN (mkApp (Lean.mkConst ``QType.bits) m) retTy op aE bE) retTy
  | ``qAppend =>
    -- MSB-first `hi ++ lo` matching Lean `BitVec.append` (`QBinop.app lo hi`)
    withSubQExpr fl isExt stx[0] none "anf_hi" fun hiE hiTy =>
      withSubQExpr fl isExt stx[2] none "anf_lo" fun loE loTy => do
        let m ← expectBitsType stx[0] "operator `++`" hiTy
        let n ← expectBitsType stx[2] "operator `++`" loTy
        let retTy := mkApp (Lean.mkConst ``QType.bits) (mkApp2 (Lean.mkConst ``Nat.add) n m)
        if let some exp := expectedQTy? then ensureQTypeEq stx "operator `++`" exp retTy
        let op := mkApp2 (Lean.mkConst ``QBinop.app) n m
        finish (fl.mkBinop (mkApp (Lean.mkConst ``QType.bits) n)
          (mkApp (Lean.mkConst ``QType.bits) m) retTy op loE hiE) retTy
  | ``qNe =>
    withSubQExpr fl isExt stx[0] none "anf_lhs" fun aE aTy => do
      let w ← expectBitsType stx[0] "operator `!=`" aTy
      let bitsW := mkApp (Lean.mkConst ``QType.bits) w
      withSubQExpr fl isExt stx[2] (some bitsW) "anf_rhs" fun bE bTy => do
        ensureQTypeEq stx[2] "width mismatch in `!=`" bitsW bTy
        let eqOp := mkApp (Lean.mkConst ``QBinop.eqBits) w
        let eqE := fl.mkBinop bitsW bitsW (Lean.mkConst ``QType.bool) eqOp aE bE
        let notOp := mkApp (Lean.mkConst ``QUnop.isZero) (mkNatLit 1)
        let retTy := Lean.mkConst ``QType.bool
        if let some exp := expectedQTy? then ensureQTypeEq stx "operator `!=`" exp retTy
        finish (fl.mkUnop (Lean.mkConst ``QType.bool) retTy notOp eqE) retTy
  | ``qBoolAnd | ``qBoolOr =>
    let sym := if k == ``qBoolAnd then "&&" else "||"
    let boolTy := Lean.mkConst ``QType.bool
    withSubQExpr fl isExt stx[0] (if needsExpectedQTy stx[0] then some boolTy else none) "anf_lhs"
      fun aE aTy => do
        expectBoolType stx[0] s!"boolean operator `{sym}`" aTy
        withSubQExpr fl isExt stx[2] (if needsExpectedQTy stx[2] then some boolTy else none)
          "anf_rhs" fun bE bTy => do
            expectBoolType stx[2] s!"boolean operator `{sym}`" bTy
            if let some exp := expectedQTy? then ensureQTypeEq stx s!"operator `{sym}`" exp boolTy
            let op := mkApp (Lean.mkConst (if k == ``qBoolAnd then ``QBinop.and else ``QBinop.or))
              (mkNatLit 1)
            finish (fl.mkBinop boolTy boolTy boolTy op aE bE) boolTy
  | ``qNeg | ``qBitNot =>
    let isNeg := k == ``qNeg
    withSubQExpr fl isExt stx[1] expectedQTy? "anf_arg" fun e1 ty1 => do
      let w ← expectBitsType stx[1] (if isNeg then "unary `-`" else "unary `~~~`") ty1
      let bitsW := mkApp (Lean.mkConst ``QType.bits) w
      if let some exp := expectedQTy? then
        ensureQTypeEq stx (if isNeg then "unary `-`" else "unary `~~~`") exp bitsW
      let op := mkApp (Lean.mkConst (if isNeg then ``QUnop.opp else ``QUnop.not)) w
      finish (fl.mkUnop bitsW bitsW op e1) bitsW
  | ``qBoolNot =>
    withSubQExpr fl isExt stx[1] none "anf_arg" fun e1 ty1 => do
      let w ← expectBitsType stx[1] "unary `!`" ty1
      let bitsW := mkApp (Lean.mkConst ``QType.bits) w
      let boolTy := Lean.mkConst ``QType.bool
      if let some exp := expectedQTy? then ensureQTypeEq stx "unary `!`" exp boolTy
      finish (fl.mkUnop bitsW boolTy (mkApp (Lean.mkConst ``QUnop.isZero) w) e1) boolTy
  | ``qInl | ``qInr =>
    let isLeft := k == ``qInl
    let (expL?, expR?) ← match expectedQTy? with
      | some exp =>
        let expW ← whnf (← instantiateMVars exp)
        match_expr expW with
        | QType.either l r => pure (some l, some r)
        | _ => pure (none, none)
      | none => pure (none, none)
    withSubQExpr fl isExt stx[1] (if isLeft then expL? else expR?) "anf_arg" fun argE argTy => do
      let lTy ← if isLeft then pure argTy
        else expL?.getDM (mkFreshExprMVar (some (Lean.mkConst ``QType)))
      let rTy ← if isLeft then expR?.getDM (mkFreshExprMVar (some (Lean.mkConst ``QType)))
        else pure argTy
      let retTy := mkApp2 (Lean.mkConst ``QType.either) lTy rTy
      if let some exp := expectedQTy? then
        ensureQTypeEq stx (if isLeft then "`inl`" else "`inr`") exp retTy
      let op := mkApp2 (Lean.mkConst (if isLeft then ``QUnop.left else ``QUnop.right)) lTy rTy
      finish (fl.mkUnop argTy retTy op argE) retTy
  | ``qProjNum =>
    withSubQExpr fl isExt stx[0] none "anf_proj" fun baseE baseTy => do
      let nLit : TSyntax `num := ⟨stx[2]⟩
      let (path, leafTy) ← mkPairPath stx[2] nLit.getNat baseTy
      if let some exp := expectedQTy? then ensureQTypeEq stx "pair projection" exp leafTy
      finish (fl.mkGet leafTy path baseE fl.mkTt) leafTy
  | ``qProjSci =>
    withSubQExpr fl isExt stx[0] none "anf_proj" fun baseE baseTy => do
      let sLit : TSyntax `scientific := ⟨stx[2]⟩
      let some (m, true, 1) := sLit.raw.isScientificLit?
        | throwErrorAt sLit "quartz: invalid chained pair projection `{sLit}`"
      let (p1, t1) ← mkPairPath sLit (m / 10) baseTy
      let e1 := fl.mkGet t1 p1 baseE fl.mkTt
      let (p2, t2) ← mkPairPath sLit (m % 10) t1
      if let some exp := expectedQTy? then ensureQTypeEq stx "pair projection" exp t2
      finish (fl.mkGet t2 p2 e1 fl.mkTt) t2
  | ``qProjField =>
    withSubQExpr fl isExt stx[0] none "anf_proj" fun baseE baseTy => do
      let fId : Ident := ⟨stx[2]⟩
      let fields := fId.getId.eraseMacroScopes.components.map Name.toString
      let (res, leafTy) ← projectStructChain fl fId baseE baseTy fields
      if let some exp := expectedQTy? then ensureQTypeEq stx "struct field projection" exp leafTy
      finish res leafTy
  | ``qSliceRange =>
    let hiE ← withRef stx[2] do
      let e ← elabTermEnsuringType stx[2] (Lean.mkConst ``Nat)
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    let loE ← withRef stx[4] do
      let e ← elabTermEnsuringType stx[4] (Lean.mkConst ``Nat)
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    withSubQExpr fl isExt stx[0] none "anf_slice" fun baseE baseTy => do
      let n ← expectBitsType stx[0] "bit slice `[hi:lo]`" baseTy
      let lenE ← match (← evalStaticNat? hiE), (← evalStaticNat? loE) with
        | some hi, some lo =>
          if hi < lo then
            throwErrorAt stx
              "quartz: bit slice `[hi:lo]` requires `hi >= lo` (got `{hi} < {lo}`)"
          pure (mkNatLit (hi - lo + 1))
        | _, _ =>
          pure (mkApp2 (Lean.mkConst ``Nat.add)
            (mkApp2 (Lean.mkConst ``Nat.sub) hiE loE) (mkNatLit 1))
      let retTy := mkApp (Lean.mkConst ``QType.bits) lenE
      if let some exp := expectedQTy? then ensureQTypeEq stx "bit slice `[hi:lo]`" exp retTy
      let op := mkApp3 (Lean.mkConst ``QUnop.slice) n loE lenE
      finish (fl.mkUnop (mkApp (Lean.mkConst ``QType.bits) n) retTy op baseE) retTy
  | ``qIndexNum =>
    withSubQExpr fl isExt stx[0] none "anf_idx" fun baseE baseTy => do
      let idxLit : TSyntax `num := ⟨stx[2]⟩
      let baseTyW ← whnf (← instantiateMVars baseTy)
      match_expr baseTyW with
      | QType.bits n =>
        let retTy := Lean.mkConst ``QType.bool
        if let some exp := expectedQTy? then ensureQTypeEq stx "bit extract `[i]`" exp retTy
        let op := mkApp3 (Lean.mkConst ``QUnop.slice) n (mkNatLit idxLit.getNat) (mkNatLit 1)
        finish (fl.mkUnop baseTyW retTy op baseE) retTy
      | QType.array elemTy lenE =>
        let some n ← evalStaticNat? lenE
          | throwErrorAt stx[2]
              "quartz: bare `Nat` array index requires static array length (got `{lenE}`)"
        let k := idxLit.getNat
        if k ≥ n then
          throwErrorAt stx[2] "quartz: array index `{k}` out of bounds for length `{n}`"
        let idxW := arrayIdxWidthMeta n
        let idxWE := mkNatLit idxW
        let bitsW := mkApp (Lean.mkConst ``QType.bits) idxWE
        let idxE := fl.mkConst bitsW (mkBitVecLitExpr idxWE (mkNatLit k))
        if let some exp := expectedQTy? then ensureQTypeEq stx "array element" exp elemTy
        let path := mkApp3 (Lean.mkConst ``QPath.array) lenE (Lean.mkConst ``QPath.hole) idxWE
        let unitTy := Lean.mkConst ``QType.unit
        let idxPair := fl.mkBinop bitsW unitTy
          (mkApp2 (Lean.mkConst ``QType.pair) bitsW unitTy)
          (mkApp2 (Lean.mkConst ``QBinop.mkPair) bitsW unitTy) idxE fl.mkTt
        finish (fl.mkGet elemTy path baseE idxPair) elemTy
      | _ =>
        throwErrorAt stx[0]
          "quartz: bit extract `[i]` expects `QType.bits _`, got `{baseTyW}`"
  | ``qIndex =>
    withSubQExpr fl isExt stx[0] none "anf_arr" fun baseE baseTy => do
      let baseTyW ← whnf (← instantiateMVars baseTy)
      match_expr baseTyW with
      | QType.array elemTy lenE =>
        withSubQExpr fl isExt stx[2] none "anf_idx" fun idxE idxTy => do
          let idxW ← expectBitsType stx[2] "array index" idxTy
          if let some exp := expectedQTy? then ensureQTypeEq stx "array element" exp elemTy
          let path := mkApp3 (Lean.mkConst ``QPath.array) lenE (Lean.mkConst ``QPath.hole) idxW
          let unitTy := Lean.mkConst ``QType.unit
          let bitsW := mkApp (Lean.mkConst ``QType.bits) idxW
          let idxPair := fl.mkBinop bitsW unitTy
            (mkApp2 (Lean.mkConst ``QType.pair) bitsW unitTy)
            (mkApp2 (Lean.mkConst ``QBinop.mkPair) bitsW unitTy) idxE fl.mkTt
          finish (fl.mkGet elemTy path baseE idxPair) elemTy
      | QType.bits n =>
        if let some (_, natStx) := extractSpliceTerm? stx[2] then
          let idxE ← withRef natStx do
            let e ← elabTermEnsuringType natStx (Lean.mkConst ``Nat)
            synthesizeSyntheticMVarsNoPostponing
            instantiateMVars e
          let retTy := Lean.mkConst ``QType.bool
          if let some exp := expectedQTy? then ensureQTypeEq stx "bit extract `[i]`" exp retTy
          let op := mkApp3 (Lean.mkConst ``QUnop.slice) n idxE (mkNatLit 1)
          return ← finish (fl.mkUnop baseTyW retTy op baseE) retTy
        throwErrorAt stx[2]
          "quartz: bit extract index on `QType.bits _` must be a `Nat` literal or `$k` (`k : Nat`)"
      | _ =>
        throwErrorAt stx[0]
          "quartz: indexing `e[i]` expects `QType.array _ _` or `QType.bits _`, got `{baseTyW}`"
  | ``qCallExpr =>
    elabQCall fl isExt stx expectedQTy?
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
        return ← finish res leafTy
      else if comps.length == 1 then
        if (← isQuartzExprType? ldecl.type).isSome then
          throwErrorAt id
            "quartz: `{raw}` has type `{ldecl.type}`, not `var _`; use `${raw}` to splice it"
        else
          throwErrorAt id
            "quartz: `{raw}` has type `{ldecl.type}`, which is not a Quartz variable `var _`"
    if let some (eQTy, eVal) ← findEnumConst? id then
      if let some exp := expectedQTy? then ensureQTypeEq id "enum constant" exp eQTy
      return ← finish (fl.mkConst eQTy eVal) eQTy
    throwErrorAt id "quartz: unknown Quartz variable `{raw}`"
  | ``qIte =>
    let boolTy := Lean.mkConst ``QType.bool
    let (cE, cTy) ← elabQExpr fl stx[1] (if needsExpectedQTy stx[1] then some boolTy else none)
    expectBoolType stx[1] "`if` condition" cTy
    let (tE, tTy) ← elabQExpr fl stx[3] expectedQTy?
    let (fE, fTy) ← elabQExpr fl stx[5] (if needsExpectedQTy stx[5] then some tTy else none)
    ensureQTypeEq stx[5] "`if` branch type mismatch" tTy fTy
    finish (fl.mkIteExpr tTy cE tE fE) tTy
  | ``qMatch =>
    elabQMatchBits fl stx expectedQTy? false
  | _ => throwErrorAt stx "quartz: unsupported syntax `{stx}` in pure expression position"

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
    if let some e ← tryElabSpliceAs innerStx (fl.exprTy expTy) then
      return (e, ← instantiateMVars expTy)
    -- Auto-lift Lean `BitVec w` constants in `$c` splices to `.const c`
    let savedBv ← saveState
    let initMsgsBv ← Core.getMessageLog
    Core.setMessageLog {}
    let bvRes? : Option (Expr × Expr) ← try
      let bvE ← elabTerm innerStx none
      synthesizeSyntheticMVarsNoPostponing
      let bvE ← instantiateMVars bvE
      let newMsgs ← Core.getMessageLog
      if newMsgs.hasErrors || bvE.hasSorry then
        restoreState savedBv
        pure none
      else
        let bvTy ← whnf (← instantiateMVars (← inferType bvE))
        match_expr bvTy with
        | BitVec w =>
          Core.setMessageLog (initMsgsBv ++ newMsgs)
          pure (some (bvE, mkApp (Lean.mkConst ``QType.bits) w))
        | _ =>
          restoreState savedBv
          pure none
    catch _ =>
      restoreState savedBv
      pure none
    if let some (bvE, bitsW) := bvRes? then
      if let some exp := expectedQTy? then
        ensureQTypeEq innerStx "spliced BitVec constant" exp bitsW
      return (fl.mkConst bitsW bvE, bitsW)
    let e ← withRef innerStx do
      let e ← elabTermEnsuringType innerStx (fl.exprTy expTy)
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    return (e, ← instantiateMVars expTy)
  let k := stx.getKind
  -- Reject extended-only and `QFns`-only constructs with crisp localized messages
  if k == ``qLet || k == ``qLetPat then
    throwErrorAt stx[0]
      "quartz: `let` requires an extended Quartz expression (`QEExpr` or `QFnEExpr`)"
  if k == ``qUseFn || k == ``qLetFn || k == ``qRetFn || k == ``qRetFnDyn then
    throwErrorAt stx[0]
      "quartz: `use` / `let fn` / `fn` requires a `QFns` target type"
  if k == ``qStructUpd then
    throwErrorAt stx
      "quartz: struct update requires an extended Quartz expression (`QEExpr` or `QFnEExpr`)"
  if k == ``qStructLit then
    throwErrorAt stx
      "quartz: struct literal requires an extended Quartz expression (`QEExpr` or `QFnEExpr`)"
  if k == ``qArrayUpd || k == ``qArrayUpdNum then
    throwErrorAt stx
      "quartz: array update requires an extended Quartz expression (`QEExpr` or `QFnEExpr`)"
  if k == ``qArrayLit then
    throwErrorAt stx
      "quartz: array literal requires an extended Quartz expression (`QEExpr` or `QFnEExpr`)"
  if k == ``qFun || k == ``qFunTyped then
    throwErrorAt stx[0]
      "quartz: `fun` requires a Quartz function type (`QFn`), not `QExpr`/`QFnExpr`"
  elabPureOrLifted fl false stx expectedQTy?

private partial def elabQMatchWithScrut (fl : QFlavor) (stx : Syntax)
    (scrutStx : Syntax) (scrutE scrutTy : Expr)
    (expectedQTy? : Option Expr) (isExt : Bool) : TermElabM (Expr × Expr) := do
  let arms := stx[3].getArgs
  let scrutTyW ← whnf (← instantiateMVars scrutTy)
  let anySumPat := arms.any fun arm => arm[1].getSepArgs.any (fun p => isSumPatKind p.getKind)
  if anySumPat then
    if !isExt then
      throwErrorAt stx
        "quartz: `match` on `inl`/`inr` requires an extended Quartz type (`QEExpr`/`QFnEExpr`)"
    match_expr scrutTyW with
    | QType.either lTy rTy =>
      let mut onL? : Option (Ident × Syntax) := none
      let mut onR? : Option (Ident × Syntax) := none
      for arm in arms do
        let pats := arm[1].getSepArgs
        if pats.size != 1 then
          throwErrorAt arm[1] "quartz: OR-patterns are not supported for `inl`/`inr` sum match"
        let pat := pats[0]!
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
  -- Bit-pattern / boolean / enum / bitmask match (with OR-pattern support)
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
    let ps0 := arms[0]![1].getSepArgs
    let ps1 := arms[1]![1].getSepArgs
    if ps0.size == 1 && ps1.size == 1 then
      let k0 := ps0[0]!.getKind
      let k1 := ps1[0]!.getKind
      if (k0 == ``qPatTrue && k1 == ``qPatFalse) || (k0 == ``qPatFalse && k1 == ``qPatTrue) then
        expectBoolType scrutStx "boolean `match`" scrutTyW
        let (tStx, fStx) := if k0 == ``qPatTrue then (arms[0]![3], arms[1]![3])
                            else (arms[1]![3], arms[0]![3])
        let (tE, tTy) ← elabArmBody tStx expectedQTy?
        let (fE, fTy) ← elabArmBody fStx (some tTy)
        ensureQTypeEq fStx "`match` branch type mismatch" tTy fTy
        return (mkIteBranch tTy scrutE tE fE, tTy)
  -- General bit-pattern mux chain: requires final single wildcard `_`
  let lastArm := arms.back!
  let lastPats := lastArm[1].getSepArgs
  if !(lastPats.size == 1 && lastPats[0]!.getKind == ``qPatWild) then
    throwErrorAt stx
      "quartz: bit-pattern `match` requires a final wildcard arm `| _ => ...`"
  let (defE, resTy) ← elabArmBody lastArm[3] expectedQTy?
  let boolTy := Lean.mkConst ``QType.bool
  let orBoolOp := mkApp (Lean.mkConst ``QBinop.or) (mkNatLit 1)
  let mut acc := defE
  let mut i := arms.size - 1
  while i > 0 do
    i := i - 1
    let arm := arms[i]!
    let pats := arm[1].getSepArgs
    let mut conds : Array Expr := #[]
    for pat in pats do
      if pat.getKind == ``qPatWild then
        if pats.size > 1 then
          throwErrorAt pat "quartz: wildcard `_` cannot be combined in an OR-pattern"
        else
          throwErrorAt pat "quartz: wildcard `_` arm must be the last arm in `match`"
      let some c ← elabPatternCond fl pat scrutE scrutW
        | throwErrorAt pat "quartz: unexpected wildcard pattern"
      conds := conds.push c
    let (armE, armTy) ← elabArmBody arm[3] (some resTy)
    ensureQTypeEq arm[3] "`match` branch type mismatch" resTy armTy
    -- Right-associate OR-pattern conditions `c1 || (c2 || ...)`
    let mut armCond := conds.back!
    let mut j := conds.size - 1
    while j > 0 do
      j := j - 1
      armCond := fl.mkBinop boolTy boolTy boolTy orBoolOp conds[j]! armCond
    acc := mkIteBranch resTy armCond armE acc
  return (acc, resTy)

private partial def elabQMatchBits (fl : QFlavor) (stx : Syntax)
    (expectedQTy? : Option Expr) (isExt : Bool) : TermElabM (Expr × Expr) := do
  let scrutStx := stx[1]
  let arms := stx[3].getArgs
  if arms.isEmpty then
    throwErrorAt stx "quartz: `match` must have at least one arm"
  if isExt then
    withLiftedQExpr fl scrutStx none "anf_scrut" fun scrutE scrutTy =>
      elabQMatchWithScrut fl stx scrutStx scrutE scrutTy expectedQTy? true
  else
    let (scrutE, scrutTy) ← elabQExpr fl scrutStx none
    elabQMatchWithScrut fl stx scrutStx scrutE scrutTy expectedQTy? false

private partial def elabQStructUpdChain (fl : QFlavor) (ref : Syntax) (baseE baseTy : Expr)
    (assigns : List (Ident × Syntax)) : TermElabM (Expr × Expr) := do
  match assigns with
  | [] => return (fl.mkRet baseTy baseE, baseTy)
  | [(fId, valStx)] =>
    let fields := fId.getId.eraseMacroScopes.components.map Name.toString
    let (path, leafTy) ← buildStructPathAt fId baseTy fields
    let hintVal := "anf_" ++ "_".intercalate fields
    withLiftedQExpr fl valStx (some leafTy) hintVal fun vE vTy => do
      ensureQTypeEq valStx "struct field update type mismatch" leafTy vTy
      return (fl.mkUpd leafTy path fl.mkTt baseE vE, baseTy)
  | (fId, valStx) :: rest =>
    let fields := fId.getId.eraseMacroScopes.components.map Name.toString
    let (path, leafTy) ← buildStructPathAt fId baseTy fields
    let hintVal := "anf_" ++ "_".intercalate fields
    withLiftedQExpr fl valStx (some leafTy) hintVal fun vE vTy => do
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

/-- Recursively bind a single `qletPat` (`_`, `x`, `(p)`, `(p1, p2, ...)`) from `valE : valTy`. -/
private partial def elabLetPatSingle (fl : QFlavor) (pat : Syntax) (valE valTy : Expr)
    (k : TermElabM (Expr × Expr)) : TermElabM (Expr × Expr) := do
  match pat.getKind with
  | ``qLetPatWild => k
  | ``qLetPatParen => elabLetPatSingle fl pat[1] valE valTy k
  | ``qLetPatIdent =>
    let xId : Ident := ⟨pat[0]⟩
    let hint := mkStrLit xId.getId.eraseMacroScopes.toString
    let (bodyLam, bodyTy) ← withLocalDeclD xId.getId (mkApp fl.var valTy) fun xFVar => do
      addTermInfo' xId xFVar
      let (bE, bTy) ← k
      return (← mkLambdaFVars #[xFVar] bE, bTy)
    return (fl.mkLetE hint valTy bodyTy valE bodyLam, bodyTy)
  | ``qLetPatTuple =>
    let rest := pat[3].getSepArgs.toList
    elabLetPatTuple fl pat (pat[1] :: rest) valE valTy k
  | _ => throwErrorAt pat "quartz: invalid `let` destructuring pattern"

/-- Destructure right-nested tuple pattern `(p1, p2, ...)` against `baseE : baseTy`. -/
private partial def elabLetPatTuple (fl : QFlavor) (patRef : Syntax) (pats : List Syntax)
    (baseE baseTy : Expr) (k : TermElabM (Expr × Expr)) : TermElabM (Expr × Expr) := do
  match pats with
  | [] => k
  | [p] => elabLetPatSingle fl p baseE baseTy k
  | p1 :: rest =>
    let tyW ← whnf (← instantiateMVars baseTy)
    let (aTy, bTy) ← match_expr tyW with
      | QType.pair a b => pure (a, b)
      | _ =>
        throwErrorAt patRef
          "quartz: cannot destructure non-pair Quartz type `{tyW}` with tuple pattern"
    let pL := mkApp2 (mkConst ``QPath.pairL) (mkConst ``QPath.hole) bTy
    let pR := mkApp2 (mkConst ``QPath.pairR) aTy (mkConst ``QPath.hole)
    let fstE := fl.mkGet aTy pL baseE fl.mkTt
    let sndE := fl.mkGet bTy pR baseE fl.mkTt
    elabLetPatSingle fl p1 fstE aTy do
      elabLetPatTuple fl patRef rest sndE bTy k

/-- Elaborate the RHS of `let x := val` or `let (a, b) := val`, returning `(isBind, rhsE, tx)`. -/
private partial def elabLetRhs (fl : QFlavor) (valStx : Syntax) (tx? : Option Expr) :
    TermElabM (Bool × Expr × Expr) := do
  let valStx := unwrapQChoice valStx
  if hasExtendedSubterm valStx then
    let (e, t) ← elabQEExpr fl valStx tx?
    return (true, e, t)
  if let some (_, tStx) := extractSpliceTerm? valStx then
    let expTx1 ← tx?.getDM (mkFreshExprMVar (some (Lean.mkConst ``QType)))
    if let some e ← tryElabSpliceAs tStx (fl.exprTy expTx1) then
      return (false, e, ← instantiateMVars expTx1)
    let expTx2 ← tx?.getDM (mkFreshExprMVar (some (Lean.mkConst ``QType)))
    if let some e ← tryElabSpliceAs tStx (fl.eexprTy expTx2) then
      return (true, e, ← instantiateMVars expTx2)
    let (e, t) ← elabQExpr fl valStx tx?
    return (false, e, t)
  if valStx.getKind == ``qCallExpr && (extractSpliceTerm? (unwrapQChoice valStx[0])).isSome then
    let (res, t) ← elabQCall fl true valStx tx?
    if res.isAppOfArity ``QEExpr.ret 4 then
      return (false, res.getArg! 3, t)
    if res.isAppOfArity ``QFnEExpr.ret 3 then
      return (false, res.getArg! 2, t)
    return (true, res, t)
  if hasSpliceSubterm valStx then
    let (res, t) ← elabQEExpr fl valStx tx?
    if res.isAppOfArity ``QEExpr.ret 4 then
      return (false, res.getArg! 3, t)
    if res.isAppOfArity ``QFnEExpr.ret 3 then
      return (false, res.getArg! 2, t)
    return (true, res, t)
  let (e, t) ← elabQExpr fl valStx tx?
  return (false, e, t)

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
    -- Auto-lift Lean `BitVec w` constants in `$c` splices
    let savedBv ← saveState
    let initMsgsBv ← Core.getMessageLog
    Core.setMessageLog {}
    let bvRes? : Option (Expr × Expr) ← try
      let bvE ← elabTerm tStx none
      synthesizeSyntheticMVarsNoPostponing
      let bvE ← instantiateMVars bvE
      let newMsgs ← Core.getMessageLog
      if newMsgs.hasErrors || bvE.hasSorry then
        restoreState savedBv
        pure none
      else
        let bvTy ← whnf (← instantiateMVars (← inferType bvE))
        match_expr bvTy with
        | BitVec w =>
          Core.setMessageLog (initMsgsBv ++ newMsgs)
          pure (some (bvE, mkApp (Lean.mkConst ``QType.bits) w))
        | _ =>
          restoreState savedBv
          pure none
    catch _ =>
      restoreState savedBv
      pure none
    if let some (bvE, bitsW) := bvRes? then
      if let some exp := expectedQTy? then
        ensureQTypeEq tStx "spliced BitVec constant" exp bitsW
      return (fl.mkRet bitsW (fl.mkConst bitsW bvE), bitsW)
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
    let (isBind, rhsE, tx) ← elabLetRhs fl valStx tx?
    let hint := mkStrLit xId.getId.eraseMacroScopes.toString
    let (bodyLam, bodyTy) ← withLocalDeclD xId.getId (mkApp fl.var tx) fun xFVar => do
      addTermInfo' xId xFVar
      let (bE, bTy) ← elabQEExpr fl bodyStx expectedQTy?
      return (← mkLambdaFVars #[xFVar] bE, bTy)
    if isBind then
      return (fl.mkBind hint tx bodyTy rhsE bodyLam, bodyTy)
    else
      return (fl.mkLetE hint tx bodyTy rhsE bodyLam, bodyTy)
  | ``qLetPat =>
    let p1 := stx[2]
    let pRest := stx[4].getSepArgs.toList
    let tyOpt := stx[6]
    let valStx := stx[8]
    let semiOpt := stx[9]
    let bodyStx := stx[10]
    checkSameLineMissingSemi valStx semiOpt bodyStx
    let tx? ← if tyOpt.isNone then pure none
      else pure (some (← resolveQType ⟨tyOpt[1]⟩))
    let (isBind, rhsE, tx) ← elabLetRhs fl valStx tx?
    let patRef := stx[1]
    let allPats := p1 :: pRest
    if !isBind && fl.isVarExpr rhsE then
      -- Directly project from an existing variable without a redundant intermediate `let`
      elabLetPatTuple fl patRef allPats rhsE tx do
        elabQEExpr fl bodyStx expectedQTy?
    else
      let hint := mkStrLit "tup"
      let (bodyLam, bodyTy) ← withLocalDeclD `tup (mkApp fl.var tx) fun tupFVar => do
        let (bE, bTy) ← elabLetPatTuple fl patRef allPats (fl.mkVar tx tupFVar) tx do
          elabQEExpr fl bodyStx expectedQTy?
        return (← mkLambdaFVars #[tupFVar] bE, bTy)
      if isBind then
        return (fl.mkBind hint tx bodyTy rhsE bodyLam, bodyTy)
      else
        return (fl.mkLetE hint tx bodyTy rhsE bodyLam, bodyTy)
  | ``qIte =>
    let boolTy := Lean.mkConst ``QType.bool
    withLiftedQExpr fl stx[1] (if needsExpectedQTy stx[1] then some boolTy else none) "anf_cond"
      fun cE cTy => do
        expectBoolType stx[1] "`if` condition" cTy
        let (tE, tTy) ← elabQEExpr fl stx[3] expectedQTy?
        let (fE, fTy) ← elabQEExpr fl stx[5] (if needsExpectedQTy stx[5] then some tTy else none)
        ensureQTypeEq stx[5] "`if` branch type mismatch" tTy fTy
        return (fl.mkIteEExpr tTy cE tE fE, tTy)
  | ``qMatch =>
    elabQMatchBits fl stx expectedQTy? true
  | ``qStructUpd =>
    withLiftedQExpr fl stx[1] expectedQTy? "anf_struct" fun baseE baseTy => do
      let assigns := stx[3].getSepArgs.toList.map fun a => (⟨a[0]⟩, a[2])
      let (res, resTy) ← elabQStructUpdChain fl stx baseE baseTy assigns
      if let some exp := expectedQTy? then ensureQTypeEq stx "struct update" exp resTy
      return (res, resTy)
  | ``qStructLit =>
    elabQStructLit fl stx expectedQTy?
  | ``qArrayUpdNum =>
    withLiftedQExpr fl stx[0] expectedQTy? "anf_arr" fun arrE arrTy => do
      let arrTyW ← whnf (← instantiateMVars arrTy)
      match_expr arrTyW with
      | QType.array elemTy lenE =>
        let idxLit : TSyntax `num := ⟨stx[2]⟩
        let some n ← evalStaticNat? lenE
          | throwErrorAt stx[2]
              "quartz: bare `Nat` array update index requires static array length (got `{lenE}`)"
        let k := idxLit.getNat
        if k ≥ n then
          throwErrorAt stx[2] "quartz: array update index `{k}` out of bounds for length `{n}`"
        let idxW := arrayIdxWidthMeta n
        let idxWE := mkNatLit idxW
        let bitsW := mkApp (Lean.mkConst ``QType.bits) idxWE
        let idxE := fl.mkConst bitsW (mkBitVecLitExpr idxWE (mkNatLit k))
        withLiftedQExpr fl stx[4] (some elemTy) "anf_val" fun valE valTy => do
          ensureQTypeEq stx[4] "array update value type mismatch" elemTy valTy
          if let some exp := expectedQTy? then ensureQTypeEq stx "array update" exp arrTyW
          let path := mkApp3 (Lean.mkConst ``QPath.array) lenE (Lean.mkConst ``QPath.hole) idxWE
          let unitTy := Lean.mkConst ``QType.unit
          let idxPair := fl.mkBinop bitsW unitTy (mkApp2 (mkConst ``QType.pair) bitsW unitTy)
            (mkApp2 (mkConst ``QBinop.mkPair) bitsW unitTy) idxE fl.mkTt
          return (fl.mkUpd elemTy path idxPair arrE valE, arrTyW)
      | _ =>
        throwErrorAt stx[0] "quartz: array update expects `QType.array _ _`, got `{arrTyW}`"
  | ``qArrayLit =>
    let elemStxs := stx[1].getSepArgs.toList
    let n := elemStxs.length
    let expElemTy? ← match expectedQTy? with
      | some exp =>
        let expW ← whnf (← instantiateMVars exp)
        match_expr expW with
        | QType.array eTy lenE =>
          if let some expN ← evalStaticNat? lenE then
            if expN != n then
              throwErrorAt stx
                "quartz: array literal has {n} elements, expected `{expN}`"
          pure (some eTy)
        | _ => pure none
      | none => pure none
    let rec liftElems (idx : Nat) (curElemTy? : Option Expr) (acc : List Expr) :
        List Syntax → TermElabM (Expr × Expr)
      | [] => do
        let some elemTy := curElemTy?
          | throwErrorAt stx "quartz: empty array literal is not supported"
        let lenE := mkNatLit n
        let arrTy := mkApp2 (Lean.mkConst ``QType.array) elemTy lenE
        if let some exp := expectedQTy? then ensureQTypeEq stx "array literal" exp arrTy
        let idxW := arrayIdxWidthMeta n
        let idxWE := mkNatLit idxW
        let bitsW := mkApp (Lean.mkConst ``QType.bits) idxWE
        let unitTy := Lean.mkConst ``QType.unit
        let path := mkApp3 (Lean.mkConst ``QPath.array) lenE (Lean.mkConst ``QPath.hole) idxWE
        let initConst := fl.mkConst arrTy (mkApp (Lean.mkConst ``QType.default) arrTy)
        let rec buildUpdChain (curArr : Expr) (i : Nat) : List Expr → TermElabM (Expr × Expr)
          | [] => return (fl.mkRet arrTy curArr, arrTy)
          | [vE] =>
            let idxE := fl.mkConst bitsW (mkBitVecLitExpr idxWE (mkNatLit i))
            let idxPair := fl.mkBinop bitsW unitTy (mkApp2 (mkConst ``QType.pair) bitsW unitTy)
              (mkApp2 (mkConst ``QBinop.mkPair) bitsW unitTy) idxE fl.mkTt
            return (fl.mkUpd elemTy path idxPair curArr vE, arrTy)
          | vE :: rest => do
            let idxE := fl.mkConst bitsW (mkBitVecLitExpr idxWE (mkNatLit i))
            let idxPair := fl.mkBinop bitsW unitTy (mkApp2 (mkConst ``QType.pair) bitsW unitTy)
              (mkApp2 (mkConst ``QBinop.mkPair) bitsW unitTy) idxE fl.mkTt
            let stepE := fl.mkUpd elemTy path idxPair curArr vE
            let hintStr := s!"arr_{i}"
            let (contLam, resTy) ←
              withLocalDeclD (Name.mkSimple hintStr) (mkApp fl.var arrTy) fun aVar => do
                let (tailE, tailTy) ← buildUpdChain (fl.mkVar arrTy aVar) (i + 1) rest
                return (← mkLambdaFVars #[aVar] tailE, tailTy)
            return (fl.mkBind (mkStrLit hintStr) arrTy resTy stepE contLam, resTy)
        buildUpdChain initConst 0 acc.reverse
      | eStx :: rest =>
        withLiftedQExpr fl eStx curElemTy? s!"anf_elem_{idx}" fun eE eTy => do
          let elemTy ← match curElemTy? with
            | some t => ensureQTypeEq eStx "array literal element type mismatch" t eTy; pure t
            | none => pure eTy
          liftElems (idx + 1) (some elemTy) (eE :: acc) rest
    liftElems 0 expElemTy? [] elemStxs
  | ``qArrayUpd =>
    withLiftedQExpr fl stx[0] expectedQTy? "anf_arr" fun arrE arrTy => do
      let arrTyW ← whnf (← instantiateMVars arrTy)
      match_expr arrTyW with
      | QType.array elemTy lenE =>
        withLiftedQExpr fl stx[2] none "anf_idx" fun idxE idxTy => do
          let idxW ← expectBitsType stx[2] "array update index" idxTy
          withLiftedQExpr fl stx[4] (some elemTy) "anf_val" fun valE valTy => do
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
  | ``qTuple =>
    if hasExtendedSubterm stx then
      let rest := stx[3].getSepArgs.toList
      withLiftedTupleElems fl (stx[1] :: rest) expectedQTy? fun tupE tupTy =>
        return (fl.mkRet tupTy tupE, tupTy)
    else
      -- Also handle tuples containing extended splices like `($extE, b)`
      let elems := stx[1] :: stx[3].getSepArgs.toList
      let anySplice := elems.any fun el => (extractSpliceTerm? el).isSome
      if anySplice then
        withLiftedTupleElems fl elems expectedQTy? fun tupE tupTy =>
          return (fl.mkRet tupTy tupE, tupTy)
      else
        let (e, t) ← elabQExpr fl stx expectedQTy?
        return (fl.mkRet t e, t)
  | ``qCallExpr =>
    elabQCall fl true stx expectedQTy?
  | ``qFun | ``qFunTyped =>
    throwErrorAt stx[0]
      "quartz: `fun` requires a Quartz function type (`QFn`), not `QEExpr`/`QFnEExpr`"
  | ``qUseFn | ``qLetFn | ``qRetFn | ``qRetFnDyn =>
    throwErrorAt stx[0]
      "quartz: `use` / `let fn` / `fn` requires a `QFns` target type"
  | _ =>
    if hasExtendedSubterm stx then
      elabPureOrLifted fl true stx expectedQTy?
    else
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

/-- Elaborate first-class `QFns` telescope (`let fn f(x : T) : U := ...; fn top(arg) := ...`). -/
private partial def elabQFns (varExpr fnExpr : Expr) (stx : Syntax)
    (expectedAB? : Option (Expr × Expr)) : TermElabM (Expr × Expr × Expr) :=
  withRef stx do
    let fl := QFlavor.firstOrder varExpr fnExpr
    let stx := unwrapQChoice stx
    if let some (_, innerStx) := extractSpliceTerm? stx then
      let aTy ← match expectedAB? with
        | some (a, _) => pure a
        | none => mkFreshExprMVar (some (Lean.mkConst ``QType))
      let bTy ← match expectedAB? with
        | some (_, b) => pure b
        | none => mkFreshExprMVar (some (Lean.mkConst ``QType))
      let e ← withRef innerStx do
        let e ← elabTermEnsuringType innerStx (mkApp4 (mkConst ``QFns) varExpr fnExpr aTy bTy)
        synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
      return (e, ← instantiateMVars aTy, ← instantiateMVars bTy)
    match stx.getKind with
    | ``qParen => elabQFns varExpr fnExpr stx[1] expectedAB?
    | ``qUseFn =>
      let fId : Ident := ⟨stx[1]⟩
      let modStx : Term := ⟨stx[3]⟩
      let semiOpt := stx[4]
      let contStx := stx[5]
      checkSameLineMissingSemi modStx semiOpt contStx
      let modE ← withRef modStx do
        let e ← elabTerm modStx none
        synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
      let modTy ← whnf (← instantiateMVars (← inferType modE))
      -- Resolve `modE` to a concrete `QFns varExpr fnExpr fa fb`:
      -- supports `QFns var fn`, polymorphic `∀ var fn, QFns var fn`, `QSeqModule`, and
      -- any module structure with a `.body` field (such as `QCombModule`).
      let subE : Expr ← do
        match_expr modTy with
        | QFns _ _ _ _ => pure modE
        | QSeqModule inTy stTy outTy =>
          let stepFn := mkAppN (mkConst ``QSeqModule.step) #[inTy, stTy, outTy, modE]
          pure (mkApp2 stepFn varExpr fnExpr)
        | _ =>
          if modTy.isForall then
            pure (mkApp2 modE varExpr fnExpr)
          else if let .const structName _ := modTy.getAppFn then
            let bodyNm := Name.str structName "body"
            let env ← getEnv
            if env.contains bodyNm then
              let bodyFn := mkAppN (mkConst bodyNm) (modTy.getAppArgs.push modE)
              pure (mkApp2 bodyFn varExpr fnExpr)
            else
              throwErrorAt modStx
                "quartz: `use` target `{modStx}` has type `{modTy}` (need QFns/QComb/QSeq)"
          else
            throwErrorAt modStx
              "quartz: `use` target `{modStx}` has type `{modTy}` (need QFns/QComb/QSeq)"
      let subTy ← whnf (← instantiateMVars (← inferType subE))
      let (fa, fb) ← match_expr subTy with
        | QFns v f a b =>
          unless (← isDefEq v varExpr) && (← isDefEq f fnExpr) do
            throwErrorAt modStx
              "quartz: `use` target `{modStx}` has incompatible `var`/`fn` parameters (`{subTy}`)"
          pure (← instantiateMVars a, ← instantiateMVars b)
        | _ =>
          throwErrorAt modStx
            "quartz: `use` target `{modStx}` resolved to `{subTy}`, expected `QFns var fn _ _`"
      let (contLam, aTy, bTy) ←
        withLocalDeclD fId.getId (mkApp2 fnExpr fa fb) fun fFVar => do
          addTermInfo' fId fFVar
          let (cE, aT, bT) ← elabQFns varExpr fnExpr contStx expectedAB?
          return (← mkLambdaFVars #[fFVar] cE, aT, bT)
      let res := mkApp8 (mkConst ``bindQFns) varExpr fnExpr fa fb aTy bTy subE contLam
      addTermInfo' stx res
      return (res, aTy, bTy)
    | ``qLetFn =>
      let fId : Ident := ⟨stx[2]⟩
      let xId : Ident := ⟨stx[4]⟩
      let faStx : Term := ⟨stx[6]⟩
      let fbOpt := stx[8]
      let bodyStx := stx[10]
      let semiOpt := stx[11]
      let contStx := stx[12]
      checkSameLineMissingSemi bodyStx semiOpt contStx
      let fa ← resolveQType faStx
      let fbExp? ← if fbOpt.isNone then pure none
        else pure (some (← resolveQType ⟨fbOpt[1]⟩))
      let (bodyLam, fb) ← withLocalDeclD xId.getId (mkApp varExpr fa) fun xFVar => do
        addTermInfo' xId xFVar
        let (bE, bTy) ← elabQEExpr fl bodyStx fbExp?
        return (← mkLambdaFVars #[xFVar] bE, bTy)
      let fb ← instantiateMVars fb
      let (contLam, aTy, bTy) ←
        withLocalDeclD fId.getId (mkApp2 fnExpr fa fb) fun fFVar => do
          addTermInfo' fId fFVar
          let (cE, aT, bT) ← elabQFns varExpr fnExpr contStx expectedAB?
          return (← mkLambdaFVars #[fFVar] cE, aT, bT)
      let fnHint := mkStrLit fId.getId.eraseMacroScopes.toString
      let argHint := mkStrLit xId.getId.eraseMacroScopes.toString
      let res := mkApp10 (mkConst ``QFns.letFn) varExpr fnExpr aTy bTy fa fb fnHint argHint
        bodyLam contLam
      addTermInfo' stx res
      return (res, aTy, bTy)
    | ``qRetFn | ``qRetFnDyn =>
      let isDyn := stx.getKind == ``qRetFnDyn
      let (fnNameE, xId, argTyOpt, retTyOpt, bodyStx) :
          Expr × Ident × Syntax × Syntax × Syntax ←
        if isDyn then
          let nmE ← withRef stx[3] do
            let e ← elabTermEnsuringType stx[3] (mkConst ``String)
            synthesizeSyntheticMVarsNoPostponing
            instantiateMVars e
          pure (nmE, ⟨stx[6]⟩, stx[7], stx[9], stx[11])
        else
          let fnId : Ident := ⟨stx[1]⟩
          pure (mkStrLit fnId.getId.eraseMacroScopes.toString,
            ⟨stx[3]⟩, stx[4], stx[6], stx[8])
      let aTy ← if argTyOpt.isNone then
        match expectedAB? with
        | some (a, _) => pure a
        | none => mkFreshExprMVar (some (Lean.mkConst ``QType))
      else
        let t ← resolveQType ⟨argTyOpt[1]⟩
        if let some (expA, _) := expectedAB? then
          ensureQTypeEq argTyOpt[1] "`fn` parameter type mismatch" expA t
        pure t
      let bExp? ← if retTyOpt.isNone then
        pure (expectedAB?.map (·.2))
      else
        let t ← resolveQType ⟨retTyOpt[1]⟩
        if let some (_, expB) := expectedAB? then
          ensureQTypeEq retTyOpt[1] "`fn` return type mismatch" expB t
        pure (some t)
      let (bodyLam, bTy) ← withLocalDeclD xId.getId (mkApp varExpr aTy) fun xFVar => do
        addTermInfo' xId xFVar
        let (bE, bT) ← elabQEExpr fl bodyStx bExp?
        return (← mkLambdaFVars #[xFVar] bE, bT)
      let aTy ← instantiateMVars aTy
      let bTy ← instantiateMVars bTy
      let argHint := mkStrLit xId.getId.eraseMacroScopes.toString
      let res := mkApp7 (mkConst ``QFns.retFn) varExpr fnExpr aTy bTy fnNameE argHint bodyLam
      addTermInfo' stx res
      return (res, aTy, bTy)
    | ``qFun | ``qFunTyped =>
      let (xId, aTy, bodyStx) : Ident × Expr × Syntax ← match stx.getKind with
        | ``qFun =>
          let aTy ← match expectedAB? with
            | some (a, _) => pure a
            | none => mkFreshExprMVar (some (Lean.mkConst ``QType))
          pure (⟨stx[1]⟩, aTy, stx[3])
        | _ =>
          let aTy ← resolveQType ⟨stx[4]⟩
          if let some (expA, _) := expectedAB? then
            ensureQTypeEq stx[4] "`fun` parameter type mismatch" expA aTy
          pure (⟨stx[2]⟩, aTy, stx[7])
      let bExp? := expectedAB?.map (·.2)
      let (bodyLam, bTy) ← withLocalDeclD xId.getId (mkApp varExpr aTy) fun xFVar => do
        addTermInfo' xId xFVar
        let (bE, bT) ← elabQEExpr fl bodyStx bExp?
        return (← mkLambdaFVars #[xFVar] bE, bT)
      let aTy ← instantiateMVars aTy
      let bTy ← instantiateMVars bTy
      let argHint := mkStrLit xId.getId.eraseMacroScopes.toString
      let res := mkApp7 (mkConst ``QFns.retFn) varExpr fnExpr aTy bTy
        (mkStrLit "main") argHint bodyLam
      addTermInfo' stx res
      return (res, aTy, bTy)
    | _ =>
      throwErrorAt stx
        "quartz: expected `let fn ...`, `fn name(x) := ...`, `fun x => ...`, or `$k` for `QFns`"

@[term_elab quartzTerm]
def elabQuartzTerm : TermElab := fun stx expectedType? => do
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
      | .expr => return (← elabQExpr fl body expQTy?).1
      | .eexpr => return (← elabQEExpr fl body expQTy?).1
    if let some exp := expectedType? then
      let _ ← isDefEq (← inferType res) exp
    return res
  | _ => throwUnsupportedSyntax

end LeanQbe.T.Examples.Quartz.Elab

end
