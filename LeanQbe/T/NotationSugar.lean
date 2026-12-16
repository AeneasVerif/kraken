module

public import LeanQbe.T.IL
public meta import LeanQbe.T.IL
public meta import Lean.Elab.Term
public meta import Lean.Elab.SyntheticMVars
public meta import Lean.Elab.Command
public meta import Lean.Elab.Tactic

/-!
# QBE-style typed notation for `LeanQbe.T`

`tqbe(%a:l, %b:l) { … }` is a function (`Func as rs` or `Tup V as → Expr V L rs`),
`tqbe { … }` is a code fragment (`Expr V L rs` or `Func [] rs`), and
`tqbe $name(%a:l, %b:l) -> l { … }` is a named function (`Fn`). All elaborate directly to
`LeanQbe.T.Expr` / `Func` / `Fn` via a direct de Bruijn term elaborator:

* Typed parameters: `@l(%x:w, %c:b)` (`w`=`i32`, `l`=`i64`, `b`=`bool`, `s`=`f32`, `d`=`f64`,
  `i8`/`i16`/`i32`/`i64`/`bits n`/`f16`/`f32`/`f64`/`f128`/`v4i32`/`v8i32`/`v2i64`/`v4f32`/
  `vec k t`/`pair a b`/`(a, b)`/any Lean `Ty` identifier such as `u128`).
* Multi-result and pair operations:
  `%s, %c =l addc %a, %b, %ci`, `%lo, %hi =l umulw %a, %b`, `%p =(l,l) mkpair %a, %b`,
  `%a0, %a1 = unpair %p`, `%x = fst %p`, `%y = snd %p`, `%_` wildcard binders.
* Structured control-flow sugar (macro/elaborator sugar only, no mutable locals):
  - `loop @l(%x:t = init, …) { … }`, optionally with `-> @brk(%r:t)` or `%r:t <- loop …`,
  - `break` / `break(args)` / `break @k(args)` and
    `continue` / `continue(args)` / `continue @l(args)`,
  - `check %c else <target>`,
  - `switch %v { k => <target>, …, _ => <target> }` (omitting `_ =>` emits `.hlt` on fallthrough).
* Lane-wise vector immediates (`[a₀, a₁, …]`, `splat c`, `((a, b), (c, d))`, or scalar broadcast).
* Infer `group` block signatures directly from `@label(%x:t, …)` parameter annotations.
* **Performance design:** emits projection lambdas `fun p => … p.1` / `p.2.1`
  (`Prod.fst` / `Prod.snd`) instead of pattern-matching lambdas `fun (x, ()) => …`, and explicit
  `Op.mk` applications with explicit `{rs}`/`{sig}` arguments, avoiding `LCNF base` blowup and
  making executable (`def`) 2000-instruction functions elaborate and compile fast.

Every word except `tqbe` and `tqbe_def` (plus already-reserved `break`, `continue`, `else`) is a
non-reserved symbol (`&"…"`), so importing this module does not pollute Lean's keyword table.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

namespace LeanQbe.T.Notation

public section

declare_syntax_cat tqbe_ty (behavior := both)
declare_syntax_cat tqbe_arg (behavior := both)
declare_syntax_cat tqbe_opt_param
declare_syntax_cat tqbe_loop_param
declare_syntax_cat tqbe_sym
declare_syntax_cat tqbe_target (behavior := both)
declare_syntax_cat tqbe_stmt (behavior := both)
declare_syntax_cat tqbe_marg
declare_syntax_cat tqbe_rets
declare_syntax_cat tqbe_switch_arm

/-- Type syntax: QBE shorthands (`w`, `l`, `b`, `s`, `d`), explicit types (`bool`, `i8`, `i16`,
`i32`, `i64`, `bits n`, `f16`, `f32`, `f64`, `f128`, `float s`, `v4i32`, `vec k t`, `pair a b`,
`(a, b)`, `mask t`), Lean identifiers of type `Ty` (e.g. `u128`), or `⟨term⟩`. -/
syntax (name := tqbeTyIdent) ident : tqbe_ty
syntax (name := tqbeTyBitsNum) (priority := high) &"bits" ppSpace num : tqbe_ty
syntax (name := tqbeTyBitsSplice) (priority := high) &"bits" ppSpace "⟨" term "⟩" : tqbe_ty
syntax (name := tqbeTyFloat) (priority := high) &"float" ppSpace ident : tqbe_ty
syntax (name := tqbeTyVecNum) (priority := high) &"vec" ppSpace num tqbe_ty : tqbe_ty
syntax (name := tqbeTyVecIdent) (priority := high) &"vec" ppSpace ident tqbe_ty : tqbe_ty
syntax (name := tqbeTyVecSplice) (priority := high)
    &"vec" ppSpace "⟨" term "⟩" tqbe_ty : tqbe_ty
syntax (name := tqbeTyPair) (priority := high) &"pair" ppSpace tqbe_ty tqbe_ty : tqbe_ty
syntax (name := tqbeTyMask) (priority := high) &"mask" ppSpace tqbe_ty : tqbe_ty
syntax (name := tqbeTyParen) (priority := high) "(" tqbe_ty ")" : tqbe_ty
syntax (name := tqbeTyTuple) (priority := high) "(" tqbe_ty "," tqbe_ty,+ ")" : tqbe_ty
syntax (name := tqbeTySplice) "⟨" term "⟩" : tqbe_ty

/-- Operand syntax: `%x`, numeric/boolean/pair/lane-wise immediates, typed immediates `c:ty`,
or spliced Lean terms `⟨arg⟩` / `imm ⟨val⟩`. -/
syntax (name := tqbeArgVar) "%" noWs ident : tqbe_arg
syntax (name := tqbeArgNum) num : tqbe_arg
syntax (name := tqbeArgNeg) "-" noWs num : tqbe_arg
syntax (name := tqbeArgTrue) &"true" : tqbe_arg
syntax (name := tqbeArgFalse) &"false" : tqbe_arg
syntax (name := tqbeArgLanes) "[" tqbe_arg,* "]" : tqbe_arg
syntax (name := tqbeArgSplat) &"splat" ppSpace tqbe_arg:60 : tqbe_arg
syntax (name := tqbeArgPair) "(" tqbe_arg "," tqbe_arg,+ ")" : tqbe_arg
syntax (name := tqbeArgParenAnn) "(" tqbe_arg:51 ":" tqbe_ty ")" : tqbe_arg
syntax (name := tqbeArgImm) &"imm" ppSpace "⟨" term "⟩" : tqbe_arg
syntax (name := tqbeArgSplice) "⟨" term "⟩" : tqbe_arg
syntax:50 (name := tqbeArgAnn) tqbe_arg:51 ":" tqbe_ty : tqbe_arg

/-- Binder parameter `%x` or `%x:ty` (or wildcard `%_` / `%_:ty`). -/
syntax (name := tqbeOptParamIdent) "%" noWs ident (":" tqbe_ty)? : tqbe_opt_param
syntax (name := tqbeOptParamWild) "%" noWs "_" (":" tqbe_ty)? : tqbe_opt_param

/-- Initialized loop parameter `%x:ty = init` (or `%x = init` when type is inferable,
or wildcard `%_`). -/
syntax (name := tqbeLoopParamIdent) "%" noWs ident (":" tqbe_ty)? " = " tqbe_arg : tqbe_loop_param
syntax (name := tqbeLoopParamWild) "%" noWs "_" (":" tqbe_ty)? " = " tqbe_arg : tqbe_loop_param

/-- Argument of a Lean macro: `%x`, `@l`, or `⟨term⟩`. -/
syntax (name := tqbeMargVar) "%" noWs ident : tqbe_marg
syntax (name := tqbeMargLbl) "@" noWs ident : tqbe_marg
syntax (name := tqbeMargSplice) "⟨" term "⟩" : tqbe_marg

/-- Global symbol `$f`. -/
syntax (name := tqbeSym) "$" noWs ident : tqbe_sym

/-- Return type list after `->`. -/
syntax (name := tqbeRetsUnit) (priority := high) "(" ")" : tqbe_rets
syntax (name := tqbeRetsList) (priority := high) "[" tqbe_ty,* "]" : tqbe_rets
syntax (name := tqbeRetsTuple) (priority := high) "(" tqbe_ty "," tqbe_ty,+ ")" : tqbe_rets
syntax (name := tqbeRetsSingle) tqbe_ty : tqbe_rets

/-- Branch/check/switch target. -/
syntax (name := tqbeTgtJump) "@" noWs ident ("(" tqbe_arg,* ")")? : tqbe_target
syntax (name := tqbeTgtBlock) "{" tqbe_stmt* "}" : tqbe_target
syntax (name := tqbeTgtBreak) "break" ("@" noWs ident)? ("(" tqbe_arg,* ")")? : tqbe_target
syntax (name := tqbeTgtCont) "continue" ("@" noWs ident)? ("(" tqbe_arg,* ")")? : tqbe_target

/-- Switch arm. -/
syntax (name := tqbeSwArmPat) tqbe_arg " => " tqbe_target (",")? : tqbe_switch_arm
syntax (name := tqbeSwArmDef) "_" " => " tqbe_target (",")? : tqbe_switch_arm

/-- Statements. -/
syntax (name := tqbeStmtCallTy) (priority := high)
    tqbe_opt_param,+ " =" noWs tqbe_ty &"call" ppSpace tqbe_sym "(" tqbe_arg,* ")" : tqbe_stmt
syntax (name := tqbeStmtLoadTy) (priority := high)
    tqbe_opt_param,+ " =" noWs tqbe_ty &"load" ppSpace tqbe_arg : tqbe_stmt
syntax (name := tqbeStmtOpTy)
    tqbe_opt_param,+ " =" noWs tqbe_ty ident tqbe_arg,* : tqbe_stmt
syntax (name := tqbeStmtCall) (priority := high)
    tqbe_opt_param,+ " = " &"call" ppSpace tqbe_sym "(" tqbe_arg,* ")" : tqbe_stmt
syntax (name := tqbeStmtLoadComma) (priority := high)
    tqbe_opt_param,+ " = " &"load" ppSpace tqbe_ty "," tqbe_arg : tqbe_stmt
syntax (name := tqbeStmtLoad) (priority := high)
    tqbe_opt_param,+ " = " &"load" ppSpace tqbe_arg : tqbe_stmt
syntax (name := tqbeStmtOp)
    tqbe_opt_param,+ " = " ident tqbe_arg,* : tqbe_stmt
syntax (name := tqbeStmtStoreTy)
    &"store" ppSpace tqbe_ty tqbe_arg "," tqbe_arg : tqbe_stmt
syntax (name := tqbeStmtStore) (priority := high)
    &"store" ppSpace tqbe_arg "," tqbe_arg : tqbe_stmt
syntax (name := tqbeStmtVoidCall)
    &"call" ppSpace tqbe_sym "(" tqbe_arg,* ")" : tqbe_stmt
syntax (name := tqbeStmtExit)
    &"exit" ppSpace tqbe_sym "(" tqbe_arg,* ")" : tqbe_stmt
syntax (name := tqbeStmtJmp)
    &"jmp" ppSpace "@" noWs ident ("(" tqbe_arg,* ")")? : tqbe_stmt
syntax (name := tqbeStmtJnz)
    &"jnz" ppSpace tqbe_arg "," tqbe_target "," tqbe_target : tqbe_stmt
syntax (name := tqbeStmtCheck)
    &"check" ppSpace tqbe_arg " else " tqbe_target : tqbe_stmt
syntax (name := tqbeStmtSwitch)
    &"switch" ppSpace tqbe_arg "{" tqbe_switch_arm* "}" : tqbe_stmt
syntax (name := tqbeStmtBindLoop) (priority := high) tqbe_opt_param,+ " <- " &"loop"
    ("@" noWs ident)? "(" tqbe_loop_param,* ")" "{" tqbe_stmt* "}" : tqbe_stmt
syntax (name := tqbeStmtLoop) &"loop" ("@" noWs ident)? "(" tqbe_loop_param,* ")"
    ("->" "@" noWs ident ("(" tqbe_opt_param,* ")")?)? "{" tqbe_stmt* "}" : tqbe_stmt
syntax (name := tqbeStmtBreak)
    "break" ("@" noWs ident)? ("(" tqbe_arg,* ")")? : tqbe_stmt
syntax (name := tqbeStmtCont)
    "continue" ("@" noWs ident)? ("(" tqbe_arg,* ")")? : tqbe_stmt
syntax (name := tqbeStmtRet) &"ret" (ppSpace tqbe_arg),* : tqbe_stmt
syntax (name := tqbeStmtHlt) &"hlt" : tqbe_stmt
syntax (name := tqbeStmtBlock)
    "@" noWs ident ("(" tqbe_opt_param,* ")")? "{" tqbe_stmt* "}" : tqbe_stmt
syntax (name := tqbeStmtBindMacro)
    tqbe_opt_param,+ " <- " ident "(" tqbe_marg,* ")" : tqbe_stmt
syntax (name := tqbeStmtUseMacro)
    &"use" ppSpace ident "(" tqbe_marg,* ")" : tqbe_stmt
syntax (name := tqbeStmtSplice) "⟨" term "⟩" : tqbe_stmt
syntax (name := tqbeStmtSeq) "{" tqbe_stmt* "}" : tqbe_stmt

end

meta section

open Lean Elab Command Term Meta

@[noinline] private def failAt {α : Type} (stx : Syntax) (msg : String) : TermElabM α :=
  throw (.error stx (MessageData.ofFormat msg))

@[noinline] private def failAtExpr {α : Type} (stx : Syntax) (pre : String) (e : Lean.Expr)
    (post : String := "") : TermElabM α :=
  let md := MessageData.ofFormat pre ++ indentExpr e ++
    (if post.isEmpty then .nil else MessageData.ofFormat post)
  throw (.error stx md)

@[noinline] private def failAtExpr2 {α : Type} (stx : Syntax) (pre : String) (e1 : Lean.Expr)
    (mid : String) (e2 : Lean.Expr) : TermElabM α :=
  throw (.error stx (MessageData.ofFormat pre ++ indentExpr e1 ++
    MessageData.ofFormat mid ++ indentExpr e2))

@[noinline] private def instExpr (e : Lean.Expr) : TermElabM Lean.Expr := do
  if !e.hasMVar then return e
  let mctx ← getMCtx
  let (e', mctx') := Lean.instantiateMVarsCore mctx e
  setMCtx mctx'
  return e'

@[noinline] private def withLocalD {α : Type} (x : Name) (ty : Lean.Expr)
    (k : Lean.Expr → TermElabM α) : TermElabM α :=
  withLocalDeclD x ty k

@[noinline] public def tqbeKind (stx : Syntax) : String :=
  match stx.getKind with
  | .str (.str (.str (.str .anonymous "LeanQbe") "T") "Notation") s => s
  | _ => ""

@[noinline] private def mkQbeTConst (s : String) : Lean.Expr :=
  Lean.mkConst (.str (.str (.str .anonymous "LeanQbe") "T") s)

@[noinline] private def mkOpCodeConst (s : String) : Lean.Expr :=
  Lean.mkConst (.str (.str (.str (.str .anonymous "LeanQbe") "T") "OpCode") s)

@[noinline] private def mkCmpConst (isFloat : Bool) (s : String) : Lean.Expr :=
  let cls := if isFloat then "FCmpOp" else "CmpOp"
  Lean.mkConst (.str (.str (.str (.str .anonymous "LeanQbe") "T") cls) s)

@[noinline] private def mkExprC (s : String) : Lean.Expr :=
  Lean.mkConst (.str (.str (.str (.str .anonymous "LeanQbe") "T") "Expr") s)

@[noinline] private def mkTyC (s : String) : Lean.Expr :=
  Lean.mkConst (.str (.str (.str (.str .anonymous "LeanQbe") "T") "Ty") s)

@[noinline] private def mkArgC (s : String) : Lean.Expr :=
  Lean.mkConst (.str (.str (.str (.str .anonymous "LeanQbe") "T") "Arg") s)

@[noinline] private def mkFmtC (s : String) : Lean.Expr :=
  Lean.mkConst (.str (.str (.str (.str .anonymous "LeanQbe") "T") "Fmt") s)

@[noinline] private def elabTermChecked (ref t : Syntax) (ty : Lean.Expr)
    (errPre : String) (errPost : String := "") : TermElabM Lean.Expr := do
  let e ← elabTermEnsuringType t ty
  synthesizeSyntheticMVarsNoPostponing
  let e ← instExpr e
  if e.hasExprMVar then
    failAtExpr ref errPre e errPost
  return e

/-! ## Meta elaborator helpers -/

private def fastNat? (e : Lean.Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | .const ``Nat.zero [] => some 0
  | .app (.app (.app (.const ``OfNat.ofNat _) _) (.lit (.natVal n))) _ => some n
  | _ => none

public def tyConst : Lean.Expr := Lean.mkConst ``LeanQbe.T.Ty
public def listTyConst : Lean.Expr := mkApp (Lean.mkConst ``List [.zero]) tyConst
public def boolTyExpr : Lean.Expr := Lean.mkConst ``LeanQbe.T.Ty.bool
public def i64TyExpr : Lean.Expr := Lean.mkConst ``LeanQbe.T.i64
public def i32TyExpr : Lean.Expr := Lean.mkConst ``LeanQbe.T.i32
public def i16TyExpr : Lean.Expr := Lean.mkConst ``LeanQbe.T.i16
public def i8TyExpr : Lean.Expr := Lean.mkConst ``LeanQbe.T.i8
public def punitTy : Lean.Expr := Lean.mkConst ``PUnit [.succ .zero]
public def punitVal : Lean.Expr := Lean.mkConst ``PUnit.unit [.succ .zero]

public def fmtConst : Fmt → Lean.Expr
  | .h => mkFmtC "h"
  | .s => mkFmtC "s"
  | .d => mkFmtC "d"
  | .q => mkFmtC "q"

public def mkBitsTy (nExpr : Lean.Expr) : Lean.Expr :=
  match fastNat? nExpr with
  | some 8 => i8TyExpr
  | some 16 => i16TyExpr
  | some 32 => i32TyExpr
  | some 64 => i64TyExpr
  | _ => mkApp (mkTyC "bits") nExpr

public def mkFloatTy : Fmt → Lean.Expr
  | .h => mkQbeTConst "f16"
  | .s => mkQbeTConst "f32"
  | .d => mkQbeTConst "f64"
  | .q => mkQbeTConst "f128"

public def mkPairTy (a b : Lean.Expr) : Lean.Expr :=
  mkApp2 (mkTyC "pair") a b

public def listLit (elemTy : Lean.Expr) (es : List Lean.Expr) (lvl : Lean.Level := .zero) :
    Lean.Expr :=
  let rec go : List Lean.Expr → Lean.Expr
    | [] => mkApp (Lean.mkConst ``List.nil [lvl]) elemTy
    | e :: rest => mkApp3 (Lean.mkConst ``List.cons [lvl]) elemTy e (go rest)
  go es

public def mkTupTy (elemKind f : Lean.Expr) (tys : List Lean.Expr) : Lean.Expr :=
  mkApp3 (Lean.mkConst ``LeanQbe.T.Tup) elemKind f (listLit elemKind tys)

public def mkArgApp (ctxV : Lean.Expr) : Lean.Expr :=
  mkApp (Lean.mkConst ``LeanQbe.T.Arg) ctxV

private def mkTupElemsGo (elemKind f : Lean.Expr) :
    List Lean.Expr → List Lean.Expr → Lean.Expr
  | [], _ => Lean.mkConst ``Unit.unit
  | t :: ts, vals =>
    match vals with
    | [] => Lean.mkConst ``Unit.unit
    | v :: vs =>
      mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) (mkApp f t) (mkTupTy elemKind f ts) v
        (mkTupElemsGo elemKind f ts vs)

public def mkTupElems (elemKind f : Lean.Expr) (tys : List Lean.Expr) (vals : List Lean.Expr) :
    Lean.Expr :=
  mkTupElemsGo elemKind f tys vals

private def mkTypedProjGo (elemKind f : Lean.Expr) :
    List Lean.Expr → Lean.Expr → Nat → Lean.Expr
  | [], base, _ => base
  | t :: ts, base, i =>
    match i with
    | 0 =>
      mkApp3 (Lean.mkConst ``Prod.fst [.zero, .zero]) (mkApp f t) (mkTupTy elemKind f ts) base
    | i' + 1 =>
      let snd := mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero])
        (mkApp f t) (mkTupTy elemKind f ts) base
      mkTypedProjGo elemKind f ts snd i'

public def mkTypedProj (elemKind f : Lean.Expr) (tys : List Lean.Expr) (base : Lean.Expr)
    (i : Nat) : Lean.Expr :=
  mkTypedProjGo elemKind f tys base i

public inductive TyShape
  | bool
  | bits (n? : Option Nat) (nExpr : Lean.Expr)
  | float (fmt : Fmt)
  | pair (a b : TyShape) (aExpr bExpr : Lean.Expr)
  | other (tyExpr : Lean.Expr)

private def toTyShapeFast? : Lean.Expr → Option TyShape
  | .const ``LeanQbe.T.Ty.bool [] => some .bool
  | .app (.const ``LeanQbe.T.Ty.bits []) nExpr =>
    match fastNat? nExpr with
    | some n => some (.bits (some n) nExpr)
    | none => none
  | .app (.const ``LeanQbe.T.Ty.float []) (.const fn []) =>
    if fn == ``LeanQbe.T.Fmt.h then some (.float .h)
    else if fn == ``LeanQbe.T.Fmt.s then some (.float .s)
    else if fn == ``LeanQbe.T.Fmt.d then some (.float .d)
    else if fn == ``LeanQbe.T.Fmt.q then some (.float .q)
    else none
  | .app (.app (.const ``LeanQbe.T.Ty.pair []) a) b =>
    match toTyShapeFast? a, toTyShapeFast? b with
    | some sa, some sb => some (.pair sa sb a b)
    | _, _ => none
  | .const ``LeanQbe.T.i8 [] => some (.bits (some 8) (mkNatLit 8))
  | .const ``LeanQbe.T.i16 [] => some (.bits (some 16) (mkNatLit 16))
  | .const ``LeanQbe.T.i32 [] => some (.bits (some 32) (mkNatLit 32))
  | .const ``LeanQbe.T.i64 [] => some (.bits (some 64) (mkNatLit 64))
  | .const ``LeanQbe.T.f16 [] => some (.float .h)
  | .const ``LeanQbe.T.f32 [] => some (.float .s)
  | .const ``LeanQbe.T.f64 [] => some (.float .d)
  | .const ``LeanQbe.T.f128 [] => some (.float .q)
  | _ => none

private def toTyShapeGo : Nat → Lean.Expr → MetaM TyShape
  | 0, e => return .other e
  | fuel + 1, e => do
    if let some s := toTyShapeFast? e then
      return s
    let w ← whnf e
    match w with
    | .const ``LeanQbe.T.Ty.bool [] => return .bool
    | .app (.const ``LeanQbe.T.Ty.bits []) nExpr =>
      let nExpr' ← whnf nExpr
      return .bits (fastNat? nExpr' <|> fastNat? nExpr) nExpr
    | .app (.const ``LeanQbe.T.Ty.float []) fExpr =>
      let fExpr ← whnf fExpr
      match fExpr with
      | .const ``LeanQbe.T.Fmt.h [] => return .float .h
      | .const ``LeanQbe.T.Fmt.s [] => return .float .s
      | .const ``LeanQbe.T.Fmt.d [] => return .float .d
      | .const ``LeanQbe.T.Fmt.q [] => return .float .q
      | _ => return .other w
    | .app (.app (.const ``LeanQbe.T.Ty.pair []) a) b =>
      return .pair (← toTyShapeGo fuel a) (← toTyShapeGo fuel b) a b
    | _ => return .other w

public def toTyShape (e : Lean.Expr) : MetaM TyShape :=
  toTyShapeGo 4096 e

private def TyShape.leafCount? : TyShape → Option Nat
  | .bool | .bits _ _ | .float _ => some 1
  | .pair a b _ _ =>
    match a.leafCount?, b.leafCount? with
    | some ca, some cb => some (ca + cb)
    | _, _ => none
  | .other _ => none

private def TyShape.valType : TyShape → Lean.Expr
  | .bool => Lean.mkConst ``Bool
  | .bits _ nExpr => mkApp (Lean.mkConst ``BitVec) nExpr
  | .float f => mkApp (Lean.mkConst ``BitVec) (mkNatLit f.width)
  | .pair a b _ _ => mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) a.valType b.valType
  | .other e => mkApp (Lean.mkConst ``LeanQbe.T.Val) e

private def elabTyIdent (id : Syntax) : TermElabM Lean.Expr :=
  match id.getId with
  | `b | `bool => pure boolTyExpr
  | `w | `i32 => pure i32TyExpr
  | `l | `i64 => pure i64TyExpr
  | `i8 => pure i8TyExpr
  | `i16 => pure i16TyExpr
  | `s | `f32 => pure (mkFloatTy .s)
  | `d | `f64 => pure (mkFloatTy .d)
  | `f16 => pure (mkFloatTy .h)
  | `f128 => pure (mkFloatTy .q)
  | `v4i32 => pure (Lean.mkConst ``LeanQbe.T.v4i32)
  | `v8i32 => pure (Lean.mkConst ``LeanQbe.T.v8i32)
  | `v2i64 => pure (Lean.mkConst ``LeanQbe.T.v2i64)
  | `v4f32 => pure (Lean.mkConst ``LeanQbe.T.v4f32)
  | _ => do
    let e ← elabTermEnsuringType id tyConst
    synthesizeSyntheticMVarsNoPostponing
    let e ← instExpr e
    if e.hasExprMVar then
      failAt id s!"tqbe: could not resolve type {id.getId}"
    return e

private def elabFmtIdent (id : Syntax) : TermElabM Fmt :=
  match id.getId with
  | `h => pure .h
  | `s => pure .s
  | `d => pure .d
  | `q => pure .q
  | _ => failAt id "tqbe: expected float format h, s, d, or q"

private def mapTyList (elabOne : Syntax → TermElabM Lean.Expr) :
    List Syntax → List Lean.Expr → TermElabM (List Lean.Expr)
  | [], accRev => pure accRev.reverse
  | s :: rest, accRev => do
    let t ← elabOne s
    mapTyList elabOne rest (t :: accRev)

private def foldPairTys : Lean.Expr → List Lean.Expr → Lean.Expr
  | a, [] => a
  | a, [b] => mkPairTy a b
  | a, b :: rest => mkPairTy a (foldPairTys b rest)

private def elabTyGo : Nat → Syntax → TermElabM Lean.Expr
  | 0, stx => failAt stx "tqbe: type syntax nesting depth exceeded"
  | fuel + 1, stx => do
    match tqbeKind stx with
    | "tqbeTyIdent" => elabTyIdent (stx.getArg 0)
    | "tqbeTyBitsNum" => pure (mkBitsTy (mkNatLit (stx.getArg 1).toNat))
    | "tqbeTyBitsSplice" =>
      let e ← elabTermChecked stx (stx.getArg 2) (Lean.mkConst ``Nat)
        "tqbe: could not resolve bit-width"
      pure (mkBitsTy e)
    | "tqbeTyFloat" => return mkFloatTy (← elabFmtIdent (stx.getArg 1))
    | "tqbeTyVecNum" =>
      return mkApp2 (mkTyC "vec")
        (mkNatLit (stx.getArg 1).toNat) (← elabTyGo fuel (stx.getArg 2))
    | "tqbeTyVecIdent" =>
      let ke ← elabTermChecked stx (stx.getArg 1) (Lean.mkConst ``Nat)
        "tqbe: could not resolve vector rank"
      return mkApp2 (mkTyC "vec") ke (← elabTyGo fuel (stx.getArg 2))
    | "tqbeTyVecSplice" =>
      let ke ← elabTermChecked stx (stx.getArg 2) (Lean.mkConst ``Nat)
        "tqbe: could not resolve vector rank"
      return mkApp2 (mkTyC "vec") ke (← elabTyGo fuel (stx.getArg 4))
    | "tqbeTyPair" =>
      return mkPairTy (← elabTyGo fuel (stx.getArg 1)) (← elabTyGo fuel (stx.getArg 2))
    | "tqbeTyMask" =>
      return mkApp (mkTyC "mask") (← elabTyGo fuel (stx.getArg 1))
    | "tqbeTyParen" => elabTyGo fuel (stx.getArg 1)
    | "tqbeTyTuple" =>
      let head ← elabTyGo fuel (stx.getArg 1)
      let tail ← mapTyList (elabTyGo fuel) (stx.getArg 3).getSepArgs.toList []
      return foldPairTys head tail
    | "tqbeTySplice" =>
      elabTermChecked stx (stx.getArg 1) tyConst "tqbe: could not resolve spliced type"
    | _ => failAt stx "tqbe: unsupported type syntax"

public def elabTy (stx : TSyntax `tqbe_ty) : TermElabM Lean.Expr :=
  elabTyGo 4096 stx.raw

public def elabRets (stx : TSyntax `tqbe_rets) : TermElabM (List Lean.Expr) := do
  let raw := stx.raw
  match tqbeKind raw with
  | "tqbeRetsUnit" => pure []
  | "tqbeRetsList" => mapTyList (elabTyGo 4096) (raw.getArg 1).getSepArgs.toList []
  | "tqbeRetsTuple" =>
    let head ← elabTyGo 4096 (raw.getArg 1)
    let tail ← mapTyList (elabTyGo 4096) (raw.getArg 3).getSepArgs.toList []
    pure (head :: tail)
  | "tqbeRetsSingle" => pure [← elabTyGo 4096 (raw.getArg 0)]
  | _ => failAt raw "tqbe: unsupported return type list"

public def parseOptParam (p : TSyntax `tqbe_opt_param) :
    TermElabM (Name × Option (TSyntax `tqbe_ty)) := do
  let raw := p.raw
  match tqbeKind raw with
  | "tqbeOptParamIdent" =>
    let opt := raw.getArg 2
    let ty? := if opt.getNumArgs == 2 then some ⟨opt.getArg 1⟩ else none
    pure ((raw.getArg 1).getId, ty?)
  | "tqbeOptParamWild" =>
    let opt := raw.getArg 2
    let ty? := if opt.getNumArgs == 2 then some ⟨opt.getArg 1⟩ else none
    pure (`_, ty?)
  | _ => failAt raw "tqbe: expected %name or %name:ty"

/-! ## Context and de Bruijn abstraction -/

public structure VarBind where
  lvl : Nat
  proj? : Option (Nat × Lean.Expr × Lean.Expr × List Lean.Expr)
  ty : Lean.Expr

public inductive LabelRole
  | normal
  | loopHeader
  | loopBreak

public structure LabelBind where
  lvl : Nat
  proj? : Option (Nat × Lean.Expr × Lean.Expr × List Lean.Expr)
  sig : List Lean.Expr
  sigExpr : Lean.Expr
  role : LabelRole

public structure Ctx where
  V : Lean.Expr
  L : Lean.Expr
  rs? : Option (List Lean.Expr)
  rsExpr : Lean.Expr
  depth : Nat
  vars : NameMap VarBind
  labels : NameMap LabelBind
  varFVars : FVarIdMap (Nat × Option (Nat × Lean.Expr × Lean.Expr × List Lean.Expr))
  contTarget : Option (Nat × Option (Nat × Lean.Expr × Lean.Expr × List Lean.Expr) ×
    List Lean.Expr × Lean.Expr)
  breakTarget : Option (Nat × Option (Nat × Lean.Expr × Lean.Expr × List Lean.Expr) ×
    List Lean.Expr × Lean.Expr)

public def Ctx.exprTy (ctx : Ctx) : Lean.Expr :=
  mkApp3 (Lean.mkConst ``LeanQbe.T.Expr) ctx.V ctx.L ctx.rsExpr

public def Ctx.ref (ctx : Ctx) (lvl : Nat)
    (proj? : Option (Nat × Lean.Expr × Lean.Expr × List Lean.Expr)) (off : Nat := 0) : Lean.Expr :=
  let base := Lean.Expr.bvar (ctx.depth - 1 - lvl + off)
  match proj? with
  | none => base
  | some (i, kind, f, tys) => mkTypedProj kind f tys base i

private def abstractExpr (ctx : Ctx) (off : Nat) : Lean.Expr → Lean.Expr
  | .fvar id => match ctx.varFVars.get? id with
    | some (lvl, proj?) => ctx.ref lvl proj? off
    | none => .fvar id
  | .app f a =>
    if !f.hasFVar && !a.hasFVar then .app f a
    else .app (abstractExpr ctx off f) (abstractExpr ctx off a)
  | .lam n t b bi =>
    .lam n (abstractExpr ctx off t) (abstractExpr ctx (off + 1) b) bi
  | .forallE n t b bi =>
    .forallE n (abstractExpr ctx off t) (abstractExpr ctx (off + 1) b) bi
  | .letE n t v b nd =>
    .letE n (abstractExpr ctx off t) (abstractExpr ctx off v) (abstractExpr ctx (off + 1) b) nd
  | .mdata d b => .mdata d (abstractExpr ctx off b)
  | .proj s i b => .proj s i (abstractExpr ctx off b)
  | e => e

public def Ctx.abstract (ctx : Ctx) (e : Lean.Expr) (off : Nat := 0) : Lean.Expr :=
  if !e.hasFVar then e else abstractExpr ctx off e

public def elabLean (ctx : Ctx) (t : Syntax) (ty : Lean.Expr) : TermElabM Lean.Expr := do
  let e ← elabTermChecked t t ty "tqbe: could not elaborate"
    "\ncompletely (add a type ascription)"
  return ctx.abstract e

public def withLoadBinder (ctx : Ctx) (x : Name) (ty : Lean.Expr)
    (k : Ctx → TermElabM Lean.Expr) : TermElabM Lean.Expr := do
  let lvl := ctx.depth
  let vTy := mkApp ctx.V ty
  if x == `_ || x == Name.anonymous then
    let body ← k { ctx with depth := ctx.depth + 1 }
    return .lam `v vTy body .default
  else
    withLocalD x vTy fun fv => do
      let ctx' := { ctx with
        depth := ctx.depth + 1
        vars := ctx.vars.insert x { lvl, proj? := none, ty }
        varFVars := ctx.varFVars.insert fv.fvarId! (lvl, none) }
      let body ← k ctx'
      return .lam x vTy body .default

public def withTupleVars (ctx : Ctx) (ps : List (Name × Lean.Expr))
    (k : Ctx → TermElabM Lean.Expr) : TermElabM Lean.Expr := do
  let lvl := ctx.depth
  let elemTys := ps.map (·.2)
  let tupTy := mkTupTy tyConst ctx.V elemTys
  let rec go (i : Nat) (rem : List (Name × Lean.Expr)) (c : Ctx) : TermElabM Lean.Expr :=
    match rem with
    | [] => k c
    | (x, ty) :: rest =>
      if x == `_ || x == Name.anonymous then
        go (i + 1) rest c
      else
        withLocalD x (mkApp ctx.V ty) fun fv =>
          let proj := some (i, tyConst, ctx.V, elemTys)
          let c' := { c with
            vars := c.vars.insert x { lvl, proj? := proj, ty }
            varFVars := c.varFVars.insert fv.fvarId! (lvl, proj) }
          go (i + 1) rest c'
  let body ← go 0 ps { ctx with depth := ctx.depth + 1 }
  return .lam `p tupTy body .default

public def withGroupLabels (ctx : Ctx)
    (ls : List (Option Name × List Lean.Expr × Lean.Expr × LabelRole))
    (k : Ctx → TermElabM Lean.Expr) : TermElabM Lean.Expr := do
  let lvl := ctx.depth
  let elemTys := ls.map (·.2.2.1)
  let tupTy := mkTupTy listTyConst ctx.L elemTys
  let rec go (j : Nat) (rem : List (Option Name × List Lean.Expr × Lean.Expr × LabelRole))
      (c : Ctx) : TermElabM Lean.Expr :=
    match rem with
    | [] => k c
    | (lName?, ts, tsExpr, role) :: rest =>
      match lName? with
      | none => go (j + 1) rest c
      | some lName =>
        if lName == `_ || lName == Name.anonymous then
          go (j + 1) rest c
        else
          withLocalD lName (mkApp ctx.L tsExpr) fun fv =>
            let proj := some (j, listTyConst, ctx.L, elemTys)
            let c' := { c with
              labels := c.labels.insert lName
                { lvl, proj? := proj, sig := ts, sigExpr := tsExpr, role }
              varFVars := c.varFVars.insert fv.fvarId! (lvl, proj) }
            go (j + 1) rest c'
  let body ← go 0 ls { ctx with depth := ctx.depth + 1 }
  return .lam `Js tupTy body .default

/-! ## Operands and lane-wise immediates -/

public def bvNatLit (nExpr : Lean.Expr) (n : Nat) : Lean.Expr :=
  mkApp3 (Lean.mkConst ``OfNat.ofNat [.zero]) (mkApp (Lean.mkConst ``BitVec) nExpr)
    (mkRawNatLit n) (mkApp2 (Lean.mkConst ``BitVec.instOfNat) nExpr (mkRawNatLit n))

private def bvNegLit (nExpr : Lean.Expr) (n : Nat) : Lean.Expr :=
  let bvTy := mkApp (Lean.mkConst ``BitVec) nExpr
  mkApp3 (Lean.mkConst ``Neg.neg [.zero]) bvTy (mkApp (Lean.mkConst ``BitVec.instNeg) nExpr)
    (bvNatLit nExpr n)

private def extractTyListGo : Nat → Lean.Expr → List Lean.Expr → MetaM (Option (List Lean.Expr))
  | 0, _, _ => return none
  | fuel + 1, e, accRev => do
    let cur ← whnf e
    match cur with
    | .app (.const ``List.nil _) _ => return some accRev.reverse
    | .app (.app (.app (.const ``List.cons _) _) t) rest =>
      extractTyListGo fuel rest (t :: accRev)
    | _ => return none

public def extractTyList? (e : Lean.Expr) : MetaM (Option (List Lean.Expr)) :=
  extractTyListGo 4096 e []

private def isArgTyApp? (ctxV : Lean.Expr) (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let w ← whnf e
  if w.isAppOfArity ``LeanQbe.T.Arg 2 then
    if ← isDefEq w.appFn!.appArg! ctxV then
      return some w.appArg!
  return none

private def isVApp? (ctxV : Lean.Expr) (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let w ← whnf e
  match w with
  | .app fn arg =>
    if ← isDefEq fn ctxV then return some arg else return none
  | _ => return none

public def isLApp? (ctxL : Lean.Expr) (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let w ← whnf e
  match w with
  | .app fn arg =>
    if ← isDefEq fn ctxL then return some arg else return none
  | _ => return none

public def checkTyEq (stx : Syntax) (expected actual : Lean.Expr) : TermElabM Unit := do
  unless ← isDefEq expected actual do
    failAtExpr2 stx "tqbe: type mismatch: expected" expected "\nbut got" actual

private def peekArgList (peekOne : Syntax → TermElabM (Option Lean.Expr)) :
    List Syntax → List Lean.Expr → TermElabM (Option (List Lean.Expr))
  | [], accRev => return some accRev.reverse
  | r :: rest, accRev => do
    let some tr ← peekOne r | return none
    peekArgList peekOne rest (tr :: accRev)

private def peekArgTyGo (ctx : Ctx) : Nat → Syntax → TermElabM (Option Lean.Expr)
  | 0, _ => return none
  | fuel + 1, stx => do
    match tqbeKind stx with
    | "tqbeArgVar" =>
      let x := stx.getArg 1
      match ctx.vars.find? x.getId with
      | some vb => return some vb.ty
      | none =>
        let s ← saveState
        try
          let e ← withTheReader Term.Context (fun c => { c with errToSorry := false }) <|
            elabTerm x none
          isVApp? ctx.V (← inferType e)
        catch _ =>
          s.restore
          return none
    | "tqbeArgParenAnn" => return some (← elabTyGo 4096 (stx.getArg 3))
    | "tqbeArgAnn" => return some (← elabTyGo 4096 (stx.getArg 2))
    | "tqbeArgTrue" | "tqbeArgFalse" => return some boolTyExpr
    | "tqbeArgPair" =>
      let some ta ← peekArgTyGo ctx fuel (stx.getArg 1) | return none
      let some ts ← peekArgList (peekArgTyGo ctx fuel) (stx.getArg 3).getSepArgs.toList [ta]
        | return none
      match ts with
      | [] => return none
      | t :: rest => return some (foldPairTys t rest)
    | "tqbeArgSplice" =>
      let s ← saveState
      try
        let e ← withTheReader Term.Context (fun c => { c with errToSorry := false }) <|
          elabTerm (stx.getArg 1) none
        isArgTyApp? ctx.V (← inferType e)
      catch _ =>
        s.restore
        return none
    | _ => return none

/-- Peek at the type of an operand without constructing `Arg` yet (for binary/cmp inference). -/
public def peekArgTy? (ctx : Ctx) (stx : TSyntax `tqbe_arg) : TermElabM (Option Lean.Expr) :=
  peekArgTyGo ctx 4096 stx.raw

public def checkBitsNatRange (stx : Syntax) (tyExpr : Lean.Expr) (n k : Nat) :
    TermElabM Unit := do
  unless k == 0 || k.log2 < n do
    failAtExpr stx s!"tqbe: integer literal {k} out of range for type" tyExpr
      s!"\n(expected < 2^{n})"

public def checkBitsNegRange (stx : Syntax) (tyExpr : Lean.Expr) (n k : Nat) :
    TermElabM Unit := do
  unless n ≥ 1 && k ≥ 1 && (k == 1 || (k - 1).log2 < n - 1) do
    if n == 0 then
      failAtExpr stx s!"tqbe: negative literal -{k} not valid for 0-bit type" tyExpr
    else if k == 0 then
      failAtExpr stx "tqbe: negative literal -0 not valid for type" tyExpr
    else
      failAtExpr stx s!"tqbe: negative literal -{k} out of range for type" tyExpr
        s!"\n(expected 1 ≤ k ≤ 2^{n - 1})"

private def hasSymbolicFloatGo : Nat → Lean.Expr → MetaM Bool
  | 0, _ => return false
  | fuel + 1, e => do
    let w ← whnf e
    if w.isAppOfArity ``LeanQbe.T.Ty.float 1 then
      return true
    else if w.isAppOfArity ``LeanQbe.T.Ty.vec 2 then
      hasSymbolicFloatGo fuel w.appArg!
    else if w.isAppOfArity ``LeanQbe.T.Ty.pair 2 then
      if ← hasSymbolicFloatGo fuel w.appFn!.appArg! then return true
      hasSymbolicFloatGo fuel w.appArg!
    else
      return false

private def mkProdVal (sa sb : TyShape) (va vb : Lean.Expr) : Lean.Expr :=
  mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) sa.valType sb.valType va vb

private def fillLanes (arr : Array Syntax)
    (elabLeaf : Lean.Expr → TyShape → Syntax → TermElabM Lean.Expr) :
    TyShape → Lean.Expr → Nat → TermElabM (Lean.Expr × Nat)
  | .pair sa sb aE bE, _, idx => do
    let (va, idx1) ← fillLanes arr elabLeaf sa aE idx
    let (vb, idx2) ← fillLanes arr elabLeaf sb bE idx1
    return (mkProdVal sa sb va vb, idx2)
  | s, te, idx => do
    let v ← elabLeaf te s arr[idx]!
    return (v, idx + 1)

private def fillPairElems (stx : Syntax) (tyExpr : Lean.Expr)
    (elabLeaf : Lean.Expr → TyShape → Syntax → TermElabM Lean.Expr) :
    List Syntax → TyShape → Lean.Expr → TermElabM Lean.Expr
  | [x], s, te => elabLeaf te s x
  | x :: xs, .pair sa sb aE bE, _ => do
    let va ← elabLeaf aE sa x
    let vb ← fillPairElems stx tyExpr elabLeaf xs sb bE
    return mkProdVal sa sb va vb
  | _, _, _ => failAtExpr stx "tqbe: pair immediate arity mismatch for type" tyExpr

private def elabImmAtShapeGo : Nat → Lean.Expr → TyShape → Syntax → TermElabM Lean.Expr
  | 0, _, _, stx => failAt stx "tqbe: immediate nesting depth exceeded"
  | fuel + 1, tyExpr, shape, stx => do
    match tqbeKind stx with
    | "tqbeArgNum" =>
      let n := stx.getArg 0
      let k := n.toNat
      match shape with
      | .bits n? nExpr =>
        if let some w := n? then
          checkBitsNatRange stx tyExpr w k
        return bvNatLit nExpr k
      | .float _ =>
        failAtExpr stx s!"tqbe: bare integer literal `{k}` is not valid for floating-point type"
          tyExpr "\n(use `imm ⟨...⟩`)"
      | .bool =>
        if k == 0 then return Lean.mkConst ``Bool.false
        else if k == 1 then return Lean.mkConst ``Bool.true
        else failAt stx s!"tqbe: invalid bool literal {k} (expected true, false, 0, or 1)"
      | .pair sa sb aE bE =>
        let va ← elabImmAtShapeGo fuel aE sa stx
        let vb ← elabImmAtShapeGo fuel bE sb stx
        return mkProdVal sa sb va vb
      | .other e =>
        if ← hasSymbolicFloatGo 256 e then
          failAtExpr stx s!"tqbe: bare integer literal `{k}` is not valid for floating-point type"
            tyExpr "\n(use `imm ⟨...⟩`)"
        let valTy := mkApp (mkQbeTConst "Val") e
        let t ← elabTermEnsuringType n valTy
        synthesizeSyntheticMVarsNoPostponing
        let t ← instExpr t
        if t.hasExprMVar then
          failAtExpr stx "tqbe: could not elaborate immediate at symbolic type" e
        return t
    | "tqbeArgNeg" =>
      let k := (stx.getArg 1).toNat
      match shape with
      | .bits n? nExpr =>
        if k == 0 then
          failAtExpr stx "tqbe: negative literal -0 not valid for type" tyExpr
        if let some w := n? then
          checkBitsNegRange stx tyExpr w k
        return bvNegLit nExpr k
      | .pair sa sb aE bE =>
        let va ← elabImmAtShapeGo fuel aE sa stx
        let vb ← elabImmAtShapeGo fuel bE sb stx
        return mkProdVal sa sb va vb
      | _ => failAtExpr stx s!"tqbe: negative literal -{k} not valid for type" tyExpr
    | "tqbeArgTrue" =>
      match shape with
      | .bool => return Lean.mkConst ``Bool.true
      | .pair sa sb aE bE =>
        let va ← elabImmAtShapeGo fuel aE sa stx
        let vb ← elabImmAtShapeGo fuel bE sb stx
        return mkProdVal sa sb va vb
      | _ => failAtExpr stx "tqbe: boolean literal `true` not valid for type" tyExpr
    | "tqbeArgFalse" =>
      match shape with
      | .bool => return Lean.mkConst ``Bool.false
      | .pair sa sb aE bE =>
        let va ← elabImmAtShapeGo fuel aE sa stx
        let vb ← elabImmAtShapeGo fuel bE sb stx
        return mkProdVal sa sb va vb
      | _ => failAtExpr stx "tqbe: boolean literal `false` not valid for type" tyExpr
    | "tqbeArgSplat" =>
      match shape with
      | .pair sa sb aE bE =>
        let va ← elabImmAtShapeGo fuel aE sa stx
        let vb ← elabImmAtShapeGo fuel bE sb stx
        return mkProdVal sa sb va vb
      | _ => elabImmAtShapeGo fuel tyExpr shape (stx.getArg 1)
    | "tqbeArgLanes" =>
      let arr := (stx.getArg 1).getSepArgs
      let some nLanes := shape.leafCount?
        | failAtExpr stx "tqbe: cannot build lane-wise immediate for symbolic type" tyExpr
      unless arr.size == nLanes do
        failAtExpr stx
          s!"tqbe: lane-wise immediate has {arr.size} lane(s), expected {nLanes} for" tyExpr
      let (v, _) ← fillLanes arr (elabImmAtShapeGo fuel) shape tyExpr 0
      return v
    | "tqbeArgPair" =>
      let a := stx.getArg 1
      let tail := (stx.getArg 3).getSepArgs
      fillPairElems stx tyExpr (elabImmAtShapeGo fuel) (a :: tail.toList) shape tyExpr
    | "tqbeArgParenAnn" =>
      let ty' ← elabTyGo 4096 (stx.getArg 3)
      checkTyEq stx tyExpr ty'
      elabImmAtShapeGo fuel tyExpr shape (stx.getArg 1)
    | "tqbeArgAnn" =>
      let ty' ← elabTyGo 4096 (stx.getArg 2)
      checkTyEq stx tyExpr ty'
      elabImmAtShapeGo fuel tyExpr shape (stx.getArg 0)
    | "tqbeArgImm" =>
      let valTy := mkApp (mkQbeTConst "Val") tyExpr
      elabTermChecked stx (stx.getArg 2) valTy "tqbe: could not elaborate immediate"
    | _ =>
      failAtExpr stx "tqbe: expected immediate value of type" tyExpr

private def elabArgGo (ctx : Ctx) :
    Nat → Option Lean.Expr → Syntax → TermElabM (Lean.Expr × Lean.Expr)
  | 0, _, stx => failAt stx "tqbe: operand nesting depth exceeded"
  | fuel + 1, expectedTy?, stx => do
    let mkVar (ty v : Lean.Expr) : Lean.Expr := mkApp3 (mkArgC "var") ctx.V ty v
    let mkImm (ty v : Lean.Expr) : Lean.Expr := mkApp3 (mkArgC "imm") ctx.V ty v
    match tqbeKind stx with
    | "tqbeArgVar" =>
      let x := stx.getArg 1
      match ctx.vars.find? x.getId with
      | some vb =>
        if let some et := expectedTy? then checkTyEq stx et vb.ty
        return (mkVar vb.ty (ctx.ref vb.lvl vb.proj?), vb.ty)
      | none =>
        match expectedTy? with
        | some et =>
          let e ← elabLean ctx x (mkApp ctx.V et)
          return (mkVar et e, et)
        | none =>
          let e ← elabTerm x none
          synthesizeSyntheticMVarsNoPostponing
          let e ← instExpr e
          if e.hasExprMVar then
            failAt stx s!"tqbe: could not infer type for %{x.getId}"
          let some ty ← isVApp? ctx.V (← inferType e)
            | failAt stx s!"tqbe: unknown variable %{x.getId} (or not of type V _)"
          let ty ← instExpr ty
          return (mkVar ty (ctx.abstract e), ty)
    | "tqbeArgParenAnn" =>
      let ty ← elabTyGo 4096 (stx.getArg 3)
      if let some et := expectedTy? then checkTyEq stx et ty
      elabArgGo ctx fuel (some ty) (stx.getArg 1)
    | "tqbeArgAnn" =>
      let ty ← elabTyGo 4096 (stx.getArg 2)
      if let some et := expectedTy? then checkTyEq stx et ty
      elabArgGo ctx fuel (some ty) (stx.getArg 0)
    | "tqbeArgSplice" =>
      let t := stx.getArg 1
      match expectedTy? with
      | some et =>
        let argTy := mkApp2 (mkQbeTConst "Arg") ctx.V et
        return (← elabLean ctx t argTy, et)
      | none =>
        let tyM ← mkFreshExprMVar (some tyConst)
        let argTy := mkApp2 (mkQbeTConst "Arg") ctx.V tyM
        let e ← elabTermEnsuringType t argTy
        synthesizeSyntheticMVarsNoPostponing
        let e ← instExpr e
        let ty ← instExpr tyM
        if ty.hasExprMVar || e.hasExprMVar then
          failAt stx "tqbe: could not infer type for spliced operand"
        return (ctx.abstract e, ty)
    | "tqbeArgImm" =>
      let t := stx.getArg 2
      match expectedTy? with
      | some et =>
        let valTy := mkApp (mkQbeTConst "Val") et
        let e ← elabLean ctx t valTy
        return (mkImm et e, et)
      | none =>
        let tyM ← mkFreshExprMVar (some tyConst)
        let valTy := mkApp (mkQbeTConst "Val") tyM
        let e ← elabTermEnsuringType t valTy
        synthesizeSyntheticMVarsNoPostponing
        let e ← instExpr e
        let ty ← instExpr tyM
        if ty.hasExprMVar || e.hasExprMVar then
          failAt stx "tqbe: could not infer type for spliced immediate"
        return (mkImm ty (ctx.abstract e), ty)
    | "tqbeArgTrue" =>
      if let some et := expectedTy? then
        let shape ← toTyShape et
        return (mkImm et (← elabImmAtShapeGo 4096 et shape stx), et)
      else
        return (mkImm boolTyExpr (Lean.mkConst ``Bool.true), boolTyExpr)
    | "tqbeArgFalse" =>
      if let some et := expectedTy? then
        let shape ← toTyShape et
        return (mkImm et (← elabImmAtShapeGo 4096 et shape stx), et)
      else
        return (mkImm boolTyExpr (Lean.mkConst ``Bool.false), boolTyExpr)
    | _ =>
      match expectedTy? with
      | some et =>
        let shape ← toTyShape et
        let v ← elabImmAtShapeGo 4096 et shape stx
        return (mkImm et v, et)
      | none =>
        if let some et ← peekArgTyGo ctx 4096 stx then
          let shape ← toTyShape et
          let v ← elabImmAtShapeGo 4096 et shape stx
          return (mkImm et v, et)
        failAt stx "tqbe: cannot infer type for immediate (add `:ty`, e.g. `0:l`)"

public def elabArg (ctx : Ctx) (expectedTy? : Option Lean.Expr) (stx : TSyntax `tqbe_arg) :
    TermElabM (Lean.Expr × Lean.Expr) :=
  elabArgGo ctx 4096 expectedTy? stx.raw

public def elabArgListWithSig (ctx : Ctx) (stx : Syntax) (sig : List Lean.Expr)
    (args : Array (TSyntax `tqbe_arg)) : TermElabM Lean.Expr := do
  unless args.size == sig.length do
    failAt stx s!"tqbe: expected {sig.length} argument(s), got {args.size}"
  let rec go (i : Nat) (rem : List Lean.Expr) (accRev : List Lean.Expr) :
      TermElabM (List Lean.Expr) := do
    match rem with
    | [] => pure accRev.reverse
    | t :: ts =>
      if h : i < args.size then
        let (ae, _) ← elabArgGo ctx 4096 (some t) args[i].raw
        go (i + 1) ts (ae :: accRev)
      else pure accRev.reverse
  let argElems ← go 0 sig []
  return mkTupElems tyConst (mkArgApp ctx.V) sig argElems

public def elabArgListOpen (ctx : Ctx) (args : Array (TSyntax `tqbe_arg)) :
    TermElabM (List Lean.Expr × Lean.Expr) := do
  let rec go (rem : List (TSyntax `tqbe_arg)) (tysRev aesRev : List Lean.Expr) :
      TermElabM (List Lean.Expr × List Lean.Expr) := do
    match rem with
    | [] => pure (tysRev.reverse, aesRev.reverse)
    | a :: rest =>
      let (ae, ty) ← elabArgGo ctx 4096 none a.raw
      go rest (ty :: tysRev) (ae :: aesRev)
  let (tys, aes) ← go args.toList [] []
  return (tys, mkTupElems tyConst (mkArgApp ctx.V) tys aes)

public def symLit (s : TSyntax `tqbe_sym) : TermElabM Lean.Expr := do
  let rec findId : List Syntax → Option Syntax
    | [] => none
    | a :: rest => if a.isIdent then some a else findId rest
  let some f := findId s.raw.getArgs.toList | failAt s.raw "tqbe: expected $symbol"
  return mkStrLit f.getId.toString

public def withResolvedMacroArgs {α : Type} (ctx : Ctx) (ys : Array (TSyntax `tqbe_marg))
    (k : Ctx → Array Term → TermElabM α) : TermElabM α :=
  let rec go (i : Nat) (rem : List (TSyntax `tqbe_marg)) (c : Ctx) (acc : Array Term) :
      TermElabM α := do
    match rem with
    | [] => k c acc
    | y :: rest =>
      let stx := y.raw
      match tqbeKind stx with
      | "tqbeMargVar" =>
        let x := stx.getArg 1
        match c.vars.find? x.getId with
        | some vb =>
          let fresh := Name.mkSimple s!"__tqbe_marg_{c.depth}_{i}"
          withLocalD fresh (mkApp c.V vb.ty) fun fv =>
            let c' := { c with varFVars := c.varFVars.insert fv.fvarId! (vb.lvl, vb.proj?) }
            go (i + 1) rest c' (acc.push (mkIdentFrom x fresh))
        | none => go (i + 1) rest c (acc.push ⟨x⟩)
      | "tqbeMargLbl" =>
        let l := stx.getArg 1
        match c.labels.find? l.getId with
        | some lb =>
          let fresh := Name.mkSimple s!"__tqbe_marg_{c.depth}_{i}"
          withLocalD fresh (mkApp c.L lb.sigExpr) fun fv =>
            let c' := { c with varFVars := c.varFVars.insert fv.fvarId! (lb.lvl, lb.proj?) }
            go (i + 1) rest c' (acc.push (mkIdentFrom l fresh))
        | none => go (i + 1) rest c (acc.push ⟨l⟩)
      | "tqbeMargSplice" => go (i + 1) rest c (acc.push ⟨stx.getArg 1⟩)
      | _ => failAt stx "tqbe: unsupported macro argument"
  go 0 ys.toList ctx #[]

private def elabImm8 (stx : TSyntax `tqbe_arg) : TermElabM Lean.Expr := do
  let raw := stx.raw
  match tqbeKind raw with
  | "tqbeArgNum" =>
    let n := (raw.getArg 0).toNat
    unless n < 256 do
      failAt raw s!"tqbe: 8-bit immediate {n} out of range (expected < 256)"
    pure (bvNatLit (mkNatLit 8) n)
  | "tqbeArgSplice" =>
    elabTermChecked raw (raw.getArg 1) (mkApp (Lean.mkConst ``BitVec) (mkNatLit 8))
      "tqbe: could not elaborate 8-bit immediate"
  | _ => failAt raw "tqbe: expected 8-bit immediate (numeral or ⟨BitVec 8⟩)"

/-! ## Operation instruction builder (`Op.mk` + projection lambdas) -/

private def isCmpOpName : String → Bool
  | "eq" | "ne" | "ult" | "ule" | "ugt" | "uge" | "slt" | "sle" | "sgt" | "sge" => true
  | _ => false

private def isFCmpOpName : String → Bool
  | "eq" | "ne" | "lt" | "le" | "gt" | "ge" | "ord" | "uno" => true
  | _ => false

private def isUnaryOpName : String → Bool
  | "copy" | "neg" | "not" | "bswap" | "fsqrt" | "fneg" | "fabs" => true
  | _ => false

private def isUnaryBitsOpName : String → Bool
  | "clz" | "cls" | "rbit" | "ctz" | "popcnt" => true
  | _ => false

private def lookupBinOp? (s : String) : Option String :=
  match s with
  | "add" | "sub" | "mul" | "and" | "or" | "xor" | "shl" | "lshr" | "ashr"
  | "rotl" | "rotr" | "fadd" | "fsub" | "fmul" | "fdiv" | "shufb" => some s
  | "shr" => some "lshr"
  | "sar" => some "ashr"
  | _ => none

private def lookupDivOp? (s : String) : Option String :=
  match s with
  | "udiv" | "sdiv" | "urem" | "srem" | "udiv0" | "sdiv0" | "urem0" | "srem0" => some s
  | "div" => some "sdiv"
  | "rem" => some "srem"
  | _ => none

private def parseQbeCmp? (s : String) : Option (String × Lean.Expr) :=
  match s.toList with
  | 'c' :: rest =>
    match rest.getLast?, rest.dropLast with
    | some 'w', o =>
      let nm := String.ofList o
      if isCmpOpName nm then some (nm, i32TyExpr) else none
    | some 'l', o =>
      let nm := String.ofList o
      if isCmpOpName nm then some (nm, i64TyExpr) else none
    | _, _ => none
  | _ => none

private def parseFCmp? (s : String) : Option (String × Option Lean.Expr) :=
  match s.toList with
  | 'f' :: rest =>
    let rStr := String.ofList rest
    if isFCmpOpName rStr then some (rStr, none)
    else
      let fmtTy? := match rest.getLast? with
        | some 'h' => some (mkFloatTy .h)
        | some 's' => some (mkFloatTy .s)
        | some 'd' => some (mkFloatTy .d)
        | some 'q' => some (mkFloatTy .q)
        | _ => none
      let base := String.ofList rest.dropLast
      match isFCmpOpName base, fmtTy? with
      | true, some fty => some (base, some fty)
      | _, _ => none
  | _ => none

public def mkMaskEqRefl (mExpr : Lean.Expr) : Lean.Expr :=
  mkApp2 (Lean.mkConst ``Eq.refl [.succ .zero]) tyConst mExpr

private def inferArgTyFromList (ctx : Ctx) (stx : Syntax) (args : Array (TSyntax `tqbe_arg)) :
    TermElabM Lean.Expr :=
  let rec go : List (TSyntax `tqbe_arg) → TermElabM Lean.Expr
    | [] =>
      failAt stx "tqbe: could not infer operand type (add `:ty` after `=` or on an operand)"
    | a :: rest => do
      if let some t ← peekArgTyGo ctx 4096 a.raw then
        return t
      go rest
  go args.toList

private def requireBitsWidth (stx : Syntax) (ty : Lean.Expr) : TermElabM Lean.Expr := do
  match ← toTyShape ty with
  | .bits _ nExpr => return nExpr
  | _ => failAtExpr stx "tqbe: expected bits type, got" ty

private def requireFloatFmt (stx : Syntax) (ty : Lean.Expr) : TermElabM Fmt := do
  match ← toTyShape ty with
  | .float f => return f
  | _ => failAtExpr stx "tqbe: expected float type, got" ty

@[noinline] private def mkBitcastEqMeta (t u : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let szT := mkApp (Lean.mkConst ``LeanQbe.T.Ty.size) t
  let szU := mkApp (Lean.mkConst ``LeanQbe.T.Ty.size) u
  if ← isDefEq szT szU then
    return some (mkApp2 (Lean.mkConst ``Eq.refl [.succ .zero]) (Lean.mkConst ``Nat) szT)
  let eqProp := mkApp3 (Lean.mkConst ``Eq [.succ .zero]) (Lean.mkConst ``Nat) szT szU
  let mvar ← mkFreshExprSyntheticOpaqueMVar eqProp
  let s ← saveState
  try
    let mut thms : SimpTheorems := {}
    thms ← thms.addDeclToUnfold ``LeanQbe.T.Ty.size
    thms ← thms.addDeclToUnfold ``LeanQbe.T.Fmt.width
    thms ← thms.addDeclToUnfold ``LeanQbe.T.Ty.vec
    let ctx ← Simp.mkContext
      (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    let (r?, _) ← dsimpGoal mvar.mvarId! ctx (simplifyTarget := true)
    if let some g' := r? then
      if let some gFalse ← g'.falseOrByContra then
        gFalse.withContext do
          Elab.Tactic.Omega.omega (← getLocalHyps).toList gFalse
    let h := (Lean.instantiateMVarsCore (← getMCtx) mvar).1
    if h.hasExprMVar then
      s.restore
      return none
    return some h
  catch _ =>
    s.restore
    return none

private def mkBitcastEq (stx : Syntax) (t u : Lean.Expr) : TermElabM Lean.Expr := do
  match ← mkBitcastEqMeta t u with
  | some h => return h
  | none => failAtExpr2 stx "tqbe: bitcast size mismatch between" t "\nand" u

@[noinline] private def mkOpApp (ctx : Ctx) (sig rs : List Lean.Expr) (code : Lean.Expr)
    (args : Array (TSyntax `tqbe_arg)) (stx : Syntax) : TermElabM Lean.Expr := do
  let sigExpr := listLit tyConst sig
  let rsExpr := listLit tyConst rs
  let argsTup ← elabArgListWithSig ctx stx sig args
  return mkAppN (Lean.mkConst ``LeanQbe.T.Op.mk) #[ctx.V, rsExpr, sigExpr, code, argsTup]

@[noinline] private def wrapLet (ctx : Ctx) (rsList : List Lean.Expr) (op : Lean.Expr)
    (binders : List (Name × Lean.Expr)) (k : Ctx → TermElabM Lean.Expr) : TermElabM Lean.Expr := do
  let tsExpr := listLit tyConst rsList
  let lam ← withTupleVars ctx binders k
  return mkAppN (mkExprC "let_") #[ctx.V, ctx.L, ctx.rsExpr, tsExpr, op, lam]

@[noinline] private def emitSingleOp (ctx : Ctx) (opId : Syntax) (sig : List Lean.Expr)
    (resTy code : Lean.Expr) (args : Array (TSyntax `tqbe_arg)) (outName : Name)
    (k : Ctx → TermElabM Lean.Expr) : TermElabM Lean.Expr := do
  let op ← mkOpApp ctx sig [resTy] code args opId
  wrapLet ctx [resTy] op [(outName, resTy)] k

@[noinline] private def checkArity (opId : Syntax) (name : String) (got n : Nat) :
    TermElabM Unit := do
  unless got == n do
    failAt opId s!"tqbe: `{name}` takes {n} operand(s), got {got}"

@[noinline] private def checkResArity (opId : Syntax) (name : String) (got n : Nat) :
    TermElabM Unit := do
  unless got == n do
    failAt opId s!"tqbe: `{name}` produces {n} result(s), got {got} LHS binder(s)"

@[noinline] private def resolveSingleResTy (opId : Syntax) (opResTy? : Option Lean.Expr)
    (lhs : List (Name × Option Lean.Expr)) : TermElabM (Option Lean.Expr) := do
  match opResTy?, lhs with
  | some t1, [(_, some t2)] => checkTyEq opId t1 t2; return some t1
  | some t1, [(_, none)] => return some t1
  | none, [(_, some t2)] => return some t2
  | _, _ => return none

@[noinline] private def elabMaskCmp (ctx : Ctx) (opId : Syntax) (args : Array (TSyntax `tqbe_arg))
    (resTy? : Option Lean.Expr) (outName : Name) (k : Ctx → TermElabM Lean.Expr)
    (isFloat : Bool) (cmpCtor : String) (t : Lean.Expr) : TermElabM Lean.Expr := do
  let mDef := mkApp (mkTyC "mask") t
  let mDefault ← match ← toTyShape t with
    | .bool | .bits _ _ | .float _ => pure boolTyExpr
    | _ => pure mDef
  let mUse ← match resTy? with
    | some rt => checkTyEq opId mDef rt; pure rt
    | none => pure mDefault
  let opName := if isFloat then "fcmp" else "cmp"
  let code := mkApp4 (mkOpCodeConst opName) (mkCmpConst isFloat cmpCtor) t mUse (mkMaskEqRefl mUse)
  emitSingleOp ctx opId [t, t] mUse code args outName k

@[noinline] private def elabAssignMulti (ctx : Ctx) (lhs : List (Name × Option Lean.Expr))
    (opResTy? : Option Lean.Expr) (opId : Syntax) (name : String)
    (args : Array (TSyntax `tqbe_arg)) (k : Ctx → TermElabM Lean.Expr) :
    TermElabM (Option Lean.Expr) := do
  if name == "addc" || name == "subb" then
    checkResArity opId name lhs.length 2; checkArity opId name args.size 3
    let nTy ← match opResTy?, lhs[0]!.2 with
      | some t, _ => pure t
      | none, some t => pure t
      | none, none => inferArgTyFromList ctx opId #[args[0]!, args[1]!]
    let nExpr ← requireBitsWidth opId nTy
    let bitsTy := mkBitsTy nExpr
    if let some t0 := lhs[0]!.2 then checkTyEq opId bitsTy t0
    if let some bt := lhs[1]!.2 then checkTyEq opId boolTyExpr bt
    let op ← mkOpApp ctx [bitsTy, bitsTy, boolTyExpr] [bitsTy, boolTyExpr]
      (mkApp (mkOpCodeConst name) nExpr) args opId
    return some (← wrapLet ctx [bitsTy, boolTyExpr] op
      [(lhs[0]!.1, bitsTy), (lhs[1]!.1, boolTyExpr)] k)
  if name == "umulw" || name == "smulw" then
    checkResArity opId name lhs.length 2; checkArity opId name args.size 2
    let nTy ← match opResTy?, lhs[0]!.2, lhs[1]!.2 with
      | some t, _, _ => pure t
      | none, some t, _ => pure t
      | none, _, some t => pure t
      | none, none, none => inferArgTyFromList ctx opId args
    let nExpr ← requireBitsWidth opId nTy
    let bitsTy := mkBitsTy nExpr
    if let some t0 := lhs[0]!.2 then checkTyEq opId bitsTy t0
    if let some t1 := lhs[1]!.2 then checkTyEq opId bitsTy t1
    let op ← mkOpApp ctx [bitsTy, bitsTy] [bitsTy, bitsTy]
      (mkApp (mkOpCodeConst name) nExpr) args opId
    return some (← wrapLet ctx [bitsTy, bitsTy] op [(lhs[0]!.1, bitsTy), (lhs[1]!.1, bitsTy)] k)
  if name == "unpair" then
    checkResArity opId name lhs.length 2; checkArity opId name args.size 1
    let (aTy, bTy) ← match ← peekArgTyGo ctx 4096 args[0]!.raw with
      | some pTy =>
        match ← toTyShape pTy with
        | .pair _ _ aE bE =>
          if let some rt := opResTy? then checkTyEq opId (mkPairTy aE bE) rt
          pure (aE, bE)
        | _ => failAtExpr opId "tqbe: `unpair` operand has non-pair type" pTy
      | none =>
        match opResTy? with
        | some rt =>
          match ← toTyShape rt with
          | .pair _ _ aE bE => pure (aE, bE)
          | _ => failAtExpr opId "tqbe: `unpair` expected pair type, got" rt
        | none =>
          match lhs[0]!.2, lhs[1]!.2 with
          | some aE, some bE => pure (aE, bE)
          | _, _ => failAt opId "tqbe: could not infer types for `unpair`"
    if let some t0 := lhs[0]!.2 then checkTyEq opId aTy t0
    if let some t1 := lhs[1]!.2 then checkTyEq opId bTy t1
    let op ← mkOpApp ctx [mkPairTy aTy bTy] [aTy, bTy]
      (mkApp2 (mkOpCodeConst "unpair") aTy bTy) args opId
    return some (← wrapLet ctx [aTy, bTy] op [(lhs[0]!.1, aTy), (lhs[1]!.1, bTy)] k)
  return none

@[noinline] private def elabAssignConv (ctx : Ctx) (opId : Syntax) (name : String)
    (resTy? : Option Lean.Expr) (args : Array (TSyntax `tqbe_arg)) (outName : Name)
    (k : Ctx → TermElabM Lean.Expr) : TermElabM (Option Lean.Expr) := do
  if name == "zext" || name == "sext" || name == "trunc" then
    checkArity opId name args.size 1
    let some dstTy := resTy?
      | failAt opId s!"tqbe: `{name}` requires explicit destination type (e.g. `=l {name}`)"
    let srcTy ← inferArgTyFromList ctx opId args
    let srcShape ← toTyShape srcTy
    let dstShape ← toTyShape dstTy
    let mExpr ← match srcShape with
      | .bits _ me => pure me
      | _ => failAtExpr opId "tqbe: expected bits type, got" srcTy
    let nExpr ← match dstShape with
      | .bits _ ne => pure ne
      | _ => failAtExpr opId "tqbe: expected bits type, got" dstTy
    if let (.bits (some m) _, .bits (some n) _) := (srcShape, dstShape) then
      if name == "trunc" then
        unless n ≤ m do
          failAt opId
            s!"tqbe: `trunc` destination width ({n}) cannot exceed source width ({m})"
      else
        unless m ≤ n do
          failAt opId
            s!"tqbe: `{name}` destination width ({n}) cannot be smaller than source width ({m})"
    let srcBits := mkBitsTy mExpr
    let dstBits := mkBitsTy nExpr
    return some (← emitSingleOp ctx opId [srcBits] dstBits
      (mkApp2 (mkOpCodeConst name) mExpr nExpr) args outName k)
  if name.startsWith "ext" && name.length == 5 then
    match name.toList with
    | ['e', 'x', 't', sg, sz] =>
      let srcW? := match sz with | 'b' => some 8 | 'h' => some 16 | 'w' => some 32 | _ => none
      if (sg == 's' || sg == 'u') && srcW?.isSome then
        checkArity opId name args.size 1
        let some dstTy := resTy?
          | failAt opId s!"tqbe: `{name}` requires explicit destination type (e.g. `=l {name}`)"
        let srcW := srcW?.get!
        let mExpr := mkNatLit srcW
        let dstShape ← toTyShape dstTy
        let nExpr ← match dstShape with
          | .bits _ ne => pure ne
          | _ => failAtExpr opId "tqbe: expected bits type, got" dstTy
        if let .bits (some n) _ := dstShape then
          unless srcW ≤ n do
            failAt opId (s!"tqbe: `{name}` destination width ({n}) cannot be smaller than " ++
              s!"source width ({srcW})")
        let ctor := if sg == 's' then "sext" else "zext"
        let srcBits := mkBitsTy mExpr
        let dstBits := mkBitsTy nExpr
        return some (← emitSingleOp ctx opId [srcBits] dstBits
          (mkApp2 (mkOpCodeConst ctor) mExpr nExpr) args outName k)
    | _ => pure ()
  if name == "ofBool" then
    checkArity opId name args.size 1
    let some dstTy := resTy?
      | failAt opId "tqbe: `ofBool` requires explicit destination type (e.g. `=l ofBool`)"
    let nExpr ← requireBitsWidth opId dstTy
    let dstBits := mkBitsTy nExpr
    return some (← emitSingleOp ctx opId [boolTyExpr] dstBits
      (mkApp (mkOpCodeConst "ofBool") nExpr) args outName k)
  if name == "fptoui" || name == "fptosi" then
    checkArity opId name args.size 1
    let some dstTy := resTy?
      | failAt opId s!"tqbe: `{name}` requires explicit destination type"
    let srcTy ← inferArgTyFromList ctx opId args
    let f ← requireFloatFmt opId srcTy
    let nExpr ← requireBitsWidth opId dstTy
    return some (← emitSingleOp ctx opId [mkFloatTy f] (mkBitsTy nExpr)
      (mkApp2 (mkOpCodeConst name) (fmtConst f) nExpr) args outName k)
  if name == "uitofp" || name == "sitofp" then
    checkArity opId name args.size 1
    let some dstTy := resTy?
      | failAt opId s!"tqbe: `{name}` requires explicit destination type"
    let srcTy ← inferArgTyFromList ctx opId args
    let nExpr ← requireBitsWidth opId srcTy
    let g ← requireFloatFmt opId dstTy
    return some (← emitSingleOp ctx opId [mkBitsTy nExpr] (mkFloatTy g)
      (mkApp2 (mkOpCodeConst name) nExpr (fmtConst g)) args outName k)
  if name == "fcvt" then
    checkArity opId name args.size 1
    let some dstTy := resTy?
      | failAt opId "tqbe: `fcvt` requires explicit destination type"
    let srcTy ← inferArgTyFromList ctx opId args
    let f ← requireFloatFmt opId srcTy
    let g ← requireFloatFmt opId dstTy
    return some (← emitSingleOp ctx opId [mkFloatTy f] (mkFloatTy g)
      (mkApp2 (mkOpCodeConst "fcvt") (fmtConst f) (fmtConst g)) args outName k)
  if name == "bitcast" then
    checkArity opId name args.size 1
    let some dstTy := resTy?
      | failAt opId "tqbe: `bitcast` requires explicit destination type (e.g. `=u128 bitcast`)"
    let srcTy ← inferArgTyFromList ctx opId args
    let h ← mkBitcastEq opId srcTy dstTy
    return some (← emitSingleOp ctx opId [srcTy] dstTy
      (mkApp3 (mkOpCodeConst "bitcast") srcTy dstTy h) args outName k)
  return none

public def elabAssignOp (ctx : Ctx) (lhs : List (Name × Option Lean.Expr))
    (opResTy? : Option Lean.Expr) (opId : Ident) (args : Array (TSyntax `tqbe_arg))
    (k : Ctx → TermElabM Lean.Expr) : TermElabM Lean.Expr := do
  let name := opId.getId.toString
  if let some e ← elabAssignMulti ctx lhs opResTy? opId.raw name args k then
    return e
  checkResArity opId.raw name lhs.length 1
  let outName := lhs[0]!.1
  let resTy? ← resolveSingleResTy opId.raw opResTy? lhs
  let inferTy (a : Array (TSyntax `tqbe_arg)) : TermElabM Lean.Expr :=
    match resTy? with | some t => pure t | none => inferArgTyFromList ctx opId.raw a
  if name == "fst" || name == "snd" then
    checkArity opId.raw name args.size 1
    let some pTy ← peekArgTyGo ctx 4096 args[0]!.raw
      | failAt opId.raw s!"tqbe: could not infer pair type for `{name}`"
    let .pair _ _ aTy bTy ← toTyShape pTy
      | failAtExpr opId.raw s!"tqbe: `{name}` operand has non-pair type" pTy
    let expectedOut := if name == "fst" then aTy else bTy
    if let some rt := resTy? then checkTyEq opId.raw expectedOut rt
    let op ← mkOpApp ctx [mkPairTy aTy bTy] [aTy, bTy]
      (mkApp2 (mkOpCodeConst "unpair") aTy bTy) args opId.raw
    let binds := if name == "fst" then [(outName, aTy), (`_, bTy)] else [(`_, aTy), (outName, bTy)]
    return ← wrapLet ctx [aTy, bTy] op binds k
  if name == "mkpair" then
    checkArity opId.raw name args.size 2
    let (aTy, bTy, resTy) ← match resTy? with
      | some rt =>
        match ← toTyShape rt with
        | .pair _ _ aE bE => pure (aE, bE, rt)
        | _ => failAtExpr opId.raw "tqbe: `mkpair` expected pair result type, got" rt
      | none =>
        let aE ← inferArgTyFromList ctx opId.raw #[args[0]!]
        let bE ← inferArgTyFromList ctx opId.raw #[args[1]!]
        pure (aE, bE, mkPairTy aE bE)
    let op ← mkOpApp ctx [aTy, bTy] [mkPairTy aTy bTy]
      (mkApp2 (mkOpCodeConst "mkpair") aTy bTy) args opId.raw
    return ← wrapLet ctx [mkPairTy aTy bTy] op [(outName, resTy)] k
  if isUnaryOpName name then
    checkArity opId.raw name args.size 1
    let t ← inferTy args
    return ← emitSingleOp ctx opId.raw [t] t (mkApp (mkOpCodeConst name) t) args outName k
  if isUnaryBitsOpName name then
    checkArity opId.raw name args.size 1
    let nExpr ← requireBitsWidth opId.raw (← inferTy args)
    let bTy := mkBitsTy nExpr
    return ← emitSingleOp ctx opId.raw [bTy] bTy (mkApp (mkOpCodeConst name) nExpr) args outName k
  if let some ctor := lookupBinOp? name then
    checkArity opId.raw name args.size 2
    let t ← inferTy args
    return ← emitSingleOp ctx opId.raw [t, t] t (mkApp (mkOpCodeConst ctor) t) args outName k
  if let some ctor := lookupDivOp? name then
    checkArity opId.raw name args.size 2
    let nExpr ← requireBitsWidth opId.raw (← inferTy args)
    let bTy := mkBitsTy nExpr
    return ← emitSingleOp ctx opId.raw [bTy, bTy] bTy
      (mkApp (mkOpCodeConst ctor) nExpr) args outName k
  if name == "fshl" || name == "fshr" then
    checkArity opId.raw name args.size 3
    let nExpr ← requireBitsWidth opId.raw (← inferTy args)
    let bTy := mkBitsTy nExpr
    return ← emitSingleOp ctx opId.raw [bTy, bTy, bTy] bTy
      (mkApp (mkOpCodeConst name) nExpr) args outName k
  if name == "ffma" then
    checkArity opId.raw name args.size 3
    let t ← inferTy args
    return ← emitSingleOp ctx opId.raw [t, t, t] t
      (mkApp (mkOpCodeConst "ffma") t) args outName k
  if name == "ternlog" then
    checkArity opId.raw name args.size 4
    let t ← inferTy #[args[0]!, args[1]!, args[2]!]
    let imm8 ← elabImm8 args[3]!
    return ← emitSingleOp ctx opId.raw [t, t, t] t
      (mkApp2 (mkOpCodeConst "ternlog") t imm8)
      #[args[0]!, args[1]!, args[2]!] outName k
  if name == "shufd" then
    checkArity opId.raw name args.size 2
    let t ← inferTy #[args[0]!]
    let imm8 ← elabImm8 args[1]!
    return ← emitSingleOp ctx opId.raw [t] t
      (mkApp2 (mkOpCodeConst "shufd") t imm8) #[args[0]!] outName k
  if name == "alignr" || name == "blendw" then
    checkArity opId.raw name args.size 3
    let t ← inferTy #[args[0]!, args[1]!]
    let imm8 ← elabImm8 args[2]!
    return ← emitSingleOp ctx opId.raw [t, t] t
      (mkApp2 (mkOpCodeConst name) t imm8) #[args[0]!, args[1]!] outName k
  if name == "sha256rnds2" then
    checkArity opId.raw name args.size 3
    let v4 := mkQbeTConst "v4i32"
    if let some rt := resTy? then checkTyEq opId.raw v4 rt
    return ← emitSingleOp ctx opId.raw [v4, v4, v4] v4
      (mkOpCodeConst "sha256rnds2") args outName k
  if name == "sha256msg1" || name == "sha256msg2" then
    checkArity opId.raw name args.size 2
    let v4 := mkQbeTConst "v4i32"
    if let some rt := resTy? then checkTyEq opId.raw v4 rt
    return ← emitSingleOp ctx opId.raw [v4, v4] v4 (mkOpCodeConst name) args outName k
  if name == "select" then
    checkArity opId.raw name args.size 3
    let t ← inferTy #[args[1]!, args[2]!]
    return ← emitSingleOp ctx opId.raw [boolTyExpr, t, t] t
      (mkApp (mkOpCodeConst "select") t) args outName k
  if name == "blend" then
    checkArity opId.raw name args.size 3
    let t ← inferTy #[args[1]!, args[2]!]
    let mExpr := mkApp (mkTyC "mask") t
    let code := mkApp3 (mkOpCodeConst "blend") t mExpr (mkMaskEqRefl mExpr)
    return ← emitSingleOp ctx opId.raw [mExpr, t, t] t code args outName k
  if isCmpOpName name then
    checkArity opId.raw name args.size 2
    let t ← inferArgTyFromList ctx opId.raw args
    return ← elabMaskCmp ctx opId.raw args resTy? outName k false name t
  if let some (cmpCtor, t) := parseQbeCmp? name then
    checkArity opId.raw name args.size 2
    return ← elabMaskCmp ctx opId.raw args resTy? outName k false cmpCtor t
  if let some (fcmpCtor, tOpt) := parseFCmp? name then
    checkArity opId.raw name args.size 2
    let t ← match tOpt with | some ft => pure ft | none => inferArgTyFromList ctx opId.raw args
    return ← elabMaskCmp ctx opId.raw args resTy? outName k true fcmpCtor t
  if let some e ← elabAssignConv ctx opId.raw name resTy? args outName k then
    return e
  failAt opId.raw s!"tqbe: unknown operation `{name}`"

end

end LeanQbe.T.Notation
