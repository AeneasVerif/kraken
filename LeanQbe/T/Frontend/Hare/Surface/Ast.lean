/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Types
public import LeanQbe.T.Frontend.Hare.Ops
public import Std.Data.HashMap.Basic

/-!
# Official-Spec-Faithful Hare Surface AST, Type Algebra & Pure Analysis (`Hare.Surface.Ast`)

Surface AST corresponding to the upstream Hare specification (`harelang.org/specification.html`
Appendix A) plus pure, `MetaM`-free type resolution (§6.6), flexible integer range checking
(§6.11), result type reduction (§6.10), compile-time constant evaluation (§6.9), and mutated-var
/ early-yield analysis used by `Hare.Surface.Elab`.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

namespace LeanQbe.T.Frontend.Hare.Surface

public section

open LeanQbe.T.Frontend.Hare (IntTy HareTy evalIntCast)

/-- Canonical `HareTy` encoding of Hare's built-in `nomem` error type (`!void` nominal alias). -/
def nomemTy : HareTy := .alias "nomem" (.err .void)

/-- Human-readable formatting of `HareTy` for diagnostics. -/
partial def hareTyDesc : HareTy → String
  | .int it => it.tagName
  | .bool => "bool" | .rune => "rune" | .void => "void"
  | .done => "done" | .never => "never" | .null => "null"
  | .ptr t => "*" ++ hareTyDesc t
  | .nullablePtr t => "nullable *" ++ hareTyDesc t
  | .slice t => "[]" ++ hareTyDesc t
  | .err t => "!" ++ hareTyDesc t
  | .alias nm _ => nm
  | .tuple ts => "(" ++ String.intercalate ", " (ts.map hareTyDesc) ++ ")"
  | .struct nm pk _ => if nm.isEmpty then (if pk then "struct @packed" else "struct") else nm
  | .tagged ms => "(" ++ String.intercalate " | " (ms.map hareTyDesc) ++ ")"

/-- 1-based source position for lexer, parser, and elaborator diagnostics. -/
structure Pos where
  line : Nat := 1
  col : Nat := 1
  deriving DecidableEq, Repr, Inhabited

/-- Surface type expression (Appendix A `type`). -/
inductive SType where
  | int (it : IntTy)
  | bool
  | rune
  | void
  | done
  | never
  | null
  | nomem
  | const_ (inner : SType)
  | ptr (elem : SType)
  | nullablePtr (elem : SType)
  | slice (elem : SType)
  | err (payload : SType)
  | tuple (elems : List SType)
  | struct_ (packed : Bool) (fields : List (String × SType))
  | tagged (members : List SType)
  | named (name : String)
  deriving Inhabited

/-- Whether a surface type carries an outer `const` qualifier. -/
def SType.isConst : SType → Bool
  | .const_ _ => true
  | _ => false

/-- Surface unary operators (§6.7.35). -/
inductive UnOpKind where
  | neg | bitNot | boolNot | deref
  deriving DecidableEq, Inhabited

/-- Surface binary operators (§6.7.37–42). -/
inductive BinOpKind where
  | add | sub | mul | div | rem
  | shl | shr
  | bitAnd | bitOr | bitXor
  | eq | ne | lt | le | gt | ge
  | logAnd | logOr | logXor
  deriving DecidableEq, Inhabited

/-- Whether a binary operator is a comparison (`==`, `!=`, `<`, `<=`, `>`, `>=`). -/
def BinOpKind.isCmp : BinOpKind → Bool
  | .eq | .ne | .lt | .le | .gt | .ge => true
  | _ => false

/-- Surface assignment operators (§6.7.47). -/
inductive AssignOpKind where
  | assign
  | addEq | subEq | mulEq | divEq | remEq
  | shlEq | shrEq
  | andEq | orEq | xorEq
  | logAndEq | logOrEq | logXorEq
  deriving DecidableEq, Inhabited

/-- Map a compound assignment operator (`op=`) to its underlying binary operator. -/
def AssignOpKind.toBinOp? : AssignOpKind → Option BinOpKind
  | .assign => none
  | .addEq => some .add
  | .subEq => some .sub
  | .mulEq => some .mul
  | .divEq => some .div
  | .remEq => some .rem
  | .shlEq => some .shl
  | .shrEq => some .shr
  | .andEq => some .bitAnd
  | .orEq => some .bitOr
  | .xorEq => some .bitXor
  | .logAndEq => some .logAnd
  | .logOrEq => some .logOr
  | .logXorEq => some .logXor

/-- Binding pattern in `let`/`const` and `for` iterable bindings (§6.7.48). -/
inductive BindingPat where
  | var (name : String)
  | discard
  | tuple (names : List (Option String))
  deriving DecidableEq, Inhabited

/-- Match arm pattern (§6.7.46). -/
inductive SMatchPat where
  | typed (bindName? : Option String) (ty : SType)
  | default
  deriving Inhabited

/-- Single binding (`isConst`, pattern, optional type, initializer), parameterized by `E`. -/
structure SBindingOf (E : Type) where
  isConst : Bool
  pat : BindingPat
  ty? : Option SType
  init : E
  deriving Inhabited

/-- Assignment target (§6.7.47), parameterized by expression type `E` to avoid 7-way `mutual`. -/
inductive SAssignTargetOf (E : Type) where
  | var (name : String)
  | discard
  | deref (ptr : E)
  | index (slice : E) (idx : E)
  | field (base : SAssignTargetOf E) (fieldName : String)
  | tupleIdx (base : SAssignTargetOf E) (idx : Nat)
  deriving Inhabited

/-- `for` loop predicate (§6.7.44), parameterized by expression type `E`. -/
inductive SForPredOf (E : Type) where
  | cond (c : E)
  | initCond (init : List (SBindingOf E)) (c : E)
  | condStep (c : E) (step : E)
  | full (init : List (SBindingOf E)) (c : E) (step : E)
  | eachVal (isConst : Bool) (pat : BindingPat) (ty? : Option SType) (slice : E)
  | eachIter (isConst : Bool) (pat : BindingPat) (ty? : Option SType) (iter : E)
  deriving Inhabited

/-- Item inside a Hare `expression-list` (§6.7.50), parameterized by expression type `E`. -/
inductive SStmtOf (E : Type) where
  | expr (e : E)
  | binding (bs : List (SBindingOf E))
  | defBind (name : String) (ty? : Option SType) (val : E)
  | deferStmt (e : E)
  deriving Inhabited

/-- `switch` case arm, parameterized by `E`. -/
structure SSwitchCaseOf (E : Type) where
  pats : List E
  body : List (SStmtOf E)
  deriving Inhabited

/-- `match` case arm, parameterized by `E`. -/
structure SMatchCaseOf (E : Type) where
  pat : SMatchPat
  body : List (SStmtOf E)
  deriving Inhabited

/-- Hare surface expression (Appendix A §6.7). -/
inductive SExpr where
  | var (name : String)
  | intLit (val : Int) (suffix : Option IntTy)
  | boolLit (b : Bool)
  | runeLit (code : UInt32)
  | voidLit
  | doneLit
  | nullLit
  | nomemLit
  | tupleLit (elems : List SExpr)
  | structLit (typeName? : Option String) (fields : List (String × SExpr)) (fillDefault : Bool)
  | unop (op : UnOpKind) (e : SExpr)
  | binop (op : BinOpKind) (l r : SExpr)
  | cast (e : SExpr) (ty : SType)
  | assertTy (e : SExpr) (ty : SType)
  | isTy (e : SExpr) (ty : SType)
  | tryProp (e : SExpr)
  | tryAssert (e : SExpr)
  | call (fnName : String) (args : List SExpr)
  | field (e : SExpr) (name : String)
  | tupleProj (e : SExpr) (idx : Nat)
  | index (e : SExpr) (idx : SExpr)
  | subslice (e : SExpr) (lo? hi? : Option SExpr)
  | lenExpr (e : SExpr)
  | sizeExpr (ty : SType)
  | alignExpr (ty : SType)
  | assertExpr (cond : SExpr)
  | abortExpr
  | ifExpr (cond : SExpr) (thn : SExpr) (els? : Option SExpr)
  | ifLet (isConst : Bool) (name : String) (ty : SType) (scrut : SExpr)
      (thn : SExpr) (els? : Option SExpr)
  | block (label? : Option String) (items : List (SStmtOf SExpr))
  | forLoop (label? : Option String) (pred : SForPredOf SExpr) (body : SExpr) (els? : Option SExpr)
  | switchExpr (label? : Option String) (scrut : SExpr)
      (cases : List (SSwitchCaseOf SExpr))
  | matchExpr (label? : Option String) (scrut : SExpr)
      (cases : List (SMatchCaseOf SExpr))
  | assign (target : SAssignTargetOf SExpr) (op : AssignOpKind) (rhs : SExpr)
  | ret (val? : Option SExpr)
  | yieldExpr (label? : Option String) (val? : Option SExpr)
  | breakExpr (label? : Option String) (val? : Option SExpr)
  | continueExpr (label? : Option String)

instance : Inhabited SExpr := ⟨.voidLit⟩

abbrev SBinding : Type := SBindingOf SExpr
@[match_pattern] abbrev SBinding.mk (isConst : Bool) (pat : BindingPat) (ty? : Option SType)
    (init : SExpr) : SBinding := SBindingOf.mk isConst pat ty? init

abbrev SAssignTarget : Type := SAssignTargetOf SExpr
abbrev SForPred : Type := SForPredOf SExpr
@[match_pattern] abbrev SForPred.full (init : List SBinding) (c : SExpr) (step : SExpr) :
    SForPred := SForPredOf.full init c step
abbrev SStmt : Type := SStmtOf SExpr

abbrev SSwitchCase : Type := SSwitchCaseOf SExpr
@[match_pattern] abbrev SSwitchCase.mk (pats : List SExpr) (body : List SStmt) : SSwitchCase :=
  SSwitchCaseOf.mk pats body

abbrev SMatchCase : Type := SMatchCaseOf SExpr
@[match_pattern] abbrev SMatchCase.mk (pat : SMatchPat) (body : List SStmt) : SMatchCase :=
  SMatchCaseOf.mk pat body

/-- Top-level Hare declaration (§6.12). -/
inductive SDecl where
  | typeAlias (exported : Bool) (name : String) (ty : SType)
  | enumDecl (exported : Bool) (name : String) (storage? : Option SType)
      (items : List (String × Option SExpr))
  | constDef (exported : Bool) (name : String) (ty? : Option SType) (val : SExpr)
  | fnDecl (exported : Bool) (name : String) (symName? : Option String)
      (params : List (Option String × SType)) (retTy : SType) (body : SExpr)
  deriving Inhabited

/-- Parsed Hare surface module (`sub-unit`, §6.13). -/
structure SModule where
  decls : List SDecl
  deriving Inhabited

/-! ## Pure Type Algebra, Constant Evaluation & Static Analysis -/

/-- Compile-time constant value (§6.9). -/
inductive ConstVal where
  | flexInt (v : Int)
  | typedInt (it : IntTy) (v : Int)
  | bool (b : Bool)
  | rune (c : UInt32)
  | unit
  deriving Inhabited

def dealiasTy : HareTy → HareTy
  | .alias _ u => dealiasTy u
  | t => t

def stripErrAlias : HareTy → HareTy
  | .alias _ u => stripErrAlias u
  | .err u => stripErrAlias u
  | t => t

partial def containsErrorTy : HareTy → Bool
  | .err _ => true
  | .alias _ u => containsErrorTy u
  | .tagged ms => ms.any containsErrorTy
  | _ => false

private partial def flattenTagged : List HareTy → List HareTy
  | [] => []
  | .tagged ms :: rest => flattenTagged ms ++ flattenTagged rest
  | .never :: rest => flattenTagged rest
  | t :: rest => t :: flattenTagged rest

private def dedupTypes (ts : List HareTy) : List HareTy :=
  ts.foldl (fun acc t => if acc.any (· == t) then acc else acc ++ [t]) []

private def normalizeTagged (ms : List HareTy) : Except String HareTy := do
  let flat := dedupTypes (flattenTagged ms)
  match flat with
  | [] => pure .never
  | [t] => pure t
  | ts =>
    if !HareTy.typeIdsDistinct ts then
      throw "tagged union has duplicate or colliding Type IDs"
    pure (.tagged ts)

/-- §6.10 Result type reduction algorithm. -/
def reduceTypes (ts : List HareTy) : Except String HareTy := do
  let flat := dedupTypes (flattenTagged ts)
  let noRedundPtr := flat.filter fun
    | .ptr u => !flat.any (· == .nullablePtr u)
    | _ => true
  let hasNull := noRedundPtr.any (· == .null)
  let nonNull := noRedundPtr.filter (· != .null)
  let reduced ←
    if hasNull then
      match nonNull with
      | [] => pure [.null]
      | [.ptr u] => pure [.nullablePtr u]
      | [.nullablePtr u] => pure [.nullablePtr u]
      | _ => throw "cannot reduce 'null' with non-pointer types"
    else pure nonNull
  match reduced with
  | [] => pure .never
  | [t] => pure t
  | ms => normalizeTagged ms

partial def resolveType (tyMap : Std.HashMap String HareTy) : SType → Except String HareTy
  | .int it => pure (.int it)
  | .bool => pure .bool
  | .rune => pure .rune
  | .void => pure .void
  | .done => pure .done
  | .never => pure .never
  | .null => pure .null
  | .nomem => pure nomemTy
  | .const_ inner => resolveType tyMap inner
  | .ptr e => return .ptr (← resolveType tyMap e)
  | .nullablePtr e => return .nullablePtr (← resolveType tyMap e)
  | .slice e => return .slice (← resolveType tyMap e)
  | .err p => return .err (← resolveType tyMap p)
  | .tuple ts => return .tuple (← ts.mapM (resolveType tyMap))
  | .struct_ pk fs => do
    let rfs ← fs.mapM fun (nm, ft) => return (nm, ← resolveType tyMap ft)
    pure (.struct "" pk rfs)
  | .tagged ms => do
    let rms ← ms.mapM (resolveType tyMap)
    normalizeTagged rms
  | .named nm =>
    match tyMap[nm]? with
    | some t => pure t
    | none => throw s!"unknown Hare type '{nm}'"

private def resolveNamedAlias (tyMap : Std.HashMap String HareTy) (nm : String) :
    SType → Except String HareTy
  | .struct_ pk fs => do
    let rfs ← fs.mapM fun (fnm, ft) => return (fnm, ← resolveType tyMap ft)
    pure (.struct nm pk rfs)
  | st => do
    let u ← resolveType tyMap st
    pure (.alias nm u)

/-- §6.11.8 Flexible integer representability check (including unsigned negative bit-cast). -/
def checkFlexIntFit (it : IntTy) (v : Int) : Except String (BitVec it.width) := do
  if it.isSigned then
    let lo : Int := -(2 ^ (it.width - 1) : Int)
    let hi : Int := (2 ^ (it.width - 1) : Int) - 1
    if lo ≤ v && v ≤ hi then pure (BitVec.ofInt it.width v)
    else throw s!"integer literal {v} out of range for signed type '{it.tagName}'"
  else if 0 ≤ v then
    let hi : Int := (2 ^ it.width : Int) - 1
    if v ≤ hi then pure (BitVec.ofNat it.width v.toNat)
    else throw s!"integer literal {v} out of range for unsigned type '{it.tagName}'"
  else
    let sMin : Int := -(2 ^ (it.width - 1) : Int)
    if sMin ≤ v then pure (BitVec.ofInt it.width v)
    else throw s!"negative integer literal {v} out of range for '{it.tagName}'"

def truncIntBits (it : IntTy) (v : Int) : BitVec it.width :=
  BitVec.ofInt it.width v

partial def evalConstExpr (tyMap : Std.HashMap String HareTy)
    (consts : Std.HashMap String (Option HareTy × ConstVal)) : SExpr → Except String ConstVal
  | .intLit v none => pure (.flexInt v)
  | .intLit v (some it) => pure (.typedInt it v)
  | .boolLit b => pure (.bool b)
  | .runeLit c => pure (.rune c)
  | .voidLit | .doneLit | .nullLit | .nomemLit => pure .unit
  | .var nm =>
    match consts[nm]? with
    | some (_, cv) => pure cv
    | none => throw s!"unknown compile-time constant '{nm}'"
  | .sizeExpr st => do
    let t ← resolveType tyMap st
    pure (.typedInt .size (Int.ofNat t.byteSize))
  | .alignExpr st => do
    let t ← resolveType tyMap st
    pure (.typedInt .size (Int.ofNat t.align))
  | .unop .neg e => do
    match ← evalConstExpr tyMap consts e with
    | .flexInt v => pure (.flexInt (-v))
    | .typedInt it v => pure (.typedInt it (-v))
    | _ => throw "unary '-' requires integer constant"
  | .unop .bitNot e => do
    match ← evalConstExpr tyMap consts e with
    | .flexInt v => pure (.flexInt (-(v + 1)))
    | .typedInt it v => pure (.typedInt it (Int.ofNat (~~~(truncIntBits it v)).toNat))
    | _ => throw "unary '~' requires integer constant"
  | .unop .boolNot e => do
    match ← evalConstExpr tyMap consts e with
    | .bool b => pure (.bool (!b))
    | _ => throw "unary '!' requires bool constant"
  | .cast e st => do
    let t ← resolveType tyMap st
    let cv ← evalConstExpr tyMap consts e
    match dealiasTy t, cv with
    | .int it, .flexInt v => pure (.typedInt it v)
    | .int it, .typedInt src v =>
      let bv := evalIntCast src it (truncIntBits src v)
      pure (.typedInt it (if it.isSigned then bv.toInt else Int.ofNat bv.toNat))
    | .int it, .rune c => pure (.typedInt it (Int.ofNat c.toNat))
    | .rune, .flexInt v | .rune, .typedInt _ v => pure (.rune (UInt32.ofNat (v.toNat % 2^32)))
    | _, _ => pure cv
  | .binop op l r => do
    let lv ← evalConstExpr tyMap consts l
    let rv ← evalConstExpr tyMap consts r
    let toInt : ConstVal → Except String Int
      | .flexInt v | .typedInt _ v => pure v
      | _ => throw "expected integer constant operand"
    match op with
    | .add => return .flexInt ((← toInt lv) + (← toInt rv))
    | .sub => return .flexInt ((← toInt lv) - (← toInt rv))
    | .mul => return .flexInt ((← toInt lv) * (← toInt rv))
    | .div =>
      let b ← toInt rv
      if b == 0 then throw "division by zero in constant expression"
      return .flexInt ((← toInt lv) / b)
    | .rem =>
      let b ← toInt rv
      if b == 0 then throw "remainder by zero in constant expression"
      return .flexInt ((← toInt lv) % b)
    | .shl => return .flexInt ((← toInt lv) * (2 ^ (← toInt rv).toNat))
    | .shr => return .flexInt ((← toInt lv) / (2 ^ (← toInt rv).toNat))
    | .bitOr => return .flexInt (Int.ofNat ((← toInt lv).toNat ||| (← toInt rv).toNat))
    | .bitAnd => return .flexInt (Int.ofNat ((← toInt lv).toNat &&& (← toInt rv).toNat))
    | .bitXor => return .flexInt (Int.ofNat ((← toInt lv).toNat ^^^ (← toInt rv).toNat))
    | _ => throw "unsupported binary operator in constant expression"
  | _ => throw "expression is not compile-time constant"

private partial def targetRootVar? : SAssignTarget → Option String
  | .var nm => some nm
  | .field b _ => targetRootVar? b
  | .tupleIdx b _ => targetRootVar? b
  | _ => none

def addUniq (acc : List String) (nm : String) : List String :=
  if acc.contains nm then acc else acc ++ [nm]

def addUniqAll (acc xs : List String) : List String :=
  xs.foldl addUniq acc

def patBoundNames : BindingPat → List String
  | .var nm => [nm]
  | .discard => []
  | .tuple ns => ns.filterMap id

mutual
  partial def collectAssignedExpr (bound : List String) : SExpr → List String
    | .assign tgt _ rhs =>
      let fromTgt := match targetRootVar? tgt with
        | some nm => if bound.contains nm then [] else [nm]
        | none => collectAssignedTarget bound tgt
      addUniqAll fromTgt (collectAssignedExpr bound rhs)
    | .unop _ e | .cast e _ | .assertTy e _ | .isTy e _ | .tryProp e | .tryAssert e
    | .field e _ | .tupleProj e _ | .lenExpr e | .assertExpr e =>
      collectAssignedExpr bound e
    | .binop _ l r | .index l r =>
      addUniqAll (collectAssignedExpr bound l) (collectAssignedExpr bound r)
    | .subslice e lo? hi? =>
      let a := collectAssignedExpr bound e
      let b := match lo? with | some x => collectAssignedExpr bound x | none => []
      let c := match hi? with | some x => collectAssignedExpr bound x | none => []
      addUniqAll (addUniqAll a b) c
    | .tupleLit es | .call _ es =>
      es.foldl (fun acc e => addUniqAll acc (collectAssignedExpr bound e)) []
    | .structLit _ fs _ =>
      fs.foldl (fun acc (_, e) => addUniqAll acc (collectAssignedExpr bound e)) []
    | .ifExpr c t el? =>
      let a := addUniqAll (collectAssignedExpr bound c) (collectAssignedExpr bound t)
      match el? with | some e => addUniqAll a (collectAssignedExpr bound e) | none => a
    | .ifLet _ nm _ sc t el? =>
      let a := addUniqAll (collectAssignedExpr bound sc) (collectAssignedExpr (nm :: bound) t)
      match el? with | some e => addUniqAll a (collectAssignedExpr bound e) | none => a
    | .block _ stmts => collectAssignedStmts bound stmts
    | .forLoop _ pred body els? =>
      let (pVars, innerBound) := collectAssignedForPred bound pred
      let bVars := collectAssignedExpr innerBound body
      let eVars := match els? with | some e => collectAssignedExpr innerBound e | none => []
      addUniqAll (addUniqAll pVars bVars) eVars
    | .switchExpr _ sc cs =>
      cs.foldl (fun acc (.mk _ b) => addUniqAll acc (collectAssignedStmts bound b))
        (collectAssignedExpr bound sc)
    | .matchExpr _ sc cs =>
      cs.foldl (fun acc (.mk pat b) =>
        let bnd := match pat with | .typed (some nm) _ => nm :: bound | _ => bound
        addUniqAll acc (collectAssignedStmts bnd b)) (collectAssignedExpr bound sc)
    | .ret v? | .yieldExpr _ v? | .breakExpr _ v? =>
      match v? with | some e => collectAssignedExpr bound e | none => []
    | _ => []

  partial def collectAssignedTarget (bound : List String) : SAssignTarget → List String
    | .deref p => collectAssignedExpr bound p
    | .index s i => addUniqAll (collectAssignedExpr bound s) (collectAssignedExpr bound i)
    | .field b _ | .tupleIdx b _ => collectAssignedTarget bound b
    | _ => []

  partial def collectAssignedForPred (bound : List String) :
      SForPred → List String × List String
    | .cond c => (collectAssignedExpr bound c, bound)
    | .condStep c s =>
      (addUniqAll (collectAssignedExpr bound c) (collectAssignedExpr bound s), bound)
    | .initCond bs c =>
      let (vs, bnd) := collectAssignedBindings bound bs
      (addUniqAll vs (collectAssignedExpr bnd c), bnd)
    | .full bs c s =>
      let (vs, bnd) := collectAssignedBindings bound bs
      (addUniqAll (addUniqAll vs (collectAssignedExpr bnd c)) (collectAssignedExpr bnd s), bnd)
    | .eachVal _ pat _ s => (collectAssignedExpr bound s, patBoundNames pat ++ bound)
    | .eachIter _ pat _ it => (collectAssignedExpr bound it, patBoundNames pat ++ bound)

  partial def collectAssignedBindings (bound : List String) :
      List SBinding → List String × List String
    | [] => ([], bound)
    | .mk _ pat _ init :: rest =>
      let v1 := collectAssignedExpr bound init
      let bnd1 := patBoundNames pat ++ bound
      let (v2, bnd2) := collectAssignedBindings bnd1 rest
      (addUniqAll v1 v2, bnd2)

  partial def collectAssignedStmts (bound : List String) : List SStmt → List String
    | [] => []
    | .expr e :: rest =>
      addUniqAll (collectAssignedExpr bound e) (collectAssignedStmts bound rest)
    | .binding bs :: rest =>
      let (v1, bnd1) := collectAssignedBindings bound bs
      addUniqAll v1 (collectAssignedStmts bnd1 rest)
    | .defBind _ _ _ :: rest => collectAssignedStmts bound rest
    | .deferStmt _ :: rest => collectAssignedStmts bound rest
end

mutual
  /-- Detect whether an expression contains a `yield` targeting the enclosing block (`lbl?`),
  respecting nested yield-scopes (`block`, `switch`, `match`). -/
  partial def hasTargetYieldExpr (lbl? : Option String) (inInnerBlock : Bool) : SExpr → Bool
    | .yieldExpr yl? _ =>
      match yl? with
      | none => !inInnerBlock
      | some l => lbl? == some l
    | .block subLbl? stmts =>
      if subLbl?.isSome && subLbl? == lbl? then false else hasTargetYieldStmts lbl? true stmts
    | .switchExpr subLbl? sc cs =>
      hasTargetYieldExpr lbl? inInnerBlock sc ||
        (if subLbl?.isSome && subLbl? == lbl? then false
         else cs.any fun (.mk _ b) => hasTargetYieldStmts lbl? true b)
    | .matchExpr subLbl? sc cs =>
      hasTargetYieldExpr lbl? inInnerBlock sc ||
        (if subLbl?.isSome && subLbl? == lbl? then false
         else cs.any fun (.mk _ b) => hasTargetYieldStmts lbl? true b)
    | .ifExpr c t el? =>
      hasTargetYieldExpr lbl? inInnerBlock c || hasTargetYieldExpr lbl? inInnerBlock t ||
        (el?.map (hasTargetYieldExpr lbl? inInnerBlock) |>.getD false)
    | .ifLet _ _ _ sc t el? =>
      hasTargetYieldExpr lbl? inInnerBlock sc || hasTargetYieldExpr lbl? inInnerBlock t ||
        (el?.map (hasTargetYieldExpr lbl? inInnerBlock) |>.getD false)
    | .forLoop _ _ body els? =>
      hasTargetYieldExpr lbl? inInnerBlock body ||
        (els?.map (hasTargetYieldExpr lbl? inInnerBlock) |>.getD false)
    | .unop _ e | .cast e _ | .assertTy e _ | .isTy e _ | .tryProp e | .tryAssert e
    | .field e _ | .tupleProj e _ | .lenExpr e | .assertExpr e =>
      hasTargetYieldExpr lbl? inInnerBlock e
    | .binop _ l r | .index l r =>
      hasTargetYieldExpr lbl? inInnerBlock l || hasTargetYieldExpr lbl? inInnerBlock r
    | .assign _ _ rhs => hasTargetYieldExpr lbl? inInnerBlock rhs
    | .tupleLit es | .call _ es => es.any (hasTargetYieldExpr lbl? inInnerBlock)
    | .structLit _ fs _ => fs.any fun (_, e) => hasTargetYieldExpr lbl? inInnerBlock e
    | .ret v? | .breakExpr _ v? => v?.map (hasTargetYieldExpr lbl? inInnerBlock) |>.getD false
    | _ => false

  partial def hasTargetYieldStmts (lbl? : Option String) (inInnerBlock : Bool) : List SStmt → Bool
    | [] => false
    | .expr e :: rest =>
      hasTargetYieldExpr lbl? inInnerBlock e || hasTargetYieldStmts lbl? inInnerBlock rest
    | .binding bs :: rest =>
      bs.any (fun (.mk _ _ _ i) => hasTargetYieldExpr lbl? inInnerBlock i) ||
        hasTargetYieldStmts lbl? inInnerBlock rest
    | .defBind _ _ _ :: rest | .deferStmt _ :: rest =>
      hasTargetYieldStmts lbl? inInnerBlock rest
end

partial def needsExplicitBlock (lbl? : Option String) (stmts : List SStmt) : Bool :=
  let rec go : List SStmt → Bool
    | [] => false
    | [.expr (.yieldExpr yl? v?)] =>
      match yl? with
      | none => v?.map (hasTargetYieldExpr lbl? false) |>.getD false
      | some l =>
        if lbl? == some l then v?.map (hasTargetYieldExpr lbl? false) |>.getD false
        else true
    | s :: rest =>
      hasTargetYieldStmts lbl? false [s] || go rest
  lbl?.isSome && hasTargetYieldStmts lbl? false stmts || go stmts

mutual
  /-- Detect whether an expression contains a `continue` targeting the enclosing loop (`lbl?`). -/
  partial def hasTargetContExpr (lbl? : Option String) (inInnerLoop : Bool) : SExpr → Bool
    | .continueExpr cl? =>
      match cl? with | none => !inInnerLoop | some l => lbl? == some l
    | .forLoop subLbl? _ body els? =>
      let sh := subLbl?.isSome && subLbl? == lbl?
      (!sh && hasTargetContExpr lbl? true body) ||
        (els?.map (hasTargetContExpr lbl? inInnerLoop) |>.getD false)
    | .block _ stmts => hasTargetContStmts lbl? inInnerLoop stmts
    | .switchExpr _ sc cs =>
      hasTargetContExpr lbl? inInnerLoop sc ||
        cs.any fun (.mk _ b) => hasTargetContStmts lbl? inInnerLoop b
    | .matchExpr _ sc cs =>
      hasTargetContExpr lbl? inInnerLoop sc ||
        cs.any fun (.mk _ b) => hasTargetContStmts lbl? inInnerLoop b
    | .ifExpr c t el? =>
      hasTargetContExpr lbl? inInnerLoop c || hasTargetContExpr lbl? inInnerLoop t ||
        (el?.map (hasTargetContExpr lbl? inInnerLoop) |>.getD false)
    | .ifLet _ _ _ sc t el? =>
      hasTargetContExpr lbl? inInnerLoop sc || hasTargetContExpr lbl? inInnerLoop t ||
        (el?.map (hasTargetContExpr lbl? inInnerLoop) |>.getD false)
    | .unop _ e | .cast e _ | .assertTy e _ | .isTy e _ | .tryProp e | .tryAssert e
    | .field e _ | .tupleProj e _ | .lenExpr e | .assertExpr e =>
      hasTargetContExpr lbl? inInnerLoop e
    | .binop _ l r | .index l r =>
      hasTargetContExpr lbl? inInnerLoop l || hasTargetContExpr lbl? inInnerLoop r
    | .assign _ _ rhs => hasTargetContExpr lbl? inInnerLoop rhs
    | .tupleLit es | .call _ es => es.any (hasTargetContExpr lbl? inInnerLoop)
    | .structLit _ fs _ => fs.any fun (_, e) => hasTargetContExpr lbl? inInnerLoop e
    | .ret v? | .yieldExpr _ v? | .breakExpr _ v? =>
      v?.map (hasTargetContExpr lbl? inInnerLoop) |>.getD false
    | _ => false

  partial def hasTargetContStmts (lbl? : Option String) (inInnerLoop : Bool) : List SStmt → Bool
    | [] => false
    | .expr e :: rest =>
      hasTargetContExpr lbl? inInnerLoop e || hasTargetContStmts lbl? inInnerLoop rest
    | .binding bs :: rest =>
      bs.any (fun (.mk _ _ _ i) => hasTargetContExpr lbl? inInnerLoop i) ||
        hasTargetContStmts lbl? inInnerLoop rest
    | .defBind _ _ _ :: rest | .deferStmt _ :: rest =>
      hasTargetContStmts lbl? inInnerLoop rest
end

def findMemberIdx (t : HareTy) (ts : List HareTy) : Option Nat := ts.findIdx? (· == t)

def flexHintIntTy (hint? : Option HareTy) : IntTy :=
  match hint? with
  | some t =>
    match stripErrAlias t with
    | .int it => it
    | .tagged ms =>
      match ms.filterMap (fun m => match stripErrAlias m with | .int it => some it | _ => none) with
      | [it] => it | _ => .int
    | _ => .int
  | none => .int

partial def collectBreakValExprs (lbl? : Option String) (inInner : Bool) :
    SExpr → List (Option SExpr)
  | .breakExpr bl? v? =>
    if (bl?.isNone && !inInner) || (bl?.isSome && bl? == lbl?) then [v?] else []
  | .forLoop sub? _ b el? =>
    let sh := sub?.isSome && sub? == lbl?
    (if sh then [] else collectBreakValExprs lbl? true b) ++
      (el?.map (collectBreakValExprs lbl? inInner) |>.getD [])
  | .block _ ss => ss.flatMap (collectBreakValStmt lbl? inInner)
  | .ifExpr _ t el? =>
    collectBreakValExprs lbl? inInner t ++ (el?.map (collectBreakValExprs lbl? inInner) |>.getD [])
  | .ifLet _ _ _ _ t el? =>
    collectBreakValExprs lbl? inInner t ++ (el?.map (collectBreakValExprs lbl? inInner) |>.getD [])
  | .switchExpr _ _ cs => cs.flatMap fun (.mk _ b) => b.flatMap (collectBreakValStmt lbl? inInner)
  | .matchExpr _ _ cs => cs.flatMap fun (.mk _ b) => b.flatMap (collectBreakValStmt lbl? inInner)
  | _ => []
where
  collectBreakValStmt (lbl? : Option String) (inInner : Bool) : SStmt → List (Option SExpr)
    | .expr e => collectBreakValExprs lbl? inInner e
    | _ => []

/-- Resolved Hare function declaration with concrete `HareTy` parameter and return types. -/
structure ResolvedFn where
  exported : Bool
  name : String
  emitName : String
  params : List (Option String × HareTy × Bool)
  retTy : HareTy
  body : SExpr

/-- Pure resolution of top-level `type`, `enum`, `def`, and `fn` signatures in a Hare module. -/
def resolveModuleDecls (smod : SModule) :
    Except String (Std.HashMap String HareTy ×
      Std.HashMap String (Option HareTy × ConstVal) × List ResolvedFn) := do
  let mut tyMap : Std.HashMap String HareTy := {}
  let mut consts : Std.HashMap String (Option HareTy × ConstVal) := {}
  let mut fns : Array ResolvedFn := #[]
  for d in smod.decls do
    match d with
    | .typeAlias _ nm st => tyMap := tyMap.insert nm (← resolveNamedAlias tyMap nm st)
    | .enumDecl _ nm storage? items =>
      let stTy ← match storage? with | some s => resolveType tyMap s | none => pure (.int .int)
      let enumTy := HareTy.alias nm stTy
      tyMap := tyMap.insert nm enumTy
      let mut nextVal : Int := 0
      let mut localConsts := consts
      for (iname, val?) in items do
        let v ← match val? with
          | some ve =>
            match ← evalConstExpr tyMap localConsts ve with
            | .flexInt n | .typedInt _ n => pure n
            | .rune c => pure (Int.ofNat c.toNat)
            | _ => throw s!"enum value '{nm}::{iname}' must be integer or rune constant"
          | none => pure nextVal
        let cv := match dealiasTy stTy with
          | .int it => ConstVal.typedInt it v
          | .rune => ConstVal.rune (UInt32.ofNat (v.toNat % 2^32))
          | _ => ConstVal.flexInt v
        localConsts := localConsts.insert iname (some enumTy, cv)
        consts := consts.insert (nm ++ "::" ++ iname) (some enumTy, cv)
        nextVal := v + 1
    | .constDef _ nm ty? val =>
      let resTy? ← ty?.mapM (resolveType tyMap)
      consts := consts.insert nm (resTy?, ← evalConstExpr tyMap consts val)
    | .fnDecl exported nm symName? params retSt body =>
      let rParams ← params.mapM fun (pnm?, pst) =>
        return (pnm?, ← resolveType tyMap pst, pst.isConst)
      fns := fns.push { exported, name := nm, emitName := symName?.getD nm
                      , params := rParams, retTy := ← resolveType tyMap retSt, body }
  pure (tyMap, consts, fns.toList)

/-! ## Static Call Graph & Tarjan SCC Condensation for Recursive `.ha` Modules -/

mutual
  /-- Collect direct callee function names referenced anywhere inside `SExpr`. -/
  partial def collectCalleesExpr : SExpr → List String
    | .call fnName es =>
      es.foldl (fun acc e => addUniqAll acc (collectCalleesExpr e)) [fnName]
    | .unop _ e | .cast e _ | .assertTy e _ | .isTy e _ | .tryProp e | .tryAssert e
    | .field e _ | .tupleProj e _ | .lenExpr e | .assertExpr e =>
      collectCalleesExpr e
    | .binop _ l r | .index l r =>
      addUniqAll (collectCalleesExpr l) (collectCalleesExpr r)
    | .subslice e lo? hi? =>
      let a := collectCalleesExpr e
      let b := match lo? with | some x => collectCalleesExpr x | none => []
      let c := match hi? with | some x => collectCalleesExpr x | none => []
      addUniqAll (addUniqAll a b) c
    | .tupleLit es =>
      es.foldl (fun acc e => addUniqAll acc (collectCalleesExpr e)) []
    | .structLit _ fs _ =>
      fs.foldl (fun acc (_, e) => addUniqAll acc (collectCalleesExpr e)) []
    | .assign tgt _ rhs =>
      addUniqAll (collectCalleesTarget tgt) (collectCalleesExpr rhs)
    | .ifExpr c t el? =>
      let a := addUniqAll (collectCalleesExpr c) (collectCalleesExpr t)
      match el? with | some e => addUniqAll a (collectCalleesExpr e) | none => a
    | .ifLet _ _ _ sc t el? =>
      let a := addUniqAll (collectCalleesExpr sc) (collectCalleesExpr t)
      match el? with | some e => addUniqAll a (collectCalleesExpr e) | none => a
    | .block _ stmts => collectCalleesStmts stmts
    | .forLoop _ pred body els? =>
      let a := addUniqAll (collectCalleesForPred pred) (collectCalleesExpr body)
      match els? with | some e => addUniqAll a (collectCalleesExpr e) | none => a
    | .switchExpr _ sc cs =>
      cs.foldl (fun acc (.mk pats b) =>
        let acc' := pats.foldl (fun a p => addUniqAll a (collectCalleesExpr p)) acc
        addUniqAll acc' (collectCalleesStmts b)) (collectCalleesExpr sc)
    | .matchExpr _ sc cs =>
      cs.foldl (fun acc (.mk _ b) => addUniqAll acc (collectCalleesStmts b))
        (collectCalleesExpr sc)
    | .ret v? | .yieldExpr _ v? | .breakExpr _ v? =>
      match v? with | some e => collectCalleesExpr e | none => []
    | _ => []

  partial def collectCalleesTarget : SAssignTarget → List String
    | .deref p => collectCalleesExpr p
    | .index s i => addUniqAll (collectCalleesExpr s) (collectCalleesExpr i)
    | .field b _ | .tupleIdx b _ => collectCalleesTarget b
    | _ => []

  partial def collectCalleesForPred : SForPred → List String
    | .cond c => collectCalleesExpr c
    | .condStep c s => addUniqAll (collectCalleesExpr c) (collectCalleesExpr s)
    | .initCond bs c => addUniqAll (collectCalleesBindings bs) (collectCalleesExpr c)
    | .full bs c s =>
      addUniqAll (addUniqAll (collectCalleesBindings bs) (collectCalleesExpr c))
        (collectCalleesExpr s)
    | .eachVal _ _ _ s => collectCalleesExpr s
    | .eachIter _ _ _ it => collectCalleesExpr it

  partial def collectCalleesBindings : List SBinding → List String
    | [] => []
    | .mk _ _ _ init :: rest => addUniqAll (collectCalleesExpr init) (collectCalleesBindings rest)

  partial def collectCalleesStmts : List SStmt → List String
    | [] => []
    | .expr e :: rest => addUniqAll (collectCalleesExpr e) (collectCalleesStmts rest)
    | .binding bs :: rest => addUniqAll (collectCalleesBindings bs) (collectCalleesStmts rest)
    | .defBind _ _ _ :: rest => collectCalleesStmts rest
    | .deferStmt e :: rest => addUniqAll (collectCalleesExpr e) (collectCalleesStmts rest)
end

/-- Strongly connected component of resolved Hare top-level functions in callee-before-caller
condensation order. -/
structure FnScc where
  fns : List ResolvedFn
  isRecursive : Bool

private structure TarjanState where
  nextIdx : Nat := 0
  indices : Array (Option Nat)
  lowlink : Array Nat
  onStack : Array Bool
  stack : List Nat := []
  sccs : List (List Nat) := []

private partial def tarjanStrongConnect (adj : Array (List Nat)) (v : Nat) :
    StateM TarjanState Unit := do
  let st ← get
  let idx := st.nextIdx
  set { st with
    nextIdx := idx + 1
    indices := st.indices.set! v (some idx)
    lowlink := st.lowlink.set! v idx
    onStack := st.onStack.set! v true
    stack := v :: st.stack }
  for w in adj[v]! do
    let stW ← get
    match stW.indices[w]! with
    | none =>
      tarjanStrongConnect adj w
      let stAfter ← get
      let lv := min stAfter.lowlink[v]! stAfter.lowlink[w]!
      set { stAfter with lowlink := stAfter.lowlink.set! v lv }
    | some wIdx =>
      if stW.onStack[w]! then
        let lv := min stW.lowlink[v]! wIdx
        set { stW with lowlink := stW.lowlink.set! v lv }
  let stFin ← get
  if stFin.lowlink[v]! == idx then
    let rec popScc (stk : List Nat) (onS : Array Bool) (acc : List Nat) :
        List Nat × List Nat × Array Bool :=
      match stk with
      | [] => (acc, [], onS)
      | w :: rest =>
        let onS' := onS.set! w false
        let acc' := w :: acc
        if w == v then (acc', rest, onS')
        else popScc rest onS' acc'
    let (comp, stk', onS') := popScc stFin.stack stFin.onStack []
    let sortedComp := (comp.toArray.qsort (· < ·)).toList
    set { stFin with
      stack := stk'
      onStack := onS'
      sccs := stFin.sccs ++ [sortedComp] }

/-- Compute Tarjan SCC condensation of top-level Hare functions in reverse-topological
(callees-before-callers) order. Acyclic singletons have `isRecursive := false` (emitted as
`Module.letFn`); self-recursive singletons and mutual SCCs have `isRecursive := true` (emitted as
`Module.letMutRec`). -/
def computeFnSccs (fns : List ResolvedFn) : Except String (List FnScc) := do
  let fnArr := fns.toArray
  let n := fnArr.size
  let mut nameToIdx : Std.HashMap String Nat := {}
  for (f, i) in fns.zipIdx do
    if nameToIdx.contains f.name then
      throw s!"duplicate Hare function declaration '{f.name}'"
    nameToIdx := nameToIdx.insert f.name i
  let adj : Array (List Nat) := fnArr.map fun f =>
    (collectCalleesExpr f.body).foldl (fun acc nm =>
      match nameToIdx[nm]? with
      | some j => if acc.contains j then acc else acc ++ [j]
      | none => acc) []
  let initSt : TarjanState :=
    { indices := Array.replicate n none
    , lowlink := Array.replicate n 0
    , onStack := Array.replicate n false }
  let runAll : StateM TarjanState Unit := do
    for v in [:n] do
      let st ← get
      if st.indices[v]!.isNone then
        tarjanStrongConnect adj v
  let (_, finSt) := runAll.run initSt
  pure <| finSt.sccs.map fun (comp : List Nat) =>
    let isRec := comp.length > 1 || match comp with
      | [i] => (adj[i]!).contains i
      | _ => false
    { fns := comp.filterMap (fnArr[·]?), isRecursive := isRec }

end

end LeanQbe.T.Frontend.Hare.Surface
