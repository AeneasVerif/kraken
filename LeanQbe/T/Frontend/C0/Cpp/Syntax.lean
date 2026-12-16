/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public meta import LeanQbe.T.Frontend.C0.Syntax

/-!
# C++0 Frozen Surface AST (`LeanQbe.T.Frontend.C0.Cpp.Syntax`)

Frozen untyped surface AST covering ALL Tier 1 C++0 constructs so downstream passes
(`Mangle`, `ConstRef`, `ClassRaii`, `OverloadStd`, `Lower`, `Elab`) remain 100%
file-disjoint and never need to modify `Syntax.lean`:

* East & West `const` via `QualType` (`ty : CppType`, `isConst : Bool`), pointers, lvalue
  references (`T&`, `const T&`), arrays, qualified/global-anchored type names, `enum class`,
  tuples, `optional<T>`, `expected<T, E>`, `span<T>`, `auto`, and `nullptrTy`.
* Expressions: all C0 expressions + qualified vars, `this`, `nullptr`, `static_cast`,
  `reinterpret_cast`, `.method(...)`, `->method(...)`, constructor calls, `std::*` utilities,
  and builtin `optional`/`expected`/`span` constructors.
* Statements: all C0 statements + `auto`/`const auto`/`auto&`/`auto*` decls, structured
  bindings `auto [a, b] = ...`, constructor decls `C x(args...)`, range-based `for`,
  `TRY(...)`/`TRY_VOID(...)`, and block-scoped `using` directives.
* Declarations: `namespace a::b`, reopened namespaces, `extern "C"`, `using`, `typedef`,
  `class`/`struct`/`union` with `public:`/`private:` access, methods, constructors with
  member-initializer lists, destructors, operators, `static constexpr`, `enum class`,
  out-of-line `C::m`/`C::C`/`C::~C`, free functions with default arguments, and `static const`
  lookup tables.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-- Member access specifier inside `class`/`struct` bodies. -/
public inductive Access : Type
  | public_
  | protected_
  | private_

/-- Tier 1 overloadable operators (excludes short-circuiting `&&`, `||`, `,`, `?:`). -/
public inductive OverloadOp : Type
  | eq | ne | lt | le | gt | ge
  | add | sub | mul | div | mod
  | bitand | bitor | bitxor | shl | shr
  | index
  | call
  | unaryNeg | unaryBitnot | unaryLognot | unaryDeref
  | arrow
  | convBool

/-- C++17 fold expression binary operator (binary `C0.BinOp` or comma `,`). -/
public inductive FoldOp : Type
  | bin (op : BinOp)
  | comma

/-- C++17 fold expression shape (binary left vs right determined by which side holds the pack). -/
public inductive FoldKind : Type
  | unaryLeft
  | unaryRight
  | binary

/-- Surface function/method inline hint attribute (`[[gnu::always_inline]]`,
`__attribute__((noinline))`, `[[gnu::cold]]`, etc.) lowered onto `FnInlineAttr` / `InlineHint`. -/
public inductive CppInlineAttr : Type
  | auto
  | inline_
  | noinline
  | alwaysInline
  | cold

/-- Capture-default mode in a C++ lambda introducer (`[]`, `[=]`, `[&]`). -/
public inductive LambdaDefaultCap : Type
  | none
  | byVal
  | byRef

/-- Single variable binding in C++17 structured bindings `auto [a, b, _] = ...;`. -/
public structure StructBindVar : Type where
  name : String
  isDiscard : Bool := false

public section
mutual
  /-- Surface C++0 types covering all Tier 1 constructs, function pointers, and templates. -/
  inductive CppType : Type
    | void
    | bool
    | int (signed : Bool) (bits : Nat)
    | f64
    | ptr (elem : QualType)
    | ref (elem : QualType)
    | rvalRef (elem : QualType)
    | array (elem : QualType) (len : Option Nat)
    | arrayExpr (elem : QualType) (lenExpr : CppExpr)
    | named (path : List String) (isGlobal : Bool := false)
    | structTag (path : List String) (isGlobal : Bool := false)
    | unionTag (path : List String) (isGlobal : Bool := false)
    | enumTag (path : List String) (isGlobal : Bool := false)
    | templateApp (path : List String) (isGlobal : Bool := false)
        (args : List TemplateArg) (tail : List String := [])
    | anonAggregate (isUnion : Bool) (fields : List CppFieldDecl)
    | tuple (elems : List QualType)
    | optional (elem : QualType)
    | expected (ok : QualType) (err : QualType)
    | span (elem : QualType)
    | uniquePtr (elem : QualType)
    | boringArray (elem : QualType)
    | inplaceVector (elem : QualType) (cap : Nat)
    | inplaceVectorExpr (elem : QualType) (capExpr : CppExpr)
    | fnPtr (retTy : QualType) (paramTys : List QualType)
    | auto
    | nullptrTy

  /-- Const-qualified surface C++0 type (supports both West-`const` and East-`const`). -/
  structure QualType : Type where
    ty : CppType
    isConst : Bool := false

  /-- A data member inside a `class`, `struct`, or `union`. -/
  structure CppFieldDecl : Type where
    name : Option String
    ty : QualType
    bitWidth : Option Nat := none
    bitWidthExpr : Option CppExpr := none
    access : Access := .public_
    isMutable : Bool := false

  /-- Pre-Pass-0.6 template argument (`T`, `N + 1`, `Ts...`, or `Ns...`). -/
  inductive TemplateArg : Type
    | typeArg (ty : QualType)
    | exprArg (e : CppExpr)
    | packExpandType (ty : QualType)
    | packExpandExpr (e : CppExpr)

  /-- `using` directive, single-symbol import, or type alias (`using Alias = T;`). -/
  inductive UsingDecl : Type
    | namespaceDirective (path : List String) (isGlobal : Bool := false)
    | symbolImport (path : List String) (isGlobal : Bool := false)
    | typeAlias (alias : String) (target : QualType)

  /-- Explicit capture item inside `[...]` of a C++ lambda expression. -/
  inductive LambdaCapture : Type
    | thisCap
    | byVal (name : String)
    | byRef (name : String)
    | initVal (name : String) (init : CppExpr)
    | initRef (name : String) (init : CppExpr)

  /-- Function, method, constructor, operator, or lambda parameter with optional default. -/
  structure ParamDecl : Type where
    ty : QualType
    name : Option String := none
    defaultVal : Option CppExpr := none
    isPack : Bool := false

  /-- Surface C++0 expressions covering Tier 1 features, lambdas, indirect calls, and templates. -/
  inductive CppExpr : Type
    | intLit (val : Int) (suffix : IntSuffix := .none) (isDecimal : Bool := true)
    | floatLit (bits : UInt64)
    | boolLit (b : Bool)
    | nullptr
    | var (name : String)
    | qualVar (path : List String) (isGlobal : Bool := false)
    | thisExpr
    | cast (ty : QualType) (e : CppExpr)
    | staticCast (ty : QualType) (e : CppExpr)
    | reinterpretCast (ty : QualType) (e : CppExpr)
    | sizeofTy (ty : QualType)
    | sizeofExpr (e : CppExpr)
    | alignofTy (ty : QualType)
    | offsetof (ty : QualType) (fld : String)
    | unary (op : UnaryOp) (e : CppExpr)
    | binary (op : BinOp) (lhs rhs : CppExpr)
    | ternary (cond thn els : CppExpr)
    | field (e : CppExpr) (fld : String)
    | arrow (e : CppExpr) (fld : String)
    | index (arr idx : CppExpr)
    | call (fn : List String) (isGlobal : Bool := false) (args : List CppExpr)
    | callExpr (callee : CppExpr) (args : List CppExpr)
    | methodCall (obj : CppExpr) (method : String) (args : List CppExpr)
    | arrowMethodCall (ptr : CppExpr) (method : String) (args : List CppExpr)
    | ctorCall (ty : QualType) (args : List CppExpr)
    | stdMove (e : CppExpr)
    | stdCall (fn : String) (tyArgs : List QualType) (args : List CppExpr)
    | optSome (elemTy? : Option QualType) (val : CppExpr)
    | optNone (elemTy? : Option QualType)
    | expOk (okTy? : Option QualType) (errTy? : Option QualType) (val? : Option CppExpr)
    | expErr (okTy? : Option QualType) (errTy? : Option QualType) (err : CppExpr)
    | spanMake (elemTy? : Option QualType) (ptr : CppExpr) (len : CppExpr)
    | tupleLit (elems : List CppExpr)
    | lambda (defaultCap : LambdaDefaultCap) (captures : List LambdaCapture)
        (params : List ParamDecl) (retTy? : Option QualType)
        (isMutable : Bool) (body : List CppStmt)
    | templateCall (path : List String) (isGlobal : Bool := false)
        (targs : List TemplateArg) (tail : List String := []) (args : List CppExpr)
    | templateQualVar (path : List String) (isGlobal : Bool := false)
        (targs : List TemplateArg) (tail : List String)
    | methodTemplateCall (obj : CppExpr) (isArrow : Bool) (method : String)
        (targs : List TemplateArg) (args : List CppExpr)
    | sizeofPack (name : String)
    | packExpand (e : CppExpr)
    | foldExpr (kind : FoldKind) (op : FoldOp) (lhs : CppExpr) (rhs? : Option CppExpr)

  /-- Assignable lvalues in C++0 (including fields of reference-returning calls `exprDot`). -/
  inductive CppLVal : Type
    | var (name : String)
    | deref (ptr : CppExpr)
    | arrow (ptr : CppExpr) (fld : String)
    | index (arr idx : CppExpr)
    | dot (base : CppLVal) (fld : String)
    | exprDot (base : CppExpr) (fld : String)

  /-- Variable initializer (`= expr`, `= {0}`, or direct constructor args `(args...)`). -/
  inductive CppInitVal : Type
    | expr (e : CppExpr)
    | zeroInit
    | ctorArgs (args : List CppExpr)

  /-- Target in an explicit multi-return call statement `(T0 x, lv, _) = fn(...)`. -/
  inductive CppCallTarget : Type
    | decl (ty : QualType) (name : String)
    | lval (lv : CppLVal)
    | discard

  /-- Ordered `switch` arm with unevaluated constant `case` expressions (supports `E::A`). -/
  structure CppSwitchArm : Type where
    vals : List CppExpr
    hasDefault : Bool := false
    body : List CppStmt

  /-- Surface C++0 statements covering all Tier 1 constructs. -/
  inductive CppStmt : Type
    | empty
    | block (stmts : List CppStmt)
    | decl (ty : QualType) (name : String) (init : CppInitVal)
    | autoDecl (ty : QualType) (name : String) (init : CppExpr)
    | structBindDecl (isConst : Bool) (isRef : Bool) (vars : List StructBindVar)
        (init : CppExpr)
    | ctorDecl (ty : QualType) (name : String) (args : List CppExpr)
    | assign (lhs : CppLVal) (op : Option BinOp) (rhs : CppExpr)
    | incDec (lhs : CppLVal) (isInc : Bool)
    | exprStmt (e : CppExpr)
    | callStmt (lhs : List CppCallTarget) (fn : List String) (isGlobal : Bool := false)
        (args : List CppExpr)
    | ifStmt (cond : CppExpr) (thn : CppStmt) (els : Option CppStmt)
    | ifConstexprStmt (cond : CppExpr) (thn : CppStmt) (els : Option CppStmt)
    | whileStmt (cond : CppExpr) (body : CppStmt)
    | doWhileStmt (body : CppStmt) (cond : CppExpr)
    | forStmt (init : Option CppStmt) (cond : Option CppExpr)
        (step : Option CppStmt) (body : CppStmt)
    | rangeFor (elemTy : QualType) (varName : String) (range : CppExpr) (body : CppStmt)
    | switchStmt (scrut : CppExpr) (arms : List CppSwitchArm)
    | breakStmt
    | continueStmt
    | retStmt (vals : List CppExpr)
    | gotoStmt (label : String)
    | labelStmt (label : String) (stmt : CppStmt)
    | assumeStmt (cond : CppExpr)
    | checkStmt (cond : CppExpr) (line : Nat)
    | assertStmt (cond : CppExpr) (line : Nat)
    | staticAssertStmt (cond : CppExpr) (msg : String)
    | tryStmt (declTy : QualType) (varName : String) (expr : CppExpr)
    | tryVoidStmt (expr : CppExpr)
    | usingStmt (u : UsingDecl)
end
end

/-- Pre-Pass-0.6 template parameter (`typename T = Def`, `size_t N = 16`, or packs `...`). -/
public inductive TemplateParam : Type
  | typeParam (name : String) (defaultTy : Option QualType := none)
  | nonTypeParam (ty : QualType) (name : String) (defaultVal : Option CppExpr := none)
  | typePackParam (name : String)
  | nonTypePackParam (ty : QualType) (name : String)

@[expose, reducible] public def CppType.u8 : CppType := .int false 8
@[expose, reducible] public def CppType.u16 : CppType := .int false 16
@[expose, reducible] public def CppType.u32 : CppType := .int false 32
@[expose, reducible] public def CppType.u64 : CppType := .int false 64
@[expose, reducible] public def CppType.i8 : CppType := .int true 8
@[expose, reducible] public def CppType.i16 : CppType := .int true 16
@[expose, reducible] public def CppType.i32 : CppType := .int true 32
@[expose, reducible] public def CppType.i64 : CppType := .int true 64

@[expose, reducible] public def QualType.plain (ty : CppType) : QualType :=
  { ty, isConst := false }

@[expose, reducible] public def QualType.mkConst (ty : CppType) : QualType :=
  { ty, isConst := true }

public def QualType.isRef (qt : QualType) : Bool :=
  match qt.ty with
  | .ref _ => true
  | _ => false

public def QualType.isRValRef (qt : QualType) : Bool :=
  match qt.ty with
  | .rvalRef _ => true
  | _ => false

public def QualType.isAnyRef (qt : QualType) : Bool :=
  qt.isRef || qt.isRValRef

public def QualType.isPtr (qt : QualType) : Bool :=
  match qt.ty with
  | .ptr _ => true
  | _ => false

public def QualType.stripRef (qt : QualType) : QualType :=
  match qt.ty with
  | .ref inner | .rvalRef inner => inner
  | _ => qt

@[inline] private def bf0 : Bool := false
@[inline] private def bf1 {α : Type} (_ : α) : Bool := false
@[inline] private def bf2 {α β : Type} (_ : α) (_ : β) : Bool := false
@[inline] private def bf3 {α β γ : Type} (_ : α) (_ : β) (_ : γ) : Bool := false
@[inline] private def bf4 {α β γ δ : Type} (_ : α) (_ : β) (_ : γ) (_ : δ) : Bool := false
@[inline] private def bf5 {α β γ δ ε : Type} (_ : α) (_ : β) (_ : γ) (_ : δ) (_ : ε) : Bool :=
  false
@[inline] private def bf6 {α β γ δ ε ζ : Type} (_ : α) (_ : β) (_ : γ) (_ : δ) (_ : ε) (_ : ζ) :
    Bool := false

private def cppLValToExprGo : Nat → CppLVal → CppExpr
  | 0, lv =>
    CppLVal.casesOn lv CppExpr.var (CppExpr.unary .deref) CppExpr.arrow CppExpr.index
      (fun _ f => .var f) CppExpr.field
  | fuel + 1, lv =>
    CppLVal.casesOn lv CppExpr.var (CppExpr.unary .deref) CppExpr.arrow CppExpr.index
      (fun b f => .field (cppLValToExprGo fuel b) f) CppExpr.field

/-- Convert any `CppLVal` into its corresponding `CppExpr`. -/
public def cppLValToExpr (lv : CppLVal) : CppExpr :=
  cppLValToExprGo 65536 lv

private def exprToLValGo : Nat → CppExpr → Option CppLVal
  | 0, _ => none
  | fuel + 1, e =>
    let n0 : Option CppLVal := none
    let n1 {α : Type} (_ : α) : Option CppLVal := none
    let n2 {α β : Type} (_ : α) (_ : β) : Option CppLVal := none
    let n3 {α β γ : Type} (_ : α) (_ : β) (_ : γ) : Option CppLVal := none
    let n4 {α β γ δ : Type} (_ : α) (_ : β) (_ : γ) (_ : δ) : Option CppLVal := none
    let n5 {α β γ δ ε : Type} (_ : α) (_ : β) (_ : γ) (_ : δ) (_ : ε) : Option CppLVal := none
    let n6 {α β γ δ ε ζ : Type} (_ : α) (_ : β) (_ : γ) (_ : δ) (_ : ε) (_ : ζ) :
        Option CppLVal := none
    @CppExpr.casesOn (fun _ => Option CppLVal) e
      n3 n1 n1 n0 (fun nm => some (.var nm)) n2 n0 n2 n2 n2 n1 n1 n1 n2
      (fun op p => match op with | .deref => some (.deref p) | _ => none) n3 n3
      (fun base fld =>
        match exprToLValGo fuel base with
        | some lv => some (.dot lv fld) | none => some (.exprDot base fld))
      (fun p fld => some (.arrow p fld)) (fun a i => some (.index a i)) n3 n2 n3 n3 n2 n1 n3 n2
      n1 n3 n3 n3 n1 n6 n5 n4 n5 n1 n1 n4

/-- Convert a syntactic lvalue `CppExpr` into a `CppLVal` (falling back to `.exprDot`). -/
public def exprToLVal? (e : CppExpr) : Option CppLVal :=
  exprToLValGo 65536 e

private def collectCppFieldChainGo : Nat → CppExpr → List String → CppExpr × List String
  | 0, root, acc => (root, acc)
  | fuel + 1, e, acc =>
    let d := (e, acc)
    let k0 := d
    let k1 {α : Type} (_ : α) := d
    let k2 {α β : Type} (_ : α) (_ : β) := d
    let k3 {α β γ : Type} (_ : α) (_ : β) (_ : γ) := d
    let k4 {α β γ δ : Type} (_ : α) (_ : β) (_ : γ) (_ : δ) := d
    let k5 {α β γ δ ε : Type} (_ : α) (_ : β) (_ : γ) (_ : δ) (_ : ε) := d
    let k6 {α β γ δ ε ζ : Type} (_ : α) (_ : β) (_ : γ) (_ : δ) (_ : ε) (_ : ζ) := d
    @CppExpr.casesOn (fun _ => CppExpr × List String) e
      k3 k1 k1 k0 k1 k2 k0 k2 k2 k2 k1 k1 k1 k2 k2 k3 k3
      (fun base fld => collectCppFieldChainGo fuel base (fld :: acc)) k2 k2 k3 k2 k3 k3 k2 k1 k3
      k2 k1 k3 k3 k3 k1 k6 k5 k4 k5 k1 k1 k4

/-- Split nested `.field` projections into `(rootExpr, [f1, f2, ...])`. -/
public def collectCppFieldChain (e : CppExpr) (acc : List String) : CppExpr × List String :=
  collectCppFieldChainGo 65536 e acc

private def collectCppLValChainGo : Nat → CppLVal → List String → CppLVal × List String
  | 0, root, acc => (root, acc)
  | fuel + 1, lv, acc =>
    let d := (lv, acc)
    @CppLVal.casesOn (fun _ => CppLVal × List String) lv
      (fun _ => d) (fun _ => d) (fun _ _ => d) (fun _ _ => d)
      (fun base fld => collectCppLValChainGo fuel base (fld :: acc))
      (fun _ _ => d)

/-- Split nested `.dot` projections into `(rootLVal, [f1, f2, ...])`. -/
public def collectCppLValChain (lv : CppLVal) (acc : List String) : CppLVal × List String :=
  collectCppLValChainGo 65536 lv acc

private def hasAutoGo : Nat → QualType → Bool
  | 0, _ => false
  | fuel + 1, qt =>
    @CppType.casesOn (fun _ => Bool) qt.ty
      bf0 bf0 bf2 bf0 (hasAutoGo fuel) (hasAutoGo fuel) (hasAutoGo fuel)
      bf2 bf2 bf2 bf2 bf2 bf2 bf4 bf2 bf1 bf1 bf2 bf1 bf1 bf1 bf2 bf2
      (fun ret ps => hasAutoGo fuel ret || ps.any (hasAutoGo fuel))
      true bf0

public def QualType.hasAuto (qt : QualType) : Bool :=
  hasAutoGo 65536 qt

/-- Marker first parameter encoding `cpp0::function_ref<Ret(Args...)>` as
`CppType.fnPtr retTy (fnRefMarkerParam :: args)` (`nullptrTy` never occurs as a real C++
parameter type and passes through `Mangle`/`MonoTemplates`/`TemplateSubst` unchanged). -/
def fnRefMarkerParam : QualType :=
  QualType.plain .nullptrTy

/-- Construct the surface `QualType` for `cpp0::function_ref<retTy(paramTys...)>`. -/
public def mkFnRefQualType (retTy : QualType) (paramTys : List QualType) (isConst : Bool := false) :
    QualType :=
  { ty := .fnPtr retTy (fnRefMarkerParam :: paramTys), isConst }

/-- Recognize a `cpp0::function_ref<Ret(Args...)>` type, returning `(Ret, Args)`. -/
public def isFnRefType? (qt : QualType) : Option (QualType × List QualType) :=
  let d : Option (QualType × List QualType) := none
  let g1 {α : Type} (_ : α) := d
  let g2 {α β : Type} (_ : α) (_ : β) := d
  let g4 {α β γ δ : Type} (_ : α) (_ : β) (_ : γ) (_ : δ) := d
  @CppType.casesOn (fun _ => Option (QualType × List QualType)) qt.ty
    d d g2 d g1 g1 g1 g2 g2 g2 g2 g2 g2 g4 g2 g1 g1 g2 g1 g1 g1 g2 g2
    (fun retTy ps =>
      match ps with
      | p0 :: rest =>
        if !p0.isConst &&
            @CppType.casesOn (fun _ => Bool) p0.ty
              bf0 bf0 bf2 bf0 bf1 bf1 bf1 bf2 bf2 bf2 bf2 bf2 bf2 bf4 bf2 bf1 bf1 bf2 bf1 bf1 bf1
              bf2 bf2 bf2 bf0 true
          then some (retTy, rest) else none
      | [] => none)
    d d

/-- Member initializer entry `m_field(args...)` in a constructor initializer list. -/
public structure MemberInit : Type where
  fieldName : String
  args : List CppExpr

/-- Constructor declaration/definition inside or outside a class. -/
public structure CtorDecl : Type where
  className : String
  params : List ParamDecl
  inits : List MemberInit := []
  body : Option (List CppStmt) := none
  access : Access := .public_
  isExplicit : Bool := false
  isInline : Bool := true
  inlineAttr : CppInlineAttr := .auto
  isDeleted : Bool := false
  isDefaulted : Bool := false

/-- Destructor declaration/definition `~Class()`. -/
public structure DtorDecl : Type where
  className : String
  body : Option (List CppStmt) := none
  access : Access := .public_
  isInline : Bool := true
  inlineAttr : CppInlineAttr := .auto
  isDefaulted : Bool := false
  isVirtual : Bool := false
  isOverride : Bool := false
  isFinal : Bool := false
  isPureVirtual : Bool := false

/-- Member function declaration/definition inside a class. -/
public structure MethodDecl : Type where
  name : String
  retTy : QualType
  params : List ParamDecl
  body : Option (List CppStmt) := none
  access : Access := .public_
  isConst : Bool := false
  isStatic : Bool := false
  isInline : Bool := false
  inlineAttr : CppInlineAttr := .auto
  isConstexpr : Bool := false
  isDeleted : Bool := false
  isVirtual : Bool := false
  isOverride : Bool := false
  isFinal : Bool := false
  isPureVirtual : Bool := false
  pragmas : List C0Pragma := []

/-- Copy or move assignment operator `Cls & operator=(...)` inside or outside a class. -/
public structure AssignOpDecl : Type where
  className : String
  retTy : QualType
  param : ParamDecl
  body : Option (List CppStmt) := none
  access : Access := .public_
  isInline : Bool := true
  isDeleted : Bool := false
  isDefaulted : Bool := false

/-- Free or member operator overload declaration/definition. -/
public structure OperatorDecl : Type where
  op : OverloadOp
  qualClass : Option (List String) := none
  retTy : QualType
  params : List ParamDecl
  body : Option (List CppStmt) := none
  access : Access := .public_
  isConst : Bool := false
  isStatic : Bool := false
  isInline : Bool := false
  inlineAttr : CppInlineAttr := .auto
  isExplicit : Bool := false

/-- Compile-time `constexpr` or `static constexpr` scalar constant declaration. -/
public structure ConstexprDecl : Type where
  name : String
  ty : QualType
  init : CppExpr
  access : Access := .public_
  isStatic : Bool := false

/-- Base-class specifier `: [virtual] [public|protected|private] Base` on a class/struct. -/
public structure BaseSpec : Type where
  access : Option Access := none
  isVirtual : Bool := false
  basePath : List String
  isGlobal : Bool := false

/-- Single enumerator item inside an `enum` or `enum class`. -/
public structure EnumItem : Type where
  name : String
  val : Option CppExpr := none

/-- Scoped `enum class` / `enum struct` or unscoped `enum` declaration. -/
public structure EnumClassDecl : Type where
  name : Option String
  isScoped : Bool
  baseTy : Option QualType := none
  items : List EnumItem

/-- Free function or out-of-line member function (`qualClass = some [...]`) declaration. -/
public structure FnDecl : Type where
  name : String
  qualClass : Option (List String) := none
  isStatic : Bool := false
  isInline : Bool := false
  inlineAttr : CppInlineAttr := .auto
  isExternC : Bool := false
  isConstMethod : Bool := false
  isConstexpr : Bool := false
  isDeleted : Bool := false
  retTy : QualType
  params : List ParamDecl
  body : Option (List CppStmt) := none
  pragmas : List C0Pragma := []

/-- Top-level `static const` lookup table declaration (`T tbl[N] = {...};`). -/
public structure CppConstTableDecl : Type where
  elemTy : QualType
  name : String
  lenExpr : Option CppExpr := none
  init : List CppExpr := []
  strInit : Option String := none
  isStatic : Bool := false

public section
mutual
  /-- `class`, `struct`, or `union` declaration/definition. -/
  structure ClassDecl : Type where
    name : String
    isClass : Bool
    isUnion : Bool := false
    isFinal : Bool := false
    bases : List BaseSpec := []
    baseClass : Option (Bool × List String) := none
    baseTemplateArgs : Option (List TemplateArg) := none
    inheritBaseCtors : List (Bool × List String) := []
    fields : List CppFieldDecl := []
    fieldDefaults : List (String × CppExpr) := []
    ctors : List CtorDecl := []
    dtor : Option DtorDecl := none
    methods : List MethodDecl := []
    templateMethods : List (List TemplateParam × MethodDecl) := []
    assignOps : List AssignOpDecl := []
    operators : List OperatorDecl := []
    consts : List ConstexprDecl := []
    typeAliases : List (String × QualType) := []
    nestedDecls : List CppDecl := []
    staticAsserts : List (CppExpr × String) := []
    isForwardDecl : Bool := false
    isLambdaClosure : Bool := false
    hasLocalRefCapture : Bool := false
    friendOfClass : Option String := none

  /-- Top-level or namespace-scoped C++0 declaration. -/
  inductive CppDecl : Type
    | namespaceDecl (path : List String) (decls : List CppDecl)
    | externCDecl (decls : List CppDecl)
    | usingDecl (u : UsingDecl)
    | typedefDecl (name : String) (ty : QualType)
    | classDecl (cd : ClassDecl)
    | enumDecl (ed : EnumClassDecl)
    | constexprDecl (cd : ConstexprDecl)
    | fnDecl (fd : FnDecl)
    | operatorDecl (od : OperatorDecl)
    | outOfLineCtor (qualClass : List String) (ctor : CtorDecl)
    | outOfLineDtor (qualClass : List String) (dtor : DtorDecl)
    | outOfLineAssignOp (qualClass : List String) (aop : AssignOpDecl)
    | constTable (td : CppConstTableDecl)
    | staticAssert (cond : CppExpr) (msg : String)
    | pragma (p : C0Pragma)
    | templateClassDecl (params : List TemplateParam)
        (specArgs? : Option (List TemplateArg)) (cd : ClassDecl)
    | templateFnDecl (params : List TemplateParam)
        (specArgs? : Option (List TemplateArg)) (fd : FnDecl)
    | templateAliasDecl (params : List TemplateParam) (alias : String) (target : QualType)
    | templateOperatorDecl (params : List TemplateParam)
        (classArgs? : Option (List TemplateArg)) (od : OperatorDecl)
    | templateOutOfLineCtor (params : List TemplateParam)
        (qualClass : List String) (classArgs : List TemplateArg) (ctor : CtorDecl)
    | templateOutOfLineDtor (params : List TemplateParam)
        (qualClass : List String) (classArgs : List TemplateArg) (dtor : DtorDecl)
    | templateOutOfLineAssignOp (params : List TemplateParam)
        (qualClass : List String) (classArgs : List TemplateArg) (aop : AssignOpDecl)
    | templateExplicitInst (path : List String) (isGlobal : Bool)
        (args : List TemplateArg) (isFn : Bool := false)
end
end

/-- Parsed C++0 translation unit. -/
public structure CppUnit : Type where
  decls : List CppDecl


/-- Canonical namespace-qualified stem (`["a", "b", "f"]` -> `"a__b__f"`). -/
public def manglePath (path : List String) : String :=
  String.intercalate "__" path


/-! ## Compact Total `Inhabited`, `BEq`, and `Repr` Instances (Opaque Bodies, 0 `_unsafe_rec`) -/

private def listBeq {α : Type} (eq : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => eq a b && listBeq eq as bs
  | _, _ => false

private def optBeq {α : Type} (eq : α → α → Bool) : Option α → Option α → Bool
  | none, none => true
  | some a, some b => eq a b
  | _, _ => false

private def pairBeq {α β : Type} (ea : α → α → Bool) (eb : β → β → Bool)
    (a b : α × β) : Bool :=
  ea a.1 b.1 && eb a.2 b.2

public instance instInhabitedAccess : Inhabited Access := ⟨.public_⟩
public instance instInhabitedOverloadOp : Inhabited OverloadOp := ⟨.eq⟩
public instance instInhabitedFoldOp : Inhabited FoldOp := ⟨.comma⟩
public instance instInhabitedFoldKind : Inhabited FoldKind := ⟨.unaryLeft⟩
public instance instInhabitedCppInlineAttr : Inhabited CppInlineAttr := ⟨.auto⟩
public instance instInhabitedLambdaDefaultCap : Inhabited LambdaDefaultCap := ⟨.none⟩
public instance instInhabitedStructBindVar : Inhabited StructBindVar := ⟨{ name := "" }⟩
public instance instInhabitedCppType : Inhabited CppType := ⟨.void⟩
public instance instInhabitedQualType : Inhabited QualType := ⟨{ ty := .void }⟩
public instance instInhabitedCppFieldDecl : Inhabited CppFieldDecl :=
  ⟨{ name := none, ty := { ty := .void } }⟩
public instance instInhabitedTemplateArg : Inhabited TemplateArg :=
  ⟨.typeArg { ty := .void }⟩
public instance instInhabitedUsingDecl : Inhabited UsingDecl := ⟨.namespaceDirective []⟩
public instance instInhabitedLambdaCapture : Inhabited LambdaCapture := ⟨.thisCap⟩
public instance instInhabitedParamDecl : Inhabited ParamDecl := ⟨{ ty := { ty := .void } }⟩
public instance instInhabitedCppExpr : Inhabited CppExpr := ⟨.nullptr⟩
public instance instInhabitedCppLVal : Inhabited CppLVal := ⟨.var ""⟩
public instance instInhabitedCppInitVal : Inhabited CppInitVal := ⟨.zeroInit⟩
public instance instInhabitedCppCallTarget : Inhabited CppCallTarget := ⟨.discard⟩
public instance instInhabitedCppSwitchArm : Inhabited CppSwitchArm :=
  ⟨{ vals := [], body := [] }⟩
public instance instInhabitedCppStmt : Inhabited CppStmt := ⟨.empty⟩
public instance instInhabitedTemplateParam : Inhabited TemplateParam := ⟨.typeParam ""⟩
public instance instInhabitedMemberInit : Inhabited MemberInit :=
  ⟨{ fieldName := "", args := [] }⟩
public instance instInhabitedCtorDecl : Inhabited CtorDecl :=
  ⟨{ className := "", params := [] }⟩
public instance instInhabitedDtorDecl : Inhabited DtorDecl := ⟨{ className := "" }⟩
public instance instInhabitedMethodDecl : Inhabited MethodDecl :=
  ⟨{ name := "", retTy := { ty := .void }, params := [] }⟩
public instance instInhabitedAssignOpDecl : Inhabited AssignOpDecl :=
  ⟨{ className := "", retTy := { ty := .void }, param := { ty := { ty := .void } } }⟩
public instance instInhabitedOperatorDecl : Inhabited OperatorDecl :=
  ⟨{ op := .eq, retTy := { ty := .void }, params := [] }⟩
public instance instInhabitedConstexprDecl : Inhabited ConstexprDecl :=
  ⟨{ name := "", ty := { ty := .void }, init := .nullptr }⟩
public instance instInhabitedBaseSpec : Inhabited BaseSpec := ⟨{ basePath := [] }⟩
public instance instInhabitedEnumItem : Inhabited EnumItem := ⟨{ name := "" }⟩
public instance instInhabitedEnumClassDecl : Inhabited EnumClassDecl :=
  ⟨{ name := none, isScoped := false, items := [] }⟩
public instance instInhabitedFnDecl : Inhabited FnDecl :=
  ⟨{ name := "", retTy := { ty := .void }, params := [] }⟩
public instance instInhabitedCppConstTableDecl : Inhabited CppConstTableDecl :=
  ⟨{ elemTy := { ty := .void }, name := "" }⟩
public instance instInhabitedClassDecl : Inhabited ClassDecl :=
  ⟨{ name := "", isClass := false }⟩
public instance instInhabitedCppDecl : Inhabited CppDecl := ⟨.pragma .fidelity⟩
public instance instInhabitedCppUnit : Inhabited CppUnit := ⟨{ decls := [] }⟩

public def Access.beq (a b : Access) : Bool :=
  let tag (x : Access) : UInt8 := Access.casesOn x 0 1 2
  tag a == tag b

public def OverloadOp.beq (a b : OverloadOp) : Bool :=
  let tag (x : OverloadOp) : UInt8 :=
    OverloadOp.casesOn x 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23
  tag a == tag b

public def FoldOp.beq (a b : FoldOp) : Bool :=
  FoldOp.casesOn a (fun x => FoldOp.casesOn b (fun y => BinOp.beq x y) false)
    (FoldOp.casesOn b (fun _ => false) true)

public def FoldKind.beq (a b : FoldKind) : Bool :=
  let tag (x : FoldKind) : UInt8 := FoldKind.casesOn x 0 1 2
  tag a == tag b

public def CppInlineAttr.beq (a b : CppInlineAttr) : Bool :=
  let tag (x : CppInlineAttr) : UInt8 := CppInlineAttr.casesOn x 0 1 2 3 4
  tag a == tag b

public def LambdaDefaultCap.beq (a b : LambdaDefaultCap) : Bool :=
  let tag (x : LambdaDefaultCap) : UInt8 := LambdaDefaultCap.casesOn x 0 1 2
  tag a == tag b

public def StructBindVar.beq (a b : StructBindVar) : Bool :=
  a.name == b.name && a.isDiscard == b.isDiscard

public instance instBEqAccess : BEq Access := ⟨Access.beq⟩
public instance instBEqOverloadOp : BEq OverloadOp := ⟨OverloadOp.beq⟩
public instance instBEqFoldOp : BEq FoldOp := ⟨FoldOp.beq⟩
public instance instBEqFoldKind : BEq FoldKind := ⟨FoldKind.beq⟩
public instance instBEqCppInlineAttr : BEq CppInlineAttr := ⟨CppInlineAttr.beq⟩
public instance instBEqLambdaDefaultCap : BEq LambdaDefaultCap := ⟨LambdaDefaultCap.beq⟩
public instance instBEqStructBindVar : BEq StructBindVar := ⟨StructBindVar.beq⟩

private inductive BeqItem : Type
  | ty (a b : CppType)
  | qt (a b : QualType)
  | fld (a b : CppFieldDecl)
  | targ (a b : TemplateArg)
  | udecl (a b : UsingDecl)
  | cap (a b : LambdaCapture)
  | param (a b : ParamDecl)
  | expr (a b : CppExpr)
  | lval (a b : CppLVal)
  | init (a b : CppInitVal)
  | ct (a b : CppCallTarget)
  | arm (a b : CppSwitchArm)
  | stmt (a b : CppStmt)

private def beqCppTypeBody (go : BeqItem → Bool) (a b : CppType) : Bool :=
  @CppType.casesOn (fun _ => Bool) a
    (@CppType.casesOn (fun _ => Bool) b
        (true) bf0 bf2 bf0 bf1 bf1 bf1 bf2 bf2 bf2 bf2 bf2 bf2 bf4 bf2 bf1 bf1 bf2 bf1 bf1 bf1
        bf2 bf2 bf2 bf0 bf0)
    (@CppType.casesOn (fun _ => Bool) b
        bf0 (true) bf2 bf0 bf1 bf1 bf1 bf2 bf2 bf2 bf2 bf2 bf2 bf4 bf2 bf1 bf1 bf2 bf1 bf1 bf1
        bf2 bf2 bf2 bf0 bf0)
    (fun s1 w1 =>
      @CppType.casesOn (fun _ => Bool) b
        bf0 bf0 (fun s2 w2 => s1 == s2 && w1 == w2) bf0 bf1 bf1 bf1 bf2 bf2 bf2 bf2 bf2 bf2 bf4
        bf2 bf1 bf1 bf2 bf1 bf1 bf1 bf2 bf2 bf2 bf0 bf0)
    (@CppType.casesOn (fun _ => Bool) b
        bf0 bf0 bf2 (true) bf1 bf1 bf1 bf2 bf2 bf2 bf2 bf2 bf2 bf4 bf2 bf1 bf1 bf2 bf1 bf1 bf1
        bf2 bf2 bf2 bf0 bf0)
    (fun e1 =>
      @CppType.casesOn (fun _ => Bool) b
        bf0 bf0 bf2 bf0 (fun e2 => go (.qt e1 e2)) bf1 bf1 bf2 bf2 bf2 bf2 bf2 bf2 bf4 bf2 bf1
        bf1 bf2 bf1 bf1 bf1 bf2 bf2 bf2 bf0 bf0)
    (fun e1 =>
      @CppType.casesOn (fun _ => Bool) b
        bf0 bf0 bf2 bf0 bf1 (fun e2 => go (.qt e1 e2)) bf1 bf2 bf2 bf2 bf2 bf2 bf2 bf4 bf2 bf1
        bf1 bf2 bf1 bf1 bf1 bf2 bf2 bf2 bf0 bf0)
    (fun e1 =>
      @CppType.casesOn (fun _ => Bool) b
        bf0 bf0 bf2 bf0 bf1 bf1 (fun e2 => go (.qt e1 e2)) bf2 bf2 bf2 bf2 bf2 bf2 bf4 bf2 bf1
        bf1 bf2 bf1 bf1 bf1 bf2 bf2 bf2 bf0 bf0)
    (fun e1 l1 =>
      @CppType.casesOn (fun _ => Bool) b
        bf0 bf0 bf2 bf0 bf1 bf1 bf1 (fun e2 l2 => go (.qt e1 e2) && l1 == l2) bf2 bf2 bf2 bf2 bf2
        bf4 bf2 bf1 bf1 bf2 bf1 bf1 bf1 bf2 bf2 bf2 bf0 bf0)
    (fun e1 le1 =>
      @CppType.casesOn (fun _ => Bool) b
        bf0 bf0 bf2 bf0 bf1 bf1 bf1 bf2 (fun e2 le2 => go (.qt e1 e2) && go (.expr le1 le2)) bf2
        bf2 bf2 bf2 bf4 bf2 bf1 bf1 bf2 bf1 bf1 bf1 bf2 bf2 bf2 bf0 bf0)
    (fun p1 g1 =>
      @CppType.casesOn (fun _ => Bool) b
        bf0 bf0 bf2 bf0 bf1 bf1 bf1 bf2 bf2 (fun p2 g2 => p1 == p2 && g1 == g2) bf2 bf2 bf2 bf4
        bf2 bf1 bf1 bf2 bf1 bf1 bf1 bf2 bf2 bf2 bf0 bf0)
    (fun p1 g1 =>
      @CppType.casesOn (fun _ => Bool) b
        bf0 bf0 bf2 bf0 bf1 bf1 bf1 bf2 bf2 bf2 (fun p2 g2 => p1 == p2 && g1 == g2) bf2 bf2 bf4
        bf2 bf1 bf1 bf2 bf1 bf1 bf1 bf2 bf2 bf2 bf0 bf0)
    (fun p1 g1 =>
      @CppType.casesOn (fun _ => Bool) b
        bf0 bf0 bf2 bf0 bf1 bf1 bf1 bf2 bf2 bf2 bf2 (fun p2 g2 => p1 == p2 && g1 == g2) bf2 bf4
        bf2 bf1 bf1 bf2 bf1 bf1 bf1 bf2 bf2 bf2 bf0 bf0)
    (fun p1 g1 =>
      @CppType.casesOn (fun _ => Bool) b
        bf0 bf0 bf2 bf0 bf1 bf1 bf1 bf2 bf2 bf2 bf2 bf2 (fun p2 g2 => p1 == p2 && g1 == g2) bf4
        bf2 bf1 bf1 bf2 bf1 bf1 bf1 bf2 bf2 bf2 bf0 bf0)
    (fun p1 g1 a1 t1 =>
      @CppType.casesOn (fun _ => Bool) b
        bf0 bf0 bf2 bf0 bf1 bf1 bf1 bf2 bf2 bf2 bf2 bf2 bf2
        (fun p2 g2 a2 t2 =>
        p1 == p2 && g1 == g2 && listBeq (fun x y => go (.targ x y)) a1 a2 && t1 == t2)
        bf2 bf1 bf1 bf2 bf1 bf1 bf1 bf2 bf2 bf2 bf0 bf0)
    (fun u1 fs1 =>
      @CppType.casesOn (fun _ => Bool) b
        bf0 bf0 bf2 bf0 bf1 bf1 bf1 bf2 bf2 bf2 bf2 bf2 bf2 bf4
        (fun u2 fs2 => u1 == u2 && listBeq (fun x y => go (.fld x y)) fs1 fs2) bf1 bf1 bf2 bf1
        bf1 bf1 bf2 bf2 bf2 bf0 bf0)
    (fun es1 =>
      @CppType.casesOn (fun _ => Bool) b
        bf0 bf0 bf2 bf0 bf1 bf1 bf1 bf2 bf2 bf2 bf2 bf2 bf2 bf4 bf2
        (fun es2 => listBeq (fun x y => go (.qt x y)) es1 es2) bf1 bf2 bf1 bf1 bf1 bf2 bf2 bf2
        bf0 bf0)
    (fun e1 =>
      @CppType.casesOn (fun _ => Bool) b
        bf0 bf0 bf2 bf0 bf1 bf1 bf1 bf2 bf2 bf2 bf2 bf2 bf2 bf4 bf2 bf1
        (fun e2 => go (.qt e1 e2)) bf2 bf1 bf1 bf1 bf2 bf2 bf2 bf0 bf0)
    (fun ok1 er1 =>
      @CppType.casesOn (fun _ => Bool) b
        bf0 bf0 bf2 bf0 bf1 bf1 bf1 bf2 bf2 bf2 bf2 bf2 bf2 bf4 bf2 bf1 bf1
        (fun ok2 er2 => go (.qt ok1 ok2) && go (.qt er1 er2)) bf1 bf1 bf1 bf2 bf2 bf2 bf0 bf0)
    (fun e1 =>
      @CppType.casesOn (fun _ => Bool) b
        bf0 bf0 bf2 bf0 bf1 bf1 bf1 bf2 bf2 bf2 bf2 bf2 bf2 bf4 bf2 bf1 bf1 bf2
        (fun e2 => go (.qt e1 e2)) bf1 bf1 bf2 bf2 bf2 bf0 bf0)
    (fun e1 =>
      @CppType.casesOn (fun _ => Bool) b
        bf0 bf0 bf2 bf0 bf1 bf1 bf1 bf2 bf2 bf2 bf2 bf2 bf2 bf4 bf2 bf1 bf1 bf2 bf1
        (fun e2 => go (.qt e1 e2)) bf1 bf2 bf2 bf2 bf0 bf0)
    (fun e1 =>
      @CppType.casesOn (fun _ => Bool) b
        bf0 bf0 bf2 bf0 bf1 bf1 bf1 bf2 bf2 bf2 bf2 bf2 bf2 bf4 bf2 bf1 bf1 bf2 bf1 bf1
        (fun e2 => go (.qt e1 e2)) bf2 bf2 bf2 bf0 bf0)
    (fun e1 c1 =>
      @CppType.casesOn (fun _ => Bool) b
        bf0 bf0 bf2 bf0 bf1 bf1 bf1 bf2 bf2 bf2 bf2 bf2 bf2 bf4 bf2 bf1 bf1 bf2 bf1 bf1 bf1
        (fun e2 c2 => go (.qt e1 e2) && c1 == c2) bf2 bf2 bf0 bf0)
    (fun e1 ce1 =>
      @CppType.casesOn (fun _ => Bool) b
        bf0 bf0 bf2 bf0 bf1 bf1 bf1 bf2 bf2 bf2 bf2 bf2 bf2 bf4 bf2 bf1 bf1 bf2 bf1 bf1 bf1 bf2
        (fun e2 ce2 => go (.qt e1 e2) && go (.expr ce1 ce2)) bf2 bf0 bf0)
    (fun r1 ps1 =>
      @CppType.casesOn (fun _ => Bool) b
        bf0 bf0 bf2 bf0 bf1 bf1 bf1 bf2 bf2 bf2 bf2 bf2 bf2 bf4 bf2 bf1 bf1 bf2 bf1 bf1 bf1 bf2
        bf2 (fun r2 ps2 => go (.qt r1 r2) && listBeq (fun x y => go (.qt x y)) ps1 ps2) bf0 bf0)
    (@CppType.casesOn (fun _ => Bool) b
        bf0 bf0 bf2 bf0 bf1 bf1 bf1 bf2 bf2 bf2 bf2 bf2 bf2 bf4 bf2 bf1 bf1 bf2 bf1 bf1 bf1 bf2
        bf2 bf2 (true) bf0)
    (@CppType.casesOn (fun _ => Bool) b
        bf0 bf0 bf2 bf0 bf1 bf1 bf1 bf2 bf2 bf2 bf2 bf2 bf2 bf4 bf2 bf1 bf1 bf2 bf1 bf1 bf1 bf2
        bf2 bf2 bf0 (true))

private def beqCppExprBody (go : BeqItem → Bool) (a b : CppExpr) : Bool :=
  @CppExpr.casesOn (fun _ => Bool) a
    (fun v1 s1 d1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        (fun v2 s2 d2 => v1 == v2 && IntSuffix.beq s1 s2 && d1 == d2) bf1 bf1 bf0 bf1 bf2 bf0 bf2
        bf2 bf2 bf1 bf1 bf1 bf2 bf2 bf3 bf3 bf2 bf2 bf2 bf3 bf2 bf3 bf3 bf2 bf1 bf3 bf2 bf1 bf3
        bf3 bf3 bf1 bf6 bf5 bf4 bf5 bf1 bf1 bf4)
    (fun x1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 (fun x2 => x1 == x2) bf1 bf0 bf1 bf2 bf0 bf2 bf2 bf2 bf1 bf1 bf1 bf2 bf2 bf3 bf3 bf2
        bf2 bf2 bf3 bf2 bf3 bf3 bf2 bf1 bf3 bf2 bf1 bf3 bf3 bf3 bf1 bf6 bf5 bf4 bf5 bf1 bf1 bf4)
    (fun x1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 (fun x2 => x1 == x2) bf0 bf1 bf2 bf0 bf2 bf2 bf2 bf1 bf1 bf1 bf2 bf2 bf3 bf3 bf2
        bf2 bf2 bf3 bf2 bf3 bf3 bf2 bf1 bf3 bf2 bf1 bf3 bf3 bf3 bf1 bf6 bf5 bf4 bf5 bf1 bf1 bf4)
    (@CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 (true) bf1 bf2 bf0 bf2 bf2 bf2 bf1 bf1 bf1 bf2 bf2 bf3 bf3 bf2 bf2 bf2 bf3
        bf2 bf3 bf3 bf2 bf1 bf3 bf2 bf1 bf3 bf3 bf3 bf1 bf6 bf5 bf4 bf5 bf1 bf1 bf4)
    (fun n1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 (fun n2 => n1 == n2) bf2 bf0 bf2 bf2 bf2 bf1 bf1 bf1 bf2 bf2 bf3 bf3 bf2
        bf2 bf2 bf3 bf2 bf3 bf3 bf2 bf1 bf3 bf2 bf1 bf3 bf3 bf3 bf1 bf6 bf5 bf4 bf5 bf1 bf1 bf4)
    (fun p1 g1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 bf1 (fun p2 g2 => p1 == p2 && g1 == g2) bf0 bf2 bf2 bf2 bf1 bf1 bf1 bf2
        bf2 bf3 bf3 bf2 bf2 bf2 bf3 bf2 bf3 bf3 bf2 bf1 bf3 bf2 bf1 bf3 bf3 bf3 bf1 bf6 bf5 bf4
        bf5 bf1 bf1 bf4)
    (@CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 bf1 bf2 (true) bf2 bf2 bf2 bf1 bf1 bf1 bf2 bf2 bf3 bf3 bf2 bf2 bf2 bf3
        bf2 bf3 bf3 bf2 bf1 bf3 bf2 bf1 bf3 bf3 bf3 bf1 bf6 bf5 bf4 bf5 bf1 bf1 bf4)
    (fun t1 e1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 bf1 bf2 bf0 (fun t2 e2 => go (.qt t1 t2) && go (.expr e1 e2)) bf2 bf2 bf1
        bf1 bf1 bf2 bf2 bf3 bf3 bf2 bf2 bf2 bf3 bf2 bf3 bf3 bf2 bf1 bf3 bf2 bf1 bf3 bf3 bf3 bf1
        bf6 bf5 bf4 bf5 bf1 bf1 bf4)
    (fun t1 e1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 bf1 bf2 bf0 bf2 (fun t2 e2 => go (.qt t1 t2) && go (.expr e1 e2)) bf2 bf1
        bf1 bf1 bf2 bf2 bf3 bf3 bf2 bf2 bf2 bf3 bf2 bf3 bf3 bf2 bf1 bf3 bf2 bf1 bf3 bf3 bf3 bf1
        bf6 bf5 bf4 bf5 bf1 bf1 bf4)
    (fun t1 e1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 bf1 bf2 bf0 bf2 bf2 (fun t2 e2 => go (.qt t1 t2) && go (.expr e1 e2)) bf1
        bf1 bf1 bf2 bf2 bf3 bf3 bf2 bf2 bf2 bf3 bf2 bf3 bf3 bf2 bf1 bf3 bf2 bf1 bf3 bf3 bf3 bf1
        bf6 bf5 bf4 bf5 bf1 bf1 bf4)
    (fun t1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 bf1 bf2 bf0 bf2 bf2 bf2 (fun t2 => go (.qt t1 t2)) bf1 bf1 bf2 bf2 bf3
        bf3 bf2 bf2 bf2 bf3 bf2 bf3 bf3 bf2 bf1 bf3 bf2 bf1 bf3 bf3 bf3 bf1 bf6 bf5 bf4 bf5 bf1
        bf1 bf4)
    (fun e1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 bf1 bf2 bf0 bf2 bf2 bf2 bf1 (fun e2 => go (.expr e1 e2)) bf1 bf2 bf2 bf3
        bf3 bf2 bf2 bf2 bf3 bf2 bf3 bf3 bf2 bf1 bf3 bf2 bf1 bf3 bf3 bf3 bf1 bf6 bf5 bf4 bf5 bf1
        bf1 bf4)
    (fun t1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 bf1 bf2 bf0 bf2 bf2 bf2 bf1 bf1 (fun t2 => go (.qt t1 t2)) bf2 bf2 bf3
        bf3 bf2 bf2 bf2 bf3 bf2 bf3 bf3 bf2 bf1 bf3 bf2 bf1 bf3 bf3 bf3 bf1 bf6 bf5 bf4 bf5 bf1
        bf1 bf4)
    (fun t1 f1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 bf1 bf2 bf0 bf2 bf2 bf2 bf1 bf1 bf1
        (fun t2 f2 => go (.qt t1 t2) && f1 == f2) bf2 bf3 bf3 bf2 bf2 bf2 bf3 bf2 bf3 bf3 bf2 bf1
        bf3 bf2 bf1 bf3 bf3 bf3 bf1 bf6 bf5 bf4 bf5 bf1 bf1 bf4)
    (fun o1 e1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 bf1 bf2 bf0 bf2 bf2 bf2 bf1 bf1 bf1 bf2
        (fun o2 e2 => UnaryOp.beq o1 o2 && go (.expr e1 e2)) bf3 bf3 bf2 bf2 bf2 bf3 bf2 bf3 bf3
        bf2 bf1 bf3 bf2 bf1 bf3 bf3 bf3 bf1 bf6 bf5 bf4 bf5 bf1 bf1 bf4)
    (fun o1 l1 r1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 bf1 bf2 bf0 bf2 bf2 bf2 bf1 bf1 bf1 bf2 bf2
        (fun o2 l2 r2 => BinOp.beq o1 o2 && go (.expr l1 l2) && go (.expr r1 r2)) bf3 bf2 bf2 bf2
        bf3 bf2 bf3 bf3 bf2 bf1 bf3 bf2 bf1 bf3 bf3 bf3 bf1 bf6 bf5 bf4 bf5 bf1 bf1 bf4)
    (fun c1 t1 e1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 bf1 bf2 bf0 bf2 bf2 bf2 bf1 bf1 bf1 bf2 bf2 bf3
        (fun c2 t2 e2 => go (.expr c1 c2) && go (.expr t1 t2) && go (.expr e1 e2)) bf2 bf2 bf2
        bf3 bf2 bf3 bf3 bf2 bf1 bf3 bf2 bf1 bf3 bf3 bf3 bf1 bf6 bf5 bf4 bf5 bf1 bf1 bf4)
    (fun e1 f1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 bf1 bf2 bf0 bf2 bf2 bf2 bf1 bf1 bf1 bf2 bf2 bf3 bf3
        (fun e2 f2 => go (.expr e1 e2) && f1 == f2) bf2 bf2 bf3 bf2 bf3 bf3 bf2 bf1 bf3 bf2 bf1
        bf3 bf3 bf3 bf1 bf6 bf5 bf4 bf5 bf1 bf1 bf4)
    (fun e1 f1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 bf1 bf2 bf0 bf2 bf2 bf2 bf1 bf1 bf1 bf2 bf2 bf3 bf3 bf2
        (fun e2 f2 => go (.expr e1 e2) && f1 == f2) bf2 bf3 bf2 bf3 bf3 bf2 bf1 bf3 bf2 bf1 bf3
        bf3 bf3 bf1 bf6 bf5 bf4 bf5 bf1 bf1 bf4)
    (fun x1 i1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 bf1 bf2 bf0 bf2 bf2 bf2 bf1 bf1 bf1 bf2 bf2 bf3 bf3 bf2 bf2
        (fun x2 i2 => go (.expr x1 x2) && go (.expr i1 i2)) bf3 bf2 bf3 bf3 bf2 bf1 bf3 bf2 bf1
        bf3 bf3 bf3 bf1 bf6 bf5 bf4 bf5 bf1 bf1 bf4)
    (fun f1 g1 as1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 bf1 bf2 bf0 bf2 bf2 bf2 bf1 bf1 bf1 bf2 bf2 bf3 bf3 bf2 bf2 bf2
        (fun f2 g2 as2 =>
        f1 == f2 && g1 == g2 && listBeq (fun x y => go (.expr x y)) as1 as2)
        bf2 bf3 bf3 bf2 bf1 bf3 bf2 bf1 bf3 bf3 bf3 bf1 bf6 bf5 bf4 bf5 bf1 bf1 bf4)
    (fun c1 as1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 bf1 bf2 bf0 bf2 bf2 bf2 bf1 bf1 bf1 bf2 bf2 bf3 bf3 bf2 bf2 bf2 bf3
        (fun c2 as2 => go (.expr c1 c2) && listBeq (fun x y => go (.expr x y)) as1 as2) bf3 bf3
        bf2 bf1 bf3 bf2 bf1 bf3 bf3 bf3 bf1 bf6 bf5 bf4 bf5 bf1 bf1 bf4)
    (fun o1 m1 as1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 bf1 bf2 bf0 bf2 bf2 bf2 bf1 bf1 bf1 bf2 bf2 bf3 bf3 bf2 bf2 bf2 bf3 bf2
        (fun o2 m2 as2 =>
        go (.expr o1 o2) && m1 == m2 && listBeq (fun x y => go (.expr x y)) as1 as2)
        bf3 bf2 bf1 bf3 bf2 bf1 bf3 bf3 bf3 bf1 bf6 bf5 bf4 bf5 bf1 bf1 bf4)
    (fun p1 m1 as1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 bf1 bf2 bf0 bf2 bf2 bf2 bf1 bf1 bf1 bf2 bf2 bf3 bf3 bf2 bf2 bf2 bf3 bf2
        bf3
        (fun p2 m2 as2 =>
        go (.expr p1 p2) && m1 == m2 && listBeq (fun x y => go (.expr x y)) as1 as2)
        bf2 bf1 bf3 bf2 bf1 bf3 bf3 bf3 bf1 bf6 bf5 bf4 bf5 bf1 bf1 bf4)
    (fun t1 as1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 bf1 bf2 bf0 bf2 bf2 bf2 bf1 bf1 bf1 bf2 bf2 bf3 bf3 bf2 bf2 bf2 bf3 bf2
        bf3 bf3 (fun t2 as2 => go (.qt t1 t2) && listBeq (fun x y => go (.expr x y)) as1 as2) bf1
        bf3 bf2 bf1 bf3 bf3 bf3 bf1 bf6 bf5 bf4 bf5 bf1 bf1 bf4)
    (fun e1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 bf1 bf2 bf0 bf2 bf2 bf2 bf1 bf1 bf1 bf2 bf2 bf3 bf3 bf2 bf2 bf2 bf3 bf2
        bf3 bf3 bf2 (fun e2 => go (.expr e1 e2)) bf3 bf2 bf1 bf3 bf3 bf3 bf1 bf6 bf5 bf4 bf5 bf1
        bf1 bf4)
    (fun f1 ts1 as1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 bf1 bf2 bf0 bf2 bf2 bf2 bf1 bf1 bf1 bf2 bf2 bf3 bf3 bf2 bf2 bf2 bf3 bf2
        bf3 bf3 bf2 bf1
        (fun f2 ts2 as2 =>
        f1 == f2 && listBeq (fun x y => go (.qt x y)) ts1 ts2 &&
        listBeq (fun x y => go (.expr x y)) as1 as2)
        bf2 bf1 bf3 bf3 bf3 bf1 bf6 bf5 bf4 bf5 bf1 bf1 bf4)
    (fun t1 v1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 bf1 bf2 bf0 bf2 bf2 bf2 bf1 bf1 bf1 bf2 bf2 bf3 bf3 bf2 bf2 bf2 bf3 bf2
        bf3 bf3 bf2 bf1 bf3
        (fun t2 v2 => optBeq (fun x y => go (.qt x y)) t1 t2 && go (.expr v1 v2)) bf1 bf3 bf3 bf3
        bf1 bf6 bf5 bf4 bf5 bf1 bf1 bf4)
    (fun t1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 bf1 bf2 bf0 bf2 bf2 bf2 bf1 bf1 bf1 bf2 bf2 bf3 bf3 bf2 bf2 bf2 bf3 bf2
        bf3 bf3 bf2 bf1 bf3 bf2 (fun t2 => optBeq (fun x y => go (.qt x y)) t1 t2) bf3 bf3 bf3
        bf1 bf6 bf5 bf4 bf5 bf1 bf1 bf4)
    (fun ok1 er1 v1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 bf1 bf2 bf0 bf2 bf2 bf2 bf1 bf1 bf1 bf2 bf2 bf3 bf3 bf2 bf2 bf2 bf3 bf2
        bf3 bf3 bf2 bf1 bf3 bf2 bf1
        (fun ok2 er2 v2 =>
        optBeq (fun x y => go (.qt x y)) ok1 ok2 &&
        optBeq (fun x y => go (.qt x y)) er1 er2 &&
        optBeq (fun x y => go (.expr x y)) v1 v2)
        bf3 bf3 bf1 bf6 bf5 bf4 bf5 bf1 bf1 bf4)
    (fun ok1 er1 e1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 bf1 bf2 bf0 bf2 bf2 bf2 bf1 bf1 bf1 bf2 bf2 bf3 bf3 bf2 bf2 bf2 bf3 bf2
        bf3 bf3 bf2 bf1 bf3 bf2 bf1 bf3
        (fun ok2 er2 e2 =>
        optBeq (fun x y => go (.qt x y)) ok1 ok2 &&
        optBeq (fun x y => go (.qt x y)) er1 er2 && go (.expr e1 e2))
        bf3 bf1 bf6 bf5 bf4 bf5 bf1 bf1 bf4)
    (fun t1 p1 l1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 bf1 bf2 bf0 bf2 bf2 bf2 bf1 bf1 bf1 bf2 bf2 bf3 bf3 bf2 bf2 bf2 bf3 bf2
        bf3 bf3 bf2 bf1 bf3 bf2 bf1 bf3 bf3
        (fun t2 p2 l2 =>
        optBeq (fun x y => go (.qt x y)) t1 t2 && go (.expr p1 p2) && go (.expr l1 l2))
        bf1 bf6 bf5 bf4 bf5 bf1 bf1 bf4)
    (fun es1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 bf1 bf2 bf0 bf2 bf2 bf2 bf1 bf1 bf1 bf2 bf2 bf3 bf3 bf2 bf2 bf2 bf3 bf2
        bf3 bf3 bf2 bf1 bf3 bf2 bf1 bf3 bf3 bf3
        (fun es2 => listBeq (fun x y => go (.expr x y)) es1 es2) bf6 bf5 bf4 bf5 bf1 bf1 bf4)
    (fun dc1 cs1 ps1 rt1 m1 bd1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 bf1 bf2 bf0 bf2 bf2 bf2 bf1 bf1 bf1 bf2 bf2 bf3 bf3 bf2 bf2 bf2 bf3 bf2
        bf3 bf3 bf2 bf1 bf3 bf2 bf1 bf3 bf3 bf3 bf1
        (fun dc2 cs2 ps2 rt2 m2 bd2 =>
        LambdaDefaultCap.beq dc1 dc2 && listBeq (fun x y => go (.cap x y)) cs1 cs2 &&
        listBeq (fun x y => go (.param x y)) ps1 ps2 &&
        optBeq (fun x y => go (.qt x y)) rt1 rt2 && m1 == m2 &&
        listBeq (fun x y => go (.stmt x y)) bd1 bd2)
        bf5 bf4 bf5 bf1 bf1 bf4)
    (fun p1 g1 ta1 tl1 as1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 bf1 bf2 bf0 bf2 bf2 bf2 bf1 bf1 bf1 bf2 bf2 bf3 bf3 bf2 bf2 bf2 bf3 bf2
        bf3 bf3 bf2 bf1 bf3 bf2 bf1 bf3 bf3 bf3 bf1 bf6
        (fun p2 g2 ta2 tl2 as2 =>
        p1 == p2 && g1 == g2 && listBeq (fun x y => go (.targ x y)) ta1 ta2 &&
        tl1 == tl2 && listBeq (fun x y => go (.expr x y)) as1 as2)
        bf4 bf5 bf1 bf1 bf4)
    (fun p1 g1 ta1 tl1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 bf1 bf2 bf0 bf2 bf2 bf2 bf1 bf1 bf1 bf2 bf2 bf3 bf3 bf2 bf2 bf2 bf3 bf2
        bf3 bf3 bf2 bf1 bf3 bf2 bf1 bf3 bf3 bf3 bf1 bf6 bf5
        (fun p2 g2 ta2 tl2 =>
        p1 == p2 && g1 == g2 && listBeq (fun x y => go (.targ x y)) ta1 ta2 && tl1 == tl2)
        bf5 bf1 bf1 bf4)
    (fun o1 ar1 m1 ta1 as1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 bf1 bf2 bf0 bf2 bf2 bf2 bf1 bf1 bf1 bf2 bf2 bf3 bf3 bf2 bf2 bf2 bf3 bf2
        bf3 bf3 bf2 bf1 bf3 bf2 bf1 bf3 bf3 bf3 bf1 bf6 bf5 bf4
        (fun o2 ar2 m2 ta2 as2 =>
        go (.expr o1 o2) && ar1 == ar2 && m1 == m2 &&
        listBeq (fun x y => go (.targ x y)) ta1 ta2 &&
        listBeq (fun x y => go (.expr x y)) as1 as2)
        bf1 bf1 bf4)
    (fun n1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 bf1 bf2 bf0 bf2 bf2 bf2 bf1 bf1 bf1 bf2 bf2 bf3 bf3 bf2 bf2 bf2 bf3 bf2
        bf3 bf3 bf2 bf1 bf3 bf2 bf1 bf3 bf3 bf3 bf1 bf6 bf5 bf4 bf5 (fun n2 => n1 == n2) bf1 bf4)
    (fun e1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 bf1 bf2 bf0 bf2 bf2 bf2 bf1 bf1 bf1 bf2 bf2 bf3 bf3 bf2 bf2 bf2 bf3 bf2
        bf3 bf3 bf2 bf1 bf3 bf2 bf1 bf3 bf3 bf3 bf1 bf6 bf5 bf4 bf5 bf1
        (fun e2 => go (.expr e1 e2)) bf4)
    (fun k1 o1 l1 r1 =>
      @CppExpr.casesOn (fun _ => Bool) b
        bf3 bf1 bf1 bf0 bf1 bf2 bf0 bf2 bf2 bf2 bf1 bf1 bf1 bf2 bf2 bf3 bf3 bf2 bf2 bf2 bf3 bf2
        bf3 bf3 bf2 bf1 bf3 bf2 bf1 bf3 bf3 bf3 bf1 bf6 bf5 bf4 bf5 bf1 bf1
        (fun k2 o2 l2 r2 =>
        FoldKind.beq k1 k2 && FoldOp.beq o1 o2 && go (.expr l1 l2) &&
        optBeq (fun x y => go (.expr x y)) r1 r2))

private def beqCppStmtBody (go : BeqItem → Bool) (a b : CppStmt) : Bool :=
  @CppStmt.casesOn (fun _ => Bool) a
    (@CppStmt.casesOn (fun _ => Bool) b
        (true) bf1 bf3 bf3 bf4 bf3 bf3 bf2 bf1 bf4 bf3 bf3 bf2 bf2 bf4 bf4 bf2 bf0 bf0 bf1 bf1
        bf2 bf1 bf2 bf2 bf2 bf3 bf1 bf1)
    (fun ss1 =>
      @CppStmt.casesOn (fun _ => Bool) b
        bf0 (fun ss2 => listBeq (fun x y => go (.stmt x y)) ss1 ss2) bf3 bf3 bf4 bf3 bf3 bf2 bf1
        bf4 bf3 bf3 bf2 bf2 bf4 bf4 bf2 bf0 bf0 bf1 bf1 bf2 bf1 bf2 bf2 bf2 bf3 bf1 bf1)
    (fun t1 n1 i1 =>
      @CppStmt.casesOn (fun _ => Bool) b
        bf0 bf1 (fun t2 n2 i2 => go (.qt t1 t2) && n1 == n2 && go (.init i1 i2)) bf3 bf4 bf3 bf3
        bf2 bf1 bf4 bf3 bf3 bf2 bf2 bf4 bf4 bf2 bf0 bf0 bf1 bf1 bf2 bf1 bf2 bf2 bf2 bf3 bf1 bf1)
    (fun t1 n1 i1 =>
      @CppStmt.casesOn (fun _ => Bool) b
        bf0 bf1 bf3 (fun t2 n2 i2 => go (.qt t1 t2) && n1 == n2 && go (.expr i1 i2)) bf4 bf3 bf3
        bf2 bf1 bf4 bf3 bf3 bf2 bf2 bf4 bf4 bf2 bf0 bf0 bf1 bf1 bf2 bf1 bf2 bf2 bf2 bf3 bf1 bf1)
    (fun c1 r1 vs1 i1 =>
      @CppStmt.casesOn (fun _ => Bool) b
        bf0 bf1 bf3 bf3
        (fun c2 r2 vs2 i2 =>
        c1 == c2 && r1 == r2 && listBeq StructBindVar.beq vs1 vs2 && go (.expr i1 i2))
        bf3 bf3 bf2 bf1 bf4 bf3 bf3 bf2 bf2 bf4 bf4 bf2 bf0 bf0 bf1 bf1 bf2 bf1 bf2 bf2 bf2 bf3
        bf1 bf1)
    (fun t1 n1 as1 =>
      @CppStmt.casesOn (fun _ => Bool) b
        bf0 bf1 bf3 bf3 bf4
        (fun t2 n2 as2 =>
        go (.qt t1 t2) && n1 == n2 && listBeq (fun x y => go (.expr x y)) as1 as2)
        bf3 bf2 bf1 bf4 bf3 bf3 bf2 bf2 bf4 bf4 bf2 bf0 bf0 bf1 bf1 bf2 bf1 bf2 bf2 bf2 bf3 bf1
        bf1)
    (fun l1 o1 r1 =>
      @CppStmt.casesOn (fun _ => Bool) b
        bf0 bf1 bf3 bf3 bf4 bf3
        (fun l2 o2 r2 => go (.lval l1 l2) && optBeq BinOp.beq o1 o2 && go (.expr r1 r2)) bf2 bf1
        bf4 bf3 bf3 bf2 bf2 bf4 bf4 bf2 bf0 bf0 bf1 bf1 bf2 bf1 bf2 bf2 bf2 bf3 bf1 bf1)
    (fun l1 i1 =>
      @CppStmt.casesOn (fun _ => Bool) b
        bf0 bf1 bf3 bf3 bf4 bf3 bf3 (fun l2 i2 => go (.lval l1 l2) && i1 == i2) bf1 bf4 bf3 bf3
        bf2 bf2 bf4 bf4 bf2 bf0 bf0 bf1 bf1 bf2 bf1 bf2 bf2 bf2 bf3 bf1 bf1)
    (fun e1 =>
      @CppStmt.casesOn (fun _ => Bool) b
        bf0 bf1 bf3 bf3 bf4 bf3 bf3 bf2 (fun e2 => go (.expr e1 e2)) bf4 bf3 bf3 bf2 bf2 bf4 bf4
        bf2 bf0 bf0 bf1 bf1 bf2 bf1 bf2 bf2 bf2 bf3 bf1 bf1)
    (fun ls1 f1 g1 as1 =>
      @CppStmt.casesOn (fun _ => Bool) b
        bf0 bf1 bf3 bf3 bf4 bf3 bf3 bf2 bf1
        (fun ls2 f2 g2 as2 =>
        listBeq (fun x y => go (.ct x y)) ls1 ls2 && f1 == f2 && g1 == g2 &&
        listBeq (fun x y => go (.expr x y)) as1 as2)
        bf3 bf3 bf2 bf2 bf4 bf4 bf2 bf0 bf0 bf1 bf1 bf2 bf1 bf2 bf2 bf2 bf3 bf1 bf1)
    (fun c1 t1 e1 =>
      @CppStmt.casesOn (fun _ => Bool) b
        bf0 bf1 bf3 bf3 bf4 bf3 bf3 bf2 bf1 bf4
        (fun c2 t2 e2 =>
        go (.expr c1 c2) && go (.stmt t1 t2) && optBeq (fun x y => go (.stmt x y)) e1 e2)
        bf3 bf2 bf2 bf4 bf4 bf2 bf0 bf0 bf1 bf1 bf2 bf1 bf2 bf2 bf2 bf3 bf1 bf1)
    (fun c1 t1 e1 =>
      @CppStmt.casesOn (fun _ => Bool) b
        bf0 bf1 bf3 bf3 bf4 bf3 bf3 bf2 bf1 bf4 bf3
        (fun c2 t2 e2 =>
        go (.expr c1 c2) && go (.stmt t1 t2) && optBeq (fun x y => go (.stmt x y)) e1 e2)
        bf2 bf2 bf4 bf4 bf2 bf0 bf0 bf1 bf1 bf2 bf1 bf2 bf2 bf2 bf3 bf1 bf1)
    (fun c1 bd1 =>
      @CppStmt.casesOn (fun _ => Bool) b
        bf0 bf1 bf3 bf3 bf4 bf3 bf3 bf2 bf1 bf4 bf3 bf3
        (fun c2 bd2 => go (.expr c1 c2) && go (.stmt bd1 bd2)) bf2 bf4 bf4 bf2 bf0 bf0 bf1 bf1
        bf2 bf1 bf2 bf2 bf2 bf3 bf1 bf1)
    (fun bd1 c1 =>
      @CppStmt.casesOn (fun _ => Bool) b
        bf0 bf1 bf3 bf3 bf4 bf3 bf3 bf2 bf1 bf4 bf3 bf3 bf2
        (fun bd2 c2 => go (.stmt bd1 bd2) && go (.expr c1 c2)) bf4 bf4 bf2 bf0 bf0 bf1 bf1 bf2
        bf1 bf2 bf2 bf2 bf3 bf1 bf1)
    (fun i1 c1 s1 bd1 =>
      @CppStmt.casesOn (fun _ => Bool) b
        bf0 bf1 bf3 bf3 bf4 bf3 bf3 bf2 bf1 bf4 bf3 bf3 bf2 bf2
        (fun i2 c2 s2 bd2 =>
        optBeq (fun x y => go (.stmt x y)) i1 i2 &&
        optBeq (fun x y => go (.expr x y)) c1 c2 &&
        optBeq (fun x y => go (.stmt x y)) s1 s2 && go (.stmt bd1 bd2))
        bf4 bf2 bf0 bf0 bf1 bf1 bf2 bf1 bf2 bf2 bf2 bf3 bf1 bf1)
    (fun t1 v1 r1 bd1 =>
      @CppStmt.casesOn (fun _ => Bool) b
        bf0 bf1 bf3 bf3 bf4 bf3 bf3 bf2 bf1 bf4 bf3 bf3 bf2 bf2 bf4
        (fun t2 v2 r2 bd2 =>
        go (.qt t1 t2) && v1 == v2 && go (.expr r1 r2) && go (.stmt bd1 bd2))
        bf2 bf0 bf0 bf1 bf1 bf2 bf1 bf2 bf2 bf2 bf3 bf1 bf1)
    (fun sc1 as1 =>
      @CppStmt.casesOn (fun _ => Bool) b
        bf0 bf1 bf3 bf3 bf4 bf3 bf3 bf2 bf1 bf4 bf3 bf3 bf2 bf2 bf4 bf4
        (fun sc2 as2 => go (.expr sc1 sc2) && listBeq (fun x y => go (.arm x y)) as1 as2) bf0 bf0
        bf1 bf1 bf2 bf1 bf2 bf2 bf2 bf3 bf1 bf1)
    (@CppStmt.casesOn (fun _ => Bool) b
        bf0 bf1 bf3 bf3 bf4 bf3 bf3 bf2 bf1 bf4 bf3 bf3 bf2 bf2 bf4 bf4 bf2 (true) bf0 bf1 bf1
        bf2 bf1 bf2 bf2 bf2 bf3 bf1 bf1)
    (@CppStmt.casesOn (fun _ => Bool) b
        bf0 bf1 bf3 bf3 bf4 bf3 bf3 bf2 bf1 bf4 bf3 bf3 bf2 bf2 bf4 bf4 bf2 bf0 (true) bf1 bf1
        bf2 bf1 bf2 bf2 bf2 bf3 bf1 bf1)
    (fun vs1 =>
      @CppStmt.casesOn (fun _ => Bool) b
        bf0 bf1 bf3 bf3 bf4 bf3 bf3 bf2 bf1 bf4 bf3 bf3 bf2 bf2 bf4 bf4 bf2 bf0 bf0
        (fun vs2 => listBeq (fun x y => go (.expr x y)) vs1 vs2) bf1 bf2 bf1 bf2 bf2 bf2 bf3 bf1
        bf1)
    (fun l1 =>
      @CppStmt.casesOn (fun _ => Bool) b
        bf0 bf1 bf3 bf3 bf4 bf3 bf3 bf2 bf1 bf4 bf3 bf3 bf2 bf2 bf4 bf4 bf2 bf0 bf0 bf1
        (fun l2 => l1 == l2) bf2 bf1 bf2 bf2 bf2 bf3 bf1 bf1)
    (fun l1 s1 =>
      @CppStmt.casesOn (fun _ => Bool) b
        bf0 bf1 bf3 bf3 bf4 bf3 bf3 bf2 bf1 bf4 bf3 bf3 bf2 bf2 bf4 bf4 bf2 bf0 bf0 bf1 bf1
        (fun l2 s2 => l1 == l2 && go (.stmt s1 s2)) bf1 bf2 bf2 bf2 bf3 bf1 bf1)
    (fun c1 =>
      @CppStmt.casesOn (fun _ => Bool) b
        bf0 bf1 bf3 bf3 bf4 bf3 bf3 bf2 bf1 bf4 bf3 bf3 bf2 bf2 bf4 bf4 bf2 bf0 bf0 bf1 bf1 bf2
        (fun c2 => go (.expr c1 c2)) bf2 bf2 bf2 bf3 bf1 bf1)
    (fun c1 l1 =>
      @CppStmt.casesOn (fun _ => Bool) b
        bf0 bf1 bf3 bf3 bf4 bf3 bf3 bf2 bf1 bf4 bf3 bf3 bf2 bf2 bf4 bf4 bf2 bf0 bf0 bf1 bf1 bf2
        bf1 (fun c2 l2 => go (.expr c1 c2) && l1 == l2) bf2 bf2 bf3 bf1 bf1)
    (fun c1 l1 =>
      @CppStmt.casesOn (fun _ => Bool) b
        bf0 bf1 bf3 bf3 bf4 bf3 bf3 bf2 bf1 bf4 bf3 bf3 bf2 bf2 bf4 bf4 bf2 bf0 bf0 bf1 bf1 bf2
        bf1 bf2 (fun c2 l2 => go (.expr c1 c2) && l1 == l2) bf2 bf3 bf1 bf1)
    (fun c1 m1 =>
      @CppStmt.casesOn (fun _ => Bool) b
        bf0 bf1 bf3 bf3 bf4 bf3 bf3 bf2 bf1 bf4 bf3 bf3 bf2 bf2 bf4 bf4 bf2 bf0 bf0 bf1 bf1 bf2
        bf1 bf2 bf2 (fun c2 m2 => go (.expr c1 c2) && m1 == m2) bf3 bf1 bf1)
    (fun t1 v1 e1 =>
      @CppStmt.casesOn (fun _ => Bool) b
        bf0 bf1 bf3 bf3 bf4 bf3 bf3 bf2 bf1 bf4 bf3 bf3 bf2 bf2 bf4 bf4 bf2 bf0 bf0 bf1 bf1 bf2
        bf1 bf2 bf2 bf2 (fun t2 v2 e2 => go (.qt t1 t2) && v1 == v2 && go (.expr e1 e2)) bf1 bf1)
    (fun e1 =>
      @CppStmt.casesOn (fun _ => Bool) b
        bf0 bf1 bf3 bf3 bf4 bf3 bf3 bf2 bf1 bf4 bf3 bf3 bf2 bf2 bf4 bf4 bf2 bf0 bf0 bf1 bf1 bf2
        bf1 bf2 bf2 bf2 bf3 (fun e2 => go (.expr e1 e2)) bf1)
    (fun u1 =>
      @CppStmt.casesOn (fun _ => Bool) b
        bf0 bf1 bf3 bf3 bf4 bf3 bf3 bf2 bf1 bf4 bf3 bf3 bf2 bf2 bf4 bf4 bf2 bf0 bf0 bf1 bf1 bf2
        bf1 bf2 bf2 bf2 bf3 bf1 (fun u2 => go (.udecl u1 u2)))

private def beqItemGo : Nat → BeqItem → Bool
  | 0, _ => false
  | fuel + 1, item =>
    let go := beqItemGo fuel
    BeqItem.casesOn item
      (beqCppTypeBody go)
      (fun a b => a.isConst == b.isConst && go (.ty a.ty b.ty))
      (fun a b =>
        a.name == b.name && go (.qt a.ty b.ty) && a.bitWidth == b.bitWidth &&
        optBeq (fun x y => go (.expr x y)) a.bitWidthExpr b.bitWidthExpr &&
        Access.beq a.access b.access && a.isMutable == b.isMutable)
      (fun a b =>
        TemplateArg.casesOn a
          (fun t1 => TemplateArg.casesOn b (fun t2 => go (.qt t1 t2)) bf1 bf1 bf1)
          (fun e1 => TemplateArg.casesOn b bf1 (fun e2 => go (.expr e1 e2)) bf1 bf1)
          (fun t1 => TemplateArg.casesOn b bf1 bf1 (fun t2 => go (.qt t1 t2)) bf1)
          (fun e1 => TemplateArg.casesOn b bf1 bf1 bf1 (fun e2 => go (.expr e1 e2))))
      (fun a b =>
        UsingDecl.casesOn a
          (fun p1 g1 => UsingDecl.casesOn b (fun p2 g2 => p1 == p2 && g1 == g2) bf2 bf2)
          (fun p1 g1 => UsingDecl.casesOn b bf2 (fun p2 g2 => p1 == p2 && g1 == g2) bf2)
          (fun n1 t1 => UsingDecl.casesOn b bf2 bf2 (fun n2 t2 => n1 == n2 && go (.qt t1 t2))))
      (fun a b =>
        LambdaCapture.casesOn a
          (LambdaCapture.casesOn b true bf1 bf1 bf2 bf2)
          (fun n1 => LambdaCapture.casesOn b bf0 (fun n2 => n1 == n2) bf1 bf2 bf2)
          (fun n1 => LambdaCapture.casesOn b bf0 bf1 (fun n2 => n1 == n2) bf2 bf2)
          (fun n1 e1 =>
            LambdaCapture.casesOn b bf0 bf1 bf1 (fun n2 e2 => n1 == n2 && go (.expr e1 e2)) bf2)
          (fun n1 e1 =>
            LambdaCapture.casesOn b bf0 bf1 bf1 bf2 (fun n2 e2 => n1 == n2 && go (.expr e1 e2))))
      (fun a b =>
        go (.qt a.ty b.ty) && a.name == b.name &&
        optBeq (fun x y => go (.expr x y)) a.defaultVal b.defaultVal && a.isPack == b.isPack)
      (beqCppExprBody go)
      (fun a b =>
        CppLVal.casesOn a
          (fun n1 => CppLVal.casesOn b (fun n2 => n1 == n2) bf1 bf2 bf2 bf2 bf2)
          (fun p1 => CppLVal.casesOn b bf1 (fun p2 => go (.expr p1 p2)) bf2 bf2 bf2 bf2)
          (fun p1 fld1 =>
            CppLVal.casesOn b bf1 bf1 (fun p2 fld2 => go (.expr p1 p2) && fld1 == fld2) bf2 bf2 bf2)
          (fun x1 i1 =>
            CppLVal.casesOn b bf1 bf1 bf2
              (fun x2 i2 => go (.expr x1 x2) && go (.expr i1 i2)) bf2 bf2)
          (fun b1 fld1 =>
            CppLVal.casesOn b bf1 bf1 bf2 bf2
              (fun b2 fld2 => go (.lval b1 b2) && fld1 == fld2) bf2)
          (fun b1 fld1 =>
            CppLVal.casesOn b bf1 bf1 bf2 bf2 bf2
              (fun b2 fld2 => go (.expr b1 b2) && fld1 == fld2)))
      (fun a b =>
        CppInitVal.casesOn a
          (fun e1 => CppInitVal.casesOn b (fun e2 => go (.expr e1 e2)) bf0 bf1)
          (CppInitVal.casesOn b bf1 true bf1)
          (fun as1 =>
            CppInitVal.casesOn b bf1 bf0 (fun as2 => listBeq (fun x y => go (.expr x y)) as1 as2)))
      (fun a b =>
        CppCallTarget.casesOn a
          (fun t1 n1 =>
            CppCallTarget.casesOn b (fun t2 n2 => go (.qt t1 t2) && n1 == n2) bf1 bf0)
          (fun l1 => CppCallTarget.casesOn b bf2 (fun l2 => go (.lval l1 l2)) bf0)
          (CppCallTarget.casesOn b bf2 bf1 true))
      (fun a b =>
        listBeq (fun x y => go (.expr x y)) a.vals b.vals && a.hasDefault == b.hasDefault &&
        listBeq (fun x y => go (.stmt x y)) a.body b.body)
      (beqCppStmtBody go)

public def CppType.beq (a b : CppType) : Bool := beqItemGo 65536 (.ty a b)
public def QualType.beq (a b : QualType) : Bool := beqItemGo 65536 (.qt a b)
public def CppFieldDecl.beq (a b : CppFieldDecl) : Bool := beqItemGo 65536 (.fld a b)
public def TemplateArg.beq (a b : TemplateArg) : Bool := beqItemGo 65536 (.targ a b)
public def UsingDecl.beq (a b : UsingDecl) : Bool := beqItemGo 65536 (.udecl a b)
public def LambdaCapture.beq (a b : LambdaCapture) : Bool := beqItemGo 65536 (.cap a b)
public def ParamDecl.beq (a b : ParamDecl) : Bool := beqItemGo 65536 (.param a b)
public def CppExpr.beq (a b : CppExpr) : Bool := beqItemGo 65536 (.expr a b)
public def CppLVal.beq (a b : CppLVal) : Bool := beqItemGo 65536 (.lval a b)
public def CppInitVal.beq (a b : CppInitVal) : Bool := beqItemGo 65536 (.init a b)
public def CppCallTarget.beq (a b : CppCallTarget) : Bool := beqItemGo 65536 (.ct a b)
public def CppSwitchArm.beq (a b : CppSwitchArm) : Bool := beqItemGo 65536 (.arm a b)
public def CppStmt.beq (a b : CppStmt) : Bool := beqItemGo 65536 (.stmt a b)

public instance instBEqCppType : BEq CppType := ⟨CppType.beq⟩
public instance instBEqQualType : BEq QualType := ⟨QualType.beq⟩
public instance instBEqCppFieldDecl : BEq CppFieldDecl := ⟨CppFieldDecl.beq⟩
public instance instBEqTemplateArg : BEq TemplateArg := ⟨TemplateArg.beq⟩
public instance instBEqUsingDecl : BEq UsingDecl := ⟨UsingDecl.beq⟩
public instance instBEqLambdaCapture : BEq LambdaCapture := ⟨LambdaCapture.beq⟩
public instance instBEqParamDecl : BEq ParamDecl := ⟨ParamDecl.beq⟩
public instance instBEqCppExpr : BEq CppExpr := ⟨CppExpr.beq⟩
public instance instBEqCppLVal : BEq CppLVal := ⟨CppLVal.beq⟩
public instance instBEqCppInitVal : BEq CppInitVal := ⟨CppInitVal.beq⟩
public instance instBEqCppCallTarget : BEq CppCallTarget := ⟨CppCallTarget.beq⟩
public instance instBEqCppSwitchArm : BEq CppSwitchArm := ⟨CppSwitchArm.beq⟩
public instance instBEqCppStmt : BEq CppStmt := ⟨CppStmt.beq⟩

public def TemplateParam.beq (a b : TemplateParam) : Bool :=
  TemplateParam.casesOn a
    (fun n1 d1 =>
      TemplateParam.casesOn b (fun n2 d2 => n1 == n2 && optBeq QualType.beq d1 d2) bf3 bf1 bf2)
    (fun t1 n1 d1 =>
      TemplateParam.casesOn b bf2
        (fun t2 n2 d2 => QualType.beq t1 t2 && n1 == n2 && optBeq CppExpr.beq d1 d2) bf1 bf2)
    (fun n1 => TemplateParam.casesOn b bf2 bf3 (fun n2 => n1 == n2) bf2)
    (fun t1 n1 =>
      TemplateParam.casesOn b bf2 bf3 bf1 (fun t2 n2 => QualType.beq t1 t2 && n1 == n2))

public def MemberInit.beq (a b : MemberInit) : Bool :=
  a.fieldName == b.fieldName && listBeq CppExpr.beq a.args b.args

public def CtorDecl.beq (a b : CtorDecl) : Bool :=
  a.className == b.className && listBeq ParamDecl.beq a.params b.params &&
  listBeq MemberInit.beq a.inits b.inits && optBeq (listBeq CppStmt.beq) a.body b.body &&
  Access.beq a.access b.access && a.isExplicit == b.isExplicit && a.isInline == b.isInline &&
  CppInlineAttr.beq a.inlineAttr b.inlineAttr && a.isDeleted == b.isDeleted &&
  a.isDefaulted == b.isDefaulted

public def DtorDecl.beq (a b : DtorDecl) : Bool :=
  a.className == b.className && optBeq (listBeq CppStmt.beq) a.body b.body &&
  Access.beq a.access b.access && a.isInline == b.isInline &&
  CppInlineAttr.beq a.inlineAttr b.inlineAttr && a.isDefaulted == b.isDefaulted &&
  a.isVirtual == b.isVirtual && a.isOverride == b.isOverride && a.isFinal == b.isFinal &&
  a.isPureVirtual == b.isPureVirtual

public def MethodDecl.beq (a b : MethodDecl) : Bool :=
  a.name == b.name && QualType.beq a.retTy b.retTy && listBeq ParamDecl.beq a.params b.params &&
  optBeq (listBeq CppStmt.beq) a.body b.body && Access.beq a.access b.access &&
  a.isConst == b.isConst && a.isStatic == b.isStatic && a.isInline == b.isInline &&
  CppInlineAttr.beq a.inlineAttr b.inlineAttr && a.isConstexpr == b.isConstexpr &&
  a.isDeleted == b.isDeleted && a.isVirtual == b.isVirtual && a.isOverride == b.isOverride &&
  a.isFinal == b.isFinal && a.isPureVirtual == b.isPureVirtual &&
  listBeq C0Pragma.beq a.pragmas b.pragmas

public def AssignOpDecl.beq (a b : AssignOpDecl) : Bool :=
  a.className == b.className && QualType.beq a.retTy b.retTy &&
  ParamDecl.beq a.param b.param && optBeq (listBeq CppStmt.beq) a.body b.body &&
  Access.beq a.access b.access && a.isInline == b.isInline &&
  a.isDeleted == b.isDeleted && a.isDefaulted == b.isDefaulted

public def OperatorDecl.beq (a b : OperatorDecl) : Bool :=
  OverloadOp.beq a.op b.op && a.qualClass == b.qualClass && QualType.beq a.retTy b.retTy &&
  listBeq ParamDecl.beq a.params b.params && optBeq (listBeq CppStmt.beq) a.body b.body &&
  Access.beq a.access b.access && a.isConst == b.isConst && a.isStatic == b.isStatic &&
  a.isInline == b.isInline && CppInlineAttr.beq a.inlineAttr b.inlineAttr &&
  a.isExplicit == b.isExplicit

public def ConstexprDecl.beq (a b : ConstexprDecl) : Bool :=
  a.name == b.name && QualType.beq a.ty b.ty && CppExpr.beq a.init b.init &&
  Access.beq a.access b.access && a.isStatic == b.isStatic

public def BaseSpec.beq (a b : BaseSpec) : Bool :=
  optBeq Access.beq a.access b.access && a.isVirtual == b.isVirtual &&
  a.basePath == b.basePath && a.isGlobal == b.isGlobal

public def EnumItem.beq (a b : EnumItem) : Bool :=
  a.name == b.name && optBeq CppExpr.beq a.val b.val

public def EnumClassDecl.beq (a b : EnumClassDecl) : Bool :=
  a.name == b.name && a.isScoped == b.isScoped && optBeq QualType.beq a.baseTy b.baseTy &&
  listBeq EnumItem.beq a.items b.items

public def FnDecl.beq (a b : FnDecl) : Bool :=
  a.name == b.name && a.qualClass == b.qualClass && a.isStatic == b.isStatic &&
  a.isInline == b.isInline && CppInlineAttr.beq a.inlineAttr b.inlineAttr &&
  a.isExternC == b.isExternC && a.isConstMethod == b.isConstMethod &&
  a.isConstexpr == b.isConstexpr && a.isDeleted == b.isDeleted &&
  QualType.beq a.retTy b.retTy && listBeq ParamDecl.beq a.params b.params &&
  optBeq (listBeq CppStmt.beq) a.body b.body && listBeq C0Pragma.beq a.pragmas b.pragmas

public def CppConstTableDecl.beq (a b : CppConstTableDecl) : Bool :=
  QualType.beq a.elemTy b.elemTy && a.name == b.name &&
  optBeq CppExpr.beq a.lenExpr b.lenExpr && listBeq CppExpr.beq a.init b.init &&
  a.strInit == b.strInit && a.isStatic == b.isStatic

public instance instBEqTemplateParam : BEq TemplateParam := ⟨TemplateParam.beq⟩
public instance instBEqMemberInit : BEq MemberInit := ⟨MemberInit.beq⟩
public instance instBEqCtorDecl : BEq CtorDecl := ⟨CtorDecl.beq⟩
public instance instBEqDtorDecl : BEq DtorDecl := ⟨DtorDecl.beq⟩
public instance instBEqMethodDecl : BEq MethodDecl := ⟨MethodDecl.beq⟩
public instance instBEqAssignOpDecl : BEq AssignOpDecl := ⟨AssignOpDecl.beq⟩
public instance instBEqOperatorDecl : BEq OperatorDecl := ⟨OperatorDecl.beq⟩
public instance instBEqConstexprDecl : BEq ConstexprDecl := ⟨ConstexprDecl.beq⟩
public instance instBEqBaseSpec : BEq BaseSpec := ⟨BaseSpec.beq⟩
public instance instBEqEnumItem : BEq EnumItem := ⟨EnumItem.beq⟩
public instance instBEqEnumClassDecl : BEq EnumClassDecl := ⟨EnumClassDecl.beq⟩
public instance instBEqFnDecl : BEq FnDecl := ⟨FnDecl.beq⟩
public instance instBEqCppConstTableDecl : BEq CppConstTableDecl := ⟨CppConstTableDecl.beq⟩

private def beqClassDeclBody (goD : CppDecl → CppDecl → Bool) (a b : ClassDecl) : Bool :=
  a.name == b.name && a.isClass == b.isClass && a.isUnion == b.isUnion &&
  a.isFinal == b.isFinal && listBeq BaseSpec.beq a.bases b.bases &&
  a.baseClass == b.baseClass &&
  optBeq (listBeq TemplateArg.beq) a.baseTemplateArgs b.baseTemplateArgs &&
  a.inheritBaseCtors == b.inheritBaseCtors &&
  listBeq CppFieldDecl.beq a.fields b.fields &&
  listBeq (pairBeq (· == ·) CppExpr.beq) a.fieldDefaults b.fieldDefaults &&
  listBeq CtorDecl.beq a.ctors b.ctors && optBeq DtorDecl.beq a.dtor b.dtor &&
  listBeq MethodDecl.beq a.methods b.methods &&
  listBeq (pairBeq (listBeq TemplateParam.beq) MethodDecl.beq)
    a.templateMethods b.templateMethods &&
  listBeq AssignOpDecl.beq a.assignOps b.assignOps &&
  listBeq OperatorDecl.beq a.operators b.operators &&
  listBeq ConstexprDecl.beq a.consts b.consts &&
  listBeq (pairBeq (· == ·) QualType.beq) a.typeAliases b.typeAliases &&
  listBeq goD a.nestedDecls b.nestedDecls &&
  listBeq (pairBeq CppExpr.beq (· == ·)) a.staticAsserts b.staticAsserts &&
  a.isForwardDecl == b.isForwardDecl && a.isLambdaClosure == b.isLambdaClosure &&
  a.hasLocalRefCapture == b.hasLocalRefCapture && a.friendOfClass == b.friendOfClass

private def beqCppDeclBody (goC : ClassDecl → ClassDecl → Bool) (goD : CppDecl → CppDecl → Bool)
    (a b : CppDecl) : Bool :=
  @CppDecl.casesOn (fun _ => Bool) a
    (fun p1 ds1 =>
      @CppDecl.casesOn (fun _ => Bool) b
        (fun p2 ds2 => p1 == p2 && listBeq goD ds1 ds2) bf1 bf1 bf2 bf1 bf1 bf1 bf1 bf1 bf2 bf2
        bf2 bf1 bf2 bf1 bf3 bf3 bf3 bf3 bf4 bf4 bf4 bf4)
    (fun ds1 =>
      @CppDecl.casesOn (fun _ => Bool) b
        bf2 (fun ds2 => listBeq goD ds1 ds2) bf1 bf2 bf1 bf1 bf1 bf1 bf1 bf2 bf2 bf2 bf1 bf2 bf1
        bf3 bf3 bf3 bf3 bf4 bf4 bf4 bf4)
    (fun u1 =>
      @CppDecl.casesOn (fun _ => Bool) b
        bf2 bf1 (fun u2 => UsingDecl.beq u1 u2) bf2 bf1 bf1 bf1 bf1 bf1 bf2 bf2 bf2 bf1 bf2 bf1
        bf3 bf3 bf3 bf3 bf4 bf4 bf4 bf4)
    (fun n1 t1 =>
      @CppDecl.casesOn (fun _ => Bool) b
        bf2 bf1 bf1 (fun n2 t2 => n1 == n2 && QualType.beq t1 t2) bf1 bf1 bf1 bf1 bf1 bf2 bf2 bf2
        bf1 bf2 bf1 bf3 bf3 bf3 bf3 bf4 bf4 bf4 bf4)
    (fun c1 =>
      @CppDecl.casesOn (fun _ => Bool) b
        bf2 bf1 bf1 bf2 (fun c2 => goC c1 c2) bf1 bf1 bf1 bf1 bf2 bf2 bf2 bf1 bf2 bf1 bf3 bf3 bf3
        bf3 bf4 bf4 bf4 bf4)
    (fun e1 =>
      @CppDecl.casesOn (fun _ => Bool) b
        bf2 bf1 bf1 bf2 bf1 (fun e2 => EnumClassDecl.beq e1 e2) bf1 bf1 bf1 bf2 bf2 bf2 bf1 bf2
        bf1 bf3 bf3 bf3 bf3 bf4 bf4 bf4 bf4)
    (fun c1 =>
      @CppDecl.casesOn (fun _ => Bool) b
        bf2 bf1 bf1 bf2 bf1 bf1 (fun c2 => ConstexprDecl.beq c1 c2) bf1 bf1 bf2 bf2 bf2 bf1 bf2
        bf1 bf3 bf3 bf3 bf3 bf4 bf4 bf4 bf4)
    (fun f1 =>
      @CppDecl.casesOn (fun _ => Bool) b
        bf2 bf1 bf1 bf2 bf1 bf1 bf1 (fun f2 => FnDecl.beq f1 f2) bf1 bf2 bf2 bf2 bf1 bf2 bf1 bf3
        bf3 bf3 bf3 bf4 bf4 bf4 bf4)
    (fun o1 =>
      @CppDecl.casesOn (fun _ => Bool) b
        bf2 bf1 bf1 bf2 bf1 bf1 bf1 bf1 (fun o2 => OperatorDecl.beq o1 o2) bf2 bf2 bf2 bf1 bf2
        bf1 bf3 bf3 bf3 bf3 bf4 bf4 bf4 bf4)
    (fun q1 c1 =>
      @CppDecl.casesOn (fun _ => Bool) b
        bf2 bf1 bf1 bf2 bf1 bf1 bf1 bf1 bf1 (fun q2 c2 => q1 == q2 && CtorDecl.beq c1 c2) bf2 bf2
        bf1 bf2 bf1 bf3 bf3 bf3 bf3 bf4 bf4 bf4 bf4)
    (fun q1 d1 =>
      @CppDecl.casesOn (fun _ => Bool) b
        bf2 bf1 bf1 bf2 bf1 bf1 bf1 bf1 bf1 bf2 (fun q2 d2 => q1 == q2 && DtorDecl.beq d1 d2) bf2
        bf1 bf2 bf1 bf3 bf3 bf3 bf3 bf4 bf4 bf4 bf4)
    (fun q1 o1 =>
      @CppDecl.casesOn (fun _ => Bool) b
        bf2 bf1 bf1 bf2 bf1 bf1 bf1 bf1 bf1 bf2 bf2
        (fun q2 o2 => q1 == q2 && AssignOpDecl.beq o1 o2) bf1 bf2 bf1 bf3 bf3 bf3 bf3 bf4 bf4 bf4
        bf4)
    (fun t1 =>
      @CppDecl.casesOn (fun _ => Bool) b
        bf2 bf1 bf1 bf2 bf1 bf1 bf1 bf1 bf1 bf2 bf2 bf2 (fun t2 => CppConstTableDecl.beq t1 t2)
        bf2 bf1 bf3 bf3 bf3 bf3 bf4 bf4 bf4 bf4)
    (fun c1 m1 =>
      @CppDecl.casesOn (fun _ => Bool) b
        bf2 bf1 bf1 bf2 bf1 bf1 bf1 bf1 bf1 bf2 bf2 bf2 bf1
        (fun c2 m2 => CppExpr.beq c1 c2 && m1 == m2) bf1 bf3 bf3 bf3 bf3 bf4 bf4 bf4 bf4)
    (fun p1 =>
      @CppDecl.casesOn (fun _ => Bool) b
        bf2 bf1 bf1 bf2 bf1 bf1 bf1 bf1 bf1 bf2 bf2 bf2 bf1 bf2 (fun p2 => C0Pragma.beq p1 p2)
        bf3 bf3 bf3 bf3 bf4 bf4 bf4 bf4)
    (fun ps1 sp1 c1 =>
      @CppDecl.casesOn (fun _ => Bool) b
        bf2 bf1 bf1 bf2 bf1 bf1 bf1 bf1 bf1 bf2 bf2 bf2 bf1 bf2 bf1
        (fun ps2 sp2 c2 =>
        listBeq TemplateParam.beq ps1 ps2 && optBeq (listBeq TemplateArg.beq) sp1 sp2 &&
        goC c1 c2)
        bf3 bf3 bf3 bf4 bf4 bf4 bf4)
    (fun ps1 sp1 f1 =>
      @CppDecl.casesOn (fun _ => Bool) b
        bf2 bf1 bf1 bf2 bf1 bf1 bf1 bf1 bf1 bf2 bf2 bf2 bf1 bf2 bf1 bf3
        (fun ps2 sp2 f2 =>
        listBeq TemplateParam.beq ps1 ps2 && optBeq (listBeq TemplateArg.beq) sp1 sp2 &&
        FnDecl.beq f1 f2)
        bf3 bf3 bf4 bf4 bf4 bf4)
    (fun ps1 n1 t1 =>
      @CppDecl.casesOn (fun _ => Bool) b
        bf2 bf1 bf1 bf2 bf1 bf1 bf1 bf1 bf1 bf2 bf2 bf2 bf1 bf2 bf1 bf3 bf3
        (fun ps2 n2 t2 =>
        listBeq TemplateParam.beq ps1 ps2 && n1 == n2 && QualType.beq t1 t2)
        bf3 bf4 bf4 bf4 bf4)
    (fun ps1 ca1 o1 =>
      @CppDecl.casesOn (fun _ => Bool) b
        bf2 bf1 bf1 bf2 bf1 bf1 bf1 bf1 bf1 bf2 bf2 bf2 bf1 bf2 bf1 bf3 bf3 bf3
        (fun ps2 ca2 o2 =>
        listBeq TemplateParam.beq ps1 ps2 && optBeq (listBeq TemplateArg.beq) ca1 ca2 &&
        OperatorDecl.beq o1 o2)
        bf4 bf4 bf4 bf4)
    (fun ps1 q1 ca1 c1 =>
      @CppDecl.casesOn (fun _ => Bool) b
        bf2 bf1 bf1 bf2 bf1 bf1 bf1 bf1 bf1 bf2 bf2 bf2 bf1 bf2 bf1 bf3 bf3 bf3 bf3
        (fun ps2 q2 ca2 c2 =>
        listBeq TemplateParam.beq ps1 ps2 && q1 == q2 &&
        listBeq TemplateArg.beq ca1 ca2 && CtorDecl.beq c1 c2)
        bf4 bf4 bf4)
    (fun ps1 q1 ca1 d1 =>
      @CppDecl.casesOn (fun _ => Bool) b
        bf2 bf1 bf1 bf2 bf1 bf1 bf1 bf1 bf1 bf2 bf2 bf2 bf1 bf2 bf1 bf3 bf3 bf3 bf3 bf4
        (fun ps2 q2 ca2 d2 =>
        listBeq TemplateParam.beq ps1 ps2 && q1 == q2 &&
        listBeq TemplateArg.beq ca1 ca2 && DtorDecl.beq d1 d2)
        bf4 bf4)
    (fun ps1 q1 ca1 o1 =>
      @CppDecl.casesOn (fun _ => Bool) b
        bf2 bf1 bf1 bf2 bf1 bf1 bf1 bf1 bf1 bf2 bf2 bf2 bf1 bf2 bf1 bf3 bf3 bf3 bf3 bf4 bf4
        (fun ps2 q2 ca2 o2 =>
        listBeq TemplateParam.beq ps1 ps2 && q1 == q2 &&
        listBeq TemplateArg.beq ca1 ca2 && AssignOpDecl.beq o1 o2)
        bf4)
    (fun p1 g1 a1 fn1 =>
      @CppDecl.casesOn (fun _ => Bool) b
        bf2 bf1 bf1 bf2 bf1 bf1 bf1 bf1 bf1 bf2 bf2 bf2 bf1 bf2 bf1 bf3 bf3 bf3 bf3 bf4 bf4 bf4
        (fun p2 g2 a2 fn2 =>
        p1 == p2 && g1 == g2 && listBeq TemplateArg.beq a1 a2 && fn1 == fn2))

private def beqCppDeclGo : Nat → CppDecl → CppDecl → Bool
  | 0, _, _ => false
  | fuel + 1, a, b =>
    let goD := beqCppDeclGo fuel
    beqCppDeclBody (beqClassDeclBody goD) goD a b

public def ClassDecl.beq (a b : ClassDecl) : Bool := beqClassDeclBody (beqCppDeclGo 65536) a b
public def CppDecl.beq (a b : CppDecl) : Bool := beqCppDeclGo 65536 a b
public def CppUnit.beq (a b : CppUnit) : Bool := listBeq CppDecl.beq a.decls b.decls

public instance instBEqClassDecl : BEq ClassDecl := ⟨ClassDecl.beq⟩
public instance instBEqCppDecl : BEq CppDecl := ⟨CppDecl.beq⟩
public instance instBEqCppUnit : BEq CppUnit := ⟨CppUnit.beq⟩

private def fmtPath (p : List String) (isGlobal : Bool := false) : String :=
  (if isGlobal then "::" else "") ++ String.intercalate "::" p

private def fmtAccess (a : Access) : String :=
  Access.casesOn a "public" "protected" "private"

private def fmtOverloadOp (o : OverloadOp) : String :=
  OverloadOp.casesOn o "==" "!=" "<" "<=" ">" ">=" "+" "-" "*" "/" "%" "&" "|" "^"
    "<<" ">>" "[]" "()" "unary-" "unary~" "unary!" "unary*" "->" "bool"

private def fmtFoldKind (k : FoldKind) : String :=
  FoldKind.casesOn k "unaryLeft" "unaryRight" "binary"

private def fmtInlineAttr (a : CppInlineAttr) : String :=
  CppInlineAttr.casesOn a "auto" "inline" "noinline" "always_inline" "cold"

private def fmtDefaultCap (c : LambdaDefaultCap) : String :=
  LambdaDefaultCap.casesOn c "[]" "[=]" "[&]"

private def joinFmt {α : Type} (f : α → String) (xs : List α) : String :=
  String.intercalate ", " (xs.map f)

private inductive FmtItem : Type
  | ty (x : CppType)
  | qt (x : QualType)
  | targ (x : TemplateArg)
  | expr (x : CppExpr)

private def fmtCppTypeBody (go : FmtItem → String) (ty : CppType) : String :=
  CppType.casesOn ty "void" "bool"
    (fun s b => (if s then "i" else "u") ++ toString b) "f64"
    (fun e => go (.qt e) ++ "*")
    (fun e => go (.qt e) ++ "&")
    (fun e => go (.qt e) ++ "&&")
    (fun e l => s!"{go (.qt e)}[{l.map toString |>.getD ""}]")
    (fun e le => s!"{go (.qt e)}[{go (.expr le)}]")
    (fun p g => fmtPath p g)
    (fun p g => "struct " ++ fmtPath p g)
    (fun p g => "union " ++ fmtPath p g)
    (fun p g => "enum " ++ fmtPath p g)
    (fun p g as tl =>
      let tailS := if tl.isEmpty then "" else "::" ++ String.intercalate "::" tl
      s!"{fmtPath p g}<{joinFmt (fun a => go (.targ a)) as}>{tailS}")
    (fun u fs => (if u then "union{" else "struct{") ++ toString fs.length ++ "}")
    (fun es => s!"tuple<{joinFmt (fun e => go (.qt e)) es}>")
    (fun e => s!"optional<{go (.qt e)}>")
    (fun ok err => s!"expected<{go (.qt ok)}, {go (.qt err)}>")
    (fun e => s!"span<{go (.qt e)}>")
    (fun e => s!"unique_ptr<{go (.qt e)}>")
    (fun e => s!"Array<{go (.qt e)}>")
    (fun e c => s!"inplace_vector<{go (.qt e)}, {c}>")
    (fun e ce => s!"inplace_vector<{go (.qt e)}, {go (.expr ce)}>")
    (fun r ps => s!"fnPtr({joinFmt (fun e => go (.qt e)) ps} -> {go (.qt r)})")
    "auto" "nullptr_t"

private def fmtCppExprBody (go : FmtItem → String) (e : CppExpr) : String :=
  CppExpr.casesOn e
    (fun v _ _ => toString v)
    (fun b => s!"float({b})")
    toString "nullptr" id
    (fun p g => fmtPath p g) "this"
    (fun t x => s!"({go (.qt t)}){go (.expr x)}")
    (fun t x => s!"static_cast<{go (.qt t)}>({go (.expr x)})")
    (fun t x => s!"reinterpret_cast<{go (.qt t)}>({go (.expr x)})")
    (fun t => s!"sizeof({go (.qt t)})")
    (fun x => s!"sizeof({go (.expr x)})")
    (fun t => s!"alignof({go (.qt t)})")
    (fun t f => s!"offsetof({go (.qt t)}, {f})")
    (fun op x => s!"{reprStr op}({go (.expr x)})")
    (fun op l r => s!"{reprStr op}({go (.expr l)}, {go (.expr r)})")
    (fun c t f => s!"({go (.expr c)} ? {go (.expr t)} : {go (.expr f)})")
    (fun x f => s!"{go (.expr x)}.{f}")
    (fun x f => s!"{go (.expr x)}->{f}")
    (fun a i => s!"{go (.expr a)}[{go (.expr i)}]")
    (fun f g as => s!"{fmtPath f g}({joinFmt (fun x => go (.expr x)) as})")
    (fun c as => s!"({go (.expr c)})({joinFmt (fun x => go (.expr x)) as})")
    (fun o m as => s!"{go (.expr o)}.{m}({joinFmt (fun x => go (.expr x)) as})")
    (fun p m as => s!"{go (.expr p)}->{m}({joinFmt (fun x => go (.expr x)) as})")
    (fun t as => s!"{go (.qt t)}({joinFmt (fun x => go (.expr x)) as})")
    (fun x => s!"std::move({go (.expr x)})")
    (fun f ts as =>
      s!"std::{f}<{joinFmt (fun t => go (.qt t)) ts}>({joinFmt (fun x => go (.expr x)) as})")
    (fun _ v => s!"some({go (.expr v)})")
    (fun _ => "nullopt")
    (fun _ _ v? => s!"ok({v?.map (fun x => go (.expr x)) |>.getD ""})")
    (fun _ _ x => s!"err({go (.expr x)})")
    (fun _ p l => s!"span({go (.expr p)}, {go (.expr l)})")
    (fun es => s!"tuple({joinFmt (fun x => go (.expr x)) es})")
    (fun dc cs ps _ _ _ => s!"lambda({fmtDefaultCap dc}, c={cs.length}, p={ps.length})")
    (fun p g ta _ as =>
      s!"{fmtPath p g}<{joinFmt (fun a => go (.targ a)) ta}>({joinFmt (fun x => go (.expr x)) as})")
    (fun p g ta tl =>
      s!"{fmtPath p g}<{joinFmt (fun a => go (.targ a)) ta}>::{String.intercalate "::" tl}")
    (fun o ar m ta as =>
      let sep := if ar then "->" else "."
      s!"{go (.expr o)}{sep}{m}<{joinFmt (fun a => go (.targ a)) ta}>({as.length})")
    (fun n => s!"sizeof...({n})")
    (fun x => go (.expr x) ++ "...")
    (fun k _ l r? =>
      s!"fold({fmtFoldKind k}, {go (.expr l)}, {r?.map (fun x => go (.expr x)) |>.getD "_"})")

private def fmtItemGo : Nat → FmtItem → String
  | 0, _ => "..."
  | fuel + 1, item =>
    let go := fmtItemGo fuel
    FmtItem.casesOn item
      (fmtCppTypeBody go)
      (fun qt => (if qt.isConst then "const " else "") ++ go (.ty qt.ty))
      (fun ta =>
        TemplateArg.casesOn ta
          (fun t => go (.qt t)) (fun e => go (.expr e))
          (fun t => go (.qt t) ++ "...") (fun e => go (.expr e) ++ "..."))
      (fmtCppExprBody go)

private def fmtCppLValGo : Nat → CppLVal → String
  | 0, _ => "..."
  | fuel + 1, lv =>
    CppLVal.casesOn lv id
      (fun p => "*" ++ fmtItemGo 65536 (.expr p))
      (fun p f => fmtItemGo 65536 (.expr p) ++ "->" ++ f)
      (fun a i => s!"{fmtItemGo 65536 (.expr a)}[{fmtItemGo 65536 (.expr i)}]")
      (fun b f => fmtCppLValGo fuel b ++ "." ++ f)
      (fun b f => fmtItemGo 65536 (.expr b) ++ "." ++ f)

private def fmtUsingDecl (u : UsingDecl) : String :=
  UsingDecl.casesOn u
    (fun p g => "using namespace " ++ fmtPath p g)
    (fun p g => "using " ++ fmtPath p g)
    (fun n t => s!"using {n} = {fmtItemGo 65536 (.qt t)}")

private def fmtCppStmt (s : CppStmt) : String :=
  let fq (t : QualType) := fmtItemGo 65536 (.qt t)
  let fe (e : CppExpr) := fmtItemGo 65536 (.expr e)
  CppStmt.casesOn s "empty" (fun ss => s!"block({ss.length})")
    (fun t n _ => s!"decl({fq t} {n})")
    (fun t n _ => s!"autoDecl({fq t} {n})")
    (fun _ _ vs _ => s!"structBind({vs.length})")
    (fun t n as => s!"ctorDecl({fq t} {n}, {as.length})")
    (fun l _ r => s!"assign({fmtCppLValGo 65536 l}, {fe r})")
    (fun l i => s!"incDec({fmtCppLValGo 65536 l}, {i})")
    (fun e => s!"expr({fe e})")
    (fun _ f g _ => s!"call({fmtPath f g})")
    (fun c _ _ => s!"if({fe c})")
    (fun c _ _ => s!"ifConstexpr({fe c})")
    (fun c _ => s!"while({fe c})")
    (fun _ c => s!"doWhile({fe c})")
    (fun _ _ _ _ => "for(...)")
    (fun t v _ _ => s!"rangeFor({fq t} {v})")
    (fun sc as => s!"switch({fe sc}, {as.length})")
    "break" "continue"
    (fun vs => s!"return({vs.length})")
    (fun l => "goto " ++ l)
    (fun l _ => "label " ++ l)
    (fun c => s!"assume({fe c})")
    (fun c l => s!"check({fe c}@{l})")
    (fun c l => s!"assert({fe c}@{l})")
    (fun c m => s!"staticAssert({fe c}, {m})")
    (fun t v _ => s!"try({fq t} {v})")
    (fun e => s!"tryVoid({fe e})")
    fmtUsingDecl

private def fmtCppDecl (d : CppDecl) : String :=
  CppDecl.casesOn d
    (fun p ds => s!"namespace {fmtPath p}({ds.length})")
    (fun ds => s!"externC({ds.length})")
    fmtUsingDecl
    (fun n t => s!"typedef {n} = {fmtItemGo 65536 (.qt t)}")
    (fun c =>
      (if c.isUnion then "union " else if c.isClass then "class " else "struct ") ++ c.name)
    (fun e => "enum " ++ e.name.getD "_")
    (fun c => "constexpr " ++ c.name)
    (fun f => "fn " ++ f.name)
    (fun o => "operator" ++ fmtOverloadOp o.op)
    (fun q _ => "ctor " ++ fmtPath q)
    (fun q _ => "dtor " ++ fmtPath q)
    (fun q _ => "assignOp " ++ fmtPath q)
    (fun t => "constTable " ++ t.name)
    (fun _ m => s!"staticAssert({m})")
    (fun p => s!"pragma({reprStr p})")
    (fun _ _ c => "templateClass " ++ c.name)
    (fun _ _ f => "templateFn " ++ f.name)
    (fun _ n _ => "templateAlias " ++ n)
    (fun _ _ o => "templateOp " ++ fmtOverloadOp o.op)
    (fun _ q _ _ => "templateCtor " ++ fmtPath q)
    (fun _ q _ _ => "templateDtor " ++ fmtPath q)
    (fun _ q _ _ => "templateAssignOp " ++ fmtPath q)
    (fun p g _ _ => "templateInst " ++ fmtPath p g)

public def Access.reprPrec (x : Access) (_ : Nat) : Std.Format := .text (fmtAccess x)
public def OverloadOp.reprPrec (x : OverloadOp) (_ : Nat) : Std.Format := .text (fmtOverloadOp x)
public def FoldOp.reprPrec (x : FoldOp) (_ : Nat) : Std.Format :=
  .text (FoldOp.casesOn x reprStr ",")
public def FoldKind.reprPrec (x : FoldKind) (_ : Nat) : Std.Format := .text (fmtFoldKind x)
public def CppInlineAttr.reprPrec (x : CppInlineAttr) (_ : Nat) : Std.Format :=
  .text (fmtInlineAttr x)
public def LambdaDefaultCap.reprPrec (x : LambdaDefaultCap) (_ : Nat) : Std.Format :=
  .text (fmtDefaultCap x)
public def StructBindVar.reprPrec (x : StructBindVar) (_ : Nat) : Std.Format :=
  .text (if x.isDiscard then "_" else x.name)
public def CppType.reprPrec (x : CppType) (_ : Nat) : Std.Format := .text (fmtItemGo 65536 (.ty x))
public def QualType.reprPrec (x : QualType) (_ : Nat) : Std.Format :=
  .text (fmtItemGo 65536 (.qt x))
public def CppFieldDecl.reprPrec (x : CppFieldDecl) (_ : Nat) : Std.Format :=
  .text s!"{x.name.getD "_"}:{fmtItemGo 65536 (.qt x.ty)}"
public def TemplateArg.reprPrec (x : TemplateArg) (_ : Nat) : Std.Format :=
  .text (fmtItemGo 65536 (.targ x))
public def UsingDecl.reprPrec (x : UsingDecl) (_ : Nat) : Std.Format := .text (fmtUsingDecl x)
public def LambdaCapture.reprPrec (x : LambdaCapture) (_ : Nat) : Std.Format :=
  .text (LambdaCapture.casesOn x "this" id (fun n => "&" ++ n)
    (fun n _ => n ++ "=...") (fun n _ => "&" ++ n ++ "=..."))
public def ParamDecl.reprPrec (x : ParamDecl) (_ : Nat) : Std.Format :=
  .text s!"{fmtItemGo 65536 (.qt x.ty)} {x.name.getD "_"}"
public def CppExpr.reprPrec (x : CppExpr) (_ : Nat) : Std.Format :=
  .text (fmtItemGo 65536 (.expr x))
public def CppLVal.reprPrec (x : CppLVal) (_ : Nat) : Std.Format := .text (fmtCppLValGo 65536 x)
public def CppInitVal.reprPrec (x : CppInitVal) (_ : Nat) : Std.Format :=
  .text (CppInitVal.casesOn x (fun e => fmtItemGo 65536 (.expr e)) "{0}"
    (fun as => s!"({joinFmt (fun e => fmtItemGo 65536 (.expr e)) as})"))
public def CppCallTarget.reprPrec (x : CppCallTarget) (_ : Nat) : Std.Format :=
  .text (CppCallTarget.casesOn x (fun t n => s!"{fmtItemGo 65536 (.qt t)} {n}")
    (fmtCppLValGo 65536) "_")
public def CppSwitchArm.reprPrec (x : CppSwitchArm) (_ : Nat) : Std.Format :=
  .text s!"SwitchArm(vals={x.vals.length}, def={x.hasDefault}, body={x.body.length})"
public def CppStmt.reprPrec (x : CppStmt) (_ : Nat) : Std.Format := .text (fmtCppStmt x)
public def TemplateParam.reprPrec (x : TemplateParam) (_ : Nat) : Std.Format :=
  .text (TemplateParam.casesOn x
    (fun n _ => "typename " ++ n)
    (fun t n _ => s!"{fmtItemGo 65536 (.qt t)} {n}")
    (fun n => "typename... " ++ n)
    (fun t n => s!"{fmtItemGo 65536 (.qt t)}... {n}"))
public def MemberInit.reprPrec (x : MemberInit) (_ : Nat) : Std.Format :=
  .text s!"{x.fieldName}({x.args.length})"
public def CtorDecl.reprPrec (x : CtorDecl) (_ : Nat) : Std.Format :=
  .text s!"Ctor({x.className}, p={x.params.length})"
public def DtorDecl.reprPrec (x : DtorDecl) (_ : Nat) : Std.Format :=
  .text s!"Dtor(~{x.className})"
public def MethodDecl.reprPrec (x : MethodDecl) (_ : Nat) : Std.Format :=
  .text s!"Method({x.name} -> {fmtItemGo 65536 (.qt x.retTy)})"
public def AssignOpDecl.reprPrec (x : AssignOpDecl) (_ : Nat) : Std.Format :=
  .text s!"AssignOp({x.className})"
public def OperatorDecl.reprPrec (x : OperatorDecl) (_ : Nat) : Std.Format :=
  .text s!"Operator({fmtOverloadOp x.op})"
public def ConstexprDecl.reprPrec (x : ConstexprDecl) (_ : Nat) : Std.Format :=
  .text s!"Constexpr({x.name} : {fmtItemGo 65536 (.qt x.ty)})"
public def BaseSpec.reprPrec (x : BaseSpec) (_ : Nat) : Std.Format :=
  .text (fmtPath x.basePath x.isGlobal)
public def EnumItem.reprPrec (x : EnumItem) (_ : Nat) : Std.Format := .text x.name
public def EnumClassDecl.reprPrec (x : EnumClassDecl) (_ : Nat) : Std.Format :=
  .text s!"Enum({x.name.getD "_"}, n={x.items.length})"
public def FnDecl.reprPrec (x : FnDecl) (_ : Nat) : Std.Format :=
  .text s!"Fn({x.name} -> {fmtItemGo 65536 (.qt x.retTy)})"
public def CppConstTableDecl.reprPrec (x : CppConstTableDecl) (_ : Nat) : Std.Format :=
  .text s!"ConstTable({x.name} : {fmtItemGo 65536 (.qt x.elemTy)})"
public def ClassDecl.reprPrec (x : ClassDecl) (_ : Nat) : Std.Format :=
  .text s!"Class({x.name}, f={x.fields.length}, m={x.methods.length})"
public def CppDecl.reprPrec (x : CppDecl) (_ : Nat) : Std.Format := .text (fmtCppDecl x)
public def CppUnit.reprPrec (x : CppUnit) (_ : Nat) : Std.Format :=
  .text s!"CppUnit({joinFmt fmtCppDecl x.decls})"

public instance instReprAccess : Repr Access := ⟨Access.reprPrec⟩
public instance instReprOverloadOp : Repr OverloadOp := ⟨OverloadOp.reprPrec⟩
public instance instReprFoldOp : Repr FoldOp := ⟨FoldOp.reprPrec⟩
public instance instReprFoldKind : Repr FoldKind := ⟨FoldKind.reprPrec⟩
public instance instReprCppInlineAttr : Repr CppInlineAttr := ⟨CppInlineAttr.reprPrec⟩
public instance instReprLambdaDefaultCap : Repr LambdaDefaultCap := ⟨LambdaDefaultCap.reprPrec⟩
public instance instReprStructBindVar : Repr StructBindVar := ⟨StructBindVar.reprPrec⟩
public instance instReprCppType : Repr CppType := ⟨CppType.reprPrec⟩
public instance instReprQualType : Repr QualType := ⟨QualType.reprPrec⟩
public instance instReprCppFieldDecl : Repr CppFieldDecl := ⟨CppFieldDecl.reprPrec⟩
public instance instReprTemplateArg : Repr TemplateArg := ⟨TemplateArg.reprPrec⟩
public instance instReprUsingDecl : Repr UsingDecl := ⟨UsingDecl.reprPrec⟩
public instance instReprLambdaCapture : Repr LambdaCapture := ⟨LambdaCapture.reprPrec⟩
public instance instReprParamDecl : Repr ParamDecl := ⟨ParamDecl.reprPrec⟩
public instance instReprCppExpr : Repr CppExpr := ⟨CppExpr.reprPrec⟩
public instance instReprCppLVal : Repr CppLVal := ⟨CppLVal.reprPrec⟩
public instance instReprCppInitVal : Repr CppInitVal := ⟨CppInitVal.reprPrec⟩
public instance instReprCppCallTarget : Repr CppCallTarget := ⟨CppCallTarget.reprPrec⟩
public instance instReprCppSwitchArm : Repr CppSwitchArm := ⟨CppSwitchArm.reprPrec⟩
public instance instReprCppStmt : Repr CppStmt := ⟨CppStmt.reprPrec⟩
public instance instReprTemplateParam : Repr TemplateParam := ⟨TemplateParam.reprPrec⟩
public instance instReprMemberInit : Repr MemberInit := ⟨MemberInit.reprPrec⟩
public instance instReprCtorDecl : Repr CtorDecl := ⟨CtorDecl.reprPrec⟩
public instance instReprDtorDecl : Repr DtorDecl := ⟨DtorDecl.reprPrec⟩
public instance instReprMethodDecl : Repr MethodDecl := ⟨MethodDecl.reprPrec⟩
public instance instReprAssignOpDecl : Repr AssignOpDecl := ⟨AssignOpDecl.reprPrec⟩
public instance instReprOperatorDecl : Repr OperatorDecl := ⟨OperatorDecl.reprPrec⟩
public instance instReprConstexprDecl : Repr ConstexprDecl := ⟨ConstexprDecl.reprPrec⟩
public instance instReprBaseSpec : Repr BaseSpec := ⟨BaseSpec.reprPrec⟩
public instance instReprEnumItem : Repr EnumItem := ⟨EnumItem.reprPrec⟩
public instance instReprEnumClassDecl : Repr EnumClassDecl := ⟨EnumClassDecl.reprPrec⟩
public instance instReprFnDecl : Repr FnDecl := ⟨FnDecl.reprPrec⟩
public instance instReprCppConstTableDecl : Repr CppConstTableDecl := ⟨CppConstTableDecl.reprPrec⟩
public instance instReprClassDecl : Repr ClassDecl := ⟨ClassDecl.reprPrec⟩
public instance instReprCppDecl : Repr CppDecl := ⟨CppDecl.reprPrec⟩
public instance instReprCppUnit : Repr CppUnit := ⟨CppUnit.reprPrec⟩

end LeanQbe.T.Frontend.C0.Cpp
