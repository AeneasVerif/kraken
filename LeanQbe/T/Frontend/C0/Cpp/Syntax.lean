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
set_option genInjectivity false

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-- Member access specifier inside `class`/`struct` bodies. -/
public inductive Access : Type
  | public_
  | protected_
  | private_
  deriving BEq, Inhabited, Repr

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
  deriving BEq, Inhabited, Repr

/-- C++17 fold expression binary operator (binary `C0.BinOp` or comma `,`). -/
public inductive FoldOp : Type
  | bin (op : BinOp)
  | comma
  deriving BEq, Inhabited, Repr

/-- C++17 fold expression shape (binary left vs right determined by which side holds the pack). -/
public inductive FoldKind : Type
  | unaryLeft
  | unaryRight
  | binary
  deriving BEq, Inhabited, Repr

/-- Surface function/method inline hint attribute (`[[gnu::always_inline]]`,
`__attribute__((noinline))`, `[[gnu::cold]]`, etc.) lowered onto `FnInlineAttr` / `InlineHint`. -/
public inductive CppInlineAttr : Type
  | auto
  | inline_
  | noinline
  | alwaysInline
  | cold
  deriving BEq, Inhabited, Repr

/-- Capture-default mode in a C++ lambda introducer (`[]`, `[=]`, `[&]`). -/
public inductive LambdaDefaultCap : Type
  | none
  | byVal
  | byRef
  deriving BEq, Inhabited, Repr

/-- Single variable binding in C++17 structured bindings `auto [a, b, _] = ...;`. -/
public structure StructBindVar : Type where
  name : String
  isDiscard : Bool := false
  deriving BEq, Inhabited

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
    deriving BEq, Inhabited

  /-- Const-qualified surface C++0 type (supports both West-`const` and East-`const`). -/
  structure QualType : Type where
    ty : CppType
    isConst : Bool := false
    deriving BEq, Inhabited

  /-- A data member inside a `class`, `struct`, or `union`. -/
  structure CppFieldDecl : Type where
    name : Option String
    ty : QualType
    bitWidth : Option Nat := none
    bitWidthExpr : Option CppExpr := none
    access : Access := .public_
    isMutable : Bool := false
    deriving BEq, Inhabited

  /-- Pre-Pass-0.6 template argument (`T`, `N + 1`, `Ts...`, or `Ns...`). -/
  inductive TemplateArg : Type
    | typeArg (ty : QualType)
    | exprArg (e : CppExpr)
    | packExpandType (ty : QualType)
    | packExpandExpr (e : CppExpr)
    deriving BEq, Inhabited

  /-- `using` directive, single-symbol import, or type alias (`using Alias = T;`). -/
  inductive UsingDecl : Type
    | namespaceDirective (path : List String) (isGlobal : Bool := false)
    | symbolImport (path : List String) (isGlobal : Bool := false)
    | typeAlias (alias : String) (target : QualType)
    deriving BEq, Inhabited

  /-- Explicit capture item inside `[...]` of a C++ lambda expression. -/
  inductive LambdaCapture : Type
    | thisCap
    | byVal (name : String)
    | byRef (name : String)
    | initVal (name : String) (init : CppExpr)
    | initRef (name : String) (init : CppExpr)
    deriving BEq, Inhabited

  /-- Function, method, constructor, operator, or lambda parameter with optional default. -/
  structure ParamDecl : Type where
    ty : QualType
    name : Option String := none
    defaultVal : Option CppExpr := none
    isPack : Bool := false
    deriving BEq, Inhabited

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
    deriving BEq, Inhabited

  /-- Assignable lvalues in C++0 (including fields of reference-returning calls `exprDot`). -/
  inductive CppLVal : Type
    | var (name : String)
    | deref (ptr : CppExpr)
    | arrow (ptr : CppExpr) (fld : String)
    | index (arr idx : CppExpr)
    | dot (base : CppLVal) (fld : String)
    | exprDot (base : CppExpr) (fld : String)
    deriving BEq, Inhabited

  /-- Variable initializer (`= expr`, `= {0}`, or direct constructor args `(args...)`). -/
  inductive CppInitVal : Type
    | expr (e : CppExpr)
    | zeroInit
    | ctorArgs (args : List CppExpr)
    deriving BEq, Inhabited

  /-- Target in an explicit multi-return call statement `(T0 x, lv, _) = fn(...)`. -/
  inductive CppCallTarget : Type
    | decl (ty : QualType) (name : String)
    | lval (lv : CppLVal)
    | discard
    deriving BEq, Inhabited

  /-- Ordered `switch` arm with unevaluated constant `case` expressions (supports `E::A`). -/
  structure CppSwitchArm : Type where
    vals : List CppExpr
    hasDefault : Bool := false
    body : List CppStmt
    deriving BEq, Inhabited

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
    deriving BEq, Inhabited
end
end

/-- Pre-Pass-0.6 template parameter (`typename T = Def`, `size_t N = 16`, or packs `...`). -/
public inductive TemplateParam : Type
  | typeParam (name : String) (defaultTy : Option QualType := none)
  | nonTypeParam (ty : QualType) (name : String) (defaultVal : Option CppExpr := none)
  | typePackParam (name : String)
  | nonTypePackParam (ty : QualType) (name : String)
  deriving BEq, Inhabited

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

/-- Convert any `CppLVal` into its corresponding `CppExpr`. -/
public partial def cppLValToExpr : CppLVal → CppExpr
  | .var nm => .var nm
  | .deref p => .unary .deref p
  | .arrow p f => .arrow p f
  | .index a i => .index a i
  | .dot b f => .field (cppLValToExpr b) f
  | .exprDot b f => .field b f

/-- Convert a syntactic lvalue `CppExpr` into a `CppLVal` (falling back to `.exprDot`). -/
public partial def exprToLVal? : CppExpr → Option CppLVal
  | .var nm => some (.var nm)
  | .unary .deref p => some (.deref p)
  | .arrow p fld => some (.arrow p fld)
  | .index a i => some (.index a i)
  | .field base fld =>
    match exprToLVal? base with
    | some lv => some (.dot lv fld)
    | none => some (.exprDot base fld)
  | _ => none

/-- Split nested `.field` projections into `(rootExpr, [f1, f2, ...])`. -/
public def collectCppFieldChain : CppExpr → List String → CppExpr × List String
  | .field base fld, acc => collectCppFieldChain base (fld :: acc)
  | root, acc => (root, acc)

/-- Split nested `.dot` projections into `(rootLVal, [f1, f2, ...])`. -/
public def collectCppLValChain : CppLVal → List String → CppLVal × List String
  | .dot base fld, acc => collectCppLValChain base (fld :: acc)
  | root, acc => (root, acc)

public partial def QualType.hasAuto (qt : QualType) : Bool :=
  match qt.ty with
  | .auto => true
  | .ptr inner | .ref inner | .rvalRef inner => inner.hasAuto
  | .fnPtr ret ps => ret.hasAuto || ps.any (·.hasAuto)
  | _ => false

/-- Reserved marker struct tag distinguishing `cpp0::function_ref<Ret(Args...)>` inside
`CppType.fnPtr` without adding new `CppType` constructors across template/mangling passes. -/
def fnRefEnvTag : String := "__cpp0_fnref_env__"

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
  match qt.ty with
  | .fnPtr retTy (p0 :: rest) =>
    if p0 == fnRefMarkerParam then some (retTy, rest) else none
  | _ => none

/-- Member initializer entry `m_field(args...)` in a constructor initializer list. -/
public structure MemberInit : Type where
  fieldName : String
  args : List CppExpr
  deriving BEq, Inhabited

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
  deriving BEq, Inhabited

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
  deriving BEq, Inhabited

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
  deriving BEq, Inhabited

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
  deriving BEq, Inhabited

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
  deriving BEq, Inhabited

/-- Compile-time `constexpr` or `static constexpr` scalar constant declaration. -/
public structure ConstexprDecl : Type where
  name : String
  ty : QualType
  init : CppExpr
  access : Access := .public_
  isStatic : Bool := false
  deriving BEq, Inhabited

/-- Base-class specifier `: [virtual] [public|protected|private] Base` on a class/struct. -/
public structure BaseSpec : Type where
  access : Option Access := none
  isVirtual : Bool := false
  basePath : List String
  isGlobal : Bool := false
  deriving BEq, Inhabited

/-- Single enumerator item inside an `enum` or `enum class`. -/
public structure EnumItem : Type where
  name : String
  val : Option CppExpr := none
  deriving BEq, Inhabited

/-- Scoped `enum class` / `enum struct` or unscoped `enum` declaration. -/
public structure EnumClassDecl : Type where
  name : Option String
  isScoped : Bool
  baseTy : Option QualType := none
  items : List EnumItem
  deriving BEq, Inhabited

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
  deriving BEq, Inhabited

/-- Top-level `static const` lookup table declaration (`T tbl[N] = {...};`). -/
public structure CppConstTableDecl : Type where
  elemTy : QualType
  name : String
  lenExpr : Option CppExpr := none
  init : List CppExpr := []
  strInit : Option String := none
  isStatic : Bool := false
  deriving BEq, Inhabited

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
    deriving BEq, Inhabited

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
    deriving BEq, Inhabited
end
end

/-- Parsed C++0 translation unit. -/
public structure CppUnit : Type where
  decls : List CppDecl
  deriving BEq, Inhabited

public section
open LeanQbe.T.Frontend.C0.Cpp
deriving instance Repr for StructBindVar, CppType, QualType, CppFieldDecl, TemplateArg,
  UsingDecl, LambdaCapture, ParamDecl, CppExpr, CppLVal, CppInitVal, CppCallTarget,
  CppSwitchArm, CppStmt, TemplateParam, MemberInit, CtorDecl, DtorDecl, MethodDecl,
  AssignOpDecl, OperatorDecl, ConstexprDecl, BaseSpec, EnumItem, EnumClassDecl, FnDecl,
  CppConstTableDecl, ClassDecl, CppDecl, CppUnit
end

/-- Canonical namespace-qualified stem (`["a", "b", "f"]` -> `"a__b__f"`). -/
public def manglePath (path : List String) : String :=
  String.intercalate "__" path

end LeanQbe.T.Frontend.C0.Cpp
