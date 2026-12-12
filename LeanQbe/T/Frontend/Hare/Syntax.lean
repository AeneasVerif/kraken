/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Ops

/-!
# PHOAS Core Abstract Syntax for Hare (`Hare.Syntax`)

100%-PHOAS expression-oriented core AST for Hare (`Expr V L F retTy resTy`), parameterized by:
- `V : HareTy → Type`: typed value-variable representation,
- `L : HareTy → Type`: typed labeled-block / loop-continuation representation,
- `F : List HareTy → HareTy → Type`: typed callable function representation,
- `retTy : HareTy`: enclosing function return type (for `return` and `?` error propagation),
- `resTy : HareTy`: result type of this expression.

## Architectural Design
- Everything is an expression (`if_`, `switch_`, `match_`, `matchNull`, `block`, `loop`,
  `defer_`); control transfers (`jump`, `ret`, `abort`, `absurd`) carry polymorphic `resTy`,
  modeling Hare's bottom type `never`.
- Strict left-to-right evaluation order is structural via `ExprList` and `ExprFields`.
- Lexical block-scoped LIFO `defer_` pairs a `void`-returning cleanup (`retTy = .never`,
  isolated from outer labels and forbidding `return` in `Hare.Wf` per §6.7.51.7) with the
  scoped body.
- Derived combinators encode `?` (`tryProp`), `!` (`tryAssert`), `assert` (`assert_`),
  short-circuit `&&`/`||`, `for (cond) ... else ...`, `for (let x => iter) ... else ...`
  (`done` iterator termination), and `for (let x .. slice) ... else ...` directly on core
  constructors so compiler proofs cover them without duplicate cases.
- Acyclic multi-function programs use the PHOAS telescope `Module` (mirroring
  `WordLoop.Module` and `Quartz.QFns`).

## Explicitly Deferred Syntax (Out of Scope for Initial Core)
- Address-of `&local`, stack fixed/unbounded arrays `[N]T`/`[*]T`, `for (let x &.. arr)`
  (awaiting `exp/stack-alloca`).
- Indirect calls through `*fn(...)` (awaiting `exp/indirect-call-and-cpp-objects`).
- Dynamic heap `alloc`/`free`/`append`/`insert`/`delete` (next layer on `C0Alloc`).
- Surface UTF-8 lexer/parser, module `use`/`export` resolution, and §6.11 flexible type
  promotion (`iconst`/`fconst`) (separate frontend PRs).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

namespace LeanQbe.T.Frontend.Hare

@[expose] public section

open LeanQbe.T (Member Tup)

/-! ## 1. Mutually Inductive PHOAS Expression AST -/

mutual
  /-- PHOAS Hare Core expression with enclosing return type `retTy` and result type `resTy`. -/
  inductive Expr (V : HareTy → Type) (L : HareTy → Type)
      (F : List HareTy → HareTy → Type) : HareTy → HareTy → Type where
    /-- Variable reference. -/
    | var {retTy t : HareTy} (x : V t) : Expr V L F retTy t
    /-- Typed constant / literal value. -/
    | const {retTy t : HareTy} (v : Val t) : Expr V L F retTy t
    /-- Unary operation. -/
    | unop {retTy a b : HareTy} (op : UnOp a b) (e : Expr V L F retTy a) : Expr V L F retTy b
    /-- Binary operation (strict left-to-right evaluation). -/
    | binop {retTy a b c : HareTy} (op : BinOp a b c)
        (e₁ : Expr V L F retTy a) (e₂ : Expr V L F retTy b) : Expr V L F retTy c
    /-- Type cast / checked type assertion (`as`). -/
    | cast {retTy a b : HareTy} (op : CastOp a b) (e : Expr V L F retTy a) : Expr V L F retTy b
    /-- Tagged-union runtime type test (`e is T`). -/
    | isType {retTy t : HareTy} {ts : List HareTy} (m : Member t ts)
        (e : Expr V L F retTy (.tagged ts)) : Expr V L F retTy .bool
    /-- Nullable-pointer null test (`e is null`). -/
    | isNull {retTy t : HareTy} (e : Expr V L F retTy (.nullablePtr t)) : Expr V L F retTy .bool
    /-- Tuple literal `(e₁, e₂, ...)` (evaluated left-to-right). -/
    | mkTuple {retTy : HareTy} {ts : List HareTy} (elems : ExprList V L F retTy ts) :
        Expr V L F retTy (.tuple ts)
    /-- Tuple element projection (`e.i`). -/
    | projTuple {retTy : HareTy} {ts : List HareTy} {t : HareTy} (m : Member t ts)
        (e : Expr V L F retTy (.tuple ts)) : Expr V L F retTy t
    /-- Struct literal `S { f₁ = e₁, ... }` (evaluated in `StructFields` declaration order;
    when a surface literal writes fields in a different order or uses `...` defaults, the
    frontend must `let_`-bind initializers in source order per §6.7.17.4 before `mkStruct`). -/
    | mkStruct {retTy : HareTy} (name : String) (packed : Bool) {fs : StructFields}
        (fields : ExprFields V L F retTy fs) :
        Expr V L F retTy (.struct name packed fs)
    /-- Struct field projection (`e.f`). -/
    | projStruct {retTy : HareTy} {name : String} {packed : Bool} {fs : StructFields}
        {nm : String} {t : HareTy} (m : Member (nm, t) fs)
        (e : Expr V L F retTy (.struct name packed fs)) : Expr V L F retTy t
    /-- Construct a slice descriptor `{ data, len, cap }` (evaluated left-to-right). -/
    | mkSlice {retTy t : HareTy}
        (data : Expr V L F retTy (.nullablePtr t))
        (len : Expr V L F retTy .size)
        (cap : Expr V L F retTy .size) : Expr V L F retTy (.slice t)
    /-- Slice length `len(s)` (`size`). -/
    | sliceLen {retTy t : HareTy} (e : Expr V L F retTy (.slice t)) : Expr V L F retTy .size
    /-- Slice capacity (`size`). -/
    | sliceCap {retTy t : HareTy} (e : Expr V L F retTy (.slice t)) : Expr V L F retTy .size
    /-- Slice backing data pointer (`nullable *T`). -/
    | sliceData {retTy t : HareTy} (e : Expr V L F retTy (.slice t)) :
        Expr V L F retTy (.nullablePtr t)
    /-- Dereference a non-nullable pointer `*p` from `Mem 64`. -/
    | deref {retTy t : HareTy} (p : Expr V L F retTy (.ptr t)) : Expr V L F retTy t
    /-- Store `*p = v` into `Mem 64` (evaluates `p` then `v`). -/
    | store {retTy t : HareTy} (p : Expr V L F retTy (.ptr t)) (v : Expr V L F retTy t) :
        Expr V L F retTy .void
    /-- Bounds-checked slice indexing `s[i]` (aborts with `.indexOob` if `i ≥ len(s)`). -/
    | sliceIndex {retTy t : HareTy} (s : Expr V L F retTy (.slice t))
        (i : Expr V L F retTy .size) : Expr V L F retTy t
    /-- Bounds-checked slice element store `s[i] = v`: evaluates `s`, then `i`, aborts with
    `.indexOob` if `i ≥ len(s)` **before** evaluating `v` (§6.7.26.6, §6.7.47.12). -/
    | sliceStore {retTy t : HareTy} (s : Expr V L F retTy (.slice t))
        (i : Expr V L F retTy .size) (v : Expr V L F retTy t) : Expr V L F retTy .void
    /-- Bounds-checked subslicing `s[lo..hi]` (aborts `.sliceOob` unless `lo ≤ hi ≤ len(s)`). -/
    | subslice {retTy t : HareTy} (s : Expr V L F retTy (.slice t))
        (lo : Expr V L F retTy .size) (hi : Expr V L F retTy .size) :
        Expr V L F retTy (.slice t)
    /-- Local immutable binding `let x = e; body`. -/
    | let_ {retTy tx t : HareTy} (e : Expr V L F retTy tx)
        (body : V tx → Expr V L F retTy t) : Expr V L F retTy t
    /-- Conditional expression `if (c) thn else els`. -/
    | if_ {retTy t : HareTy} (c : Expr V L F retTy .bool)
        (thn els : Expr V L F retTy t) : Expr V L F retTy t
    /-- Exhaustive `switch` expression (first matching case, no fallthrough, §6.7.45). -/
    | switch_ {retTy scrutTy t : HareTy} (scrut : Expr V L F retTy scrutTy)
        (cases : SwitchCases V L F retTy scrutTy t) : Expr V L F retTy t
    /-- Exhaustive `match` expression over tagged union `.tagged ts` (§6.7.46). -/
    | match_ {retTy : HareTy} {ts : List HareTy} {t : HareTy}
        (scrut : Expr V L F retTy (.tagged ts))
        (arms : MatchArms V L F retTy t ts) : Expr V L F retTy t
    /-- Exhaustive `match` over `nullable *T` (`case null => ... case let p: *T => ...`). -/
    | matchNull {retTy u t : HareTy} (scrut : Expr V L F retTy (.nullablePtr u))
        (onNull : Expr V L F retTy t)
        (onPtr : V (.ptr u) → Expr V L F retTy t) : Expr V L F retTy t
    /-- Labeled block `:lbl { body }` accepting `yield :lbl, v` exits (§6.7.50, §6.7.51.6). -/
    | block {retTy t : HareTy} (body : L t → Expr V L F retTy t) : Expr V L F retTy t
    /-- Structured loop with state `st`, continue label `L st`, and break label `L t`. -/
    | loop {retTy st t : HareTy} (init : Expr V L F retTy st)
        (body : L st → L t → V st → Expr V L F retTy st) : Expr V L F retTy t
    /-- Control transfer to label `lbl` (`yield`, `break`, or `continue`), unwinding
    enclosing `defer`s up to `lbl`'s scope depth. -/
    | jump {retTy u t : HareTy} (lbl : L u) (val : Expr V L F retTy u) : Expr V L F retTy t
    /-- Early function return `return val`, unwinding all enclosing `defer`s in LIFO order. -/
    | ret {retTy t : HareTy} (val : Expr V L F retTy retTy) : Expr V L F retTy t
    /-- Deterministic runtime abort (immediately exits to `A`, skipping all `defer`s!). -/
    | abort {retTy t : HareTy} (reason : AbortReason) : Expr V L F retTy t
    /-- Bottom-type coercion from `never` to any target type `t` (§6.6.11, §6.7.47.6). -/
    | absurd {retTy t : HareTy} (e : Expr V L F retTy .never) : Expr V L F retTy t
    /-- Lexical block-scoped `defer cleanup; body` (§6.7.49, §6.7.51.7): runs `cleanup` in
    LIFO order on normal completion, `return`, `yield`, `break`, `continue`, `?`, and calls
    to `never`-returning functions (§6.7.49.9); skipped on runtime aborts; forbids `return`
    inside `cleanup` (`retTy = .never` + `Expr.NoRet`). -/
    | defer_ {retTy t : HareTy} (cleanup : Expr V L F .never .void)
        (body : Expr V L F retTy t) : Expr V L F retTy t
    /-- Direct PHOAS function call `f(args)` (arguments evaluated strictly left-to-right,
    §6.7.23.6; when `r = .never`, active function-scope `defer`s unwind before entering `f`,
    §6.7.49.9). -/
    | call {retTy : HareTy} {as : List HareTy} {r : HareTy} (f : F as r)
        (args : ExprList V L F retTy as) : Expr V L F retTy r

  /-- Ordered list of argument / tuple-element expressions (evaluated left-to-right). -/
  inductive ExprList (V : HareTy → Type) (L : HareTy → Type)
      (F : List HareTy → HareTy → Type) : HareTy → List HareTy → Type where
    | nil {retTy : HareTy} : ExprList V L F retTy []
    | cons {retTy t : HareTy} {ts : List HareTy}
        (hd : Expr V L F retTy t) (tl : ExprList V L F retTy ts) :
        ExprList V L F retTy (t :: ts)

  /-- Ordered list of struct-field expressions matching `StructFields` (evaluated in order). -/
  inductive ExprFields (V : HareTy → Type) (L : HareTy → Type)
      (F : List HareTy → HareTy → Type) : HareTy → StructFields → Type where
    | nil {retTy : HareTy} : ExprFields V L F retTy []
    | cons {retTy : HareTy} {nm : String} {t : HareTy} {fs : StructFields}
        (hd : Expr V L F retTy t) (tl : ExprFields V L F retTy fs) :
        ExprFields V L F retTy ((nm, t) :: fs)

  /-- Exhaustive `match` arm list matching the constituents of `.tagged ts` 1-to-1. -/
  inductive MatchArms (V : HareTy → Type) (L : HareTy → Type)
      (F : List HareTy → HareTy → Type) : HareTy → HareTy → List HareTy → Type where
    | nil {retTy resTy : HareTy} : MatchArms V L F retTy resTy []
    | cons {retTy resTy t : HareTy} {ts : List HareTy}
        (arm : V t → Expr V L F retTy resTy)
        (rest : MatchArms V L F retTy resTy ts) :
        MatchArms V L F retTy resTy (t :: ts)

  /-- Exhaustive `switch` case list ending in a mandatory `default` arm (no fallthrough). -/
  inductive SwitchCases (V : HareTy → Type) (L : HareTy → Type)
      (F : List HareTy → HareTy → Type) : HareTy → HareTy → HareTy → Type where
    | default {retTy scrutTy resTy : HareTy} (body : Expr V L F retTy resTy) :
        SwitchCases V L F retTy scrutTy resTy
    | case {retTy scrutTy resTy : HareTy} (pat : Val scrutTy)
        (body : Expr V L F retTy resTy)
        (rest : SwitchCases V L F retTy scrutTy resTy) :
        SwitchCases V L F retTy scrutTy resTy
end

/-! ## 2. Closed Functions and Multi-Function Modules (Acyclic & Mutually Recursive) -/

/-- A closed PHOAS Hare function taking parameter tuple `as` and returning `r`. -/
abbrev Func (as : List HareTy) (r : HareTy) : Type 1 :=
  ∀ (V : HareTy → Type) (L : HareTy → Type) (F : List HareTy → HareTy → Type),
    Tup V as → Expr V L F r r

/-- Tuple of PHOAS function handles matching a list of signatures `sigs`. -/
abbrev FnTup (F : List HareTy → HareTy → Type) (sigs : List FnSig) : Type :=
  Tup (fun sig : FnSig => F sig.1 sig.2) sigs

/-- Ordered list of PHOAS function bodies forming a mutually recursive SCC
(mirrors `LeanQbe.T.Blocks`). -/
inductive FnBodies (V : HareTy → Type) (L : HareTy → Type)
    (F : List HareTy → HareTy → Type) : List FnSig → Type where
  | nil : FnBodies V L F []
  | cons {as : List HareTy} {r : HareTy} {sigs : List FnSig}
      (body : Tup V as → Expr V L F r r)
      (rest : FnBodies V L F sigs) :
      FnBodies V L F ((as, r) :: sigs)

/-- PHOAS telescope of named Hare functions (`letFn`) and mutually recursive SCC groups
(`letMutRec`) exporting `exports`. Backward-compatible with existing acyclic `letFn`/`export_`. -/
inductive Module (V : HareTy → Type) (L : HareTy → Type)
    (F : List HareTy → HareTy → Type) (exports : List FnSig) : Type where
  | letFn {as : List HareTy} {r : HareTy} (name : String)
      (body : Tup V as → Expr V L F r r)
      (rest : F as r → Module V L F exports) :
      Module V L F exports
  | letMutRec {sigs : List FnSig}
      (names : Tup (fun _ : FnSig => String) sigs)
      (bodies : FnTup F sigs → FnBodies V L F sigs)
      (rest : FnTup F sigs → Module V L F exports) :
      Module V L F exports
  | export_ (fns : FnTup F exports) :
      Module V L F exports

/-- Single self-recursive function binding (1-function `letMutRec` SCC). -/
def Module.letRec {V L F exports} {as : List HareTy} {r : HareTy} (name : String)
    (body : F as r → Tup V as → Expr V L F r r)
    (rest : F as r → Module V L F exports) : Module V L F exports :=
  .letMutRec (sigs := [(as, r)]) (name, ())
    (fun fs => .cons (body fs.1) .nil)
    (fun fs => rest fs.1)

/-- Two mutually recursive functions (2-function `letMutRec` SCC). -/
def Module.letRec2 {V L F exports} {as₁ as₂ : List HareTy} {r₁ r₂ : HareTy}
    (name₁ name₂ : String)
    (body₁ : F as₁ r₁ → F as₂ r₂ → Tup V as₁ → Expr V L F r₁ r₁)
    (body₂ : F as₁ r₁ → F as₂ r₂ → Tup V as₂ → Expr V L F r₂ r₂)
    (rest : F as₁ r₁ → F as₂ r₂ → Module V L F exports) : Module V L F exports :=
  .letMutRec (sigs := [(as₁, r₁), (as₂, r₂)]) (name₁, name₂, ())
    (fun fs => .cons (body₁ fs.1 fs.2.1) (.cons (body₂ fs.1 fs.2.1) .nil))
    (fun fs => rest fs.1 fs.2.1)

/-- Structural witness that a module contains only acyclic `letFn`/`export_` bindings. -/
def Module.IsAcyclic {V L F exports} : Module V L F exports → Prop
  | .letFn _ _ rest => ∀ f, (rest f).IsAcyclic
  | .letMutRec _ _ _ => False
  | .export_ _ => True

/-- A closed PHOAS Hare module exporting `exports`. -/
abbrev ClosedModule (exports : List FnSig) : Type 1 :=
  ∀ (V : HareTy → Type) (L : HareTy → Type) (F : List HareTy → HareTy → Type),
    Module V L F exports

/-! ### Functorial Mapping Over Function Handles (`Expr.mapFn`) -/

mutual
  /-- Map all PHOAS function handles inside an `Expr` via `φ`. -/
  def Expr.mapFn {V : HareTy → Type} {L : HareTy → Type}
      {F₁ F₂ : List HareTy → HareTy → Type} (φ : ∀ as r, F₁ as r → F₂ as r) :
      {retTy t : HareTy} → Expr V L F₁ retTy t → Expr V L F₂ retTy t
    | _, _, .var x => .var x
    | _, _, .const v => .const v
    | _, _, .unop op e => .unop op (e.mapFn φ)
    | _, _, .binop op e₁ e₂ => .binop op (e₁.mapFn φ) (e₂.mapFn φ)
    | _, _, .cast op e => .cast op (e.mapFn φ)
    | _, _, .isType m e => .isType m (e.mapFn φ)
    | _, _, .isNull e => .isNull (e.mapFn φ)
    | _, _, .mkTuple elems => .mkTuple (elems.mapFn φ)
    | _, _, .projTuple m e => .projTuple m (e.mapFn φ)
    | _, _, .mkStruct name packed fields => .mkStruct name packed (fields.mapFn φ)
    | _, _, .projStruct m e => .projStruct m (e.mapFn φ)
    | _, _, .mkSlice d l c => .mkSlice (d.mapFn φ) (l.mapFn φ) (c.mapFn φ)
    | _, _, .sliceLen e => .sliceLen (e.mapFn φ)
    | _, _, .sliceCap e => .sliceCap (e.mapFn φ)
    | _, _, .sliceData e => .sliceData (e.mapFn φ)
    | _, _, .deref p => .deref (p.mapFn φ)
    | _, _, .store p v => .store (p.mapFn φ) (v.mapFn φ)
    | _, _, .sliceIndex s i => .sliceIndex (s.mapFn φ) (i.mapFn φ)
    | _, _, .sliceStore s i v => .sliceStore (s.mapFn φ) (i.mapFn φ) (v.mapFn φ)
    | _, _, .subslice s lo hi => .subslice (s.mapFn φ) (lo.mapFn φ) (hi.mapFn φ)
    | _, _, .let_ e body => .let_ (e.mapFn φ) (fun x => (body x).mapFn φ)
    | _, _, .if_ c t e => .if_ (c.mapFn φ) (t.mapFn φ) (e.mapFn φ)
    | _, _, .switch_ s cs => .switch_ (s.mapFn φ) (cs.mapFn φ)
    | _, _, .match_ s arms => .match_ (s.mapFn φ) (arms.mapFn φ)
    | _, _, .matchNull s n p => .matchNull (s.mapFn φ) (n.mapFn φ) (fun x => (p x).mapFn φ)
    | _, _, .block b => .block (fun l => (b l).mapFn φ)
    | _, _, .loop i b => .loop (i.mapFn φ) (fun lc lb s => (b lc lb s).mapFn φ)
    | _, _, .jump lbl e => .jump lbl (e.mapFn φ)
    | _, _, .ret e => .ret (e.mapFn φ)
    | _, _, .abort reason => .abort reason
    | _, _, .absurd e => .absurd (e.mapFn φ)
    | _, _, .defer_ c b => .defer_ (c.mapFn φ) (b.mapFn φ)
    | _, _, .call f args => .call (φ _ _ f) (args.mapFn φ)

  /-- Map all PHOAS function handles inside an `ExprList` via `φ`. -/
  def ExprList.mapFn {V : HareTy → Type} {L : HareTy → Type}
      {F₁ F₂ : List HareTy → HareTy → Type} (φ : ∀ as r, F₁ as r → F₂ as r) :
      {retTy : HareTy} → {ts : List HareTy} →
      ExprList V L F₁ retTy ts → ExprList V L F₂ retTy ts
    | _, _, .nil => .nil
    | _, _, .cons hd tl => .cons (hd.mapFn φ) (tl.mapFn φ)

  /-- Map all PHOAS function handles inside an `ExprFields` via `φ`. -/
  def ExprFields.mapFn {V : HareTy → Type} {L : HareTy → Type}
      {F₁ F₂ : List HareTy → HareTy → Type} (φ : ∀ as r, F₁ as r → F₂ as r) :
      {retTy : HareTy} → {fs : StructFields} →
      ExprFields V L F₁ retTy fs → ExprFields V L F₂ retTy fs
    | _, _, .nil => .nil
    | _, _, .cons hd tl => .cons (hd.mapFn φ) (tl.mapFn φ)

  /-- Map all PHOAS function handles inside a `MatchArms` via `φ`. -/
  def MatchArms.mapFn {V : HareTy → Type} {L : HareTy → Type}
      {F₁ F₂ : List HareTy → HareTy → Type} (φ : ∀ as r, F₁ as r → F₂ as r) :
      {retTy resTy : HareTy} → {ts : List HareTy} →
      MatchArms V L F₁ retTy resTy ts → MatchArms V L F₂ retTy resTy ts
    | _, _, _, .nil => .nil
    | _, _, _, .cons arm rest => .cons (fun x => (arm x).mapFn φ) (rest.mapFn φ)

  /-- Map all PHOAS function handles inside a `SwitchCases` via `φ`. -/
  def SwitchCases.mapFn {V : HareTy → Type} {L : HareTy → Type}
      {F₁ F₂ : List HareTy → HareTy → Type} (φ : ∀ as r, F₁ as r → F₂ as r) :
      {retTy scrutTy resTy : HareTy} →
      SwitchCases V L F₁ retTy scrutTy resTy → SwitchCases V L F₂ retTy scrutTy resTy
    | _, _, _, .default b => .default (b.mapFn φ)
    | _, _, _, .case pat b rest => .case pat (b.mapFn φ) (rest.mapFn φ)
end

/-! ## 3. Upstream-Faithful Derived Combinators -/

namespace Expr

section
variable {V : HareTy → Type} {L : HareTy → Type} {F : List HareTy → HareTy → Type}
  {retTy : HareTy}

/-- Void literal `void`. -/
abbrev voidLit : Expr V L F retTy .void := .const ()

/-- Iterator sentinel literal `done`. -/
abbrev doneLit : Expr V L F retTy .done := .const ()

/-- Null pointer literal `null`. -/
abbrev nullLit : Expr V L F retTy .null := .const ()

/-- Sequence a `void` statement before expression `e₂` (`e₁; e₂`). -/
def seq {t : HareTy} (e₁ : Expr V L F retTy .void) (e₂ : Expr V L F retTy t) :
    Expr V L F retTy t :=
  .let_ e₁ (fun _ => e₂)

/-- Short-circuit logical AND `e₁ && e₂` (§6.7.42.2, §6.7.42.4). -/
def and_ (e₁ e₂ : Expr V L F retTy .bool) : Expr V L F retTy .bool :=
  .if_ e₁ e₂ (.const false)

/-- Short-circuit logical OR `e₁ || e₂` (§6.7.42.2, §6.7.42.5). -/
def or_ (e₁ e₂ : Expr V L F retTy .bool) : Expr V L F retTy .bool :=
  .if_ e₁ (.const true) e₂

/-- Runtime `assert(cond)` (§6.7.21): returns `void` if `true`, aborts with `.assertFail`
(skipping `defer`s) if `false`. -/
def assert_ (cond : Expr V L F retTy .bool) : Expr V L F retTy .void :=
  .if_ cond (.const ()) (.abort .assertFail)

/-- Inject a value into a tagged union `.tagged ts` at member witness `m`. -/
def mkTagged {t : HareTy} {ts : List HareTy} (m : Member t ts)
    (e : Expr V L F retTy t) : Expr V L F retTy (.tagged ts) :=
  .cast (.taggedWiden m) e

/-- Labeled `yield :lbl, val` (alias for `Expr.jump`). -/
abbrev yield_ {u t : HareTy} (lbl : L u) (val : Expr V L F retTy u) : Expr V L F retTy t :=
  .jump lbl val

/-- Labeled `break :lbl, val` (alias for `Expr.jump`). -/
abbrev break_ {u t : HareTy} (lbl : L u) (val : Expr V L F retTy u) : Expr V L F retTy t :=
  .jump lbl val

/-- Labeled `continue :lbl` with next loop state (alias for `Expr.jump`). -/
abbrev continue_ {st t : HareTy} (lbl : L st) (next : Expr V L F retTy st) : Expr V L F retTy t :=
  .jump lbl next

/-- Inject a variable of type `t ∈ okTs` into `HareTy.unwrapTy okTs` with zero casts. -/
def injectUnwrap : {okTs : List HareTy} → {t : HareTy} → Member t okTs → V t →
    Expr V L F retTy (HareTy.unwrapTy okTs)
  | [_], _, .here, x => .var x
  | [_], _, .there m, _ => nomatch m
  | _ :: _ :: _, _, m, x => .cast (.taggedWiden m) (.var x)

/-- Embed an error value expression into `retTy` via `ErrInject`. -/
def errInjectExpr {t : HareTy} :
    ErrInject t retTy → Expr V L F retTy t → Expr V L F retTy retTy
  | .refl, e => e
  | .union m, e => .cast (.taggedWiden m) e

/-- Build exhaustive `match` arms for `?` error propagation (`ErrPartition`). -/
def tryPropArms {fullOkTs : List HareTy} :
    {ts okTs : List HareTy} →
    (∀ {u}, Member u okTs → Member u fullOkTs) →
    ErrPartition ts okTs retTy →
    MatchArms V L F retTy (HareTy.unwrapTy fullOkTs) ts
  | _, _, _, .nil => .nil
  | _, _, lift, .ok _ rest =>
      .cons (fun x => Expr.injectUnwrap (lift .here) x)
        (Expr.tryPropArms (fun m => lift (.there m)) rest)
  | _, _, lift, .err _ inj rest =>
      .cons (fun x => .ret (Expr.errInjectExpr inj (.var x)))
        (Expr.tryPropArms lift rest)

/-- Hare error propagation `e?` (§6.7.31.1–3): if `e` holds an error variant, unwinds
enclosing `defer`s and returns the error; otherwise yields the non-error remainder. -/
def tryProp {ts okTs : List HareTy} (part : ErrPartition ts okTs retTy)
    (e : Expr V L F retTy (.tagged ts)) :
    Expr V L F retTy (HareTy.unwrapTy okTs) :=
  .match_ e (Expr.tryPropArms id part)

/-- Build exhaustive `match` arms for `!` error assertion (`AssertPartition`). -/
def tryAssertArms {fullOkTs : List HareTy} :
    {ts okTs : List HareTy} →
    (∀ {u}, Member u okTs → Member u fullOkTs) →
    AssertPartition ts okTs →
    MatchArms V L F retTy (HareTy.unwrapTy fullOkTs) ts
  | _, _, _, .nil => .nil
  | _, _, lift, .ok _ rest =>
      .cons (fun x => Expr.injectUnwrap (lift .here) x)
        (Expr.tryAssertArms (fun m => lift (.there m)) rest)
  | _, _, lift, .err _ rest =>
      .cons (fun _ => .abort .errorAssertFail)
        (Expr.tryAssertArms lift rest)

/-- Hare error assertion `e!` (§6.7.31.4): if `e` holds an error variant, aborts immediately
with `.errorAssertFail` (skipping `defer`s, matching `harec` `gen_fixed_abort`); otherwise
yields the non-error remainder. -/
def tryAssert {ts okTs : List HareTy} (part : AssertPartition ts okTs)
    (e : Expr V L F retTy (.tagged ts)) :
    Expr V L F retTy (HareTy.unwrapTy okTs) :=
  .match_ e (Expr.tryAssertArms id part)

/-- Hare `for (init; cond; body) else elseExpr` loop expression (§6.7.44):
`break` skips `elseExpr`; normal condition-false termination evaluates `elseExpr`. -/
def forWhile {st resTy : HareTy}
    (init : Expr V L F retTy st)
    (cond : V st → Expr V L F retTy .bool)
    (body : L st → L resTy → V st → Expr V L F retTy st)
    (elseExpr : V st → Expr V L F retTy resTy) :
    Expr V L F retTy resTy :=
  .loop init fun lCont lBrk s =>
    .if_ (cond s) (body lCont lBrk s) (.jump lBrk (elseExpr s))

/-- Hare `for (let x => iter) body else elseExpr` iterator loop (§6.7.44):
evaluates `iter s : (elemTy | done)` each iteration; terminates into `elseExpr` on `done`,
while `break` skips `elseExpr`. -/
def forIter {st elemTy resTy : HareTy}
    (init : Expr V L F retTy st)
    (iter : V st → Expr V L F retTy (.tagged [elemTy, .done]))
    (body : L st → L resTy → V st → V elemTy → Expr V L F retTy st)
    (elseExpr : V st → Expr V L F retTy resTy) :
    Expr V L F retTy resTy :=
  .loop init fun lCont lBrk s =>
    .match_ (iter s)
      (.cons (fun x => body lCont lBrk s x)
        (.cons (fun _ => .jump lBrk (elseExpr s)) .nil))

/-- Hare `for (let x .. slice) body else elseExpr` slice-value loop (§6.7.44):
tracks `(idx : size, acc : accTy)` starting from `(0#64, accInit)`, bounds-checked by
`idx < len(s)`, terminating into `elseExpr acc` when `idx == len(s)`. -/
def forSlice {elemTy accTy resTy : HareTy}
    (sliceExpr : Expr V L F retTy (.slice elemTy))
    (accInit : Expr V L F retTy accTy)
    (body : L (.tuple [.size, accTy]) → L resTy → V .size → V elemTy → V accTy →
      Expr V L F retTy accTy)
    (elseExpr : V accTy → Expr V L F retTy resTy) :
    Expr V L F retTy resTy :=
  .let_ sliceExpr fun s =>
  .let_ (.sliceLen (.var s)) fun n =>
  .loop (.mkTuple (.cons (.const (t := .size) 0#64) (.cons accInit .nil)))
    fun lCont lBrk st =>
      .let_ (.projTuple .here (.var st)) fun idx =>
      .let_ (.projTuple (.there .here) (.var st)) fun acc =>
      .if_ (.binop (.intCmp .lt .size) (.var idx) (.var n))
        (.let_ (.sliceIndex (.var s) (.var idx)) fun elem =>
         .let_ (body lCont lBrk idx elem acc) fun acc' =>
         .let_ (.binop (.add .size) (.var idx) (.const (t := .size) 1#64)) fun idx' =>
         .mkTuple (.cons (.var idx') (.cons (.var acc') .nil)))
        (.jump lBrk (elseExpr acc))

end

end Expr

end

end LeanQbe.T.Frontend.Hare
