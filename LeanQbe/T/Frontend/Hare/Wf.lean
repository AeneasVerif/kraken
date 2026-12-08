/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Syntax

/-!
# Relational PHOAS Well-Formedness & Simulation (`Hare.Wf`)

Provides two complementary zero-axiom relational parametricity relations for Hare Core PHOAS:

1. **Context-based well-formedness (`Expr.Wf`, `Func.Wf`, `Module.Wf`, `ClosedModule.Wf`):**
   Mirrors `LeanQbe.T.Wf` and `Quartz.Wf`, tracking paired contexts `(Gv, Gl, Gf)` and
   enforcing both label isolation (`Gl = []`) and `Expr.NoRet` (§6.7.51.7) inside `defer_`
   cleanups so deferred expressions cannot escape to outer labels or `return` from the
   enclosing function. Supports context weakening (`Expr.Wf.mono`) and directly feeds
   `LeanQbe.T.Fn.Wf` proofs in the `Hare → LeanQbe.T` compiler.
2. **Relation-based simulation (`Expr.Sim`, `Module.Sim`):**
   Generalizes `WordLoop.Body.Sim` across arbitrary `(RV, RL, RF)` value/label/function
   relations — directly used by `Hare.Wp.mono`, `Hare.Wp.frame`, and upcoming compiler
   correctness (`compileHare_wp` where `RV` is `ValRel`, `RL` is `LabelRel`, `RF` is `FnRel`).
3. **Universal bridge (`Expr.Wf.toSim`, `Func.Wf.toSim`, `ClosedModule.Wf.toSim`):**
   Every closed `Func.Wf` / `ClosedModule.Wf` proof automatically yields `Expr.Sim` /
   `Module.Sim` for any `(RV, RL, RF)`.
4. **`hare_wf` tactic macro:** syntax-directed solver for `Expr.Wf`, `Func.Wf`, and
   `ClosedModule.Wf` goals.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.Hare

@[expose] public section

open LeanQbe.T (Ctx Member Tup TRel)

/-! ## 1. Paired PHOAS Contexts -/

/-- Paired PHOAS variable context. -/
abbrev VarCtx (V₁ V₂ : HareTy → Type) : Type := Ctx V₁ V₂

/-- Paired PHOAS label context. -/
abbrev LblCtx (L₁ L₂ : HareTy → Type) : Type := Ctx L₁ L₂

/-- Paired PHOAS function context. -/
abbrev FnCtx (F₁ F₂ : List HareTy → HareTy → Type) : Type :=
  List ((sig : FnSig) × F₁ sig.1 sig.2 × F₂ sig.1 sig.2)

/-! ## 2. Context-Based Relational Well-Formedness (`Expr.NoRet`, `Expr.Wf`, `Module.Wf`) -/

section NoRetDefs
variable {V : HareTy → Type} {L : HareTy → Type} {F : List HareTy → HareTy → Type}

mutual
  /-- Syntactic absence of `Expr.ret` (§6.7.51.7: `return` always selects the enclosing
  function and is therefore forbidden inside any `defer` expression tree). -/
  inductive Expr.NoRet : {retTy t : HareTy} → Expr V L F retTy t → Prop where
    | var {retTy t} (x : V t) : Expr.NoRet (retTy := retTy) (.var x)
    | const {retTy t} (v : Val t) : Expr.NoRet (retTy := retTy) (.const v)
    | unop {retTy a b} (op : UnOp a b) {e} :
        Expr.NoRet (retTy := retTy) e → Expr.NoRet (.unop op e)
    | binop {retTy a b c} (op : BinOp a b c) {e₁ e₂} :
        Expr.NoRet (retTy := retTy) e₁ → Expr.NoRet (retTy := retTy) e₂ →
        Expr.NoRet (.binop op e₁ e₂)
    | cast {retTy a b} (op : CastOp a b) {e} :
        Expr.NoRet (retTy := retTy) e → Expr.NoRet (.cast op e)
    | isType {retTy t ts} (m : Member t ts) {e} :
        Expr.NoRet (retTy := retTy) e → Expr.NoRet (.isType m e)
    | isNull {retTy t} {e} :
        Expr.NoRet (retTy := retTy) (t := .nullablePtr t) e → Expr.NoRet (.isNull e)
    | mkTuple {retTy ts} {es} :
        ExprList.NoRet (retTy := retTy) (ts := ts) es → Expr.NoRet (.mkTuple es)
    | projTuple {retTy ts t} (m : Member t ts) {e} :
        Expr.NoRet (retTy := retTy) e → Expr.NoRet (.projTuple m e)
    | mkStruct {retTy} (name : String) (packed : Bool) {fs} {es} :
        ExprFields.NoRet (retTy := retTy) (fs := fs) es →
        Expr.NoRet (.mkStruct name packed es)
    | projStruct {retTy name packed fs nm t} (m : Member (nm, t) fs) {e} :
        Expr.NoRet (retTy := retTy) (t := .struct name packed fs) e →
        Expr.NoRet (.projStruct m e)
    | mkSlice {retTy t} {d l c} :
        Expr.NoRet (retTy := retTy) (t := .nullablePtr t) d →
        Expr.NoRet (retTy := retTy) l → Expr.NoRet (retTy := retTy) c →
        Expr.NoRet (.mkSlice d l c)
    | sliceLen {retTy t} {e} :
        Expr.NoRet (retTy := retTy) (t := .slice t) e → Expr.NoRet (.sliceLen e)
    | sliceCap {retTy t} {e} :
        Expr.NoRet (retTy := retTy) (t := .slice t) e → Expr.NoRet (.sliceCap e)
    | sliceData {retTy t} {e} :
        Expr.NoRet (retTy := retTy) (t := .slice t) e → Expr.NoRet (.sliceData e)
    | deref {retTy t} {p} :
        Expr.NoRet (retTy := retTy) (t := .ptr t) p → Expr.NoRet (.deref p)
    | store {retTy t} {p v} :
        Expr.NoRet (retTy := retTy) (t := .ptr t) p →
        Expr.NoRet (retTy := retTy) (t := t) v → Expr.NoRet (.store p v)
    | sliceIndex {retTy t} {s i} :
        Expr.NoRet (retTy := retTy) (t := .slice t) s →
        Expr.NoRet (retTy := retTy) i → Expr.NoRet (.sliceIndex s i)
    | sliceStore {retTy t} {s i v} :
        Expr.NoRet (retTy := retTy) (t := .slice t) s →
        Expr.NoRet (retTy := retTy) i →
        Expr.NoRet (retTy := retTy) (t := t) v → Expr.NoRet (.sliceStore s i v)
    | subslice {retTy t} {s lo hi} :
        Expr.NoRet (retTy := retTy) (t := .slice t) s →
        Expr.NoRet (retTy := retTy) lo → Expr.NoRet (retTy := retTy) hi →
        Expr.NoRet (.subslice s lo hi)
    | let_ {retTy tx t} {e} {k : V tx → Expr V L F retTy t} :
        Expr.NoRet e → (∀ x, Expr.NoRet (k x)) → Expr.NoRet (.let_ e k)
    | if_ {retTy t} {c thn els} :
        Expr.NoRet (retTy := retTy) c →
        Expr.NoRet (retTy := retTy) (t := t) thn →
        Expr.NoRet (retTy := retTy) (t := t) els →
        Expr.NoRet (.if_ c thn els)
    | switch_ {retTy scrutTy t} {s cs} :
        Expr.NoRet (retTy := retTy) (t := scrutTy) s →
        SwitchCases.NoRet (retTy := retTy) (t := t) cs →
        Expr.NoRet (.switch_ s cs)
    | match_ {retTy ts t} {s arms} :
        Expr.NoRet (retTy := retTy) (t := .tagged ts) s →
        MatchArms.NoRet (retTy := retTy) (resTy := t) arms →
        Expr.NoRet (.match_ s arms)
    | matchNull {retTy u t} {s n} {p : V (.ptr u) → Expr V L F retTy t} :
        Expr.NoRet (retTy := retTy) s → Expr.NoRet (retTy := retTy) n →
        (∀ x, Expr.NoRet (p x)) → Expr.NoRet (.matchNull s n p)
    | block {retTy t} {b : L t → Expr V L F retTy t} :
        (∀ l, Expr.NoRet (b l)) → Expr.NoRet (.block b)
    | loop {retTy st t} {i} {b : L st → L t → V st → Expr V L F retTy st} :
        Expr.NoRet i → (∀ c k s, Expr.NoRet (b c k s)) → Expr.NoRet (.loop i b)
    | jump {retTy u t} (lbl : L u) {e} :
        Expr.NoRet (retTy := retTy) e → Expr.NoRet (t := t) (.jump lbl e)
    | abort {retTy t} (reason : AbortReason) :
        Expr.NoRet (retTy := retTy) (t := t) (.abort reason)
    | absurd {retTy t} {e} :
        Expr.NoRet (retTy := retTy) e → Expr.NoRet (t := t) (.absurd e)
    | defer_ {retTy t} {c b} :
        Expr.NoRet c → Expr.NoRet (retTy := retTy) (t := t) b →
        Expr.NoRet (.defer_ c b)
    | call {retTy as r} (f : F as r) {es} :
        ExprList.NoRet (retTy := retTy) es → Expr.NoRet (.call f es)

  /-- Syntactic absence of `Expr.ret` across `ExprList`. -/
  inductive ExprList.NoRet : {retTy : HareTy} → {ts : List HareTy} →
      ExprList V L F retTy ts → Prop where
    | nil {retTy} : ExprList.NoRet (retTy := retTy) .nil
    | cons {retTy t ts} {h tl} :
        Expr.NoRet (retTy := retTy) (t := t) h →
        ExprList.NoRet (retTy := retTy) (ts := ts) tl →
        ExprList.NoRet (.cons h tl)

  /-- Syntactic absence of `Expr.ret` across `ExprFields`. -/
  inductive ExprFields.NoRet : {retTy : HareTy} → {fs : StructFields} →
      ExprFields V L F retTy fs → Prop where
    | nil {retTy} : ExprFields.NoRet (retTy := retTy) .nil
    | cons {retTy nm t fs} {h tl} :
        Expr.NoRet (retTy := retTy) (t := t) h →
        ExprFields.NoRet (retTy := retTy) (fs := fs) tl →
        ExprFields.NoRet (fs := (nm, t) :: fs) (.cons h tl)

  /-- Syntactic absence of `Expr.ret` across `MatchArms`. -/
  inductive MatchArms.NoRet : {retTy resTy : HareTy} → {ts : List HareTy} →
      MatchArms V L F retTy resTy ts → Prop where
    | nil {retTy resTy} : MatchArms.NoRet (retTy := retTy) (resTy := resTy) .nil
    | cons {retTy resTy t ts} {arm : V t → Expr V L F retTy resTy} {rest} :
        (∀ x, Expr.NoRet (arm x)) →
        MatchArms.NoRet (ts := ts) rest →
        MatchArms.NoRet (.cons arm rest)

  /-- Syntactic absence of `Expr.ret` across `SwitchCases`. -/
  inductive SwitchCases.NoRet : {retTy scrutTy t : HareTy} →
      SwitchCases V L F retTy scrutTy t → Prop where
    | default {retTy scrutTy t} {b} :
        Expr.NoRet (retTy := retTy) (t := t) b →
        SwitchCases.NoRet (scrutTy := scrutTy) (.default b)
    | case {retTy scrutTy t} (pat : Val scrutTy) {b rest} :
        Expr.NoRet (retTy := retTy) (t := t) b →
        SwitchCases.NoRet rest →
        SwitchCases.NoRet (.case pat b rest)
end

end NoRetDefs

section WfDefs
variable {V₁ V₂ : HareTy → Type} {L₁ L₂ : HareTy → Type}
  {F₁ F₂ : List HareTy → HareTy → Type}

mutual
  /-- Context-based relational parametricity on `Expr`.
  Enforces `Gl = []` and `Expr.NoRet` on `defer_` cleanups (§6.7.51.7) so deferred expressions
  cannot jump to outer labels or `return` from the enclosing function. -/
  inductive Expr.Wf : {retTy t : HareTy} →
      VarCtx V₁ V₂ → LblCtx L₁ L₂ → FnCtx F₁ F₂ →
      Expr V₁ L₁ F₁ retTy t → Expr V₂ L₂ F₂ retTy t → Prop where
    | var {retTy t Gv Gl Gf} {x₁ : V₁ t} {x₂ : V₂ t} :
        ⟨t, x₁, x₂⟩ ∈ Gv →
        Expr.Wf (retTy := retTy) Gv Gl Gf (.var x₁) (.var x₂)
    | const {retTy t Gv Gl Gf} (v : Val t) :
        Expr.Wf (retTy := retTy) Gv Gl Gf (.const v) (.const v)
    | unop {retTy a b Gv Gl Gf} (op : UnOp a b) {e₁ e₂} :
        Expr.Wf (retTy := retTy) Gv Gl Gf e₁ e₂ →
        Expr.Wf Gv Gl Gf (.unop op e₁) (.unop op e₂)
    | binop {retTy a b c Gv Gl Gf} (op : BinOp a b c) {l₁ l₂ r₁ r₂} :
        Expr.Wf (retTy := retTy) Gv Gl Gf l₁ l₂ →
        Expr.Wf (retTy := retTy) Gv Gl Gf r₁ r₂ →
        Expr.Wf Gv Gl Gf (.binop op l₁ r₁) (.binop op l₂ r₂)
    | cast {retTy a b Gv Gl Gf} (op : CastOp a b) {e₁ e₂} :
        Expr.Wf (retTy := retTy) Gv Gl Gf e₁ e₂ →
        Expr.Wf Gv Gl Gf (.cast op e₁) (.cast op e₂)
    | isType {retTy t ts Gv Gl Gf} (m : Member t ts) {e₁ e₂} :
        Expr.Wf (retTy := retTy) Gv Gl Gf e₁ e₂ →
        Expr.Wf Gv Gl Gf (.isType m e₁) (.isType m e₂)
    | isNull {retTy t Gv Gl Gf} {e₁ e₂} :
        Expr.Wf (retTy := retTy) (t := .nullablePtr t) Gv Gl Gf e₁ e₂ →
        Expr.Wf Gv Gl Gf (.isNull e₁) (.isNull e₂)
    | mkTuple {retTy ts Gv Gl Gf} {es₁ es₂} :
        ExprList.Wf (retTy := retTy) (ts := ts) Gv Gl Gf es₁ es₂ →
        Expr.Wf Gv Gl Gf (.mkTuple es₁) (.mkTuple es₂)
    | projTuple {retTy ts t Gv Gl Gf} (m : Member t ts) {e₁ e₂} :
        Expr.Wf (retTy := retTy) Gv Gl Gf e₁ e₂ →
        Expr.Wf Gv Gl Gf (.projTuple m e₁) (.projTuple m e₂)
    | mkStruct {retTy Gv Gl Gf} (name : String) (packed : Bool) {fs} {es₁ es₂} :
        ExprFields.Wf (retTy := retTy) (fs := fs) Gv Gl Gf es₁ es₂ →
        Expr.Wf Gv Gl Gf (.mkStruct name packed es₁) (.mkStruct name packed es₂)
    | projStruct {retTy name packed fs nm t Gv Gl Gf} (m : Member (nm, t) fs) {e₁ e₂} :
        Expr.Wf (retTy := retTy) (t := .struct name packed fs) Gv Gl Gf e₁ e₂ →
        Expr.Wf Gv Gl Gf (.projStruct m e₁) (.projStruct m e₂)
    | mkSlice {retTy t Gv Gl Gf} {d₁ d₂ l₁ l₂ c₁ c₂} :
        Expr.Wf (retTy := retTy) (t := .nullablePtr t) Gv Gl Gf d₁ d₂ →
        Expr.Wf (retTy := retTy) Gv Gl Gf l₁ l₂ →
        Expr.Wf (retTy := retTy) Gv Gl Gf c₁ c₂ →
        Expr.Wf Gv Gl Gf (.mkSlice d₁ l₁ c₁) (.mkSlice d₂ l₂ c₂)
    | sliceLen {retTy t Gv Gl Gf} {e₁ e₂} :
        Expr.Wf (retTy := retTy) (t := .slice t) Gv Gl Gf e₁ e₂ →
        Expr.Wf Gv Gl Gf (.sliceLen e₁) (.sliceLen e₂)
    | sliceCap {retTy t Gv Gl Gf} {e₁ e₂} :
        Expr.Wf (retTy := retTy) (t := .slice t) Gv Gl Gf e₁ e₂ →
        Expr.Wf Gv Gl Gf (.sliceCap e₁) (.sliceCap e₂)
    | sliceData {retTy t Gv Gl Gf} {e₁ e₂} :
        Expr.Wf (retTy := retTy) (t := .slice t) Gv Gl Gf e₁ e₂ →
        Expr.Wf Gv Gl Gf (.sliceData e₁) (.sliceData e₂)
    | deref {retTy t Gv Gl Gf} {p₁ p₂} :
        Expr.Wf (retTy := retTy) (t := .ptr t) Gv Gl Gf p₁ p₂ →
        Expr.Wf Gv Gl Gf (.deref p₁) (.deref p₂)
    | store {retTy t Gv Gl Gf} {p₁ p₂ v₁ v₂} :
        Expr.Wf (retTy := retTy) (t := .ptr t) Gv Gl Gf p₁ p₂ →
        Expr.Wf (retTy := retTy) (t := t) Gv Gl Gf v₁ v₂ →
        Expr.Wf Gv Gl Gf (.store p₁ v₁) (.store p₂ v₂)
    | sliceIndex {retTy t Gv Gl Gf} {s₁ s₂ i₁ i₂} :
        Expr.Wf (retTy := retTy) (t := .slice t) Gv Gl Gf s₁ s₂ →
        Expr.Wf (retTy := retTy) Gv Gl Gf i₁ i₂ →
        Expr.Wf Gv Gl Gf (.sliceIndex s₁ i₁) (.sliceIndex s₂ i₂)
    | sliceStore {retTy t Gv Gl Gf} {s₁ s₂ i₁ i₂ v₁ v₂} :
        Expr.Wf (retTy := retTy) (t := .slice t) Gv Gl Gf s₁ s₂ →
        Expr.Wf (retTy := retTy) Gv Gl Gf i₁ i₂ →
        Expr.Wf (retTy := retTy) (t := t) Gv Gl Gf v₁ v₂ →
        Expr.Wf Gv Gl Gf (.sliceStore s₁ i₁ v₁) (.sliceStore s₂ i₂ v₂)
    | subslice {retTy t Gv Gl Gf} {s₁ s₂ lo₁ lo₂ hi₁ hi₂} :
        Expr.Wf (retTy := retTy) (t := .slice t) Gv Gl Gf s₁ s₂ →
        Expr.Wf (retTy := retTy) Gv Gl Gf lo₁ lo₂ →
        Expr.Wf (retTy := retTy) Gv Gl Gf hi₁ hi₂ →
        Expr.Wf Gv Gl Gf (.subslice s₁ lo₁ hi₁) (.subslice s₂ lo₂ hi₂)
    | let_ {retTy tx t Gv Gl Gf} {e₁ e₂} {k₁ : V₁ tx → Expr V₁ L₁ F₁ retTy t}
        {k₂ : V₂ tx → Expr V₂ L₂ F₂ retTy t} :
        Expr.Wf Gv Gl Gf e₁ e₂ →
        (∀ x₁ x₂, Expr.Wf (⟨tx, x₁, x₂⟩ :: Gv) Gl Gf (k₁ x₁) (k₂ x₂)) →
        Expr.Wf Gv Gl Gf (.let_ e₁ k₁) (.let_ e₂ k₂)
    | if_ {retTy t Gv Gl Gf} {c₁ c₂ t₁ t₂ e₁ e₂} :
        Expr.Wf (retTy := retTy) Gv Gl Gf c₁ c₂ →
        Expr.Wf (retTy := retTy) (t := t) Gv Gl Gf t₁ t₂ →
        Expr.Wf (retTy := retTy) (t := t) Gv Gl Gf e₁ e₂ →
        Expr.Wf Gv Gl Gf (.if_ c₁ t₁ e₁) (.if_ c₂ t₂ e₂)
    | switch_ {retTy scrutTy t Gv Gl Gf} {s₁ s₂ cs₁ cs₂} :
        Expr.Wf (retTy := retTy) (t := scrutTy) Gv Gl Gf s₁ s₂ →
        SwitchCases.Wf (retTy := retTy) (t := t) Gv Gl Gf cs₁ cs₂ →
        Expr.Wf Gv Gl Gf (.switch_ s₁ cs₁) (.switch_ s₂ cs₂)
    | match_ {retTy ts t Gv Gl Gf} {s₁ s₂ as₁ as₂} :
        Expr.Wf (retTy := retTy) (t := .tagged ts) Gv Gl Gf s₁ s₂ →
        MatchArms.Wf (retTy := retTy) (resTy := t) Gv Gl Gf as₁ as₂ →
        Expr.Wf Gv Gl Gf (.match_ s₁ as₁) (.match_ s₂ as₂)
    | matchNull {retTy u t Gv Gl Gf} {s₁ s₂ n₁ n₂}
        {p₁ : V₁ (.ptr u) → Expr V₁ L₁ F₁ retTy t}
        {p₂ : V₂ (.ptr u) → Expr V₂ L₂ F₂ retTy t} :
        Expr.Wf (retTy := retTy) Gv Gl Gf s₁ s₂ →
        Expr.Wf (retTy := retTy) Gv Gl Gf n₁ n₂ →
        (∀ x₁ x₂, Expr.Wf (⟨.ptr u, x₁, x₂⟩ :: Gv) Gl Gf (p₁ x₁) (p₂ x₂)) →
        Expr.Wf Gv Gl Gf (.matchNull s₁ n₁ p₁) (.matchNull s₂ n₂ p₂)
    | block {retTy t Gv Gl Gf}
        {b₁ : L₁ t → Expr V₁ L₁ F₁ retTy t} {b₂ : L₂ t → Expr V₂ L₂ F₂ retTy t} :
        (∀ l₁ l₂, Expr.Wf Gv (⟨t, l₁, l₂⟩ :: Gl) Gf (b₁ l₁) (b₂ l₂)) →
        Expr.Wf Gv Gl Gf (.block b₁) (.block b₂)
    | loop {retTy st t Gv Gl Gf} {i₁ i₂}
        {b₁ : L₁ st → L₁ t → V₁ st → Expr V₁ L₁ F₁ retTy st}
        {b₂ : L₂ st → L₂ t → V₂ st → Expr V₂ L₂ F₂ retTy st} :
        Expr.Wf Gv Gl Gf i₁ i₂ →
        (∀ c₁ c₂ k₁ k₂ s₁ s₂,
          Expr.Wf (⟨st, s₁, s₂⟩ :: Gv) (⟨st, c₁, c₂⟩ :: ⟨t, k₁, k₂⟩ :: Gl) Gf
            (b₁ c₁ k₁ s₁) (b₂ c₂ k₂ s₂)) →
        Expr.Wf Gv Gl Gf (.loop i₁ b₁) (.loop i₂ b₂)
    | jump {retTy u t Gv Gl Gf} {l₁ : L₁ u} {l₂ : L₂ u} {e₁ e₂} :
        ⟨u, l₁, l₂⟩ ∈ Gl →
        Expr.Wf (retTy := retTy) Gv Gl Gf e₁ e₂ →
        Expr.Wf (t := t) Gv Gl Gf (.jump l₁ e₁) (.jump l₂ e₂)
    | ret {retTy t Gv Gl Gf} {e₁ e₂} :
        Expr.Wf (retTy := retTy) Gv Gl Gf e₁ e₂ →
        Expr.Wf (t := t) Gv Gl Gf (.ret e₁) (.ret e₂)
    | abort {retTy t Gv Gl Gf} (reason : AbortReason) :
        Expr.Wf (retTy := retTy) (t := t) Gv Gl Gf (.abort reason) (.abort reason)
    | absurd {retTy t Gv Gl Gf} {e₁ e₂} :
        Expr.Wf (retTy := retTy) Gv Gl Gf e₁ e₂ →
        Expr.Wf (t := t) Gv Gl Gf (.absurd e₁) (.absurd e₂)
    | defer_ {retTy t Gv Gl Gf} {c₁ c₂ b₁ b₂} :
        Expr.NoRet c₁ →
        Expr.NoRet c₂ →
        Expr.Wf Gv ([] : LblCtx L₁ L₂) Gf c₁ c₂ →
        Expr.Wf (retTy := retTy) (t := t) Gv Gl Gf b₁ b₂ →
        Expr.Wf Gv Gl Gf (.defer_ c₁ b₁) (.defer_ c₂ b₂)
    | call {retTy as r Gv Gl Gf} {f₁ : F₁ as r} {f₂ : F₂ as r} {es₁ es₂} :
        ⟨(as, r), f₁, f₂⟩ ∈ Gf →
        ExprList.Wf (retTy := retTy) Gv Gl Gf es₁ es₂ →
        Expr.Wf Gv Gl Gf (.call f₁ es₁) (.call f₂ es₂)

  /-- Context-based relational parametricity on `ExprList`. -/
  inductive ExprList.Wf : {retTy : HareTy} → {ts : List HareTy} →
      VarCtx V₁ V₂ → LblCtx L₁ L₂ → FnCtx F₁ F₂ →
      ExprList V₁ L₁ F₁ retTy ts → ExprList V₂ L₂ F₂ retTy ts → Prop where
    | nil {retTy Gv Gl Gf} : ExprList.Wf (retTy := retTy) Gv Gl Gf .nil .nil
    | cons {retTy t ts Gv Gl Gf} {h₁ h₂ t₁ t₂} :
        Expr.Wf (retTy := retTy) (t := t) Gv Gl Gf h₁ h₂ →
        ExprList.Wf (retTy := retTy) (ts := ts) Gv Gl Gf t₁ t₂ →
        ExprList.Wf Gv Gl Gf (.cons h₁ t₁) (.cons h₂ t₂)

  /-- Context-based relational parametricity on `ExprFields`. -/
  inductive ExprFields.Wf : {retTy : HareTy} → {fs : StructFields} →
      VarCtx V₁ V₂ → LblCtx L₁ L₂ → FnCtx F₁ F₂ →
      ExprFields V₁ L₁ F₁ retTy fs → ExprFields V₂ L₂ F₂ retTy fs → Prop where
    | nil {retTy Gv Gl Gf} : ExprFields.Wf (retTy := retTy) Gv Gl Gf .nil .nil
    | cons {retTy nm t fs Gv Gl Gf} {h₁ h₂ t₁ t₂} :
        Expr.Wf (retTy := retTy) (t := t) Gv Gl Gf h₁ h₂ →
        ExprFields.Wf (retTy := retTy) (fs := fs) Gv Gl Gf t₁ t₂ →
        ExprFields.Wf (fs := (nm, t) :: fs) Gv Gl Gf (.cons h₁ t₁) (.cons h₂ t₂)

  /-- Context-based relational parametricity on `MatchArms`. -/
  inductive MatchArms.Wf : {retTy resTy : HareTy} → {ts : List HareTy} →
      VarCtx V₁ V₂ → LblCtx L₁ L₂ → FnCtx F₁ F₂ →
      MatchArms V₁ L₁ F₁ retTy resTy ts → MatchArms V₂ L₂ F₂ retTy resTy ts → Prop where
    | nil {retTy resTy Gv Gl Gf} :
        MatchArms.Wf (retTy := retTy) (resTy := resTy) Gv Gl Gf .nil .nil
    | cons {retTy resTy t ts Gv Gl Gf}
        {a₁ : V₁ t → Expr V₁ L₁ F₁ retTy resTy} {a₂ : V₂ t → Expr V₂ L₂ F₂ retTy resTy}
        {r₁ r₂} :
        (∀ x₁ x₂, Expr.Wf (⟨t, x₁, x₂⟩ :: Gv) Gl Gf (a₁ x₁) (a₂ x₂)) →
        MatchArms.Wf (ts := ts) Gv Gl Gf r₁ r₂ →
        MatchArms.Wf Gv Gl Gf (.cons a₁ r₁) (.cons a₂ r₂)

  /-- Context-based relational parametricity on `SwitchCases`. -/
  inductive SwitchCases.Wf : {retTy scrutTy t : HareTy} →
      VarCtx V₁ V₂ → LblCtx L₁ L₂ → FnCtx F₁ F₂ →
      SwitchCases V₁ L₁ F₁ retTy scrutTy t → SwitchCases V₂ L₂ F₂ retTy scrutTy t → Prop where
    | default {retTy scrutTy t Gv Gl Gf} {b₁ b₂} :
        Expr.Wf (retTy := retTy) (t := t) Gv Gl Gf b₁ b₂ →
        SwitchCases.Wf (scrutTy := scrutTy) Gv Gl Gf (.default b₁) (.default b₂)
    | case {retTy scrutTy t Gv Gl Gf} (pat : Val scrutTy) {b₁ b₂ r₁ r₂} :
        Expr.Wf (retTy := retTy) (t := t) Gv Gl Gf b₁ b₂ →
        SwitchCases.Wf Gv Gl Gf r₁ r₂ →
        SwitchCases.Wf Gv Gl Gf (.case pat b₁ r₁) (.case pat b₂ r₂)
end

/-- Context-based relational parametricity on `FnBodies`. -/
inductive FnBodies.Wf : {sigs : List FnSig} → FnCtx F₁ F₂ →
    FnBodies V₁ L₁ F₁ sigs → FnBodies V₂ L₂ F₂ sigs → Prop where
  | nil {Gf} : FnBodies.Wf Gf .nil .nil
  | cons {as r} {sigs : List FnSig} {Gf}
      {b₁ : Tup V₁ as → Expr V₁ L₁ F₁ r r} {b₂ : Tup V₂ as → Expr V₂ L₂ F₂ r r}
      {bs₁ : FnBodies V₁ L₁ F₁ sigs} {bs₂ : FnBodies V₂ L₂ F₂ sigs} :
      (∀ xs₁ xs₂, Expr.Wf (Tup.zip xs₁ xs₂) ([] : LblCtx L₁ L₂) Gf (b₁ xs₁) (b₂ xs₂)) →
      FnBodies.Wf Gf bs₁ bs₂ →
      FnBodies.Wf Gf (.cons b₁ bs₁) (.cons b₂ bs₂)

/-- Context-based relational parametricity on `Module`. -/
inductive Module.Wf : {exports : List FnSig} → FnCtx F₁ F₂ →
    Module V₁ L₁ F₁ exports → Module V₂ L₂ F₂ exports → Prop where
  | letFn {exports as r Gf} (name : String)
      {b₁ : Tup V₁ as → Expr V₁ L₁ F₁ r r} {b₂ : Tup V₂ as → Expr V₂ L₂ F₂ r r}
      {k₁ : F₁ as r → Module V₁ L₁ F₁ exports} {k₂ : F₂ as r → Module V₂ L₂ F₂ exports} :
      (∀ xs₁ xs₂, Expr.Wf (Tup.zip xs₁ xs₂) ([] : LblCtx L₁ L₂) Gf (b₁ xs₁) (b₂ xs₂)) →
      (∀ f₁ f₂, Module.Wf (⟨(as, r), f₁, f₂⟩ :: Gf) (k₁ f₁) (k₂ f₂)) →
      Module.Wf Gf (.letFn name b₁ k₁) (.letFn name b₂ k₂)
  | letMutRec {exports sigs Gf} (names : Tup (fun _ : FnSig => String) sigs)
      {bs₁ : FnTup F₁ sigs → FnBodies V₁ L₁ F₁ sigs}
      {bs₂ : FnTup F₂ sigs → FnBodies V₂ L₂ F₂ sigs}
      {k₁ : FnTup F₁ sigs → Module V₁ L₁ F₁ exports}
      {k₂ : FnTup F₂ sigs → Module V₂ L₂ F₂ exports} :
      (∀ fs₁ fs₂, FnBodies.Wf (Tup.zip fs₁ fs₂ ++ Gf) (bs₁ fs₁) (bs₂ fs₂)) →
      (∀ fs₁ fs₂, Module.Wf (Tup.zip fs₁ fs₂ ++ Gf) (k₁ fs₁) (k₂ fs₂)) →
      Module.Wf Gf (.letMutRec names bs₁ k₁) (.letMutRec names bs₂ k₂)
  | export_ {exports Gf} {fs₁ fs₂} :
      TRel (fun sig f₁ f₂ => ⟨sig, f₁, f₂⟩ ∈ Gf) fs₁ fs₂ →
      Module.Wf (exports := exports) Gf (.export_ fs₁) (.export_ fs₂)

end WfDefs

/-- Closed PHOAS well-formedness of a `Func`. -/
def Func.Wf {as : List HareTy} {r : HareTy} (f : Func as r) : Prop :=
  ∀ (V₁ V₂ : HareTy → Type) (L₁ L₂ : HareTy → Type) (F₁ F₂ : List HareTy → HareTy → Type)
    (xs₁ : Tup V₁ as) (xs₂ : Tup V₂ as),
    Expr.Wf (Tup.zip xs₁ xs₂) ([] : LblCtx L₁ L₂) ([] : FnCtx F₁ F₂)
      (f V₁ L₁ F₁ xs₁) (f V₂ L₂ F₂ xs₂)

/-- Closed PHOAS well-formedness of a `ClosedModule`. -/
def ClosedModule.Wf {exports : List FnSig} (M : ClosedModule exports) : Prop :=
  ∀ (V₁ V₂ : HareTy → Type) (L₁ L₂ : HareTy → Type) (F₁ F₂ : List HareTy → HareTy → Type),
    Module.Wf ([] : FnCtx F₁ F₂) (M V₁ L₁ F₁) (M V₂ L₂ F₂)

/-! ## 3. Relation-Based PHOAS Simulation (`Expr.Sim`, `Module.Sim`) -/

section SimDefs
variable {V₁ V₂ : HareTy → Type} {L₁ L₂ : HareTy → Type}
  {F₁ F₂ : List HareTy → HareTy → Type}
  (RV : ∀ t, V₁ t → V₂ t → Prop)
  (RL : ∀ t, L₁ t → L₂ t → Prop)
  (RF : ∀ as r, F₁ as r → F₂ as r → Prop)

mutual
  /-- Relation-based PHOAS simulation across arbitrary `(RV, RL, RF)` relations.
  Directly consumed by `Wp.mono`, `Wp.frame`, and `Hare → LeanQbe.T` compiler soundness. -/
  inductive Expr.Sim : {retTy t : HareTy} →
      Expr V₁ L₁ F₁ retTy t → Expr V₂ L₂ F₂ retTy t → Prop where
    | var {retTy t} {x₁ : V₁ t} {x₂ : V₂ t} :
        RV t x₁ x₂ → Expr.Sim (retTy := retTy) (.var x₁) (.var x₂)
    | const {retTy t} (v : Val t) :
        Expr.Sim (retTy := retTy) (.const v) (.const v)
    | unop {retTy a b} (op : UnOp a b) {e₁ e₂} :
        Expr.Sim (retTy := retTy) e₁ e₂ → Expr.Sim (.unop op e₁) (.unop op e₂)
    | binop {retTy a b c} (op : BinOp a b c) {l₁ l₂ r₁ r₂} :
        Expr.Sim (retTy := retTy) l₁ l₂ → Expr.Sim (retTy := retTy) r₁ r₂ →
        Expr.Sim (.binop op l₁ r₁) (.binop op l₂ r₂)
    | cast {retTy a b} (op : CastOp a b) {e₁ e₂} :
        Expr.Sim (retTy := retTy) e₁ e₂ → Expr.Sim (.cast op e₁) (.cast op e₂)
    | isType {retTy t ts} (m : Member t ts) {e₁ e₂} :
        Expr.Sim (retTy := retTy) e₁ e₂ → Expr.Sim (.isType m e₁) (.isType m e₂)
    | isNull {retTy t} {e₁ e₂} :
        Expr.Sim (retTy := retTy) (t := .nullablePtr t) e₁ e₂ →
        Expr.Sim (.isNull e₁) (.isNull e₂)
    | mkTuple {retTy ts} {es₁ es₂} :
        ExprList.Sim (retTy := retTy) (ts := ts) es₁ es₂ →
        Expr.Sim (.mkTuple es₁) (.mkTuple es₂)
    | projTuple {retTy ts t} (m : Member t ts) {e₁ e₂} :
        Expr.Sim (retTy := retTy) e₁ e₂ → Expr.Sim (.projTuple m e₁) (.projTuple m e₂)
    | mkStruct {retTy} (name : String) (packed : Bool) {fs} {es₁ es₂} :
        ExprFields.Sim (retTy := retTy) (fs := fs) es₁ es₂ →
        Expr.Sim (.mkStruct name packed es₁) (.mkStruct name packed es₂)
    | projStruct {retTy name packed fs nm t} (m : Member (nm, t) fs) {e₁ e₂} :
        Expr.Sim (retTy := retTy) (t := .struct name packed fs) e₁ e₂ →
        Expr.Sim (.projStruct m e₁) (.projStruct m e₂)
    | mkSlice {retTy t} {d₁ d₂ l₁ l₂ c₁ c₂} :
        Expr.Sim (retTy := retTy) (t := .nullablePtr t) d₁ d₂ →
        Expr.Sim (retTy := retTy) l₁ l₂ → Expr.Sim (retTy := retTy) c₁ c₂ →
        Expr.Sim (.mkSlice d₁ l₁ c₁) (.mkSlice d₂ l₂ c₂)
    | sliceLen {retTy t} {e₁ e₂} :
        Expr.Sim (retTy := retTy) (t := .slice t) e₁ e₂ → Expr.Sim (.sliceLen e₁) (.sliceLen e₂)
    | sliceCap {retTy t} {e₁ e₂} :
        Expr.Sim (retTy := retTy) (t := .slice t) e₁ e₂ → Expr.Sim (.sliceCap e₁) (.sliceCap e₂)
    | sliceData {retTy t} {e₁ e₂} :
        Expr.Sim (retTy := retTy) (t := .slice t) e₁ e₂ → Expr.Sim (.sliceData e₁) (.sliceData e₂)
    | deref {retTy t} {p₁ p₂} :
        Expr.Sim (retTy := retTy) (t := .ptr t) p₁ p₂ → Expr.Sim (.deref p₁) (.deref p₂)
    | store {retTy t} {p₁ p₂ v₁ v₂} :
        Expr.Sim (retTy := retTy) (t := .ptr t) p₁ p₂ →
        Expr.Sim (retTy := retTy) (t := t) v₁ v₂ → Expr.Sim (.store p₁ v₁) (.store p₂ v₂)
    | sliceIndex {retTy t} {s₁ s₂ i₁ i₂} :
        Expr.Sim (retTy := retTy) (t := .slice t) s₁ s₂ →
        Expr.Sim (retTy := retTy) i₁ i₂ → Expr.Sim (.sliceIndex s₁ i₁) (.sliceIndex s₂ i₂)
    | sliceStore {retTy t} {s₁ s₂ i₁ i₂ v₁ v₂} :
        Expr.Sim (retTy := retTy) (t := .slice t) s₁ s₂ →
        Expr.Sim (retTy := retTy) i₁ i₂ →
        Expr.Sim (retTy := retTy) (t := t) v₁ v₂ →
        Expr.Sim (.sliceStore s₁ i₁ v₁) (.sliceStore s₂ i₂ v₂)
    | subslice {retTy t} {s₁ s₂ lo₁ lo₂ hi₁ hi₂} :
        Expr.Sim (retTy := retTy) (t := .slice t) s₁ s₂ →
        Expr.Sim (retTy := retTy) lo₁ lo₂ → Expr.Sim (retTy := retTy) hi₁ hi₂ →
        Expr.Sim (.subslice s₁ lo₁ hi₁) (.subslice s₂ lo₂ hi₂)
    | let_ {retTy tx t} {e₁ e₂} {k₁ : V₁ tx → Expr V₁ L₁ F₁ retTy t}
        {k₂ : V₂ tx → Expr V₂ L₂ F₂ retTy t} :
        Expr.Sim e₁ e₂ →
        (∀ x₁ x₂, RV tx x₁ x₂ → Expr.Sim (k₁ x₁) (k₂ x₂)) →
        Expr.Sim (.let_ e₁ k₁) (.let_ e₂ k₂)
    | if_ {retTy t} {c₁ c₂ t₁ t₂ e₁ e₂} :
        Expr.Sim (retTy := retTy) c₁ c₂ →
        Expr.Sim (retTy := retTy) (t := t) t₁ t₂ →
        Expr.Sim (retTy := retTy) (t := t) e₁ e₂ →
        Expr.Sim (.if_ c₁ t₁ e₁) (.if_ c₂ t₂ e₂)
    | switch_ {retTy scrutTy t} {s₁ s₂ cs₁ cs₂} :
        Expr.Sim (retTy := retTy) (t := scrutTy) s₁ s₂ →
        SwitchCases.Sim (retTy := retTy) (t := t) cs₁ cs₂ →
        Expr.Sim (.switch_ s₁ cs₁) (.switch_ s₂ cs₂)
    | match_ {retTy ts t} {s₁ s₂ as₁ as₂} :
        Expr.Sim (retTy := retTy) (t := .tagged ts) s₁ s₂ →
        MatchArms.Sim (retTy := retTy) (resTy := t) as₁ as₂ →
        Expr.Sim (.match_ s₁ as₁) (.match_ s₂ as₂)
    | matchNull {retTy u t} {s₁ s₂ n₁ n₂}
        {p₁ : V₁ (.ptr u) → Expr V₁ L₁ F₁ retTy t}
        {p₂ : V₂ (.ptr u) → Expr V₂ L₂ F₂ retTy t} :
        Expr.Sim (retTy := retTy) s₁ s₂ → Expr.Sim (retTy := retTy) n₁ n₂ →
        (∀ x₁ x₂, RV (.ptr u) x₁ x₂ → Expr.Sim (p₁ x₁) (p₂ x₂)) →
        Expr.Sim (.matchNull s₁ n₁ p₁) (.matchNull s₂ n₂ p₂)
    | block {retTy t}
        {b₁ : L₁ t → Expr V₁ L₁ F₁ retTy t} {b₂ : L₂ t → Expr V₂ L₂ F₂ retTy t} :
        (∀ l₁ l₂, RL t l₁ l₂ → Expr.Sim (b₁ l₁) (b₂ l₂)) →
        Expr.Sim (.block b₁) (.block b₂)
    | loop {retTy st t} {i₁ i₂}
        {b₁ : L₁ st → L₁ t → V₁ st → Expr V₁ L₁ F₁ retTy st}
        {b₂ : L₂ st → L₂ t → V₂ st → Expr V₂ L₂ F₂ retTy st} :
        Expr.Sim i₁ i₂ →
        (∀ c₁ c₂ k₁ k₂ s₁ s₂, RL st c₁ c₂ → RL t k₁ k₂ → RV st s₁ s₂ →
          Expr.Sim (b₁ c₁ k₁ s₁) (b₂ c₂ k₂ s₂)) →
        Expr.Sim (.loop i₁ b₁) (.loop i₂ b₂)
    | jump {retTy u t} {l₁ : L₁ u} {l₂ : L₂ u} {e₁ e₂} :
        RL u l₁ l₂ → Expr.Sim (retTy := retTy) e₁ e₂ →
        Expr.Sim (t := t) (.jump l₁ e₁) (.jump l₂ e₂)
    | ret {retTy t} {e₁ e₂} :
        Expr.Sim (retTy := retTy) e₁ e₂ → Expr.Sim (t := t) (.ret e₁) (.ret e₂)
    | abort {retTy t} (reason : AbortReason) :
        Expr.Sim (retTy := retTy) (t := t) (.abort reason) (.abort reason)
    | absurd {retTy t} {e₁ e₂} :
        Expr.Sim (retTy := retTy) e₁ e₂ → Expr.Sim (t := t) (.absurd e₁) (.absurd e₂)
    | defer_ {retTy t} {c₁ c₂ b₁ b₂} :
        Expr.Sim c₁ c₂ → Expr.Sim (retTy := retTy) (t := t) b₁ b₂ →
        Expr.Sim (.defer_ c₁ b₁) (.defer_ c₂ b₂)
    | call {retTy as r} {f₁ : F₁ as r} {f₂ : F₂ as r} {es₁ es₂} :
        RF as r f₁ f₂ → ExprList.Sim (retTy := retTy) es₁ es₂ →
        Expr.Sim (.call f₁ es₁) (.call f₂ es₂)

  /-- Relation-based simulation on `ExprList`. -/
  inductive ExprList.Sim : {retTy : HareTy} → {ts : List HareTy} →
      ExprList V₁ L₁ F₁ retTy ts → ExprList V₂ L₂ F₂ retTy ts → Prop where
    | nil {retTy} : ExprList.Sim (retTy := retTy) .nil .nil
    | cons {retTy t ts} {h₁ h₂ t₁ t₂} :
        Expr.Sim (retTy := retTy) (t := t) h₁ h₂ →
        ExprList.Sim (retTy := retTy) (ts := ts) t₁ t₂ →
        ExprList.Sim (.cons h₁ t₁) (.cons h₂ t₂)

  /-- Relation-based simulation on `ExprFields`. -/
  inductive ExprFields.Sim : {retTy : HareTy} → {fs : StructFields} →
      ExprFields V₁ L₁ F₁ retTy fs → ExprFields V₂ L₂ F₂ retTy fs → Prop where
    | nil {retTy} : ExprFields.Sim (retTy := retTy) .nil .nil
    | cons {retTy nm t fs} {h₁ h₂ t₁ t₂} :
        Expr.Sim (retTy := retTy) (t := t) h₁ h₂ →
        ExprFields.Sim (retTy := retTy) (fs := fs) t₁ t₂ →
        ExprFields.Sim (fs := (nm, t) :: fs) (.cons h₁ t₁) (.cons h₂ t₂)

  /-- Relation-based simulation on `MatchArms`. -/
  inductive MatchArms.Sim : {retTy resTy : HareTy} → {ts : List HareTy} →
      MatchArms V₁ L₁ F₁ retTy resTy ts → MatchArms V₂ L₂ F₂ retTy resTy ts → Prop where
    | nil {retTy resTy} : MatchArms.Sim (retTy := retTy) (resTy := resTy) .nil .nil
    | cons {retTy resTy t ts}
        {a₁ : V₁ t → Expr V₁ L₁ F₁ retTy resTy} {a₂ : V₂ t → Expr V₂ L₂ F₂ retTy resTy}
        {r₁ r₂} :
        (∀ x₁ x₂, RV t x₁ x₂ → Expr.Sim (a₁ x₁) (a₂ x₂)) →
        MatchArms.Sim (ts := ts) r₁ r₂ →
        MatchArms.Sim (.cons a₁ r₁) (.cons a₂ r₂)

  /-- Relation-based simulation on `SwitchCases`. -/
  inductive SwitchCases.Sim : {retTy scrutTy t : HareTy} →
      SwitchCases V₁ L₁ F₁ retTy scrutTy t → SwitchCases V₂ L₂ F₂ retTy scrutTy t → Prop where
    | default {retTy scrutTy t} {b₁ b₂} :
        Expr.Sim (retTy := retTy) (t := t) b₁ b₂ →
        SwitchCases.Sim (scrutTy := scrutTy) (.default b₁) (.default b₂)
    | case {retTy scrutTy t} (pat : Val scrutTy) {b₁ b₂ r₁ r₂} :
        Expr.Sim (retTy := retTy) (t := t) b₁ b₂ →
        SwitchCases.Sim r₁ r₂ →
        SwitchCases.Sim (.case pat b₁ r₁) (.case pat b₂ r₂)
end

/-- Relation-based simulation on `FnBodies` (quantifying freshly over `RL` per body). -/
inductive FnBodies.Sim : {sigs : List FnSig} →
    FnBodies V₁ L₁ F₁ sigs → FnBodies V₂ L₂ F₂ sigs → Prop where
  | nil : FnBodies.Sim .nil .nil
  | cons {as r} {sigs : List FnSig}
      {b₁ : Tup V₁ as → Expr V₁ L₁ F₁ r r} {b₂ : Tup V₂ as → Expr V₂ L₂ F₂ r r}
      {bs₁ : FnBodies V₁ L₁ F₁ sigs} {bs₂ : FnBodies V₂ L₂ F₂ sigs} :
      (∀ (RL' : ∀ t, L₁ t → L₂ t → Prop) (xs₁ : Tup V₁ as) (xs₂ : Tup V₂ as),
        TRel RV xs₁ xs₂ → Expr.Sim RV RL' RF (b₁ xs₁) (b₂ xs₂)) →
      FnBodies.Sim bs₁ bs₂ →
      FnBodies.Sim (.cons b₁ bs₁) (.cons b₂ bs₂)

/-- Relation-based simulation on `Module` (quantifying freshly over `RL` per function body). -/
inductive Module.Sim : {exports : List FnSig} →
    Module V₁ L₁ F₁ exports → Module V₂ L₂ F₂ exports → Prop where
  | letFn {exports as r} (name : String)
      {b₁ : Tup V₁ as → Expr V₁ L₁ F₁ r r} {b₂ : Tup V₂ as → Expr V₂ L₂ F₂ r r}
      {k₁ : F₁ as r → Module V₁ L₁ F₁ exports} {k₂ : F₂ as r → Module V₂ L₂ F₂ exports} :
      (∀ (RL' : ∀ t, L₁ t → L₂ t → Prop) (xs₁ : Tup V₁ as) (xs₂ : Tup V₂ as),
        TRel RV xs₁ xs₂ → Expr.Sim RV RL' RF (b₁ xs₁) (b₂ xs₂)) →
      (∀ f₁ f₂, RF as r f₁ f₂ → Module.Sim (k₁ f₁) (k₂ f₂)) →
      Module.Sim (.letFn name b₁ k₁) (.letFn name b₂ k₂)
  | letMutRec {exports sigs} (names : Tup (fun _ : FnSig => String) sigs)
      {bs₁ : FnTup F₁ sigs → FnBodies V₁ L₁ F₁ sigs}
      {bs₂ : FnTup F₂ sigs → FnBodies V₂ L₂ F₂ sigs}
      {k₁ : FnTup F₁ sigs → Module V₁ L₁ F₁ exports}
      {k₂ : FnTup F₂ sigs → Module V₂ L₂ F₂ exports} :
      (∀ fs₁ fs₂, TRel (fun (sig : FnSig) f₁ f₂ => RF sig.1 sig.2 f₁ f₂) fs₁ fs₂ →
        FnBodies.Sim RV RF (bs₁ fs₁) (bs₂ fs₂)) →
      (∀ fs₁ fs₂, TRel (fun (sig : FnSig) f₁ f₂ => RF sig.1 sig.2 f₁ f₂) fs₁ fs₂ →
        Module.Sim (k₁ fs₁) (k₂ fs₂)) →
      Module.Sim (.letMutRec names bs₁ k₁) (.letMutRec names bs₂ k₂)
  | export_ {exports} {fs₁ fs₂} :
      TRel (fun sig f₁ f₂ => RF sig.1 sig.2 f₁ f₂) fs₁ fs₂ →
      Module.Sim (exports := exports) (.export_ fs₁) (.export_ fs₂)

end SimDefs

end

/-! ## 4. Context Weakening & `Wf → Sim` Bridge Theorems (`<= std3`) -/

public section

open LeanQbe.T (Ctx Member Tup TRel)

section WfLemmas
variable {V₁ V₂ : HareTy → Type} {L₁ L₂ : HareTy → Type}
  {F₁ F₂ : List HareTy → HareTy → Type}

private theorem mem_cons_mono {α : Type} {x : α} {xs ys : List α}
    (h : ∀ p, p ∈ xs → p ∈ ys) : ∀ p, p ∈ x :: xs → p ∈ x :: ys := by
  intro p hp
  cases hp with
  | head => exact .head _
  | tail _ hp' => exact .tail _ (h _ hp')

mutual
  /-- Context weakening for `Expr.Wf`. -/
  theorem Expr.Wf.mono : {retTy t : HareTy} → {Gv : VarCtx V₁ V₂} → {Gl : LblCtx L₁ L₂} →
      {Gf : FnCtx F₁ F₂} → {e₁ : Expr V₁ L₁ F₁ retTy t} → {e₂ : Expr V₂ L₂ F₂ retTy t} →
      Expr.Wf Gv Gl Gf e₁ e₂ →
      ∀ {Gv' : VarCtx V₁ V₂} {Gl' : LblCtx L₁ L₂} {Gf' : FnCtx F₁ F₂},
        (∀ p, p ∈ Gv → p ∈ Gv') → (∀ p, p ∈ Gl → p ∈ Gl') → (∀ p, p ∈ Gf → p ∈ Gf') →
        Expr.Wf Gv' Gl' Gf' e₁ e₂
    | _, _, _, _, _, _, _, .var hm, _, _, _, hv, _, _ => .var (hv _ hm)
    | _, _, _, _, _, _, _, .const v, _, _, _, _, _, _ => .const v
    | _, _, _, _, _, _, _, .unop op he, _, _, _, hv, hl, hf => .unop op (he.mono hv hl hf)
    | _, _, _, _, _, _, _, .binop op h1 h2, _, _, _, hv, hl, hf =>
        .binop op (h1.mono hv hl hf) (h2.mono hv hl hf)
    | _, _, _, _, _, _, _, .cast op he, _, _, _, hv, hl, hf => .cast op (he.mono hv hl hf)
    | _, _, _, _, _, _, _, .isType m he, _, _, _, hv, hl, hf => .isType m (he.mono hv hl hf)
    | _, _, _, _, _, _, _, .isNull he, _, _, _, hv, hl, hf => .isNull (he.mono hv hl hf)
    | _, _, _, _, _, _, _, .mkTuple hes, _, _, _, hv, hl, hf => .mkTuple (hes.mono hv hl hf)
    | _, _, _, _, _, _, _, .projTuple m he, _, _, _, hv, hl, hf => .projTuple m (he.mono hv hl hf)
    | _, _, _, _, _, _, _, .mkStruct nm pk hes, _, _, _, hv, hl, hf =>
        .mkStruct nm pk (hes.mono hv hl hf)
    | _, _, _, _, _, _, _, .projStruct m he, _, _, _, hv, hl, hf => .projStruct m (he.mono hv hl hf)
    | _, _, _, _, _, _, _, .mkSlice hd hlen hcap, _, _, _, hv, hl, hf =>
        .mkSlice (hd.mono hv hl hf) (hlen.mono hv hl hf) (hcap.mono hv hl hf)
    | _, _, _, _, _, _, _, .sliceLen he, _, _, _, hv, hl, hf => .sliceLen (he.mono hv hl hf)
    | _, _, _, _, _, _, _, .sliceCap he, _, _, _, hv, hl, hf => .sliceCap (he.mono hv hl hf)
    | _, _, _, _, _, _, _, .sliceData he, _, _, _, hv, hl, hf => .sliceData (he.mono hv hl hf)
    | _, _, _, _, _, _, _, .deref hp, _, _, _, hv, hl, hf => .deref (hp.mono hv hl hf)
    | _, _, _, _, _, _, _, .store hp hval, _, _, _, hv, hl, hf =>
        .store (hp.mono hv hl hf) (hval.mono hv hl hf)
    | _, _, _, _, _, _, _, .sliceIndex hs hi, _, _, _, hv, hl, hf =>
        .sliceIndex (hs.mono hv hl hf) (hi.mono hv hl hf)
    | _, _, _, _, _, _, _, .sliceStore hs hi hval, _, _, _, hv, hl, hf =>
        .sliceStore (hs.mono hv hl hf) (hi.mono hv hl hf) (hval.mono hv hl hf)
    | _, _, _, _, _, _, _, .subslice hs hlo hhi, _, _, _, hv, hl, hf =>
        .subslice (hs.mono hv hl hf) (hlo.mono hv hl hf) (hhi.mono hv hl hf)
    | _, _, _, _, _, _, _, .let_ he hk, _, _, _, hv, hl, hf =>
        .let_ (he.mono hv hl hf) (fun x₁ x₂ => (hk x₁ x₂).mono (mem_cons_mono hv) hl hf)
    | _, _, _, _, _, _, _, .if_ hc ht he, _, _, _, hv, hl, hf =>
        .if_ (hc.mono hv hl hf) (ht.mono hv hl hf) (he.mono hv hl hf)
    | _, _, _, _, _, _, _, .switch_ hs hcs, _, _, _, hv, hl, hf =>
        .switch_ (hs.mono hv hl hf) (hcs.mono hv hl hf)
    | _, _, _, _, _, _, _, .match_ hs has, _, _, _, hv, hl, hf =>
        .match_ (hs.mono hv hl hf) (has.mono hv hl hf)
    | _, _, _, _, _, _, _, .matchNull hs hn hp, _, _, _, hv, hl, hf =>
        .matchNull (hs.mono hv hl hf) (hn.mono hv hl hf)
          (fun x₁ x₂ => (hp x₁ x₂).mono (mem_cons_mono hv) hl hf)
    | _, _, _, _, _, _, _, .block hb, _, _, _, hv, hl, hf =>
        .block (fun l₁ l₂ => (hb l₁ l₂).mono hv (mem_cons_mono hl) hf)
    | _, _, _, _, _, _, _, .loop hi hb, _, _, _, hv, hl, hf =>
        .loop (hi.mono hv hl hf) fun c₁ c₂ k₁ k₂ s₁ s₂ =>
          (hb c₁ c₂ k₁ k₂ s₁ s₂).mono (mem_cons_mono hv)
            (mem_cons_mono (mem_cons_mono hl)) hf
    | _, _, _, _, _, _, _, .jump hm he, _, _, _, hv, hl, hf => .jump (hl _ hm) (he.mono hv hl hf)
    | _, _, _, _, _, _, _, .ret he, _, _, _, hv, hl, hf => .ret (he.mono hv hl hf)
    | _, _, _, _, _, _, _, .abort r, _, _, _, _, _, _ => .abort r
    | _, _, _, _, _, _, _, .absurd he, _, _, _, hv, hl, hf => .absurd (he.mono hv hl hf)
    | _, _, _, _, _, _, _, .defer_ hnr₁ hnr₂ hc hb, _, _, _, hv, hl, hf =>
        .defer_ hnr₁ hnr₂ (hc.mono hv (fun _ hm => hm) hf) (hb.mono hv hl hf)
    | _, _, _, _, _, _, _, .call hm hes, _, _, _, hv, hl, hf => .call (hf _ hm) (hes.mono hv hl hf)

  /-- Context weakening for `ExprList.Wf`. -/
  theorem ExprList.Wf.mono : {retTy : HareTy} → {ts : List HareTy} →
      {Gv : VarCtx V₁ V₂} → {Gl : LblCtx L₁ L₂} → {Gf : FnCtx F₁ F₂} →
      {es₁ : ExprList V₁ L₁ F₁ retTy ts} → {es₂ : ExprList V₂ L₂ F₂ retTy ts} →
      ExprList.Wf Gv Gl Gf es₁ es₂ →
      ∀ {Gv' : VarCtx V₁ V₂} {Gl' : LblCtx L₁ L₂} {Gf' : FnCtx F₁ F₂},
        (∀ p, p ∈ Gv → p ∈ Gv') → (∀ p, p ∈ Gl → p ∈ Gl') → (∀ p, p ∈ Gf → p ∈ Gf') →
        ExprList.Wf Gv' Gl' Gf' es₁ es₂
    | _, _, _, _, _, _, _, .nil, _, _, _, _, _, _ => .nil
    | _, _, _, _, _, _, _, .cons hh ht, _, _, _, hv, hl, hf =>
        .cons (hh.mono hv hl hf) (ht.mono hv hl hf)

  /-- Context weakening for `ExprFields.Wf`. -/
  theorem ExprFields.Wf.mono : {retTy : HareTy} → {fs : StructFields} →
      {Gv : VarCtx V₁ V₂} → {Gl : LblCtx L₁ L₂} → {Gf : FnCtx F₁ F₂} →
      {es₁ : ExprFields V₁ L₁ F₁ retTy fs} → {es₂ : ExprFields V₂ L₂ F₂ retTy fs} →
      ExprFields.Wf Gv Gl Gf es₁ es₂ →
      ∀ {Gv' : VarCtx V₁ V₂} {Gl' : LblCtx L₁ L₂} {Gf' : FnCtx F₁ F₂},
        (∀ p, p ∈ Gv → p ∈ Gv') → (∀ p, p ∈ Gl → p ∈ Gl') → (∀ p, p ∈ Gf → p ∈ Gf') →
        ExprFields.Wf Gv' Gl' Gf' es₁ es₂
    | _, _, _, _, _, _, _, .nil, _, _, _, _, _, _ => .nil
    | _, _, _, _, _, _, _, .cons hh ht, _, _, _, hv, hl, hf =>
        .cons (hh.mono hv hl hf) (ht.mono hv hl hf)

  /-- Context weakening for `MatchArms.Wf`. -/
  theorem MatchArms.Wf.mono : {retTy resTy : HareTy} → {ts : List HareTy} →
      {Gv : VarCtx V₁ V₂} → {Gl : LblCtx L₁ L₂} → {Gf : FnCtx F₁ F₂} →
      {as₁ : MatchArms V₁ L₁ F₁ retTy resTy ts} → {as₂ : MatchArms V₂ L₂ F₂ retTy resTy ts} →
      MatchArms.Wf Gv Gl Gf as₁ as₂ →
      ∀ {Gv' : VarCtx V₁ V₂} {Gl' : LblCtx L₁ L₂} {Gf' : FnCtx F₁ F₂},
        (∀ p, p ∈ Gv → p ∈ Gv') → (∀ p, p ∈ Gl → p ∈ Gl') → (∀ p, p ∈ Gf → p ∈ Gf') →
        MatchArms.Wf Gv' Gl' Gf' as₁ as₂
    | _, _, _, _, _, _, _, _, .nil, _, _, _, _, _, _ => .nil
    | _, _, _, _, _, _, _, _, .cons ha hr, _, _, _, hv, hl, hf =>
        .cons (fun x₁ x₂ => (ha x₁ x₂).mono (mem_cons_mono hv) hl hf) (hr.mono hv hl hf)

  /-- Context weakening for `SwitchCases.Wf`. -/
  theorem SwitchCases.Wf.mono : {retTy scrutTy t : HareTy} →
      {Gv : VarCtx V₁ V₂} → {Gl : LblCtx L₁ L₂} → {Gf : FnCtx F₁ F₂} →
      {cs₁ : SwitchCases V₁ L₁ F₁ retTy scrutTy t} →
      {cs₂ : SwitchCases V₂ L₂ F₂ retTy scrutTy t} →
      SwitchCases.Wf Gv Gl Gf cs₁ cs₂ →
      ∀ {Gv' : VarCtx V₁ V₂} {Gl' : LblCtx L₁ L₂} {Gf' : FnCtx F₁ F₂},
        (∀ p, p ∈ Gv → p ∈ Gv') → (∀ p, p ∈ Gl → p ∈ Gl') → (∀ p, p ∈ Gf → p ∈ Gf') →
        SwitchCases.Wf Gv' Gl' Gf' cs₁ cs₂
    | _, _, _, _, _, _, _, _, .default hb, _, _, _, hv, hl, hf => .default (hb.mono hv hl hf)
    | _, _, _, _, _, _, _, _, .case pat hb hr, _, _, _, hv, hl, hf =>
        .case pat (hb.mono hv hl hf) (hr.mono hv hl hf)
end

private theorem ctx_rel_cons {α : Type} {f g : α → Type} {R : ∀ a, f a → g a → Prop}
    {a : α} {x : f a} {y : g a} {G : Ctx f g}
    (hx : R a x y) (hG : ∀ p ∈ G, R p.1 p.2.1 p.2.2) :
    ∀ p ∈ (⟨a, x, y⟩ :: G), R p.1 p.2.1 p.2.2 := by
  intro p hp
  cases hp with
  | head => exact hx
  | tail _ hp' => exact hG p hp'

private theorem fn_ctx_rel_cons {RF : ∀ as r, F₁ as r → F₂ as r → Prop}
    {as : List HareTy} {r : HareTy} {f₁ : F₁ as r} {f₂ : F₂ as r} {Gf : FnCtx F₁ F₂}
    (hf : RF as r f₁ f₂) (hGf : ∀ p ∈ Gf, RF p.1.1 p.1.2 p.2.1 p.2.2) :
    ∀ p ∈ (⟨(as, r), f₁, f₂⟩ :: Gf), RF p.1.1 p.1.2 p.2.1 p.2.2 := by
  intro p hp
  cases hp with
  | head => exact hf
  | tail _ hp' => exact hGf p hp'

theorem trel_zip_all {α : Type} {f g : α → Type} {R : ∀ a, f a → g a → Prop} :
    ∀ {as : List α} {xs : Tup f as} {ys : Tup g as},
      TRel R xs ys → ∀ p ∈ Tup.zip xs ys, R p.1 p.2.1 p.2.2
  | [], _, _, .nil, _, hp => nomatch hp
  | _ :: _, _, _, .cons hx hxs, p, hp => by
      cases hp with
      | head => exact hx
      | tail _ hp' => exact trel_zip_all hxs p hp'

private theorem trel_of_mem_fnCtx {RF : ∀ as r, F₁ as r → F₂ as r → Prop} {Gf : FnCtx F₁ F₂}
    (hGf : ∀ p ∈ Gf, RF p.1.1 p.1.2 p.2.1 p.2.2) :
    ∀ {exports : List FnSig} {fs₁ : Tup (fun s : FnSig => F₁ s.1 s.2) exports}
      {fs₂ : Tup (fun s : FnSig => F₂ s.1 s.2) exports},
      TRel (fun sig f₁ f₂ => ⟨sig, f₁, f₂⟩ ∈ Gf) fs₁ fs₂ →
      TRel (fun sig f₁ f₂ => RF sig.1 sig.2 f₁ f₂) fs₁ fs₂
  | [], _, _, .nil => .nil
  | _ :: _, _, _, .cons hx hxs => .cons (hGf _ hx) (trel_of_mem_fnCtx hGf hxs)

mutual
  /-- Universal bridge from context-based `Expr.Wf` to relation-based `Expr.Sim`. -/
  theorem Expr.Wf.toSim
      {RV : ∀ t, V₁ t → V₂ t → Prop} {RL : ∀ t, L₁ t → L₂ t → Prop}
      {RF : ∀ as r, F₁ as r → F₂ as r → Prop} :
      {retTy t : HareTy} → {Gv : VarCtx V₁ V₂} → {Gl : LblCtx L₁ L₂} → {Gf : FnCtx F₁ F₂} →
      {e₁ : Expr V₁ L₁ F₁ retTy t} → {e₂ : Expr V₂ L₂ F₂ retTy t} →
      Expr.Wf Gv Gl Gf e₁ e₂ →
      (∀ p ∈ Gv, RV p.1 p.2.1 p.2.2) →
      (∀ p ∈ Gl, RL p.1 p.2.1 p.2.2) →
      (∀ p ∈ Gf, RF p.1.1 p.1.2 p.2.1 p.2.2) →
      Expr.Sim RV RL RF e₁ e₂
    | _, _, _, _, _, _, _, .var hm, hGv, _, _ => .var (hGv _ hm)
    | _, _, _, _, _, _, _, .const v, _, _, _ => .const v
    | _, _, _, _, _, _, _, .unop op he, hGv, hGl, hGf => .unop op (he.toSim hGv hGl hGf)
    | _, _, _, _, _, _, _, .binop op h1 h2, hGv, hGl, hGf =>
        .binop op (h1.toSim hGv hGl hGf) (h2.toSim hGv hGl hGf)
    | _, _, _, _, _, _, _, .cast op he, hGv, hGl, hGf => .cast op (he.toSim hGv hGl hGf)
    | _, _, _, _, _, _, _, .isType m he, hGv, hGl, hGf => .isType m (he.toSim hGv hGl hGf)
    | _, _, _, _, _, _, _, .isNull he, hGv, hGl, hGf => .isNull (he.toSim hGv hGl hGf)
    | _, _, _, _, _, _, _, .mkTuple hes, hGv, hGl, hGf => .mkTuple (hes.toSim hGv hGl hGf)
    | _, _, _, _, _, _, _, .projTuple m he, hGv, hGl, hGf => .projTuple m (he.toSim hGv hGl hGf)
    | _, _, _, _, _, _, _, .mkStruct nm pk hes, hGv, hGl, hGf =>
        .mkStruct nm pk (hes.toSim hGv hGl hGf)
    | _, _, _, _, _, _, _, .projStruct m he, hGv, hGl, hGf => .projStruct m (he.toSim hGv hGl hGf)
    | _, _, _, _, _, _, _, .mkSlice hd hlen hcap, hGv, hGl, hGf =>
        .mkSlice (hd.toSim hGv hGl hGf) (hlen.toSim hGv hGl hGf) (hcap.toSim hGv hGl hGf)
    | _, _, _, _, _, _, _, .sliceLen he, hGv, hGl, hGf => .sliceLen (he.toSim hGv hGl hGf)
    | _, _, _, _, _, _, _, .sliceCap he, hGv, hGl, hGf => .sliceCap (he.toSim hGv hGl hGf)
    | _, _, _, _, _, _, _, .sliceData he, hGv, hGl, hGf => .sliceData (he.toSim hGv hGl hGf)
    | _, _, _, _, _, _, _, .deref hp, hGv, hGl, hGf => .deref (hp.toSim hGv hGl hGf)
    | _, _, _, _, _, _, _, .store hp hval, hGv, hGl, hGf =>
        .store (hp.toSim hGv hGl hGf) (hval.toSim hGv hGl hGf)
    | _, _, _, _, _, _, _, .sliceIndex hs hi, hGv, hGl, hGf =>
        .sliceIndex (hs.toSim hGv hGl hGf) (hi.toSim hGv hGl hGf)
    | _, _, _, _, _, _, _, .sliceStore hs hi hval, hGv, hGl, hGf =>
        .sliceStore (hs.toSim hGv hGl hGf) (hi.toSim hGv hGl hGf) (hval.toSim hGv hGl hGf)
    | _, _, _, _, _, _, _, .subslice hs hlo hhi, hGv, hGl, hGf =>
        .subslice (hs.toSim hGv hGl hGf) (hlo.toSim hGv hGl hGf) (hhi.toSim hGv hGl hGf)
    | _, _, _, _, _, _, _, .let_ he hk, hGv, hGl, hGf =>
        .let_ (he.toSim hGv hGl hGf)
          (fun x₁ x₂ hx => (hk x₁ x₂).toSim (ctx_rel_cons hx hGv) hGl hGf)
    | _, _, _, _, _, _, _, .if_ hc ht he, hGv, hGl, hGf =>
        .if_ (hc.toSim hGv hGl hGf) (ht.toSim hGv hGl hGf) (he.toSim hGv hGl hGf)
    | _, _, _, _, _, _, _, .switch_ hs hcs, hGv, hGl, hGf =>
        .switch_ (hs.toSim hGv hGl hGf) (hcs.toSim hGv hGl hGf)
    | _, _, _, _, _, _, _, .match_ hs has, hGv, hGl, hGf =>
        .match_ (hs.toSim hGv hGl hGf) (has.toSim hGv hGl hGf)
    | _, _, _, _, _, _, _, .matchNull hs hn hp, hGv, hGl, hGf =>
        .matchNull (hs.toSim hGv hGl hGf) (hn.toSim hGv hGl hGf)
          (fun x₁ x₂ hx => (hp x₁ x₂).toSim (ctx_rel_cons hx hGv) hGl hGf)
    | _, _, _, _, _, _, _, .block hb, hGv, hGl, hGf =>
        .block (fun l₁ l₂ hl => (hb l₁ l₂).toSim hGv (ctx_rel_cons hl hGl) hGf)
    | _, _, _, _, _, _, _, .loop hi hb, hGv, hGl, hGf =>
        .loop (hi.toSim hGv hGl hGf) fun c₁ c₂ k₁ k₂ s₁ s₂ hc hk hs =>
          (hb c₁ c₂ k₁ k₂ s₁ s₂).toSim
            (ctx_rel_cons hs hGv) (ctx_rel_cons hc (ctx_rel_cons hk hGl)) hGf
    | _, _, _, _, _, _, _, .jump hm he, hGv, hGl, hGf => .jump (hGl _ hm) (he.toSim hGv hGl hGf)
    | _, _, _, _, _, _, _, .ret he, hGv, hGl, hGf => .ret (he.toSim hGv hGl hGf)
    | _, _, _, _, _, _, _, .abort r, _, _, _ => .abort r
    | _, _, _, _, _, _, _, .absurd he, hGv, hGl, hGf => .absurd (he.toSim hGv hGl hGf)
    | _, _, _, _, _, _, _, .defer_ _ _ hc hb, hGv, hGl, hGf =>
        .defer_ (hc.toSim hGv (fun _ hp => nomatch hp) hGf) (hb.toSim hGv hGl hGf)
    | _, _, _, _, _, _, _, .call hm hes, hGv, hGl, hGf => .call (hGf _ hm) (hes.toSim hGv hGl hGf)

  /-- Bridge `ExprList.Wf → ExprList.Sim`. -/
  theorem ExprList.Wf.toSim
      {RV : ∀ t, V₁ t → V₂ t → Prop} {RL : ∀ t, L₁ t → L₂ t → Prop}
      {RF : ∀ as r, F₁ as r → F₂ as r → Prop} :
      {retTy : HareTy} → {ts : List HareTy} → {Gv : VarCtx V₁ V₂} → {Gl : LblCtx L₁ L₂} →
      {Gf : FnCtx F₁ F₂} → {es₁ : ExprList V₁ L₁ F₁ retTy ts} →
      {es₂ : ExprList V₂ L₂ F₂ retTy ts} →
      ExprList.Wf Gv Gl Gf es₁ es₂ →
      (∀ p ∈ Gv, RV p.1 p.2.1 p.2.2) →
      (∀ p ∈ Gl, RL p.1 p.2.1 p.2.2) →
      (∀ p ∈ Gf, RF p.1.1 p.1.2 p.2.1 p.2.2) →
      ExprList.Sim RV RL RF es₁ es₂
    | _, _, _, _, _, _, _, .nil, _, _, _ => .nil
    | _, _, _, _, _, _, _, .cons hh ht, hGv, hGl, hGf =>
        .cons (hh.toSim hGv hGl hGf) (ht.toSim hGv hGl hGf)

  /-- Bridge `ExprFields.Wf → ExprFields.Sim`. -/
  theorem ExprFields.Wf.toSim
      {RV : ∀ t, V₁ t → V₂ t → Prop} {RL : ∀ t, L₁ t → L₂ t → Prop}
      {RF : ∀ as r, F₁ as r → F₂ as r → Prop} :
      {retTy : HareTy} → {fs : StructFields} → {Gv : VarCtx V₁ V₂} → {Gl : LblCtx L₁ L₂} →
      {Gf : FnCtx F₁ F₂} → {es₁ : ExprFields V₁ L₁ F₁ retTy fs} →
      {es₂ : ExprFields V₂ L₂ F₂ retTy fs} →
      ExprFields.Wf Gv Gl Gf es₁ es₂ →
      (∀ p ∈ Gv, RV p.1 p.2.1 p.2.2) →
      (∀ p ∈ Gl, RL p.1 p.2.1 p.2.2) →
      (∀ p ∈ Gf, RF p.1.1 p.1.2 p.2.1 p.2.2) →
      ExprFields.Sim RV RL RF es₁ es₂
    | _, _, _, _, _, _, _, .nil, _, _, _ => .nil
    | _, _, _, _, _, _, _, .cons hh ht, hGv, hGl, hGf =>
        .cons (hh.toSim hGv hGl hGf) (ht.toSim hGv hGl hGf)

  /-- Bridge `MatchArms.Wf → MatchArms.Sim`. -/
  theorem MatchArms.Wf.toSim
      {RV : ∀ t, V₁ t → V₂ t → Prop} {RL : ∀ t, L₁ t → L₂ t → Prop}
      {RF : ∀ as r, F₁ as r → F₂ as r → Prop} :
      {retTy resTy : HareTy} → {ts : List HareTy} → {Gv : VarCtx V₁ V₂} → {Gl : LblCtx L₁ L₂} →
      {Gf : FnCtx F₁ F₂} → {as₁ : MatchArms V₁ L₁ F₁ retTy resTy ts} →
      {as₂ : MatchArms V₂ L₂ F₂ retTy resTy ts} →
      MatchArms.Wf Gv Gl Gf as₁ as₂ →
      (∀ p ∈ Gv, RV p.1 p.2.1 p.2.2) →
      (∀ p ∈ Gl, RL p.1 p.2.1 p.2.2) →
      (∀ p ∈ Gf, RF p.1.1 p.1.2 p.2.1 p.2.2) →
      MatchArms.Sim RV RL RF as₁ as₂
    | _, _, _, _, _, _, _, _, .nil, _, _, _ => .nil
    | _, _, _, _, _, _, _, _, .cons ha hr, hGv, hGl, hGf =>
        .cons (fun x₁ x₂ hx => (ha x₁ x₂).toSim (ctx_rel_cons hx hGv) hGl hGf)
          (hr.toSim hGv hGl hGf)

  /-- Bridge `SwitchCases.Wf → SwitchCases.Sim`. -/
  theorem SwitchCases.Wf.toSim
      {RV : ∀ t, V₁ t → V₂ t → Prop} {RL : ∀ t, L₁ t → L₂ t → Prop}
      {RF : ∀ as r, F₁ as r → F₂ as r → Prop} :
      {retTy scrutTy t : HareTy} → {Gv : VarCtx V₁ V₂} → {Gl : LblCtx L₁ L₂} →
      {Gf : FnCtx F₁ F₂} → {cs₁ : SwitchCases V₁ L₁ F₁ retTy scrutTy t} →
      {cs₂ : SwitchCases V₂ L₂ F₂ retTy scrutTy t} →
      SwitchCases.Wf Gv Gl Gf cs₁ cs₂ →
      (∀ p ∈ Gv, RV p.1 p.2.1 p.2.2) →
      (∀ p ∈ Gl, RL p.1 p.2.1 p.2.2) →
      (∀ p ∈ Gf, RF p.1.1 p.1.2 p.2.1 p.2.2) →
      SwitchCases.Sim RV RL RF cs₁ cs₂
    | _, _, _, _, _, _, _, _, .default hb, hGv, hGl, hGf => .default (hb.toSim hGv hGl hGf)
    | _, _, _, _, _, _, _, _, .case pat hb hr, hGv, hGl, hGf =>
        .case pat (hb.toSim hGv hGl hGf) (hr.toSim hGv hGl hGf)
end

private theorem fn_ctx_rel_append {RF : ∀ as r, F₁ as r → F₂ as r → Prop}
    {sigs : List FnSig} {fs₁ : FnTup F₁ sigs} {fs₂ : FnTup F₂ sigs} {Gf : FnCtx F₁ F₂}
    (hfs : TRel (fun sig f₁ f₂ => RF sig.1 sig.2 f₁ f₂) fs₁ fs₂)
    (hGf : ∀ p ∈ Gf, RF p.1.1 p.1.2 p.2.1 p.2.2) :
    ∀ p ∈ (Tup.zip fs₁ fs₂ ++ Gf), RF p.1.1 p.1.2 p.2.1 p.2.2 := by
  intro p hp
  rcases List.mem_append.mp hp with h1 | h2
  · exact trel_zip_all hfs p h1
  · exact hGf p h2

/-- Bridge `FnBodies.Wf → FnBodies.Sim`. -/
theorem FnBodies.Wf.toSim
    {RV : ∀ t, V₁ t → V₂ t → Prop} {RF : ∀ as r, F₁ as r → F₂ as r → Prop}
    {sigs : List FnSig} {Gf : FnCtx F₁ F₂}
    {bs₁ : FnBodies V₁ L₁ F₁ sigs} {bs₂ : FnBodies V₂ L₂ F₂ sigs}
    (h : FnBodies.Wf Gf bs₁ bs₂)
    (hGf : ∀ p ∈ Gf, RF p.1.1 p.1.2 p.2.1 p.2.2) :
    FnBodies.Sim RV RF bs₁ bs₂ := by
  induction h with
  | nil => exact .nil
  | cons hb _ ih =>
      exact .cons
        (fun RL' xs₁ xs₂ hxs =>
          (hb xs₁ xs₂).toSim (trel_zip_all hxs) (fun _ hp => nomatch hp) hGf)
        (ih hGf)

/-- Bridge `Module.Wf → Module.Sim`. -/
theorem Module.Wf.toSim
    {RV : ∀ t, V₁ t → V₂ t → Prop} {RF : ∀ as r, F₁ as r → F₂ as r → Prop}
    {exports : List FnSig} {Gf : FnCtx F₁ F₂}
    {m₁ : Module V₁ L₁ F₁ exports} {m₂ : Module V₂ L₂ F₂ exports}
    (h : Module.Wf Gf m₁ m₂)
    (hGf : ∀ p ∈ Gf, RF p.1.1 p.1.2 p.2.1 p.2.2) :
    Module.Sim RV RF m₁ m₂ := by
  induction h with
  | letFn name hb _ ihk =>
      exact .letFn name
        (fun RL' xs₁ xs₂ hxs =>
          (hb xs₁ xs₂).toSim (trel_zip_all hxs) (fun _ hp => nomatch hp) hGf)
        (fun f₁ f₂ hf => ihk f₁ f₂ (fn_ctx_rel_cons hf hGf))
  | letMutRec names hbs _ ihk =>
      exact .letMutRec names
        (fun fs₁ fs₂ hfs => (hbs fs₁ fs₂).toSim (fn_ctx_rel_append hfs hGf))
        (fun fs₁ fs₂ hfs => ihk fs₁ fs₂ (fn_ctx_rel_append hfs hGf))
  | export_ hfs =>
      exact .export_ (trel_of_mem_fnCtx hGf hfs)

/-- Every closed `Func.Wf` gives `Expr.Sim` for arbitrary `(RV, RL, RF)` and related arguments. -/
theorem Func.Wf.toSim {as : List HareTy} {r : HareTy} {f : Func as r} (hwf : f.Wf)
    (RV : ∀ t, V₁ t → V₂ t → Prop) (RL : ∀ t, L₁ t → L₂ t → Prop)
    (RF : ∀ ps rt, F₁ ps rt → F₂ ps rt → Prop)
    {xs₁ : Tup V₁ as} {xs₂ : Tup V₂ as} (hxs : TRel RV xs₁ xs₂) :
    Expr.Sim RV RL RF (f V₁ L₁ F₁ xs₁) (f V₂ L₂ F₂ xs₂) :=
  (hwf V₁ V₂ L₁ L₂ F₁ F₂ xs₁ xs₂).toSim
    (trel_zip_all hxs) (fun _ hp => nomatch hp) (fun _ hp => nomatch hp)

/-- Every closed `ClosedModule.Wf` gives `Module.Sim` for arbitrary `(RV, RF)`. -/
theorem ClosedModule.Wf.toSim {exports : List FnSig} {M : ClosedModule exports} (hwf : M.Wf)
    (RV : ∀ t, V₁ t → V₂ t → Prop) (RF : ∀ ps rt, F₁ ps rt → F₂ ps rt → Prop) :
    Module.Sim (L₁ := L₁) (L₂ := L₂) RV RF (M V₁ L₁ F₁) (M V₂ L₂ F₂) :=
  (hwf V₁ V₂ L₁ L₂ F₁ F₂).toSim (fun _ hp => nomatch hp)

/-! ### Functorial Simulation Transfer (`Expr.Sim.mapFn_left`, `Expr.Sim.mapFn_both`) -/

section MapFnSim
variable {F₁' F₂' : List HareTy → HareTy → Type}

mutual
  /-- Transfer `Expr.Sim` across `Expr.mapFn φ` on the left operand. -/
  theorem Expr.Sim.mapFn_left
      {RV : ∀ t, V₁ t → V₂ t → Prop} {RL : ∀ t, L₁ t → L₂ t → Prop}
      {RF : ∀ as r, F₁ as r → F₂ as r → Prop}
      {RF' : ∀ as r, F₁' as r → F₂ as r → Prop}
      (φ : ∀ as r, F₁ as r → F₁' as r)
      (hφ : ∀ as r f₁ f₂, RF as r f₁ f₂ → RF' as r (φ as r f₁) f₂) :
      {retTy t : HareTy} → {e₁ : Expr V₁ L₁ F₁ retTy t} → {e₂ : Expr V₂ L₂ F₂ retTy t} →
      Expr.Sim RV RL RF e₁ e₂ → Expr.Sim RV RL RF' (e₁.mapFn φ) e₂
    | _, _, _, _, .var h => .var h
    | _, _, _, _, .const v => .const v
    | _, _, _, _, .unop op he => .unop op (he.mapFn_left φ hφ)
    | _, _, _, _, .binop op h1 h2 => .binop op (h1.mapFn_left φ hφ) (h2.mapFn_left φ hφ)
    | _, _, _, _, .cast op he => .cast op (he.mapFn_left φ hφ)
    | _, _, _, _, .isType m he => .isType m (he.mapFn_left φ hφ)
    | _, _, _, _, .isNull he => .isNull (he.mapFn_left φ hφ)
    | _, _, _, _, .mkTuple hes => .mkTuple (hes.mapFn_left φ hφ)
    | _, _, _, _, .projTuple m he => .projTuple m (he.mapFn_left φ hφ)
    | _, _, _, _, .mkStruct nm pk hes => .mkStruct nm pk (hes.mapFn_left φ hφ)
    | _, _, _, _, .projStruct m he => .projStruct m (he.mapFn_left φ hφ)
    | _, _, _, _, .mkSlice hd hl hc =>
        .mkSlice (hd.mapFn_left φ hφ) (hl.mapFn_left φ hφ) (hc.mapFn_left φ hφ)
    | _, _, _, _, .sliceLen he => .sliceLen (he.mapFn_left φ hφ)
    | _, _, _, _, .sliceCap he => .sliceCap (he.mapFn_left φ hφ)
    | _, _, _, _, .sliceData he => .sliceData (he.mapFn_left φ hφ)
    | _, _, _, _, .deref hp => .deref (hp.mapFn_left φ hφ)
    | _, _, _, _, .store hp hv => .store (hp.mapFn_left φ hφ) (hv.mapFn_left φ hφ)
    | _, _, _, _, .sliceIndex hs hi => .sliceIndex (hs.mapFn_left φ hφ) (hi.mapFn_left φ hφ)
    | _, _, _, _, .sliceStore hs hi hv =>
        .sliceStore (hs.mapFn_left φ hφ) (hi.mapFn_left φ hφ) (hv.mapFn_left φ hφ)
    | _, _, _, _, .subslice hs hl hh =>
        .subslice (hs.mapFn_left φ hφ) (hl.mapFn_left φ hφ) (hh.mapFn_left φ hφ)
    | _, _, _, _, .let_ he hk =>
        .let_ (he.mapFn_left φ hφ) (fun x₁ x₂ hx => (hk x₁ x₂ hx).mapFn_left φ hφ)
    | _, _, _, _, .if_ hc ht he =>
        .if_ (hc.mapFn_left φ hφ) (ht.mapFn_left φ hφ) (he.mapFn_left φ hφ)
    | _, _, _, _, .switch_ hs hcs => .switch_ (hs.mapFn_left φ hφ) (hcs.mapFn_left φ hφ)
    | _, _, _, _, .match_ hs has => .match_ (hs.mapFn_left φ hφ) (has.mapFn_left φ hφ)
    | _, _, _, _, .matchNull hs hn hp =>
        .matchNull (hs.mapFn_left φ hφ) (hn.mapFn_left φ hφ)
          (fun x₁ x₂ hx => (hp x₁ x₂ hx).mapFn_left φ hφ)
    | _, _, _, _, .block hb => .block (fun l₁ l₂ hl => (hb l₁ l₂ hl).mapFn_left φ hφ)
    | _, _, _, _, .loop hi hb =>
        .loop (hi.mapFn_left φ hφ) fun c₁ c₂ k₁ k₂ s₁ s₂ hc hk hs =>
          (hb c₁ c₂ k₁ k₂ s₁ s₂ hc hk hs).mapFn_left φ hφ
    | _, _, _, _, .jump hl he => .jump hl (he.mapFn_left φ hφ)
    | _, _, _, _, .ret he => .ret (he.mapFn_left φ hφ)
    | _, _, _, _, .abort r => .abort r
    | _, _, _, _, .absurd he => .absurd (he.mapFn_left φ hφ)
    | _, _, _, _, .defer_ hc hb => .defer_ (hc.mapFn_left φ hφ) (hb.mapFn_left φ hφ)
    | _, _, _, _, .call hf hes => .call (hφ _ _ _ _ hf) (hes.mapFn_left φ hφ)

  theorem ExprList.Sim.mapFn_left
      {RV : ∀ t, V₁ t → V₂ t → Prop} {RL : ∀ t, L₁ t → L₂ t → Prop}
      {RF : ∀ as r, F₁ as r → F₂ as r → Prop}
      {RF' : ∀ as r, F₁' as r → F₂ as r → Prop}
      (φ : ∀ as r, F₁ as r → F₁' as r)
      (hφ : ∀ as r f₁ f₂, RF as r f₁ f₂ → RF' as r (φ as r f₁) f₂) :
      {retTy : HareTy} → {ts : List HareTy} →
      {es₁ : ExprList V₁ L₁ F₁ retTy ts} → {es₂ : ExprList V₂ L₂ F₂ retTy ts} →
      ExprList.Sim RV RL RF es₁ es₂ → ExprList.Sim RV RL RF' (es₁.mapFn φ) es₂
    | _, _, _, _, .nil => .nil
    | _, _, _, _, .cons hh ht => .cons (hh.mapFn_left φ hφ) (ht.mapFn_left φ hφ)

  theorem ExprFields.Sim.mapFn_left
      {RV : ∀ t, V₁ t → V₂ t → Prop} {RL : ∀ t, L₁ t → L₂ t → Prop}
      {RF : ∀ as r, F₁ as r → F₂ as r → Prop}
      {RF' : ∀ as r, F₁' as r → F₂ as r → Prop}
      (φ : ∀ as r, F₁ as r → F₁' as r)
      (hφ : ∀ as r f₁ f₂, RF as r f₁ f₂ → RF' as r (φ as r f₁) f₂) :
      {retTy : HareTy} → {fs : StructFields} →
      {es₁ : ExprFields V₁ L₁ F₁ retTy fs} → {es₂ : ExprFields V₂ L₂ F₂ retTy fs} →
      ExprFields.Sim RV RL RF es₁ es₂ → ExprFields.Sim RV RL RF' (es₁.mapFn φ) es₂
    | _, _, _, _, .nil => .nil
    | _, _, _, _, .cons hh ht => .cons (hh.mapFn_left φ hφ) (ht.mapFn_left φ hφ)

  theorem MatchArms.Sim.mapFn_left
      {RV : ∀ t, V₁ t → V₂ t → Prop} {RL : ∀ t, L₁ t → L₂ t → Prop}
      {RF : ∀ as r, F₁ as r → F₂ as r → Prop}
      {RF' : ∀ as r, F₁' as r → F₂ as r → Prop}
      (φ : ∀ as r, F₁ as r → F₁' as r)
      (hφ : ∀ as r f₁ f₂, RF as r f₁ f₂ → RF' as r (φ as r f₁) f₂) :
      {retTy resTy : HareTy} → {ts : List HareTy} →
      {as₁ : MatchArms V₁ L₁ F₁ retTy resTy ts} → {as₂ : MatchArms V₂ L₂ F₂ retTy resTy ts} →
      MatchArms.Sim RV RL RF as₁ as₂ → MatchArms.Sim RV RL RF' (as₁.mapFn φ) as₂
    | _, _, _, _, _, .nil => .nil
    | _, _, _, _, _, .cons ha hr =>
        .cons (fun x₁ x₂ hx => (ha x₁ x₂ hx).mapFn_left φ hφ) (hr.mapFn_left φ hφ)

  theorem SwitchCases.Sim.mapFn_left
      {RV : ∀ t, V₁ t → V₂ t → Prop} {RL : ∀ t, L₁ t → L₂ t → Prop}
      {RF : ∀ as r, F₁ as r → F₂ as r → Prop}
      {RF' : ∀ as r, F₁' as r → F₂ as r → Prop}
      (φ : ∀ as r, F₁ as r → F₁' as r)
      (hφ : ∀ as r f₁ f₂, RF as r f₁ f₂ → RF' as r (φ as r f₁) f₂) :
      {retTy scrutTy t : HareTy} →
      {cs₁ : SwitchCases V₁ L₁ F₁ retTy scrutTy t} →
      {cs₂ : SwitchCases V₂ L₂ F₂ retTy scrutTy t} →
      SwitchCases.Sim RV RL RF cs₁ cs₂ → SwitchCases.Sim RV RL RF' (cs₁.mapFn φ) cs₂
    | _, _, _, _, _, .default hb => .default (hb.mapFn_left φ hφ)
    | _, _, _, _, _, .case pat hb hr => .case pat (hb.mapFn_left φ hφ) (hr.mapFn_left φ hφ)
end

mutual
  /-- Transfer `Expr.Sim` across `Expr.mapFn` on both operands. -/
  theorem Expr.Sim.mapFn_both
      {RV : ∀ t, V₁ t → V₂ t → Prop} {RL : ∀ t, L₁ t → L₂ t → Prop}
      {RF : ∀ as r, F₁ as r → F₂ as r → Prop}
      {RF' : ∀ as r, F₁' as r → F₂' as r → Prop}
      (φ₁ : ∀ as r, F₁ as r → F₁' as r)
      (φ₂ : ∀ as r, F₂ as r → F₂' as r)
      (hφ : ∀ as r f₁ f₂, RF as r f₁ f₂ → RF' as r (φ₁ as r f₁) (φ₂ as r f₂)) :
      {retTy t : HareTy} → {e₁ : Expr V₁ L₁ F₁ retTy t} → {e₂ : Expr V₂ L₂ F₂ retTy t} →
      Expr.Sim RV RL RF e₁ e₂ → Expr.Sim RV RL RF' (e₁.mapFn φ₁) (e₂.mapFn φ₂)
    | _, _, _, _, .var h => .var h
    | _, _, _, _, .const v => .const v
    | _, _, _, _, .unop op he => .unop op (he.mapFn_both φ₁ φ₂ hφ)
    | _, _, _, _, .binop op h1 h2 =>
        .binop op (h1.mapFn_both φ₁ φ₂ hφ) (h2.mapFn_both φ₁ φ₂ hφ)
    | _, _, _, _, .cast op he => .cast op (he.mapFn_both φ₁ φ₂ hφ)
    | _, _, _, _, .isType m he => .isType m (he.mapFn_both φ₁ φ₂ hφ)
    | _, _, _, _, .isNull he => .isNull (he.mapFn_both φ₁ φ₂ hφ)
    | _, _, _, _, .mkTuple hes => .mkTuple (hes.mapFn_both φ₁ φ₂ hφ)
    | _, _, _, _, .projTuple m he => .projTuple m (he.mapFn_both φ₁ φ₂ hφ)
    | _, _, _, _, .mkStruct nm pk hes => .mkStruct nm pk (hes.mapFn_both φ₁ φ₂ hφ)
    | _, _, _, _, .projStruct m he => .projStruct m (he.mapFn_both φ₁ φ₂ hφ)
    | _, _, _, _, .mkSlice hd hl hc =>
        .mkSlice (hd.mapFn_both φ₁ φ₂ hφ) (hl.mapFn_both φ₁ φ₂ hφ) (hc.mapFn_both φ₁ φ₂ hφ)
    | _, _, _, _, .sliceLen he => .sliceLen (he.mapFn_both φ₁ φ₂ hφ)
    | _, _, _, _, .sliceCap he => .sliceCap (he.mapFn_both φ₁ φ₂ hφ)
    | _, _, _, _, .sliceData he => .sliceData (he.mapFn_both φ₁ φ₂ hφ)
    | _, _, _, _, .deref hp => .deref (hp.mapFn_both φ₁ φ₂ hφ)
    | _, _, _, _, .store hp hv => .store (hp.mapFn_both φ₁ φ₂ hφ) (hv.mapFn_both φ₁ φ₂ hφ)
    | _, _, _, _, .sliceIndex hs hi =>
        .sliceIndex (hs.mapFn_both φ₁ φ₂ hφ) (hi.mapFn_both φ₁ φ₂ hφ)
    | _, _, _, _, .sliceStore hs hi hv =>
        .sliceStore (hs.mapFn_both φ₁ φ₂ hφ) (hi.mapFn_both φ₁ φ₂ hφ) (hv.mapFn_both φ₁ φ₂ hφ)
    | _, _, _, _, .subslice hs hl hh =>
        .subslice (hs.mapFn_both φ₁ φ₂ hφ) (hl.mapFn_both φ₁ φ₂ hφ) (hh.mapFn_both φ₁ φ₂ hφ)
    | _, _, _, _, .let_ he hk =>
        .let_ (he.mapFn_both φ₁ φ₂ hφ) (fun x₁ x₂ hx => (hk x₁ x₂ hx).mapFn_both φ₁ φ₂ hφ)
    | _, _, _, _, .if_ hc ht he =>
        .if_ (hc.mapFn_both φ₁ φ₂ hφ) (ht.mapFn_both φ₁ φ₂ hφ) (he.mapFn_both φ₁ φ₂ hφ)
    | _, _, _, _, .switch_ hs hcs =>
        .switch_ (hs.mapFn_both φ₁ φ₂ hφ) (hcs.mapFn_both φ₁ φ₂ hφ)
    | _, _, _, _, .match_ hs has =>
        .match_ (hs.mapFn_both φ₁ φ₂ hφ) (has.mapFn_both φ₁ φ₂ hφ)
    | _, _, _, _, .matchNull hs hn hp =>
        .matchNull (hs.mapFn_both φ₁ φ₂ hφ) (hn.mapFn_both φ₁ φ₂ hφ)
          (fun x₁ x₂ hx => (hp x₁ x₂ hx).mapFn_both φ₁ φ₂ hφ)
    | _, _, _, _, .block hb => .block (fun l₁ l₂ hl => (hb l₁ l₂ hl).mapFn_both φ₁ φ₂ hφ)
    | _, _, _, _, .loop hi hb =>
        .loop (hi.mapFn_both φ₁ φ₂ hφ) fun c₁ c₂ k₁ k₂ s₁ s₂ hc hk hs =>
          (hb c₁ c₂ k₁ k₂ s₁ s₂ hc hk hs).mapFn_both φ₁ φ₂ hφ
    | _, _, _, _, .jump hl he => .jump hl (he.mapFn_both φ₁ φ₂ hφ)
    | _, _, _, _, .ret he => .ret (he.mapFn_both φ₁ φ₂ hφ)
    | _, _, _, _, .abort r => .abort r
    | _, _, _, _, .absurd he => .absurd (he.mapFn_both φ₁ φ₂ hφ)
    | _, _, _, _, .defer_ hc hb => .defer_ (hc.mapFn_both φ₁ φ₂ hφ) (hb.mapFn_both φ₁ φ₂ hφ)
    | _, _, _, _, .call hf hes => .call (hφ _ _ _ _ hf) (hes.mapFn_both φ₁ φ₂ hφ)

  theorem ExprList.Sim.mapFn_both
      {RV : ∀ t, V₁ t → V₂ t → Prop} {RL : ∀ t, L₁ t → L₂ t → Prop}
      {RF : ∀ as r, F₁ as r → F₂ as r → Prop}
      {RF' : ∀ as r, F₁' as r → F₂' as r → Prop}
      (φ₁ : ∀ as r, F₁ as r → F₁' as r)
      (φ₂ : ∀ as r, F₂ as r → F₂' as r)
      (hφ : ∀ as r f₁ f₂, RF as r f₁ f₂ → RF' as r (φ₁ as r f₁) (φ₂ as r f₂)) :
      {retTy : HareTy} → {ts : List HareTy} →
      {es₁ : ExprList V₁ L₁ F₁ retTy ts} → {es₂ : ExprList V₂ L₂ F₂ retTy ts} →
      ExprList.Sim RV RL RF es₁ es₂ → ExprList.Sim RV RL RF' (es₁.mapFn φ₁) (es₂.mapFn φ₂)
    | _, _, _, _, .nil => .nil
    | _, _, _, _, .cons hh ht => .cons (hh.mapFn_both φ₁ φ₂ hφ) (ht.mapFn_both φ₁ φ₂ hφ)

  theorem ExprFields.Sim.mapFn_both
      {RV : ∀ t, V₁ t → V₂ t → Prop} {RL : ∀ t, L₁ t → L₂ t → Prop}
      {RF : ∀ as r, F₁ as r → F₂ as r → Prop}
      {RF' : ∀ as r, F₁' as r → F₂' as r → Prop}
      (φ₁ : ∀ as r, F₁ as r → F₁' as r)
      (φ₂ : ∀ as r, F₂ as r → F₂' as r)
      (hφ : ∀ as r f₁ f₂, RF as r f₁ f₂ → RF' as r (φ₁ as r f₁) (φ₂ as r f₂)) :
      {retTy : HareTy} → {fs : StructFields} →
      {es₁ : ExprFields V₁ L₁ F₁ retTy fs} → {es₂ : ExprFields V₂ L₂ F₂ retTy fs} →
      ExprFields.Sim RV RL RF es₁ es₂ → ExprFields.Sim RV RL RF' (es₁.mapFn φ₁) (es₂.mapFn φ₂)
    | _, _, _, _, .nil => .nil
    | _, _, _, _, .cons hh ht => .cons (hh.mapFn_both φ₁ φ₂ hφ) (ht.mapFn_both φ₁ φ₂ hφ)

  theorem MatchArms.Sim.mapFn_both
      {RV : ∀ t, V₁ t → V₂ t → Prop} {RL : ∀ t, L₁ t → L₂ t → Prop}
      {RF : ∀ as r, F₁ as r → F₂ as r → Prop}
      {RF' : ∀ as r, F₁' as r → F₂' as r → Prop}
      (φ₁ : ∀ as r, F₁ as r → F₁' as r)
      (φ₂ : ∀ as r, F₂ as r → F₂' as r)
      (hφ : ∀ as r f₁ f₂, RF as r f₁ f₂ → RF' as r (φ₁ as r f₁) (φ₂ as r f₂)) :
      {retTy resTy : HareTy} → {ts : List HareTy} →
      {as₁ : MatchArms V₁ L₁ F₁ retTy resTy ts} → {as₂ : MatchArms V₂ L₂ F₂ retTy resTy ts} →
      MatchArms.Sim RV RL RF as₁ as₂ → MatchArms.Sim RV RL RF' (as₁.mapFn φ₁) (as₂.mapFn φ₂)
    | _, _, _, _, _, .nil => .nil
    | _, _, _, _, _, .cons ha hr =>
        .cons (fun x₁ x₂ hx => (ha x₁ x₂ hx).mapFn_both φ₁ φ₂ hφ) (hr.mapFn_both φ₁ φ₂ hφ)

  theorem SwitchCases.Sim.mapFn_both
      {RV : ∀ t, V₁ t → V₂ t → Prop} {RL : ∀ t, L₁ t → L₂ t → Prop}
      {RF : ∀ as r, F₁ as r → F₂ as r → Prop}
      {RF' : ∀ as r, F₁' as r → F₂' as r → Prop}
      (φ₁ : ∀ as r, F₁ as r → F₁' as r)
      (φ₂ : ∀ as r, F₂ as r → F₂' as r)
      (hφ : ∀ as r f₁ f₂, RF as r f₁ f₂ → RF' as r (φ₁ as r f₁) (φ₂ as r f₂)) :
      {retTy scrutTy t : HareTy} →
      {cs₁ : SwitchCases V₁ L₁ F₁ retTy scrutTy t} →
      {cs₂ : SwitchCases V₂ L₂ F₂ retTy scrutTy t} →
      SwitchCases.Sim RV RL RF cs₁ cs₂ →
      SwitchCases.Sim RV RL RF' (cs₁.mapFn φ₁) (cs₂.mapFn φ₂)
    | _, _, _, _, _, .default hb => .default (hb.mapFn_both φ₁ φ₂ hφ)
    | _, _, _, _, _, .case pat hb hr =>
        .case pat (hb.mapFn_both φ₁ φ₂ hφ) (hr.mapFn_both φ₁ φ₂ hφ)
end

end MapFnSim

/-! ### `Wf` Lemmas for Derived `?` / `!` Combinators -/

theorem Expr.injectUnwrap_wf {retTy t : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂} {x₁ : V₁ t} {x₂ : V₂ t} (hx : ⟨t, x₁, x₂⟩ ∈ Gv) :
    ∀ {okTs : List HareTy} (m : Member t okTs),
      Expr.Wf (retTy := retTy) Gv Gl Gf (Expr.injectUnwrap m x₁) (Expr.injectUnwrap m x₂)
  | [_], .here => .var hx
  | [_], .there m => nomatch m
  | _ :: _ :: _, m => .cast (.taggedWiden m) (.var hx)

theorem Expr.errInjectExpr_wf {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂} :
    ∀ {t retTy : HareTy} (inj : ErrInject t retTy)
      {e₁ : Expr V₁ L₁ F₁ retTy t} {e₂ : Expr V₂ L₂ F₂ retTy t},
      Expr.Wf Gv Gl Gf e₁ e₂ →
      Expr.Wf Gv Gl Gf (Expr.errInjectExpr inj e₁) (Expr.errInjectExpr inj e₂)
  | _, _, .refl, _, _, he => he
  | _, _, .union m, _, _, he => .cast (.taggedWiden m) he

theorem Expr.tryPropArms_wf {retTy : HareTy} {fullOkTs : List HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂} :
    ∀ {ts okTs : List HareTy}
      (lift : ∀ {u}, Member u okTs → Member u fullOkTs)
      (part : ErrPartition ts okTs retTy),
      MatchArms.Wf Gv Gl Gf (Expr.tryPropArms lift part) (Expr.tryPropArms lift part)
  | _, _, _, .nil => .nil
  | _, _, lift, .ok _ rest =>
      .cons (fun _ _ => Expr.injectUnwrap_wf (.head _) (lift .here))
        (Expr.tryPropArms_wf (fun m => lift (.there m)) rest)
  | _, _, lift, .err _ inj rest =>
      .cons (fun _ _ => .ret (Expr.errInjectExpr_wf inj (.var (.head _))))
        (Expr.tryPropArms_wf lift rest)

theorem Expr.tryProp_wf {retTy : HareTy} {ts okTs : List HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    (part : ErrPartition ts okTs retTy)
    {e₁ : Expr V₁ L₁ F₁ retTy (.tagged ts)} {e₂ : Expr V₂ L₂ F₂ retTy (.tagged ts)}
    (he : Expr.Wf Gv Gl Gf e₁ e₂) :
    Expr.Wf Gv Gl Gf (Expr.tryProp part e₁) (Expr.tryProp part e₂) :=
  .match_ he (Expr.tryPropArms_wf id part)

theorem Expr.tryAssertArms_wf {retTy : HareTy} {fullOkTs : List HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂} :
    ∀ {ts okTs : List HareTy}
      (lift : ∀ {u}, Member u okTs → Member u fullOkTs)
      (part : AssertPartition ts okTs),
      MatchArms.Wf Gv Gl Gf
        (Expr.tryAssertArms (retTy := retTy) lift part)
        (Expr.tryAssertArms (retTy := retTy) lift part)
  | _, _, _, .nil => .nil
  | _, _, lift, .ok _ rest =>
      .cons (fun _ _ => Expr.injectUnwrap_wf (.head _) (lift .here))
        (Expr.tryAssertArms_wf (fun m => lift (.there m)) rest)
  | _, _, lift, .err _ rest =>
      .cons (fun _ _ => .abort .errorAssertFail)
        (Expr.tryAssertArms_wf lift rest)

theorem Expr.tryAssert_wf {retTy : HareTy} {ts okTs : List HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    (part : AssertPartition ts okTs)
    {e₁ : Expr V₁ L₁ F₁ retTy (.tagged ts)} {e₂ : Expr V₂ L₂ F₂ retTy (.tagged ts)}
    (he : Expr.Wf Gv Gl Gf e₁ e₂) :
    Expr.Wf Gv Gl Gf (Expr.tryAssert part e₁) (Expr.tryAssert part e₂) :=
  .match_ he (Expr.tryAssertArms_wf id part)

end WfLemmas

section NoRetLemmas
variable {V : HareTy → Type} {L : HareTy → Type} {F : List HareTy → HareTy → Type}

theorem Expr.injectUnwrap_noRet {retTy t : HareTy} (x : V t) :
    ∀ {okTs : List HareTy} (m : Member t okTs),
      Expr.NoRet (retTy := retTy) (Expr.injectUnwrap (L := L) (F := F) m x)
  | [_], .here => .var x
  | [_], .there m => nomatch m
  | _ :: _ :: _, m => .cast (.taggedWiden m) (.var x)

theorem Expr.tryAssertArms_noRet {retTy : HareTy} {fullOkTs : List HareTy} :
    ∀ {ts okTs : List HareTy}
      (lift : ∀ {u}, Member u okTs → Member u fullOkTs)
      (part : AssertPartition ts okTs),
      MatchArms.NoRet (Expr.tryAssertArms (V := V) (L := L) (F := F) (retTy := retTy) lift part)
  | _, _, _, .nil => .nil
  | _, _, lift, .ok _ rest =>
      .cons (fun x => Expr.injectUnwrap_noRet x (lift .here))
        (Expr.tryAssertArms_noRet (fun m => lift (.there m)) rest)
  | _, _, lift, .err _ rest =>
      .cons (fun _ => .abort .errorAssertFail)
        (Expr.tryAssertArms_noRet lift rest)

theorem Expr.tryAssert_noRet {retTy : HareTy} {ts okTs : List HareTy}
    (part : AssertPartition ts okTs) {e : Expr V L F retTy (.tagged ts)}
    (he : Expr.NoRet e) : Expr.NoRet (Expr.tryAssert part e) :=
  .match_ he (Expr.tryAssertArms_noRet id part)

end NoRetLemmas

/-! ## 5. Automated PHOAS Well-Formedness Tactic (`hare_no_ret`, `hare_wf`) -/

/-- Syntax-directed solver for `Expr.NoRet` side-conditions on `defer_` cleanups (§6.7.51.7). -/
macro "hare_no_ret" : tactic =>
  `(tactic| (
    (try dsimp only [Expr.seq, Expr.and_, Expr.or_, Expr.assert_, Expr.mkTagged,
      Expr.forWhile, Expr.forIter, Expr.forSlice, Expr.yield_, Expr.break_, Expr.continue_,
      Expr.voidLit, Expr.doneLit, Expr.nullLit])
    repeat
      first
      | intro _ _ _
      | intro _
      | refine Expr.tryAssert_noRet _ ?_
      | exact ExprList.NoRet.nil
      | refine ExprList.NoRet.cons ?_ ?_
      | exact ExprFields.NoRet.nil
      | refine ExprFields.NoRet.cons ?_ ?_
      | exact MatchArms.NoRet.nil
      | refine MatchArms.NoRet.cons ?_ ?_
      | refine SwitchCases.NoRet.default ?_
      | refine SwitchCases.NoRet.case _ ?_ ?_
      | exact Expr.NoRet.var _
      | exact Expr.NoRet.const _
      | exact Expr.NoRet.abort _
      | refine Expr.NoRet.unop _ ?_
      | refine Expr.NoRet.binop _ ?_ ?_
      | refine Expr.NoRet.cast _ ?_
      | refine Expr.NoRet.isType _ ?_
      | refine Expr.NoRet.isNull ?_
      | refine Expr.NoRet.mkTuple ?_
      | refine Expr.NoRet.projTuple _ ?_
      | refine Expr.NoRet.mkStruct _ _ ?_
      | refine Expr.NoRet.projStruct _ ?_
      | refine Expr.NoRet.mkSlice ?_ ?_ ?_
      | refine Expr.NoRet.sliceLen ?_
      | refine Expr.NoRet.sliceCap ?_
      | refine Expr.NoRet.sliceData ?_
      | refine Expr.NoRet.deref ?_
      | refine Expr.NoRet.store ?_ ?_
      | refine Expr.NoRet.sliceIndex ?_ ?_
      | refine Expr.NoRet.sliceStore ?_ ?_ ?_
      | refine Expr.NoRet.subslice ?_ ?_ ?_
      | refine Expr.NoRet.let_ ?_ ?_
      | refine Expr.NoRet.if_ ?_ ?_ ?_
      | refine Expr.NoRet.switch_ ?_ ?_
      | refine Expr.NoRet.match_ ?_ ?_
      | refine Expr.NoRet.matchNull ?_ ?_ ?_
      | refine Expr.NoRet.block ?_
      | refine Expr.NoRet.loop ?_ ?_
      | refine Expr.NoRet.jump _ ?_
      | refine Expr.NoRet.absurd ?_
      | refine Expr.NoRet.defer_ ?_ ?_
      | refine Expr.NoRet.call _ ?_))

theorem TRel.nil_wf {α : Type} {f g : α → Type} {R : ∀ a, f a → g a → Prop}
    {xs : Tup f []} {ys : Tup g []} : TRel R xs ys := .nil

theorem TRel.cons_wf {α : Type} {f g : α → Type} {R : ∀ a, f a → g a → Prop}
    {a : α} {as : List α} {xs : Tup f (a :: as)} {ys : Tup g (a :: as)}
    (hx : R a xs.1 ys.1) (hxs : TRel R xs.2 ys.2) : TRel R xs ys := .cons hx hxs

/-- Syntax-directed PHOAS parametricity solver for `Expr.Wf`, `Func.Wf`, `Module.Wf`, and
`ClosedModule.Wf` goals. -/
macro "hare_wf" : tactic =>
  `(tactic| (
    (try unfold Func.Wf)
    (try unfold ClosedModule.Wf)
    (try dsimp only [Module.letRec, Module.letRec2, Expr.seq, Expr.and_, Expr.or_, Expr.assert_,
      Expr.mkTagged, Expr.forWhile, Expr.forIter, Expr.forSlice, Expr.yield_, Expr.break_,
      Expr.continue_, Expr.voidLit, Expr.doneLit, Expr.nullLit])
    repeat
      first
      | intro _ _ _ _ _ _ _ _
      | intro _ _ _ _ _ _
      | intro _ _
      | exact TRel.nil_wf
      | apply TRel.cons_wf
      | refine Expr.tryProp_wf _ ?_
      | refine Expr.tryAssert_wf _ ?_
      | refine Module.Wf.letFn _ ?_ ?_
      | refine Module.Wf.letMutRec _ ?_ ?_
      | refine Module.Wf.export_ ?_
      | exact FnBodies.Wf.nil
      | refine FnBodies.Wf.cons ?_ ?_
      | exact ExprList.Wf.nil
      | refine ExprList.Wf.cons ?_ ?_
      | exact ExprFields.Wf.nil
      | refine ExprFields.Wf.cons ?_ ?_
      | exact MatchArms.Wf.nil
      | refine MatchArms.Wf.cons ?_ ?_
      | refine SwitchCases.Wf.default ?_
      | refine SwitchCases.Wf.case _ ?_ ?_
      | exact Expr.Wf.const _
      | exact Expr.Wf.abort _
      | refine Expr.Wf.unop _ ?_
      | refine Expr.Wf.binop _ ?_ ?_
      | refine Expr.Wf.cast _ ?_
      | refine Expr.Wf.isType _ ?_
      | refine Expr.Wf.isNull ?_
      | refine Expr.Wf.mkTuple ?_
      | refine Expr.Wf.projTuple _ ?_
      | refine Expr.Wf.mkStruct _ _ ?_
      | refine Expr.Wf.projStruct _ ?_
      | refine Expr.Wf.mkSlice ?_ ?_ ?_
      | refine Expr.Wf.sliceLen ?_
      | refine Expr.Wf.sliceCap ?_
      | refine Expr.Wf.sliceData ?_
      | refine Expr.Wf.deref ?_
      | refine Expr.Wf.store ?_ ?_
      | refine Expr.Wf.sliceIndex ?_ ?_
      | refine Expr.Wf.sliceStore ?_ ?_ ?_
      | refine Expr.Wf.subslice ?_ ?_ ?_
      | refine Expr.Wf.let_ ?_ ?_
      | refine Expr.Wf.if_ ?_ ?_ ?_
      | refine Expr.Wf.switch_ ?_ ?_
      | refine Expr.Wf.match_ ?_ ?_
      | refine Expr.Wf.matchNull ?_ ?_ ?_
      | refine Expr.Wf.block ?_
      | refine Expr.Wf.loop ?_ ?_
      | refine Expr.Wf.jump (by simp [Tup.zip]) ?_
      | refine Expr.Wf.ret ?_
      | refine Expr.Wf.absurd ?_
      | refine Expr.Wf.defer_ (by hare_no_ret) (by hare_no_ret) ?_ ?_
      | refine Expr.Wf.call (by (try dsimp only); simp [Tup.zip]) ?_
      | (refine Expr.Wf.var ?_; (try dsimp only); simp [Tup.zip])
      | ((try dsimp only); simp [Tup.zip]; done)))

end

end LeanQbe.T.Frontend.Hare
