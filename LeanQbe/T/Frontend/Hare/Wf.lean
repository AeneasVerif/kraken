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

public section

open LeanQbe.T (Ctx Member Tup TRel)

/-! ## 1. Paired PHOAS Contexts, `ListRel`, and `HareTy.induct` -/

/-- Pointwise binary relation on two lists of equal length. -/
inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

theorem ListRel.length_eq {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : ListRel R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem ListRel.imp {α β : Type} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b)
    {xs : List α} {ys : List β} (hl : ListRel R xs ys) : ListRel S xs ys := by
  induction hl with
  | nil => exact .nil
  | cons hr _ ih => exact .cons (h _ _ hr) ih

/-- Structural single-motive induction principle on `HareTy`. -/
theorem HareTy.induct {P : HareTy → Prop}
    (int : ∀ it, P (.int it))
    (bool : P .bool)
    (rune : P .rune)
    (void : P .void)
    (done : P .done)
    (never : P .never)
    (null : P .null)
    (ptr : ∀ elem, P elem → P (.ptr elem))
    (nullablePtr : ∀ elem, P elem → P (.nullablePtr elem))
    (slice : ∀ elem, P elem → P (.slice elem))
    (err : ∀ payload, P payload → P (.err payload))
    (alias : ∀ name underlying, P underlying → P (.alias name underlying))
    (tuple : ∀ elems, (∀ t ∈ elems, P t) → P (.tuple elems))
    (struct : ∀ name packed fields, (∀ f ∈ fields, P f.2) → P (.struct name packed fields))
    (tagged : ∀ members, (∀ t ∈ members, P t) → P (.tagged members)) :
    ∀ t, P t :=
  HareTy.rec
    (motive_1 := P)
    (motive_2 := fun ts => ∀ t ∈ ts, P t)
    (motive_3 := fun fs => ∀ f ∈ fs, P f.2)
    (motive_4 := fun f => P f.2)
    int bool rune void done never null ptr nullablePtr slice err alias tuple struct tagged
    (fun _ h => nomatch h)
    (fun _ _ iht ihts _ hm => by
      cases hm with
      | head => exact iht
      | tail _ hm' => exact ihts _ hm')
    (fun _ h => nomatch h)
    (fun _ _ ihf ihfs _ hm => by
      cases hm with
      | head => exact ihf
      | tail _ hm' => exact ihfs _ hm')
    (fun _ _ ih => ih)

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

/-- Syntactic absence of `Expr.ret` (§6.7.51.7: `return` always selects the enclosing
function and is therefore forbidden inside any `defer` expression tree). -/
def Expr.NoRet {retTy t : HareTy} (e : Expr V L F retTy t) : Prop :=
  Expr.rec
    (motive_1 := fun _ _ _ => Prop)
    (motive_2 := fun _ _ _ => Prop)
    (motive_3 := fun _ _ _ => Prop)
    (motive_4 := fun _ _ _ _ => Prop)
    (motive_5 := fun _ _ _ _ => Prop)
    (fun _ => True)
    (fun _ => True)
    (fun _ _ ih => ih)
    (fun _ _ _ ih1 ih2 => ih1 ∧ ih2)
    (fun _ _ ih => ih)
    (fun _ _ ih => ih)
    (fun _ ih => ih)
    (fun _ ih => ih)
    (fun _ _ ih => ih)
    (fun _ _ _ _ ih => ih)
    (fun _ _ ih => ih)
    (fun _ _ _ ih1 ih2 ih3 => ih1 ∧ ih2 ∧ ih3)
    (fun _ ih => ih)
    (fun _ ih => ih)
    (fun _ ih => ih)
    (fun _ ih => ih)
    (fun _ _ ih1 ih2 => ih1 ∧ ih2)
    (fun _ _ ih1 ih2 => ih1 ∧ ih2)
    (fun _ _ _ ih1 ih2 ih3 => ih1 ∧ ih2 ∧ ih3)
    (fun _ _ _ ih1 ih2 ih3 => ih1 ∧ ih2 ∧ ih3)
    (fun _ _ ih1 ih2 => ih1 ∧ ∀ x, ih2 x)
    (fun _ _ _ ih1 ih2 ih3 => ih1 ∧ ih2 ∧ ih3)
    (fun _ _ ih1 ih2 => ih1 ∧ ih2)
    (fun _ _ ih1 ih2 => ih1 ∧ ih2)
    (fun _ _ _ ih1 ih2 ih3 => ih1 ∧ ih2 ∧ ∀ x, ih3 x)
    (fun _ ih => ∀ l, ih l)
    (fun _ _ ih1 ih2 => ih1 ∧ ∀ c k s, ih2 c k s)
    (fun _ _ ih => ih)
    (fun _ _ => False)
    (fun _ => True)
    (fun _ ih => ih)
    (fun _ _ ih1 ih2 => ih1 ∧ ih2)
    (fun _ _ ih => ih)
    True
    (fun _ _ ih1 ih2 => ih1 ∧ ih2)
    True
    (fun _ _ ih1 ih2 => ih1 ∧ ih2)
    True
    (fun _ _ ih1 ih2 => (∀ x, ih1 x) ∧ ih2)
    (fun _ ih => ih)
    (fun _ _ _ ih1 ih2 => ih1 ∧ ih2)
    e

/-- Syntactic absence of `Expr.ret` across `ExprList`. -/
def ExprList.NoRet {retTy : HareTy} {ts : List HareTy} (es : ExprList V L F retTy ts) : Prop :=
  Expr.NoRet (.mkTuple es)

/-- Syntactic absence of `Expr.ret` across `ExprFields`. -/
def ExprFields.NoRet {retTy : HareTy} {fs : StructFields} (es : ExprFields V L F retTy fs) : Prop :=
  Expr.NoRet (.mkStruct "" false es)

/-- Syntactic absence of `Expr.ret` across `MatchArms`. -/
def MatchArms.NoRet {retTy resTy : HareTy} {ts : List HareTy}
    (arms : MatchArms V L F retTy resTy ts) : Prop :=
  Expr.NoRet (.match_ (.abort .abortCall) arms)

/-- Syntactic absence of `Expr.ret` across `SwitchCases`. -/
def SwitchCases.NoRet {retTy scrutTy t : HareTy}
    (cs : SwitchCases V L F retTy scrutTy t) : Prop :=
  Expr.NoRet (.switch_ (.abort .abortCall) cs)

end NoRetDefs

end

section WfInductives
variable {V₁ V₂ : HareTy → Type} {L₁ L₂ : HareTy → Type}
  {F₁ F₂ : List HareTy → HareTy → Type}

mutual
  /-- Context-based relational parametricity on `Expr` (private inductive backing `Expr.Wf`). -/
  private inductive ExprWfImpl : {retTy t : HareTy} →
      VarCtx V₁ V₂ → LblCtx L₁ L₂ → FnCtx F₁ F₂ →
      Expr V₁ L₁ F₁ retTy t → Expr V₂ L₂ F₂ retTy t → Prop where
    | mk_var {retTy t Gv Gl Gf} {x₁ : V₁ t} {x₂ : V₂ t} :
        ⟨t, x₁, x₂⟩ ∈ Gv →
        ExprWfImpl (retTy := retTy) Gv Gl Gf (.var x₁) (.var x₂)
    | mk_const {retTy t Gv Gl Gf} (v : Val t) :
        ExprWfImpl (retTy := retTy) Gv Gl Gf (.const v) (.const v)
    | mk_unop {retTy a b Gv Gl Gf} (op : UnOp a b) {e₁ e₂} :
        ExprWfImpl (retTy := retTy) Gv Gl Gf e₁ e₂ →
        ExprWfImpl Gv Gl Gf (.unop op e₁) (.unop op e₂)
    | mk_binop {retTy a b c Gv Gl Gf} (op : BinOp a b c) {l₁ l₂ r₁ r₂} :
        ExprWfImpl (retTy := retTy) Gv Gl Gf l₁ l₂ →
        ExprWfImpl (retTy := retTy) Gv Gl Gf r₁ r₂ →
        ExprWfImpl Gv Gl Gf (.binop op l₁ r₁) (.binop op l₂ r₂)
    | mk_cast {retTy a b Gv Gl Gf} (op : CastOp a b) {e₁ e₂} :
        ExprWfImpl (retTy := retTy) Gv Gl Gf e₁ e₂ →
        ExprWfImpl Gv Gl Gf (.cast op e₁) (.cast op e₂)
    | mk_isType {retTy t ts Gv Gl Gf} (m : Member t ts) {e₁ e₂} :
        ExprWfImpl (retTy := retTy) Gv Gl Gf e₁ e₂ →
        ExprWfImpl Gv Gl Gf (.isType m e₁) (.isType m e₂)
    | mk_isNull {retTy t Gv Gl Gf} {e₁ e₂} :
        ExprWfImpl (retTy := retTy) (t := .nullablePtr t) Gv Gl Gf e₁ e₂ →
        ExprWfImpl Gv Gl Gf (.isNull e₁) (.isNull e₂)
    | mk_mkTuple {retTy ts Gv Gl Gf} {es₁ es₂} :
        ExprListWfImpl (retTy := retTy) (ts := ts) Gv Gl Gf es₁ es₂ →
        ExprWfImpl Gv Gl Gf (.mkTuple es₁) (.mkTuple es₂)
    | mk_projTuple {retTy ts t Gv Gl Gf} (m : Member t ts) {e₁ e₂} :
        ExprWfImpl (retTy := retTy) Gv Gl Gf e₁ e₂ →
        ExprWfImpl Gv Gl Gf (.projTuple m e₁) (.projTuple m e₂)
    | mk_mkStruct {retTy Gv Gl Gf} (name : String) (packed : Bool) {fs} {es₁ es₂} :
        ExprFieldsWfImpl (retTy := retTy) (fs := fs) Gv Gl Gf es₁ es₂ →
        ExprWfImpl Gv Gl Gf (.mkStruct name packed es₁) (.mkStruct name packed es₂)
    | mk_projStruct {retTy name packed fs nm t Gv Gl Gf} (m : Member (nm, t) fs) {e₁ e₂} :
        ExprWfImpl (retTy := retTy) (t := .struct name packed fs) Gv Gl Gf e₁ e₂ →
        ExprWfImpl Gv Gl Gf (.projStruct m e₁) (.projStruct m e₂)
    | mk_mkSlice {retTy t Gv Gl Gf} {d₁ d₂ l₁ l₂ c₁ c₂} :
        ExprWfImpl (retTy := retTy) (t := .nullablePtr t) Gv Gl Gf d₁ d₂ →
        ExprWfImpl (retTy := retTy) Gv Gl Gf l₁ l₂ →
        ExprWfImpl (retTy := retTy) Gv Gl Gf c₁ c₂ →
        ExprWfImpl Gv Gl Gf (.mkSlice d₁ l₁ c₁) (.mkSlice d₂ l₂ c₂)
    | mk_sliceLen {retTy t Gv Gl Gf} {e₁ e₂} :
        ExprWfImpl (retTy := retTy) (t := .slice t) Gv Gl Gf e₁ e₂ →
        ExprWfImpl Gv Gl Gf (.sliceLen e₁) (.sliceLen e₂)
    | mk_sliceCap {retTy t Gv Gl Gf} {e₁ e₂} :
        ExprWfImpl (retTy := retTy) (t := .slice t) Gv Gl Gf e₁ e₂ →
        ExprWfImpl Gv Gl Gf (.sliceCap e₁) (.sliceCap e₂)
    | mk_sliceData {retTy t Gv Gl Gf} {e₁ e₂} :
        ExprWfImpl (retTy := retTy) (t := .slice t) Gv Gl Gf e₁ e₂ →
        ExprWfImpl Gv Gl Gf (.sliceData e₁) (.sliceData e₂)
    | mk_deref {retTy t Gv Gl Gf} {p₁ p₂} :
        ExprWfImpl (retTy := retTy) (t := .ptr t) Gv Gl Gf p₁ p₂ →
        ExprWfImpl Gv Gl Gf (.deref p₁) (.deref p₂)
    | mk_store {retTy t Gv Gl Gf} {p₁ p₂ v₁ v₂} :
        ExprWfImpl (retTy := retTy) (t := .ptr t) Gv Gl Gf p₁ p₂ →
        ExprWfImpl (retTy := retTy) (t := t) Gv Gl Gf v₁ v₂ →
        ExprWfImpl Gv Gl Gf (.store p₁ v₁) (.store p₂ v₂)
    | mk_sliceIndex {retTy t Gv Gl Gf} {s₁ s₂ i₁ i₂} :
        ExprWfImpl (retTy := retTy) (t := .slice t) Gv Gl Gf s₁ s₂ →
        ExprWfImpl (retTy := retTy) Gv Gl Gf i₁ i₂ →
        ExprWfImpl Gv Gl Gf (.sliceIndex s₁ i₁) (.sliceIndex s₂ i₂)
    | mk_sliceStore {retTy t Gv Gl Gf} {s₁ s₂ i₁ i₂ v₁ v₂} :
        ExprWfImpl (retTy := retTy) (t := .slice t) Gv Gl Gf s₁ s₂ →
        ExprWfImpl (retTy := retTy) Gv Gl Gf i₁ i₂ →
        ExprWfImpl (retTy := retTy) (t := t) Gv Gl Gf v₁ v₂ →
        ExprWfImpl Gv Gl Gf (.sliceStore s₁ i₁ v₁) (.sliceStore s₂ i₂ v₂)
    | mk_subslice {retTy t Gv Gl Gf} {s₁ s₂ lo₁ lo₂ hi₁ hi₂} :
        ExprWfImpl (retTy := retTy) (t := .slice t) Gv Gl Gf s₁ s₂ →
        ExprWfImpl (retTy := retTy) Gv Gl Gf lo₁ lo₂ →
        ExprWfImpl (retTy := retTy) Gv Gl Gf hi₁ hi₂ →
        ExprWfImpl Gv Gl Gf (.subslice s₁ lo₁ hi₁) (.subslice s₂ lo₂ hi₂)
    | mk_let_ {retTy tx t Gv Gl Gf} {e₁ e₂} {k₁ : V₁ tx → Expr V₁ L₁ F₁ retTy t}
        {k₂ : V₂ tx → Expr V₂ L₂ F₂ retTy t} :
        ExprWfImpl Gv Gl Gf e₁ e₂ →
        (∀ x₁ x₂, ExprWfImpl (⟨tx, x₁, x₂⟩ :: Gv) Gl Gf (k₁ x₁) (k₂ x₂)) →
        ExprWfImpl Gv Gl Gf (.let_ e₁ k₁) (.let_ e₂ k₂)
    | mk_if_ {retTy t Gv Gl Gf} {c₁ c₂ t₁ t₂ e₁ e₂} :
        ExprWfImpl (retTy := retTy) Gv Gl Gf c₁ c₂ →
        ExprWfImpl (retTy := retTy) (t := t) Gv Gl Gf t₁ t₂ →
        ExprWfImpl (retTy := retTy) (t := t) Gv Gl Gf e₁ e₂ →
        ExprWfImpl Gv Gl Gf (.if_ c₁ t₁ e₁) (.if_ c₂ t₂ e₂)
    | mk_switch_ {retTy scrutTy t Gv Gl Gf} {s₁ s₂ cs₁ cs₂} :
        ExprWfImpl (retTy := retTy) (t := scrutTy) Gv Gl Gf s₁ s₂ →
        SwitchCasesWfImpl (retTy := retTy) (t := t) Gv Gl Gf cs₁ cs₂ →
        ExprWfImpl Gv Gl Gf (.switch_ s₁ cs₁) (.switch_ s₂ cs₂)
    | mk_match_ {retTy ts t Gv Gl Gf} {s₁ s₂ as₁ as₂} :
        ExprWfImpl (retTy := retTy) (t := .tagged ts) Gv Gl Gf s₁ s₂ →
        MatchArmsWfImpl (retTy := retTy) (resTy := t) Gv Gl Gf as₁ as₂ →
        ExprWfImpl Gv Gl Gf (.match_ s₁ as₁) (.match_ s₂ as₂)
    | mk_matchNull {retTy u t Gv Gl Gf} {s₁ s₂ n₁ n₂}
        {p₁ : V₁ (.ptr u) → Expr V₁ L₁ F₁ retTy t}
        {p₂ : V₂ (.ptr u) → Expr V₂ L₂ F₂ retTy t} :
        ExprWfImpl (retTy := retTy) Gv Gl Gf s₁ s₂ →
        ExprWfImpl (retTy := retTy) Gv Gl Gf n₁ n₂ →
        (∀ x₁ x₂, ExprWfImpl (⟨.ptr u, x₁, x₂⟩ :: Gv) Gl Gf (p₁ x₁) (p₂ x₂)) →
        ExprWfImpl Gv Gl Gf (.matchNull s₁ n₁ p₁) (.matchNull s₂ n₂ p₂)
    | mk_block {retTy t Gv Gl Gf}
        {b₁ : L₁ t → Expr V₁ L₁ F₁ retTy t} {b₂ : L₂ t → Expr V₂ L₂ F₂ retTy t} :
        (∀ l₁ l₂, ExprWfImpl Gv (⟨t, l₁, l₂⟩ :: Gl) Gf (b₁ l₁) (b₂ l₂)) →
        ExprWfImpl Gv Gl Gf (.block b₁) (.block b₂)
    | mk_loop {retTy st t Gv Gl Gf} {i₁ i₂}
        {b₁ : L₁ st → L₁ t → V₁ st → Expr V₁ L₁ F₁ retTy st}
        {b₂ : L₂ st → L₂ t → V₂ st → Expr V₂ L₂ F₂ retTy st} :
        ExprWfImpl Gv Gl Gf i₁ i₂ →
        (∀ c₁ c₂ k₁ k₂ s₁ s₂,
          ExprWfImpl (⟨st, s₁, s₂⟩ :: Gv) (⟨st, c₁, c₂⟩ :: ⟨t, k₁, k₂⟩ :: Gl) Gf
            (b₁ c₁ k₁ s₁) (b₂ c₂ k₂ s₂)) →
        ExprWfImpl Gv Gl Gf (.loop i₁ b₁) (.loop i₂ b₂)
    | mk_jump {retTy u t Gv Gl Gf} {l₁ : L₁ u} {l₂ : L₂ u} {e₁ e₂} :
        ⟨u, l₁, l₂⟩ ∈ Gl →
        ExprWfImpl (retTy := retTy) Gv Gl Gf e₁ e₂ →
        ExprWfImpl (t := t) Gv Gl Gf (.jump l₁ e₁) (.jump l₂ e₂)
    | mk_ret {retTy t Gv Gl Gf} {e₁ e₂} :
        ExprWfImpl (retTy := retTy) Gv Gl Gf e₁ e₂ →
        ExprWfImpl (t := t) Gv Gl Gf (.ret e₁) (.ret e₂)
    | mk_abort {retTy t Gv Gl Gf} (reason : AbortReason) :
        ExprWfImpl (retTy := retTy) (t := t) Gv Gl Gf (.abort reason) (.abort reason)
    | mk_absurd {retTy t Gv Gl Gf} {e₁ e₂} :
        ExprWfImpl (retTy := retTy) Gv Gl Gf e₁ e₂ →
        ExprWfImpl (t := t) Gv Gl Gf (.absurd e₁) (.absurd e₂)
    | mk_defer_ {retTy t Gv Gl Gf} {c₁ c₂ b₁ b₂} :
        Expr.NoRet c₁ →
        Expr.NoRet c₂ →
        ExprWfImpl Gv ([] : LblCtx L₁ L₂) Gf c₁ c₂ →
        ExprWfImpl (retTy := retTy) (t := t) Gv Gl Gf b₁ b₂ →
        ExprWfImpl Gv Gl Gf (.defer_ c₁ b₁) (.defer_ c₂ b₂)
    | mk_call {retTy as r Gv Gl Gf} {f₁ : F₁ as r} {f₂ : F₂ as r} {es₁ es₂} :
        ⟨(as, r), f₁, f₂⟩ ∈ Gf →
        ExprListWfImpl (retTy := retTy) Gv Gl Gf es₁ es₂ →
        ExprWfImpl Gv Gl Gf (.call f₁ es₁) (.call f₂ es₂)

  /-- Private inductive backing `ExprList.Wf`. -/
  private inductive ExprListWfImpl : {retTy : HareTy} → {ts : List HareTy} →
      VarCtx V₁ V₂ → LblCtx L₁ L₂ → FnCtx F₁ F₂ →
      ExprList V₁ L₁ F₁ retTy ts → ExprList V₂ L₂ F₂ retTy ts → Prop where
    | mk_nil {retTy Gv Gl Gf} : ExprListWfImpl (retTy := retTy) Gv Gl Gf .nil .nil
    | mk_cons {retTy t ts Gv Gl Gf} {h₁ h₂ t₁ t₂} :
        ExprWfImpl (retTy := retTy) (t := t) Gv Gl Gf h₁ h₂ →
        ExprListWfImpl (retTy := retTy) (ts := ts) Gv Gl Gf t₁ t₂ →
        ExprListWfImpl Gv Gl Gf (.cons h₁ t₁) (.cons h₂ t₂)

  /-- Private inductive backing `ExprFields.Wf`. -/
  private inductive ExprFieldsWfImpl : {retTy : HareTy} → {fs : StructFields} →
      VarCtx V₁ V₂ → LblCtx L₁ L₂ → FnCtx F₁ F₂ →
      ExprFields V₁ L₁ F₁ retTy fs → ExprFields V₂ L₂ F₂ retTy fs → Prop where
    | mk_nil {retTy Gv Gl Gf} : ExprFieldsWfImpl (retTy := retTy) Gv Gl Gf .nil .nil
    | mk_cons {retTy nm t fs Gv Gl Gf} {h₁ h₂ t₁ t₂} :
        ExprWfImpl (retTy := retTy) (t := t) Gv Gl Gf h₁ h₂ →
        ExprFieldsWfImpl (retTy := retTy) (fs := fs) Gv Gl Gf t₁ t₂ →
        ExprFieldsWfImpl (fs := (nm, t) :: fs) Gv Gl Gf (.cons h₁ t₁) (.cons h₂ t₂)

  /-- Private inductive backing `MatchArms.Wf`. -/
  private inductive MatchArmsWfImpl : {retTy resTy : HareTy} → {ts : List HareTy} →
      VarCtx V₁ V₂ → LblCtx L₁ L₂ → FnCtx F₁ F₂ →
      MatchArms V₁ L₁ F₁ retTy resTy ts → MatchArms V₂ L₂ F₂ retTy resTy ts → Prop where
    | mk_nil {retTy resTy Gv Gl Gf} :
        MatchArmsWfImpl (retTy := retTy) (resTy := resTy) Gv Gl Gf .nil .nil
    | mk_cons {retTy resTy t ts Gv Gl Gf}
        {a₁ : V₁ t → Expr V₁ L₁ F₁ retTy resTy} {a₂ : V₂ t → Expr V₂ L₂ F₂ retTy resTy}
        {r₁ r₂} :
        (∀ x₁ x₂, ExprWfImpl (⟨t, x₁, x₂⟩ :: Gv) Gl Gf (a₁ x₁) (a₂ x₂)) →
        MatchArmsWfImpl (ts := ts) Gv Gl Gf r₁ r₂ →
        MatchArmsWfImpl Gv Gl Gf (.cons a₁ r₁) (.cons a₂ r₂)

  /-- Private inductive backing `SwitchCases.Wf`. -/
  private inductive SwitchCasesWfImpl : {retTy scrutTy t : HareTy} →
      VarCtx V₁ V₂ → LblCtx L₁ L₂ → FnCtx F₁ F₂ →
      SwitchCases V₁ L₁ F₁ retTy scrutTy t → SwitchCases V₂ L₂ F₂ retTy scrutTy t → Prop where
    | mk_default {retTy scrutTy t Gv Gl Gf} {b₁ b₂} :
        ExprWfImpl (retTy := retTy) (t := t) Gv Gl Gf b₁ b₂ →
        SwitchCasesWfImpl (scrutTy := scrutTy) Gv Gl Gf (.default b₁) (.default b₂)
    | mk_case {retTy scrutTy t Gv Gl Gf} (pat : Val scrutTy) {b₁ b₂ r₁ r₂} :
        ExprWfImpl (retTy := retTy) (t := t) Gv Gl Gf b₁ b₂ →
        SwitchCasesWfImpl Gv Gl Gf r₁ r₂ →
        SwitchCasesWfImpl Gv Gl Gf (.case pat b₁ r₁) (.case pat b₂ r₂)
end

end WfInductives

public section

open LeanQbe.T (Ctx Member Tup TRel)

section WfDefs
variable {V₁ V₂ : HareTy → Type} {L₁ L₂ : HareTy → Type}
  {F₁ F₂ : List HareTy → HareTy → Type}

/-- Context-based relational parametricity on `Expr`.
Enforces `Gl = []` and `Expr.NoRet` on `defer_` cleanups (§6.7.51.7) so deferred expressions
cannot jump to outer labels or `return` from the enclosing function. -/
def Expr.Wf {retTy t : HareTy}
    (Gv : VarCtx V₁ V₂) (Gl : LblCtx L₁ L₂) (Gf : FnCtx F₁ F₂)
    (e₁ : Expr V₁ L₁ F₁ retTy t) (e₂ : Expr V₂ L₂ F₂ retTy t) : Prop :=
  ExprWfImpl Gv Gl Gf e₁ e₂

/-- Context-based relational parametricity on `ExprList`. -/
def ExprList.Wf {retTy : HareTy} {ts : List HareTy}
    (Gv : VarCtx V₁ V₂) (Gl : LblCtx L₁ L₂) (Gf : FnCtx F₁ F₂)
    (es₁ : ExprList V₁ L₁ F₁ retTy ts) (es₂ : ExprList V₂ L₂ F₂ retTy ts) : Prop :=
  ExprListWfImpl Gv Gl Gf es₁ es₂

/-- Context-based relational parametricity on `ExprFields`. -/
def ExprFields.Wf {retTy : HareTy} {fs : StructFields}
    (Gv : VarCtx V₁ V₂) (Gl : LblCtx L₁ L₂) (Gf : FnCtx F₁ F₂)
    (es₁ : ExprFields V₁ L₁ F₁ retTy fs) (es₂ : ExprFields V₂ L₂ F₂ retTy fs) : Prop :=
  ExprFieldsWfImpl Gv Gl Gf es₁ es₂

/-- Context-based relational parametricity on `MatchArms`. -/
def MatchArms.Wf {retTy resTy : HareTy} {ts : List HareTy}
    (Gv : VarCtx V₁ V₂) (Gl : LblCtx L₁ L₂) (Gf : FnCtx F₁ F₂)
    (as₁ : MatchArms V₁ L₁ F₁ retTy resTy ts) (as₂ : MatchArms V₂ L₂ F₂ retTy resTy ts) : Prop :=
  MatchArmsWfImpl Gv Gl Gf as₁ as₂

/-- Context-based relational parametricity on `SwitchCases`. -/
def SwitchCases.Wf {retTy scrutTy t : HareTy}
    (Gv : VarCtx V₁ V₂) (Gl : LblCtx L₁ L₂) (Gf : FnCtx F₁ F₂)
    (cs₁ : SwitchCases V₁ L₁ F₁ retTy scrutTy t)
    (cs₂ : SwitchCases V₂ L₂ F₂ retTy scrutTy t) : Prop :=
  SwitchCasesWfImpl Gv Gl Gf cs₁ cs₂

theorem Expr.Wf.var {retTy t : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {x₁ : V₁ t} {x₂ : V₂ t} (h : ⟨t, x₁, x₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf (.var x₁) (.var x₂) := .mk_var h
theorem Expr.Wf.const {retTy t : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂} (v : Val t) :
    Expr.Wf (retTy := retTy) Gv Gl Gf (.const v) (.const v) := .mk_const v
theorem Expr.Wf.unop {retTy a b : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂} (op : UnOp a b)
    {e₁ : Expr V₁ L₁ F₁ retTy a} {e₂ : Expr V₂ L₂ F₂ retTy a}
    (he : Expr.Wf (retTy := retTy) Gv Gl Gf e₁ e₂) :
    Expr.Wf Gv Gl Gf (.unop op e₁) (.unop op e₂) := .mk_unop op he
theorem Expr.Wf.binop {retTy a b c : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂} (op : BinOp a b c)
    {l₁ : Expr V₁ L₁ F₁ retTy a} {l₂ : Expr V₂ L₂ F₂ retTy a}
    {r₁ : Expr V₁ L₁ F₁ retTy b} {r₂ : Expr V₂ L₂ F₂ retTy b}
    (hl : Expr.Wf (retTy := retTy) Gv Gl Gf l₁ l₂)
    (hr : Expr.Wf (retTy := retTy) Gv Gl Gf r₁ r₂) :
    Expr.Wf Gv Gl Gf (.binop op l₁ r₁) (.binop op l₂ r₂) := .mk_binop op hl hr
theorem Expr.Wf.cast {retTy a b : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂} (op : CastOp a b)
    {e₁ : Expr V₁ L₁ F₁ retTy a} {e₂ : Expr V₂ L₂ F₂ retTy a}
    (he : Expr.Wf (retTy := retTy) Gv Gl Gf e₁ e₂) :
    Expr.Wf Gv Gl Gf (.cast op e₁) (.cast op e₂) := .mk_cast op he
theorem Expr.Wf.isType {retTy t : HareTy} {ts : List HareTy} {Gv : VarCtx V₁ V₂}
    {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂} (m : Member t ts)
    {e₁ : Expr V₁ L₁ F₁ retTy (.tagged ts)} {e₂ : Expr V₂ L₂ F₂ retTy (.tagged ts)}
    (he : Expr.Wf (retTy := retTy) Gv Gl Gf e₁ e₂) :
    Expr.Wf Gv Gl Gf (.isType m e₁) (.isType m e₂) := .mk_isType m he
theorem Expr.Wf.isNull {retTy t : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂}
    {e₁ : Expr V₁ L₁ F₁ retTy (.nullablePtr t)} {e₂ : Expr V₂ L₂ F₂ retTy (.nullablePtr t)}
    (he : Expr.Wf (retTy := retTy) (t := .nullablePtr t) Gv Gl Gf e₁ e₂) :
    Expr.Wf Gv Gl Gf (.isNull e₁) (.isNull e₂) := .mk_isNull he
theorem Expr.Wf.mkTuple {retTy : HareTy} {ts : List HareTy} {Gv : VarCtx V₁ V₂}
    {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {es₁ : ExprList V₁ L₁ F₁ retTy ts} {es₂ : ExprList V₂ L₂ F₂ retTy ts}
    (hes : ExprList.Wf (retTy := retTy) (ts := ts) Gv Gl Gf es₁ es₂) :
    Expr.Wf Gv Gl Gf (.mkTuple es₁) (.mkTuple es₂) := .mk_mkTuple hes
theorem Expr.Wf.projTuple {retTy : HareTy} {ts : List HareTy} {t : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂} (m : Member t ts)
    {e₁ : Expr V₁ L₁ F₁ retTy (.tuple ts)} {e₂ : Expr V₂ L₂ F₂ retTy (.tuple ts)}
    (he : Expr.Wf (retTy := retTy) Gv Gl Gf e₁ e₂) :
    Expr.Wf Gv Gl Gf (.projTuple m e₁) (.projTuple m e₂) := .mk_projTuple m he
theorem Expr.Wf.mkStruct {retTy : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂} (name : String) (packed : Bool) {fs : StructFields}
    {es₁ : ExprFields V₁ L₁ F₁ retTy fs} {es₂ : ExprFields V₂ L₂ F₂ retTy fs}
    (hes : ExprFields.Wf (retTy := retTy) (fs := fs) Gv Gl Gf es₁ es₂) :
    Expr.Wf Gv Gl Gf (.mkStruct name packed es₁) (.mkStruct name packed es₂) :=
  .mk_mkStruct name packed hes
theorem Expr.Wf.projStruct {retTy : HareTy} {name : String} {packed : Bool} {fs : StructFields}
    {nm : String} {t : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    (m : Member (nm, t) fs)
    {e₁ : Expr V₁ L₁ F₁ retTy (.struct name packed fs)}
    {e₂ : Expr V₂ L₂ F₂ retTy (.struct name packed fs)}
    (he : Expr.Wf (retTy := retTy) (t := .struct name packed fs) Gv Gl Gf e₁ e₂) :
    Expr.Wf Gv Gl Gf (.projStruct m e₁) (.projStruct m e₂) := .mk_projStruct m he
theorem Expr.Wf.mkSlice {retTy t : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂}
    {d₁ : Expr V₁ L₁ F₁ retTy (.nullablePtr t)} {d₂ : Expr V₂ L₂ F₂ retTy (.nullablePtr t)}
    {l₁ : Expr V₁ L₁ F₁ retTy .size} {l₂ : Expr V₂ L₂ F₂ retTy .size}
    {c₁ : Expr V₁ L₁ F₁ retTy .size} {c₂ : Expr V₂ L₂ F₂ retTy .size}
    (hd : Expr.Wf (retTy := retTy) (t := .nullablePtr t) Gv Gl Gf d₁ d₂)
    (hl : Expr.Wf (retTy := retTy) Gv Gl Gf l₁ l₂)
    (hc : Expr.Wf (retTy := retTy) Gv Gl Gf c₁ c₂) :
    Expr.Wf Gv Gl Gf (.mkSlice d₁ l₁ c₁) (.mkSlice d₂ l₂ c₂) := .mk_mkSlice hd hl hc
theorem Expr.Wf.sliceLen {retTy t : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂}
    {e₁ : Expr V₁ L₁ F₁ retTy (.slice t)} {e₂ : Expr V₂ L₂ F₂ retTy (.slice t)}
    (he : Expr.Wf (retTy := retTy) (t := .slice t) Gv Gl Gf e₁ e₂) :
    Expr.Wf Gv Gl Gf (.sliceLen e₁) (.sliceLen e₂) := .mk_sliceLen he
theorem Expr.Wf.sliceCap {retTy t : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂}
    {e₁ : Expr V₁ L₁ F₁ retTy (.slice t)} {e₂ : Expr V₂ L₂ F₂ retTy (.slice t)}
    (he : Expr.Wf (retTy := retTy) (t := .slice t) Gv Gl Gf e₁ e₂) :
    Expr.Wf Gv Gl Gf (.sliceCap e₁) (.sliceCap e₂) := .mk_sliceCap he
theorem Expr.Wf.sliceData {retTy t : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂}
    {e₁ : Expr V₁ L₁ F₁ retTy (.slice t)} {e₂ : Expr V₂ L₂ F₂ retTy (.slice t)}
    (he : Expr.Wf (retTy := retTy) (t := .slice t) Gv Gl Gf e₁ e₂) :
    Expr.Wf Gv Gl Gf (.sliceData e₁) (.sliceData e₂) := .mk_sliceData he
theorem Expr.Wf.deref {retTy t : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂}
    {p₁ : Expr V₁ L₁ F₁ retTy (.ptr t)} {p₂ : Expr V₂ L₂ F₂ retTy (.ptr t)}
    (hp : Expr.Wf (retTy := retTy) (t := .ptr t) Gv Gl Gf p₁ p₂) :
    Expr.Wf Gv Gl Gf (.deref p₁) (.deref p₂) := .mk_deref hp
theorem Expr.Wf.store {retTy t : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂}
    {p₁ : Expr V₁ L₁ F₁ retTy (.ptr t)} {p₂ : Expr V₂ L₂ F₂ retTy (.ptr t)}
    {v₁ : Expr V₁ L₁ F₁ retTy t} {v₂ : Expr V₂ L₂ F₂ retTy t}
    (hp : Expr.Wf (retTy := retTy) (t := .ptr t) Gv Gl Gf p₁ p₂)
    (hv : Expr.Wf (retTy := retTy) (t := t) Gv Gl Gf v₁ v₂) :
    Expr.Wf Gv Gl Gf (.store p₁ v₁) (.store p₂ v₂) := .mk_store hp hv
theorem Expr.Wf.sliceIndex {retTy t : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂}
    {s₁ : Expr V₁ L₁ F₁ retTy (.slice t)} {s₂ : Expr V₂ L₂ F₂ retTy (.slice t)}
    {i₁ : Expr V₁ L₁ F₁ retTy .size} {i₂ : Expr V₂ L₂ F₂ retTy .size}
    (hs : Expr.Wf (retTy := retTy) (t := .slice t) Gv Gl Gf s₁ s₂)
    (hi : Expr.Wf (retTy := retTy) Gv Gl Gf i₁ i₂) :
    Expr.Wf Gv Gl Gf (.sliceIndex s₁ i₁) (.sliceIndex s₂ i₂) := .mk_sliceIndex hs hi
theorem Expr.Wf.sliceStore {retTy t : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂}
    {s₁ : Expr V₁ L₁ F₁ retTy (.slice t)} {s₂ : Expr V₂ L₂ F₂ retTy (.slice t)}
    {i₁ : Expr V₁ L₁ F₁ retTy .size} {i₂ : Expr V₂ L₂ F₂ retTy .size}
    {v₁ : Expr V₁ L₁ F₁ retTy t} {v₂ : Expr V₂ L₂ F₂ retTy t}
    (hs : Expr.Wf (retTy := retTy) (t := .slice t) Gv Gl Gf s₁ s₂)
    (hi : Expr.Wf (retTy := retTy) Gv Gl Gf i₁ i₂)
    (hv : Expr.Wf (retTy := retTy) (t := t) Gv Gl Gf v₁ v₂) :
    Expr.Wf Gv Gl Gf (.sliceStore s₁ i₁ v₁) (.sliceStore s₂ i₂ v₂) := .mk_sliceStore hs hi hv
theorem Expr.Wf.subslice {retTy t : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂}
    {s₁ : Expr V₁ L₁ F₁ retTy (.slice t)} {s₂ : Expr V₂ L₂ F₂ retTy (.slice t)}
    {lo₁ : Expr V₁ L₁ F₁ retTy .size} {lo₂ : Expr V₂ L₂ F₂ retTy .size}
    {hi₁ : Expr V₁ L₁ F₁ retTy .size} {hi₂ : Expr V₂ L₂ F₂ retTy .size}
    (hs : Expr.Wf (retTy := retTy) (t := .slice t) Gv Gl Gf s₁ s₂)
    (hlo : Expr.Wf (retTy := retTy) Gv Gl Gf lo₁ lo₂)
    (hhi : Expr.Wf (retTy := retTy) Gv Gl Gf hi₁ hi₂) :
    Expr.Wf Gv Gl Gf (.subslice s₁ lo₁ hi₁) (.subslice s₂ lo₂ hi₂) := .mk_subslice hs hlo hhi
theorem Expr.Wf.let_ {retTy tx t : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂}
    {e₁ : Expr V₁ L₁ F₁ retTy tx} {e₂ : Expr V₂ L₂ F₂ retTy tx}
    {k₁ : V₁ tx → Expr V₁ L₁ F₁ retTy t} {k₂ : V₂ tx → Expr V₂ L₂ F₂ retTy t}
    (he : Expr.Wf Gv Gl Gf e₁ e₂)
    (hk : ∀ x₁ x₂, Expr.Wf (⟨tx, x₁, x₂⟩ :: Gv) Gl Gf (k₁ x₁) (k₂ x₂)) :
    Expr.Wf Gv Gl Gf (.let_ e₁ k₁) (.let_ e₂ k₂) := .mk_let_ he hk
theorem Expr.Wf.if_ {retTy t : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂}
    {c₁ : Expr V₁ L₁ F₁ retTy .bool} {c₂ : Expr V₂ L₂ F₂ retTy .bool}
    {t₁ : Expr V₁ L₁ F₁ retTy t} {t₂ : Expr V₂ L₂ F₂ retTy t}
    {e₁ : Expr V₁ L₁ F₁ retTy t} {e₂ : Expr V₂ L₂ F₂ retTy t}
    (hc : Expr.Wf (retTy := retTy) Gv Gl Gf c₁ c₂)
    (ht : Expr.Wf (retTy := retTy) (t := t) Gv Gl Gf t₁ t₂)
    (he : Expr.Wf (retTy := retTy) (t := t) Gv Gl Gf e₁ e₂) :
    Expr.Wf Gv Gl Gf (.if_ c₁ t₁ e₁) (.if_ c₂ t₂ e₂) := .mk_if_ hc ht he
theorem Expr.Wf.switch_ {retTy scrutTy t : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂}
    {s₁ : Expr V₁ L₁ F₁ retTy scrutTy} {s₂ : Expr V₂ L₂ F₂ retTy scrutTy}
    {cs₁ : SwitchCases V₁ L₁ F₁ retTy scrutTy t} {cs₂ : SwitchCases V₂ L₂ F₂ retTy scrutTy t}
    (hs : Expr.Wf (retTy := retTy) (t := scrutTy) Gv Gl Gf s₁ s₂)
    (hcs : SwitchCases.Wf (retTy := retTy) (t := t) Gv Gl Gf cs₁ cs₂) :
    Expr.Wf Gv Gl Gf (.switch_ s₁ cs₁) (.switch_ s₂ cs₂) := .mk_switch_ hs hcs
theorem Expr.Wf.match_ {retTy : HareTy} {ts : List HareTy} {t : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {s₁ : Expr V₁ L₁ F₁ retTy (.tagged ts)} {s₂ : Expr V₂ L₂ F₂ retTy (.tagged ts)}
    {as₁ : MatchArms V₁ L₁ F₁ retTy t ts} {as₂ : MatchArms V₂ L₂ F₂ retTy t ts}
    (hs : Expr.Wf (retTy := retTy) (t := .tagged ts) Gv Gl Gf s₁ s₂)
    (has : MatchArms.Wf (retTy := retTy) (resTy := t) Gv Gl Gf as₁ as₂) :
    Expr.Wf Gv Gl Gf (.match_ s₁ as₁) (.match_ s₂ as₂) := .mk_match_ hs has
theorem Expr.Wf.matchNull {retTy u t : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂}
    {s₁ : Expr V₁ L₁ F₁ retTy (.nullablePtr u)} {s₂ : Expr V₂ L₂ F₂ retTy (.nullablePtr u)}
    {n₁ : Expr V₁ L₁ F₁ retTy t} {n₂ : Expr V₂ L₂ F₂ retTy t}
    {p₁ : V₁ (.ptr u) → Expr V₁ L₁ F₁ retTy t} {p₂ : V₂ (.ptr u) → Expr V₂ L₂ F₂ retTy t}
    (hs : Expr.Wf (retTy := retTy) Gv Gl Gf s₁ s₂)
    (hn : Expr.Wf (retTy := retTy) Gv Gl Gf n₁ n₂)
    (hp : ∀ x₁ x₂, Expr.Wf (⟨.ptr u, x₁, x₂⟩ :: Gv) Gl Gf (p₁ x₁) (p₂ x₂)) :
    Expr.Wf Gv Gl Gf (.matchNull s₁ n₁ p₁) (.matchNull s₂ n₂ p₂) := .mk_matchNull hs hn hp
theorem Expr.Wf.block {retTy t : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂}
    {b₁ : L₁ t → Expr V₁ L₁ F₁ retTy t} {b₂ : L₂ t → Expr V₂ L₂ F₂ retTy t}
    (hb : ∀ l₁ l₂, Expr.Wf Gv (⟨t, l₁, l₂⟩ :: Gl) Gf (b₁ l₁) (b₂ l₂)) :
    Expr.Wf Gv Gl Gf (.block b₁) (.block b₂) := .mk_block hb
theorem Expr.Wf.loop {retTy st t : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂}
    {i₁ : Expr V₁ L₁ F₁ retTy st} {i₂ : Expr V₂ L₂ F₂ retTy st}
    {b₁ : L₁ st → L₁ t → V₁ st → Expr V₁ L₁ F₁ retTy st}
    {b₂ : L₂ st → L₂ t → V₂ st → Expr V₂ L₂ F₂ retTy st}
    (hi : Expr.Wf Gv Gl Gf i₁ i₂)
    (hb : ∀ c₁ c₂ k₁ k₂ s₁ s₂,
      Expr.Wf (⟨st, s₁, s₂⟩ :: Gv) (⟨st, c₁, c₂⟩ :: ⟨t, k₁, k₂⟩ :: Gl) Gf
        (b₁ c₁ k₁ s₁) (b₂ c₂ k₂ s₂)) :
    Expr.Wf Gv Gl Gf (.loop i₁ b₁) (.loop i₂ b₂) := .mk_loop hi hb
theorem Expr.Wf.jump {retTy u t : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂} {l₁ : L₁ u} {l₂ : L₂ u}
    {e₁ : Expr V₁ L₁ F₁ retTy u} {e₂ : Expr V₂ L₂ F₂ retTy u}
    (hl : ⟨u, l₁, l₂⟩ ∈ Gl) (he : Expr.Wf (retTy := retTy) Gv Gl Gf e₁ e₂) :
    Expr.Wf (t := t) Gv Gl Gf (.jump l₁ e₁) (.jump l₂ e₂) := .mk_jump hl he
theorem Expr.Wf.ret {retTy t : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂}
    {e₁ : Expr V₁ L₁ F₁ retTy retTy} {e₂ : Expr V₂ L₂ F₂ retTy retTy}
    (he : Expr.Wf (retTy := retTy) Gv Gl Gf e₁ e₂) :
    Expr.Wf (t := t) Gv Gl Gf (.ret e₁) (.ret e₂) := .mk_ret he
theorem Expr.Wf.abort {retTy t : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂} (reason : AbortReason) :
    Expr.Wf (retTy := retTy) (t := t) Gv Gl Gf (.abort reason) (.abort reason) := .mk_abort reason
theorem Expr.Wf.absurd {retTy t : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂}
    {e₁ : Expr V₁ L₁ F₁ retTy .never} {e₂ : Expr V₂ L₂ F₂ retTy .never}
    (he : Expr.Wf (retTy := retTy) Gv Gl Gf e₁ e₂) :
    Expr.Wf (t := t) Gv Gl Gf (.absurd e₁) (.absurd e₂) := .mk_absurd he
theorem Expr.Wf.defer_ {retTy t : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂}
    {c₁ : Expr V₁ L₁ F₁ .never .void} {c₂ : Expr V₂ L₂ F₂ .never .void}
    {b₁ : Expr V₁ L₁ F₁ retTy t} {b₂ : Expr V₂ L₂ F₂ retTy t}
    (hnr₁ : Expr.NoRet c₁) (hnr₂ : Expr.NoRet c₂)
    (hc : Expr.Wf Gv ([] : LblCtx L₁ L₂) Gf c₁ c₂)
    (hb : Expr.Wf (retTy := retTy) (t := t) Gv Gl Gf b₁ b₂) :
    Expr.Wf Gv Gl Gf (.defer_ c₁ b₁) (.defer_ c₂ b₂) := .mk_defer_ hnr₁ hnr₂ hc hb
theorem Expr.Wf.defer_inv {retTy t : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂}
    {c₁ : Expr V₁ L₁ F₁ .never .void} {c₂ : Expr V₂ L₂ F₂ .never .void}
    {b₁ : Expr V₁ L₁ F₁ retTy t} {b₂ : Expr V₂ L₂ F₂ retTy t}
    (h : Expr.Wf Gv Gl Gf (.defer_ c₁ b₁) (.defer_ c₂ b₂)) :
    Expr.NoRet c₁ ∧ Expr.NoRet c₂ ∧
      Expr.Wf Gv ([] : LblCtx L₁ L₂) Gf c₁ c₂ ∧ Expr.Wf Gv Gl Gf b₁ b₂ := by
  cases h with | mk_defer_ hnr₁ hnr₂ hc hb => exact ⟨hnr₁, hnr₂, hc, hb⟩
theorem Expr.Wf.call {retTy : HareTy} {as : List HareTy} {r : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {f₁ : F₁ as r} {f₂ : F₂ as r}
    {es₁ : ExprList V₁ L₁ F₁ retTy as} {es₂ : ExprList V₂ L₂ F₂ retTy as}
    (hf : ⟨(as, r), f₁, f₂⟩ ∈ Gf)
    (hes : ExprList.Wf (retTy := retTy) Gv Gl Gf es₁ es₂) :
    Expr.Wf Gv Gl Gf (.call f₁ es₁) (.call f₂ es₂) := .mk_call hf hes

theorem ExprList.Wf.nil {retTy : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂} :
    ExprList.Wf (retTy := retTy) Gv Gl Gf .nil .nil := .mk_nil
theorem ExprList.Wf.cons {retTy t : HareTy} {ts : List HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {h₁ : Expr V₁ L₁ F₁ retTy t} {h₂ : Expr V₂ L₂ F₂ retTy t}
    {t₁ : ExprList V₁ L₁ F₁ retTy ts} {t₂ : ExprList V₂ L₂ F₂ retTy ts}
    (hh : Expr.Wf (retTy := retTy) (t := t) Gv Gl Gf h₁ h₂)
    (ht : ExprList.Wf (retTy := retTy) (ts := ts) Gv Gl Gf t₁ t₂) :
    ExprList.Wf Gv Gl Gf (.cons h₁ t₁) (.cons h₂ t₂) := .mk_cons hh ht

theorem ExprFields.Wf.nil {retTy : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂} :
    ExprFields.Wf (retTy := retTy) Gv Gl Gf .nil .nil := .mk_nil
theorem ExprFields.Wf.cons {retTy : HareTy} {nm : String} {t : HareTy} {fs : StructFields}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {h₁ : Expr V₁ L₁ F₁ retTy t} {h₂ : Expr V₂ L₂ F₂ retTy t}
    {t₁ : ExprFields V₁ L₁ F₁ retTy fs} {t₂ : ExprFields V₂ L₂ F₂ retTy fs}
    (hh : Expr.Wf (retTy := retTy) (t := t) Gv Gl Gf h₁ h₂)
    (ht : ExprFields.Wf (retTy := retTy) (fs := fs) Gv Gl Gf t₁ t₂) :
    ExprFields.Wf (fs := (nm, t) :: fs) Gv Gl Gf (.cons h₁ t₁) (.cons h₂ t₂) := .mk_cons hh ht

theorem MatchArms.Wf.nil {retTy resTy : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂} :
    MatchArms.Wf (retTy := retTy) (resTy := resTy) Gv Gl Gf .nil .nil := .mk_nil
theorem MatchArms.Wf.cons {retTy resTy t : HareTy} {ts : List HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {a₁ : V₁ t → Expr V₁ L₁ F₁ retTy resTy} {a₂ : V₂ t → Expr V₂ L₂ F₂ retTy resTy}
    {r₁ : MatchArms V₁ L₁ F₁ retTy resTy ts} {r₂ : MatchArms V₂ L₂ F₂ retTy resTy ts}
    (ha : ∀ x₁ x₂, Expr.Wf (⟨t, x₁, x₂⟩ :: Gv) Gl Gf (a₁ x₁) (a₂ x₂))
    (hr : MatchArms.Wf (ts := ts) Gv Gl Gf r₁ r₂) :
    MatchArms.Wf Gv Gl Gf (.cons a₁ r₁) (.cons a₂ r₂) := .mk_cons ha hr

theorem SwitchCases.Wf.default {retTy scrutTy t : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {b₁ : Expr V₁ L₁ F₁ retTy t} {b₂ : Expr V₂ L₂ F₂ retTy t}
    (hb : Expr.Wf (retTy := retTy) (t := t) Gv Gl Gf b₁ b₂) :
    SwitchCases.Wf (scrutTy := scrutTy) Gv Gl Gf (.default b₁) (.default b₂) := .mk_default hb
theorem SwitchCases.Wf.case {retTy scrutTy t : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    (pat : Val scrutTy)
    {b₁ : Expr V₁ L₁ F₁ retTy t} {b₂ : Expr V₂ L₂ F₂ retTy t}
    {r₁ : SwitchCases V₁ L₁ F₁ retTy scrutTy t} {r₂ : SwitchCases V₂ L₂ F₂ retTy scrutTy t}
    (hb : Expr.Wf (retTy := retTy) (t := t) Gv Gl Gf b₁ b₂)
    (hr : SwitchCases.Wf Gv Gl Gf r₁ r₂) :
    SwitchCases.Wf Gv Gl Gf (.case pat b₁ r₁) (.case pat b₂ r₂) := .mk_case pat hb hr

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
@[expose] def Func.Wf {as : List HareTy} {r : HareTy} (f : Func as r) : Prop :=
  ∀ (V₁ V₂ : HareTy → Type) (L₁ L₂ : HareTy → Type) (F₁ F₂ : List HareTy → HareTy → Type)
    (xs₁ : Tup V₁ as) (xs₂ : Tup V₂ as),
    Expr.Wf (Tup.zip xs₁ xs₂) ([] : LblCtx L₁ L₂) ([] : FnCtx F₁ F₂)
      (f V₁ L₁ F₁ xs₁) (f V₂ L₂ F₂ xs₂)

/-- Closed PHOAS well-formedness of a `ClosedModule`. -/
@[expose] def ClosedModule.Wf {exports : List FnSig} (M : ClosedModule exports) : Prop :=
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

/-! ## 4. Context Weakening & `Wf → Sim` Bridge Theorems (`<= std3`) -/

section NoRetCtors
variable {V : HareTy → Type} {L : HareTy → Type} {F : List HareTy → HareTy → Type}

theorem Expr.NoRet.var {retTy t} (x : V t) :
    Expr.NoRet (L := L) (F := F) (retTy := retTy) (.var x) := trivial
theorem Expr.NoRet.const {retTy t} (v : Val t) :
    Expr.NoRet (V := V) (L := L) (F := F) (retTy := retTy) (.const v) := trivial
theorem Expr.NoRet.unop {retTy a b} (op : UnOp a b) {e : Expr V L F retTy a}
    (h : Expr.NoRet e) : Expr.NoRet (.unop op e) := h
theorem Expr.NoRet.binop {retTy a b c} (op : BinOp a b c)
    {e₁ : Expr V L F retTy a} {e₂ : Expr V L F retTy b}
    (h₁ : Expr.NoRet e₁) (h₂ : Expr.NoRet e₂) : Expr.NoRet (.binop op e₁ e₂) := ⟨h₁, h₂⟩
theorem Expr.NoRet.cast {retTy a b} (op : CastOp a b) {e : Expr V L F retTy a}
    (h : Expr.NoRet e) : Expr.NoRet (.cast op e) := h
theorem Expr.NoRet.isType {retTy t ts} (m : Member t ts) {e : Expr V L F retTy (.tagged ts)}
    (h : Expr.NoRet e) : Expr.NoRet (.isType m e) := h
theorem Expr.NoRet.isNull {retTy t} {e : Expr V L F retTy (.nullablePtr t)}
    (h : Expr.NoRet e) : Expr.NoRet (.isNull e) := h
theorem Expr.NoRet.mkTuple {retTy ts} {es : ExprList V L F retTy ts}
    (h : ExprList.NoRet es) : Expr.NoRet (.mkTuple es) := h
theorem Expr.NoRet.projTuple {retTy ts t} (m : Member t ts) {e : Expr V L F retTy (.tuple ts)}
    (h : Expr.NoRet e) : Expr.NoRet (.projTuple m e) := h
theorem Expr.NoRet.mkStruct {retTy} (name : String) (packed : Bool) {fs}
    {es : ExprFields V L F retTy fs}
    (h : ExprFields.NoRet es) : Expr.NoRet (.mkStruct name packed es) := h
theorem Expr.NoRet.projStruct {retTy name packed fs nm t} (m : Member (nm, t) fs)
    {e : Expr V L F retTy (.struct name packed fs)}
    (h : Expr.NoRet e) : Expr.NoRet (.projStruct m e) := h
theorem Expr.NoRet.mkSlice {retTy t}
    {d : Expr V L F retTy (.nullablePtr t)} {l c : Expr V L F retTy .size}
    (hd : Expr.NoRet d) (hl : Expr.NoRet l) (hc : Expr.NoRet c) :
    Expr.NoRet (.mkSlice d l c) := ⟨hd, hl, hc⟩
theorem Expr.NoRet.sliceLen {retTy t} {e : Expr V L F retTy (.slice t)}
    (h : Expr.NoRet e) : Expr.NoRet (.sliceLen e) := h
theorem Expr.NoRet.sliceCap {retTy t} {e : Expr V L F retTy (.slice t)}
    (h : Expr.NoRet e) : Expr.NoRet (.sliceCap e) := h
theorem Expr.NoRet.sliceData {retTy t} {e : Expr V L F retTy (.slice t)}
    (h : Expr.NoRet e) : Expr.NoRet (.sliceData e) := h
theorem Expr.NoRet.deref {retTy t} {p : Expr V L F retTy (.ptr t)}
    (h : Expr.NoRet p) : Expr.NoRet (.deref p) := h
theorem Expr.NoRet.store {retTy t} {p : Expr V L F retTy (.ptr t)} {v : Expr V L F retTy t}
    (hp : Expr.NoRet p) (hv : Expr.NoRet v) : Expr.NoRet (.store p v) := ⟨hp, hv⟩
theorem Expr.NoRet.sliceIndex {retTy t}
    {s : Expr V L F retTy (.slice t)} {i : Expr V L F retTy .size}
    (hs : Expr.NoRet s) (hi : Expr.NoRet i) : Expr.NoRet (.sliceIndex s i) := ⟨hs, hi⟩
theorem Expr.NoRet.sliceStore {retTy t}
    {s : Expr V L F retTy (.slice t)} {i : Expr V L F retTy .size} {v : Expr V L F retTy t}
    (hs : Expr.NoRet s) (hi : Expr.NoRet i) (hv : Expr.NoRet v) :
    Expr.NoRet (.sliceStore s i v) := ⟨hs, hi, hv⟩
theorem Expr.NoRet.subslice {retTy t}
    {s : Expr V L F retTy (.slice t)} {lo hi : Expr V L F retTy .size}
    (hs : Expr.NoRet s) (hlo : Expr.NoRet lo) (hhi : Expr.NoRet hi) :
    Expr.NoRet (.subslice s lo hi) := ⟨hs, hlo, hhi⟩
theorem Expr.NoRet.let_ {retTy tx t} {e : Expr V L F retTy tx} {k : V tx → Expr V L F retTy t}
    (he : Expr.NoRet e) (hk : ∀ x, Expr.NoRet (k x)) : Expr.NoRet (.let_ e k) := ⟨he, hk⟩
theorem Expr.NoRet.if_ {retTy t}
    {c : Expr V L F retTy .bool} {thn els : Expr V L F retTy t}
    (hc : Expr.NoRet c) (ht : Expr.NoRet thn) (he : Expr.NoRet els) :
    Expr.NoRet (.if_ c thn els) := ⟨hc, ht, he⟩
theorem Expr.NoRet.switch_ {retTy scrutTy t}
    {s : Expr V L F retTy scrutTy} {cs : SwitchCases V L F retTy scrutTy t}
    (hs : Expr.NoRet s) (hcs : SwitchCases.NoRet cs) : Expr.NoRet (.switch_ s cs) := ⟨hs, hcs.2⟩
theorem Expr.NoRet.match_ {retTy ts t}
    {s : Expr V L F retTy (.tagged ts)} {arms : MatchArms V L F retTy t ts}
    (hs : Expr.NoRet s) (ha : MatchArms.NoRet arms) : Expr.NoRet (.match_ s arms) := ⟨hs, ha.2⟩
theorem Expr.NoRet.matchNull {retTy u t}
    {s : Expr V L F retTy (.nullablePtr u)} {n : Expr V L F retTy t}
    {p : V (.ptr u) → Expr V L F retTy t}
    (hs : Expr.NoRet s) (hn : Expr.NoRet n) (hp : ∀ x, Expr.NoRet (p x)) :
    Expr.NoRet (.matchNull s n p) := ⟨hs, hn, hp⟩
theorem Expr.NoRet.block {retTy t} {b : L t → Expr V L F retTy t}
    (hb : ∀ l, Expr.NoRet (b l)) : Expr.NoRet (.block b) := hb
theorem Expr.NoRet.loop {retTy st t} {i : Expr V L F retTy st}
    {b : L st → L t → V st → Expr V L F retTy st}
    (hi : Expr.NoRet i) (hb : ∀ c k s, Expr.NoRet (b c k s)) :
    Expr.NoRet (.loop i b) := ⟨hi, hb⟩
theorem Expr.NoRet.jump {retTy u t} (lbl : L u) {e : Expr V L F retTy u}
    (he : Expr.NoRet e) : Expr.NoRet (t := t) (.jump lbl e) := he
theorem Expr.NoRet.not_ret {retTy t} (e : Expr V L F retTy retTy) :
    ¬ Expr.NoRet (t := t) (.ret e) := id
theorem Expr.NoRet.abort {retTy t} (reason : AbortReason) :
    Expr.NoRet (V := V) (L := L) (F := F) (retTy := retTy) (t := t) (.abort reason) := trivial
theorem Expr.NoRet.absurd {retTy t} {e : Expr V L F retTy .never}
    (he : Expr.NoRet e) : Expr.NoRet (t := t) (.absurd e) := he
theorem Expr.NoRet.defer_ {retTy t}
    {c : Expr V L F .never .void} {b : Expr V L F retTy t}
    (hc : Expr.NoRet c) (hb : Expr.NoRet b) : Expr.NoRet (.defer_ c b) := ⟨hc, hb⟩
theorem Expr.NoRet.call {retTy as r} (f : F as r) {es : ExprList V L F retTy as}
    (hes : ExprList.NoRet es) : Expr.NoRet (.call f es) := hes

theorem ExprList.NoRet.nil {retTy} :
    ExprList.NoRet (V := V) (L := L) (F := F) (retTy := retTy) .nil := trivial
theorem ExprList.NoRet.cons {retTy t ts}
    {h : Expr V L F retTy t} {tl : ExprList V L F retTy ts}
    (hh : Expr.NoRet h) (ht : ExprList.NoRet tl) : ExprList.NoRet (.cons h tl) := ⟨hh, ht⟩

theorem ExprFields.NoRet.nil {retTy} :
    ExprFields.NoRet (V := V) (L := L) (F := F) (retTy := retTy) .nil := trivial
theorem ExprFields.NoRet.cons {retTy nm t fs}
    {h : Expr V L F retTy t} {tl : ExprFields V L F retTy fs}
    (hh : Expr.NoRet h) (ht : ExprFields.NoRet tl) :
    ExprFields.NoRet (fs := (nm, t) :: fs) (.cons h tl) := ⟨hh, ht⟩

theorem MatchArms.NoRet.nil {retTy resTy} :
    MatchArms.NoRet (V := V) (L := L) (F := F) (retTy := retTy) (resTy := resTy) .nil :=
  ⟨trivial, trivial⟩
theorem MatchArms.NoRet.cons {retTy resTy t ts}
    {arm : V t → Expr V L F retTy resTy} {rest : MatchArms V L F retTy resTy ts}
    (ha : ∀ x, Expr.NoRet (arm x)) (hr : MatchArms.NoRet rest) :
    MatchArms.NoRet (.cons arm rest) := ⟨trivial, ha, hr.2⟩

theorem SwitchCases.NoRet.default {retTy scrutTy t} {b : Expr V L F retTy t}
    (hb : Expr.NoRet b) : SwitchCases.NoRet (scrutTy := scrutTy) (.default b) := ⟨trivial, hb⟩
theorem SwitchCases.NoRet.case {retTy scrutTy t} (pat : Val scrutTy)
    {b : Expr V L F retTy t} {rest : SwitchCases V L F retTy scrutTy t}
    (hb : Expr.NoRet b) (hr : SwitchCases.NoRet rest) :
    SwitchCases.NoRet (.case pat b rest) := ⟨trivial, hb, hr.2⟩

end NoRetCtors

section WfLemmas
variable {V₁ V₂ : HareTy → Type} {L₁ L₂ : HareTy → Type}
  {F₁ F₂ : List HareTy → HareTy → Type}

private theorem mem_cons_mono {α : Type} {x : α} {xs ys : List α}
    (h : ∀ p, p ∈ xs → p ∈ ys) : ∀ p, p ∈ x :: xs → p ∈ x :: ys := by
  intro p hp
  cases hp with
  | head => exact .head _
  | tail _ hp' => exact .tail _ (h _ hp')

theorem wf_rec_bundle
    {m1 : ∀ {retTy t : HareTy}, VarCtx V₁ V₂ → LblCtx L₁ L₂ → FnCtx F₁ F₂ →
        Expr V₁ L₁ F₁ retTy t → Expr V₂ L₂ F₂ retTy t → Prop}
    {m2 : ∀ {retTy : HareTy} {ts : List HareTy}, VarCtx V₁ V₂ → LblCtx L₁ L₂ → FnCtx F₁ F₂ →
        ExprList V₁ L₁ F₁ retTy ts → ExprList V₂ L₂ F₂ retTy ts → Prop}
    {m3 : ∀ {retTy : HareTy} {fs : StructFields}, VarCtx V₁ V₂ → LblCtx L₁ L₂ → FnCtx F₁ F₂ →
        ExprFields V₁ L₁ F₁ retTy fs → ExprFields V₂ L₂ F₂ retTy fs → Prop}
    {m4 : ∀ {retTy resTy : HareTy} {ts : List HareTy}, VarCtx V₁ V₂ → LblCtx L₁ L₂ → FnCtx F₁ F₂ →
        MatchArms V₁ L₁ F₁ retTy resTy ts → MatchArms V₂ L₂ F₂ retTy resTy ts → Prop}
    {m5 : ∀ {retTy scrutTy t : HareTy}, VarCtx V₁ V₂ → LblCtx L₁ L₂ → FnCtx F₁ F₂ →
        SwitchCases V₁ L₁ F₁ retTy scrutTy t → SwitchCases V₂ L₂ F₂ retTy scrutTy t → Prop}
    (c1 : ∀ {retTy t Gv Gl Gf} {x₁ : V₁ t} {x₂ : V₂ t},
      ⟨t, x₁, x₂⟩ ∈ Gv → m1 (retTy := retTy) Gv Gl Gf (.var x₁) (.var x₂))
    (c2 : ∀ {retTy t Gv Gl Gf} (v : Val t),
      m1 (retTy := retTy) Gv Gl Gf (.const v) (.const v))
    (c3 : ∀ {retTy a b Gv Gl Gf e₁ e₂} (op : UnOp a b),
      m1 (retTy := retTy) Gv Gl Gf e₁ e₂ → m1 Gv Gl Gf (.unop op e₁) (.unop op e₂))
    (c4 : ∀ {retTy a b c Gv Gl Gf l₁ l₂ r₁ r₂} (op : BinOp a b c),
      m1 (retTy := retTy) Gv Gl Gf l₁ l₂ → m1 (retTy := retTy) Gv Gl Gf r₁ r₂ →
      m1 Gv Gl Gf (.binop op l₁ r₁) (.binop op l₂ r₂))
    (c5 : ∀ {retTy a b Gv Gl Gf e₁ e₂} (op : CastOp a b),
      m1 (retTy := retTy) Gv Gl Gf e₁ e₂ → m1 Gv Gl Gf (.cast op e₁) (.cast op e₂))
    (c6 : ∀ {retTy t ts Gv Gl Gf e₁ e₂} (m : Member t ts),
      m1 (retTy := retTy) Gv Gl Gf e₁ e₂ → m1 Gv Gl Gf (.isType m e₁) (.isType m e₂))
    (c7 : ∀ {retTy t Gv Gl Gf} {e₁ e₂ : Expr _ _ _ retTy (.nullablePtr t)},
      m1 Gv Gl Gf e₁ e₂ → m1 Gv Gl Gf (.isNull e₁) (.isNull e₂))
    (c8 : ∀ {retTy ts Gv Gl Gf} {es₁ es₂},
      m2 (retTy := retTy) (ts := ts) Gv Gl Gf es₁ es₂ →
      m1 Gv Gl Gf (.mkTuple es₁) (.mkTuple es₂))
    (c9 : ∀ {retTy ts t Gv Gl Gf e₁ e₂} (m : Member t ts),
      m1 (retTy := retTy) Gv Gl Gf e₁ e₂ → m1 Gv Gl Gf (.projTuple m e₁) (.projTuple m e₂))
    (c10 : ∀ {retTy Gv Gl Gf fs es₁ es₂} (nm : String) (pk : Bool),
      m3 (retTy := retTy) (fs := fs) Gv Gl Gf es₁ es₂ →
      m1 Gv Gl Gf (.mkStruct nm pk es₁) (.mkStruct nm pk es₂))
    (c11 : ∀ {retTy nm pk fs fnm t Gv Gl Gf}
      {e₁ e₂ : Expr _ _ _ retTy (.struct nm pk fs)} (m : Member (fnm, t) fs),
      m1 Gv Gl Gf e₁ e₂ → m1 Gv Gl Gf (.projStruct m e₁) (.projStruct m e₂))
    (c12 : ∀ {retTy t Gv Gl Gf}
      {d₁ d₂ : Expr _ _ _ retTy (.nullablePtr t)} {l₁ l₂ c₁ c₂},
      m1 Gv Gl Gf d₁ d₂ → m1 Gv Gl Gf l₁ l₂ → m1 Gv Gl Gf c₁ c₂ →
      m1 Gv Gl Gf (.mkSlice d₁ l₁ c₁) (.mkSlice d₂ l₂ c₂))
    (c13 : ∀ {retTy t Gv Gl Gf} {e₁ e₂ : Expr _ _ _ retTy (.slice t)},
      m1 Gv Gl Gf e₁ e₂ → m1 Gv Gl Gf (.sliceLen e₁) (.sliceLen e₂))
    (c14 : ∀ {retTy t Gv Gl Gf} {e₁ e₂ : Expr _ _ _ retTy (.slice t)},
      m1 Gv Gl Gf e₁ e₂ → m1 Gv Gl Gf (.sliceCap e₁) (.sliceCap e₂))
    (c15 : ∀ {retTy t Gv Gl Gf} {e₁ e₂ : Expr _ _ _ retTy (.slice t)},
      m1 Gv Gl Gf e₁ e₂ → m1 Gv Gl Gf (.sliceData e₁) (.sliceData e₂))
    (c16 : ∀ {retTy t Gv Gl Gf} {p₁ p₂ : Expr _ _ _ retTy (.ptr t)},
      m1 Gv Gl Gf p₁ p₂ → m1 Gv Gl Gf (.deref p₁) (.deref p₂))
    (c17 : ∀ {retTy t Gv Gl Gf} {p₁ p₂ : Expr _ _ _ retTy (.ptr t)} {v₁ v₂ : Expr _ _ _ retTy t},
      m1 Gv Gl Gf p₁ p₂ → m1 Gv Gl Gf v₁ v₂ → m1 Gv Gl Gf (.store p₁ v₁) (.store p₂ v₂))
    (c18 : ∀ {retTy t Gv Gl Gf} {s₁ s₂ : Expr _ _ _ retTy (.slice t)} {i₁ i₂},
      m1 Gv Gl Gf s₁ s₂ → m1 Gv Gl Gf i₁ i₂ →
      m1 Gv Gl Gf (.sliceIndex s₁ i₁) (.sliceIndex s₂ i₂))
    (c19 : ∀ {retTy t Gv Gl Gf} {s₁ s₂ : Expr _ _ _ retTy (.slice t)} {i₁ i₂}
      {v₁ v₂ : Expr _ _ _ retTy t},
      m1 Gv Gl Gf s₁ s₂ → m1 Gv Gl Gf i₁ i₂ → m1 Gv Gl Gf v₁ v₂ →
      m1 Gv Gl Gf (.sliceStore s₁ i₁ v₁) (.sliceStore s₂ i₂ v₂))
    (c20 : ∀ {retTy t Gv Gl Gf} {s₁ s₂ : Expr _ _ _ retTy (.slice t)} {lo₁ lo₂ hi₁ hi₂},
      m1 Gv Gl Gf s₁ s₂ → m1 Gv Gl Gf lo₁ lo₂ → m1 Gv Gl Gf hi₁ hi₂ →
      m1 Gv Gl Gf (.subslice s₁ lo₁ hi₁) (.subslice s₂ lo₂ hi₂))
    (c21 : ∀ {retTy tx t Gv Gl Gf} {e₁ : Expr _ _ _ retTy tx} {e₂ : Expr _ _ _ retTy tx}
      {k₁ : V₁ tx → Expr V₁ L₁ F₁ retTy t} {k₂ : V₂ tx → Expr V₂ L₂ F₂ retTy t},
      m1 Gv Gl Gf e₁ e₂ → (∀ x₁ x₂, m1 (⟨tx, x₁, x₂⟩ :: Gv) Gl Gf (k₁ x₁) (k₂ x₂)) →
      m1 Gv Gl Gf (.let_ e₁ k₁) (.let_ e₂ k₂))
    (c22 : ∀ {retTy t Gv Gl Gf} {c₁ c₂} {t₁ t₂ e₁ e₂ : Expr _ _ _ retTy t},
      m1 Gv Gl Gf c₁ c₂ → m1 Gv Gl Gf t₁ t₂ → m1 Gv Gl Gf e₁ e₂ →
      m1 Gv Gl Gf (.if_ c₁ t₁ e₁) (.if_ c₂ t₂ e₂))
    (c23 : ∀ {retTy scrutTy t Gv Gl Gf} {s₁ s₂ : Expr _ _ _ retTy scrutTy}
      {cs₁ cs₂ : SwitchCases _ _ _ retTy scrutTy t},
      m1 Gv Gl Gf s₁ s₂ → m5 Gv Gl Gf cs₁ cs₂ → m1 Gv Gl Gf (.switch_ s₁ cs₁) (.switch_ s₂ cs₂))
    (c24 : ∀ {retTy ts t Gv Gl Gf} {s₁ s₂ : Expr _ _ _ retTy (.tagged ts)}
      {as₁ as₂ : MatchArms _ _ _ retTy t ts},
      m1 Gv Gl Gf s₁ s₂ → m4 Gv Gl Gf as₁ as₂ → m1 Gv Gl Gf (.match_ s₁ as₁) (.match_ s₂ as₂))
    (c25 : ∀ {retTy u t Gv Gl Gf} {s₁ s₂ : Expr _ _ _ retTy (.nullablePtr u)}
      {n₁ n₂ : Expr _ _ _ retTy t}
      {p₁ : V₁ (.ptr u) → Expr V₁ L₁ F₁ retTy t} {p₂ : V₂ (.ptr u) → Expr V₂ L₂ F₂ retTy t},
      m1 Gv Gl Gf s₁ s₂ → m1 Gv Gl Gf n₁ n₂ →
      (∀ x₁ x₂, m1 (⟨.ptr u, x₁, x₂⟩ :: Gv) Gl Gf (p₁ x₁) (p₂ x₂)) →
      m1 Gv Gl Gf (.matchNull s₁ n₁ p₁) (.matchNull s₂ n₂ p₂))
    (c26 : ∀ {retTy t Gv Gl Gf} {b₁ : L₁ t → Expr V₁ L₁ F₁ retTy t}
      {b₂ : L₂ t → Expr V₂ L₂ F₂ retTy t},
      (∀ l₁ l₂, m1 Gv (⟨t, l₁, l₂⟩ :: Gl) Gf (b₁ l₁) (b₂ l₂)) →
      m1 Gv Gl Gf (.block b₁) (.block b₂))
    (c27 : ∀ {retTy st t Gv Gl Gf} {i₁ i₂ : Expr _ _ _ retTy st}
      {b₁ : L₁ st → L₁ t → V₁ st → Expr V₁ L₁ F₁ retTy st}
      {b₂ : L₂ st → L₂ t → V₂ st → Expr V₂ L₂ F₂ retTy st},
      m1 Gv Gl Gf i₁ i₂ →
      (∀ c₁ c₂ k₁ k₂ s₁ s₂,
        m1 (⟨st, s₁, s₂⟩ :: Gv) (⟨st, c₁, c₂⟩ :: ⟨t, k₁, k₂⟩ :: Gl) Gf
          (b₁ c₁ k₁ s₁) (b₂ c₂ k₂ s₂)) →
      m1 Gv Gl Gf (.loop i₁ b₁) (.loop i₂ b₂))
    (c28 : ∀ {retTy u t Gv Gl Gf} {l₁ : L₁ u} {l₂ : L₂ u} {e₁ e₂ : Expr _ _ _ retTy u},
      ⟨u, l₁, l₂⟩ ∈ Gl → m1 Gv Gl Gf e₁ e₂ → m1 (t := t) Gv Gl Gf (.jump l₁ e₁) (.jump l₂ e₂))
    (c29 : ∀ {retTy t Gv Gl Gf} {e₁ e₂ : Expr _ _ _ retTy retTy},
      m1 Gv Gl Gf e₁ e₂ → m1 (t := t) Gv Gl Gf (.ret e₁) (.ret e₂))
    (c30 : ∀ {retTy t Gv Gl Gf} (r : AbortReason),
      m1 (retTy := retTy) (t := t) Gv Gl Gf (.abort r) (.abort r))
    (c31 : ∀ {retTy t Gv Gl Gf} {e₁ e₂ : Expr _ _ _ retTy .never},
      m1 Gv Gl Gf e₁ e₂ → m1 (t := t) Gv Gl Gf (.absurd e₁) (.absurd e₂))
    (c32 : ∀ {retTy t Gv Gl Gf} {c₁ c₂} {b₁ b₂ : Expr _ _ _ retTy t},
      Expr.NoRet c₁ → Expr.NoRet c₂ → m1 Gv [] Gf c₁ c₂ → m1 Gv Gl Gf b₁ b₂ →
      m1 Gv Gl Gf (.defer_ c₁ b₁) (.defer_ c₂ b₂))
    (c33 : ∀ {retTy as r Gv Gl Gf} {f₁ : F₁ as r} {f₂ : F₂ as r}
      {es₁ es₂ : ExprList _ _ _ retTy as},
      ⟨(as, r), f₁, f₂⟩ ∈ Gf → m2 Gv Gl Gf es₁ es₂ →
      m1 Gv Gl Gf (.call f₁ es₁) (.call f₂ es₂))
    (c34 : ∀ {retTy Gv Gl Gf}, m2 (retTy := retTy) Gv Gl Gf .nil .nil)
    (c35 : ∀ {retTy t ts Gv Gl Gf} {h₁ h₂ : Expr _ _ _ retTy t}
      {t₁ t₂ : ExprList _ _ _ retTy ts},
      m1 Gv Gl Gf h₁ h₂ → m2 Gv Gl Gf t₁ t₂ → m2 Gv Gl Gf (.cons h₁ t₁) (.cons h₂ t₂))
    (c36 : ∀ {retTy Gv Gl Gf}, m3 (retTy := retTy) Gv Gl Gf .nil .nil)
    (c37 : ∀ {retTy : HareTy} {nm : String} {t : HareTy} {fs : StructFields} {Gv Gl Gf}
      {h₁ h₂ : Expr _ _ _ retTy t} {t₁ t₂ : ExprFields _ _ _ retTy fs},
      m1 Gv Gl Gf h₁ h₂ → m3 Gv Gl Gf t₁ t₂ →
      m3 Gv Gl Gf (.cons (nm := nm) h₁ t₁) (.cons (nm := nm) h₂ t₂))
    (c38 : ∀ {retTy resTy Gv Gl Gf}, m4 (retTy := retTy) (resTy := resTy) Gv Gl Gf .nil .nil)
    (c39 : ∀ {retTy resTy t ts Gv Gl Gf}
      {a₁ : V₁ t → Expr V₁ L₁ F₁ retTy resTy} {a₂ : V₂ t → Expr V₂ L₂ F₂ retTy resTy}
      {r₁ r₂ : MatchArms _ _ _ retTy resTy ts},
      (∀ x₁ x₂, m1 (⟨t, x₁, x₂⟩ :: Gv) Gl Gf (a₁ x₁) (a₂ x₂)) →
      m4 Gv Gl Gf r₁ r₂ → m4 Gv Gl Gf (.cons a₁ r₁) (.cons a₂ r₂))
    (c40 : ∀ {retTy scrutTy t Gv Gl Gf} {b₁ b₂ : Expr _ _ _ retTy t},
      m1 Gv Gl Gf b₁ b₂ → m5 (scrutTy := scrutTy) Gv Gl Gf (.default b₁) (.default b₂))
    (c41 : ∀ {retTy scrutTy t Gv Gl Gf} {b₁ b₂ : Expr _ _ _ retTy t}
      {r₁ r₂ : SwitchCases _ _ _ retTy scrutTy t} (pat : Val scrutTy),
      m1 Gv Gl Gf b₁ b₂ → m5 Gv Gl Gf r₁ r₂ →
      m5 Gv Gl Gf (.case pat b₁ r₁) (.case pat b₂ r₂)) :
    (∀ {retTy t Gv Gl Gf} {e₁ : Expr V₁ L₁ F₁ retTy t} {e₂ : Expr V₂ L₂ F₂ retTy t},
        Expr.Wf Gv Gl Gf e₁ e₂ → m1 Gv Gl Gf e₁ e₂) ∧
    (∀ {retTy ts Gv Gl Gf} {es₁ : ExprList V₁ L₁ F₁ retTy ts} {es₂ : ExprList V₂ L₂ F₂ retTy ts},
        ExprList.Wf Gv Gl Gf es₁ es₂ → m2 Gv Gl Gf es₁ es₂) ∧
    (∀ {retTy fs Gv Gl Gf} {es₁ : ExprFields V₁ L₁ F₁ retTy fs}
        {es₂ : ExprFields V₂ L₂ F₂ retTy fs},
        ExprFields.Wf Gv Gl Gf es₁ es₂ → m3 Gv Gl Gf es₁ es₂) ∧
    (∀ {retTy resTy ts Gv Gl Gf} {as₁ : MatchArms V₁ L₁ F₁ retTy resTy ts}
        {as₂ : MatchArms V₂ L₂ F₂ retTy resTy ts},
        MatchArms.Wf Gv Gl Gf as₁ as₂ → m4 Gv Gl Gf as₁ as₂) ∧
    (∀ {retTy scrutTy t Gv Gl Gf} {cs₁ : SwitchCases V₁ L₁ F₁ retTy scrutTy t}
        {cs₂ : SwitchCases V₂ L₂ F₂ retTy scrutTy t},
        SwitchCases.Wf Gv Gl Gf cs₁ cs₂ → m5 Gv Gl Gf cs₁ cs₂) := by
  let m1' := fun {retTy t : HareTy} (Gv : VarCtx V₁ V₂) (Gl : LblCtx L₁ L₂) (Gf : FnCtx F₁ F₂)
    (e₁ : Expr V₁ L₁ F₁ retTy t) (e₂ : Expr V₂ L₂ F₂ retTy t) (_ : Expr.Wf Gv Gl Gf e₁ e₂) =>
    m1 Gv Gl Gf e₁ e₂
  let m2' := fun {retTy : HareTy} {ts : List HareTy} (Gv : VarCtx V₁ V₂) (Gl : LblCtx L₁ L₂)
    (Gf : FnCtx F₁ F₂) (es₁ : ExprList V₁ L₁ F₁ retTy ts) (es₂ : ExprList V₂ L₂ F₂ retTy ts)
    (_ : ExprList.Wf Gv Gl Gf es₁ es₂) => m2 Gv Gl Gf es₁ es₂
  let m3' := fun {retTy : HareTy} {fs : StructFields} (Gv : VarCtx V₁ V₂) (Gl : LblCtx L₁ L₂)
    (Gf : FnCtx F₁ F₂) (es₁ : ExprFields V₁ L₁ F₁ retTy fs) (es₂ : ExprFields V₂ L₂ F₂ retTy fs)
    (_ : ExprFields.Wf Gv Gl Gf es₁ es₂) => m3 Gv Gl Gf es₁ es₂
  let m4' := fun {retTy resTy : HareTy} {ts : List HareTy} (Gv : VarCtx V₁ V₂)
    (Gl : LblCtx L₁ L₂) (Gf : FnCtx F₁ F₂) (as₁ : MatchArms V₁ L₁ F₁ retTy resTy ts)
    (as₂ : MatchArms V₂ L₂ F₂ retTy resTy ts) (_ : MatchArms.Wf Gv Gl Gf as₁ as₂) =>
    m4 Gv Gl Gf as₁ as₂
  let m5' := fun {retTy scrutTy t : HareTy} (Gv : VarCtx V₁ V₂) (Gl : LblCtx L₁ L₂)
    (Gf : FnCtx F₁ F₂) (cs₁ : SwitchCases V₁ L₁ F₁ retTy scrutTy t)
    (cs₂ : SwitchCases V₂ L₂ F₂ retTy scrutTy t) (_ : SwitchCases.Wf Gv Gl Gf cs₁ cs₂) =>
    m5 Gv Gl Gf cs₁ cs₂
  let r3 := fun {retTy a b Gv Gl Gf} op {e₁ e₂} (_ : Expr.Wf Gv Gl Gf e₁ e₂) ih =>
    @c3 retTy a b Gv Gl Gf e₁ e₂ op ih
  let r4 := fun {retTy a b c Gv Gl Gf} op {l₁ l₂ r₁ r₂}
    (_ : Expr.Wf Gv Gl Gf l₁ l₂) (_ : Expr.Wf Gv Gl Gf r₁ r₂) ih1 ih2 =>
    @c4 retTy a b c Gv Gl Gf l₁ l₂ r₁ r₂ op ih1 ih2
  let r5 := fun {retTy a b Gv Gl Gf} op {e₁ e₂} (_ : Expr.Wf Gv Gl Gf e₁ e₂) ih =>
    @c5 retTy a b Gv Gl Gf e₁ e₂ op ih
  let r6 := fun {retTy t ts Gv Gl Gf} m {e₁ e₂} (_ : Expr.Wf Gv Gl Gf e₁ e₂) ih =>
    @c6 retTy t ts Gv Gl Gf e₁ e₂ m ih
  let r7 := fun {retTy t Gv Gl Gf} {e₁ e₂} (_ : Expr.Wf Gv Gl Gf e₁ e₂) ih =>
    @c7 retTy t Gv Gl Gf e₁ e₂ ih
  let r8 := fun {retTy ts Gv Gl Gf} {es₁ es₂} (_ : ExprList.Wf Gv Gl Gf es₁ es₂) ih =>
    @c8 retTy ts Gv Gl Gf es₁ es₂ ih
  let r9 := fun {retTy ts t Gv Gl Gf} m {e₁ e₂} (_ : Expr.Wf Gv Gl Gf e₁ e₂) ih =>
    @c9 retTy ts t Gv Gl Gf e₁ e₂ m ih
  let r10 := fun {retTy Gv Gl Gf} nm pk {fs es₁ es₂} (_ : ExprFields.Wf Gv Gl Gf es₁ es₂) ih =>
    @c10 retTy Gv Gl Gf fs es₁ es₂ nm pk ih
  let r11 := fun {retTy nm pk fs fnm t Gv Gl Gf} m {e₁ e₂} (_ : Expr.Wf Gv Gl Gf e₁ e₂) ih =>
    @c11 retTy nm pk fs fnm t Gv Gl Gf e₁ e₂ m ih
  let r12 := fun {retTy t Gv Gl Gf} {d₁ d₂ l₁ l₂ c₁ c₂}
    (_ : Expr.Wf Gv Gl Gf d₁ d₂) (_ : Expr.Wf Gv Gl Gf l₁ l₂) (_ : Expr.Wf Gv Gl Gf c₁ c₂)
    ih1 ih2 ih3 => @c12 retTy t Gv Gl Gf d₁ d₂ l₁ l₂ c₁ c₂ ih1 ih2 ih3
  let r13 := fun {retTy t Gv Gl Gf} {e₁ e₂} (_ : Expr.Wf Gv Gl Gf e₁ e₂) ih =>
    @c13 retTy t Gv Gl Gf e₁ e₂ ih
  let r14 := fun {retTy t Gv Gl Gf} {e₁ e₂} (_ : Expr.Wf Gv Gl Gf e₁ e₂) ih =>
    @c14 retTy t Gv Gl Gf e₁ e₂ ih
  let r15 := fun {retTy t Gv Gl Gf} {e₁ e₂} (_ : Expr.Wf Gv Gl Gf e₁ e₂) ih =>
    @c15 retTy t Gv Gl Gf e₁ e₂ ih
  let r16 := fun {retTy t Gv Gl Gf} {p₁ p₂} (_ : Expr.Wf Gv Gl Gf p₁ p₂) ih =>
    @c16 retTy t Gv Gl Gf p₁ p₂ ih
  let r17 := fun {retTy t Gv Gl Gf} {p₁ p₂ v₁ v₂}
    (_ : Expr.Wf Gv Gl Gf p₁ p₂) (_ : Expr.Wf Gv Gl Gf v₁ v₂) ih1 ih2 =>
    @c17 retTy t Gv Gl Gf p₁ p₂ v₁ v₂ ih1 ih2
  let r18 := fun {retTy t Gv Gl Gf} {s₁ s₂ i₁ i₂}
    (_ : Expr.Wf Gv Gl Gf s₁ s₂) (_ : Expr.Wf Gv Gl Gf i₁ i₂) ih1 ih2 =>
    @c18 retTy t Gv Gl Gf s₁ s₂ i₁ i₂ ih1 ih2
  let r19 := fun {retTy t Gv Gl Gf} {s₁ s₂ i₁ i₂ v₁ v₂}
    (_ : Expr.Wf Gv Gl Gf s₁ s₂) (_ : Expr.Wf Gv Gl Gf i₁ i₂) (_ : Expr.Wf Gv Gl Gf v₁ v₂)
    ih1 ih2 ih3 => @c19 retTy t Gv Gl Gf s₁ s₂ i₁ i₂ v₁ v₂ ih1 ih2 ih3
  let r20 := fun {retTy t Gv Gl Gf} {s₁ s₂ lo₁ lo₂ hi₁ hi₂}
    (_ : Expr.Wf Gv Gl Gf s₁ s₂) (_ : Expr.Wf Gv Gl Gf lo₁ lo₂) (_ : Expr.Wf Gv Gl Gf hi₁ hi₂)
    ih1 ih2 ih3 => @c20 retTy t Gv Gl Gf s₁ s₂ lo₁ lo₂ hi₁ hi₂ ih1 ih2 ih3
  let r21 := fun {retTy tx t Gv Gl Gf} {e₁ e₂ k₁ k₂} (_ : Expr.Wf Gv Gl Gf e₁ e₂)
    (_ : ∀ x₁ x₂, Expr.Wf (⟨tx, x₁, x₂⟩ :: Gv) Gl Gf (k₁ x₁) (k₂ x₂)) ih1 ih2 =>
    @c21 retTy tx t Gv Gl Gf e₁ e₂ k₁ k₂ ih1 ih2
  let r22 := fun {retTy t Gv Gl Gf} {c₁ c₂ t₁ t₂ e₁ e₂}
    (_ : Expr.Wf Gv Gl Gf c₁ c₂) (_ : Expr.Wf Gv Gl Gf t₁ t₂) (_ : Expr.Wf Gv Gl Gf e₁ e₂)
    ih1 ih2 ih3 => @c22 retTy t Gv Gl Gf c₁ c₂ t₁ t₂ e₁ e₂ ih1 ih2 ih3
  let r23 := fun {retTy scrutTy t Gv Gl Gf} {s₁ s₂ cs₁ cs₂}
    (_ : Expr.Wf Gv Gl Gf s₁ s₂) (_ : SwitchCases.Wf Gv Gl Gf cs₁ cs₂) ih1 ih2 =>
    @c23 retTy scrutTy t Gv Gl Gf s₁ s₂ cs₁ cs₂ ih1 ih2
  let r24 := fun {retTy ts t Gv Gl Gf} {s₁ s₂ as₁ as₂}
    (_ : Expr.Wf Gv Gl Gf s₁ s₂) (_ : MatchArms.Wf Gv Gl Gf as₁ as₂) ih1 ih2 =>
    @c24 retTy ts t Gv Gl Gf s₁ s₂ as₁ as₂ ih1 ih2
  let r25 := fun {retTy u t Gv Gl Gf} {s₁ s₂ n₁ n₂ p₁ p₂}
    (_ : Expr.Wf Gv Gl Gf s₁ s₂) (_ : Expr.Wf Gv Gl Gf n₁ n₂)
    (_ : ∀ x₁ x₂, Expr.Wf (⟨.ptr u, x₁, x₂⟩ :: Gv) Gl Gf (p₁ x₁) (p₂ x₂)) ih1 ih2 ih3 =>
    @c25 retTy u t Gv Gl Gf s₁ s₂ n₁ n₂ p₁ p₂ ih1 ih2 ih3
  let r26 := fun {retTy t Gv Gl Gf} {b₁ b₂}
    (_ : ∀ l₁ l₂, Expr.Wf Gv (⟨t, l₁, l₂⟩ :: Gl) Gf (b₁ l₁) (b₂ l₂)) ih =>
    @c26 retTy t Gv Gl Gf b₁ b₂ ih
  let r27 := fun {retTy st t Gv Gl Gf} {i₁ i₂ b₁ b₂} (_ : Expr.Wf Gv Gl Gf i₁ i₂)
    (_ : ∀ c₁ c₂ k₁ k₂ s₁ s₂,
      Expr.Wf (⟨st, s₁, s₂⟩ :: Gv) (⟨st, c₁, c₂⟩ :: ⟨t, k₁, k₂⟩ :: Gl) Gf
        (b₁ c₁ k₁ s₁) (b₂ c₂ k₂ s₂)) ih1 ih2 =>
    @c27 retTy st t Gv Gl Gf i₁ i₂ b₁ b₂ ih1 ih2
  let r28 := fun {retTy u t Gv Gl Gf} {l₁ l₂ e₁ e₂} hm (_ : Expr.Wf Gv Gl Gf e₁ e₂) ih =>
    @c28 retTy u t Gv Gl Gf l₁ l₂ e₁ e₂ hm ih
  let r29 := fun {retTy t Gv Gl Gf} {e₁ e₂} (_ : Expr.Wf Gv Gl Gf e₁ e₂) ih =>
    @c29 retTy t Gv Gl Gf e₁ e₂ ih
  let r31 := fun {retTy t Gv Gl Gf} {e₁ e₂} (_ : Expr.Wf Gv Gl Gf e₁ e₂) ih =>
    @c31 retTy t Gv Gl Gf e₁ e₂ ih
  let r32 := fun {retTy t Gv Gl Gf} {c₁ c₂ b₁ b₂} hnr1 hnr2
    (_ : Expr.Wf Gv [] Gf c₁ c₂) (_ : Expr.Wf Gv Gl Gf b₁ b₂) ih1 ih2 =>
    @c32 retTy t Gv Gl Gf c₁ c₂ b₁ b₂ hnr1 hnr2 ih1 ih2
  let r33 := fun {retTy as r Gv Gl Gf} {f₁ f₂ es₁ es₂} hm (_ : ExprList.Wf Gv Gl Gf es₁ es₂) ih =>
    @c33 retTy as r Gv Gl Gf f₁ f₂ es₁ es₂ hm ih
  let r35 := fun {retTy t ts Gv Gl Gf} {h₁ h₂ t₁ t₂}
    (_ : Expr.Wf Gv Gl Gf h₁ h₂) (_ : ExprList.Wf Gv Gl Gf t₁ t₂) ih1 ih2 =>
    @c35 retTy t ts Gv Gl Gf h₁ h₂ t₁ t₂ ih1 ih2
  let r37 := fun {retTy nm t fs Gv Gl Gf} {h₁ h₂ t₁ t₂}
    (_ : Expr.Wf Gv Gl Gf h₁ h₂) (_ : ExprFields.Wf Gv Gl Gf t₁ t₂) ih1 ih2 =>
    @c37 retTy nm t fs Gv Gl Gf h₁ h₂ t₁ t₂ ih1 ih2
  let r39 := fun {retTy resTy t ts Gv Gl Gf} {a₁ a₂ r₁ r₂}
    (_ : ∀ x₁ x₂, Expr.Wf (⟨t, x₁, x₂⟩ :: Gv) Gl Gf (a₁ x₁) (a₂ x₂))
    (_ : MatchArms.Wf Gv Gl Gf r₁ r₂) ih1 ih2 =>
    @c39 retTy resTy t ts Gv Gl Gf a₁ a₂ r₁ r₂ ih1 ih2
  let r40 := fun {retTy scrutTy t Gv Gl Gf} {b₁ b₂} (_ : Expr.Wf Gv Gl Gf b₁ b₂) ih =>
    @c40 retTy scrutTy t Gv Gl Gf b₁ b₂ ih
  let r41 := fun {retTy scrutTy t Gv Gl Gf} pat {b₁ b₂ r₁ r₂}
    (_ : Expr.Wf Gv Gl Gf b₁ b₂) (_ : SwitchCases.Wf Gv Gl Gf r₁ r₂) ih1 ih2 =>
    @c41 retTy scrutTy t Gv Gl Gf b₁ b₂ r₁ r₂ pat ih1 ih2
  exact
    ⟨fun h => @ExprWfImpl.rec V₁ V₂ L₁ L₂ F₁ F₂ m1' m2' m3' m4' m5'
        c1 c2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20
        r21 r22 r23 r24 r25 r26 r27 r28 r29 c30 r31 r32 r33 c34 r35 c36 r37 c38 r39 r40 r41
        _ _ _ _ _ _ _ h,
     fun h => @ExprListWfImpl.rec V₁ V₂ L₁ L₂ F₁ F₂ m1' m2' m3' m4' m5'
        c1 c2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20
        r21 r22 r23 r24 r25 r26 r27 r28 r29 c30 r31 r32 r33 c34 r35 c36 r37 c38 r39 r40 r41
        _ _ _ _ _ _ _ h,
     fun h => @ExprFieldsWfImpl.rec V₁ V₂ L₁ L₂ F₁ F₂ m1' m2' m3' m4' m5'
        c1 c2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20
        r21 r22 r23 r24 r25 r26 r27 r28 r29 c30 r31 r32 r33 c34 r35 c36 r37 c38 r39 r40 r41
        _ _ _ _ _ _ _ h,
     fun h => @MatchArmsWfImpl.rec V₁ V₂ L₁ L₂ F₁ F₂ m1' m2' m3' m4' m5'
        c1 c2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20
        r21 r22 r23 r24 r25 r26 r27 r28 r29 c30 r31 r32 r33 c34 r35 c36 r37 c38 r39 r40 r41
        _ _ _ _ _ _ _ _ h,
     fun h => @SwitchCasesWfImpl.rec V₁ V₂ L₁ L₂ F₁ F₂ m1' m2' m3' m4' m5'
        c1 c2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20
        r21 r22 r23 r24 r25 r26 r27 r28 r29 c30 r31 r32 r33 c34 r35 c36 r37 c38 r39 r40 r41
        _ _ _ _ _ _ _ _ h⟩

private theorem wf_mono_all :
    (∀ {retTy t : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
        {e₁ : Expr V₁ L₁ F₁ retTy t} {e₂ : Expr V₂ L₂ F₂ retTy t},
      Expr.Wf Gv Gl Gf e₁ e₂ →
      ∀ {Gv' Gl' Gf'}, (∀ p, p ∈ Gv → p ∈ Gv') → (∀ p, p ∈ Gl → p ∈ Gl') →
        (∀ p, p ∈ Gf → p ∈ Gf') → Expr.Wf Gv' Gl' Gf' e₁ e₂) ∧
    (∀ {retTy : HareTy} {ts : List HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
        {Gf : FnCtx F₁ F₂} {es₁ : ExprList V₁ L₁ F₁ retTy ts} {es₂ : ExprList V₂ L₂ F₂ retTy ts},
      ExprList.Wf Gv Gl Gf es₁ es₂ →
      ∀ {Gv' Gl' Gf'}, (∀ p, p ∈ Gv → p ∈ Gv') → (∀ p, p ∈ Gl → p ∈ Gl') →
        (∀ p, p ∈ Gf → p ∈ Gf') → ExprList.Wf Gv' Gl' Gf' es₁ es₂) ∧
    (∀ {retTy : HareTy} {fs : StructFields} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
        {Gf : FnCtx F₁ F₂} {es₁ : ExprFields V₁ L₁ F₁ retTy fs}
        {es₂ : ExprFields V₂ L₂ F₂ retTy fs},
      ExprFields.Wf Gv Gl Gf es₁ es₂ →
      ∀ {Gv' Gl' Gf'}, (∀ p, p ∈ Gv → p ∈ Gv') → (∀ p, p ∈ Gl → p ∈ Gl') →
        (∀ p, p ∈ Gf → p ∈ Gf') → ExprFields.Wf Gv' Gl' Gf' es₁ es₂) ∧
    (∀ {retTy resTy : HareTy} {ts : List HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
        {Gf : FnCtx F₁ F₂} {as₁ : MatchArms V₁ L₁ F₁ retTy resTy ts}
        {as₂ : MatchArms V₂ L₂ F₂ retTy resTy ts},
      MatchArms.Wf Gv Gl Gf as₁ as₂ →
      ∀ {Gv' Gl' Gf'}, (∀ p, p ∈ Gv → p ∈ Gv') → (∀ p, p ∈ Gl → p ∈ Gl') →
        (∀ p, p ∈ Gf → p ∈ Gf') → MatchArms.Wf Gv' Gl' Gf' as₁ as₂) ∧
    (∀ {retTy scrutTy t : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
        {cs₁ : SwitchCases V₁ L₁ F₁ retTy scrutTy t} {cs₂ : SwitchCases V₂ L₂ F₂ retTy scrutTy t},
      SwitchCases.Wf Gv Gl Gf cs₁ cs₂ →
      ∀ {Gv' Gl' Gf'}, (∀ p, p ∈ Gv → p ∈ Gv') → (∀ p, p ∈ Gl → p ∈ Gl') →
        (∀ p, p ∈ Gf → p ∈ Gf') → SwitchCases.Wf Gv' Gl' Gf' cs₁ cs₂) :=
  wf_rec_bundle
    (m1 := fun Gv Gl Gf e₁ e₂ => ∀ {Gv' Gl' Gf'}, (∀ p, p ∈ Gv → p ∈ Gv') →
      (∀ p, p ∈ Gl → p ∈ Gl') → (∀ p, p ∈ Gf → p ∈ Gf') → Expr.Wf Gv' Gl' Gf' e₁ e₂)
    (m2 := fun Gv Gl Gf es₁ es₂ => ∀ {Gv' Gl' Gf'}, (∀ p, p ∈ Gv → p ∈ Gv') →
      (∀ p, p ∈ Gl → p ∈ Gl') → (∀ p, p ∈ Gf → p ∈ Gf') → ExprList.Wf Gv' Gl' Gf' es₁ es₂)
    (m3 := fun Gv Gl Gf es₁ es₂ => ∀ {Gv' Gl' Gf'}, (∀ p, p ∈ Gv → p ∈ Gv') →
      (∀ p, p ∈ Gl → p ∈ Gl') → (∀ p, p ∈ Gf → p ∈ Gf') → ExprFields.Wf Gv' Gl' Gf' es₁ es₂)
    (m4 := fun Gv Gl Gf as₁ as₂ => ∀ {Gv' Gl' Gf'}, (∀ p, p ∈ Gv → p ∈ Gv') →
      (∀ p, p ∈ Gl → p ∈ Gl') → (∀ p, p ∈ Gf → p ∈ Gf') → MatchArms.Wf Gv' Gl' Gf' as₁ as₂)
    (m5 := fun Gv Gl Gf cs₁ cs₂ => ∀ {Gv' Gl' Gf'}, (∀ p, p ∈ Gv → p ∈ Gv') →
      (∀ p, p ∈ Gl → p ∈ Gl') → (∀ p, p ∈ Gf → p ∈ Gf') → SwitchCases.Wf Gv' Gl' Gf' cs₁ cs₂)
    (fun hm _ _ _ hv _ _ => .var (hv _ hm))
    (fun v _ _ _ _ _ _ => .const v)
    (fun op ih _ _ _ hv hl hf => .unop op (ih hv hl hf))
    (fun op ih1 ih2 _ _ _ hv hl hf => .binop op (ih1 hv hl hf) (ih2 hv hl hf))
    (fun op ih _ _ _ hv hl hf => .cast op (ih hv hl hf))
    (fun m ih _ _ _ hv hl hf => .isType m (ih hv hl hf))
    (fun ih _ _ _ hv hl hf => .isNull (ih hv hl hf))
    (fun ih _ _ _ hv hl hf => .mkTuple (ih hv hl hf))
    (fun m ih _ _ _ hv hl hf => .projTuple m (ih hv hl hf))
    (fun nm pk ih _ _ _ hv hl hf => .mkStruct nm pk (ih hv hl hf))
    (fun m ih _ _ _ hv hl hf => .projStruct m (ih hv hl hf))
    (fun ihd ihl ihc _ _ _ hv hl hf => .mkSlice (ihd hv hl hf) (ihl hv hl hf) (ihc hv hl hf))
    (fun ih _ _ _ hv hl hf => .sliceLen (ih hv hl hf))
    (fun ih _ _ _ hv hl hf => .sliceCap (ih hv hl hf))
    (fun ih _ _ _ hv hl hf => .sliceData (ih hv hl hf))
    (fun ih _ _ _ hv hl hf => .deref (ih hv hl hf))
    (fun ihp ihv _ _ _ hv hl hf => .store (ihp hv hl hf) (ihv hv hl hf))
    (fun ihs ihi _ _ _ hv hl hf => .sliceIndex (ihs hv hl hf) (ihi hv hl hf))
    (fun ihs ihi ihv _ _ _ hv hl hf => .sliceStore (ihs hv hl hf) (ihi hv hl hf) (ihv hv hl hf))
    (fun ihs ihlo ihhi _ _ _ hv hl hf =>
      .subslice (ihs hv hl hf) (ihlo hv hl hf) (ihhi hv hl hf))
    (fun ihe ihk _ _ _ hv hl hf =>
      .let_ (ihe hv hl hf) (fun x₁ x₂ => ihk x₁ x₂ (mem_cons_mono hv) hl hf))
    (fun ihc iht ihe _ _ _ hv hl hf => .if_ (ihc hv hl hf) (iht hv hl hf) (ihe hv hl hf))
    (fun ihs ihcs _ _ _ hv hl hf => .switch_ (ihs hv hl hf) (ihcs hv hl hf))
    (fun ihs ihas _ _ _ hv hl hf => .match_ (ihs hv hl hf) (ihas hv hl hf))
    (fun ihs ihn ihp _ _ _ hv hl hf =>
      .matchNull (ihs hv hl hf) (ihn hv hl hf) (fun x₁ x₂ => ihp x₁ x₂ (mem_cons_mono hv) hl hf))
    (fun ihb _ _ _ hv hl hf => .block (fun l₁ l₂ => ihb l₁ l₂ hv (mem_cons_mono hl) hf))
    (fun ihi ihb _ _ _ hv hl hf =>
      .loop (ihi hv hl hf) fun c₁ c₂ k₁ k₂ s₁ s₂ =>
        ihb c₁ c₂ k₁ k₂ s₁ s₂ (mem_cons_mono hv) (mem_cons_mono (mem_cons_mono hl)) hf)
    (fun hm ihe _ _ _ hv hl hf => .jump (hl _ hm) (ihe hv hl hf))
    (fun ihe _ _ _ hv hl hf => .ret (ihe hv hl hf))
    (fun r _ _ _ _ _ _ => .abort r)
    (fun ihe _ _ _ hv hl hf => .absurd (ihe hv hl hf))
    (fun hnr₁ hnr₂ ihc ihb _ _ _ hv hl hf =>
      .defer_ hnr₁ hnr₂ (ihc hv (fun _ hm => hm) hf) (ihb hv hl hf))
    (fun hm ihes _ _ _ hv hl hf => .call (hf _ hm) (ihes hv hl hf))
    (fun _ _ _ => .nil)
    (fun ihh iht _ _ _ hv hl hf => .cons (ihh hv hl hf) (iht hv hl hf))
    (fun _ _ _ => .nil)
    (fun ihh iht _ _ _ hv hl hf => .cons (ihh hv hl hf) (iht hv hl hf))
    (fun _ _ _ => .nil)
    (fun iha ihr _ _ _ hv hl hf =>
      .cons (fun x₁ x₂ => iha x₁ x₂ (mem_cons_mono hv) hl hf) (ihr hv hl hf))
    (fun ihb _ _ _ hv hl hf => .default (ihb hv hl hf))
    (fun pat ihb ihr _ _ _ hv hl hf => .case pat (ihb hv hl hf) (ihr hv hl hf))

/-- Context weakening for `Expr.Wf`. -/
theorem Expr.Wf.mono {retTy t : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂} {e₁ : Expr V₁ L₁ F₁ retTy t} {e₂ : Expr V₂ L₂ F₂ retTy t}
    (h : Expr.Wf Gv Gl Gf e₁ e₂) :
    ∀ {Gv' : VarCtx V₁ V₂} {Gl' : LblCtx L₁ L₂} {Gf' : FnCtx F₁ F₂},
      (∀ p, p ∈ Gv → p ∈ Gv') → (∀ p, p ∈ Gl → p ∈ Gl') → (∀ p, p ∈ Gf → p ∈ Gf') →
      Expr.Wf Gv' Gl' Gf' e₁ e₂ :=
  wf_mono_all.1 h

/-- Context weakening for `ExprList.Wf`. -/
theorem ExprList.Wf.mono {retTy : HareTy} {ts : List HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {es₁ : ExprList V₁ L₁ F₁ retTy ts} {es₂ : ExprList V₂ L₂ F₂ retTy ts}
    (h : ExprList.Wf Gv Gl Gf es₁ es₂) :
    ∀ {Gv' : VarCtx V₁ V₂} {Gl' : LblCtx L₁ L₂} {Gf' : FnCtx F₁ F₂},
      (∀ p, p ∈ Gv → p ∈ Gv') → (∀ p, p ∈ Gl → p ∈ Gl') → (∀ p, p ∈ Gf → p ∈ Gf') →
      ExprList.Wf Gv' Gl' Gf' es₁ es₂ :=
  wf_mono_all.2.1 h

/-- Context weakening for `ExprFields.Wf`. -/
theorem ExprFields.Wf.mono {retTy : HareTy} {fs : StructFields}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {es₁ : ExprFields V₁ L₁ F₁ retTy fs} {es₂ : ExprFields V₂ L₂ F₂ retTy fs}
    (h : ExprFields.Wf Gv Gl Gf es₁ es₂) :
    ∀ {Gv' : VarCtx V₁ V₂} {Gl' : LblCtx L₁ L₂} {Gf' : FnCtx F₁ F₂},
      (∀ p, p ∈ Gv → p ∈ Gv') → (∀ p, p ∈ Gl → p ∈ Gl') → (∀ p, p ∈ Gf → p ∈ Gf') →
      ExprFields.Wf Gv' Gl' Gf' es₁ es₂ :=
  wf_mono_all.2.2.1 h

/-- Context weakening for `MatchArms.Wf`. -/
theorem MatchArms.Wf.mono {retTy resTy : HareTy} {ts : List HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {as₁ : MatchArms V₁ L₁ F₁ retTy resTy ts} {as₂ : MatchArms V₂ L₂ F₂ retTy resTy ts}
    (h : MatchArms.Wf Gv Gl Gf as₁ as₂) :
    ∀ {Gv' : VarCtx V₁ V₂} {Gl' : LblCtx L₁ L₂} {Gf' : FnCtx F₁ F₂},
      (∀ p, p ∈ Gv → p ∈ Gv') → (∀ p, p ∈ Gl → p ∈ Gl') → (∀ p, p ∈ Gf → p ∈ Gf') →
      MatchArms.Wf Gv' Gl' Gf' as₁ as₂ :=
  wf_mono_all.2.2.2.1 h

/-- Context weakening for `SwitchCases.Wf`. -/
theorem SwitchCases.Wf.mono {retTy scrutTy t : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {cs₁ : SwitchCases V₁ L₁ F₁ retTy scrutTy t}
    {cs₂ : SwitchCases V₂ L₂ F₂ retTy scrutTy t}
    (h : SwitchCases.Wf Gv Gl Gf cs₁ cs₂) :
    ∀ {Gv' : VarCtx V₁ V₂} {Gl' : LblCtx L₁ L₂} {Gf' : FnCtx F₁ F₂},
      (∀ p, p ∈ Gv → p ∈ Gv') → (∀ p, p ∈ Gl → p ∈ Gl') → (∀ p, p ∈ Gf → p ∈ Gf') →
      SwitchCases.Wf Gv' Gl' Gf' cs₁ cs₂ :=
  wf_mono_all.2.2.2.2 h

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

theorem trel_zip_all {α : Type} {f g : α → Type} {R : ∀ a, f a → g a → Prop}
    {as : List α} {xs : Tup f as} {ys : Tup g as}
    (h : TRel R xs ys) : ∀ p ∈ Tup.zip xs ys, R p.1 p.2.1 p.2.2 := by
  induction h with
  | nil => exact fun _ hp => False.elim (List.not_mem_nil hp)
  | cons hx _ ih =>
      intro p hp
      cases hp with
      | head => exact hx
      | tail _ hp' => exact ih p hp'

private theorem trel_of_mem_fnCtx {RF : ∀ as r, F₁ as r → F₂ as r → Prop} {Gf : FnCtx F₁ F₂}
    (hGf : ∀ p ∈ Gf, RF p.1.1 p.1.2 p.2.1 p.2.2)
    {exports : List FnSig} {fs₁ : Tup (fun s : FnSig => F₁ s.1 s.2) exports}
    {fs₂ : Tup (fun s : FnSig => F₂ s.1 s.2) exports}
    (h : TRel (fun sig f₁ f₂ => ⟨sig, f₁, f₂⟩ ∈ Gf) fs₁ fs₂) :
    TRel (fun sig f₁ f₂ => RF sig.1 sig.2 f₁ f₂) fs₁ fs₂ := by
  induction h with
  | nil => exact .nil
  | cons hx _ ih => exact .cons (hGf _ hx) ih

private theorem wf_toSim_all
    {RV : ∀ t, V₁ t → V₂ t → Prop} {RL : ∀ t, L₁ t → L₂ t → Prop}
    {RF : ∀ as r, F₁ as r → F₂ as r → Prop} :
    (∀ {retTy t : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
        {e₁ : Expr V₁ L₁ F₁ retTy t} {e₂ : Expr V₂ L₂ F₂ retTy t},
      Expr.Wf Gv Gl Gf e₁ e₂ →
      (∀ p ∈ Gv, RV p.1 p.2.1 p.2.2) → (∀ p ∈ Gl, RL p.1 p.2.1 p.2.2) →
      (∀ p ∈ Gf, RF p.1.1 p.1.2 p.2.1 p.2.2) → Expr.Sim RV RL RF e₁ e₂) ∧
    (∀ {retTy : HareTy} {ts : List HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
        {Gf : FnCtx F₁ F₂} {es₁ : ExprList V₁ L₁ F₁ retTy ts}
        {es₂ : ExprList V₂ L₂ F₂ retTy ts},
      ExprList.Wf Gv Gl Gf es₁ es₂ →
      (∀ p ∈ Gv, RV p.1 p.2.1 p.2.2) → (∀ p ∈ Gl, RL p.1 p.2.1 p.2.2) →
      (∀ p ∈ Gf, RF p.1.1 p.1.2 p.2.1 p.2.2) → ExprList.Sim RV RL RF es₁ es₂) ∧
    (∀ {retTy : HareTy} {fs : StructFields} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
        {Gf : FnCtx F₁ F₂} {es₁ : ExprFields V₁ L₁ F₁ retTy fs}
        {es₂ : ExprFields V₂ L₂ F₂ retTy fs},
      ExprFields.Wf Gv Gl Gf es₁ es₂ →
      (∀ p ∈ Gv, RV p.1 p.2.1 p.2.2) → (∀ p ∈ Gl, RL p.1 p.2.1 p.2.2) →
      (∀ p ∈ Gf, RF p.1.1 p.1.2 p.2.1 p.2.2) → ExprFields.Sim RV RL RF es₁ es₂) ∧
    (∀ {retTy resTy : HareTy} {ts : List HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
        {Gf : FnCtx F₁ F₂} {as₁ : MatchArms V₁ L₁ F₁ retTy resTy ts}
        {as₂ : MatchArms V₂ L₂ F₂ retTy resTy ts},
      MatchArms.Wf Gv Gl Gf as₁ as₂ →
      (∀ p ∈ Gv, RV p.1 p.2.1 p.2.2) → (∀ p ∈ Gl, RL p.1 p.2.1 p.2.2) →
      (∀ p ∈ Gf, RF p.1.1 p.1.2 p.2.1 p.2.2) → MatchArms.Sim RV RL RF as₁ as₂) ∧
    (∀ {retTy scrutTy t : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
        {cs₁ : SwitchCases V₁ L₁ F₁ retTy scrutTy t}
        {cs₂ : SwitchCases V₂ L₂ F₂ retTy scrutTy t},
      SwitchCases.Wf Gv Gl Gf cs₁ cs₂ →
      (∀ p ∈ Gv, RV p.1 p.2.1 p.2.2) → (∀ p ∈ Gl, RL p.1 p.2.1 p.2.2) →
      (∀ p ∈ Gf, RF p.1.1 p.1.2 p.2.1 p.2.2) → SwitchCases.Sim RV RL RF cs₁ cs₂) :=
  wf_rec_bundle
    (m1 := fun Gv Gl Gf e₁ e₂ => (∀ p ∈ Gv, RV p.1 p.2.1 p.2.2) →
      (∀ p ∈ Gl, RL p.1 p.2.1 p.2.2) → (∀ p ∈ Gf, RF p.1.1 p.1.2 p.2.1 p.2.2) →
      Expr.Sim RV RL RF e₁ e₂)
    (m2 := fun Gv Gl Gf es₁ es₂ => (∀ p ∈ Gv, RV p.1 p.2.1 p.2.2) →
      (∀ p ∈ Gl, RL p.1 p.2.1 p.2.2) → (∀ p ∈ Gf, RF p.1.1 p.1.2 p.2.1 p.2.2) →
      ExprList.Sim RV RL RF es₁ es₂)
    (m3 := fun Gv Gl Gf es₁ es₂ => (∀ p ∈ Gv, RV p.1 p.2.1 p.2.2) →
      (∀ p ∈ Gl, RL p.1 p.2.1 p.2.2) → (∀ p ∈ Gf, RF p.1.1 p.1.2 p.2.1 p.2.2) →
      ExprFields.Sim RV RL RF es₁ es₂)
    (m4 := fun Gv Gl Gf as₁ as₂ => (∀ p ∈ Gv, RV p.1 p.2.1 p.2.2) →
      (∀ p ∈ Gl, RL p.1 p.2.1 p.2.2) → (∀ p ∈ Gf, RF p.1.1 p.1.2 p.2.1 p.2.2) →
      MatchArms.Sim RV RL RF as₁ as₂)
    (m5 := fun Gv Gl Gf cs₁ cs₂ => (∀ p ∈ Gv, RV p.1 p.2.1 p.2.2) →
      (∀ p ∈ Gl, RL p.1 p.2.1 p.2.2) → (∀ p ∈ Gf, RF p.1.1 p.1.2 p.2.1 p.2.2) →
      SwitchCases.Sim RV RL RF cs₁ cs₂)
    (fun hm hGv _ _ => .var (hGv _ hm))
    (fun v _ _ _ => .const v)
    (fun op ih hGv hGl hGf => .unop op (ih hGv hGl hGf))
    (fun op ih1 ih2 hGv hGl hGf => .binop op (ih1 hGv hGl hGf) (ih2 hGv hGl hGf))
    (fun op ih hGv hGl hGf => .cast op (ih hGv hGl hGf))
    (fun m ih hGv hGl hGf => .isType m (ih hGv hGl hGf))
    (fun ih hGv hGl hGf => .isNull (ih hGv hGl hGf))
    (fun ih hGv hGl hGf => .mkTuple (ih hGv hGl hGf))
    (fun m ih hGv hGl hGf => .projTuple m (ih hGv hGl hGf))
    (fun nm pk ih hGv hGl hGf => .mkStruct nm pk (ih hGv hGl hGf))
    (fun m ih hGv hGl hGf => .projStruct m (ih hGv hGl hGf))
    (fun ihd ihl ihc hGv hGl hGf => .mkSlice (ihd hGv hGl hGf) (ihl hGv hGl hGf) (ihc hGv hGl hGf))
    (fun ih hGv hGl hGf => .sliceLen (ih hGv hGl hGf))
    (fun ih hGv hGl hGf => .sliceCap (ih hGv hGl hGf))
    (fun ih hGv hGl hGf => .sliceData (ih hGv hGl hGf))
    (fun ih hGv hGl hGf => .deref (ih hGv hGl hGf))
    (fun ihp ihv hGv hGl hGf => .store (ihp hGv hGl hGf) (ihv hGv hGl hGf))
    (fun ihs ihi hGv hGl hGf => .sliceIndex (ihs hGv hGl hGf) (ihi hGv hGl hGf))
    (fun ihs ihi ihv hGv hGl hGf =>
      .sliceStore (ihs hGv hGl hGf) (ihi hGv hGl hGf) (ihv hGv hGl hGf))
    (fun ihs ihlo ihhi hGv hGl hGf =>
      .subslice (ihs hGv hGl hGf) (ihlo hGv hGl hGf) (ihhi hGv hGl hGf))
    (fun ihe ihk hGv hGl hGf =>
      .let_ (ihe hGv hGl hGf) (fun x₁ x₂ hx => ihk x₁ x₂ (ctx_rel_cons hx hGv) hGl hGf))
    (fun ihc iht ihe hGv hGl hGf =>
      .if_ (ihc hGv hGl hGf) (iht hGv hGl hGf) (ihe hGv hGl hGf))
    (fun ihs ihcs hGv hGl hGf => .switch_ (ihs hGv hGl hGf) (ihcs hGv hGl hGf))
    (fun ihs ihas hGv hGl hGf => .match_ (ihs hGv hGl hGf) (ihas hGv hGl hGf))
    (fun ihs ihn ihp hGv hGl hGf =>
      .matchNull (ihs hGv hGl hGf) (ihn hGv hGl hGf)
        (fun x₁ x₂ hx => ihp x₁ x₂ (ctx_rel_cons hx hGv) hGl hGf))
    (fun ihb hGv hGl hGf => .block (fun l₁ l₂ hl => ihb l₁ l₂ hGv (ctx_rel_cons hl hGl) hGf))
    (fun ihi ihb hGv hGl hGf =>
      .loop (ihi hGv hGl hGf) fun c₁ c₂ k₁ k₂ s₁ s₂ hc hk hs =>
        ihb c₁ c₂ k₁ k₂ s₁ s₂ (ctx_rel_cons hs hGv) (ctx_rel_cons hc (ctx_rel_cons hk hGl)) hGf)
    (fun hm ihe hGv hGl hGf => .jump (hGl _ hm) (ihe hGv hGl hGf))
    (fun ihe hGv hGl hGf => .ret (ihe hGv hGl hGf))
    (fun r _ _ _ => .abort r)
    (fun ihe hGv hGl hGf => .absurd (ihe hGv hGl hGf))
    (fun _ _ ihc ihb hGv hGl hGf =>
      .defer_ (ihc hGv (fun _ hp => False.elim (List.not_mem_nil hp)) hGf) (ihb hGv hGl hGf))
    (fun hm ihes hGv hGl hGf => .call (hGf _ hm) (ihes hGv hGl hGf))
    (fun _ _ _ => .nil)
    (fun ihh iht hGv hGl hGf => .cons (ihh hGv hGl hGf) (iht hGv hGl hGf))
    (fun _ _ _ => .nil)
    (fun ihh iht hGv hGl hGf => .cons (ihh hGv hGl hGf) (iht hGv hGl hGf))
    (fun _ _ _ => .nil)
    (fun iha ihr hGv hGl hGf =>
      .cons (fun x₁ x₂ hx => iha x₁ x₂ (ctx_rel_cons hx hGv) hGl hGf) (ihr hGv hGl hGf))
    (fun ihb hGv hGl hGf => .default (ihb hGv hGl hGf))
    (fun pat ihb ihr hGv hGl hGf => .case pat (ihb hGv hGl hGf) (ihr hGv hGl hGf))

/-- Universal bridge from context-based `Expr.Wf` to relation-based `Expr.Sim`. -/
theorem Expr.Wf.toSim
    {RV : ∀ t, V₁ t → V₂ t → Prop} {RL : ∀ t, L₁ t → L₂ t → Prop}
    {RF : ∀ as r, F₁ as r → F₂ as r → Prop}
    {retTy t : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {e₁ : Expr V₁ L₁ F₁ retTy t} {e₂ : Expr V₂ L₂ F₂ retTy t}
    (h : Expr.Wf Gv Gl Gf e₁ e₂) :
    (∀ p ∈ Gv, RV p.1 p.2.1 p.2.2) →
    (∀ p ∈ Gl, RL p.1 p.2.1 p.2.2) →
    (∀ p ∈ Gf, RF p.1.1 p.1.2 p.2.1 p.2.2) →
    Expr.Sim RV RL RF e₁ e₂ :=
  wf_toSim_all.1 h

/-- Bridge `ExprList.Wf → ExprList.Sim`. -/
theorem ExprList.Wf.toSim
    {RV : ∀ t, V₁ t → V₂ t → Prop} {RL : ∀ t, L₁ t → L₂ t → Prop}
    {RF : ∀ as r, F₁ as r → F₂ as r → Prop}
    {retTy : HareTy} {ts : List HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂} {es₁ : ExprList V₁ L₁ F₁ retTy ts}
    {es₂ : ExprList V₂ L₂ F₂ retTy ts}
    (h : ExprList.Wf Gv Gl Gf es₁ es₂) :
    (∀ p ∈ Gv, RV p.1 p.2.1 p.2.2) →
    (∀ p ∈ Gl, RL p.1 p.2.1 p.2.2) →
    (∀ p ∈ Gf, RF p.1.1 p.1.2 p.2.1 p.2.2) →
    ExprList.Sim RV RL RF es₁ es₂ :=
  wf_toSim_all.2.1 h

/-- Bridge `ExprFields.Wf → ExprFields.Sim`. -/
theorem ExprFields.Wf.toSim
    {RV : ∀ t, V₁ t → V₂ t → Prop} {RL : ∀ t, L₁ t → L₂ t → Prop}
    {RF : ∀ as r, F₁ as r → F₂ as r → Prop}
    {retTy : HareTy} {fs : StructFields} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂} {es₁ : ExprFields V₁ L₁ F₁ retTy fs}
    {es₂ : ExprFields V₂ L₂ F₂ retTy fs}
    (h : ExprFields.Wf Gv Gl Gf es₁ es₂) :
    (∀ p ∈ Gv, RV p.1 p.2.1 p.2.2) →
    (∀ p ∈ Gl, RL p.1 p.2.1 p.2.2) →
    (∀ p ∈ Gf, RF p.1.1 p.1.2 p.2.1 p.2.2) →
    ExprFields.Sim RV RL RF es₁ es₂ :=
  wf_toSim_all.2.2.1 h

/-- Bridge `MatchArms.Wf → MatchArms.Sim`. -/
theorem MatchArms.Wf.toSim
    {RV : ∀ t, V₁ t → V₂ t → Prop} {RL : ∀ t, L₁ t → L₂ t → Prop}
    {RF : ∀ as r, F₁ as r → F₂ as r → Prop}
    {retTy resTy : HareTy} {ts : List HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂} {as₁ : MatchArms V₁ L₁ F₁ retTy resTy ts}
    {as₂ : MatchArms V₂ L₂ F₂ retTy resTy ts}
    (h : MatchArms.Wf Gv Gl Gf as₁ as₂) :
    (∀ p ∈ Gv, RV p.1 p.2.1 p.2.2) →
    (∀ p ∈ Gl, RL p.1 p.2.1 p.2.2) →
    (∀ p ∈ Gf, RF p.1.1 p.1.2 p.2.1 p.2.2) →
    MatchArms.Sim RV RL RF as₁ as₂ :=
  wf_toSim_all.2.2.2.1 h

/-- Bridge `SwitchCases.Wf → SwitchCases.Sim`. -/
theorem SwitchCases.Wf.toSim
    {RV : ∀ t, V₁ t → V₂ t → Prop} {RL : ∀ t, L₁ t → L₂ t → Prop}
    {RF : ∀ as r, F₁ as r → F₂ as r → Prop}
    {retTy scrutTy t : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂} {cs₁ : SwitchCases V₁ L₁ F₁ retTy scrutTy t}
    {cs₂ : SwitchCases V₂ L₂ F₂ retTy scrutTy t}
    (h : SwitchCases.Wf Gv Gl Gf cs₁ cs₂) :
    (∀ p ∈ Gv, RV p.1 p.2.1 p.2.2) →
    (∀ p ∈ Gl, RL p.1 p.2.1 p.2.2) →
    (∀ p ∈ Gf, RF p.1.1 p.1.2 p.2.1 p.2.2) →
    SwitchCases.Sim RV RL RF cs₁ cs₂ :=
  wf_toSim_all.2.2.2.2 h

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
          (hb xs₁ xs₂).toSim (trel_zip_all hxs)
            (fun _ hp => False.elim (List.not_mem_nil hp)) hGf)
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
          (hb xs₁ xs₂).toSim (trel_zip_all hxs)
            (fun _ hp => False.elim (List.not_mem_nil hp)) hGf)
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
    (trel_zip_all hxs) (fun _ hp => False.elim (List.not_mem_nil hp))
    (fun _ hp => False.elim (List.not_mem_nil hp))

/-- Every closed `ClosedModule.Wf` gives `Module.Sim` for arbitrary `(RV, RF)`. -/
theorem ClosedModule.Wf.toSim {exports : List FnSig} {M : ClosedModule exports} (hwf : M.Wf)
    (RV : ∀ t, V₁ t → V₂ t → Prop) (RF : ∀ ps rt, F₁ ps rt → F₂ ps rt → Prop) :
    Module.Sim (L₁ := L₁) (L₂ := L₂) RV RF (M V₁ L₁ F₁) (M V₂ L₂ F₂) :=
  (hwf V₁ V₂ L₁ L₂ F₁ F₂).toSim (fun _ hp => False.elim (List.not_mem_nil hp))

/-! ### Functorial Simulation Transfer (`Expr.Sim.mapFn_left`, `Expr.Sim.mapFn_both`) -/

section MapFnSim
variable {F₁' F₂' : List HareTy → HareTy → Type}

theorem sim_rec_bundle
    {RV : ∀ t, V₁ t → V₂ t → Prop} {RL : ∀ t, L₁ t → L₂ t → Prop}
    {RF : ∀ as r, F₁ as r → F₂ as r → Prop}
    {m1 : ∀ {retTy t : HareTy}, Expr V₁ L₁ F₁ retTy t → Expr V₂ L₂ F₂ retTy t → Prop}
    {m2 : ∀ {retTy : HareTy} {ts : List HareTy},
        ExprList V₁ L₁ F₁ retTy ts → ExprList V₂ L₂ F₂ retTy ts → Prop}
    {m3 : ∀ {retTy : HareTy} {fs : StructFields},
        ExprFields V₁ L₁ F₁ retTy fs → ExprFields V₂ L₂ F₂ retTy fs → Prop}
    {m4 : ∀ {retTy resTy : HareTy} {ts : List HareTy},
        MatchArms V₁ L₁ F₁ retTy resTy ts → MatchArms V₂ L₂ F₂ retTy resTy ts → Prop}
    {m5 : ∀ {retTy scrutTy t : HareTy},
        SwitchCases V₁ L₁ F₁ retTy scrutTy t → SwitchCases V₂ L₂ F₂ retTy scrutTy t → Prop}
    (c1 : ∀ {retTy t} {x₁ : V₁ t} {x₂ : V₂ t},
      RV t x₁ x₂ → m1 (retTy := retTy) (.var x₁) (.var x₂))
    (c2 : ∀ {retTy t} (v : Val t), m1 (retTy := retTy) (.const v) (.const v))
    (c3 : ∀ {retTy a b e₁ e₂} (op : UnOp a b),
      m1 (retTy := retTy) e₁ e₂ → m1 (.unop op e₁) (.unop op e₂))
    (c4 : ∀ {retTy a b c l₁ l₂ r₁ r₂} (op : BinOp a b c),
      m1 (retTy := retTy) l₁ l₂ → m1 (retTy := retTy) r₁ r₂ →
      m1 (.binop op l₁ r₁) (.binop op l₂ r₂))
    (c5 : ∀ {retTy a b e₁ e₂} (op : CastOp a b),
      m1 (retTy := retTy) e₁ e₂ → m1 (.cast op e₁) (.cast op e₂))
    (c6 : ∀ {retTy t ts e₁ e₂} (m : Member t ts),
      m1 (retTy := retTy) e₁ e₂ → m1 (.isType m e₁) (.isType m e₂))
    (c7 : ∀ {retTy t} {e₁ e₂ : Expr _ _ _ retTy (.nullablePtr t)},
      m1 e₁ e₂ → m1 (.isNull e₁) (.isNull e₂))
    (c8 : ∀ {retTy ts} {es₁ es₂},
      m2 (retTy := retTy) (ts := ts) es₁ es₂ → m1 (.mkTuple es₁) (.mkTuple es₂))
    (c9 : ∀ {retTy ts t e₁ e₂} (m : Member t ts),
      m1 (retTy := retTy) e₁ e₂ → m1 (.projTuple m e₁) (.projTuple m e₂))
    (c10 : ∀ {retTy fs es₁ es₂} (nm : String) (pk : Bool),
      m3 (retTy := retTy) (fs := fs) es₁ es₂ → m1 (.mkStruct nm pk es₁) (.mkStruct nm pk es₂))
    (c11 : ∀ {retTy nm pk fs fnm t} {e₁ e₂ : Expr _ _ _ retTy (.struct nm pk fs)}
      (m : Member (fnm, t) fs),
      m1 e₁ e₂ → m1 (.projStruct m e₁) (.projStruct m e₂))
    (c12 : ∀ {retTy t} {d₁ d₂ : Expr _ _ _ retTy (.nullablePtr t)} {l₁ l₂ c₁ c₂},
      m1 d₁ d₂ → m1 l₁ l₂ → m1 c₁ c₂ → m1 (.mkSlice d₁ l₁ c₁) (.mkSlice d₂ l₂ c₂))
    (c13 : ∀ {retTy t} {e₁ e₂ : Expr _ _ _ retTy (.slice t)},
      m1 e₁ e₂ → m1 (.sliceLen e₁) (.sliceLen e₂))
    (c14 : ∀ {retTy t} {e₁ e₂ : Expr _ _ _ retTy (.slice t)},
      m1 e₁ e₂ → m1 (.sliceCap e₁) (.sliceCap e₂))
    (c15 : ∀ {retTy t} {e₁ e₂ : Expr _ _ _ retTy (.slice t)},
      m1 e₁ e₂ → m1 (.sliceData e₁) (.sliceData e₂))
    (c16 : ∀ {retTy t} {p₁ p₂ : Expr _ _ _ retTy (.ptr t)},
      m1 p₁ p₂ → m1 (.deref p₁) (.deref p₂))
    (c17 : ∀ {retTy t} {p₁ p₂ : Expr _ _ _ retTy (.ptr t)} {v₁ v₂ : Expr _ _ _ retTy t},
      m1 p₁ p₂ → m1 v₁ v₂ → m1 (.store p₁ v₁) (.store p₂ v₂))
    (c18 : ∀ {retTy t} {s₁ s₂ : Expr _ _ _ retTy (.slice t)} {i₁ i₂},
      m1 s₁ s₂ → m1 i₁ i₂ → m1 (.sliceIndex s₁ i₁) (.sliceIndex s₂ i₂))
    (c19 : ∀ {retTy t} {s₁ s₂ : Expr _ _ _ retTy (.slice t)} {i₁ i₂} {v₁ v₂ : Expr _ _ _ retTy t},
      m1 s₁ s₂ → m1 i₁ i₂ → m1 v₁ v₂ → m1 (.sliceStore s₁ i₁ v₁) (.sliceStore s₂ i₂ v₂))
    (c20 : ∀ {retTy t} {s₁ s₂ : Expr _ _ _ retTy (.slice t)} {lo₁ lo₂ hi₁ hi₂},
      m1 s₁ s₂ → m1 lo₁ lo₂ → m1 hi₁ hi₂ → m1 (.subslice s₁ lo₁ hi₁) (.subslice s₂ lo₂ hi₂))
    (c21 : ∀ {retTy tx t} {e₁ : Expr _ _ _ retTy tx} {e₂ : Expr _ _ _ retTy tx}
      {k₁ : V₁ tx → Expr V₁ L₁ F₁ retTy t} {k₂ : V₂ tx → Expr V₂ L₂ F₂ retTy t},
      m1 e₁ e₂ → (∀ x₁ x₂, RV tx x₁ x₂ → m1 (k₁ x₁) (k₂ x₂)) → m1 (.let_ e₁ k₁) (.let_ e₂ k₂))
    (c22 : ∀ {retTy t} {c₁ c₂} {t₁ t₂ e₁ e₂ : Expr _ _ _ retTy t},
      m1 c₁ c₂ → m1 t₁ t₂ → m1 e₁ e₂ → m1 (.if_ c₁ t₁ e₁) (.if_ c₂ t₂ e₂))
    (c23 : ∀ {retTy scrutTy t} {s₁ s₂ : Expr _ _ _ retTy scrutTy}
      {cs₁ cs₂ : SwitchCases _ _ _ retTy scrutTy t},
      m1 s₁ s₂ → m5 cs₁ cs₂ → m1 (.switch_ s₁ cs₁) (.switch_ s₂ cs₂))
    (c24 : ∀ {retTy ts t} {s₁ s₂ : Expr _ _ _ retTy (.tagged ts)}
      {as₁ as₂ : MatchArms _ _ _ retTy t ts},
      m1 s₁ s₂ → m4 as₁ as₂ → m1 (.match_ s₁ as₁) (.match_ s₂ as₂))
    (c25 : ∀ {retTy u t} {s₁ s₂ : Expr _ _ _ retTy (.nullablePtr u)}
      {n₁ n₂ : Expr _ _ _ retTy t}
      {p₁ : V₁ (.ptr u) → Expr V₁ L₁ F₁ retTy t} {p₂ : V₂ (.ptr u) → Expr V₂ L₂ F₂ retTy t},
      m1 s₁ s₂ → m1 n₁ n₂ → (∀ x₁ x₂, RV (.ptr u) x₁ x₂ → m1 (p₁ x₁) (p₂ x₂)) →
      m1 (.matchNull s₁ n₁ p₁) (.matchNull s₂ n₂ p₂))
    (c26 : ∀ {retTy t} {b₁ : L₁ t → Expr V₁ L₁ F₁ retTy t} {b₂ : L₂ t → Expr V₂ L₂ F₂ retTy t},
      (∀ l₁ l₂, RL t l₁ l₂ → m1 (b₁ l₁) (b₂ l₂)) → m1 (.block b₁) (.block b₂))
    (c27 : ∀ {retTy st t} {i₁ i₂ : Expr _ _ _ retTy st}
      {b₁ : L₁ st → L₁ t → V₁ st → Expr V₁ L₁ F₁ retTy st}
      {b₂ : L₂ st → L₂ t → V₂ st → Expr V₂ L₂ F₂ retTy st},
      m1 i₁ i₂ →
      (∀ c₁ c₂ k₁ k₂ s₁ s₂, RL st c₁ c₂ → RL t k₁ k₂ → RV st s₁ s₂ →
        m1 (b₁ c₁ k₁ s₁) (b₂ c₂ k₂ s₂)) →
      m1 (.loop i₁ b₁) (.loop i₂ b₂))
    (c28 : ∀ {retTy u t} {l₁ : L₁ u} {l₂ : L₂ u} {e₁ e₂ : Expr _ _ _ retTy u},
      RL u l₁ l₂ → m1 e₁ e₂ → m1 (t := t) (.jump l₁ e₁) (.jump l₂ e₂))
    (c29 : ∀ {retTy t} {e₁ e₂ : Expr _ _ _ retTy retTy},
      m1 e₁ e₂ → m1 (t := t) (.ret e₁) (.ret e₂))
    (c30 : ∀ {retTy t} (r : AbortReason), m1 (retTy := retTy) (t := t) (.abort r) (.abort r))
    (c31 : ∀ {retTy t} {e₁ e₂ : Expr _ _ _ retTy .never},
      m1 e₁ e₂ → m1 (t := t) (.absurd e₁) (.absurd e₂))
    (c32 : ∀ {retTy t} {c₁ c₂} {b₁ b₂ : Expr _ _ _ retTy t},
      m1 c₁ c₂ → m1 b₁ b₂ → m1 (.defer_ c₁ b₁) (.defer_ c₂ b₂))
    (c33 : ∀ {retTy as r} {f₁ : F₁ as r} {f₂ : F₂ as r} {es₁ es₂ : ExprList _ _ _ retTy as},
      RF as r f₁ f₂ → m2 es₁ es₂ → m1 (.call f₁ es₁) (.call f₂ es₂))
    (c34 : ∀ {retTy}, m2 (retTy := retTy) .nil .nil)
    (c35 : ∀ {retTy t ts} {h₁ h₂ : Expr _ _ _ retTy t} {t₁ t₂ : ExprList _ _ _ retTy ts},
      m1 h₁ h₂ → m2 t₁ t₂ → m2 (.cons h₁ t₁) (.cons h₂ t₂))
    (c36 : ∀ {retTy}, m3 (retTy := retTy) .nil .nil)
    (c37 : ∀ {retTy : HareTy} {nm : String} {t : HareTy} {fs : StructFields}
      {h₁ h₂ : Expr _ _ _ retTy t} {t₁ t₂ : ExprFields _ _ _ retTy fs},
      m1 h₁ h₂ → m3 t₁ t₂ → m3 (.cons (nm := nm) h₁ t₁) (.cons (nm := nm) h₂ t₂))
    (c38 : ∀ {retTy resTy}, m4 (retTy := retTy) (resTy := resTy) .nil .nil)
    (c39 : ∀ {retTy resTy t ts}
      {a₁ : V₁ t → Expr V₁ L₁ F₁ retTy resTy} {a₂ : V₂ t → Expr V₂ L₂ F₂ retTy resTy}
      {r₁ r₂ : MatchArms _ _ _ retTy resTy ts},
      (∀ x₁ x₂, RV t x₁ x₂ → m1 (a₁ x₁) (a₂ x₂)) → m4 r₁ r₂ → m4 (.cons a₁ r₁) (.cons a₂ r₂))
    (c40 : ∀ {retTy scrutTy t} {b₁ b₂ : Expr _ _ _ retTy t},
      m1 b₁ b₂ → m5 (scrutTy := scrutTy) (.default b₁) (.default b₂))
    (c41 : ∀ {retTy scrutTy t} {b₁ b₂ : Expr _ _ _ retTy t}
      {r₁ r₂ : SwitchCases _ _ _ retTy scrutTy t} (pat : Val scrutTy),
      m1 b₁ b₂ → m5 r₁ r₂ → m5 (.case pat b₁ r₁) (.case pat b₂ r₂)) :
    (∀ {retTy t} {e₁ : Expr V₁ L₁ F₁ retTy t} {e₂ : Expr V₂ L₂ F₂ retTy t},
        Expr.Sim RV RL RF e₁ e₂ → m1 e₁ e₂) ∧
    (∀ {retTy ts} {es₁ : ExprList V₁ L₁ F₁ retTy ts} {es₂ : ExprList V₂ L₂ F₂ retTy ts},
        ExprList.Sim RV RL RF es₁ es₂ → m2 es₁ es₂) ∧
    (∀ {retTy fs} {es₁ : ExprFields V₁ L₁ F₁ retTy fs} {es₂ : ExprFields V₂ L₂ F₂ retTy fs},
        ExprFields.Sim RV RL RF es₁ es₂ → m3 es₁ es₂) ∧
    (∀ {retTy resTy ts} {as₁ : MatchArms V₁ L₁ F₁ retTy resTy ts}
        {as₂ : MatchArms V₂ L₂ F₂ retTy resTy ts},
        MatchArms.Sim RV RL RF as₁ as₂ → m4 as₁ as₂) ∧
    (∀ {retTy scrutTy t} {cs₁ : SwitchCases V₁ L₁ F₁ retTy scrutTy t}
        {cs₂ : SwitchCases V₂ L₂ F₂ retTy scrutTy t},
        SwitchCases.Sim RV RL RF cs₁ cs₂ → m5 cs₁ cs₂) := by
  let m1' := fun {retTy t : HareTy} (e₁ : Expr V₁ L₁ F₁ retTy t) (e₂ : Expr V₂ L₂ F₂ retTy t)
    (_ : Expr.Sim RV RL RF e₁ e₂) => m1 e₁ e₂
  let m2' := fun {retTy : HareTy} {ts : List HareTy} (es₁ : ExprList V₁ L₁ F₁ retTy ts)
    (es₂ : ExprList V₂ L₂ F₂ retTy ts) (_ : ExprList.Sim RV RL RF es₁ es₂) => m2 es₁ es₂
  let m3' := fun {retTy : HareTy} {fs : StructFields} (es₁ : ExprFields V₁ L₁ F₁ retTy fs)
    (es₂ : ExprFields V₂ L₂ F₂ retTy fs) (_ : ExprFields.Sim RV RL RF es₁ es₂) => m3 es₁ es₂
  let m4' := fun {retTy resTy : HareTy} {ts : List HareTy}
    (as₁ : MatchArms V₁ L₁ F₁ retTy resTy ts) (as₂ : MatchArms V₂ L₂ F₂ retTy resTy ts)
    (_ : MatchArms.Sim RV RL RF as₁ as₂) => m4 as₁ as₂
  let m5' := fun {retTy scrutTy t : HareTy} (cs₁ : SwitchCases V₁ L₁ F₁ retTy scrutTy t)
    (cs₂ : SwitchCases V₂ L₂ F₂ retTy scrutTy t) (_ : SwitchCases.Sim RV RL RF cs₁ cs₂) =>
    m5 cs₁ cs₂
  let r3 := fun {retTy a b} op {e₁ e₂} (_ : Expr.Sim RV RL RF e₁ e₂) ih =>
    @c3 retTy a b e₁ e₂ op ih
  let r4 := fun {retTy a b c} op {l₁ l₂ r₁ r₂}
    (_ : Expr.Sim RV RL RF l₁ l₂) (_ : Expr.Sim RV RL RF r₁ r₂) ih1 ih2 =>
    @c4 retTy a b c l₁ l₂ r₁ r₂ op ih1 ih2
  let r5 := fun {retTy a b} op {e₁ e₂} (_ : Expr.Sim RV RL RF e₁ e₂) ih =>
    @c5 retTy a b e₁ e₂ op ih
  let r6 := fun {retTy t ts} m {e₁ e₂} (_ : Expr.Sim RV RL RF e₁ e₂) ih =>
    @c6 retTy t ts e₁ e₂ m ih
  let r7 := fun {retTy t} {e₁ e₂} (_ : Expr.Sim RV RL RF e₁ e₂) ih =>
    @c7 retTy t e₁ e₂ ih
  let r8 := fun {retTy ts} {es₁ es₂} (_ : ExprList.Sim RV RL RF es₁ es₂) ih =>
    @c8 retTy ts es₁ es₂ ih
  let r9 := fun {retTy ts t} m {e₁ e₂} (_ : Expr.Sim RV RL RF e₁ e₂) ih =>
    @c9 retTy ts t e₁ e₂ m ih
  let r10 := fun {retTy} nm pk {fs es₁ es₂} (_ : ExprFields.Sim RV RL RF es₁ es₂) ih =>
    @c10 retTy fs es₁ es₂ nm pk ih
  let r11 := fun {retTy nm pk fs fnm t} m {e₁ e₂} (_ : Expr.Sim RV RL RF e₁ e₂) ih =>
    @c11 retTy nm pk fs fnm t e₁ e₂ m ih
  let r12 := fun {retTy t} {d₁ d₂ l₁ l₂ c₁ c₂}
    (_ : Expr.Sim RV RL RF d₁ d₂) (_ : Expr.Sim RV RL RF l₁ l₂) (_ : Expr.Sim RV RL RF c₁ c₂)
    ih1 ih2 ih3 => @c12 retTy t d₁ d₂ l₁ l₂ c₁ c₂ ih1 ih2 ih3
  let r13 := fun {retTy t} {e₁ e₂} (_ : Expr.Sim RV RL RF e₁ e₂) ih =>
    @c13 retTy t e₁ e₂ ih
  let r14 := fun {retTy t} {e₁ e₂} (_ : Expr.Sim RV RL RF e₁ e₂) ih =>
    @c14 retTy t e₁ e₂ ih
  let r15 := fun {retTy t} {e₁ e₂} (_ : Expr.Sim RV RL RF e₁ e₂) ih =>
    @c15 retTy t e₁ e₂ ih
  let r16 := fun {retTy t} {p₁ p₂} (_ : Expr.Sim RV RL RF p₁ p₂) ih =>
    @c16 retTy t p₁ p₂ ih
  let r17 := fun {retTy t} {p₁ p₂ v₁ v₂}
    (_ : Expr.Sim RV RL RF p₁ p₂) (_ : Expr.Sim RV RL RF v₁ v₂) ih1 ih2 =>
    @c17 retTy t p₁ p₂ v₁ v₂ ih1 ih2
  let r18 := fun {retTy t} {s₁ s₂ i₁ i₂}
    (_ : Expr.Sim RV RL RF s₁ s₂) (_ : Expr.Sim RV RL RF i₁ i₂) ih1 ih2 =>
    @c18 retTy t s₁ s₂ i₁ i₂ ih1 ih2
  let r19 := fun {retTy t} {s₁ s₂ i₁ i₂ v₁ v₂}
    (_ : Expr.Sim RV RL RF s₁ s₂) (_ : Expr.Sim RV RL RF i₁ i₂) (_ : Expr.Sim RV RL RF v₁ v₂)
    ih1 ih2 ih3 => @c19 retTy t s₁ s₂ i₁ i₂ v₁ v₂ ih1 ih2 ih3
  let r20 := fun {retTy t} {s₁ s₂ lo₁ lo₂ hi₁ hi₂}
    (_ : Expr.Sim RV RL RF s₁ s₂) (_ : Expr.Sim RV RL RF lo₁ lo₂) (_ : Expr.Sim RV RL RF hi₁ hi₂)
    ih1 ih2 ih3 => @c20 retTy t s₁ s₂ lo₁ lo₂ hi₁ hi₂ ih1 ih2 ih3
  let r21 := fun {retTy tx t} {e₁ e₂ k₁ k₂} (_ : Expr.Sim RV RL RF e₁ e₂)
    (_ : ∀ x₁ x₂, RV tx x₁ x₂ → Expr.Sim RV RL RF (k₁ x₁) (k₂ x₂)) ih1 ih2 =>
    @c21 retTy tx t e₁ e₂ k₁ k₂ ih1 ih2
  let r22 := fun {retTy t} {c₁ c₂ t₁ t₂ e₁ e₂}
    (_ : Expr.Sim RV RL RF c₁ c₂) (_ : Expr.Sim RV RL RF t₁ t₂) (_ : Expr.Sim RV RL RF e₁ e₂)
    ih1 ih2 ih3 => @c22 retTy t c₁ c₂ t₁ t₂ e₁ e₂ ih1 ih2 ih3
  let r23 := fun {retTy scrutTy t} {s₁ s₂ cs₁ cs₂}
    (_ : Expr.Sim RV RL RF s₁ s₂) (_ : SwitchCases.Sim RV RL RF cs₁ cs₂) ih1 ih2 =>
    @c23 retTy scrutTy t s₁ s₂ cs₁ cs₂ ih1 ih2
  let r24 := fun {retTy ts t} {s₁ s₂ as₁ as₂}
    (_ : Expr.Sim RV RL RF s₁ s₂) (_ : MatchArms.Sim RV RL RF as₁ as₂) ih1 ih2 =>
    @c24 retTy ts t s₁ s₂ as₁ as₂ ih1 ih2
  let r25 := fun {retTy u t} {s₁ s₂ n₁ n₂ p₁ p₂}
    (_ : Expr.Sim RV RL RF s₁ s₂) (_ : Expr.Sim RV RL RF n₁ n₂)
    (_ : ∀ x₁ x₂, RV (.ptr u) x₁ x₂ → Expr.Sim RV RL RF (p₁ x₁) (p₂ x₂)) ih1 ih2 ih3 =>
    @c25 retTy u t s₁ s₂ n₁ n₂ p₁ p₂ ih1 ih2 ih3
  let r26 := fun {retTy t} {b₁ b₂}
    (_ : ∀ l₁ l₂, RL t l₁ l₂ → Expr.Sim RV RL RF (b₁ l₁) (b₂ l₂)) ih =>
    @c26 retTy t b₁ b₂ ih
  let r27 := fun {retTy st t} {i₁ i₂ b₁ b₂} (_ : Expr.Sim RV RL RF i₁ i₂)
    (_ : ∀ c₁ c₂ k₁ k₂ s₁ s₂, RL st c₁ c₂ → RL t k₁ k₂ → RV st s₁ s₂ →
      Expr.Sim RV RL RF (b₁ c₁ k₁ s₁) (b₂ c₂ k₂ s₂)) ih1 ih2 =>
    @c27 retTy st t i₁ i₂ b₁ b₂ ih1 ih2
  let r28 := fun {retTy u t} {l₁ l₂ e₁ e₂} hl (_ : Expr.Sim RV RL RF e₁ e₂) ih =>
    @c28 retTy u t l₁ l₂ e₁ e₂ hl ih
  let r29 := fun {retTy t} {e₁ e₂} (_ : Expr.Sim RV RL RF e₁ e₂) ih =>
    @c29 retTy t e₁ e₂ ih
  let r31 := fun {retTy t} {e₁ e₂} (_ : Expr.Sim RV RL RF e₁ e₂) ih =>
    @c31 retTy t e₁ e₂ ih
  let r32 := fun {retTy t} {c₁ c₂ b₁ b₂}
    (_ : Expr.Sim RV RL RF c₁ c₂) (_ : Expr.Sim RV RL RF b₁ b₂) ih1 ih2 =>
    @c32 retTy t c₁ c₂ b₁ b₂ ih1 ih2
  let r33 := fun {retTy as r} {f₁ f₂ es₁ es₂} hf (_ : ExprList.Sim RV RL RF es₁ es₂) ih =>
    @c33 retTy as r f₁ f₂ es₁ es₂ hf ih
  let r35 := fun {retTy t ts} {h₁ h₂ t₁ t₂}
    (_ : Expr.Sim RV RL RF h₁ h₂) (_ : ExprList.Sim RV RL RF t₁ t₂) ih1 ih2 =>
    @c35 retTy t ts h₁ h₂ t₁ t₂ ih1 ih2
  let r37 := fun {retTy nm t fs} {h₁ h₂ t₁ t₂}
    (_ : Expr.Sim RV RL RF h₁ h₂) (_ : ExprFields.Sim RV RL RF t₁ t₂) ih1 ih2 =>
    @c37 retTy nm t fs h₁ h₂ t₁ t₂ ih1 ih2
  let r39 := fun {retTy resTy t ts} {a₁ a₂ r₁ r₂}
    (_ : ∀ x₁ x₂, RV t x₁ x₂ → Expr.Sim RV RL RF (a₁ x₁) (a₂ x₂))
    (_ : MatchArms.Sim RV RL RF r₁ r₂) ih1 ih2 =>
    @c39 retTy resTy t ts a₁ a₂ r₁ r₂ ih1 ih2
  let r40 := fun {retTy scrutTy t} {b₁ b₂} (_ : Expr.Sim RV RL RF b₁ b₂) ih =>
    @c40 retTy scrutTy t b₁ b₂ ih
  let r41 := fun {retTy scrutTy t} pat {b₁ b₂ r₁ r₂}
    (_ : Expr.Sim RV RL RF b₁ b₂) (_ : SwitchCases.Sim RV RL RF r₁ r₂) ih1 ih2 =>
    @c41 retTy scrutTy t b₁ b₂ r₁ r₂ pat ih1 ih2
  exact
    ⟨fun h => @Expr.Sim.rec V₁ V₂ L₁ L₂ F₁ F₂ RV RL RF m1' m2' m3' m4' m5'
        c1 c2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20
        r21 r22 r23 r24 r25 r26 r27 r28 r29 c30 r31 r32 r33 c34 r35 c36 r37 c38 r39 r40 r41
        _ _ _ _ h,
     fun h => @ExprList.Sim.rec V₁ V₂ L₁ L₂ F₁ F₂ RV RL RF m1' m2' m3' m4' m5'
        c1 c2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20
        r21 r22 r23 r24 r25 r26 r27 r28 r29 c30 r31 r32 r33 c34 r35 c36 r37 c38 r39 r40 r41
        _ _ _ _ h,
     fun h => @ExprFields.Sim.rec V₁ V₂ L₁ L₂ F₁ F₂ RV RL RF m1' m2' m3' m4' m5'
        c1 c2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20
        r21 r22 r23 r24 r25 r26 r27 r28 r29 c30 r31 r32 r33 c34 r35 c36 r37 c38 r39 r40 r41
        _ _ _ _ h,
     fun h => @MatchArms.Sim.rec V₁ V₂ L₁ L₂ F₁ F₂ RV RL RF m1' m2' m3' m4' m5'
        c1 c2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20
        r21 r22 r23 r24 r25 r26 r27 r28 r29 c30 r31 r32 r33 c34 r35 c36 r37 c38 r39 r40 r41
        _ _ _ _ _ h,
     fun h => @SwitchCases.Sim.rec V₁ V₂ L₁ L₂ F₁ F₂ RV RL RF m1' m2' m3' m4' m5'
        c1 c2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20
        r21 r22 r23 r24 r25 r26 r27 r28 r29 c30 r31 r32 r33 c34 r35 c36 r37 c38 r39 r40 r41
        _ _ _ _ _ h⟩

private theorem sim_mapFn_left_all
    {RV : ∀ t, V₁ t → V₂ t → Prop} {RL : ∀ t, L₁ t → L₂ t → Prop}
    {RF : ∀ as r, F₁ as r → F₂ as r → Prop}
    {RF' : ∀ as r, F₁' as r → F₂ as r → Prop}
    (φ : ∀ as r, F₁ as r → F₁' as r)
    (hφ : ∀ as r f₁ f₂, RF as r f₁ f₂ → RF' as r (φ as r f₁) f₂) :
    (∀ {retTy t : HareTy} {e₁ : Expr V₁ L₁ F₁ retTy t} {e₂ : Expr V₂ L₂ F₂ retTy t},
      Expr.Sim RV RL RF e₁ e₂ → Expr.Sim RV RL RF' (e₁.mapFn φ) e₂) ∧
    (∀ {retTy : HareTy} {ts : List HareTy}
        {es₁ : ExprList V₁ L₁ F₁ retTy ts} {es₂ : ExprList V₂ L₂ F₂ retTy ts},
      ExprList.Sim RV RL RF es₁ es₂ → ExprList.Sim RV RL RF' (es₁.mapFn φ) es₂) ∧
    (∀ {retTy : HareTy} {fs : StructFields}
        {es₁ : ExprFields V₁ L₁ F₁ retTy fs} {es₂ : ExprFields V₂ L₂ F₂ retTy fs},
      ExprFields.Sim RV RL RF es₁ es₂ → ExprFields.Sim RV RL RF' (es₁.mapFn φ) es₂) ∧
    (∀ {retTy resTy : HareTy} {ts : List HareTy}
        {as₁ : MatchArms V₁ L₁ F₁ retTy resTy ts} {as₂ : MatchArms V₂ L₂ F₂ retTy resTy ts},
      MatchArms.Sim RV RL RF as₁ as₂ → MatchArms.Sim RV RL RF' (as₁.mapFn φ) as₂) ∧
    (∀ {retTy scrutTy t : HareTy}
        {cs₁ : SwitchCases V₁ L₁ F₁ retTy scrutTy t}
        {cs₂ : SwitchCases V₂ L₂ F₂ retTy scrutTy t},
      SwitchCases.Sim RV RL RF cs₁ cs₂ → SwitchCases.Sim RV RL RF' (cs₁.mapFn φ) cs₂) :=
  sim_rec_bundle
    (m1 := fun e₁ e₂ => Expr.Sim RV RL RF' (e₁.mapFn φ) e₂)
    (m2 := fun es₁ es₂ => ExprList.Sim RV RL RF' (es₁.mapFn φ) es₂)
    (m3 := fun es₁ es₂ => ExprFields.Sim RV RL RF' (es₁.mapFn φ) es₂)
    (m4 := fun as₁ as₂ => MatchArms.Sim RV RL RF' (as₁.mapFn φ) as₂)
    (m5 := fun cs₁ cs₂ => SwitchCases.Sim RV RL RF' (cs₁.mapFn φ) cs₂)
    (fun h => .var h) (fun v => .const v) (fun op ih => .unop op ih)
    (fun op ih1 ih2 => .binop op ih1 ih2) (fun op ih => .cast op ih)
    (fun m ih => .isType m ih) (fun ih => .isNull ih) (fun ih => .mkTuple ih)
    (fun m ih => .projTuple m ih) (fun nm pk ih => .mkStruct nm pk ih)
    (fun m ih => .projStruct m ih) (fun ihd ihl ihc => .mkSlice ihd ihl ihc)
    (fun ih => .sliceLen ih) (fun ih => .sliceCap ih) (fun ih => .sliceData ih)
    (fun ih => .deref ih) (fun ihp ihv => .store ihp ihv)
    (fun ihs ihi => .sliceIndex ihs ihi) (fun ihs ihi ihv => .sliceStore ihs ihi ihv)
    (fun ihs ihlo ihhi => .subslice ihs ihlo ihhi) (fun ihe ihk => .let_ ihe ihk)
    (fun ihc iht ihe => .if_ ihc iht ihe) (fun ihs ihcs => .switch_ ihs ihcs)
    (fun ihs ihas => .match_ ihs ihas) (fun ihs ihn ihp => .matchNull ihs ihn ihp)
    (fun ihb => .block ihb) (fun ihi ihb => .loop ihi ihb)
    (fun hl ihe => .jump hl ihe) (fun ihe => .ret ihe) (fun r => .abort r)
    (fun ihe => .absurd ihe) (fun ihc ihb => .defer_ ihc ihb)
    (fun hf ihes => .call (hφ _ _ _ _ hf) ihes)
    .nil (fun ihh iht => .cons ihh iht)
    .nil (fun ihh iht => .cons ihh iht)
    .nil (fun iha ihr => .cons iha ihr)
    (fun ihb => .default ihb) (fun pat ihb ihr => .case pat ihb ihr)

private theorem sim_mapFn_both_all
    {RV : ∀ t, V₁ t → V₂ t → Prop} {RL : ∀ t, L₁ t → L₂ t → Prop}
    {RF : ∀ as r, F₁ as r → F₂ as r → Prop}
    {RF' : ∀ as r, F₁' as r → F₂' as r → Prop}
    (φ₁ : ∀ as r, F₁ as r → F₁' as r)
    (φ₂ : ∀ as r, F₂ as r → F₂' as r)
    (hφ : ∀ as r f₁ f₂, RF as r f₁ f₂ → RF' as r (φ₁ as r f₁) (φ₂ as r f₂)) :
    (∀ {retTy t : HareTy} {e₁ : Expr V₁ L₁ F₁ retTy t} {e₂ : Expr V₂ L₂ F₂ retTy t},
      Expr.Sim RV RL RF e₁ e₂ → Expr.Sim RV RL RF' (e₁.mapFn φ₁) (e₂.mapFn φ₂)) ∧
    (∀ {retTy : HareTy} {ts : List HareTy}
        {es₁ : ExprList V₁ L₁ F₁ retTy ts} {es₂ : ExprList V₂ L₂ F₂ retTy ts},
      ExprList.Sim RV RL RF es₁ es₂ → ExprList.Sim RV RL RF' (es₁.mapFn φ₁) (es₂.mapFn φ₂)) ∧
    (∀ {retTy : HareTy} {fs : StructFields}
        {es₁ : ExprFields V₁ L₁ F₁ retTy fs} {es₂ : ExprFields V₂ L₂ F₂ retTy fs},
      ExprFields.Sim RV RL RF es₁ es₂ → ExprFields.Sim RV RL RF' (es₁.mapFn φ₁) (es₂.mapFn φ₂)) ∧
    (∀ {retTy resTy : HareTy} {ts : List HareTy}
        {as₁ : MatchArms V₁ L₁ F₁ retTy resTy ts} {as₂ : MatchArms V₂ L₂ F₂ retTy resTy ts},
      MatchArms.Sim RV RL RF as₁ as₂ → MatchArms.Sim RV RL RF' (as₁.mapFn φ₁) (as₂.mapFn φ₂)) ∧
    (∀ {retTy scrutTy t : HareTy}
        {cs₁ : SwitchCases V₁ L₁ F₁ retTy scrutTy t}
        {cs₂ : SwitchCases V₂ L₂ F₂ retTy scrutTy t},
      SwitchCases.Sim RV RL RF cs₁ cs₂ →
      SwitchCases.Sim RV RL RF' (cs₁.mapFn φ₁) (cs₂.mapFn φ₂)) :=
  sim_rec_bundle
    (m1 := fun e₁ e₂ => Expr.Sim RV RL RF' (e₁.mapFn φ₁) (e₂.mapFn φ₂))
    (m2 := fun es₁ es₂ => ExprList.Sim RV RL RF' (es₁.mapFn φ₁) (es₂.mapFn φ₂))
    (m3 := fun es₁ es₂ => ExprFields.Sim RV RL RF' (es₁.mapFn φ₁) (es₂.mapFn φ₂))
    (m4 := fun as₁ as₂ => MatchArms.Sim RV RL RF' (as₁.mapFn φ₁) (as₂.mapFn φ₂))
    (m5 := fun cs₁ cs₂ => SwitchCases.Sim RV RL RF' (cs₁.mapFn φ₁) (cs₂.mapFn φ₂))
    (fun h => .var h) (fun v => .const v) (fun op ih => .unop op ih)
    (fun op ih1 ih2 => .binop op ih1 ih2) (fun op ih => .cast op ih)
    (fun m ih => .isType m ih) (fun ih => .isNull ih) (fun ih => .mkTuple ih)
    (fun m ih => .projTuple m ih) (fun nm pk ih => .mkStruct nm pk ih)
    (fun m ih => .projStruct m ih) (fun ihd ihl ihc => .mkSlice ihd ihl ihc)
    (fun ih => .sliceLen ih) (fun ih => .sliceCap ih) (fun ih => .sliceData ih)
    (fun ih => .deref ih) (fun ihp ihv => .store ihp ihv)
    (fun ihs ihi => .sliceIndex ihs ihi) (fun ihs ihi ihv => .sliceStore ihs ihi ihv)
    (fun ihs ihlo ihhi => .subslice ihs ihlo ihhi) (fun ihe ihk => .let_ ihe ihk)
    (fun ihc iht ihe => .if_ ihc iht ihe) (fun ihs ihcs => .switch_ ihs ihcs)
    (fun ihs ihas => .match_ ihs ihas) (fun ihs ihn ihp => .matchNull ihs ihn ihp)
    (fun ihb => .block ihb) (fun ihi ihb => .loop ihi ihb)
    (fun hl ihe => .jump hl ihe) (fun ihe => .ret ihe) (fun r => .abort r)
    (fun ihe => .absurd ihe) (fun ihc ihb => .defer_ ihc ihb)
    (fun hf ihes => .call (hφ _ _ _ _ hf) ihes)
    .nil (fun ihh iht => .cons ihh iht)
    .nil (fun ihh iht => .cons ihh iht)
    .nil (fun iha ihr => .cons iha ihr)
    (fun ihb => .default ihb) (fun pat ihb ihr => .case pat ihb ihr)

/-- Transfer `Expr.Sim` across `Expr.mapFn φ` on the left operand. -/
theorem Expr.Sim.mapFn_left
    {RV : ∀ t, V₁ t → V₂ t → Prop} {RL : ∀ t, L₁ t → L₂ t → Prop}
    {RF : ∀ as r, F₁ as r → F₂ as r → Prop}
    {RF' : ∀ as r, F₁' as r → F₂ as r → Prop}
    (φ : ∀ as r, F₁ as r → F₁' as r)
    (hφ : ∀ as r f₁ f₂, RF as r f₁ f₂ → RF' as r (φ as r f₁) f₂)
    {retTy t : HareTy} {e₁ : Expr V₁ L₁ F₁ retTy t} {e₂ : Expr V₂ L₂ F₂ retTy t}
    (h : Expr.Sim RV RL RF e₁ e₂) :
    Expr.Sim RV RL RF' (e₁.mapFn φ) e₂ :=
  (sim_mapFn_left_all φ hφ).1 h

theorem ExprList.Sim.mapFn_left
    {RV : ∀ t, V₁ t → V₂ t → Prop} {RL : ∀ t, L₁ t → L₂ t → Prop}
    {RF : ∀ as r, F₁ as r → F₂ as r → Prop}
    {RF' : ∀ as r, F₁' as r → F₂ as r → Prop}
    (φ : ∀ as r, F₁ as r → F₁' as r)
    (hφ : ∀ as r f₁ f₂, RF as r f₁ f₂ → RF' as r (φ as r f₁) f₂)
    {retTy : HareTy} {ts : List HareTy}
    {es₁ : ExprList V₁ L₁ F₁ retTy ts} {es₂ : ExprList V₂ L₂ F₂ retTy ts}
    (h : ExprList.Sim RV RL RF es₁ es₂) :
    ExprList.Sim RV RL RF' (es₁.mapFn φ) es₂ :=
  (sim_mapFn_left_all φ hφ).2.1 h

theorem ExprFields.Sim.mapFn_left
    {RV : ∀ t, V₁ t → V₂ t → Prop} {RL : ∀ t, L₁ t → L₂ t → Prop}
    {RF : ∀ as r, F₁ as r → F₂ as r → Prop}
    {RF' : ∀ as r, F₁' as r → F₂ as r → Prop}
    (φ : ∀ as r, F₁ as r → F₁' as r)
    (hφ : ∀ as r f₁ f₂, RF as r f₁ f₂ → RF' as r (φ as r f₁) f₂)
    {retTy : HareTy} {fs : StructFields}
    {es₁ : ExprFields V₁ L₁ F₁ retTy fs} {es₂ : ExprFields V₂ L₂ F₂ retTy fs}
    (h : ExprFields.Sim RV RL RF es₁ es₂) :
    ExprFields.Sim RV RL RF' (es₁.mapFn φ) es₂ :=
  (sim_mapFn_left_all φ hφ).2.2.1 h

theorem MatchArms.Sim.mapFn_left
    {RV : ∀ t, V₁ t → V₂ t → Prop} {RL : ∀ t, L₁ t → L₂ t → Prop}
    {RF : ∀ as r, F₁ as r → F₂ as r → Prop}
    {RF' : ∀ as r, F₁' as r → F₂ as r → Prop}
    (φ : ∀ as r, F₁ as r → F₁' as r)
    (hφ : ∀ as r f₁ f₂, RF as r f₁ f₂ → RF' as r (φ as r f₁) f₂)
    {retTy resTy : HareTy} {ts : List HareTy}
    {as₁ : MatchArms V₁ L₁ F₁ retTy resTy ts} {as₂ : MatchArms V₂ L₂ F₂ retTy resTy ts}
    (h : MatchArms.Sim RV RL RF as₁ as₂) :
    MatchArms.Sim RV RL RF' (as₁.mapFn φ) as₂ :=
  (sim_mapFn_left_all φ hφ).2.2.2.1 h

theorem SwitchCases.Sim.mapFn_left
    {RV : ∀ t, V₁ t → V₂ t → Prop} {RL : ∀ t, L₁ t → L₂ t → Prop}
    {RF : ∀ as r, F₁ as r → F₂ as r → Prop}
    {RF' : ∀ as r, F₁' as r → F₂ as r → Prop}
    (φ : ∀ as r, F₁ as r → F₁' as r)
    (hφ : ∀ as r f₁ f₂, RF as r f₁ f₂ → RF' as r (φ as r f₁) f₂)
    {retTy scrutTy t : HareTy}
    {cs₁ : SwitchCases V₁ L₁ F₁ retTy scrutTy t}
    {cs₂ : SwitchCases V₂ L₂ F₂ retTy scrutTy t}
    (h : SwitchCases.Sim RV RL RF cs₁ cs₂) :
    SwitchCases.Sim RV RL RF' (cs₁.mapFn φ) cs₂ :=
  (sim_mapFn_left_all φ hφ).2.2.2.2 h

/-- Transfer `Expr.Sim` across `Expr.mapFn` on both operands. -/
theorem Expr.Sim.mapFn_both
    {RV : ∀ t, V₁ t → V₂ t → Prop} {RL : ∀ t, L₁ t → L₂ t → Prop}
    {RF : ∀ as r, F₁ as r → F₂ as r → Prop}
    {RF' : ∀ as r, F₁' as r → F₂' as r → Prop}
    (φ₁ : ∀ as r, F₁ as r → F₁' as r)
    (φ₂ : ∀ as r, F₂ as r → F₂' as r)
    (hφ : ∀ as r f₁ f₂, RF as r f₁ f₂ → RF' as r (φ₁ as r f₁) (φ₂ as r f₂))
    {retTy t : HareTy} {e₁ : Expr V₁ L₁ F₁ retTy t} {e₂ : Expr V₂ L₂ F₂ retTy t}
    (h : Expr.Sim RV RL RF e₁ e₂) :
    Expr.Sim RV RL RF' (e₁.mapFn φ₁) (e₂.mapFn φ₂) :=
  (sim_mapFn_both_all φ₁ φ₂ hφ).1 h

theorem ExprList.Sim.mapFn_both
    {RV : ∀ t, V₁ t → V₂ t → Prop} {RL : ∀ t, L₁ t → L₂ t → Prop}
    {RF : ∀ as r, F₁ as r → F₂ as r → Prop}
    {RF' : ∀ as r, F₁' as r → F₂' as r → Prop}
    (φ₁ : ∀ as r, F₁ as r → F₁' as r)
    (φ₂ : ∀ as r, F₂ as r → F₂' as r)
    (hφ : ∀ as r f₁ f₂, RF as r f₁ f₂ → RF' as r (φ₁ as r f₁) (φ₂ as r f₂))
    {retTy : HareTy} {ts : List HareTy}
    {es₁ : ExprList V₁ L₁ F₁ retTy ts} {es₂ : ExprList V₂ L₂ F₂ retTy ts}
    (h : ExprList.Sim RV RL RF es₁ es₂) :
    ExprList.Sim RV RL RF' (es₁.mapFn φ₁) (es₂.mapFn φ₂) :=
  (sim_mapFn_both_all φ₁ φ₂ hφ).2.1 h

theorem ExprFields.Sim.mapFn_both
    {RV : ∀ t, V₁ t → V₂ t → Prop} {RL : ∀ t, L₁ t → L₂ t → Prop}
    {RF : ∀ as r, F₁ as r → F₂ as r → Prop}
    {RF' : ∀ as r, F₁' as r → F₂' as r → Prop}
    (φ₁ : ∀ as r, F₁ as r → F₁' as r)
    (φ₂ : ∀ as r, F₂ as r → F₂' as r)
    (hφ : ∀ as r f₁ f₂, RF as r f₁ f₂ → RF' as r (φ₁ as r f₁) (φ₂ as r f₂))
    {retTy : HareTy} {fs : StructFields}
    {es₁ : ExprFields V₁ L₁ F₁ retTy fs} {es₂ : ExprFields V₂ L₂ F₂ retTy fs}
    (h : ExprFields.Sim RV RL RF es₁ es₂) :
    ExprFields.Sim RV RL RF' (es₁.mapFn φ₁) (es₂.mapFn φ₂) :=
  (sim_mapFn_both_all φ₁ φ₂ hφ).2.2.1 h

theorem MatchArms.Sim.mapFn_both
    {RV : ∀ t, V₁ t → V₂ t → Prop} {RL : ∀ t, L₁ t → L₂ t → Prop}
    {RF : ∀ as r, F₁ as r → F₂ as r → Prop}
    {RF' : ∀ as r, F₁' as r → F₂' as r → Prop}
    (φ₁ : ∀ as r, F₁ as r → F₁' as r)
    (φ₂ : ∀ as r, F₂ as r → F₂' as r)
    (hφ : ∀ as r f₁ f₂, RF as r f₁ f₂ → RF' as r (φ₁ as r f₁) (φ₂ as r f₂))
    {retTy resTy : HareTy} {ts : List HareTy}
    {as₁ : MatchArms V₁ L₁ F₁ retTy resTy ts} {as₂ : MatchArms V₂ L₂ F₂ retTy resTy ts}
    (h : MatchArms.Sim RV RL RF as₁ as₂) :
    MatchArms.Sim RV RL RF' (as₁.mapFn φ₁) (as₂.mapFn φ₂) :=
  (sim_mapFn_both_all φ₁ φ₂ hφ).2.2.2.1 h

theorem SwitchCases.Sim.mapFn_both
    {RV : ∀ t, V₁ t → V₂ t → Prop} {RL : ∀ t, L₁ t → L₂ t → Prop}
    {RF : ∀ as r, F₁ as r → F₂ as r → Prop}
    {RF' : ∀ as r, F₁' as r → F₂' as r → Prop}
    (φ₁ : ∀ as r, F₁ as r → F₁' as r)
    (φ₂ : ∀ as r, F₂ as r → F₂' as r)
    (hφ : ∀ as r f₁ f₂, RF as r f₁ f₂ → RF' as r (φ₁ as r f₁) (φ₂ as r f₂))
    {retTy scrutTy t : HareTy}
    {cs₁ : SwitchCases V₁ L₁ F₁ retTy scrutTy t}
    {cs₂ : SwitchCases V₂ L₂ F₂ retTy scrutTy t}
    (h : SwitchCases.Sim RV RL RF cs₁ cs₂) :
    SwitchCases.Sim RV RL RF' (cs₁.mapFn φ₁) (cs₂.mapFn φ₂) :=
  (sim_mapFn_both_all φ₁ φ₂ hφ).2.2.2.2 h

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
