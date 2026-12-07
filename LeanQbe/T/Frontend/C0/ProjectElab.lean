/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public meta import LeanQbe.T.Frontend.C0.Elab
public meta import Lean.Elab.Tactic

/-!
# Shared Project C0 Elaboration & Kernel `Wf` Helpers (`Frontend/C0/ProjectElab.lean`)

Provides:
- Self-contained, `*Lemmas*`-free `c0_wf_of_reify`, `c0_fns_wf_nil`, `c0_fns_wf_cons`
- `elabKernelRfl`, `c0_kernel_rfl`, `c0_wf_reify`
- `elabProjectSrcPostlude`, `elabProjectC0`

Shared by the per-project `*/Src/HeaderElab.lean` shims (`Kissat`, `Cec`, `Cec/FrontDoor`,
`Bitblast`, `Arisca`) so all `Src/` import closures stay `FlatLemmas`-free.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.C0

open LeanQbe.T

/-! ## 1. Self-Contained Data-Pure `Func.Wf` Reification Soundness (`0` `*Lemmas*` Imports) -/

public section

private def ORel {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop
  | none, none => True
  | some a, some b => R a b
  | _, _ => False

private inductive CtxRel {α : Type} {f g : α → Type} (G : Ctx f g) :
    List ((a : α) × f a) → List ((a : α) × g a) → Prop
  | nil : CtxRel G [] []
  | cons {a : α} {x : f a} {y : g a}
      {vs₁ : List ((b : α) × f b)} {vs₂ : List ((b : α) × g b)} :
      ⟨a, x, y⟩ ∈ G → CtxRel G vs₁ vs₂ → CtxRel G (⟨a, x⟩ :: vs₁) (⟨a, y⟩ :: vs₂)

private theorem CtxRel.mono {α : Type} {f g : α → Type} {G G' : Ctx f g}
    (hsub : ∀ e, e ∈ G → e ∈ G') :
    ∀ {vs₁ vs₂}, CtxRel G vs₁ vs₂ → CtxRel G' vs₁ vs₂
  | _, _, .nil => .nil
  | _, _, .cons hxy hrest => .cons (hsub _ hxy) (hrest.mono hsub)

private theorem ctxRel_pushTup_aux {α : Type} {f g : α → Type} {G' : Ctx f g} :
    {as : List α} → {xs₁ : Tup f as} → {xs₂ : Tup g as} →
    {acc₁ : List ((a : α) × f a)} → {acc₂ : List ((a : α) × g a)} →
    (∀ {a x y}, ⟨a, x, y⟩ ∈ Tup.zip xs₁ xs₂ → ⟨a, x, y⟩ ∈ G') →
    CtxRel G' acc₁ acc₂ →
    CtxRel G' (pushTup xs₁ acc₁) (pushTup xs₂ acc₂)
  | [], (), (), _, _, _, hacc => hacc
  | _ :: _, (_, xs₁), (_, xs₂), _, _, hmem, hacc =>
    ctxRel_pushTup_aux (xs₁ := xs₁) (xs₂ := xs₂)
      (fun hp => hmem (List.mem_cons_of_mem _ hp))
      (.cons (hmem List.mem_cons_self) hacc)

private theorem ctxRel_pushTup {α : Type} {f g : α → Type} {G : Ctx f g} {as : List α}
    (xs₁ : Tup f as) (xs₂ : Tup g as)
    {vs₁ : List ((a : α) × f a)} {vs₂ : List ((a : α) × g a)}
    (hvs : CtxRel G vs₁ vs₂) :
    CtxRel (Tup.zip xs₁ xs₂ ++ G) (pushTup xs₁ vs₁) (pushTup xs₂ vs₂) :=
  ctxRel_pushTup_aux (fun hp => List.mem_append_left G hp)
    (hvs.mono fun _ hp => List.mem_append_right _ hp)

private theorem listGet?_rel {α : Type} {f g : α → Type} {G : Ctx f g} :
    {vs₁ : List ((a : α) × f a)} → {vs₂ : List ((a : α) × g a)} →
    CtxRel G vs₁ vs₂ → ∀ idx : Nat,
    ORel (fun p q => ∃ a x y, p = ⟨a, x⟩ ∧ q = ⟨a, y⟩ ∧ ⟨a, x, y⟩ ∈ G)
      (listGet? vs₁ idx) (listGet? vs₂ idx)
  | [], [], .nil, idx => by cases idx <;> trivial
  | _ :: _, _ :: _, .cons hxy _, 0 => ⟨_, _, _, rfl, rfl, hxy⟩
  | _ :: _, _ :: _, .cons _ hrest, idx + 1 => listGet?_rel hrest idx

section
variable {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}

private theorem castTy_rel {G : Ctx V₁ V₂} {t' t : Ty} {v₁ : V₁ t'} {v₂ : V₂ t'}
    (h : ⟨t', v₁, v₂⟩ ∈ G) :
    ORel (fun x y => ⟨t, x, y⟩ ∈ G) (castTy t' t v₁) (castTy t' t v₂) := by
  cases t' with
  | bool => cases t <;> first | exact h | trivial
  | bits m =>
    cases t with
    | bits n =>
      dsimp only [castTy]
      split <;> rename_i heq
      · subst heq; exact h
      · trivial
    | _ => trivial
  | float f =>
    cases t with
    | float g =>
      dsimp only [castTy]
      split <;> rename_i heq
      · subst heq; exact h
      · trivial
    | _ => trivial
  | pair a1 b1 =>
    cases t with
    | pair a2 b2 =>
      dsimp only [castTy]
      cases tyDecEq a1 a2 with
      | isFalse _ => trivial
      | isTrue h1 =>
        cases tyDecEq b1 b2 with
        | isFalse _ => trivial
        | isTrue h2 => subst h1; subst h2; exact h
    | _ => trivial

private theorem castListTy_rel {D : Ctx L₁ L₂} {ts' ts : List Ty} {l₁ : L₁ ts'} {l₂ : L₂ ts'}
    (h : ⟨ts', l₁, l₂⟩ ∈ D) :
    ORel (fun x y => ⟨ts, x, y⟩ ∈ D) (castListTy ts' ts l₁) (castListTy ts' ts l₂) := by
  dsimp only [castListTy]
  cases listTyDecEq ts' ts with
  | isTrue heq => subst heq; exact h
  | isFalse _ => trivial

private theorem lookupV_rel {G : Ctx V₁ V₂} {vs₁ vs₂} (hvs : CtxRel G vs₁ vs₂) (t : Ty)
    (idx : Nat) :
    ORel (fun x y => ⟨t, x, y⟩ ∈ G) (lookupV vs₁ t idx) (lookupV vs₂ t idx) := by
  have hg := listGet?_rel hvs idx
  dsimp only [lookupV]
  cases e₁ : listGet? vs₁ idx <;> cases e₂ : listGet? vs₂ idx <;> rw [e₁, e₂] at hg <;>
    dsimp only [ORel] at hg ⊢
  rcases hg with ⟨a, x, y, rfl, rfl, hmem⟩
  exact castTy_rel hmem

private theorem lookupL_rel {D : Ctx L₁ L₂} {ls₁ ls₂} (hls : CtxRel D ls₁ ls₂) (ts : List Ty)
    (idx : Nat) :
    ORel (fun x y => ⟨ts, x, y⟩ ∈ D) (lookupL ls₁ ts idx) (lookupL ls₂ ts idx) := by
  have hg := listGet?_rel hls idx
  dsimp only [lookupL]
  cases e₁ : listGet? ls₁ idx <;> cases e₂ : listGet? ls₂ idx <;> rw [e₁, e₂] at hg <;>
    dsimp only [ORel] at hg ⊢
  rcases hg with ⟨a, x, y, rfl, rfl, hmem⟩
  exact castListTy_rel hmem

private theorem denoteArg_rel {G : Ctx V₁ V₂} {vs₁ vs₂} (hvs : CtxRel G vs₁ vs₂) {t : Ty}
    (a : Arg K t) :
    ORel (ArgRel G t) (denoteArg vs₁ a) (denoteArg vs₂ a) := by
  cases a with
  | var idx =>
    have hl := lookupV_rel hvs t idx
    dsimp only [denoteArg]
    cases e₁ : lookupV vs₁ t idx <;> cases e₂ : lookupV vs₂ t idx <;> rw [e₁, e₂] at hl <;>
      dsimp only [ORel] at hl ⊢
    exact .var hl
  | imm c => exact .imm c

private theorem denoteArgs_rel {G : Ctx V₁ V₂} {vs₁ vs₂} (hvs : CtxRel G vs₁ vs₂) :
    {ts : List Ty} → (as : Tup (Arg K) ts) →
    ORel (TRel (ArgRel G)) (denoteArgs vs₁ as) (denoteArgs vs₂ as)
  | [], () => .nil
  | _ :: _, (a, as) => by
    have ha := denoteArg_rel hvs a
    have has := denoteArgs_rel hvs as
    dsimp only [denoteArgs]
    cases e₁ : denoteArg vs₁ a <;> cases e₂ : denoteArg vs₂ a <;> rw [e₁, e₂] at ha <;>
      dsimp only [ORel] at ha ⊢ <;>
      cases f₁ : denoteArgs vs₁ as <;> cases f₂ : denoteArgs vs₂ as <;> rw [f₁, f₂] at has <;>
      dsimp only [ORel] at has ⊢
    exact .cons ha has

end

mutual
private theorem denote_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty} :
    (tf : TFlat rs) → {G : Ctx V₁ V₂} → {D : Ctx L₁ L₂} →
    {vs₁ : List ((t : Ty) × V₁ t)} → {vs₂ : List ((t : Ty) × V₂ t)} →
    {ls₁ : List ((ts : List Ty) × L₁ ts)} → {ls₂ : List ((ts : List Ty) × L₂ ts)} →
    CtxRel G vs₁ vs₂ → CtxRel D ls₁ ls₂ →
    Wf G D (denote V₁ L₁ tf vs₁ ls₁) (denote V₂ L₂ tf vs₂ ls₂)
  | .let_ op k, _, _, vs₁, vs₂, ls₁, ls₂, hvs, hls => by
    have hr := denoteArgs_rel hvs op.args
    dsimp only [denote]
    cases e₁ : denoteArgs vs₁ op.args <;> cases e₂ : denoteArgs vs₂ op.args <;>
      rw [e₁, e₂] at hr <;> dsimp only [ORel] at hr ⊢
    · exact .hlt
    · exact .let_ (.mk op.code hr) fun xs₁ xs₂ =>
        denote_wf k (ctxRel_pushTup xs₁ xs₂ hvs) hls
  | .load t a k, _, _, vs₁, vs₂, ls₁, ls₂, hvs, hls => by
    have hr := denoteArg_rel hvs a
    dsimp only [denote]
    cases e₁ : denoteArg vs₁ a <;> cases e₂ : denoteArg vs₂ a <;>
      rw [e₁, e₂] at hr <;> dsimp only [ORel] at hr ⊢
    · exact .hlt
    · exact .load t hr fun v₁ v₂ =>
        denote_wf k
          (.cons List.mem_cons_self (hvs.mono fun _ hp => List.mem_cons_of_mem _ hp)) hls
  | .store v a k, _, _, vs₁, vs₂, ls₁, ls₂, hvs, hls => by
    have hv := denoteArg_rel hvs v
    have ha := denoteArg_rel hvs a
    dsimp only [denote]
    cases e₁ : denoteArg vs₁ v <;> cases e₂ : denoteArg vs₂ v <;> rw [e₁, e₂] at hv <;>
      dsimp only [ORel] at hv ⊢ <;>
      cases f₁ : denoteArg vs₁ a <;> cases f₂ : denoteArg vs₂ a <;> rw [f₁, f₂] at ha <;>
      dsimp only [ORel] at ha ⊢ <;>
      first | exact .hlt | exact .store hv ha (denote_wf k hvs hls)
  | .call f _ args k, _, _, vs₁, vs₂, ls₁, ls₂, hvs, hls => by
    have hr := denoteArgs_rel hvs args
    dsimp only [denote]
    cases e₁ : denoteArgs vs₁ args <;> cases e₂ : denoteArgs vs₂ args <;>
      rw [e₁, e₂] at hr <;> dsimp only [ORel] at hr ⊢
    · exact .hlt
    · exact .call f hr fun xs₁ xs₂ =>
        denote_wf k (ctxRel_pushTup xs₁ xs₂ hvs) hls
  | .jnz c t e, _, _, vs₁, vs₂, ls₁, ls₂, hvs, hls => by
    have hr := denoteArg_rel hvs c
    dsimp only [denote]
    cases e₁ : denoteArg vs₁ c <;> cases e₂ : denoteArg vs₂ c <;>
      rw [e₁, e₂] at hr <;> dsimp only [ORel] at hr ⊢
    · exact .hlt
    · exact .jnz hr (denote_wf t hvs hls) (denote_wf e hvs hls)
  | .jump (ts := ts) j args, _, _, vs₁, vs₂, ls₁, ls₂, hvs, hls => by
    have hj := lookupL_rel hls ts j
    have hr := denoteArgs_rel hvs args
    dsimp only [denote]
    cases e₁ : lookupL ls₁ ts j <;> cases e₂ : lookupL ls₂ ts j <;> rw [e₁, e₂] at hj <;>
      dsimp only [ORel] at hj ⊢ <;>
      cases f₁ : denoteArgs vs₁ args <;> cases f₂ : denoteArgs vs₂ args <;> rw [f₁, f₂] at hr <;>
      dsimp only [ORel] at hr ⊢ <;>
      first | exact .hlt | exact .jump hj hr
  | .ret vs, _, _, vs₁, vs₂, _, _, hvs, _ => by
    have hr := denoteArgs_rel hvs vs
    dsimp only [denote]
    cases e₁ : denoteArgs vs₁ vs <;> cases e₂ : denoteArgs vs₂ vs <;>
      rw [e₁, e₂] at hr <;> dsimp only [ORel] at hr ⊢
    · exact .hlt
    · exact .ret hr
  | .exit f args, _, _, vs₁, vs₂, _, _, hvs, _ => by
    have hr := denoteArgs_rel hvs args
    dsimp only [denote]
    cases e₁ : denoteArgs vs₁ args <;> cases e₂ : denoteArgs vs₂ args <;>
      rw [e₁, e₂] at hr <;> dsimp only [ORel] at hr ⊢
    · exact .hlt
    · exact .exit f hr
  | .hlt, _, _, _, _, _, _, _, _ => .hlt
  | .group bodies k, _, _, _, _, _, _, hvs, hls =>
    .group
      (fun Js₁ Js₂ => denoteB_wf bodies hvs (ctxRel_pushTup Js₁ Js₂ hls))
      (fun Js₁ Js₂ => denote_wf k hvs (ctxRel_pushTup Js₁ Js₂ hls))

private theorem denoteB_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty} :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) → {G : Ctx V₁ V₂} → {D : Ctx L₁ L₂} →
    {vs₁ : List ((t : Ty) × V₁ t)} → {vs₂ : List ((t : Ty) × V₂ t)} →
    {ls₁ : List ((ts : List Ty) × L₁ ts)} → {ls₂ : List ((ts : List Ty) × L₂ ts)} →
    CtxRel G vs₁ vs₂ → CtxRel D ls₁ ls₂ →
    WfB G D (denoteB V₁ L₁ tb vs₁ ls₁) (denoteB V₂ L₂ tb vs₂ ls₂)
  | _, .nil, _, _, _, _, _, _, _, _ => .nil
  | _, .cons b bs, _, _, _, _, _, _, hvs, hls =>
    .cons (fun xs₁ xs₂ => denote_wf b (ctxRel_pushTup xs₁ xs₂ hvs) hls)
      (denoteB_wf bs hvs hls)
end

/-- A closed function equal to the denotation of a concrete `TFlat rs` is well-formed
(`0` kernel `toTFlat` reification). -/
theorem c0_wf_of_denote {as rs : List Ty} {f : Func as rs} (tf : TFlat rs)
    (h : f = fun V L xs => denote V L tf (pushTup xs []) []) : Func.Wf f := by
  intro V₁ V₂ L₁ L₂ xs₁ xs₂
  have h₁ : f V₁ L₁ xs₁ = denote V₁ L₁ tf (pushTup xs₁ []) [] :=
    congrFun (congrFun (congrFun h V₁) L₁) xs₁
  have h₂ : f V₂ L₂ xs₂ = denote V₂ L₂ tf (pushTup xs₂ []) [] :=
    congrFun (congrFun (congrFun h V₂) L₂) xs₂
  rw [h₁, h₂]
  exact denote_wf tf
    ((ctxRel_pushTup xs₁ xs₂ (.nil (G := []))).mono fun _ hp => by simpa using hp) .nil

/-- A closed function equal to the denotation of its own `toTFlat` reification is well-formed. -/
theorem c0_wf_of_reify {as rs : List Ty} {f : Func as rs}
    (h : f = fun V L xs => denote V L (toTFlat (f K KL (Tup.levels as 0)) as.length 0)
      (pushTup xs []) []) : Func.Wf f :=
  c0_wf_of_denote (toTFlat (f K KL (Tup.levels as 0)) as.length 0) h

/-- Empty-list base case for generated `fns_wf` theorems. -/
theorem c0_fns_wf_nil : ∀ f ∈ ([] : List Fn), f.Wf :=
  fun _ hf => nomatch hf

/-- Singleton leaf case for balanced `fns_wf` proof trees. -/
theorem c0_fns_wf_singleton {fn : Fn} (hfn : Func.Wf fn.body) :
    ∀ f ∈ [fn], f.Wf := fun _ hf =>
  match hf with
  | .head _ => hfn
  | .tail _ hr => nomatch hr

/-- Balanced binary-tree step for `fns_wf` (`depth ≤ ⌈log₂ N⌉`). -/
theorem c0_fns_wf_append {xs ys zs : List Fn} (heq : xs ++ ys = zs)
    (hx : ∀ f ∈ xs, f.Wf) (hy : ∀ f ∈ ys, f.Wf) : ∀ f ∈ zs, f.Wf := fun f hf => by
  rw [← heq] at hf
  rcases List.mem_append.mp hf with h | h
  · exact hx f h
  · exact hy f h

/-- Cons step for generated `fns_wf` theorems (`O(1)` per function, zero tactic overhead). -/
theorem c0_fns_wf_cons {fn : Fn} {rest : List Fn}
    (hfn : Func.Wf fn.body) (hrest : ∀ f ∈ rest, f.Wf) :
    ∀ f ∈ fn :: rest, f.Wf := fun _ hf =>
  match hf with
  | .head _ => hfn
  | .tail _ hr => hrest _ hr

/-! ## 2. Kernel `Eq.refl` Tactic, Direct `LFn → TFlat` `Expr` Builder & Postlude Elaborators -/

meta section
open Lean Elab Command Tactic Meta
open LeanQbe.T.Notation

/-- Close `lhs = rhs` with `Eq.refl lhs`, checked solely by the Lean kernel (skipping
elaborator `isDefEq` on large PHOAS terms). -/
def elabKernelRfl (tag : String := "c0_kernel_rfl") : TacticM Unit := do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let some (α, lhs, rhs) := tgt.eq?
    | throwError "{tag}: goal is not an equality{indentExpr tgt}"
  if lhs.hasExprMVar || rhs.hasExprMVar then
    throwError "{tag}: goal still contains metavariables{indentExpr tgt}"
  let u ← getLevel α
  goal.assign (mkApp2 (mkConst ``Eq.refl [u]) α lhs)
  replaceMainGoal []

scoped elab "c0_kernel_rfl" : tactic =>
  elabKernelRfl "c0_kernel_rfl"

/-- `O(1)` hash-indexed de Bruijn level map for `LFn → TFlat` `Lean.Expr` construction. -/
private structure FastTFlatCtx where
  vdepth : Nat := 0
  ldepth : Nat := 0
  vars : Std.HashMap Nat (Nat × Ty) := {}
  lbls : Std.HashMap Nat (Nat × List Ty) := {}

private def FastTFlatCtx.pushVar (c : FastTFlatCtx) (lv : LVar) : FastTFlatCtx :=
  { c with vdepth := c.vdepth + 1, vars := c.vars.insert lv.id (c.vdepth, lv.ty) }

private def FastTFlatCtx.pushVars (c : FastTFlatCtx) (lvs : List LVar) : FastTFlatCtx :=
  lvs.foldl FastTFlatCtx.pushVar c

private def FastTFlatCtx.pushLbl (c : FastTFlatCtx) (lid : Nat) (ts : List Ty) : FastTFlatCtx :=
  { c with ldepth := c.ldepth + 1, lbls := c.lbls.insert lid (c.ldepth, ts) }

private def argKApp : Lean.Expr := mkApp (Lean.mkConst ``LeanQbe.T.Arg) (Lean.mkConst ``LeanQbe.T.K)

private def flatArgToExpr (c : FastTFlatCtx) (t : Ty) : LArg → Except String Lean.Expr
  | .var id t' => do
    if t' != t then throw s!"lFnToTFlatExpr: var {id} type mismatch"
    let some (lvl, tv) := c.vars.get? id | throw s!"lFnToTFlatExpr: unbound var {id}"
    if tv != t then throw s!"lFnToTFlatExpr: var {id} scope type mismatch"
    pure <| mkApp3 (Lean.mkConst ``LeanQbe.T.Arg.var) (Lean.mkConst ``LeanQbe.T.K)
      (tyToExpr t) (mkNatLit (c.vdepth - 1 - lvl))
  | .imm t' v => do
    if h : t' = t then
      pure <| mkApp3 (Lean.mkConst ``LeanQbe.T.Arg.imm) (Lean.mkConst ``LeanQbe.T.K)
        (tyToExpr t) (valToExpr t (h ▸ v))
    else throw "lFnToTFlatExpr: imm type mismatch"

private def flatArgsToTupExpr (c : FastTFlatCtx) (ts : List Ty) (args : List LArg) :
    Except String Lean.Expr := do
  if ts.length != args.length then throw "lFnToTFlatExpr: arity mismatch"
  let tys := ts.map tyToExpr
  let vals ← (ts.zip args).mapM fun (t, a) => flatArgToExpr c t a
  pure (mkTupElems tyConst argKApp tys vals)

private partial def lExprToTFlatExpr (c : FastTFlatCtx) (rs : List Ty) (rsE : Lean.Expr) :
    LExpr → Except String Lean.Expr
  | .let_ op binders k => do
    let tsE := listLit tyConst (op.rs.map tyToExpr)
    let sigE := listLit tyConst (op.sig.map tyToExpr)
    let codeE ← opCodeToExpr op.code
    let argsE ← flatArgsToTupExpr c op.sig op.args
    let opE := mkAppN (Lean.mkConst ``LeanQbe.T.Op.mk)
      #[Lean.mkConst ``LeanQbe.T.K, tsE, sigE, codeE, argsE]
    let kE ← lExprToTFlatExpr (c.pushVars binders) rs rsE k
    pure <| mkApp4 (Lean.mkConst ``LeanQbe.T.TFlat.let_) rsE tsE opE kE
  | .load t addr binder k => do
    let tE := tyToExpr t
    let addrE ← flatArgToExpr c i64 addr
    let kE ← lExprToTFlatExpr (c.pushVar binder) rs rsE k
    pure <| mkApp4 (Lean.mkConst ``LeanQbe.T.TFlat.load) rsE tE addrE kE
  | .store t val addr k => do
    let tE := tyToExpr t
    let valE ← flatArgToExpr c t val
    let addrE ← flatArgToExpr c i64 addr
    let kE ← lExprToTFlatExpr c rs rsE k
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.TFlat.store) #[rsE, tE, valE, addrE, kE]
  | .call f as bs args binders k => do
    let asE := listLit tyConst (as.map tyToExpr)
    let bsE := listLit tyConst (bs.map tyToExpr)
    let argsE ← flatArgsToTupExpr c as args
    let kE ← lExprToTFlatExpr (c.pushVars binders) rs rsE k
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.TFlat.call)
      #[rsE, mkStrLit f, asE, bsE, argsE, kE]
  | .jnz cond t e => do
    let condE ← flatArgToExpr c .bool cond
    let tE ← lExprToTFlatExpr c rs rsE t
    let eE ← lExprToTFlatExpr c rs rsE e
    pure <| mkApp4 (Lean.mkConst ``LeanQbe.T.TFlat.jnz) rsE condE tE eE
  | .jump lid ts args => do
    let some (lvl, ts') := c.lbls.get? lid | throw s!"lFnToTFlatExpr: unbound label {lid}"
    if ts' != ts then throw s!"lFnToTFlatExpr: label {lid} sig mismatch"
    let tsE := listLit tyConst (ts.map tyToExpr)
    let argsE ← flatArgsToTupExpr c ts args
    pure <| mkApp4 (Lean.mkConst ``LeanQbe.T.TFlat.jump) rsE tsE
      (mkNatLit (c.ldepth - 1 - lvl)) argsE
  | .ret rs' args => do
    if rs' != rs then throw "lFnToTFlatExpr: return sig mismatch"
    let argsE ← flatArgsToTupExpr c rs args
    pure <| mkApp2 (Lean.mkConst ``LeanQbe.T.TFlat.ret) rsE argsE
  | .exit f as args => do
    let asE := listLit tyConst (as.map tyToExpr)
    let argsE ← flatArgsToTupExpr c as args
    pure <| mkApp4 (Lean.mkConst ``LeanQbe.T.TFlat.exit) rsE (mkStrLit f) asE argsE
  | .hlt =>
    pure <| mkApp (Lean.mkConst ``LeanQbe.T.TFlat.hlt) rsE
  | .group blocks k => do
    let c' := blocks.foldl (fun acc (lid, ps, _) => acc.pushLbl lid (ps.map (·.ty))) c
    let sigList := blocks.map fun (_, ps, _) => listLit tyConst (ps.map fun v => tyToExpr v.ty)
    let sigE := listLit listTyConst sigList
    let bodiesE ← mkTBlocksExpr c' rs rsE blocks
    let kE ← lExprToTFlatExpr c' rs rsE k
    pure <| mkApp4 (Lean.mkConst ``LeanQbe.T.TFlat.group) rsE sigE bodiesE kE
where
  mkTBlocksExpr (c : FastTFlatCtx) (rs : List Ty) (rsE : Lean.Expr) :
      List (Nat × List LVar × LExpr) → Except String Lean.Expr
    | [] => pure <| mkApp (Lean.mkConst ``LeanQbe.T.TBlocks.nil) rsE
    | (_, ps, body) :: rest => do
      let tsE := listLit tyConst (ps.map fun v => tyToExpr v.ty)
      let restSigE := listLit listTyConst
        (rest.map fun (_, rps, _) => listLit tyConst (rps.map fun v => tyToExpr v.ty))
      let bE ← lExprToTFlatExpr (c.pushVars ps) rs rsE body
      let bsE ← mkTBlocksExpr c rs rsE rest
      pure <| mkAppN (Lean.mkConst ``LeanQbe.T.TBlocks.cons) #[rsE, tsE, restSigE, bE, bsE]

/-- Build a `Lean.Expr` of type `TFlat lfn.rs` directly from lowered `LFn` in `O(|lfn|)`. -/
def lFnToTFlatExpr (lfn : LFn) : Except String Lean.Expr :=
  let c0 := ({} : FastTFlatCtx).pushVars lfn.params
  let rsE := listLit tyConst (lfn.rs.map tyToExpr)
  lExprToTFlatExpr c0 lfn.rs rsE lfn.body

private partial def extractFnListConsts (e : Lean.Expr) (acc : Array Name := #[]) :
    Except String (Array Name) :=
  match e with
  | .app (.const ``List.nil _) _ => .ok acc
  | .app (.app (.app (.const ``List.cons _) _) (.const fnNm _)) rest =>
    extractFnListConsts rest (acc.push fnNm)
  | _ => .error s!"expected `List Fn` literal of constants, got {e}"

/-- Build a balanced binary `fns_wf` proof tree (`depth ≤ ⌈log₂ N⌉`) over `entries`. -/
private partial def buildFnsWfTree (fnType listFnTy : Lean.Expr)
    (entries : Array (Name × Name)) (lo hi : Nat) : Lean.Expr × Lean.Expr :=
  if hi ≤ lo then
    (mkApp (Lean.mkConst ``List.nil [.one]) fnType, Lean.mkConst ``c0_fns_wf_nil)
  else if lo + 1 == hi then
    let (fnName, wfName) := entries[lo]!
    let fnC := Lean.mkConst fnName
    let nilE := mkApp (Lean.mkConst ``List.nil [.one]) fnType
    let singE := mkApp3 (Lean.mkConst ``List.cons [.one]) fnType fnC nilE
    let pf := mkApp2 (Lean.mkConst ``c0_fns_wf_singleton) fnC (Lean.mkConst wfName)
    (singE, pf)
  else
    let mid := (lo + hi) / 2
    let (xsE, hxPf) := buildFnsWfTree fnType listFnTy entries lo mid
    let (ysE, hyPf) := buildFnsWfTree fnType listFnTy entries mid hi
    let sliceConsts := (entries.extract lo hi).toList.map (fun (fnNm, _) => Lean.mkConst fnNm)
    let zsE := listLit fnType sliceConsts .one
    let eqPf := mkApp2 (Lean.mkConst ``Eq.refl [.succ .one]) listFnTy zsE
    let pf := mkAppN (Lean.mkConst ``c0_fns_wf_append) #[xsE, ysE, zsE, eqPf, hxPf, hyPf]
    (zsE, pf)

/-- Emit `@[expose] public def fns` (unless already declared), per-function `public`
`theorem <fn>_wf : Func.Wf <fn>_body` (via `c0_wf_of_denote` with `0` kernel `toTFlat` reification
when cached in `c0LFnExt`, falling back to `wfOfReifyName`), and balanced-tree
`public theorem fns_wf : ∀ f ∈ fns, f.Wf`. -/
def elabProjectSrcPostlude (pfx : Name) (tag : String := "c0_src_postlude!")
    (wfOfReifyName : Name := ``c0_wf_of_reify) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let fnType := Lean.mkConst ``LeanQbe.T.Fn
  let fnsDefName := ns ++ `fns
  let fnsTy := mkApp (Lean.mkConst ``List [.one]) fnType
  let pfxFnsName := ns ++ Name.mkSimple (pfx.toString ++ "_fns")
  let env ← getEnv
  if !env.contains fnsDefName then
    liftCoreM <| addExposedDecl fnsDefName fnsTy (Lean.mkConst pfxFnsName) (forceExpose := true)
  let env ← getEnv
  let some pfxInfo := env.find? pfxFnsName
    | throwError "{tag}: missing `{pfxFnsName}`"
  let some pfxVal := pfxInfo.value?
    | throwError "{tag}: `{pfxFnsName}` has no definition body"
  let fnConstNames ← match extractFnListConsts pfxVal with
    | .ok nms => pure nms
    | .error err => throwError "{tag}: {err}"
  let lfnMap := c0LFnExt.getState env
  liftTermElabM do
    let mut wfEntries : Array (Name × Name) := #[]
    for fnName in fnConstNames do
      let Name.str pre base := fnName
        | throwError "{tag}: unexpected function name `{fnName}`"
      let bodyName := Name.str pre (base ++ "_body")
      let wfName := Name.str pre (base ++ "_wf")
      let ci ← getConstInfo bodyName
      let funcTy := ci.type
      let some (asE, rsE) := funcTy.app2? ``Func
        | throwError "{tag}: `{bodyName}` does not have type `Func as rs`"
      let bodyC := Lean.mkConst bodyName
      let wfTy := mkApp3 (Lean.mkConst ``Func.Wf) asE rsE bodyC
      let u ← getLevel funcTy
      let reflPf := mkApp2 (Lean.mkConst ``Eq.refl [u]) funcTy bodyC
      let wfVal := match lfnMap.find? bodyName >>= (lFnToTFlatExpr · |>.toOption) with
        | some tfExpr =>
          mkAppN (Lean.mkConst ``c0_wf_of_denote) #[asE, rsE, bodyC, tfExpr, reflPf]
        | none =>
          mkApp4 (Lean.mkConst wfOfReifyName) asE rsE bodyC reflPf
      withCurrHeartbeats do
        addDecl <| .thmDecl {
          name := wfName, levelParams := [], type := wfTy, value := wfVal
        }
      wfEntries := wfEntries.push (fnName, wfName)
    let fnsConst := Lean.mkConst fnsDefName
    let fnsWfTy ← withLocalDeclD `f fnType fun f => do
      let memTy ← mkAppM ``Membership.mem #[fnsConst, f]
      let bodyTy := Lean.mkApp (Lean.mkConst ``Fn.Wf) f
      mkForallFVars #[f] (← mkArrow memTy bodyTy)
    let (_, fnsWfVal) := buildFnsWfTree fnType fnsTy wfEntries 0 wfEntries.size
    withCurrHeartbeats do
      addDecl <| .thmDecl {
        name := ns ++ `fns_wf, levelParams := [], type := fnsWfTy, value := fnsWfVal
      }

/-- Elaborate an acyclic C0 translation unit into `@[expose] public` `<fn>_body`, `<fn>`, and
`<pfx>_fns` declarations (`forceExpose := true`, `emitModule := false`), optionally emitting the
`fns`, `<fn>_wf`, and `fns_wf` postlude (`0` `@[expose]` on theorems). -/
def elabProjectC0 (pfx : Name) (src : String) (postlude : Bool := false)
    (tag : String := "c0_src_postlude!")
    (wfOfReifyName : Name := ``c0_wf_of_reify)
    (pruneInline : Bool := false)
    (flattenElseIf : Bool := false)
    (balancedSwitch : Bool := true) : CommandElabM Unit := do
  elabC0Module (some pfx) src (forceExpose := true) (emitModule := false)
    (pruneInline := pruneInline) (flattenElseIf := flattenElseIf)
    (balancedSwitch := balancedSwitch)
  if postlude then
    elabProjectSrcPostlude pfx tag wfOfReifyName

end

/-- Prove `Func.Wf f` for a closed concrete function by reification + kernel `rfl`. -/
scoped macro "c0_wf_reify" : tactic =>
  `(tactic| (refine c0_wf_of_reify ?_; c0_kernel_rfl))

end

end LeanQbe.T.Frontend.C0
