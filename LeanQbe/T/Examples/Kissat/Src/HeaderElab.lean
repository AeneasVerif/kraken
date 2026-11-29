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
# Kissat C0 Elaboration & Kernel `Wf` Helpers (`Src/HeaderElab.lean`)

Provides scoped `kissat_kernel_rfl`, `kissat_wf_reify`, `kissat_c0!`, and
`kissat_src_postlude!` without leaking `public meta import`s from `Src.Header`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Src

open LeanQbe.T
open LeanQbe.T.Frontend.C0

@[expose] public section

/-! ## 3. Scoped Kernel `Wf` Tactics -/

meta section
open Lean Elab Command Tactic Meta

/-- Close `lhs = rhs` with `Eq.refl lhs`, checked solely by the Lean kernel (skipping
elaborator `isDefEq` on large PHOAS terms). -/
scoped elab "kissat_kernel_rfl" : tactic => do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let some (α, lhs, rhs) := tgt.eq?
    | throwError "kissat_kernel_rfl: goal is not an equality{indentExpr tgt}"
  if lhs.hasExprMVar || rhs.hasExprMVar then
    throwError "kissat_kernel_rfl: goal still contains metavariables{indentExpr tgt}"
  let u ← getLevel α
  goal.assign (mkApp2 (mkConst ``Eq.refl [u]) α lhs)
  replaceMainGoal []

end

end

/-! ## 4. Self-Contained Data-Pure `Func.Wf` Reification Soundness (`0` `*Lemmas*` Imports) -/

public section

private def ORel {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop
  | none, none => True
  | some a, some b => R a b
  | _, _ => False

private inductive CtxRel {α : Type} {f g : α → Type} (G : Ctx f g) :
    List ((a : α) × f a) → List ((a : α) × g a) → Prop
  | nil : CtxRel G [] []
  | cons {a : α} {x : f a} {y : g a} {vs₁ : List ((b : α) × f b)} {vs₂ : List ((b : α) × g b)} :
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
    (xs₁ : Tup f as) (xs₂ : Tup g as) {vs₁ : List ((a : α) × f a)} {vs₂ : List ((a : α) × g a)}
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
        denote_wf k (.cons List.mem_cons_self (hvs.mono fun _ hp => List.mem_cons_of_mem _ hp)) hls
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
    .cons (fun xs₁ xs₂ => denote_wf b (ctxRel_pushTup xs₁ xs₂ hvs) hls) (denoteB_wf bs hvs hls)
end

/-- A closed function equal to the denotation of its own `toTFlat` reification is well-formed. -/
theorem kissat_wf_of_reify {as rs : List Ty} {f : Func as rs}
    (h : f = fun V L xs => denote V L (toTFlat (f K KL (Tup.levels as 0)) as.length 0)
      (pushTup xs []) []) : Func.Wf f := by
  intro V₁ V₂ L₁ L₂ xs₁ xs₂
  let tf := toTFlat (f K KL (Tup.levels as 0)) as.length 0
  have h₁ : f V₁ L₁ xs₁ = denote V₁ L₁ tf (pushTup xs₁ []) [] :=
    congrFun (congrFun (congrFun h V₁) L₁) xs₁
  have h₂ : f V₂ L₂ xs₂ = denote V₂ L₂ tf (pushTup xs₂ []) [] :=
    congrFun (congrFun (congrFun h V₂) L₂) xs₂
  rw [h₁, h₂]
  exact denote_wf tf
    ((ctxRel_pushTup xs₁ xs₂ (.nil (G := []))).mono fun _ hp => by simpa using hp) .nil

/-- Empty-list base case for generated `fns_wf` theorems. -/
theorem fns_wf_nil : ∀ f ∈ ([] : List Fn), f.Wf :=
  fun _ hf => nomatch hf

/-- Cons step for generated `fns_wf` theorems (`O(1)` per function, zero tactic overhead). -/
theorem fns_wf_cons {fn : Fn} {rest : List Fn}
    (hfn : Func.Wf fn.body) (hrest : ∀ f ∈ rest, f.Wf) :
    ∀ f ∈ fn :: rest, f.Wf := fun _ hf =>
  match hf with
  | .head _ => hfn
  | .tail _ hr => hrest _ hr

/-- Prove `Func.Wf f` for a closed concrete function by reification + kernel `rfl`. -/
scoped macro "kissat_wf_reify" : tactic =>
  `(tactic| (refine kissat_wf_of_reify ?_; kissat_kernel_rfl))

end

/-! ## 5. Scoped `kissat_c0!` & `kissat_src_postlude!` Elaborators (`0` `@[expose]` on Theorems) -/

public section
open Lean Elab Command Meta

private meta def extractFnListConsts (e : Lean.Expr) : Except String (List Name) :=
  match e with
  | .app (.const ``List.nil _) _ => .ok []
  | .app (.app (.app (.const ``List.cons _) _) (.const fnNm _)) rest => do
    let tail ← extractFnListConsts rest
    .ok (fnNm :: tail)
  | _ => .error s!"kissat_src_postlude!: expected `List Fn` literal of constants, got {e}"

/-- Emit `@[expose] public def fns` (unless already declared), per-function `public`
`theorem <fn>_wf : Func.Wf <fn>_body`, and `public theorem fns_wf : ∀ f ∈ fns, f.Wf`. -/
meta def elabKissatSrcPostlude (pfx : Name) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let fnType := Lean.mkConst ``LeanQbe.T.Fn
  let fnsDefName := ns ++ `fns
  let pfxFnsName := ns ++ Name.mkSimple (pfx.toString ++ "_fns")
  let env ← getEnv
  if !env.contains fnsDefName then
    let fnsTy := mkApp (Lean.mkConst ``List [.one]) fnType
    liftCoreM <| addExposedDecl fnsDefName fnsTy (Lean.mkConst pfxFnsName) (forceExpose := true)
  let some pfxInfo := (← getEnv).find? pfxFnsName
    | throwError "kissat_src_postlude!: missing `{pfxFnsName}`"
  let some pfxVal := pfxInfo.value?
    | throwError "kissat_src_postlude!: `{pfxFnsName}` has no definition body"
  let fnConstNames ← match extractFnListConsts pfxVal with
    | .ok nms => pure nms
    | .error err => throwError err
  let mut wfEntries : List (Name × Name) := []
  for fnName in fnConstNames do
    let Name.str pre base := fnName
      | throwError "kissat_src_postlude!: unexpected function name `{fnName}`"
    let bodyName := Name.str pre (base ++ "_body")
    let wfName := Name.str pre (base ++ "_wf")
    liftTermElabM do
      let ci ← getConstInfo bodyName
      let funcTy := ci.type
      let some (asE, rsE) := funcTy.app2? ``Func
        | throwError "kissat_src_postlude!: `{bodyName}` does not have type `Func as rs`"
      let bodyC := Lean.mkConst bodyName
      let wfTy := mkApp3 (Lean.mkConst ``Func.Wf) asE rsE bodyC
      let u ← getLevel funcTy
      let reflPf := mkApp2 (Lean.mkConst ``Eq.refl [u]) funcTy bodyC
      let wfVal := mkApp4 (Lean.mkConst ``kissat_wf_of_reify) asE rsE bodyC reflPf
      withCurrHeartbeats do
        addDecl <| .thmDecl {
          name := wfName, levelParams := [], type := wfTy, value := wfVal
        }
    wfEntries := wfEntries ++ [(fnName, wfName)]
  liftTermElabM do
    let fnsConst := Lean.mkConst fnsDefName
    let fnsWfTy ← withLocalDeclD `f fnType fun f => do
      let memTy ← mkAppM ``Membership.mem #[fnsConst, f]
      let bodyTy := Lean.mkApp (Lean.mkConst ``Fn.Wf) f
      mkForallFVars #[f] (← mkArrow memTy bodyTy)
    let nilList := mkApp (Lean.mkConst ``List.nil [.one]) fnType
    let (_, fnsWfVal) := wfEntries.foldr
      (init := (nilList, Lean.mkConst ``fns_wf_nil))
      fun (fnName, wfName) (restE, restPf) =>
        let fnC := Lean.mkConst fnName
        let stepPf := mkApp4 (Lean.mkConst ``fns_wf_cons)
          fnC restE (Lean.mkConst wfName) restPf
        let consE := mkApp3 (Lean.mkConst ``List.cons [.one]) fnType fnC restE
        (consE, stepPf)
    withCurrHeartbeats do
      addDecl <| .thmDecl {
        name := ns ++ `fns_wf, levelParams := [], type := fnsWfTy, value := fnsWfVal
      }

/-- Elaborate an acyclic C0 translation unit into `@[expose] public` `<fn>_body`, `<fn>`, and
`<pfx>_fns` declarations (`forceExpose := true`, `emitModule := false`), plus by default the
`fns`, `<fn>_wf`, and `fns_wf` postlude (`0` `@[expose]` on theorems). -/
meta def elabKissatC0 (pfx : Name) (src : String) (emitPostlude : Bool := true) :
    CommandElabM Unit := do
  elabC0Module (some pfx) src (forceExpose := true) (emitModule := false)
  if emitPostlude then
    elabKissatSrcPostlude pfx

scoped elab "kissat_c0! " pfx:ident src:str : command =>
  elabKissatC0 pfx.getId src.getString true

scoped elab "kissat_c0! " "(" &"postlude" " := " &"true" ")" pfx:ident src:str : command =>
  elabKissatC0 pfx.getId src.getString true

scoped elab "kissat_c0! " "(" &"postlude" " := " &"false" ")" pfx:ident src:str : command =>
  elabKissatC0 pfx.getId src.getString false

scoped elab "kissat_src_postlude! " pfx:ident : command =>
  elabKissatSrcPostlude pfx.getId

end

end LeanQbe.T.Examples.Kissat.Src
