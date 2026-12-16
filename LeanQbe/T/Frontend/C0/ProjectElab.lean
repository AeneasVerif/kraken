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
set_option compiler.extract_closed false
set_option backward.match.sparseCases false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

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
  | .roAddr sym k, _, _, vs₁, vs₂, ls₁, ls₂, hvs, hls => by
    dsimp only [denote]
    exact .roAddr sym fun v₁ v₂ =>
      denote_wf k
        (.cons List.mem_cons_self (hvs.mono fun _ hp => List.mem_cons_of_mem _ hp)) hls
  | .fnAddr sym k, _, _, vs₁, vs₂, ls₁, ls₂, hvs, hls => by
    dsimp only [denote]
    exact .fnAddr sym fun v₁ v₂ =>
      denote_wf k
        (.cons List.mem_cons_self (hvs.mono fun _ hp => List.mem_cons_of_mem _ hp)) hls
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
  | .call f _ args k _, _, _, vs₁, vs₂, ls₁, ls₂, hvs, hls => by
    have hr := denoteArgs_rel hvs args
    dsimp only [denote]
    cases e₁ : denoteArgs vs₁ args <;> cases e₂ : denoteArgs vs₂ args <;>
      rw [e₁, e₂] at hr <;> dsimp only [ORel] at hr ⊢
    · exact .hlt
    · exact .call f hr fun xs₁ xs₂ =>
        denote_wf k (ctxRel_pushTup xs₁ xs₂ hvs) hls
  | .callTable tbl _ idx args k, _, _, vs₁, vs₂, ls₁, ls₂, hvs, hls => by
    have hidx := denoteArg_rel hvs idx
    have hr := denoteArgs_rel hvs args
    dsimp only [denote]
    cases e₁ : denoteArg vs₁ idx <;> cases e₂ : denoteArg vs₂ idx <;> rw [e₁, e₂] at hidx <;>
      dsimp only [ORel] at hidx ⊢
    · exact .hlt
    · cases f₁ : denoteArgs vs₁ args <;> cases f₂ : denoteArgs vs₂ args <;> rw [f₁, f₂] at hr <;>
        dsimp only [ORel] at hr ⊢
      · exact .hlt
      · exact .callTable tbl hidx hr fun xs₁ xs₂ =>
          denote_wf k (ctxRel_pushTup xs₁ xs₂ hvs) hls
  | .callInd fn _ args k, _, _, vs₁, vs₂, ls₁, ls₂, hvs, hls => by
    have hfn := denoteArg_rel hvs fn
    have hr := denoteArgs_rel hvs args
    dsimp only [denote]
    cases e₁ : denoteArg vs₁ fn <;> cases e₂ : denoteArg vs₂ fn <;> rw [e₁, e₂] at hfn <;>
      dsimp only [ORel] at hfn ⊢
    · exact .hlt
    · cases f₁ : denoteArgs vs₁ args <;> cases f₂ : denoteArgs vs₂ args <;> rw [f₁, f₂] at hr <;>
        dsimp only [ORel] at hr ⊢
      · exact .hlt
      · exact .callInd hfn hr fun xs₁ xs₂ =>
          denote_wf k (ctxRel_pushTup xs₁ xs₂ hvs) hls
  | .stackalloc size align _ body k, _, _, vs₁, vs₂, ls₁, ls₂, hvs, hls => by
    dsimp only [denote]
    exact .stackalloc size align
      (fun _ _ _ _ => denote_wf body
        (.cons List.mem_cons_self (hvs.mono fun _ hp => List.mem_cons_of_mem _ hp))
        (.cons List.mem_cons_self .nil))
      (fun xs₁ xs₂ => denote_wf k (ctxRel_pushTup xs₁ xs₂ hvs) hls)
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

end

@[expose] public section

/-- First-order `TFlat` denotation into `Func as rs` (`0` continuation lambdas in LCNF,
definitionally equal by kernel `rfl` to the direct PHOAS function body). -/
def c0_denote_func (as : List Ty) {rs : List Ty} (tf : TFlat rs) : Func as rs :=
  fun V L xs => denote V L tf (pushTup xs []) []

/-! ### Compact ASCII-64 Structural `TFlat` Decoder (`1` Literal Node in `.olean.private`/LCNF) -/

namespace C0TFlatCodec

def readVarNatAux : Nat → Nat → Nat → List Char → Nat × List Char
  | 0, acc, _, cs => (acc, cs)
  | _ + 1, acc, _, [] => (acc, [])
  | k + 1, acc, mult, c :: cs =>
    let b := c.toNat - 48
    let acc' := acc + (b % 32) * mult
    if b < 32 then (acc', cs)
    else readVarNatAux k acc' (mult * 32) cs

@[noinline] def readNat (cs : List Char) : Nat × List Char :=
  readVarNatAux 28 0 1 cs

def takeChars : Nat → List Char → List Char → List Char × List Char
  | 0, acc, cs => (acc.reverse, cs)
  | _ + 1, acc, [] => (acc.reverse, [])
  | k + 1, acc, c :: cs => takeChars k (c :: acc) cs

@[noinline] def readSym (cs : List Char) : String × List Char :=
  have p1 := readNat cs
  have p2 := takeChars p1.1 [] p1.2
  (String.ofList p2.1, p2.2)

def readSymListAux : Nat → List String → List Char → List String × List Char
  | 0, acc, cs => (acc.reverse, cs)
  | k + 1, acc, cs =>
    have p1 := readSym cs
    readSymListAux k (p1.1 :: acc) p1.2

@[noinline] def readSymList (cs : List Char) : List String × List Char :=
  have p1 := readNat cs
  readSymListAux p1.1 [] p1.2

@[noinline] def readFmt (cs : List Char) : Fmt × List Char :=
  have p1 := readNat cs
  have tag := p1.1
  have f := if tag == 0 then .h else if tag == 1 then .s else if tag == 2 then .d else .q
  (f, p1.2)

def readTyAux : Nat → List Char → Ty × List Char
  | 0, cs => (.bool, cs)
  | fuel + 1, cs =>
    have p1 := readNat cs
    have tag := p1.1
    have cs1 := p1.2
    if tag < 4 then
      if tag == 0 then (.bool, cs1)
      else if tag == 1 then (i8, cs1)
      else if tag == 2 then (i16, cs1)
      else (i32, cs1)
    else if tag == 4 then (i64, cs1)
    else if tag == 5 then have p2 := readNat cs1; (.bits p2.1, p2.2)
    else if tag == 6 then have p2 := readFmt cs1; (.float p2.1, p2.2)
    else
      have p2 := readTyAux fuel cs1
      have p3 := readTyAux fuel p2.2
      (.pair p2.1 p3.1, p3.2)

@[noinline] def readTy (cs : List Char) : Ty × List Char :=
  readTyAux 16 cs

def readTyListAux : Nat → List Ty → List Char → List Ty × List Char
  | 0, acc, cs => (acc.reverse, cs)
  | k + 1, acc, cs =>
    have p1 := readTy cs
    readTyListAux k (p1.1 :: acc) p1.2

@[noinline] def readTyList (cs : List Char) : List Ty × List Char :=
  have p1 := readNat cs
  readTyListAux p1.1 [] p1.2

def readGroupSigAux : Nat → List (List Ty) → List Char → List (List Ty) × List Char
  | 0, acc, cs => (acc.reverse, cs)
  | k + 1, acc, cs =>
    have p1 := readTyList cs
    readGroupSigAux k (p1.1 :: acc) p1.2

@[noinline] def readGroupSig (cs : List Char) : List (List Ty) × List Char :=
  have p1 := readNat cs
  readGroupSigAux p1.1 [] p1.2

def readVal : (t : Ty) → List Char → Val t × List Char
  | .bool, cs => have p1 := readNat cs; (p1.1 != 0, p1.2)
  | .bits w, cs => have p1 := readNat cs; (BitVec.ofNat w p1.1, p1.2)
  | .float f, cs => have p1 := readNat cs; (BitVec.ofNat f.width p1.1, p1.2)
  | .pair a b, cs =>
    have p1 := readVal a cs
    have p2 := readVal b p1.2
    ((p1.1, p2.1), p2.2)

@[noinline] def readArg (t : Ty) (cs : List Char) : Arg K t × List Char :=
  have p1 := readNat cs
  if p1.1 % 2 == 0 then
    (.var (p1.1 / 2), p1.2)
  else
    have p2 := readVal t p1.2
    (.imm p2.1, p2.2)

@[noinline] def readArgs : (ts : List Ty) → List Char → Tup (Arg K) ts × List Char
  | [], cs => ((), cs)
  | t :: ts, cs =>
    have p1 := readArg t cs
    have p2 := readArgs ts p1.2
    ((p1.1, p2.1), p2.2)

@[noinline] def decodeCmpOp (tag : Nat) : CmpOp :=
  if tag < 5 then
    if tag < 2 then if tag == 0 then .eq else .ne
    else if tag == 2 then .ult else if tag == 3 then .ule else .ugt
  else if tag < 8 then
    if tag == 5 then .uge else if tag == 6 then .slt else .sle
  else if tag == 8 then .sgt else .sge

@[noinline] def decodeFCmpOp (tag : Nat) : FCmpOp :=
  if tag < 4 then
    if tag < 2 then if tag == 0 then .eq else .ne
    else if tag == 2 then .lt else .le
  else if tag < 6 then
    if tag == 4 then .gt else .ge
  else if tag == 6 then .ord else .uno

@[noinline] def readTy1Op (mk : ∀ t, OpCode [t] [t]) (cs : List Char) :
    ((ts : List Ty) × Op K ts) × List Char :=
  have p1 := readTy cs
  have p2 := readArgs [p1.1] p1.2
  (⟨[p1.1], ⟨mk p1.1, p2.1⟩⟩, p2.2)

@[noinline] def readTy2Op (mk : ∀ t, OpCode [t, t] [t]) (cs : List Char) :
    ((ts : List Ty) × Op K ts) × List Char :=
  have p1 := readTy cs
  have p2 := readArgs [p1.1, p1.1] p1.2
  (⟨[p1.1], ⟨mk p1.1, p2.1⟩⟩, p2.2)

@[noinline] def readNat1Op (mk : ∀ n, OpCode [.bits n] [.bits n]) (cs : List Char) :
    ((ts : List Ty) × Op K ts) × List Char :=
  have p1 := readNat cs
  have p2 := readArgs [.bits p1.1] p1.2
  (⟨[.bits p1.1], ⟨mk p1.1, p2.1⟩⟩, p2.2)

@[noinline] def readNatBinOp (mk : ∀ n, OpCode [.bits n, .bits n] [.bits n]) (cs : List Char) :
    ((ts : List Ty) × Op K ts) × List Char :=
  have p1 := readNat cs
  have p2 := readArgs [.bits p1.1, .bits p1.1] p1.2
  (⟨[.bits p1.1], ⟨mk p1.1, p2.1⟩⟩, p2.2)

@[noinline] def readNat2Op (mk : ∀ m n, OpCode [.bits m] [.bits n]) (cs : List Char) :
    ((ts : List Ty) × Op K ts) × List Char :=
  have p1 := readNat cs
  have p2 := readNat p1.2
  have p3 := readArgs [.bits p1.1] p2.2
  (⟨[.bits p2.1], ⟨mk p1.1 p2.1, p3.1⟩⟩, p3.2)

@[noinline] def decodeTy1Ctor (tag : Nat) : ∀ t, OpCode [t] [t] :=
  if tag == 0 then .copy else if tag == 4 then .neg
  else if tag == 8 then .not else .fneg

@[noinline] def decodeTy2Ctor (tag : Nat) : ∀ t, OpCode [t, t] [t] :=
  if tag < 10 then
    if tag < 5 then if tag == 1 then .add else if tag == 2 then .sub else .mul
    else if tag < 7 then if tag == 5 then .and else .or
    else if tag == 7 then .xor else .shl
  else if tag < 14 then
    if tag < 12 then if tag == 10 then .lshr else .ashr
    else if tag == 12 then .rotl else .rotr
  else if tag < 16 then if tag == 14 then .fadd else .fsub
  else if tag == 16 then .fmul else .fdiv

@[noinline] def decodeOpMid (tag : Nat) (cs1 : List Char) :
    ((ts : List Ty) × Op K ts) × List Char :=
  if tag < 22 then
    readNat1Op (if tag == 19 then .clz else if tag == 20 then .ctz else .popcnt) cs1
  else if tag < 26 then
    have p2 := readNat cs1
    have n := p2.1
    if tag == 22 then
      have p3 := readArgs [.bool] p2.2
      (⟨[.bits n], ⟨.ofBool n, p3.1⟩⟩, p3.2)
    else if tag < 25 then
      have p3 := readArgs [.bits n, .bits n, .bool] p2.2
      (⟨[.bits n, .bool], ⟨if tag == 23 then .addc n else .subb n, p3.1⟩⟩, p3.2)
    else
      have p3 := readArgs [.bits n, .bits n] p2.2
      (⟨[.bits n, .bits n], ⟨.umulw n, p3.1⟩⟩, p3.2)
  else if tag < 30 then
    readNatBinOp
      (if tag < 28 then if tag == 26 then .udiv else .sdiv
       else if tag == 28 then .urem else .srem) cs1
  else
    readNat2Op (if tag == 30 then .zext else if tag == 31 then .sext else .trunc) cs1

@[noinline] def decodeOpHi (tag : Nat) (cs1 : List Char) :
    ((ts : List Ty) × Op K ts) × List Char :=
  if tag < 35 then
    have p2 := readNat cs1
    have p3 := readTy p2.2
    have t := p3.1
    have p4 := readArgs [t, t] p3.2
    if tag == 33 then
      (⟨[t.mask], ⟨.cmp (decodeCmpOp p2.1) t t.mask rfl, p4.1⟩⟩, p4.2)
    else
      (⟨[t.mask], ⟨.fcmp (decodeFCmpOp p2.1) t t.mask rfl, p4.1⟩⟩, p4.2)
  else if tag == 35 then
    have p2 := readTy cs1
    have t := p2.1
    have p3 := readTy p2.2
    have u := p3.1
    have p4 := readArgs [t] p3.2
    if h : t.size = u.size then
      (⟨[u], ⟨.bitcast t u h, p4.1⟩⟩, p4.2)
    else
      (⟨[], ⟨.prefetch .t0, (.imm 0#64, ())⟩⟩, p4.2)
  else if tag < 38 then
    have p2 := readFmt cs1
    have p3 := readNat p2.2
    have p4 := readArgs [.float p2.1] p3.2
    (⟨[.bits p3.1], ⟨if tag == 36 then .fptoui p2.1 p3.1 else .fptosi p2.1 p3.1, p4.1⟩⟩, p4.2)
  else if tag < 40 then
    have p2 := readNat cs1
    have p3 := readFmt p2.2
    have p4 := readArgs [.bits p2.1] p3.2
    (⟨[.float p3.1], ⟨if tag == 38 then .uitofp p2.1 p3.1 else .sitofp p2.1 p3.1, p4.1⟩⟩, p4.2)
  else
    have p2 := readNat cs1
    have p3 := readArgs [i64] p2.2
    (⟨[], ⟨.prefetch (if p2.1 == 0 then .t0 else .t1), p3.1⟩⟩, p3.2)

@[noinline] def decodeOp (cs : List Char) : ((ts : List Ty) × Op K ts) × List Char :=
  have p1 := readNat cs
  have tag := p1.1
  if tag < 19 then
    if tag == 0 || tag == 4 || tag == 8 || tag == 18 then
      readTy1Op (decodeTy1Ctor tag) p1.2
    else
      readTy2Op (decodeTy2Ctor tag) p1.2
  else if tag < 33 then
    decodeOpMid tag p1.2
  else
    decodeOpHi tag p1.2

inductive FlatStep : Type
  | let_ {ts : List Ty} (op : Op K ts)
  | load (t : Ty) (a : Arg K i64)
  | store (t : Ty) (v : Arg K t) (a : Arg K i64)
  | call (f : Sym) (as bs : List Ty) (args : Tup (Arg K) as)
  | callTable (tbl : CallTable) (as bs : List Ty) (idx : Arg K i32) (args : Tup (Arg K) as)
  | roAddr (sym : Sym)
  | fnAddr (sym : Sym)
  | callInd (fn : Arg K i64) (as bs : List Ty) (args : Tup (Arg K) as)

def FlatStep.apply {rs : List Ty} (k : TFlat rs) (st : FlatStep) : TFlat rs :=
  FlatStep.casesOn st
    (fun op => .let_ op k)
    (fun t a => .load t a k)
    (fun _ v a => .store v a k)
    (fun f _ bs args => .call f bs args k)
    (fun tbl _ bs idx args => .callTable tbl bs idx args k)
    (fun sym => .roAddr sym k)
    (fun sym => .fnAddr sym k)
    (fun fn _ bs args => .callInd fn bs args k)

@[noinline] def decodeStep (cs : List Char) : FlatStep × List Char :=
  have p1 := readNat cs
  have tag := p1.1
  have cs1 := p1.2
  if tag < 4 then
    if tag < 2 then
      if tag == 0 then
        have p2 := decodeOp cs1
        (.let_ p2.1.2, p2.2)
      else
        have p2 := readTy cs1
        have p3 := readArg i64 p2.2
        (.load p2.1 p3.1, p3.2)
    else if tag == 2 then
      have p2 := readTy cs1
      have p3 := readArg p2.1 p2.2
      have p4 := readArg i64 p3.2
      (.store p2.1 p3.1 p4.1, p4.2)
    else
      have p2 := readSym cs1
      have p3 := readTyList p2.2
      have p4 := readTyList p3.2
      have p5 := readArgs p3.1 p4.2
      (.call p2.1 p3.1 p4.1 p5.1, p5.2)
  else if tag < 6 then
    if tag == 4 then
      have p2 := readSym cs1
      have p3 := readSymList p2.2
      have p4 := readTyList p3.2
      have p5 := readTyList p4.2
      have p6 := readArg i32 p5.2
      have p7 := readArgs p4.1 p6.2
      (.callTable ⟨p2.1, p3.1⟩ p4.1 p5.1 p6.1 p7.1, p7.2)
    else
      have p2 := readSym cs1
      (.roAddr p2.1, p2.2)
  else if tag == 6 then
    have p2 := readSym cs1
    (.fnAddr p2.1, p2.2)
  else
    have p2 := readTyList cs1
    have p3 := readTyList p2.2
    have p4 := readArg i64 p3.2
    have p5 := readArgs p2.1 p4.2
    (.callInd p4.1 p2.1 p3.1 p5.1, p5.2)

def decodeSteps : Nat → List FlatStep → List Char → List FlatStep × List Char
  | 0, acc, cs => (acc, cs)
  | k + 1, acc, cs =>
    have p1 := decodeStep cs
    decodeSteps k (p1.1 :: acc) p1.2

def decodeBlocks {rs : List Ty} (dec : List Char → TFlat rs × List Char) :
    (s : List (List Ty)) → List Char → TBlocks rs s × List Char
  | [], cIn => (.nil, cIn)
  | ts :: rest, cIn =>
    have p1 := dec cIn
    have p2 := decodeBlocks dec rest p1.2
    (.cons (ts := ts) p1.1 p2.1, p2.2)

def decodeTFlat : Nat → (rs : List Ty) → List Char → TFlat rs × List Char
  | 0, _, cs => (.hlt, cs)
  | fuel + 1, rs, cs =>
    have p1 := readNat cs
    have p2 := decodeSteps p1.1 [] p1.2
    have p3 := readNat p2.2
    have termTag := p3.1
    have cs3 := p3.2
    have res : TFlat rs × List Char :=
      if termTag < 3 then
        if termTag == 0 then
          have p4 := readArgs rs cs3
          (.ret p4.1, p4.2)
        else if termTag == 1 then
          have p4 := readTyList cs3
          have p5 := readNat p4.2
          have p6 := readArgs p4.1 p5.2
          (.jump (ts := p4.1) p5.1 p6.1, p6.2)
        else
          have p4 := readSym cs3
          have p5 := readTyList p4.2
          have p6 := readArgs p5.1 p5.2
          (.exit p4.1 (as := p5.1) p6.1, p6.2)
      else if termTag == 3 then (.hlt, cs3)
      else if termTag == 4 then
        have p4 := readArg .bool cs3
        have p5 := decodeTFlat fuel rs p4.2
        have p6 := decodeTFlat fuel rs p5.2
        (.jnz p4.1 p5.1 p6.1, p6.2)
      else
        have p4 := readGroupSig cs3
        have p5 := decodeBlocks (decodeTFlat fuel rs) p4.1 p4.2
        have p6 := decodeTFlat fuel rs p5.2
        (.group (sig := p4.1) p5.1 p6.1, p6.2)
    (p2.1.foldl FlatStep.apply res.1, res.2)

end C0TFlatCodec

/-- Decode a compact ASCII-64 `TFlat rs` literal in `O(|s|)` tail-recursive steps (`<= std3`). -/
def c0_decode_tflat (rs : List Ty) (fuel : Nat) (s : String) : TFlat rs :=
  (C0TFlatCodec.decodeTFlat fuel rs s.toList).1

end

public section

/-- Immediate `O(1)` `Func.Wf` proof for `c0_denote_func as tf` (`0` kernel `denote` unfolding). -/
theorem c0_wf_denote_func (as : List Ty) {rs : List Ty} (tf : TFlat rs) :
    Func.Wf (c0_denote_func as tf) :=
  c0_wf_of_denote tf rfl

/-- `O(1)` `Func.Wf` proof for a compact-decoded `c0_denote_func` definition. -/
theorem c0_wf_decode_func (as rs : List Ty) (fuel : Nat) (s : String) :
    Func.Wf (c0_denote_func as (c0_decode_tflat rs fuel s)) :=
  c0_wf_denote_func as (c0_decode_tflat rs fuel s)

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

end

/-! ## 2. Kernel `Eq.refl` Tactic, Direct `LFn → TFlat` `Expr` Builder & Postlude Elaborators -/

meta section
set_option compiler.reuse false
open Lean Elab Command Tactic Meta
open LeanQbe.T.Notation

@[noinline] private def failMeta {α : Type} (msg : MessageData) : MetaM α := do
  throw (.error (← getRef) (← addMessageContext msg))

@[noinline] private def failCmd {α : Type} (msg : MessageData) : CommandElabM α := do
  throw (.error (← getRef) msg)

@[noinline] private def instExprMeta (e : Lean.Expr) : MetaM Lean.Expr := do
  if !e.hasMVar then return e
  let (e', mctx') := Lean.instantiateMVarsCore (← getMCtx) e
  modify fun s => { s with mctx := mctx' }
  return e'

@[noinline] private def assignMVMeta (m : MVarId) (e : Lean.Expr) : MetaM Unit :=
  modify fun s => { s with mctx := Lean.assignExp s.mctx m e }

/-- Close `lhs = rhs` with `Eq.refl lhs`, checked solely by the Lean kernel (skipping
elaborator `isDefEq` on large PHOAS terms). -/
public meta def elabKernelRfl (tag : String := "c0_kernel_rfl") : TacticM Unit := do
  let goal ← getMainGoal
  let tgt ← instExprMeta (← goal.getType)
  let some (α, lhs, rhs) := tgt.eq?
    | failMeta m!"{tag}: goal is not an equality{indentExpr tgt}"
  if lhs.hasExprMVar || rhs.hasExprMVar then
    failMeta m!"{tag}: goal still contains metavariables{indentExpr tgt}"
  let u ← getLevel α
  assignMVMeta goal (mkApp2 (mkConst ``Eq.refl [u]) α lhs)
  replaceMainGoal []

public meta section
scoped elab "c0_kernel_rfl" : tactic =>
  elabKernelRfl "c0_kernel_rfl"
end

/-- `O(1)` hash-indexed de Bruijn level map for `LFn → TFlat` `Lean.Expr` construction. -/
private structure FastTFlatCtx where
  vdepth : Nat := 0
  ldepth : Nat := 0
  vars : Std.HashMap Nat (Nat × Ty) := {}
  lbls : Std.HashMap Nat (Nat × List Ty) := {}

@[noinline] private def FastTFlatCtx.pushVar (c : FastTFlatCtx) (lv : LVar) : FastTFlatCtx :=
  { c with vdepth := c.vdepth + 1, vars := c.vars.insert lv.id (c.vdepth, lv.ty) }

@[noinline] private def FastTFlatCtx.pushVars (c : FastTFlatCtx) (lvs : List LVar) :
    FastTFlatCtx :=
  lvs.foldl FastTFlatCtx.pushVar c

@[noinline] private def FastTFlatCtx.pushLbl (c : FastTFlatCtx) (lid : Nat) (ts : List Ty) :
    FastTFlatCtx :=
  { c with ldepth := c.ldepth + 1, lbls := c.lbls.insert lid (c.ldepth, ts) }

@[noinline] private def FastTFlatCtx.pushBlockLbls (c : FastTFlatCtx)
    (blocks : List (Nat × List LVar × LExpr)) : FastTFlatCtx :=
  blocks.foldl (fun acc (lid, ps, _) => acc.pushLbl lid (ps.map (·.ty))) c

@[noinline] private def FastTFlatCtx.getVar? (c : FastTFlatCtx) (id : Nat) : Option (Nat × Ty) :=
  c.vars.get? id

@[noinline] private def FastTFlatCtx.getLbl? (c : FastTFlatCtx) (lid : Nat) :
    Option (Nat × List Ty) :=
  c.lbls.get? lid

@[noinline] private def tyListLit (ts : List Ty) : Lean.Expr :=
  listLit tyConst (ts.map tyToExpr)

@[noinline] private def argKApp : Lean.Expr :=
  mkApp (Lean.mkConst ``LeanQbe.T.Arg) (Lean.mkConst ``LeanQbe.T.K)

@[noinline] private def flatArgToExpr (c : FastTFlatCtx) (t : Ty) :
    LArg → Except String Lean.Expr
  | .var id t' => do
    if t' != t then throw s!"lFnToTFlatExpr: var {id} type mismatch"
    let some (lvl, tv) := c.getVar? id | throw s!"lFnToTFlatExpr: unbound var {id}"
    if tv != t then throw s!"lFnToTFlatExpr: var {id} scope type mismatch"
    pure <| mkApp3 (Lean.mkConst ``LeanQbe.T.Arg.var) (Lean.mkConst ``LeanQbe.T.K)
      (tyToExpr t) (mkNatLit (c.vdepth - 1 - lvl))
  | .imm t' v => do
    if h : t' = t then
      pure <| mkApp3 (Lean.mkConst ``LeanQbe.T.Arg.imm) (Lean.mkConst ``LeanQbe.T.K)
        (tyToExpr t) (valToExpr t (h ▸ v))
    else throw "lFnToTFlatExpr: imm type mismatch"

@[noinline] private def flatArgsToTupExpr (c : FastTFlatCtx) (ts : List Ty) (args : List LArg) :
    Except String Lean.Expr := do
  if ts.length != args.length then throw "lFnToTFlatExpr: arity mismatch"
  let tys := ts.map tyToExpr
  let rec go : List Ty → List LArg → List Lean.Expr → Except String (List Lean.Expr)
    | t :: ts', a :: as', acc => do go ts' as' ((← flatArgToExpr c t a) :: acc)
    | _, _, acc => pure acc.reverse
  let vals ← go ts args []
  pure (mkTupElemsFast tyConst argKApp tys vals)

mutual
private def lExprToTFlatExpr (c : FastTFlatCtx) (rs : List Ty) (rsE : Lean.Expr) :
    LExpr → Except String Lean.Expr
  | .let_ op binders k => do
    let tsE := tyListLit op.rs
    let sigE := tyListLit op.sig
    let codeE ← opCodeToExpr op.code
    let argsE ← flatArgsToTupExpr c op.sig op.args
    let opE := mkAppN (Lean.mkConst ``LeanQbe.T.Op.mk)
      #[Lean.mkConst ``LeanQbe.T.K, tsE, sigE, codeE, argsE]
    let kE ← lExprToTFlatExpr (c.pushVars binders) rs rsE k
    pure <| mkApp4 (Lean.mkConst ``LeanQbe.T.TFlat.let_) rsE tsE opE kE
  | .roAddr sym binder k => do
    if binder.ty != i64 then throw s!"lFnToTFlatExpr: roAddr binder {binder.id} must have type i64"
    let kE ← lExprToTFlatExpr (c.pushVar binder) rs rsE k
    pure <| mkApp3 (Lean.mkConst ``LeanQbe.T.TFlat.roAddr) rsE (mkStrLit sym) kE
  | .fnAddr sym binder k => do
    if binder.ty != i64 then throw s!"lFnToTFlatExpr: fnAddr binder {binder.id} must have type i64"
    let kE ← lExprToTFlatExpr (c.pushVar binder) rs rsE k
    pure <| mkApp3 (Lean.mkConst ``LeanQbe.T.TFlat.fnAddr) rsE (mkStrLit sym) kE
  | .callInd as bs fp args binders k => do
    let fpE ← flatArgToExpr c i64 fp
    let asE := tyListLit as
    let bsE := tyListLit bs
    let argsE ← flatArgsToTupExpr c as args
    let kE ← lExprToTFlatExpr (c.pushVars binders) rs rsE k
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.TFlat.callInd) #[rsE, fpE, asE, bsE, argsE, kE]
  | .load t addr binder k => do
    let addrE ← flatArgToExpr c i64 addr
    let kE ← lExprToTFlatExpr (c.pushVar binder) rs rsE k
    pure <| mkApp4 (Lean.mkConst ``LeanQbe.T.TFlat.load) rsE (tyToExpr t) addrE kE
  | .store t val addr k => do
    let valE ← flatArgToExpr c t val
    let addrE ← flatArgToExpr c i64 addr
    let kE ← lExprToTFlatExpr c rs rsE k
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.TFlat.store) #[rsE, tyToExpr t, valE, addrE, kE]
  | .call f as bs args binders k => do
    let asE := tyListLit as
    let bsE := tyListLit bs
    let argsE ← flatArgsToTupExpr c as args
    let kE ← lExprToTFlatExpr (c.pushVars binders) rs rsE k
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.TFlat.call)
      #[rsE, mkStrLit f, asE, bsE, argsE, kE, Lean.mkConst ``LeanQbe.T.InlineHint.auto]
  | .callTable tbl as bs idx args binders k => do
    let tblE := mkApp2 (Lean.mkConst ``LeanQbe.T.CallTable.mk)
      (mkStrLit tbl.name)
      (listLit (Lean.mkConst ``LeanQbe.T.Sym) (tbl.targets.map mkStrLit))
    let asE := tyListLit as
    let bsE := tyListLit bs
    let idxE ← flatArgToExpr c i32 idx
    let argsE ← flatArgsToTupExpr c as args
    let kE ← lExprToTFlatExpr (c.pushVars binders) rs rsE k
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.TFlat.callTable)
      #[rsE, tblE, asE, bsE, idxE, argsE, kE]
  | .stackalloc size align ptr doneLbl outs body k => do
    if ptr.ty != i64 then
      throw s!"lFnToTFlatExpr: stackalloc ptr {ptr.id} must be i64"
    let ts := outs.map (·.ty)
    let tsE := tyListLit ts
    let cBody := ({ (c.pushVar ptr) with ldepth := 0, lbls := {} }).pushLbl doneLbl ts
    let bodyE ← lExprToTFlatExpr cBody rs rsE body
    let kE ← lExprToTFlatExpr (c.pushVars outs) rs rsE k
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.TFlat.stackalloc)
      #[rsE, mkNatLit size, mkNatLit align, tsE, bodyE, kE]
  | .jnz cond t e => do
    let condE ← flatArgToExpr c .bool cond
    let tE ← lExprToTFlatExpr c rs rsE t
    let eE ← lExprToTFlatExpr c rs rsE e
    pure <| mkApp4 (Lean.mkConst ``LeanQbe.T.TFlat.jnz) rsE condE tE eE
  | .jump lid ts args => do
    let some (lvl, ts') := c.getLbl? lid | throw s!"lFnToTFlatExpr: unbound label {lid}"
    if ts' != ts then throw s!"lFnToTFlatExpr: label {lid} sig mismatch"
    let argsE ← flatArgsToTupExpr c ts args
    pure <| mkApp4 (Lean.mkConst ``LeanQbe.T.TFlat.jump) rsE (tyListLit ts)
      (mkNatLit (c.ldepth - 1 - lvl)) argsE
  | .ret rs' args => do
    if rs' != rs then throw "lFnToTFlatExpr: return sig mismatch"
    let argsE ← flatArgsToTupExpr c rs args
    pure <| mkApp2 (Lean.mkConst ``LeanQbe.T.TFlat.ret) rsE argsE
  | .exit f as args => do
    let argsE ← flatArgsToTupExpr c as args
    pure <| mkApp4 (Lean.mkConst ``LeanQbe.T.TFlat.exit) rsE (mkStrLit f) (tyListLit as) argsE
  | .hlt =>
    pure <| mkApp (Lean.mkConst ``LeanQbe.T.TFlat.hlt) rsE
  | .group blocks k => do
    let c' := c.pushBlockLbls blocks
    let (sigE, bodiesE) ← mkTBlocksExpr c' rs rsE blocks
    let kE ← lExprToTFlatExpr c' rs rsE k
    pure <| mkApp4 (Lean.mkConst ``LeanQbe.T.TFlat.group) rsE sigE bodiesE kE

private def mkTBlocksExpr (c : FastTFlatCtx) (rs : List Ty) (rsE : Lean.Expr) :
    List (Nat × List LVar × LExpr) → Except String (Lean.Expr × Lean.Expr)
  | [] =>
    pure (mkApp (Lean.mkConst ``List.nil [.zero]) listTyConst,
      mkApp (Lean.mkConst ``LeanQbe.T.TBlocks.nil) rsE)
  | (_, ps, body) :: rest => do
    let tsE := tyListLit (ps.map (·.ty))
    let bE ← lExprToTFlatExpr (c.pushVars ps) rs rsE body
    let (restSigE, bsE) ← mkTBlocksExpr c rs rsE rest
    let fullSigE := mkApp3 (Lean.mkConst ``List.cons [.zero]) listTyConst tsE restSigE
    let consE := mkAppN (Lean.mkConst ``LeanQbe.T.TBlocks.cons) #[rsE, tsE, restSigE, bE, bsE]
    pure (fullSigE, consE)
end

/-- Build `(asExpr, rsExpr)` (`List Ty` literals) directly from lowered `LFn`. -/
public meta def lFnSigExprs (lfn : LFn) : Lean.Expr × Lean.Expr :=
  (tyListLit (lfn.params.map (·.ty)), tyListLit lfn.rs)

/-- Build a `Lean.Expr` of type `TFlat lfn.rs` directly from lowered `LFn` in `O(|lfn|)`. -/
public meta def lFnToTFlatExpr (lfn : LFn) : Except String Lean.Expr :=
  let c0 := ({} : FastTFlatCtx).pushVars lfn.params
  let rsE := tyListLit lfn.rs
  lExprToTFlatExpr c0 lfn.rs rsE lfn.body

/-! ### Meta Encoder for `c0_decode_tflat` (`LFn → (fuel : Nat) × (blob : String)`) -/

private def pushNatGo (buf : String) (n : Nat) : Nat → String
  | 0 => buf.push (Char.ofNat (48 + n % 32))
  | r + 1 =>
    let lo := n % 32
    let hi := n / 32
    if hi == 0 then buf.push (Char.ofNat (48 + lo))
    else pushNatGo (buf.push (Char.ofNat (48 + 32 + lo))) hi r

@[noinline] private def pushNat (buf : String) (n : Nat) : String :=
  pushNatGo buf n 28

@[noinline] private def pushSym (buf : String) (s : String) : String :=
  pushNat buf s.toList.length ++ s

@[noinline] private def pushSymList (buf : String) (ss : List String) : String :=
  ss.foldl pushSym (pushNat buf ss.length)

private def pushFmt (buf : String) : Fmt → String
  | .h => pushNat buf 0 | .s => pushNat buf 1 | .d => pushNat buf 2 | .q => pushNat buf 3

private def pushTy (buf : String) : Ty → String
  | .bool => pushNat buf 0
  | .bits 8 => pushNat buf 1
  | .bits 16 => pushNat buf 2
  | .bits 32 => pushNat buf 3
  | .bits 64 => pushNat buf 4
  | .bits w => pushNat (pushNat buf 5) w
  | .float f => pushFmt (pushNat buf 6) f
  | .pair a b => pushTy (pushTy (pushNat buf 7) a) b

@[noinline] private def pushTyList (buf : String) (ts : List Ty) : String :=
  ts.foldl pushTy (pushNat buf ts.length)

private def pushVal (buf : String) : (t : Ty) → Val t → String
  | .bool, b => pushNat buf (if b then 1 else 0)
  | .bits _, v => pushNat buf v.toNat
  | .float _, v => pushNat buf v.toNat
  | .pair a b, (va, vb) => pushVal (pushVal buf a va) b vb

@[noinline] private def pushArg (c : FastTFlatCtx) (buf : String) (t : Ty) :
    LArg → Except String String
  | .var id t' => do
    if t' != t then throw s!"encodeLFnTFlat: var {id} type mismatch"
    let some (lvl, tv) := c.getVar? id | throw s!"encodeLFnTFlat: unbound var {id}"
    if tv != t then throw s!"encodeLFnTFlat: var {id} scope type mismatch"
    pure (pushNat buf ((c.vdepth - 1 - lvl) * 2))
  | .imm t' v =>
    if h : t' = t then
      pure (pushVal (pushNat buf 1) t (h ▸ v))
    else throw "encodeLFnTFlat: imm type mismatch"

@[noinline] private def pushArgs (c : FastTFlatCtx) (buf : String) (ts : List Ty)
    (args : List LArg) : Except String String := do
  if ts.length != args.length then throw "encodeLFnTFlat: arity mismatch"
  let rec go : List Ty → List LArg → String → Except String String
    | t :: ts', a :: as', b => do go ts' as' (← pushArg c b t a)
    | _, _, b => pure b
  go ts args buf

private def encodeCmpOpIdx : CmpOp → Nat
  | .eq => 0 | .ne => 1 | .ult => 2 | .ule => 3 | .ugt => 4
  | .uge => 5 | .slt => 6 | .sle => 7 | .sgt => 8 | .sge => 9

private def encodeFCmpOpIdx : FCmpOp → Nat
  | .eq => 0 | .ne => 1 | .lt => 2 | .le => 3
  | .gt => 4 | .ge => 5 | .ord => 6 | .uno => 7

@[noinline] private def pushTagTy (buf : String) (tag : Nat) (t : Ty) : Except String String :=
  pure (pushTy (pushNat buf tag) t)

@[noinline] private def pushTagNat (buf : String) (tag n : Nat) : Except String String :=
  pure (pushNat (pushNat buf tag) n)

@[noinline] private def pushTagNat2 (buf : String) (tag m n : Nat) : Except String String :=
  pure (pushNat (pushNat (pushNat buf tag) m) n)

@[noinline] private def pushOpCode {sig rs : List Ty} (buf : String) :
    OpCode sig rs → Except String String
  | .copy t => pushTagTy buf 0 t
  | .add t => pushTagTy buf 1 t
  | .sub t => pushTagTy buf 2 t
  | .mul t => pushTagTy buf 3 t
  | .neg t => pushTagTy buf 4 t
  | .and t => pushTagTy buf 5 t
  | .or t => pushTagTy buf 6 t
  | .xor t => pushTagTy buf 7 t
  | .not t => pushTagTy buf 8 t
  | .shl t => pushTagTy buf 9 t
  | .lshr t => pushTagTy buf 10 t
  | .ashr t => pushTagTy buf 11 t
  | .rotl t => pushTagTy buf 12 t
  | .rotr t => pushTagTy buf 13 t
  | .fadd t => pushTagTy buf 14 t
  | .fsub t => pushTagTy buf 15 t
  | .fmul t => pushTagTy buf 16 t
  | .fdiv t => pushTagTy buf 17 t
  | .fneg t => pushTagTy buf 18 t
  | .clz n => pushTagNat buf 19 n
  | .ctz n => pushTagNat buf 20 n
  | .popcnt n => pushTagNat buf 21 n
  | .ofBool n => pushTagNat buf 22 n
  | .addc n => pushTagNat buf 23 n
  | .subb n => pushTagNat buf 24 n
  | .umulw n => pushTagNat buf 25 n
  | .udiv n => pushTagNat buf 26 n
  | .sdiv n => pushTagNat buf 27 n
  | .urem n => pushTagNat buf 28 n
  | .srem n => pushTagNat buf 29 n
  | .zext m n => pushTagNat2 buf 30 m n
  | .sext m n => pushTagNat2 buf 31 m n
  | .trunc m n => pushTagNat2 buf 32 m n
  | .cmp o t m _ =>
    if m == t.mask then pure (pushTy (pushNat (pushNat buf 33) (encodeCmpOpIdx o)) t)
    else throw "encodeLFnTFlat: non-canonical cmp mask"
  | .fcmp o t m _ =>
    if m == t.mask then pure (pushTy (pushNat (pushNat buf 34) (encodeFCmpOpIdx o)) t)
    else throw "encodeLFnTFlat: non-canonical fcmp mask"
  | .bitcast t u _ => pure (pushTy (pushTy (pushNat buf 35) t) u)
  | .fptoui f n => pure (pushNat (pushFmt (pushNat buf 36) f) n)
  | .fptosi f n => pure (pushNat (pushFmt (pushNat buf 37) f) n)
  | .uitofp n f => pure (pushFmt (pushNat (pushNat buf 38) n) f)
  | .sitofp n f => pure (pushFmt (pushNat (pushNat buf 39) n) f)
  | .prefetch .t0 => pushTagNat buf 40 0
  | .prefetch .t1 => pushTagNat buf 40 1
  | _ => throw "encodeLFnTFlat: unsupported OpCode"

private def countLinearSteps (acc : Nat) : LExpr → Nat
  | .let_ _ _ k | .load _ _ _ k | .store _ _ _ k | .call _ _ _ _ _ k
  | .callTable _ _ _ _ _ _ k | .roAddr _ _ k | .fnAddr _ _ k | .callInd _ _ _ _ _ k =>
    countLinearSteps (acc + 1) k
  | _ => acc

private def encodeLinearSteps (c : FastTFlatCtx) (buf : String) :
    LExpr → Except String (FastTFlatCtx × String × LExpr)
  | .let_ op binders k => do
    let b1 ← pushOpCode (pushNat buf 0) op.code
    let b2 ← pushArgs c b1 op.sig op.args
    encodeLinearSteps (c.pushVars binders) b2 k
  | .load t addr binder k => do
    let b1 ← pushArg c (pushTy (pushNat buf 1) t) i64 addr
    encodeLinearSteps (c.pushVar binder) b1 k
  | .store t val addr k => do
    let b1 ← pushArg c (pushTy (pushNat buf 2) t) t val
    let b2 ← pushArg c b1 i64 addr
    encodeLinearSteps c b2 k
  | .call f as bs args binders k => do
    let b1 := pushTyList (pushTyList (pushSym (pushNat buf 3) f) as) bs
    let b2 ← pushArgs c b1 as args
    encodeLinearSteps (c.pushVars binders) b2 k
  | .callTable tbl as bs idx args binders k => do
    let b0 := pushSymList (pushSym (pushNat buf 4) tbl.name) tbl.targets
    let b1 := pushTyList (pushTyList b0 as) bs
    let b2 ← pushArg c b1 i32 idx
    let b3 ← pushArgs c b2 as args
    encodeLinearSteps (c.pushVars binders) b3 k
  | .roAddr sym binder k => do
    if binder.ty != i64 then throw s!"encodeLFnTFlat: roAddr binder {binder.id} must have type i64"
    encodeLinearSteps (c.pushVar binder) (pushSym (pushNat buf 5) sym) k
  | .fnAddr sym binder k => do
    if binder.ty != i64 then throw s!"encodeLFnTFlat: fnAddr binder {binder.id} must have type i64"
    encodeLinearSteps (c.pushVar binder) (pushSym (pushNat buf 6) sym) k
  | .callInd as bs fp args binders k => do
    let b1 := pushTyList (pushTyList (pushNat buf 7) as) bs
    let b2 ← pushArg c b1 i64 fp
    let b3 ← pushArgs c b2 as args
    encodeLinearSteps (c.pushVars binders) b3 k
  | term => pure (c, buf, term)

mutual
private def lExprDepth : LExpr → Nat
  | .let_ _ _ k | .load _ _ _ k | .store _ _ _ k | .call _ _ _ _ _ k
  | .callTable _ _ _ _ _ _ k | .roAddr _ _ k | .fnAddr _ _ k | .callInd _ _ _ _ _ k =>
    lExprDepth k
  | .jnz _ t e => Nat.max (lExprDepth t) (lExprDepth e) + 1
  | .group bs k => Nat.max (lBlocksDepth bs) (lExprDepth k) + 1
  | .stackalloc _ _ _ _ _ b k => Nat.max (lExprDepth b) (lExprDepth k) + 1
  | _ => 1

private def lBlocksDepth : List (Nat × List LVar × LExpr) → Nat
  | [] => 0
  | (_, _, b) :: rest => Nat.max (lExprDepth b) (lBlocksDepth rest)
end

private def encodeBlocksGo (c' : FastTFlatCtx) (rs : List Ty) (fuel : Nat)
    (enc : FastTFlatCtx → List Ty → String → LExpr → Except String (Nat × String))
    (curBuf : String) (maxSub : Nat) :
    List (Nat × List LVar × LExpr) → Except String (Nat × String)
  | [] => pure (maxSub, curBuf)
  | (_, ps, body) :: rest => do
    let (fb, bNext) ← enc (c'.pushVars ps) rs curBuf body
    encodeBlocksGo c' rs fuel enc bNext (Nat.max maxSub fb) rest

private def encodeBlockGo (c : FastTFlatCtx) (rs : List Ty) (buf : String) (e : LExpr) :
    Nat → Except String (Nat × String)
  | 0 => throw "encodeLFnTFlat: depth limit exceeded"
  | fuel + 1 => do
    let nSteps := countLinearSteps 0 e
    let (cTerm, buf1, term) ← encodeLinearSteps c (pushNat buf nSteps) e
    match term with
    | .ret rs' args =>
      if rs' != rs then throw "encodeLFnTFlat: return sig mismatch"
      let buf2 ← pushArgs cTerm (pushNat buf1 0) rs args
      pure (1, buf2)
    | .jump lid ts args =>
      let some (lvl, ts') := cTerm.getLbl? lid | throw s!"encodeLFnTFlat: unbound label {lid}"
      if ts' != ts then throw s!"encodeLFnTFlat: label {lid} sig mismatch"
      let b2 := pushNat (pushTyList (pushNat buf1 1) ts) (cTerm.ldepth - 1 - lvl)
      let b3 ← pushArgs cTerm b2 ts args
      pure (1, b3)
    | .exit f as args =>
      let b2 := pushTyList (pushSym (pushNat buf1 2) f) as
      let b3 ← pushArgs cTerm b2 as args
      pure (1, b3)
    | .hlt => pure (1, pushNat buf1 3)
    | .jnz cond tBranch eBranch =>
      let b2 ← pushArg cTerm (pushNat buf1 4) .bool cond
      let (ft, b3) ← encodeBlockGo cTerm rs b2 tBranch fuel
      let (fe, b4) ← encodeBlockGo cTerm rs b3 eBranch fuel
      pure (Nat.max ft fe + 1, b4)
    | .group blocks k =>
      let c' := cTerm.pushBlockLbls blocks
      let b2 := blocks.foldl
        (fun acc (_, ps, _) => pushTyList acc (ps.map (·.ty)))
        (pushNat (pushNat buf1 5) blocks.length)
      let (maxSub, curBuf) ←
        encodeBlocksGo c' rs fuel (fun c0 rs0 b0 e0 => encodeBlockGo c0 rs0 b0 e0 fuel) b2 0 blocks
      let (fk, bEnd) ← encodeBlockGo c' rs curBuf k fuel
      pure (Nat.max maxSub fk + 1, bEnd)
    | _ => throw "encodeLFnTFlat: unexpected non-terminator"

/-- Encode lowered `LFn` into `(fuel, ascii64Blob)` for `c0_decode_tflat`. -/
public meta def encodeLFnTFlat (lfn : LFn) : Except String (Nat × String) :=
  let c0 := ({} : FastTFlatCtx).pushVars lfn.params
  encodeBlockGo c0 lfn.rs "" lfn.body (lExprDepth lfn.body + 1)

private def extractFnListConsts (e : Lean.Expr) (acc : Array Name := #[]) :
    Except String (Array Name) :=
  match e with
  | .app (.const ``List.nil _) _ => .ok acc
  | .app (.app (.app (.const ``List.cons _) _) (.const fnNm _)) rest =>
    extractFnListConsts rest (acc.push fnNm)
  | _ => .error s!"expected `List Fn` literal of constants, got {e}"

/-- Configurable theorem names emitted by `elabProjectSrcPostlude` so per-project `HeaderElab`
shims can keep `ProjectElab` private (`import` + `meta import`, zero `public` re-export). -/
public meta structure ProjectWfThms where
  wfOfDenote : Name := ``c0_wf_of_denote
  fnsWfNil   : Name := ``c0_fns_wf_nil
  fnsWfSing  : Name := ``c0_fns_wf_singleton
  fnsWfApp   : Name := ``c0_fns_wf_append

private def buildFnsWfTreeGo (fnType listFnTy : Lean.Expr)
    (entries : Array (Name × Name)) (thms : ProjectWfThms) (lo hi : Nat) :
    Nat → Lean.Expr × Lean.Expr
  | 0 => (mkApp (Lean.mkConst ``List.nil [.one]) fnType, Lean.mkConst thms.fnsWfNil)
  | fuel + 1 =>
    if hi ≤ lo then
      (mkApp (Lean.mkConst ``List.nil [.one]) fnType, Lean.mkConst thms.fnsWfNil)
    else if lo + 1 == hi then
      let (fnName, wfName) := entries[lo]!
      let fnC := Lean.mkConst fnName
      let nilE := mkApp (Lean.mkConst ``List.nil [.one]) fnType
      let singE := mkApp3 (Lean.mkConst ``List.cons [.one]) fnType fnC nilE
      let pf := mkApp2 (Lean.mkConst thms.fnsWfSing) fnC (Lean.mkConst wfName)
      (singE, pf)
    else
      let mid := (lo + hi) / 2
      let (xsE, hxPf) := buildFnsWfTreeGo fnType listFnTy entries thms lo mid fuel
      let (ysE, hyPf) := buildFnsWfTreeGo fnType listFnTy entries thms mid hi fuel
      let rec collectSlice (i : Nat) (acc : List Lean.Expr) : Nat → List Lean.Expr
        | 0 => acc.reverse
        | r + 1 => collectSlice (i + 1) (Lean.mkConst entries[i]!.1 :: acc) r
      let sliceConsts := collectSlice lo [] (hi - lo)
      let zsE := listLit fnType sliceConsts .one
      let eqPf := mkApp2 (Lean.mkConst ``Eq.refl [.succ .one]) listFnTy zsE
      let pf := mkAppN (Lean.mkConst thms.fnsWfApp) #[xsE, ysE, zsE, eqPf, hxPf, hyPf]
      (zsE, pf)

/-- Build a balanced binary `fns_wf` proof tree (`depth ≤ ⌈log₂ N⌉`) over `entries`. -/
public meta def buildFnsWfTree (fnType listFnTy : Lean.Expr)
    (entries : Array (Name × Name)) (lo hi : Nat)
    (thms : ProjectWfThms := {}) : Lean.Expr × Lean.Expr :=
  buildFnsWfTreeGo fnType listFnTy entries thms lo hi (hi - lo + 1)

private def elabPostludeOneFn (tag : String) (wfOfReifyName : Name) (thms : ProjectWfThms)
    (lfnMap : NameMap LFn) (fnName : Name) : TermElabM (Name × Name) := do
  let Name.str pre base := fnName
    | failMeta m!"{tag}: unexpected function name `{fnName}`"
  let bodyName := Name.str pre (base ++ "_body")
  let wfName := Name.str pre (base ++ "_wf")
  let some ci := (← getEnv).find? bodyName
    | failMeta m!"{tag}: missing `{bodyName}`"
  let funcTy := ci.type
  let some (asE, rsE) := funcTy.app2? ``Func
    | failMeta m!"{tag}: `{bodyName}` does not have type `Func as rs`"
  let bodyC := Lean.mkConst bodyName
  let wfTy := mkApp3 (Lean.mkConst ``Func.Wf) asE rsE bodyC
  let u ← getLevel funcTy
  let reflPf := mkApp2 (Lean.mkConst ``Eq.refl [u]) funcTy bodyC
  let wfVal := match lfnMap.find? bodyName >>= (lFnToTFlatExpr · |>.toOption) with
    | some tfExpr =>
      mkAppN (Lean.mkConst thms.wfOfDenote) #[asE, rsE, bodyC, tfExpr, reflPf]
    | none =>
      mkApp4 (Lean.mkConst wfOfReifyName) asE rsE bodyC reflPf
  let (wfTy, wfVal) ← c0ShareCommon (wfTy, wfVal)
  withCurrHeartbeats do
    addDecl <| .thmDecl {
      name := wfName, levelParams := [], type := wfTy, value := wfVal
    }
  return (fnName, wfName)

private def elabPostludeFns (tag : String) (wfOfReifyName : Name) (thms : ProjectWfThms)
    (lfnMap : NameMap LFn) (fnConstNames : Array Name) (i : Nat)
    (acc : Array (Name × Name)) : Nat → TermElabM (Array (Name × Name))
  | 0 => return acc
  | r + 1 => do
    if h : i < fnConstNames.size then
      let entry ← elabPostludeOneFn tag wfOfReifyName thms lfnMap fnConstNames[i]
      elabPostludeFns tag wfOfReifyName thms lfnMap fnConstNames (i + 1) (acc.push entry) r
    else return acc

/-- Emit `@[expose] public def fns` (unless already declared), per-function `public`
`theorem <fn>_wf : Func.Wf <fn>_body` (via `thms.wfOfDenote` with `0` kernel `toTFlat` reification
when cached in `c0LFnExt`, falling back to `wfOfReifyName`), and balanced-tree
`public theorem fns_wf : ∀ f ∈ fns, f.Wf`. -/
public meta def elabProjectSrcPostlude (pfx : Name) (tag : String := "c0_src_postlude!")
    (wfOfReifyName : Name := ``c0_wf_of_reify)
    (thms : ProjectWfThms := {}) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let fnType := Lean.mkConst ``LeanQbe.T.Fn
  let fnsDefName := ns ++ `fns
  let fnsTy := mkApp (Lean.mkConst ``List [.one]) fnType
  let pfxFnsName := ns ++ Name.mkSimple (pfx.toString ++ "_fns")
  let env ← getEnv
  if !env.contains fnsDefName then
    let (fnsTyS, fnsValS) ← c0ShareCommon (fnsTy, Lean.mkConst pfxFnsName)
    liftCoreM <| addExposedDecl fnsDefName fnsTyS fnsValS (forceExpose := true)
  let env ← getEnv
  let some pfxInfo := env.find? pfxFnsName
    | failCmd m!"{tag}: missing `{pfxFnsName}`"
  let some pfxVal := pfxInfo.value?
    | failCmd m!"{tag}: `{pfxFnsName}` has no definition body"
  let fnConstNames ← match extractFnListConsts pfxVal with
    | .ok nms => pure nms
    | .error err => failCmd m!"{tag}: {err}"
  let lfnMap := c0LFnExt.getState env
  liftTermElabM do
    let wfEntries ← elabPostludeFns tag wfOfReifyName thms lfnMap fnConstNames 0
      (Array.mkEmpty fnConstNames.size) fnConstNames.size
    let fnsConst := Lean.mkConst fnsDefName
    let fnsWfTy ← withLocalDeclD `f fnType fun f => do
      let memTy ← mkAppM ``Membership.mem #[fnsConst, f]
      let bodyTy := Lean.mkApp (Lean.mkConst ``Fn.Wf) f
      mkForallFVars #[f] (← mkArrow memTy bodyTy)
    let (_, fnsWfVal) := buildFnsWfTree fnType fnsTy wfEntries 0 wfEntries.size thms
    let (fnsWfTy, fnsWfVal) ← c0ShareCommon (fnsWfTy, fnsWfVal)
    withCurrHeartbeats do
      addDecl <| .thmDecl {
        name := ns ++ `fns_wf, levelParams := [], type := fnsWfTy, value := fnsWfVal
      }

/-- Elaborate an acyclic C0 translation unit into `@[expose] public` `<fn>_body`, `<fn>`, and
`<pfx>_fns` declarations (`forceExpose := true`, `emitModule := false`), optionally emitting the
`fns`, `<fn>_wf`, and `fns_wf` postlude (`0` `@[expose]` on theorems). -/
public meta def elabProjectC0 (pfx : Name) (src : String) (postlude : Bool := false)
    (tag : String := "c0_src_postlude!")
    (wfOfReifyName : Name := ``c0_wf_of_reify)
    (pruneInline : Bool := false)
    (flattenElseIf : Bool := false)
    (balancedSwitch : Bool := true)
    (cyclic : Bool := false)
    (rodataTables : Bool := false)
    (thms : ProjectWfThms := {}) : CommandElabM Unit := do
  elabC0Module (some pfx) src (forceExpose := true) (emitModule := false)
    (pruneInline := pruneInline) (flattenElseIf := flattenElseIf)
    (balancedSwitch := balancedSwitch) (cyclic := cyclic)
    (rodataTables := rodataTables)
  if postlude then
    elabProjectSrcPostlude pfx tag wfOfReifyName thms

end

public section
/-- Prove `Func.Wf f` for a closed concrete function by reification + kernel `rfl`. -/
scoped macro "c0_wf_reify" : tactic =>
  `(tactic| (refine c0_wf_of_reify ?_; c0_kernel_rfl))
end

end LeanQbe.T.Frontend.C0
