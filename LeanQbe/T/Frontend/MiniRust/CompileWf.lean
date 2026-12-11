/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRust.Compile
public import LeanQbe.T.Wf

/-!
# Structural Well-Formedness (`Fn.Wf` & `callsOk`) for MiniRust Compiler (`MiniRust.CompileWf`)

Proves PHOAS parametricity (`LeanQbe.T.Fn.Wf`) and call-graph well-formedness (`Fn.callsOk`)
for every function compiled by `MiniRust.Compile` (`<= std3`, `0` sorry).

Reuses the repeat-signature `lookupRepLabel_mem_zip` and `letOp1_wf`/`letOp2_wf` patterns
from LeanQbe's earlier MIR→QBE work.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRust

open LeanQbe.T (Ty Arg Tup TRel Ctx ArgRel OpRel Wf WfB OpCode Expr Blocks Fn Sym SigEntry i64)

public section

/-! ## 1. Tuple, Label-Lookup, `SVal` & `SEnv` Parametricity Helpers -/

theorem tupSplit_tupAppend {α : Type} {f : α → Type} :
    ∀ {xs ys : List α} (a : Tup f xs) (b : Tup f ys),
      tupSplit xs (tupAppend a b) = (a, b)
  | [], _, (), _ => rfl
  | _ :: _, _, (_, xs), b => by
      dsimp only [tupAppend, tupSplit]
      rw [tupSplit_tupAppend xs b]

theorem tupAppend_vals :
    ∀ {xs ys : List Ty} (a : Tup (Arg LeanQbe.T.Val) xs) (b : Tup (Arg LeanQbe.T.Val) ys),
      LeanQbe.T.vals (tupAppend a b) = tupAppend (LeanQbe.T.vals a) (LeanQbe.T.vals b)
  | [], _, (), _ => rfl
  | _ :: _, _, (_, as), b => by
      dsimp only [tupAppend, LeanQbe.T.vals]
      exact congrArg (Prod.mk _) (tupAppend_vals as b)

private theorem tupAppend_trel {α : Type} {f g : α → Type} {R : ∀ a, f a → g a → Prop}
    {xs ys : List α} {a₁ : Tup f xs} {a₂ : Tup g xs} {b₁ : Tup f ys} {b₂ : Tup g ys}
    (ha : TRel R a₁ a₂) (hb : TRel R b₁ b₂) :
    TRel R (tupAppend a₁ b₁) (tupAppend a₂ b₂) := by
  induction ha with
  | nil => exact hb
  | cons h _ ih => exact .cons h ih

private theorem tupSplit_zip {α : Type} {f g : α → Type} :
    ∀ (xs : List α) {ys : List α} (t₁ : Tup f (xs ++ ys)) (t₂ : Tup g (xs ++ ys)),
      Tup.zip (tupSplit xs t₁).1 (tupSplit xs t₂).1 ++
        Tup.zip (tupSplit xs t₁).2 (tupSplit xs t₂).2 = Tup.zip t₁ t₂
  | [], _, _, _ => rfl
  | _ :: xs, _, (_, r₁), (_, r₂) => by
      dsimp only [tupSplit, Tup.zip, List.cons_append]
      exact congrArg _ (tupSplit_zip xs r₁ r₂)

private theorem lookupRepLabel_mem_zip {L₁ L₂ : List Ty → Type} {ts : List Ty} {D : Ctx L₁ L₂} :
    ∀ (k : Nat) (Js₁ : Tup L₁ (List.replicate k ts)) (Js₂ : Tup L₂ (List.replicate k ts))
      (idx : Nat) (_hsub : ∀ x, x ∈ Tup.zip Js₁ Js₂ → x ∈ D),
      match lookupRepLabel k Js₁ idx, lookupRepLabel k Js₂ idx with
      | some j₁, some j₂ => ⟨ts, j₁, j₂⟩ ∈ D
      | none, none => True
      | _, _ => False
  | 0, (), (), _, _ => trivial
  | _ + 1, (j₁, _), (j₂, _), 0, hsub => hsub ⟨ts, j₁, j₂⟩ (List.mem_cons_self ..)
  | k + 1, (_, js₁), (_, js₂), idx + 1, hsub =>
      lookupRepLabel_mem_zip k js₁ js₂ idx (fun x hx => hsub x (List.mem_cons_of_mem _ hx))

private theorem argRel_mono {V₁ V₂ : Ty → Type} {G G' : Ctx V₁ V₂}
    (hsub : ∀ x, x ∈ G → x ∈ G') {t : Ty} {a₁ : Arg V₁ t} {a₂ : Arg V₂ t}
    (h : ArgRel G t a₁ a₂) : ArgRel G' t a₁ a₂ := by
  cases h with
  | var hm => exact .var (hsub _ hm)
  | imm c => exact .imm c

private theorem argRel_castArg {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} {t u : Ty} (h : t = u)
    {a₁ : Arg V₁ t} {a₂ : Arg V₂ t} (hr : ArgRel G t a₁ a₂) :
    ArgRel G u (castArg h a₁) (castArg h a₂) := by
  subst h; exact hr

/-- PHOAS well-formedness relation on two `SVal`s under variable context `G`. -/
private inductive SVal.rel {V₁ V₂ : Ty → Type} (G : Ctx V₁ V₂) :
    {s : STy} → SVal V₁ s → SVal V₂ s → Prop
  | unit : SVal.rel G .unit .unit
  | bool {v₁ v₂} : ArgRel G .bool v₁ v₂ → SVal.rel G (.bool v₁) (.bool v₂)
  | int {it} {v₁ v₂ : Arg _ it.toQbeTy} :
      ArgRel G it.toQbeTy v₁ v₂ → SVal.rel G (.int (it := it) v₁) (.int v₂)
  | ptr {v₁ v₂} : ArgRel G i64 v₁ v₂ → SVal.rel G (.ptr v₁) (.ptr v₂)

private theorem SVal.rel_mono {V₁ V₂ : Ty → Type} {G G' : Ctx V₁ V₂}
    (hsub : ∀ x, x ∈ G → x ∈ G') {s : STy} {v₁ : SVal V₁ s} {v₂ : SVal V₂ s}
    (h : SVal.rel G v₁ v₂) : SVal.rel G' v₁ v₂ := by
  cases h with
  | unit => exact .unit
  | bool h1 => exact .bool (argRel_mono hsub h1)
  | int h1 => exact .int (argRel_mono hsub h1)
  | ptr h1 => exact .ptr (argRel_mono hsub h1)

private theorem SVal.rel_default {V₁ V₂ : Ty → Type} (G : Ctx V₁ V₂) :
    ∀ (s : STy), SVal.rel G (SVal.default (V := V₁) s) (SVal.default (V := V₂) s)
  | .unit => .unit
  | .bool => .bool (.imm _)
  | .int _ => .int (.imm _)
  | .ptr => .ptr (.imm _)

private theorem SVal.rel_toTup {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} {s : STy}
    {v₁ : SVal V₁ s} {v₂ : SVal V₂ s} (h : SVal.rel G v₁ v₂) :
    TRel (ArgRel G) v₁.toTup v₂.toTup := by
  cases h with
  | unit => exact .nil
  | bool h1 => exact .cons h1 .nil
  | int h1 => exact .cons h1 .nil
  | ptr h1 => exact .cons h1 .nil

private theorem SVal.rel_ofTup {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} :
    ∀ (s : STy) (xs₁ : Tup V₁ s.flatTys) (xs₂ : Tup V₂ s.flatTys)
      (_hsub : ∀ x, x ∈ Tup.zip xs₁ xs₂ → x ∈ G),
      SVal.rel G (SVal.ofTup s xs₁) (SVal.ofTup s xs₂)
  | .unit, (), (), _ => .unit
  | .bool, (_, ()), (_, ()), hsub => .bool (.var (hsub _ (List.mem_cons_self ..)))
  | .int _, (_, ()), (_, ()), hsub => .int (.var (hsub _ (List.mem_cons_self ..)))
  | .ptr, (_, ()), (_, ()), hsub => .ptr (.var (hsub _ (List.mem_cons_self ..)))

/-- Pointwise PHOAS well-formedness relation on two `SEnv`s under `G`. -/
private def SEnv.rel {V₁ V₂ : Ty → Type} (G : Ctx V₁ V₂) :
    {locals : List STy} → SEnv V₁ locals → SEnv V₂ locals → Prop
  | [], (), () => True
  | _ :: _, (v₁, r₁), (v₂, r₂) => SVal.rel G v₁ v₂ ∧ SEnv.rel G r₁ r₂

private theorem SEnv.rel_mono {V₁ V₂ : Ty → Type} {G G' : Ctx V₁ V₂}
    (hsub : ∀ x, x ∈ G → x ∈ G') :
    ∀ {locals : List STy} {e₁ : SEnv V₁ locals} {e₂ : SEnv V₂ locals},
      SEnv.rel G e₁ e₂ → SEnv.rel G' e₁ e₂
  | [], (), (), _ => trivial
  | _ :: _, (_, _), (_, _), ⟨h1, h2⟩ => ⟨SVal.rel_mono hsub h1, SEnv.rel_mono hsub h2⟩

private theorem SEnv.rel_default {V₁ V₂ : Ty → Type} (G : Ctx V₁ V₂) :
    ∀ (locals : List STy),
      SEnv.rel G (SEnv.default (V := V₁) locals) (SEnv.default (V := V₂) locals)
  | [] => trivial
  | s :: rest => ⟨SVal.rel_default G s, SEnv.rel_default G rest⟩

private theorem SEnv.rel_pack {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} :
    ∀ {locals : List STy} {e₁ : SEnv V₁ locals} {e₂ : SEnv V₂ locals},
      SEnv.rel G e₁ e₂ → TRel (ArgRel G) (SEnv.pack e₁) (SEnv.pack e₂)
  | [], (), (), _ => .nil
  | _ :: _, (_, _), (_, _), ⟨h1, h2⟩ => tupAppend_trel (SVal.rel_toTup h1) (SEnv.rel_pack h2)

private theorem SEnv.rel_unpack {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} :
    ∀ (locals : List STy) (xs₁ : Tup V₁ (flatTysList locals)) (xs₂ : Tup V₂ (flatTysList locals))
      (_hsub : ∀ x, x ∈ Tup.zip xs₁ xs₂ → x ∈ G),
      SEnv.rel G (SEnv.unpack locals xs₁) (SEnv.unpack locals xs₂)
  | [], (), (), _ => trivial
  | s :: rest, xs₁, xs₂, hsub => by
      dsimp only [SEnv.unpack, SEnv.rel]
      have hzip := tupSplit_zip s.flatTys xs₁ xs₂
      refine ⟨SVal.rel_ofTup s _ _ (fun x hx => hsub x (hzip ▸ List.mem_append_left _ hx)),
        SEnv.rel_unpack rest _ _ (fun x hx => hsub x (hzip ▸ List.mem_append_right _ hx))⟩

private theorem SEnv.rel_get? {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} :
    ∀ {locals : List STy} {e₁ : SEnv V₁ locals} {e₂ : SEnv V₂ locals} (idx : Nat),
      SEnv.rel G e₁ e₂ →
      match SEnv.get? e₁ idx, SEnv.get? e₂ idx with
      | some ⟨s₁, v₁⟩, some ⟨s₂, v₂⟩ => ∃ h : s₁ = s₂, SVal.rel G (h ▸ v₁) v₂
      | none, none => True
      | _, _ => False
  | [], (), (), _, _ => trivial
  | _ :: _, (_, _), (_, _), 0, ⟨h1, _⟩ => ⟨rfl, h1⟩
  | _ :: _, (_, _), (_, _), idx + 1, ⟨_, h2⟩ => SEnv.rel_get? idx h2

private theorem SEnv.rel_set {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} :
    ∀ {locals : List STy} {e₁ : SEnv V₁ locals} {e₂ : SEnv V₂ locals}
      (idx : Nat) (s : STy) {v₁ : SVal V₁ s} {v₂ : SVal V₂ s},
      SEnv.rel G e₁ e₂ → SVal.rel G v₁ v₂ →
      SEnv.rel G (SEnv.set e₁ idx s v₁) (SEnv.set e₂ idx s v₂)
  | [], (), (), _, _, _, _, _, _ => trivial
  | s' :: _, (_, _), (_, _), 0, s, _, _, ⟨h1, h2⟩, hv => by
      dsimp only [SEnv.set]
      by_cases heq : s = s'
      · subst heq
        rw [dite_eq_left rfl, dite_eq_left rfl]
        exact ⟨hv, h2⟩
      · rw [dite_eq_right heq, dite_eq_right heq]
        exact ⟨h1, h2⟩
  | _ :: _, (_, _), (_, _), idx + 1, s, _, _, ⟨h1, h2⟩, hv =>
      ⟨h1, SEnv.rel_set idx s h2 hv⟩

/-- Pointwise relation on unpacked argument lists. -/
private inductive SValListRel {V₁ V₂ : Ty → Type} (G : Ctx V₁ V₂) :
    List ((s : STy) × SVal V₁ s) → List ((s : STy) × SVal V₂ s) → Prop
  | nil : SValListRel G [] []
  | cons {s : STy} {v₁ : SVal V₁ s} {v₂ : SVal V₂ s}
      {r₁ : List ((s : STy) × SVal V₁ s)} {r₂ : List ((s : STy) × SVal V₂ s)} :
      SVal.rel G v₁ v₂ → SValListRel G r₁ r₂ → SValListRel G (⟨s, v₁⟩ :: r₁) (⟨s, v₂⟩ :: r₂)

private theorem SEnv.rel_unpackArgs {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} :
    ∀ (argTys : List STy) (xs₁ : Tup V₁ (flatTysList argTys)) (xs₂ : Tup V₂ (flatTysList argTys))
      (_hsub : ∀ x, x ∈ Tup.zip xs₁ xs₂ → x ∈ G),
      SValListRel G (SEnv.unpackArgs argTys xs₁) (SEnv.unpackArgs argTys xs₂)
  | [], (), (), _ => .nil
  | s :: rest, xs₁, xs₂, hsub => by
      dsimp only [SEnv.unpackArgs]
      have hzip := tupSplit_zip s.flatTys xs₁ xs₂
      exact .cons
        (SVal.rel_ofTup s _ _ (fun x hx => hsub x (hzip ▸ List.mem_append_left _ hx)))
        (SEnv.rel_unpackArgs rest _ _ (fun x hx => hsub x (hzip ▸ List.mem_append_right _ hx)))

private theorem initFromArgs_fold_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} {locals : List STy}
    (ids : List LocalId) :
    ∀ {vs₁ : List ((s : STy) × SVal V₁ s)} {vs₂ : List ((s : STy) × SVal V₂ s)}
      {e₁ : SEnv V₁ locals} {e₂ : SEnv V₂ locals},
      SValListRel G vs₁ vs₂ → SEnv.rel G e₁ e₂ →
      SEnv.rel G
        ((ids.zip vs₁).foldl (fun env (lid, ⟨s, sv⟩) => SEnv.set env lid s sv) e₁)
        ((ids.zip vs₂).foldl (fun env (lid, ⟨s, sv⟩) => SEnv.set env lid s sv) e₂) := by
  induction ids with
  | nil => intro _ _ _ _ _ he; exact he
  | cons lid rest ih =>
      intro _ _ _ _ hvs he
      cases hvs with
      | nil => exact he
      | cons hv hvs' => exact ih hvs' (SEnv.rel_set lid _ he hv)

private theorem SEnv.rel_initFromArgs {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} {locals : List STy}
    (ids : List LocalId)
    {vs₁ : List ((s : STy) × SVal V₁ s)} {vs₂ : List ((s : STy) × SVal V₂ s)}
    (hvs : SValListRel G vs₁ vs₂) :
    SEnv.rel G (SEnv.initFromArgs (locals := locals) ids vs₁)
      (SEnv.initFromArgs (locals := locals) ids vs₂) :=
  initFromArgs_fold_rel ids hvs (SEnv.rel_default G locals)

/-! ## 2. Emitter & Compiler `Wf` Theorems -/

private theorem letOp1_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {t r : Ty} (c : OpCode [t] [r])
    {a₁ : Arg V₁ t} {a₂ : Arg V₂ t}
    {k₁ : Arg V₁ r → Expr V₁ L₁ rs} {k₂ : Arg V₂ r → Expr V₂ L₂ rs}
    (ha : ArgRel G t a₁ a₂)
    (hk : ∀ (v₁ : V₁ r) (v₂ : V₂ r),
      Wf (⟨r, v₁, v₂⟩ :: G) D (k₁ (.var v₁)) (k₂ (.var v₂))) :
    Wf G D (letOp1 c a₁ k₁) (letOp1 c a₂ k₂) :=
  .let_ (.mk c (.cons ha .nil)) (fun (v₁, ()) (v₂, ()) => hk v₁ v₂)

private theorem letOp2_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {t u r : Ty} (c : OpCode [t, u] [r])
    {a₁ : Arg V₁ t} {a₂ : Arg V₂ t} {b₁ : Arg V₁ u} {b₂ : Arg V₂ u}
    {k₁ : Arg V₁ r → Expr V₁ L₁ rs} {k₂ : Arg V₂ r → Expr V₂ L₂ rs}
    (ha : ArgRel G t a₁ a₂) (hb : ArgRel G u b₁ b₂)
    (hk : ∀ (v₁ : V₁ r) (v₂ : V₂ r),
      Wf (⟨r, v₁, v₂⟩ :: G) D (k₁ (.var v₁)) (k₂ (.var v₂))) :
    Wf G D (letOp2 c a₁ b₁ k₁) (letOp2 c a₂ b₂ k₂) :=
  .let_ (.mk c (.cons ha (.cons hb .nil))) (fun (v₁, ()) (v₂, ()) => hk v₁ v₂)

private theorem jumpBlock_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {locals : List STy} {numBlocks : Nat} {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {Js₁ : Tup L₁ (List.replicate numBlocks (flatTysList locals))}
    {Js₂ : Tup L₂ (List.replicate numBlocks (flatTysList locals))}
    (hJs : ∀ x, x ∈ Tup.zip Js₁ Js₂ → x ∈ D)
    (target : BbId) {e₁ : SEnv V₁ locals} {e₂ : SEnv V₂ locals} (he : SEnv.rel G e₁ e₂) :
    Wf G D (jumpBlock (rs := rs) Js₁ target e₁) (jumpBlock Js₂ target e₂) := by
  unfold jumpBlock
  have hl := lookupRepLabel_mem_zip numBlocks Js₁ Js₂ target hJs
  cases h1 : lookupRepLabel numBlocks Js₁ target with
  | none =>
      cases h2 : lookupRepLabel numBlocks Js₂ target with
      | none => exact .hlt
      | some _ => rw [h1, h2] at hl; exact hl.elim
  | some _ =>
      cases h2 : lookupRepLabel numBlocks Js₂ target with
      | none => rw [h1, h2] at hl; exact hl.elim
      | some _ => rw [h1, h2] at hl; exact .jump hl (SEnv.rel_pack he)

private theorem emitLoadScalar_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (s : STy)
    {a₁ : Arg V₁ i64} {a₂ : Arg V₂ i64} (ha : ArgRel G i64 a₁ a₂)
    {k₁ : SVal V₁ s → Expr V₁ L₁ rs} {k₂ : SVal V₂ s → Expr V₂ L₂ rs}
    (hk : ∀ G', (∀ x, x ∈ G → x ∈ G') → ∀ v₁ v₂, SVal.rel G' v₁ v₂ → Wf G' D (k₁ v₁) (k₂ v₂)) :
    Wf G D (emitLoadScalar s a₁ k₁) (emitLoadScalar s a₂ k₂) := by
  cases s with
  | unit => exact hk G (fun _ h => h) .unit .unit .unit
  | bool =>
      exact .load .bool ha fun v₁ v₂ =>
        hk (⟨.bool, v₁, v₂⟩ :: G) (fun _ h => List.mem_cons_of_mem _ h) _ _
          (.bool (.var (List.mem_cons_self ..)))
  | int it =>
      exact .load it.toQbeTy ha fun v₁ v₂ =>
        hk (⟨it.toQbeTy, v₁, v₂⟩ :: G) (fun _ h => List.mem_cons_of_mem _ h) _ _
          (.int (.var (List.mem_cons_self ..)))
  | ptr =>
      exact .load i64 ha fun v₁ v₂ =>
        hk (⟨i64, v₁, v₂⟩ :: G) (fun _ h => List.mem_cons_of_mem _ h) _ _
          (.ptr (.var (List.mem_cons_self ..)))

private theorem emitStoreScalar_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {s : STy}
    {v₁ : SVal V₁ s} {v₂ : SVal V₂ s} (hv : SVal.rel G v₁ v₂)
    {a₁ : Arg V₁ i64} {a₂ : Arg V₂ i64} (ha : ArgRel G i64 a₁ a₂)
    {k₁ : Expr V₁ L₁ rs} {k₂ : Expr V₂ L₂ rs} (hk : Wf G D k₁ k₂) :
    Wf G D (emitStoreScalar v₁ a₁ k₁) (emitStoreScalar v₂ a₂ k₂) := by
  cases hv with
  | unit => exact hk
  | bool h1 => exact .store h1 ha hk
  | int h1 => exact .store h1 ha hk
  | ptr h1 => exact .store h1 ha hk

private theorem emitIntCast_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (src dst : IntType)
    {a₁ : Arg V₁ src.toQbeTy} {a₂ : Arg V₂ src.toQbeTy} (ha : ArgRel G src.toQbeTy a₁ a₂)
    {k₁ : Arg V₁ dst.toQbeTy → Expr V₁ L₁ rs} {k₂ : Arg V₂ dst.toQbeTy → Expr V₂ L₂ rs}
    (hk : ∀ G', (∀ x, x ∈ G → x ∈ G') → ∀ r₁ r₂, ArgRel G' dst.toQbeTy r₁ r₂ →
      Wf G' D (k₁ r₁) (k₂ r₂)) :
    Wf G D (emitIntCast src dst a₁ k₁) (emitIntCast src dst a₂ k₂) := by
  unfold emitIntCast
  by_cases h : src.bits = dst.bits
  · rw [dite_eq_left h, dite_eq_left h]
    exact hk G (fun _ hx => hx) _ _ (argRel_castArg (congrArg Ty.bits h) ha)
  · rw [dite_eq_right h, dite_eq_right h]
    by_cases hlt : src.bits < dst.bits
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      exact letOp1_wf _ ha fun _ _ =>
        hk _ (fun _ hx => List.mem_cons_of_mem _ hx) _ _ (.var (List.mem_cons_self ..))
    · rw [ite_eq_right hlt, ite_eq_right hlt]
      exact letOp1_wf _ ha fun _ _ =>
        hk _ (fun _ hx => List.mem_cons_of_mem _ hx) _ _ (.var (List.mem_cons_self ..))

private theorem emitUnOp_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (op : UnOp) {s : STy}
    {v₁ : SVal V₁ s} {v₂ : SVal V₂ s} (hv : SVal.rel G v₁ v₂)
    {k₁ : ((s : STy) × SVal V₁ s) → Expr V₁ L₁ rs}
    {k₂ : ((s : STy) × SVal V₂ s) → Expr V₂ L₂ rs}
    (hk : ∀ G', (∀ x, x ∈ G → x ∈ G') → ∀ s' r₁ r₂, SVal.rel G' r₁ r₂ →
      Wf G' D (k₁ ⟨s', r₁⟩) (k₂ ⟨s', r₂⟩)) :
    Wf G D (emitUnOp op v₁ k₁) (emitUnOp op v₂ k₂) := by
  cases op with
  | neg it =>
      cases hv with
      | @int it' _ _ hx =>
          dsimp only [emitUnOp]
          by_cases h : it' = it
          · subst h; rw [dite_eq_left rfl, dite_eq_left rfl]
            exact letOp1_wf _ hx fun _ _ =>
              hk _ (fun _ h' => List.mem_cons_of_mem _ h') _ _ _
                (.int (.var (List.mem_cons_self ..)))
          · rw [dite_eq_right h, dite_eq_right h]; exact .hlt
      | _ => exact .hlt
  | bitNot it =>
      cases hv with
      | @int it' _ _ hx =>
          dsimp only [emitUnOp]
          by_cases h : it' = it
          · subst h; rw [dite_eq_left rfl, dite_eq_left rfl]
            exact letOp1_wf _ hx fun _ _ =>
              hk _ (fun _ h' => List.mem_cons_of_mem _ h') _ _ _
                (.int (.var (List.mem_cons_self ..)))
          · rw [dite_eq_right h, dite_eq_right h]; exact .hlt
      | _ => exact .hlt
  | boolNot =>
      cases hv with
      | bool hb =>
          dsimp only [emitUnOp]
          exact letOp1_wf _ hb fun _ _ =>
            hk _ (fun _ h' => List.mem_cons_of_mem _ h') _ _ _
              (.bool (.var (List.mem_cons_self ..)))
      | _ => exact .hlt

private theorem dite_intBinOp_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {it1 it2 it : IntType} {r : Ty} {s' : STy}
    (c : OpCode [it.toQbeTy, it.toQbeTy] [r])
    (wrap₁ : Arg V₁ r → SVal V₁ s') (wrap₂ : Arg V₂ r → SVal V₂ s')
    (hwrap : ∀ (G' : Ctx V₁ V₂) (v₁ : V₁ r) (v₂ : V₂ r),
      ⟨r, v₁, v₂⟩ ∈ G' → SVal.rel G' (wrap₁ (.var v₁)) (wrap₂ (.var v₂)))
    {x₁ : Arg V₁ it1.toQbeTy} {x₂ : Arg V₂ it1.toQbeTy} (hx : ArgRel G it1.toQbeTy x₁ x₂)
    {y₁ : Arg V₁ it2.toQbeTy} {y₂ : Arg V₂ it2.toQbeTy} (hy : ArgRel G it2.toQbeTy y₁ y₂)
    {k₁ : ((s : STy) × SVal V₁ s) → Expr V₁ L₁ rs}
    {k₂ : ((s : STy) × SVal V₂ s) → Expr V₂ L₂ rs}
    (hk : ∀ G', (∀ x, x ∈ G → x ∈ G') → ∀ s'' r₁ r₂, SVal.rel G' r₁ r₂ →
      Wf G' D (k₁ ⟨s'', r₁⟩) (k₂ ⟨s'', r₂⟩)) :
    Wf G D
      (if h : it1 = it ∧ it2 = it then
        letOp2 c (h.1 ▸ x₁) (h.2 ▸ y₁) fun v => k₁ ⟨s', wrap₁ v⟩
      else .hlt)
      (if h : it1 = it ∧ it2 = it then
        letOp2 c (h.1 ▸ x₂) (h.2 ▸ y₂) fun v => k₂ ⟨s', wrap₂ v⟩
      else .hlt) := by
  by_cases h : it1 = it ∧ it2 = it
  · rcases h with ⟨rfl, rfl⟩
    rw [dite_eq_left ⟨rfl, rfl⟩, dite_eq_left ⟨rfl, rfl⟩]
    exact letOp2_wf c hx hy fun v₁ v₂ =>
      hk _ (fun _ hx' => List.mem_cons_of_mem _ hx') _ _ _
        (hwrap _ v₁ v₂ (List.mem_cons_self ..))
  · rw [dite_eq_right h, dite_eq_right h]
    exact .hlt

private theorem emitIntBinOp_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (op : BinOp) {it1 it2 : IntType}
    {x₁ : Arg V₁ it1.toQbeTy} {x₂ : Arg V₂ it1.toQbeTy} (hx : ArgRel G it1.toQbeTy x₁ x₂)
    {y₁ : Arg V₁ it2.toQbeTy} {y₂ : Arg V₂ it2.toQbeTy} (hy : ArgRel G it2.toQbeTy y₁ y₂)
    {k₁ : ((s : STy) × SVal V₁ s) → Expr V₁ L₁ rs}
    {k₂ : ((s : STy) × SVal V₂ s) → Expr V₂ L₂ rs}
    (hk : ∀ G', (∀ x, x ∈ G → x ∈ G') → ∀ s' r₁ r₂, SVal.rel G' r₁ r₂ →
      Wf G' D (k₁ ⟨s', r₁⟩) (k₂ ⟨s', r₂⟩)) :
    Wf G D (emitIntBinOp op x₁ y₁ k₁) (emitIntBinOp op x₂ y₂ k₂) := by
  cases op with
  | add _ | sub _ | mul _ | div _ | rem _ | bitAnd _ | bitOr _ | bitXor _ | shl _ | shr _ =>
      exact dite_intBinOp_wf _ SVal.int SVal.int (fun _ _ _ hm => .int (.var hm)) hx hy hk
  | eq _ | ne _ | lt _ | le _ | gt _ | ge _ =>
      exact dite_intBinOp_wf _ SVal.bool SVal.bool (fun _ _ _ hm => .bool (.var hm)) hx hy hk
  | ptrAdd => exact .hlt

private theorem emitBinOp_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (op : BinOp) {s₁ s₂ : STy}
    {v₁ : SVal V₁ s₁} {v₂ : SVal V₂ s₁} (hv : SVal.rel G v₁ v₂)
    {w₁ : SVal V₁ s₂} {w₂ : SVal V₂ s₂} (hw : SVal.rel G w₁ w₂)
    {k₁ : ((s : STy) × SVal V₁ s) → Expr V₁ L₁ rs}
    {k₂ : ((s : STy) × SVal V₂ s) → Expr V₂ L₂ rs}
    (hk : ∀ G', (∀ x, x ∈ G → x ∈ G') → ∀ s' r₁ r₂, SVal.rel G' r₁ r₂ →
      Wf G' D (k₁ ⟨s', r₁⟩) (k₂ ⟨s', r₂⟩)) :
    Wf G D (emitBinOp op v₁ w₁ k₁) (emitBinOp op v₂ w₂ k₂) := by
  cases hv with
  | unit | bool _ => exact .hlt
  | int hx =>
      cases hw with
      | int hy => exact emitIntBinOp_wf op hx hy hk
      | _ => exact .hlt
  | ptr hp =>
      cases hw with
      | @int it' _ _ hoff =>
          cases op with
          | ptrAdd =>
              dsimp only [emitBinOp]
              by_cases h : it' = IntType.u64 ∨ it' = IntType.i64
              · rw [dite_eq_left h, dite_eq_left h]
                rcases h with rfl | rfl <;>
                  exact letOp2_wf _ hp hoff fun _ _ =>
                    hk _ (fun _ hx => List.mem_cons_of_mem _ hx) _ _ _
                      (.ptr (.var (List.mem_cons_self ..)))
              · rw [dite_eq_right h, dite_eq_right h]; exact .hlt
          | _ => exact .hlt
      | _ => exact .hlt

private theorem emitCast_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (op : CastOp) {s : STy}
    {v₁ : SVal V₁ s} {v₂ : SVal V₂ s} (hv : SVal.rel G v₁ v₂)
    {k₁ : ((s : STy) × SVal V₁ s) → Expr V₁ L₁ rs}
    {k₂ : ((s : STy) × SVal V₂ s) → Expr V₂ L₂ rs}
    (hk : ∀ G', (∀ x, x ∈ G → x ∈ G') → ∀ s' r₁ r₂, SVal.rel G' r₁ r₂ →
      Wf G' D (k₁ ⟨s', r₁⟩) (k₂ ⟨s', r₂⟩)) :
    Wf G D (emitCast op v₁ k₁) (emitCast op v₂ k₂) := by
  cases op with
  | intToInt src dst =>
      cases hv with
      | @int it' _ _ hx =>
          dsimp only [emitCast]
          by_cases h : it' = src
          · subst it'; rw [dite_eq_left rfl, dite_eq_left rfl]
            exact emitIntCast_wf src dst hx fun G' hsub _ _ hr => hk G' hsub _ _ _ (.int hr)
          · rw [dite_eq_right h, dite_eq_right h]; exact .hlt
      | _ => exact .hlt
  | boolToInt _ =>
      cases hv with
      | bool hb =>
          dsimp only [emitCast]
          exact letOp1_wf _ hb fun _ _ =>
            hk _ (fun _ hx => List.mem_cons_of_mem _ hx) _ _ _ (.int (.var (List.mem_cons_self ..)))
      | _ => exact .hlt
  | intToPtr src =>
      cases hv with
      | @int it' _ _ hx =>
          dsimp only [emitCast]
          by_cases h : it' = src
          · subst it'; rw [dite_eq_left rfl, dite_eq_left rfl]
            by_cases h64 : src.bits = 64
            · rw [dite_eq_left h64, dite_eq_left h64]
              exact hk G (fun _ hx' => hx') _ _ _ (.ptr (argRel_castArg (congrArg Ty.bits h64) hx))
            · rw [dite_eq_right h64, dite_eq_right h64]
              exact letOp1_wf _ hx fun _ _ =>
                hk _ (fun _ hx' => List.mem_cons_of_mem _ hx') _ _ _
                  (.ptr (.var (List.mem_cons_self ..)))
          · rw [dite_eq_right h, dite_eq_right h]; exact .hlt
      | _ => exact .hlt
  | ptrToInt dst =>
      cases hv with
      | ptr hp =>
          dsimp only [emitCast]
          by_cases h64 : dst.bits = 64
          · rw [dite_eq_left h64, dite_eq_left h64]
            exact hk G (fun _ hx => hx) _ _ _
              (.int (argRel_castArg (congrArg Ty.bits h64.symm) hp))
          · rw [dite_eq_right h64, dite_eq_right h64]
            exact letOp1_wf _ hp fun _ _ =>
              hk _ (fun _ hx => List.mem_cons_of_mem _ hx) _ _ _
                (.int (.var (List.mem_cons_self ..)))
      | _ => exact .hlt

/-- PHOAS well-formedness relation on two `FrameCtx`s under `G`. -/
private inductive FrameCtxRel {V₁ V₂ : Ty → Type} (G : Ctx V₁ V₂) :
    FrameCtx V₁ → FrameCtx V₂ → Prop
  | none : FrameCtxRel G none none
  | some {fp₁ fp₂ : Arg _ i64} {slots : List StackSlot} :
      ArgRel G i64 fp₁ fp₂ → FrameCtxRel G (some (fp₁, slots)) (some (fp₂, slots))

private theorem FrameCtxRel.mono {V₁ V₂ : Ty → Type} {G G' : Ctx V₁ V₂}
    (hsub : ∀ x, x ∈ G → x ∈ G') {f₁ : FrameCtx V₁} {f₂ : FrameCtx V₂}
    (h : FrameCtxRel G f₁ f₂) : FrameCtxRel G' f₁ f₂ := by
  cases h with
  | none => exact .none
  | some hfp => exact .some (argRel_mono hsub hfp)

private theorem emitIndexBound_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {a₁ : Arg V₁ i64} {a₂ : Arg V₂ i64} (ha : ArgRel G i64 a₁ a₂)
    (bound : Option Nat) {k₁ : Expr V₁ L₁ rs} {k₂ : Expr V₂ L₂ rs}
    (hk : ∀ G', (∀ x, x ∈ G → x ∈ G') → Wf G' D k₁ k₂) :
    Wf G D (emitIndexBound a₁ bound k₁) (emitIndexBound a₂ bound k₂) := by
  cases bound with
  | none => exact hk G (fun _ hx => hx)
  | some n =>
      dsimp only [emitIndexBound]
      by_cases hlt : n < 2 ^ 64
      · rw [ite_eq_left hlt, ite_eq_left hlt]
        exact letOp2_wf (.cmp .ult i64) ha (ArgRel.imm (t := i64) _) fun v₁ v₂ =>
          .jnz (ArgRel.var (v₁ := v₁) (v₂ := v₂) (List.mem_cons_self ..))
            (hk _ (fun _ hx => List.mem_cons_of_mem _ hx))
            .hlt
      · rw [ite_eq_right hlt, ite_eq_right hlt]
        exact hk G (fun _ hx => hx)

private theorem emitIndexStep_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {a₁ : Arg V₁ i64} {a₂ : Arg V₂ i64} (ha : ArgRel G i64 a₁ a₂)
    {i₁ : Arg V₁ i64} {i₂ : Arg V₂ i64} (hi : ArgRel G i64 i₁ i₂)
    (stride : Nat) (bound : Option Nat)
    {k₁ : Arg V₁ i64 → Expr V₁ L₁ rs} {k₂ : Arg V₂ i64 → Expr V₂ L₂ rs}
    (hk : ∀ G', (∀ x, x ∈ G → x ∈ G') → ∀ r₁ r₂, ArgRel G' i64 r₁ r₂ →
      Wf G' D (k₁ r₁) (k₂ r₂)) :
    Wf G D
      (emitIndexBound i₁ bound
        (letOp2 (.mul i64) i₁ (.imm (BitVec.ofNat 64 stride)) fun off =>
          letOp2 (.add i64) a₁ off k₁))
      (emitIndexBound i₂ bound
        (letOp2 (.mul i64) i₂ (.imm (BitVec.ofNat 64 stride)) fun off =>
          letOp2 (.add i64) a₂ off k₂)) :=
  emitIndexBound_wf hi bound fun _ hsub =>
    letOp2_wf (.mul i64) (argRel_mono hsub hi) (ArgRel.imm (t := i64) _) fun o₁ o₂ =>
      letOp2_wf (.add i64)
        (argRel_mono (fun _ hx => List.mem_cons_of_mem _ (hsub _ hx)) ha)
        (ArgRel.var (v₁ := o₁) (v₂ := o₂) (List.mem_cons_self ..))
        fun ea₁ ea₂ =>
          hk _ (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsub _ hx)))
            _ _ (ArgRel.var (v₁ := ea₁) (v₂ := ea₂) (List.mem_cons_self ..))

private theorem emitIndexTail_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {it : IntType}
    {a₁ : Arg V₁ i64} {a₂ : Arg V₂ i64} (ha : ArgRel G i64 a₁ a₂)
    {idx₁ : Arg V₁ it.toQbeTy} {idx₂ : Arg V₂ it.toQbeTy} (hidx : ArgRel G it.toQbeTy idx₁ idx₂)
    (stride : Nat) (bound : Option Nat)
    {k₁ : Arg V₁ i64 → Expr V₁ L₁ rs} {k₂ : Arg V₂ i64 → Expr V₂ L₂ rs}
    (hk : ∀ G', (∀ x, x ∈ G → x ∈ G') → ∀ r₁ r₂, ArgRel G' i64 r₁ r₂ →
      Wf G' D (k₁ r₁) (k₂ r₂)) :
    Wf G D
      (if h64 : it.bits = 64 then
        let idx64 := castArg (congrArg Ty.bits h64) idx₁
        emitIndexBound idx64 bound
          (letOp2 (.mul i64) idx64 (.imm (BitVec.ofNat 64 stride)) fun off =>
            letOp2 (.add i64) a₁ off k₁)
      else
        letOp1 (.zext it.bits 64) idx₁ fun idx64 =>
          emitIndexBound idx64 bound
            (letOp2 (.mul i64) idx64 (.imm (BitVec.ofNat 64 stride)) fun off =>
              letOp2 (.add i64) a₁ off k₁))
      (if h64 : it.bits = 64 then
        let idx64 := castArg (congrArg Ty.bits h64) idx₂
        emitIndexBound idx64 bound
          (letOp2 (.mul i64) idx64 (.imm (BitVec.ofNat 64 stride)) fun off =>
            letOp2 (.add i64) a₂ off k₂)
      else
        letOp1 (.zext it.bits 64) idx₂ fun idx64 =>
          emitIndexBound idx64 bound
            (letOp2 (.mul i64) idx64 (.imm (BitVec.ofNat 64 stride)) fun off =>
              letOp2 (.add i64) a₂ off k₂)) := by
  by_cases h64 : it.bits = 64
  · rw [dite_eq_left h64, dite_eq_left h64]
    exact emitIndexStep_wf ha (argRel_castArg (congrArg Ty.bits h64) hidx) stride bound hk
  · rw [dite_eq_right h64, dite_eq_right h64]
    exact letOp1_wf (.zext it.bits 64) hidx fun i₁ i₂ =>
      emitIndexStep_wf (argRel_mono (fun _ hx => List.mem_cons_of_mem _ hx) ha)
        (ArgRel.var (v₁ := i₁) (v₂ := i₂) (List.mem_cons_self ..)) stride bound
        fun G' hsub r₁ r₂ hr =>
          hk G' (fun _ hx => hsub _ (List.mem_cons_of_mem _ hx)) r₁ r₂ hr

mutual
  private theorem compileValue_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
      {locals : List STy} {D : Ctx L₁ L₂} (val : ValueExpr)
      {G : Ctx V₁ V₂} {f₁ : FrameCtx V₁} {f₂ : FrameCtx V₂} (hf : FrameCtxRel G f₁ f₂)
      {e₁ : SEnv V₁ locals} {e₂ : SEnv V₂ locals} (he : SEnv.rel G e₁ e₂)
      {k₁ : ((s : STy) × SVal V₁ s) → Expr V₁ L₁ rs}
      {k₂ : ((s : STy) × SVal V₂ s) → Expr V₂ L₂ rs}
      (hk : ∀ G', (∀ x, x ∈ G → x ∈ G') → ∀ s' r₁ r₂, SVal.rel G' r₁ r₂ →
        Wf G' D (k₁ ⟨s', r₁⟩) (k₂ ⟨s', r₂⟩)) :
      Wf G D (compileValue f₁ e₁ val k₁) (compileValue f₂ e₂ val k₂) := by
    cases val with
    | constInt it v =>
        exact hk G (fun _ hx => hx) _ _ _ (.int (ArgRel.imm (t := it.toQbeTy) v))
    | constBool b =>
        exact hk G (fun _ hx => hx) _ _ _ (.bool (ArgRel.imm (t := .bool) b))
    | load p =>
        exact compilePlaceLoad_wf p hf he hk
    | addrOf p =>
        exact compilePlaceAddr_wf p hf he fun G' hsub _ _ ha => hk G' hsub _ _ _ (.ptr ha)
    | readDiscriminant p tagTy =>
        exact compilePlaceAddr_wf p hf he fun G' hsub _ _ ha =>
          emitLoadScalar_wf (.int tagTy) ha fun G'' hsub' u₁ u₂ hu =>
            hk G'' (fun _ hx => hsub' _ (hsub _ hx)) (.int tagTy) u₁ u₂ hu
    | unOp op e =>
        exact compileValue_wf e hf he fun _ hsub _ _ _ hr =>
          emitUnOp_wf op hr fun G'' hsub' s'' u₁ u₂ hu =>
            hk G'' (fun _ hx => hsub' _ (hsub _ hx)) s'' u₁ u₂ hu
    | binOp op ea eb =>
        exact compileValue_wf ea hf he fun _ hsub1 _ _ _ hr1 =>
          compileValue_wf eb (hf.mono hsub1) (SEnv.rel_mono hsub1 he) fun _ hsub2 _ _ _ hw2 =>
            emitBinOp_wf op (SVal.rel_mono hsub2 hr1) hw2 fun G3 hsub3 s3 u1 u2 hu =>
              hk G3 (fun _ hx => hsub3 _ (hsub2 _ (hsub1 _ hx))) s3 u1 u2 hu
    | cast op e =>
        exact compileValue_wf e hf he fun _ hsub _ _ _ hr =>
          emitCast_wf op hr fun G'' hsub' s'' u₁ u₂ hu =>
            hk G'' (fun _ hx => hsub' _ (hsub _ hx)) s'' u₁ u₂ hu
    | tuple es =>
        cases es with
        | nil => exact hk G (fun _ hx => hx) _ _ _ .unit
        | cons _ _ => exact .hlt
  termination_by structural val

  private theorem compilePlaceAddr_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
      {locals : List STy} {D : Ctx L₁ L₂} (p : PlaceExpr)
      {G : Ctx V₁ V₂} {f₁ : FrameCtx V₁} {f₂ : FrameCtx V₂} (hf : FrameCtxRel G f₁ f₂)
      {e₁ : SEnv V₁ locals} {e₂ : SEnv V₂ locals} (he : SEnv.rel G e₁ e₂)
      {k₁ : Arg V₁ i64 → Expr V₁ L₁ rs} {k₂ : Arg V₂ i64 → Expr V₂ L₂ rs}
      (hk : ∀ G', (∀ x, x ∈ G → x ∈ G') → ∀ a₁ a₂, ArgRel G' i64 a₁ a₂ →
        Wf G' D (k₁ a₁) (k₂ a₂)) :
      Wf G D (compilePlaceAddr f₁ e₁ p k₁) (compilePlaceAddr f₂ e₂ p k₂) := by
    cases p with
    | «local» id =>
        cases hf with
        | none => exact .hlt
        | some hfp =>
            dsimp only [compilePlaceAddr]
            cases lookupStackSlot _ id with
            | none => exact .hlt
            | some entry =>
                rcases entry with ⟨off, _⟩
                dsimp only
                by_cases h0 : (off == 0) = true
                · rw [ite_eq_left h0, ite_eq_left h0]
                  exact hk G (fun _ hx => hx) _ _ hfp
                · rw [ite_eq_right h0, ite_eq_right h0]
                  exact letOp2_wf (.add i64) hfp (ArgRel.imm (t := i64) _) fun r₁ r₂ =>
                    hk _ (fun _ hx => List.mem_cons_of_mem _ hx) _ _
                      (ArgRel.var (v₁ := r₁) (v₂ := r₂) (List.mem_cons_self ..))
    | deref ptrExpr _ =>
        dsimp only [compilePlaceAddr]
        exact compileValue_wf ptrExpr hf he fun G' hsub _ _ _ hr => by
          cases hr with
          | ptr ha => exact hk G' hsub _ _ ha
          | _ => exact .hlt
    | field base _ _ =>
        dsimp only [compilePlaceAddr]
        exact compilePlaceAddr_wf base hf he fun _ hsub _ _ ha =>
          letOp2_wf _ ha (.imm _) fun _ _ =>
            hk _ (fun _ hx => List.mem_cons_of_mem _ (hsub _ hx)) _ _ (.var (List.mem_cons_self ..))
    | index base idxExpr elemTy bound =>
        dsimp only [compilePlaceAddr]
        exact compilePlaceAddr_wf base hf he fun _ hsub1 _ _ ha =>
          compileValue_wf idxExpr (hf.mono hsub1) (SEnv.rel_mono hsub1 he)
            fun _ hsub2 _ _ _ hr => by
            cases hr with
            | int hidx =>
                exact emitIndexTail_wf (argRel_mono hsub2 ha) hidx
                  (elemTy.elemStride TargetSpec.x64) bound fun G3 hsub3 ea₁ ea₂ hea =>
                    hk G3 (fun _ hx => hsub3 _ (hsub2 _ (hsub1 _ hx))) ea₁ ea₂ hea
            | _ => exact .hlt
    | downcast base _ _ _ =>
        dsimp only [compilePlaceAddr]
        exact compilePlaceAddr_wf base hf he fun _ hsub _ _ ha =>
          letOp2_wf (.add i64) ha (ArgRel.imm (t := i64) _) fun r₁ r₂ =>
            hk _ (fun _ hx => List.mem_cons_of_mem _ (hsub _ hx)) _ _
              (ArgRel.var (v₁ := r₁) (v₂ := r₂) (List.mem_cons_self ..))
  termination_by structural p

  private theorem compilePlaceLoad_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
      {locals : List STy} {D : Ctx L₁ L₂} (p : PlaceExpr)
      {G : Ctx V₁ V₂} {f₁ : FrameCtx V₁} {f₂ : FrameCtx V₂} (hf : FrameCtxRel G f₁ f₂)
      {e₁ : SEnv V₁ locals} {e₂ : SEnv V₂ locals} (he : SEnv.rel G e₁ e₂)
      {k₁ : ((s : STy) × SVal V₁ s) → Expr V₁ L₁ rs}
      {k₂ : ((s : STy) × SVal V₂ s) → Expr V₂ L₂ rs}
      (hk : ∀ G', (∀ x, x ∈ G → x ∈ G') → ∀ s' r₁ r₂, SVal.rel G' r₁ r₂ →
        Wf G' D (k₁ ⟨s', r₁⟩) (k₂ ⟨s', r₂⟩)) :
      Wf G D (compilePlaceLoad f₁ e₁ p k₁) (compilePlaceLoad f₂ e₂ p k₂) := by
    cases p with
    | «local» id =>
        have hreg : Wf G D
            (match SEnv.get? e₁ id with | some v => k₁ v | none => .hlt)
            (match SEnv.get? e₂ id with | some v => k₂ v | none => .hlt) := by
          have hg := SEnv.rel_get? id he
          cases h1 : SEnv.get? e₁ id with
          | none =>
              cases h2 : SEnv.get? e₂ id with
              | none => exact .hlt
              | some _ => rw [h1, h2] at hg; exact hg.elim
          | some v1 =>
              cases h2 : SEnv.get? e₂ id with
              | none => rw [h1, h2] at hg; exact hg.elim
              | some v2 =>
                  rcases v1 with ⟨s1, r1⟩; rcases v2 with ⟨s2, r2⟩
                  rw [h1, h2] at hg; obtain ⟨rfl, hr⟩ := hg
                  exact hk G (fun _ hx => hx) _ _ _ hr
        cases hf with
        | none => exact hreg
        | some hfp =>
            dsimp only [compilePlaceLoad]
            cases lookupStackSlot _ id with
            | none => exact hreg
            | some entry =>
                rcases entry with ⟨off, ty⟩
                dsimp only
                cases STy.ofMrType ty with
                | none => exact .hlt
                | some s =>
                    dsimp only
                    by_cases h0 : (off == 0) = true
                    · rw [ite_eq_left h0, ite_eq_left h0]
                      exact emitLoadScalar_wf s hfp fun G' hsub u₁ u₂ hu => hk G' hsub s u₁ u₂ hu
                    · rw [ite_eq_right h0, ite_eq_right h0]
                      exact letOp2_wf (.add i64) hfp (ArgRel.imm (t := i64) _) fun a₁ a₂ =>
                        emitLoadScalar_wf s
                          (ArgRel.var (v₁ := a₁) (v₂ := a₂) (List.mem_cons_self ..))
                          fun G' hsub u₁ u₂ hu =>
                            hk G' (fun _ hx => hsub _ (List.mem_cons_of_mem _ hx)) s u₁ u₂ hu
    | deref ptrExpr ty =>
        dsimp only [compilePlaceLoad]
        cases STy.ofMrType ty with
        | none => exact .hlt
        | some s =>
            exact compileValue_wf ptrExpr hf he fun _ hsub _ _ _ hr => by
              cases hr with
              | ptr ha =>
                  exact emitLoadScalar_wf s ha fun G'' hsub' u₁ u₂ hu =>
                    hk G'' (fun _ hx => hsub' _ (hsub _ hx)) s u₁ u₂ hu
              | _ => exact .hlt
    | field base _ ty =>
        dsimp only [compilePlaceLoad]
        cases STy.ofMrType ty with
        | none => exact .hlt
        | some s =>
            exact compilePlaceAddr_wf base hf he fun _ hsub _ _ ha =>
              letOp2_wf _ ha (.imm _) fun a₁ a₂ =>
                emitLoadScalar_wf s (ArgRel.var (v₁ := a₁) (v₂ := a₂) (List.mem_cons_self ..))
                  fun G'' hsub' u₁ u₂ hu =>
                    hk G'' (fun _ hx => hsub' _ (List.mem_cons_of_mem _ (hsub _ hx))) s u₁ u₂ hu
    | index base idxExpr elemTy bound =>
        dsimp only [compilePlaceLoad]
        cases STy.ofMrType elemTy with
        | none => exact .hlt
        | some s =>
            exact compilePlaceAddr_wf base hf he fun _ hsub1 _ _ ha =>
              compileValue_wf idxExpr (hf.mono hsub1) (SEnv.rel_mono hsub1 he)
                fun _ hsub2 _ _ _ hr => by
                  cases hr with
                  | int hidx =>
                      exact emitIndexTail_wf (argRel_mono hsub2 ha) hidx
                        (elemTy.elemStride TargetSpec.x64) bound fun _ hsub3 _ _ hea =>
                          emitLoadScalar_wf s hea fun G4 hsub4 u₁ u₂ hu =>
                            hk G4 (fun _ hx => hsub4 _ (hsub3 _ (hsub2 _ (hsub1 _ hx)))) s u₁ u₂ hu
                  | _ => exact .hlt
    | downcast base _ _ payloadTy =>
        dsimp only [compilePlaceLoad]
        cases STy.ofMrType payloadTy with
        | none => exact .hlt
        | some s =>
            exact compilePlaceAddr_wf base hf he fun _ hsub _ _ ha =>
              letOp2_wf (.add i64) ha (ArgRel.imm (t := i64) _) fun a₁ a₂ =>
                emitLoadScalar_wf s (ArgRel.var (v₁ := a₁) (v₂ := a₂) (List.mem_cons_self ..))
                  fun G'' hsub' u₁ u₂ hu =>
                    hk G'' (fun _ hx => hsub' _ (List.mem_cons_of_mem _ (hsub _ hx))) s u₁ u₂ hu
  termination_by structural p
end

private theorem compileArgList_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {locals : List STy} {D : Ctx L₁ L₂} (expectedTys : List STy) :
    ∀ (es : List ValueExpr)
      {G : Ctx V₁ V₂} {f₁ : FrameCtx V₁} {f₂ : FrameCtx V₂}, FrameCtxRel G f₁ f₂ →
      ∀ {e₁ : SEnv V₁ locals} {e₂ : SEnv V₂ locals}, SEnv.rel G e₁ e₂ →
      ∀ {k₁ : Tup (Arg V₁) (flatTysList expectedTys) → Expr V₁ L₁ rs}
        {k₂ : Tup (Arg V₂) (flatTysList expectedTys) → Expr V₂ L₂ rs},
        (∀ G', (∀ x, x ∈ G → x ∈ G') → ∀ a₁ a₂, TRel (ArgRel G') a₁ a₂ → Wf G' D (k₁ a₁) (k₂ a₂)) →
        Wf G D (compileArgList f₁ e₁ expectedTys es k₁)
          (compileArgList f₂ e₂ expectedTys es k₂) := by
  induction expectedTys with
  | nil =>
      intro es _ _ _ _ _ _ _ _ _ hk
      cases es with
      | nil => exact hk _ (fun _ hx => hx) () () .nil
      | cons _ _ => exact .hlt
  | cons s rest ih =>
      intro es _ _ _ hf _ _ he _ _ hk
      cases es with
      | nil => exact .hlt
      | cons e es' =>
          dsimp only [compileArgList]
          exact compileValue_wf e hf he fun _ hsub1 s' _ _ hr => by
            dsimp only
            by_cases heq : s' = s
            · subst heq; rw [dite_eq_left rfl, dite_eq_left rfl]
              exact ih es' (hf.mono hsub1) (SEnv.rel_mono hsub1 he) fun G2 hsub2 _ _ ht =>
                hk G2 (fun _ hx => hsub2 _ (hsub1 _ hx)) _ _
                  (tupAppend_trel (SVal.rel_toTup (SVal.rel_mono hsub2 hr)) ht)
            · rw [dite_eq_right heq, dite_eq_right heq]; exact .hlt

private theorem compileAssignPlace_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {locals : List STy} {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {f₁ : FrameCtx V₁} {f₂ : FrameCtx V₂} (hf : FrameCtxRel G f₁ f₂)
    {e₁ : SEnv V₁ locals} {e₂ : SEnv V₂ locals} (he : SEnv.rel G e₁ e₂)
    (ty : MrType) (dst : PlaceExpr) (rhs : ValueExpr)
    {k₁ : SEnv V₁ locals → Expr V₁ L₁ rs} {k₂ : SEnv V₂ locals → Expr V₂ L₂ rs}
    (hk : ∀ G', (∀ x, x ∈ G → x ∈ G') → ∀ e₁' e₂', SEnv.rel G' e₁' e₂' →
      Wf G' D (k₁ e₁') (k₂ e₂')) :
    Wf G D
      (match STy.ofMrType ty with
       | none => .hlt
       | some expected =>
           compileValue f₁ e₁ rhs fun ⟨actual, sv⟩ =>
             if h : actual = expected then
               compilePlaceAddr f₁ e₁ dst fun a => emitStoreScalar (h ▸ sv) a (k₁ e₁)
             else .hlt)
      (match STy.ofMrType ty with
       | none => .hlt
       | some expected =>
           compileValue f₂ e₂ rhs fun ⟨actual, sv⟩ =>
             if h : actual = expected then
               compilePlaceAddr f₂ e₂ dst fun a => emitStoreScalar (h ▸ sv) a (k₂ e₂)
             else .hlt) := by
  cases STy.ofMrType ty with
  | none => exact .hlt
  | some expected =>
      exact compileValue_wf rhs hf he fun _ hsub1 actual _ _ hr => by
        dsimp only
        by_cases heq : actual = expected
        · subst heq; rw [dite_eq_left rfl, dite_eq_left rfl]
          exact compilePlaceAddr_wf dst (hf.mono hsub1) (SEnv.rel_mono hsub1 he)
            fun G2 hsub2 _ _ ha =>
              emitStoreScalar_wf (SVal.rel_mono hsub2 hr) ha
                (hk G2 (fun _ hx => hsub2 _ (hsub1 _ hx)) _ _
                  (SEnv.rel_mono (fun _ hx => hsub2 _ (hsub1 _ hx)) he))
        · rw [dite_eq_right heq, dite_eq_right heq]; exact .hlt

private theorem compileStmt_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {locals : List STy} {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {f₁ : FrameCtx V₁} {f₂ : FrameCtx V₂} (hf : FrameCtxRel G f₁ f₂)
    {e₁ : SEnv V₁ locals} {e₂ : SEnv V₂ locals} (he : SEnv.rel G e₁ e₂) (s : Stmt)
    {k₁ : SEnv V₁ locals → Expr V₁ L₁ rs} {k₂ : SEnv V₂ locals → Expr V₂ L₂ rs}
    (hk : ∀ G', (∀ x, x ∈ G → x ∈ G') → ∀ e₁' e₂', SEnv.rel G' e₁' e₂' →
      Wf G' D (k₁ e₁') (k₂ e₂')) :
    Wf G D (compileStmt f₁ e₁ s k₁) (compileStmt f₂ e₂ s k₂) := by
  cases s with
  | nop | storageLive _ | storageDead _ | deinit _ =>
      exact hk G (fun _ hx => hx) e₁ e₂ he
  | setDiscriminant dst tagTy tagVal =>
      exact compilePlaceAddr_wf dst hf he fun G' hsub _ _ ha =>
        .store (ArgRel.imm (t := tagTy.toQbeTy) tagVal) ha
          (hk G' hsub e₁ e₂ (SEnv.rel_mono hsub he))
  | assign dst rhs =>
      cases dst with
      | «local» id =>
          cases hf with
          | none =>
              exact compileValue_wf rhs .none he fun G' hsub s' _ _ hr =>
                hk G' hsub _ _ (SEnv.rel_set id s' (SEnv.rel_mono hsub he) hr)
          | some hfp =>
              dsimp only [compileStmt]
              cases lookupStackSlot _ id with
              | none =>
                  exact compileValue_wf rhs (.some hfp) he fun G' hsub s' _ _ hr =>
                    hk G' hsub _ _ (SEnv.rel_set id s' (SEnv.rel_mono hsub he) hr)
              | some entry =>
                  rcases entry with ⟨off, ty⟩
                  dsimp only
                  cases STy.ofMrType ty with
                  | none => exact .hlt
                  | some expected =>
                      exact compileValue_wf rhs (.some hfp) he fun G1 hsub1 actual _ _ hr => by
                        dsimp only
                        by_cases heq : actual = expected
                        · subst heq; rw [dite_eq_left rfl, dite_eq_left rfl]
                          by_cases h0 : (off == 0) = true
                          · rw [ite_eq_left h0, ite_eq_left h0]
                            exact emitStoreScalar_wf hr (argRel_mono hsub1 hfp)
                              (hk G1 hsub1 _ _ (SEnv.rel_mono hsub1 he))
                          · rw [ite_eq_right h0, ite_eq_right h0]
                            exact letOp2_wf (.add i64) (argRel_mono hsub1 hfp)
                              (ArgRel.imm (t := i64) _) fun a₁ a₂ =>
                                emitStoreScalar_wf
                                  (SVal.rel_mono (fun _ hx => List.mem_cons_of_mem _ hx) hr)
                                  (ArgRel.var (v₁ := a₁) (v₂ := a₂) (List.mem_cons_self ..))
                                  (hk _ (fun _ hx => List.mem_cons_of_mem _ (hsub1 _ hx)) _ _
                                    (SEnv.rel_mono
                                      (fun _ hx => List.mem_cons_of_mem _ (hsub1 _ hx)) he))
                        · rw [dite_eq_right heq, dite_eq_right heq]; exact .hlt
      | deref ptrExpr ty =>
          dsimp only [compileStmt]
          cases STy.ofMrType ty with
          | none => exact .hlt
          | some expected =>
              exact compileValue_wf rhs hf he fun _ hsub1 actual _ _ hr => by
                dsimp only
                by_cases heq : actual = expected
                · subst heq; rw [dite_eq_left rfl, dite_eq_left rfl]
                  exact compileValue_wf ptrExpr (hf.mono hsub1) (SEnv.rel_mono hsub1 he)
                    fun G2 hsub2 _ _ _ hp => by
                      cases hp with
                      | ptr ha =>
                          exact emitStoreScalar_wf (SVal.rel_mono hsub2 hr) ha
                            (hk G2 (fun _ hx => hsub2 _ (hsub1 _ hx)) _ _
                              (SEnv.rel_mono (fun _ hx => hsub2 _ (hsub1 _ hx)) he))
                      | _ => exact .hlt
                · rw [dite_eq_right heq, dite_eq_right heq]; exact .hlt
      | field base idx ty =>
          exact compileAssignPlace_wf hf he ty (.field base idx ty) rhs hk
      | index base idxExpr elemTy bound =>
          exact compileAssignPlace_wf hf he elemTy (.index base idxExpr elemTy bound) rhs hk
      | downcast base tagTy variant payloadTy =>
          exact compileAssignPlace_wf hf he payloadTy
            (.downcast base tagTy variant payloadTy) rhs hk

private theorem compileSwitchTargets_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {rs : List Ty} {locals : List STy} {numBlocks : Nat} {D : Ctx L₁ L₂}
    {Js₁ : Tup L₁ (List.replicate numBlocks (flatTysList locals))}
    {Js₂ : Tup L₂ (List.replicate numBlocks (flatTysList locals))}
    (hJs : ∀ x, x ∈ Tup.zip Js₁ Js₂ → x ∈ D) (it : IntType)
    (targets : List (BitVec it.bits × BbId)) (otherwise : BbId) :
    ∀ {G : Ctx V₁ V₂} {e₁ : SEnv V₁ locals} {e₂ : SEnv V₂ locals}, SEnv.rel G e₁ e₂ →
      ∀ {d₁ : Arg V₁ it.toQbeTy} {d₂ : Arg V₂ it.toQbeTy}, ArgRel G it.toQbeTy d₁ d₂ →
      Wf G D (compileSwitchTargets (rs := rs) Js₁ e₁ it d₁ targets otherwise)
        (compileSwitchTargets Js₂ e₂ it d₂ targets otherwise) := by
  induction targets with
  | nil => intro _ _ _ he _ _ _; exact jumpBlock_wf hJs otherwise he
  | cons hd rest ih =>
      rcases hd with ⟨pat, tgt⟩
      intro _ _ _ he _ _ hdRel
      exact letOp2_wf _ hdRel (ArgRel.imm (t := it.toQbeTy) pat) fun _ _ =>
        .jnz (.var (List.mem_cons_self ..))
          (jumpBlock_wf hJs tgt (SEnv.rel_mono (fun _ hx => List.mem_cons_of_mem _ hx) he))
          (ih (SEnv.rel_mono (fun _ hx => List.mem_cons_of_mem _ hx) he)
            (argRel_mono (fun _ hx => List.mem_cons_of_mem _ hx) hdRel))

private theorem compileTerm_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {locals : List STy} {numBlocks : Nat} {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    (sigs : List CompiledSig) (retTy : STy) (hret : retTy.flatTys = rs) (retLocal : LocalId)
    {f₁ : FrameCtx V₁} {f₂ : FrameCtx V₂} (hf : FrameCtxRel G f₁ f₂)
    {Js₁ : Tup L₁ (List.replicate numBlocks (flatTysList locals))}
    {Js₂ : Tup L₂ (List.replicate numBlocks (flatTysList locals))}
    (hJs : ∀ x, x ∈ Tup.zip Js₁ Js₂ → x ∈ D)
    {e₁ : SEnv V₁ locals} {e₂ : SEnv V₂ locals} (he : SEnv.rel G e₁ e₂) (t : Terminator) :
    Wf G D (compileTerm sigs retTy hret retLocal f₁ Js₁ e₁ t)
      (compileTerm sigs retTy hret retLocal f₂ Js₂ e₂ t) := by
  cases t with
  | goto target => exact jumpBlock_wf hJs target he
  | switchInt discr it targets otherwise =>
      dsimp only [compileTerm]
      exact compileValue_wf discr hf he fun G' hsub _ _ _ hr => by
        cases hr with
        | @int it' v₁ v₂ hd =>
            change Wf G' D
              (if h : it' = it then compileSwitchTargets Js₁ e₁ it (h ▸ v₁) targets otherwise
               else .hlt)
              (if h : it' = it then compileSwitchTargets Js₂ e₂ it (h ▸ v₂) targets otherwise
               else .hlt)
            by_cases heq : it' = it
            · subst heq; rw [dite_eq_left rfl, dite_eq_left rfl]
              exact compileSwitchTargets_wf hJs _ targets otherwise (SEnv.rel_mono hsub he) hd
            · rw [dite_eq_right heq, dite_eq_right heq]; exact .hlt
        | _ => exact .hlt
  | call callee argExprs dest nextBb =>
      dsimp only [compileTerm]
      cases lookupSig sigs callee with
      | none => exact .hlt
      | some entry =>
          rcases entry with ⟨paramTys, calleeRetTy⟩
          exact compileArgList_wf paramTys argExprs hf he fun _ hsub _ _ ha =>
            .call callee ha fun res₁ res₂ =>
              jumpBlock_wf hJs nextBb
                (SEnv.rel_set dest calleeRetTy
                  (SEnv.rel_mono (fun _ hx => List.mem_append_right _ (hsub _ hx)) he)
                  (SVal.rel_ofTup calleeRetTy res₁ res₂
                    (fun _ hx => List.mem_append_left _ hx)))
  | ret =>
      dsimp only [compileTerm]
      have hreg : Wf G D
          (match SEnv.get? e₁ retLocal with
            | some ⟨s, sv⟩ => if h : s = retTy then .ret (hret ▸ (h ▸ sv).toTup) else .hlt
            | none => .hlt)
          (match SEnv.get? e₂ retLocal with
            | some ⟨s, sv⟩ => if h : s = retTy then .ret (hret ▸ (h ▸ sv).toTup) else .hlt
            | none => .hlt) := by
        have hg := SEnv.rel_get? retLocal he
        cases h1 : SEnv.get? e₁ retLocal with
        | none =>
            cases h2 : SEnv.get? e₂ retLocal with
            | none => exact .hlt
            | some _ => rw [h1, h2] at hg; exact hg.elim
        | some v1 =>
            cases h2 : SEnv.get? e₂ retLocal with
            | none => rw [h1, h2] at hg; exact hg.elim
            | some v2 =>
                rcases v1 with ⟨s1, r1⟩; rcases v2 with ⟨s2, r2⟩
                rw [h1, h2] at hg; obtain ⟨rfl, hr⟩ := hg
                dsimp only
                by_cases heq : s1 = retTy
                · subst heq; subst hret; rw [dite_eq_left rfl, dite_eq_left rfl]
                  exact .ret (SVal.rel_toTup hr)
                · rw [dite_eq_right heq, dite_eq_right heq]; exact .hlt
      cases hf with
      | none => exact hreg
      | some hfp =>
          dsimp only
          cases lookupStackSlot _ retLocal with
          | none => exact hreg
          | some entry =>
              rcases entry with ⟨off, ty⟩
              dsimp only
              cases STy.ofMrType ty with
              | none => exact .hlt
              | some s =>
                  dsimp only
                  by_cases heq : s = retTy
                  · subst heq; subst hret; rw [dite_eq_left rfl, dite_eq_left rfl]
                    by_cases h0 : (off == 0) = true
                    · rw [ite_eq_left h0, ite_eq_left h0]
                      exact emitLoadScalar_wf s hfp fun _ _ _ _ hu => .ret (SVal.rel_toTup hu)
                    · rw [ite_eq_right h0, ite_eq_right h0]
                      exact letOp2_wf (.add i64) hfp (ArgRel.imm (t := i64) _) fun a₁ a₂ =>
                        emitLoadScalar_wf s
                          (ArgRel.var (v₁ := a₁) (v₂ := a₂) (List.mem_cons_self ..))
                          fun _ _ _ _ hu => .ret (SVal.rel_toTup hu)
                  · rw [dite_eq_right heq, dite_eq_right heq]; exact .hlt
  | abort => exact .exit mrAbortSym .nil
  | unreachable => exact .hlt

private theorem compileBlockFrom_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {locals : List STy} {numBlocks : Nat} {D : Ctx L₁ L₂}
    (sigs : List CompiledSig) (retTy : STy) (hret : retTy.flatTys = rs) (retLocal : LocalId)
    {Js₁ : Tup L₁ (List.replicate numBlocks (flatTysList locals))}
    {Js₂ : Tup L₂ (List.replicate numBlocks (flatTysList locals))}
    (hJs : ∀ x, x ∈ Tup.zip Js₁ Js₂ → x ∈ D)
    (stmts : List Stmt) (term : Terminator) :
    ∀ {G : Ctx V₁ V₂} {f₁ : FrameCtx V₁} {f₂ : FrameCtx V₂}, FrameCtxRel G f₁ f₂ →
      ∀ {e₁ : SEnv V₁ locals} {e₂ : SEnv V₂ locals}, SEnv.rel G e₁ e₂ →
      Wf G D (compileBlockFrom sigs retTy hret retLocal f₁ Js₁ e₁ stmts term)
        (compileBlockFrom sigs retTy hret retLocal f₂ Js₂ e₂ stmts term) := by
  induction stmts with
  | nil => intro _ _ _ hf _ _ he; exact compileTerm_wf sigs retTy hret retLocal hf hJs he term
  | cons s rest ih =>
      intro _ _ _ hf _ _ he
      exact compileStmt_wf hf he s fun _ hsub _ _ he' => ih (hf.mono hsub) he'

private theorem compileBlocks_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {locals : List STy} {numBlocks : Nat} {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    (sigs : List CompiledSig) (retTy : STy) (hret : retTy.flatTys = rs) (retLocal : LocalId)
    {f₁ : FrameCtx V₁} {f₂ : FrameCtx V₂} (hf : FrameCtxRel G f₁ f₂)
    {Js₁ : Tup L₁ (List.replicate numBlocks (flatTysList locals))}
    {Js₂ : Tup L₂ (List.replicate numBlocks (flatTysList locals))}
    (hJs : ∀ x, x ∈ Tup.zip Js₁ Js₂ → x ∈ D) (blks : List BasicBlock) :
    WfB G D (compileBlocks sigs retTy hret retLocal f₁ Js₁ blks)
      (compileBlocks sigs retTy hret retLocal f₂ Js₂ blks) := by
  induction blks with
  | nil => exact .nil
  | cons blk rest ih =>
      exact .cons
        (fun xs₁ xs₂ =>
          compileBlockFrom_wf sigs retTy hret retLocal hJs blk.stmts blk.term
            (hf.mono (fun _ hx => List.mem_append_right _ hx))
            (SEnv.rel_unpack locals xs₁ xs₂ (fun _ hx => List.mem_append_left _ hx)))
        ih

/-- Every parsed MiniRust function compiles to a PHOAS-well-formed `LeanQbe.T.Fn`. -/
theorem compileParsedFn_wf (sigs : List CompiledSig) (pf : ParsedFunc) :
    (compileParsedFn sigs pf).Wf := by
  intro V₁ V₂ L₁ L₂ xs₁ xs₂
  unfold compileParsedFn compileParsedBody
  dsimp only
  rcases pf with ⟨func, localTys, argTys, retTy, frameSlots, frameSize⟩
  cases frameSlots with
  | nil =>
      dsimp only [ParsedFunc.hasFrame, ParsedFunc.qbeArgTys, List.isEmpty, Bool.not_true,
        Bool.false_eq_true, ↓reduceDIte] at xs₁ xs₂ ⊢
      refine .group ?_ ?_
      · intro Js₁ Js₂
        exact compileBlocks_wf sigs retTy rfl func.retLocal
          .none (fun _ hx => List.mem_append_left _ hx) func.blocks
      · intro Js₁ Js₂
        exact jumpBlock_wf (fun _ hx => List.mem_append_left _ hx) func.start
          (SEnv.rel_initFromArgs func.args
            (SEnv.rel_unpackArgs argTys xs₁ xs₂ (fun _ hx => hx)))
  | cons _ _ =>
      dsimp only [ParsedFunc.hasFrame, ParsedFunc.qbeArgTys, List.isEmpty, Bool.not_false,
        ↓reduceDIte] at xs₁ xs₂ ⊢
      have hsp := tupSplit_zip (flatTysList argTys) xs₁ xs₂
      have hfpMem : ⟨i64, (tupSplit (flatTysList argTys) xs₁).2.1,
          (tupSplit (flatTysList argTys) xs₂).2.1⟩ ∈ Tup.zip xs₁ xs₂ :=
        hsp ▸ List.mem_append_right _ (List.mem_cons_self ..)
      refine .group ?_ ?_
      · intro Js₁ Js₂
        exact compileBlocks_wf sigs retTy rfl func.retLocal
          (.some (.var hfpMem)) (fun _ hx => List.mem_append_left _ hx) func.blocks
      · intro Js₁ Js₂
        exact jumpBlock_wf (fun _ hx => List.mem_append_left _ hx) func.start
          (SEnv.rel_initFromArgs func.args
            (SEnv.rel_unpackArgs argTys _ _
              (fun _ hx => hsp ▸ List.mem_append_left _ hx)))

/-- Every compiled MiniRust function satisfies `LeanQbe.T.Fn.Wf`. -/
theorem compileFunc_wf {sigs : List CompiledSig} {f : MrFunc} {fn : Fn}
    (h : compileFunc sigs f = some fn) : fn.Wf := by
  unfold compileFunc at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨pf, _, rfl⟩ := h
  exact compileParsedFn_wf sigs pf

/-! ## 3. Call-Graph Well-Formedness (`Fn.callsOk`) -/

private theorem lookupSig_mem {sigs : List CompiledSig} {name : FnName}
    {paramTys : List STy} {retTy : STy}
    (h : lookupSig sigs name = some (paramTys, retTy)) :
    (name, paramTys, retTy) ∈ sigs := by
  unfold lookupSig at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨n, ps, rt⟩, hfind, heq⟩ := h
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, rfl⟩
  have hmem := List.mem_of_find?_eq_some hfind
  have hnm : n = name :=
    beq_iff_eq.mp (List.find?_some (p := fun entry : CompiledSig => entry.1 == name) hfind)
  subst hnm
  exact hmem

private theorem letOp1_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {t r : Ty} (c : OpCode [t] [r]) (a : Arg (fun _ => Unit) t)
    {k : Arg (fun _ => Unit) r → Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hk : (k (.var ())).callsOk allowed exits) :
    (letOp1 c a k).callsOk allowed exits := hk

private theorem letOp2_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {t u r : Ty} (c : OpCode [t, u] [r]) (a : Arg (fun _ => Unit) t) (b : Arg (fun _ => Unit) u)
    {k : Arg (fun _ => Unit) r → Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hk : (k (.var ())).callsOk allowed exits) :
    (letOp2 c a b k).callsOk allowed exits := hk

private theorem jumpBlock_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {locals : List STy} {numBlocks : Nat}
    (Js : Tup (fun _ => Unit) (List.replicate numBlocks (flatTysList locals)))
    (target : BbId) (env : SEnv (fun _ => Unit) locals) :
    (jumpBlock (rs := rs) Js target env).callsOk allowed exits := by
  unfold jumpBlock
  cases lookupRepLabel numBlocks Js target <;> trivial

private theorem emitLoadScalar_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    (s : STy) (a : Arg (fun _ => Unit) i64)
    {k : SVal (fun _ => Unit) s → Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hk : ∀ v, (k v).callsOk allowed exits) :
    (emitLoadScalar s a k).callsOk allowed exits := by
  cases s <;> exact hk _

private theorem emitStoreScalar_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {s : STy} (v : SVal (fun _ => Unit) s) (a : Arg (fun _ => Unit) i64)
    {k : Expr (fun _ => Unit) (fun _ => Unit) rs} (hk : k.callsOk allowed exits) :
    (emitStoreScalar v a k).callsOk allowed exits := by
  cases v <;> exact hk

private theorem emitIntCast_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    (src dst : IntType) (a : Arg (fun _ => Unit) src.toQbeTy)
    {k : Arg (fun _ => Unit) dst.toQbeTy → Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hk : ∀ r, (k r).callsOk allowed exits) :
    (emitIntCast src dst a k).callsOk allowed exits := by
  unfold emitIntCast
  by_cases h : src.bits = dst.bits
  · rw [dite_eq_left h]; exact hk _
  · rw [dite_eq_right h]
    by_cases hlt : src.bits < dst.bits
    · rw [ite_eq_left hlt]; exact letOp1_callsOk _ _ (hk _)
    · rw [ite_eq_right hlt]; exact letOp1_callsOk _ _ (hk _)

private theorem emitUnOp_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {s : STy} (op : UnOp) (v : SVal (fun _ => Unit) s)
    {k : ((s : STy) × SVal (fun _ => Unit) s) → Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hk : ∀ r, (k r).callsOk allowed exits) :
    (emitUnOp op v k).callsOk allowed exits := by
  cases op with
  | neg it | bitNot it =>
      cases v with
      | @int it' _ =>
          dsimp only [emitUnOp]
          by_cases h : it' = it
          · rw [dite_eq_left h]; exact letOp1_callsOk _ _ (hk _)
          · rw [dite_eq_right h]; trivial
      | _ => trivial
  | boolNot =>
      cases v with
      | bool _ =>
          dsimp only [emitUnOp]
          exact letOp1_callsOk _ _ (hk _)
      | _ => trivial

private theorem dite_intBinOp_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {it1 it2 it : IntType} {r : Ty} {s' : STy}
    (c : OpCode [it.toQbeTy, it.toQbeTy] [r])
    (wrap : Arg (fun _ => Unit) r → SVal (fun _ => Unit) s')
    (x : Arg (fun _ => Unit) it1.toQbeTy) (y : Arg (fun _ => Unit) it2.toQbeTy)
    {k : ((s : STy) × SVal (fun _ => Unit) s) → Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hk : ∀ res, (k res).callsOk allowed exits) :
    (if h : it1 = it ∧ it2 = it then
      letOp2 c (h.1 ▸ x) (h.2 ▸ y) fun v => k ⟨s', wrap v⟩
    else .hlt).callsOk allowed exits := by
  by_cases h : it1 = it ∧ it2 = it
  · rw [dite_eq_left h]; exact letOp2_callsOk _ _ _ (hk _)
  · rw [dite_eq_right h]; trivial

private theorem emitIntBinOp_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {it1 it2 : IntType} (op : BinOp)
    (x : Arg (fun _ => Unit) it1.toQbeTy) (y : Arg (fun _ => Unit) it2.toQbeTy)
    {k : ((s : STy) × SVal (fun _ => Unit) s) → Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hk : ∀ r, (k r).callsOk allowed exits) :
    (emitIntBinOp op x y k).callsOk allowed exits := by
  cases op with
  | add _ | sub _ | mul _ | div _ | rem _ | bitAnd _ | bitOr _ | bitXor _ | shl _ | shr _ =>
      exact dite_intBinOp_callsOk _ SVal.int x y hk
  | eq _ | ne _ | lt _ | le _ | gt _ | ge _ =>
      exact dite_intBinOp_callsOk _ SVal.bool x y hk
  | ptrAdd => trivial

private theorem emitBinOp_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {s1 s2 : STy} (op : BinOp) (v1 : SVal (fun _ => Unit) s1) (v2 : SVal (fun _ => Unit) s2)
    {k : ((s : STy) × SVal (fun _ => Unit) s) → Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hk : ∀ r, (k r).callsOk allowed exits) :
    (emitBinOp op v1 v2 k).callsOk allowed exits := by
  cases v1 with
  | unit | bool _ => trivial
  | int x =>
      cases v2 with
      | int y => exact emitIntBinOp_callsOk op x y hk
      | _ => trivial
  | ptr _ =>
      cases v2 with
      | @int it' _ =>
          cases op with
          | ptrAdd =>
              dsimp only [emitBinOp]
              by_cases h : it' = IntType.u64 ∨ it' = IntType.i64
              · rw [dite_eq_left h]; exact letOp2_callsOk _ _ _ (hk _)
              · rw [dite_eq_right h]; trivial
          | _ => trivial
      | _ => trivial

private theorem emitCast_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {s : STy} (op : CastOp) (v : SVal (fun _ => Unit) s)
    {k : ((s : STy) × SVal (fun _ => Unit) s) → Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hk : ∀ r, (k r).callsOk allowed exits) :
    (emitCast op v k).callsOk allowed exits := by
  cases op with
  | intToInt src dst =>
      cases v with
      | @int it' _ =>
          dsimp only [emitCast]
          by_cases h : it' = src
          · rw [dite_eq_left h]; exact emitIntCast_callsOk src dst _ (fun _ => hk _)
          · rw [dite_eq_right h]; trivial
      | _ => trivial
  | boolToInt _ =>
      cases v with
      | bool _ =>
          dsimp only [emitCast]
          exact letOp1_callsOk _ _ (hk _)
      | _ => trivial
  | intToPtr src =>
      cases v with
      | @int it' _ =>
          dsimp only [emitCast]
          by_cases h : it' = src
          · rw [dite_eq_left h]
            by_cases h64 : src.bits = 64
            · rw [dite_eq_left h64]; exact hk _
            · rw [dite_eq_right h64]; exact letOp1_callsOk _ _ (hk _)
          · rw [dite_eq_right h]; trivial
      | _ => trivial
  | ptrToInt dst =>
      cases v with
      | ptr _ =>
          dsimp only [emitCast]
          by_cases h64 : dst.bits = 64
          · rw [dite_eq_left h64]; exact hk _
          · rw [dite_eq_right h64]; exact letOp1_callsOk _ _ (hk _)
      | _ => trivial

private theorem emitIndexBound_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    (a : Arg (fun _ => Unit) i64) (bound : Option Nat)
    {k : Expr (fun _ => Unit) (fun _ => Unit) rs} (hk : k.callsOk allowed exits) :
    (emitIndexBound a bound k).callsOk allowed exits := by
  cases bound with
  | none => exact hk
  | some n =>
      dsimp only [emitIndexBound]
      by_cases hlt : n < 2 ^ 64
      · rw [ite_eq_left hlt]; exact letOp2_callsOk _ _ _ ⟨hk, trivial⟩
      · rw [ite_eq_right hlt]; exact hk

private theorem emitIndexTail_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {it : IntType} (a : Arg (fun _ => Unit) i64) (idxArg : Arg (fun _ => Unit) it.toQbeTy)
    (stride : Nat) (bound : Option Nat)
    {k : Arg (fun _ => Unit) i64 → Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hk : ∀ r, (k r).callsOk allowed exits) :
    (if h64 : it.bits = 64 then
      let idx64 := castArg (congrArg Ty.bits h64) idxArg
      emitIndexBound idx64 bound
        (letOp2 (.mul i64) idx64 (.imm (BitVec.ofNat 64 stride)) fun off =>
          letOp2 (.add i64) a off k)
    else
      letOp1 (.zext it.bits 64) idxArg fun idx64 =>
        emitIndexBound idx64 bound
          (letOp2 (.mul i64) idx64 (.imm (BitVec.ofNat 64 stride)) fun off =>
            letOp2 (.add i64) a off k)).callsOk allowed exits := by
  by_cases h64 : it.bits = 64
  · rw [dite_eq_left h64]
    exact emitIndexBound_callsOk _ bound
      (letOp2_callsOk (.mul i64) _ _ (letOp2_callsOk (.add i64) _ _ (hk _)))
  · rw [dite_eq_right h64]
    exact letOp1_callsOk (.zext it.bits 64) _
      (emitIndexBound_callsOk _ bound
        (letOp2_callsOk (.mul i64) _ _ (letOp2_callsOk (.add i64) _ _ (hk _))))

mutual
  private theorem compileValue_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
      {locals : List STy}
      (frame : FrameCtx (fun _ => Unit)) (env : SEnv (fun _ => Unit) locals) (val : ValueExpr)
      {k : ((s : STy) × SVal (fun _ => Unit) s) → Expr (fun _ => Unit) (fun _ => Unit) rs}
      (hk : ∀ r, (k r).callsOk allowed exits) :
      (compileValue frame env val k).callsOk allowed exits := by
    cases val with
    | constInt _ _ | constBool _ => exact hk _
    | load p => exact compilePlaceLoad_callsOk frame env p hk
    | addrOf p => exact compilePlaceAddr_callsOk frame env p (fun _ => hk _)
    | readDiscriminant p tagTy =>
        exact compilePlaceAddr_callsOk frame env p fun a =>
          emitLoadScalar_callsOk (.int tagTy) a (fun _ => hk _)
    | unOp op e =>
        exact compileValue_callsOk frame env e (fun ⟨_, v⟩ => emitUnOp_callsOk op v hk)
    | binOp op ea eb =>
        exact compileValue_callsOk frame env ea fun ⟨_, v1⟩ =>
          compileValue_callsOk frame env eb fun ⟨_, v2⟩ => emitBinOp_callsOk op v1 v2 hk
    | cast op e =>
        exact compileValue_callsOk frame env e (fun ⟨_, v⟩ => emitCast_callsOk op v hk)
    | tuple es =>
        cases es with
        | nil => exact hk _
        | cons _ _ => trivial
  termination_by structural val

  private theorem compilePlaceAddr_callsOk {allowed : List SigEntry} {exits : List Sym}
      {rs : List Ty} {locals : List STy}
      (frame : FrameCtx (fun _ => Unit)) (env : SEnv (fun _ => Unit) locals) (p : PlaceExpr)
      {k : Arg (fun _ => Unit) i64 → Expr (fun _ => Unit) (fun _ => Unit) rs}
      (hk : ∀ a, (k a).callsOk allowed exits) :
      (compilePlaceAddr frame env p k).callsOk allowed exits := by
    cases p with
    | «local» id =>
        cases frame with
        | none => trivial
        | some pair =>
            rcases pair with ⟨fp, slots⟩
            dsimp only [compilePlaceAddr]
            cases lookupStackSlot slots id with
            | none => trivial
            | some entry =>
                rcases entry with ⟨off, _⟩
                dsimp only
                by_cases h0 : (off == 0) = true
                · rw [ite_eq_left h0]; exact hk _
                · rw [ite_eq_right h0]; exact letOp2_callsOk _ _ _ (hk _)
    | deref ptrExpr _ =>
        dsimp only [compilePlaceAddr]
        exact compileValue_callsOk frame env ptrExpr fun ⟨_, sv⟩ => by
          cases sv <;> first | exact hk _ | trivial
    | field base _ _ =>
        dsimp only [compilePlaceAddr]
        exact compilePlaceAddr_callsOk frame env base fun _ => letOp2_callsOk _ _ _ (hk _)
    | index base idxExpr elemTy bound =>
        dsimp only [compilePlaceAddr]
        exact compilePlaceAddr_callsOk frame env base fun a =>
          compileValue_callsOk frame env idxExpr fun ⟨_, sv⟩ => by
            cases sv with
            | int idxArg =>
                exact emitIndexTail_callsOk a idxArg (elemTy.elemStride TargetSpec.x64) bound hk
            | _ => trivial
    | downcast base _ _ _ =>
        dsimp only [compilePlaceAddr]
        exact compilePlaceAddr_callsOk frame env base fun _ =>
          letOp2_callsOk (.add i64) _ _ (hk _)
  termination_by structural p

  private theorem compilePlaceLoad_callsOk {allowed : List SigEntry} {exits : List Sym}
      {rs : List Ty} {locals : List STy}
      (frame : FrameCtx (fun _ => Unit)) (env : SEnv (fun _ => Unit) locals) (p : PlaceExpr)
      {k : ((s : STy) × SVal (fun _ => Unit) s) → Expr (fun _ => Unit) (fun _ => Unit) rs}
      (hk : ∀ r, (k r).callsOk allowed exits) :
      (compilePlaceLoad frame env p k).callsOk allowed exits := by
    cases p with
    | «local» id =>
        cases frame with
        | none =>
            dsimp only [compilePlaceLoad]
            cases SEnv.get? env id <;> first | trivial | exact hk _
        | some pair =>
            rcases pair with ⟨fp, slots⟩
            dsimp only [compilePlaceLoad]
            cases lookupStackSlot slots id with
            | none =>
                dsimp only
                cases SEnv.get? env id <;> first | trivial | exact hk _
            | some entry =>
                rcases entry with ⟨off, ty⟩
                dsimp only
                cases STy.ofMrType ty with
                | none => trivial
                | some s =>
                    dsimp only
                    by_cases h0 : (off == 0) = true
                    · rw [ite_eq_left h0]; exact emitLoadScalar_callsOk s _ (fun _ => hk _)
                    · rw [ite_eq_right h0]
                      exact letOp2_callsOk _ _ _ (emitLoadScalar_callsOk s _ (fun _ => hk _))
    | deref ptrExpr ty =>
        dsimp only [compilePlaceLoad]
        cases STy.ofMrType ty with
        | none => trivial
        | some s =>
            exact compileValue_callsOk frame env ptrExpr fun ⟨_, sv⟩ => by
              cases sv with
              | ptr a => exact emitLoadScalar_callsOk s a (fun _ => hk _)
              | _ => trivial
    | field base _ ty =>
        dsimp only [compilePlaceLoad]
        cases STy.ofMrType ty with
        | none => trivial
        | some s =>
            exact compilePlaceAddr_callsOk frame env base fun _ =>
              letOp2_callsOk _ _ _ (emitLoadScalar_callsOk s _ (fun _ => hk _))
    | index base idxExpr elemTy bound =>
        dsimp only [compilePlaceLoad]
        cases STy.ofMrType elemTy with
        | none => trivial
        | some s =>
            exact compilePlaceAddr_callsOk frame env base fun a =>
              compileValue_callsOk frame env idxExpr fun ⟨_, sv⟩ => by
                cases sv with
                | int idxArg =>
                    exact emitIndexTail_callsOk a idxArg (elemTy.elemStride TargetSpec.x64) bound
                      fun ea => emitLoadScalar_callsOk s ea (fun _ => hk _)
                | _ => trivial
    | downcast base _ _ payloadTy =>
        dsimp only [compilePlaceLoad]
        cases STy.ofMrType payloadTy with
        | none => trivial
        | some s =>
            exact compilePlaceAddr_callsOk frame env base fun _ =>
              letOp2_callsOk (.add i64) _ _ (emitLoadScalar_callsOk s _ (fun _ => hk _))
  termination_by structural p
end

private theorem compileArgList_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {locals : List STy}
    (frame : FrameCtx (fun _ => Unit)) (env : SEnv (fun _ => Unit) locals) :
    ∀ (expectedTys : List STy) (es : List ValueExpr)
      {k : Tup (Arg (fun _ => Unit)) (flatTysList expectedTys) →
        Expr (fun _ => Unit) (fun _ => Unit) rs},
      (∀ a, (k a).callsOk allowed exits) →
      (compileArgList frame env expectedTys es k).callsOk allowed exits
  | [], [], _, hk => hk ()
  | s :: rest, e :: es, _, hk =>
      compileValue_callsOk frame env e fun ⟨s', _⟩ => by
        dsimp only [compileArgList]
        by_cases heq : s' = s
        · subst heq; rw [dite_eq_left rfl]
          exact compileArgList_callsOk frame env rest es (fun _ => hk _)
        · rw [dite_eq_right heq]; trivial
  | [], _ :: _, _, _ => trivial
  | _ :: _, [], _, _ => trivial

private theorem compileAssignPlace_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} {locals : List STy}
    (frame : FrameCtx (fun _ => Unit)) (env : SEnv (fun _ => Unit) locals)
    (ty : MrType) (dst : PlaceExpr) (rhs : ValueExpr)
    {k : SEnv (fun _ => Unit) locals → Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hk : ∀ e, (k e).callsOk allowed exits) :
    ((match STy.ofMrType ty with
      | none => .hlt
      | some expected =>
          compileValue frame env rhs fun ⟨actual, sv⟩ =>
            if h : actual = expected then
              compilePlaceAddr frame env dst fun a => emitStoreScalar (h ▸ sv) a (k env)
            else .hlt) : Expr (fun _ => Unit) (fun _ => Unit) rs).callsOk allowed exits := by
  cases STy.ofMrType ty with
  | none => trivial
  | some expected =>
      exact compileValue_callsOk frame env rhs fun ⟨actual, _⟩ => by
        dsimp only
        by_cases heq : actual = expected
        · subst heq; rw [dite_eq_left rfl]
          exact compilePlaceAddr_callsOk frame env dst fun a =>
            emitStoreScalar_callsOk _ a (hk _)
        · rw [dite_eq_right heq]; trivial

private theorem compileStmt_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {locals : List STy}
    (frame : FrameCtx (fun _ => Unit)) (env : SEnv (fun _ => Unit) locals) (s : Stmt)
    {k : SEnv (fun _ => Unit) locals → Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hk : ∀ e, (k e).callsOk allowed exits) :
    (compileStmt frame env s k).callsOk allowed exits := by
  cases s with
  | nop | storageLive _ | storageDead _ | deinit _ => exact hk _
  | setDiscriminant dst _ _ =>
      exact compilePlaceAddr_callsOk frame env dst fun _ => hk _
  | assign dst rhs =>
      cases dst with
      | «local» id =>
          cases frame with
          | none => exact compileValue_callsOk none env rhs (fun _ => hk _)
          | some pair =>
              rcases pair with ⟨fp, slots⟩
              dsimp only [compileStmt]
              cases lookupStackSlot slots id with
              | none => exact compileValue_callsOk (some (fp, slots)) env rhs (fun _ => hk _)
              | some entry =>
                  rcases entry with ⟨off, ty⟩
                  dsimp only
                  cases STy.ofMrType ty with
                  | none => trivial
                  | some expected =>
                      exact compileValue_callsOk (.some (fp, slots)) env rhs fun ⟨actual, _⟩ => by
                        dsimp only
                        by_cases heq : actual = expected
                        · subst heq; rw [dite_eq_left rfl]
                          by_cases h0 : (off == 0) = true
                          · rw [ite_eq_left h0]; exact emitStoreScalar_callsOk _ _ (hk _)
                          · rw [ite_eq_right h0]
                            exact letOp2_callsOk _ _ _ (emitStoreScalar_callsOk _ _ (hk _))
                        · rw [dite_eq_right heq]; trivial
      | deref ptrExpr ty =>
          dsimp only [compileStmt]
          cases STy.ofMrType ty with
          | none => trivial
          | some expected =>
              exact compileValue_callsOk frame env rhs fun ⟨actual, _⟩ => by
                dsimp only
                by_cases heq : actual = expected
                · subst heq; rw [dite_eq_left rfl]
                  exact compileValue_callsOk frame env ptrExpr fun ⟨_, sv⟩ => by
                    cases sv with
                    | ptr a => exact emitStoreScalar_callsOk _ a (hk _)
                    | _ => trivial
                · rw [dite_eq_right heq]; trivial
      | field base idx ty =>
          exact compileAssignPlace_callsOk frame env ty (.field base idx ty) rhs hk
      | index base idxExpr elemTy bound =>
          exact compileAssignPlace_callsOk frame env elemTy
            (.index base idxExpr elemTy bound) rhs hk
      | downcast base tagTy variant payloadTy =>
          exact compileAssignPlace_callsOk frame env payloadTy
            (.downcast base tagTy variant payloadTy) rhs hk

private theorem compileSwitchTargets_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} {locals : List STy} {numBlocks : Nat}
    (Js : Tup (fun _ => Unit) (List.replicate numBlocks (flatTysList locals)))
    (env : SEnv (fun _ => Unit) locals) (it : IntType) (d : Arg (fun _ => Unit) it.toQbeTy)
    (targets : List (BitVec it.bits × BbId)) (otherwise : BbId) :
    (compileSwitchTargets (rs := rs) Js env it d targets otherwise).callsOk allowed exits := by
  induction targets with
  | nil => exact jumpBlock_callsOk Js otherwise env
  | cons hd _ ih => exact ⟨jumpBlock_callsOk Js hd.2 env, ih⟩

private theorem compileTerm_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {locals : List STy} {numBlocks : Nat}
    (sigs : List CompiledSig) (retTy : STy) (hret : retTy.flatTys = rs) (retLocal : LocalId)
    (frame : FrameCtx (fun _ => Unit))
    (hsigs : ∀ nm ps rt, (nm, ps, rt) ∈ sigs → (nm, flatTysList ps, rt.flatTys) ∈ allowed)
    (Js : Tup (fun _ => Unit) (List.replicate numBlocks (flatTysList locals)))
    (env : SEnv (fun _ => Unit) locals) (t : Terminator)
    (habort : t = .abort → mrAbortSym ∈ exits) :
    (compileTerm sigs retTy hret retLocal frame Js env t).callsOk allowed exits := by
  cases t with
  | goto target => exact jumpBlock_callsOk Js target env
  | switchInt discr it targets otherwise =>
      dsimp only [compileTerm]
      exact compileValue_callsOk frame env discr fun ⟨_, sv⟩ => by
        cases sv with
        | @int it' d =>
            change (if h : it' = it then compileSwitchTargets Js env it (h ▸ d) targets otherwise
              else .hlt).callsOk allowed exits
            by_cases heq : it' = it
            · subst heq; rw [dite_eq_left rfl]
              exact compileSwitchTargets_callsOk Js env _ d targets otherwise
            · rw [dite_eq_right heq]; trivial
        | _ => trivial
  | call callee argExprs dest nextBb =>
      dsimp only [compileTerm]
      cases hlook : lookupSig sigs callee with
      | none => trivial
      | some entry =>
          rcases entry with ⟨paramTys, calleeRetTy⟩
          exact compileArgList_callsOk frame env paramTys argExprs fun _ =>
            ⟨hsigs callee paramTys calleeRetTy (lookupSig_mem hlook),
              jumpBlock_callsOk Js nextBb _⟩
  | ret =>
      dsimp only [compileTerm]
      cases frame with
      | none =>
          dsimp only
          cases SEnv.get? env retLocal with
          | none => trivial
          | some v =>
              rcases v with ⟨s, sv⟩
              change (if h : s = retTy then Expr.ret (hret ▸ (h ▸ sv).toTup) else .hlt).callsOk
                allowed exits
              by_cases heq : s = retTy
              · rw [dite_eq_left heq]; trivial
              · rw [dite_eq_right heq]; trivial
      | some pair =>
          rcases pair with ⟨fp, slots⟩
          dsimp only
          cases lookupStackSlot slots retLocal with
          | none =>
              dsimp only
              cases SEnv.get? env retLocal with
              | none => trivial
              | some v =>
                  rcases v with ⟨s, sv⟩
                  change (if h : s = retTy then Expr.ret (hret ▸ (h ▸ sv).toTup) else .hlt).callsOk
                    allowed exits
                  by_cases heq : s = retTy
                  · rw [dite_eq_left heq]; trivial
                  · rw [dite_eq_right heq]; trivial
          | some entry =>
              rcases entry with ⟨off, ty⟩
              dsimp only
              cases STy.ofMrType ty with
              | none => trivial
              | some s =>
                  dsimp only
                  by_cases heq : s = retTy
                  · rw [dite_eq_left heq]
                    by_cases h0 : (off == 0) = true
                    · rw [ite_eq_left h0]; exact emitLoadScalar_callsOk s _ (fun _ => trivial)
                    · rw [ite_eq_right h0]
                      exact letOp2_callsOk _ _ _ (emitLoadScalar_callsOk s _ (fun _ => trivial))
                  · rw [dite_eq_right heq]; trivial
  | abort => exact habort rfl
  | unreachable => trivial

private theorem compileBlockFrom_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} {locals : List STy} {numBlocks : Nat}
    (sigs : List CompiledSig) (retTy : STy) (hret : retTy.flatTys = rs) (retLocal : LocalId)
    (frame : FrameCtx (fun _ => Unit))
    (hsigs : ∀ nm ps rt, (nm, ps, rt) ∈ sigs → (nm, flatTysList ps, rt.flatTys) ∈ allowed)
    (Js : Tup (fun _ => Unit) (List.replicate numBlocks (flatTysList locals)))
    (stmts : List Stmt) (term : Terminator) (habort : term = .abort → mrAbortSym ∈ exits) :
    ∀ (env : SEnv (fun _ => Unit) locals),
      (compileBlockFrom sigs retTy hret retLocal frame Js env stmts term).callsOk
        allowed exits := by
  induction stmts with
  | nil =>
      intro env
      exact compileTerm_callsOk sigs retTy hret retLocal frame hsigs Js env term habort
  | cons s _ ih =>
      intro env
      exact compileStmt_callsOk frame env s ih

private theorem compileBlocks_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} {locals : List STy} {numBlocks : Nat}
    (sigs : List CompiledSig) (retTy : STy) (hret : retTy.flatTys = rs) (retLocal : LocalId)
    (frame : FrameCtx (fun _ => Unit))
    (hsigs : ∀ nm ps rt, (nm, ps, rt) ∈ sigs → (nm, flatTysList ps, rt.flatTys) ∈ allowed)
    (Js : Tup (fun _ => Unit) (List.replicate numBlocks (flatTysList locals)))
    (blks : List BasicBlock)
    (habort : ∀ b ∈ blks, b.term = .abort → mrAbortSym ∈ exits) :
    (compileBlocks sigs retTy hret retLocal frame Js blks).callsOk allowed exits := by
  induction blks with
  | nil => trivial
  | cons blk rest ih =>
      exact ⟨compileBlockFrom_callsOk sigs retTy hret retLocal frame hsigs Js
          blk.stmts blk.term (habort blk (List.mem_cons_self ..)) _,
        ih (fun b hb => habort b (List.mem_cons_of_mem _ hb))⟩

/-- Every compiled function without `.abort` terminators satisfies `Fn.callsOk` for any `exits`
(including `exits = []` for self-contained native images). -/
theorem compileParsedFn_callsOk_noAbort {allowed : List SigEntry} {exits : List Sym}
    {sigs : List CompiledSig} (pf : ParsedFunc)
    (hsigs : ∀ nm ps rt, (nm, ps, rt) ∈ sigs → (nm, flatTysList ps, rt.flatTys) ∈ allowed)
    (hnoAbort : ∀ b ∈ pf.func.blocks, b.term ≠ .abort) :
    (compileParsedFn sigs pf).callsOk allowed exits := by
  have habort : ∀ b ∈ pf.func.blocks, b.term = .abort → mrAbortSym ∈ exits :=
    fun b hb h => absurd h (hnoAbort b hb)
  unfold Fn.callsOk compileParsedFn compileParsedBody
  dsimp only
  by_cases hfr : pf.hasFrame = true
  · rw [dite_eq_left hfr]
    exact ⟨compileBlocks_callsOk sigs pf.retTy rfl pf.func.retLocal _ hsigs _
        pf.func.blocks habort,
      jumpBlock_callsOk _ pf.func.start _⟩
  · rw [dite_eq_right hfr]
    exact ⟨compileBlocks_callsOk sigs pf.retTy rfl pf.func.retLocal none hsigs _
        pf.func.blocks habort,
      jumpBlock_callsOk _ pf.func.start _⟩

/-- Every compiled function satisfies `Fn.callsOk` whenever `sigs` is a subset of `allowed`
and `mrAbortSym ∈ exits`. -/
theorem compileParsedFn_callsOk {allowed : List SigEntry} {exits : List Sym}
    {sigs : List CompiledSig} (pf : ParsedFunc)
    (hsigs : ∀ nm ps rt, (nm, ps, rt) ∈ sigs → (nm, flatTysList ps, rt.flatTys) ∈ allowed)
    (habort : mrAbortSym ∈ exits) :
    (compileParsedFn sigs pf).callsOk allowed exits := by
  unfold Fn.callsOk compileParsedFn compileParsedBody
  dsimp only
  by_cases hfr : pf.hasFrame = true
  · rw [dite_eq_left hfr]
    exact ⟨compileBlocks_callsOk sigs pf.retTy rfl pf.func.retLocal _ hsigs _
        pf.func.blocks (fun _ _ _ => habort),
      jumpBlock_callsOk _ pf.func.start _⟩
  · rw [dite_eq_right hfr]
    exact ⟨compileBlocks_callsOk sigs pf.retTy rfl pf.func.retLocal none hsigs _
        pf.func.blocks (fun _ _ _ => habort),
      jumpBlock_callsOk _ pf.func.start _⟩

end

end LeanQbe.T.Frontend.MiniRust
