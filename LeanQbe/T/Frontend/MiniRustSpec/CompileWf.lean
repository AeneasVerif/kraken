/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.Compile
public import LeanQbe.T.Wf

/-!
# Structural Well-Formedness (`Fn.Wf`) for `MiniRustSpec.Compile`

Proves PHOAS parametricity (`LeanQbe.T.Fn.Wf`) for every function compiled by
`MiniRustSpec.Compile` (`<= std3`, `0` sorry, `0` split-bombs).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr MiniRust
open LeanQbe.T (Arg Tup TRel Ctx ArgRel Wf WfB OpCode Expr Fn Module Sym)

public section

/-! ## 1. Tuple, Label-Lookup, `SVal` & `SEnv` Parametricity Helpers -/

private theorem tupSplit_tupAppend {f : QTy → Type} :
    ∀ {xs ys : List QTy} (a : Tup f xs) (b : Tup f ys),
      tupSplit xs (tupAppend a b) = (a, b)
  | [], _, (), _ => rfl
  | _ :: _, _, (_, xs), b =>
      congrArg (fun p => ((_, p.1), p.2)) (tupSplit_tupAppend xs b)

private theorem tupAppend_vals :
    ∀ {xs ys : List QTy}
      (a : Tup (Arg LeanQbe.T.Val) xs) (b : Tup (Arg LeanQbe.T.Val) ys),
      LeanQbe.T.vals (tupAppend a b) = tupAppend (LeanQbe.T.vals a) (LeanQbe.T.vals b)
  | [], _, (), _ => rfl
  | _ :: _, _, (_, as), b =>
      congrArg (_, ·) (tupAppend_vals as b)

private theorem tupAppend_trel {f g : QTy → Type} {R : ∀ a, f a → g a → Prop} :
    ∀ {xs ys : List QTy} {a₁ : Tup f xs} {a₂ : Tup g xs} {b₁ : Tup f ys} {b₂ : Tup g ys},
      TRel R a₁ a₂ → TRel R b₁ b₂ → TRel R (tupAppend a₁ b₁) (tupAppend a₂ b₂)
  | [], _, (), (), _, _, .nil, hb => hb
  | _ :: _, _, (_, _), (_, _), _, _, .cons ha has, hb =>
      .cons ha (tupAppend_trel has hb)

private theorem tupSplit_zip {f g : QTy → Type} :
    ∀ (xs : List QTy) {ys : List QTy} (t₁ : Tup f (xs ++ ys)) (t₂ : Tup g (xs ++ ys)),
      Tup.zip (tupSplit xs t₁).1 (tupSplit xs t₂).1 ++
        Tup.zip (tupSplit xs t₁).2 (tupSplit xs t₂).2 = Tup.zip t₁ t₂
  | [], _, _, _ => rfl
  | _ :: xs, _, (_, r₁), (_, r₂) => by
      dsimp only [tupSplit, Tup.zip, List.cons_append]
      exact congrArg _ (tupSplit_zip xs r₁ r₂)

private theorem lookupRepLabel_mem_zip {L₁ L₂ : List QTy → Type} {ts : List QTy} {D : Ctx L₁ L₂} :
    ∀ (k : Nat) (Js₁ : Tup L₁ (repSig ts k)) (Js₂ : Tup L₂ (repSig ts k))
      (idx : Nat) (_hsub : ∀ x, x ∈ Tup.zip Js₁ Js₂ → x ∈ D),
      match lookupRepLabel Js₁ idx, lookupRepLabel Js₂ idx with
      | some j₁, some j₂ => ⟨ts, j₁, j₂⟩ ∈ D
      | none, none => True
      | _, _ => False
  | 0, (), (), _, _ => trivial
  | _ + 1, (j₁, _), (j₂, _), 0, hsub => hsub ⟨ts, j₁, j₂⟩ (List.mem_cons_self ..)
  | k + 1, (_, js₁), (_, js₂), idx + 1, hsub =>
      lookupRepLabel_mem_zip k js₁ js₂ idx (fun x hx => hsub x (List.mem_cons_of_mem _ hx))

private theorem argRel_mono {V₁ V₂ : QTy → Type} {G G' : Ctx V₁ V₂}
    (hsub : ∀ x, x ∈ G → x ∈ G') {t : QTy} {a₁ : Arg V₁ t} {a₂ : Arg V₂ t}
    (h : ArgRel G t a₁ a₂) : ArgRel G' t a₁ a₂ := by
  cases h with
  | var hm => exact .var (hsub _ hm)
  | imm c => exact .imm c

/-- PHOAS well-formedness relation on two `SVal`s under variable context `G`. -/
private inductive SVal.rel {V₁ V₂ : QTy → Type} (G : Ctx V₁ V₂) :
    {s : STy} → SVal V₁ s → SVal V₂ s → Prop
  | unit : SVal.rel G .unit .unit
  | bool {v₁ v₂} : ArgRel G .bool v₁ v₂ → SVal.rel G (.bool v₁) (.bool v₂)
  | int {it : IntType}
      {hsz : it.size.raw = 1 ∨ it.size.raw = 2 ∨ it.size.raw = 4 ∨ it.size.raw = 8}
      {v₁ v₂ : Arg _ (.bits (it.size.raw * 8))} :
      ArgRel G (.bits (it.size.raw * 8)) v₁ v₂ → SVal.rel G (.int hsz v₁) (.int hsz v₂)
  | ptr {v₁ v₂} : ArgRel G LeanQbe.T.i64 v₁ v₂ → SVal.rel G (.ptr v₁) (.ptr v₂)

private theorem SVal.rel_mono {V₁ V₂ : QTy → Type} {G G' : Ctx V₁ V₂}
    (hsub : ∀ x, x ∈ G → x ∈ G') {s : STy} {v₁ : SVal V₁ s} {v₂ : SVal V₂ s}
    (h : SVal.rel G v₁ v₂) : SVal.rel G' v₁ v₂ := by
  cases h with
  | unit => exact .unit
  | bool ha => exact .bool (argRel_mono hsub ha)
  | int ha => exact .int (argRel_mono hsub ha)
  | ptr ha => exact .ptr (argRel_mono hsub ha)

private theorem SVal.rel_default {V₁ V₂ : QTy → Type} (G : Ctx V₁ V₂) :
    ∀ (s : STy), SVal.rel G (SVal.default s) (SVal.default s)
  | .unit => .unit
  | .bool => .bool (.imm _)
  | .int _ _ => .int (.imm _)
  | .ptr => .ptr (.imm _)

private theorem SVal.rel_toTup {V₁ V₂ : QTy → Type} {G : Ctx V₁ V₂}
    {s : STy} {v₁ : SVal V₁ s} {v₂ : SVal V₂ s} (h : SVal.rel G v₁ v₂) :
    TRel (ArgRel G) v₁.toTup v₂.toTup := by
  cases h with
  | unit => exact .nil
  | bool ha => exact .cons ha .nil
  | int ha => exact .cons ha .nil
  | ptr ha => exact .cons ha .nil

private theorem SVal.rel_ofTup {V₁ V₂ : QTy → Type} {G : Ctx V₁ V₂} :
    ∀ {s : STy} (t₁ : Tup V₁ s.flatTys) (t₂ : Tup V₂ s.flatTys)
      (_hsub : ∀ x, x ∈ Tup.zip t₁ t₂ → x ∈ G),
      SVal.rel G (SVal.ofTup t₁) (SVal.ofTup t₂)
  | .unit, (), (), _ => .unit
  | .bool, (v₁, ()), (v₂, ()), hsub =>
      .bool (.var (hsub ⟨.bool, v₁, v₂⟩ (List.mem_cons_self ..)))
  | .int it _, (v₁, ()), (v₂, ()), hsub =>
      .int (.var (hsub ⟨.bits (it.size.raw * 8), v₁, v₂⟩ (List.mem_cons_self ..)))
  | .ptr, (v₁, ()), (v₂, ()), hsub =>
      .ptr (.var (hsub ⟨LeanQbe.T.i64, v₁, v₂⟩ (List.mem_cons_self ..)))

/-- Pointwise PHOAS well-formedness relation on `SEnv`. -/
private def SEnv.rel {V₁ V₂ : QTy → Type} (G : Ctx V₁ V₂) :
    {locals : List STy} → SEnv V₁ locals → SEnv V₂ locals → Prop
  | [], (), () => True
  | _ :: _, (v₁, e₁), (v₂, e₂) => SVal.rel G v₁ v₂ ∧ SEnv.rel G e₁ e₂

private theorem SEnv.rel_mono {V₁ V₂ : QTy → Type} {G G' : Ctx V₁ V₂}
    (hsub : ∀ x, x ∈ G → x ∈ G') :
    ∀ {locals : List STy} {e₁ : SEnv V₁ locals} {e₂ : SEnv V₂ locals},
      SEnv.rel G e₁ e₂ → SEnv.rel G' e₁ e₂
  | [], (), (), _ => trivial
  | _ :: _, (_, _), (_, _), ⟨hv, he⟩ => ⟨SVal.rel_mono hsub hv, SEnv.rel_mono hsub he⟩

private theorem SEnv.rel_default {V₁ V₂ : QTy → Type} (G : Ctx V₁ V₂) :
    ∀ (locals : List STy), SEnv.rel G (SEnv.default locals) (SEnv.default locals)
  | [] => trivial
  | s :: rest => ⟨SVal.rel_default G s, SEnv.rel_default G rest⟩

private theorem SEnv.rel_toTup {V₁ V₂ : QTy → Type} {G : Ctx V₁ V₂} :
    ∀ {locals : List STy} {e₁ : SEnv V₁ locals} {e₂ : SEnv V₂ locals},
      SEnv.rel G e₁ e₂ → TRel (ArgRel G) e₁.toTup e₂.toTup
  | [], (), (), _ => .nil
  | _ :: _, (_, _), (_, _), ⟨hv, he⟩ => tupAppend_trel (SVal.rel_toTup hv) (SEnv.rel_toTup he)

private theorem SEnv.rel_ofTup {V₁ V₂ : QTy → Type} {G : Ctx V₁ V₂} :
    ∀ (locals : List STy) (t₁ : Tup V₁ (flatTysList locals)) (t₂ : Tup V₂ (flatTysList locals))
      (_hsub : ∀ x, x ∈ Tup.zip t₁ t₂ → x ∈ G),
      SEnv.rel G (SEnv.ofTup locals t₁) (SEnv.ofTup locals t₂)
  | [], (), (), _ => trivial
  | s :: rest, t₁, t₂, hsub => by
      dsimp only [SEnv.ofTup, SEnv.rel]
      refine ⟨SVal.rel_ofTup _ _ fun x hx => hsub x ?_,
        SEnv.rel_ofTup rest _ _ fun x hx => hsub x ?_⟩
      · rw [← tupSplit_zip s.flatTys t₁ t₂]; exact List.mem_append_left _ hx
      · rw [← tupSplit_zip s.flatTys t₁ t₂]; exact List.mem_append_right _ hx

private theorem SEnv.rel_get {V₁ V₂ : QTy → Type} {G : Ctx V₁ V₂} :
    ∀ {locals : List STy} {e₁ : SEnv V₁ locals} {e₂ : SEnv V₂ locals} (i : Nat),
      SEnv.rel G e₁ e₂ →
      match e₁.get i, e₂.get i with
      | some ⟨s₁, v₁⟩, some ⟨s₂, v₂⟩ => ∃ h : s₁ = s₂, SVal.rel G (h ▸ v₁) v₂
      | none, none => True
      | _, _ => False
  | [], (), (), _, _ => trivial
  | _ :: _, (_, _), (_, _), 0, ⟨hv, _⟩ => ⟨rfl, hv⟩
  | _ :: _, (_, _), (_, _), i + 1, ⟨_, he⟩ => SEnv.rel_get i he

private theorem SEnv.rel_set {V₁ V₂ : QTy → Type} {G : Ctx V₁ V₂} :
    ∀ {locals : List STy} {e₁ : SEnv V₁ locals} {e₂ : SEnv V₂ locals}
      (i : Nat) {s : STy} {v₁ : SVal V₁ s} {v₂ : SVal V₂ s},
      SEnv.rel G e₁ e₂ → SVal.rel G v₁ v₂ → SEnv.rel G (e₁.set i v₁) (e₂.set i v₂)
  | [], (), (), _, _, _, _, _, _ => trivial
  | s' :: _, (_, _), (_, _), 0, s, _, _, ⟨h0, he⟩, hv => by
      dsimp only [SEnv.set]
      by_cases h : s = s'
      · subst h; simp only [↓reduceDIte]; exact ⟨hv, he⟩
      · simp only [h, ↓reduceDIte]; exact ⟨h0, he⟩
  | _ :: _, (_, _), (_, _), i + 1, _, _, _, ⟨h0, he⟩, hv =>
      ⟨h0, SEnv.rel_set i he hv⟩

private theorem initArgEnv_rel {V₁ V₂ : QTy → Type} {G : Ctx V₁ V₂} {locals : List STy} :
    ∀ (argIdxs : List (Nat × STy)) {e₁ : SEnv V₁ locals} {e₂ : SEnv V₂ locals}
      (t₁ : Tup V₁ (flatTysList (argIdxs.map Prod.snd)))
      (t₂ : Tup V₂ (flatTysList (argIdxs.map Prod.snd))),
      SEnv.rel G e₁ e₂ →
      (∀ x, x ∈ Tup.zip t₁ t₂ → x ∈ G) →
      SEnv.rel G (initArgEnv e₁ argIdxs t₁) (initArgEnv e₂ argIdxs t₂)
  | [], _, _, (), (), he, _ => he
  | (idx, s) :: rest, _, _, t₁, t₂, he, hsub => by
      dsimp only [initArgEnv]
      refine initArgEnv_rel rest _ _ (SEnv.rel_set idx he (SVal.rel_ofTup _ _ fun x hx => ?_))
        (fun x hx => ?_)
      · apply hsub; rw [← tupSplit_zip s.flatTys t₁ t₂]; exact List.mem_append_left _ hx
      · apply hsub; rw [← tupSplit_zip s.flatTys t₁ t₂]; exact List.mem_append_right _ hx

/-! ## 2. `letOp1`, `letOp2`, Operators & Scalar Memory `Wf` Lemmas -/

private theorem letOp1_wf {V₁ V₂ : QTy → Type} {L₁ L₂ : List QTy → Type}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {t u : QTy} {rs : List QTy}
    (c : OpCode [t] [u]) {a₁ : Arg V₁ t} {a₂ : Arg V₂ t}
    (ha : ArgRel G t a₁ a₂)
    {k₁ : V₁ u → Expr V₁ L₁ rs} {k₂ : V₂ u → Expr V₂ L₂ rs}
    (hk : ∀ v₁ v₂, Wf (⟨u, v₁, v₂⟩ :: G) D (k₁ v₁) (k₂ v₂)) :
    Wf G D (letOp1 c a₁ k₁) (letOp1 c a₂ k₂) :=
  .let_ (.mk c (.cons ha .nil)) fun (v₁, ()) (v₂, ()) => hk v₁ v₂

private theorem letOp2_wf {V₁ V₂ : QTy → Type} {L₁ L₂ : List QTy → Type}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {t u w : QTy} {rs : List QTy}
    (c : OpCode [t, u] [w]) {a₁ : Arg V₁ t} {a₂ : Arg V₂ t}
    {b₁ : Arg V₁ u} {b₂ : Arg V₂ u}
    (ha : ArgRel G t a₁ a₂) (hb : ArgRel G u b₁ b₂)
    {k₁ : V₁ w → Expr V₁ L₁ rs} {k₂ : V₂ w → Expr V₂ L₂ rs}
    (hk : ∀ v₁ v₂, Wf (⟨w, v₁, v₂⟩ :: G) D (k₁ v₁) (k₂ v₂)) :
    Wf G D (letOp2 c a₁ b₁ k₁) (letOp2 c a₂ b₂ k₂) :=
  .let_ (.mk c (.cons ha (.cons hb .nil))) fun (v₁, ()) (v₂, ()) => hk v₁ v₂

private theorem emitIntUnOp_wf {V₁ V₂ : QTy → Type} {L₁ L₂ : List QTy → Type}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {rs : List QTy}
    (op : IntUnOp) {it : IntType}
    (hsz : it.size.raw = 1 ∨ it.size.raw = 2 ∨ it.size.raw = 4 ∨ it.size.raw = 8)
    {a₁ : Arg V₁ (.bits (it.size.raw * 8))} {a₂ : Arg V₂ (.bits (it.size.raw * 8))}
    (ha : ArgRel G (.bits (it.size.raw * 8)) a₁ a₂)
    {k₁ : SVal V₁ (.int it hsz) → Expr V₁ L₁ rs} {k₂ : SVal V₂ (.int it hsz) → Expr V₂ L₂ rs}
    (hk : ∀ G' (v₁ : SVal V₁ (.int it hsz)) (v₂ : SVal V₂ (.int it hsz)),
      (∀ x, x ∈ G → x ∈ G') → SVal.rel G' v₁ v₂ → Wf G' D (k₁ v₁) (k₂ v₂)) :
    Wf G D (emitIntUnOp op hsz a₁ k₁) (emitIntUnOp op hsz a₂ k₂) := by
  cases op with
  | Neg | BitNot =>
      exact letOp1_wf _ ha fun v₁ v₂ =>
        hk _ _ _ (fun _ hx => List.mem_cons_of_mem _ hx) (.int (.var (List.mem_cons_self ..)))
  | CountOnes => exact .hlt

private theorem emitIntBinOp_wf {V₁ V₂ : QTy → Type} {L₁ L₂ : List QTy → Type}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {rs : List QTy}
    (op : IntBinOp) {it : IntType}
    (hsz : it.size.raw = 1 ∨ it.size.raw = 2 ∨ it.size.raw = 4 ∨ it.size.raw = 8)
    {a₁ b₁ : Arg V₁ (.bits (it.size.raw * 8))} {a₂ b₂ : Arg V₂ (.bits (it.size.raw * 8))}
    (ha : ArgRel G (.bits (it.size.raw * 8)) a₁ a₂)
    (hb : ArgRel G (.bits (it.size.raw * 8)) b₁ b₂)
    {k₁ : SVal V₁ (.int it hsz) → Expr V₁ L₁ rs} {k₂ : SVal V₂ (.int it hsz) → Expr V₂ L₂ rs}
    (hk : ∀ G' (v₁ : SVal V₁ (.int it hsz)) (v₂ : SVal V₂ (.int it hsz)),
      (∀ x, x ∈ G → x ∈ G') → SVal.rel G' v₁ v₂ → Wf G' D (k₁ v₁) (k₂ v₂)) :
    Wf G D (emitIntBinOp op hsz a₁ b₁ k₁) (emitIntBinOp op hsz a₂ b₂ k₂) := by
  rcases it with ⟨sg, sz⟩
  cases op <;> cases sg <;> exact letOp2_wf _ ha hb fun v₁ v₂ =>
    hk _ _ _ (fun _ hx => List.mem_cons_of_mem _ hx) (.int (.var (List.mem_cons_self ..)))

private theorem argRel_castBits {V₁ V₂ : QTy → Type} {G : Ctx V₁ V₂} {m n : Nat} (h : m = n)
    {a₁ : Arg V₁ (.bits m)} {a₂ : Arg V₂ (.bits m)} (hr : ArgRel G (.bits m) a₁ a₂) :
    ArgRel G (.bits n) (h ▸ a₁) (h ▸ a₂) := by
  subst h; exact hr

private theorem emitIntCast_wf {V₁ V₂ : QTy → Type} {L₁ L₂ : List QTy → Type}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {rs : List QTy}
    {src dst : IntType}
    (hsrc : src.size.raw = 1 ∨ src.size.raw = 2 ∨ src.size.raw = 4 ∨ src.size.raw = 8)
    (hdst : dst.size.raw = 1 ∨ dst.size.raw = 2 ∨ dst.size.raw = 4 ∨ dst.size.raw = 8)
    {a₁ : Arg V₁ (.bits (src.size.raw * 8))} {a₂ : Arg V₂ (.bits (src.size.raw * 8))}
    (ha : ArgRel G (.bits (src.size.raw * 8)) a₁ a₂)
    {k₁ : SVal V₁ (.int dst hdst) → Expr V₁ L₁ rs} {k₂ : SVal V₂ (.int dst hdst) → Expr V₂ L₂ rs}
    (hk : ∀ G' (v₁ : SVal V₁ (.int dst hdst)) (v₂ : SVal V₂ (.int dst hdst)),
      (∀ x, x ∈ G → x ∈ G') → SVal.rel G' v₁ v₂ → Wf G' D (k₁ v₁) (k₂ v₂)) :
    Wf G D (emitIntCast hsrc hdst a₁ k₁) (emitIntCast hsrc hdst a₂ k₂) := by
  unfold emitIntCast
  by_cases heq : src.size.raw * 8 = dst.size.raw * 8
  · simp only [heq, ↓reduceDIte]
    exact hk G _ _ (fun _ h => h) (.int (argRel_castBits heq ha))
  · simp only [heq, ↓reduceDIte]
    by_cases hlt : src.size.raw * 8 < dst.size.raw * 8
    · simp only [hlt, ↓reduceIte]
      rcases src with ⟨sg, sz⟩
      cases sg <;> exact letOp1_wf _ ha fun v₁ v₂ =>
        hk _ _ _ (fun _ hx => List.mem_cons_of_mem _ hx) (.int (.var (List.mem_cons_self ..)))
    · simp only [hlt, ↓reduceIte]
      exact letOp1_wf _ ha fun v₁ v₂ =>
        hk _ _ _ (fun _ hx => List.mem_cons_of_mem _ hx) (.int (.var (List.mem_cons_self ..)))

private theorem emitLoadScalar_wf {V₁ V₂ : QTy → Type} {L₁ L₂ : List QTy → Type}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {rs : List QTy}
    (s : STy) {a₁ : Arg V₁ LeanQbe.T.i64} {a₂ : Arg V₂ LeanQbe.T.i64}
    (ha : ArgRel G LeanQbe.T.i64 a₁ a₂)
    {k₁ : SVal V₁ s → Expr V₁ L₁ rs} {k₂ : SVal V₂ s → Expr V₂ L₂ rs}
    (hk : ∀ G' (v₁ : SVal V₁ s) (v₂ : SVal V₂ s),
      (∀ x, x ∈ G → x ∈ G') → SVal.rel G' v₁ v₂ → Wf G' D (k₁ v₁) (k₂ v₂)) :
    Wf G D (emitLoadScalar s a₁ k₁) (emitLoadScalar s a₂ k₂) := by
  cases s with
  | unit => exact hk G .unit .unit (fun _ h => h) .unit
  | bool =>
      refine .load LeanQbe.T.i8 ha fun b₁ b₂ => ?_
      exact letOp2_wf _ (.var (List.mem_cons_self ..)) (.imm _) fun r₁ r₂ =>
        hk _ _ _ (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
          (.bool (.var (List.mem_cons_self ..)))
  | int it _ =>
      exact .load (.bits (it.size.raw * 8)) ha fun v₁ v₂ =>
        hk _ _ _ (fun _ hx => List.mem_cons_of_mem _ hx) (.int (.var (List.mem_cons_self ..)))
  | ptr =>
      exact .load LeanQbe.T.i64 ha fun p₁ p₂ =>
        hk _ _ _ (fun _ hx => List.mem_cons_of_mem _ hx) (.ptr (.var (List.mem_cons_self ..)))

private theorem emitStoreScalar_wf {V₁ V₂ : QTy → Type} {L₁ L₂ : List QTy → Type}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {rs : List QTy}
    {s : STy} {sv₁ : SVal V₁ s} {sv₂ : SVal V₂ s}
    (hsv : SVal.rel G sv₁ sv₂)
    {a₁ : Arg V₁ LeanQbe.T.i64} {a₂ : Arg V₂ LeanQbe.T.i64}
    (ha : ArgRel G LeanQbe.T.i64 a₁ a₂)
    {k₁ : Expr V₁ L₁ rs} {k₂ : Expr V₂ L₂ rs}
    (hk : ∀ G', (∀ x, x ∈ G → x ∈ G') → Wf G' D k₁ k₂) :
    Wf G D (emitStoreScalar sv₁ a₁ k₁) (emitStoreScalar sv₂ a₂ k₂) := by
  cases hsv with
  | unit => exact hk G (fun _ h => h)
  | bool hb =>
      exact letOp1_wf _ hb fun b₁ b₂ =>
        .store (.var (List.mem_cons_self ..)) (argRel_mono (fun _ hx => List.mem_cons_of_mem _
          hx) ha)
          (hk _ (fun _ hx => List.mem_cons_of_mem _ hx))
  | int hv => exact .store hv ha (hk G (fun _ h => h))
  | ptr hp => exact .store hp ha (hk G (fun _ h => h))

private theorem compileUnOpVal_wf {V₁ V₂ : QTy → Type} {L₁ L₂ : List QTy → Type}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {rs : List QTy}
    (op : UnOp) {s : STy}
    {av₁ : SVal V₁ s} {av₂ : SVal V₂ s}
    (hav : SVal.rel G av₁ av₂)
    {k₁ : (s' : STy) → SVal V₁ s' → Expr V₁ L₁ rs}
    {k₂ : (s' : STy) → SVal V₂ s' → Expr V₂ L₂ rs}
    (hk : ∀ G' s' v₁ v₂, (∀ x,
      x ∈ G → x ∈ G') → SVal.rel G' v₁ v₂ → Wf G' D (k₁ s' v₁) (k₂ s' v₂)) :
    Wf G D (compileUnOpVal op av₁ k₁) (compileUnOpVal op av₂ k₂) := by
  cases op with
  | Int iop =>
      cases hav with
      | int ha =>
          exact emitIntUnOp_wf iop _ ha fun G' rv₁ rv₂ hsub hrv => hk G' _ rv₁ rv₂ hsub hrv
      | _ => exact .hlt
  | Cast cop =>
      cases cop with
      | Transmute dstTy =>
          cases dstTy with
          | Int dst =>
              cases hav with
              | bool hb =>
                  dsimp only [compileUnOpVal]
                  by_cases h1 : dst.size.raw = 1
                  · rw [dite_eq_left h1, dite_eq_left h1]
                    exact letOp1_wf _ hb fun v₁ v₂ =>
                      hk _ _ _ _ (fun _ hx => List.mem_cons_of_mem _ hx)
                        (.int (.var (List.mem_cons_self ..)))
                  · rw [dite_eq_right h1, dite_eq_right h1]; exact .hlt
              | _ => exact .hlt
          | _ => exact .hlt
      | IntToInt dst =>
          cases hav with
          | int ha =>
              dsimp only [compileUnOpVal]
              cases STy.ofTy (.Int dst) with
              | none => exact .hlt
              | some s' =>
                  cases s' with
                  | int _ _ =>
                      exact emitIntCast_wf _ _ ha fun G' rv₁ rv₂ hsub hrv =>
                        hk G' _ rv₁ rv₂ hsub hrv
                  | _ => exact .hlt
          | _ => exact .hlt
  | _ => exact .hlt

private theorem compileBinOpVal_wf {V₁ V₂ : QTy → Type} {L₁ L₂ : List QTy → Type}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {rs : List QTy}
    (op : BinOp) {ls rs' : STy}
    {lv₁ : SVal V₁ ls} {lv₂ : SVal V₂ ls} {rv₁ : SVal V₁ rs'} {rv₂ : SVal V₂ rs'}
    (hlv : SVal.rel G lv₁ lv₂) (hrv : SVal.rel G rv₁ rv₂)
    {k₁ : (s : STy) → SVal V₁ s → Expr V₁ L₁ rs}
    {k₂ : (s : STy) → SVal V₂ s → Expr V₂ L₂ rs}
    (hk : ∀ G' s v₁ v₂, (∀ x, x ∈ G → x ∈ G') → SVal.rel G' v₁ v₂ → Wf G' D (k₁ s v₁) (k₂ s v₂)) :
    Wf G D (compileBinOpVal op lv₁ rv₁ k₁) (compileBinOpVal op lv₂ rv₂ k₂) := by
  cases op with
  | Int iop =>
      cases hlv with
      | int hla =>
          cases hrv with
          | int hra =>
              rename_i it1 _ _ _ it2 _ _ _
              dsimp only [compileBinOpVal]
              by_cases heq : it2 = it1
              · subst heq; rw [dite_eq_left rfl, dite_eq_left rfl]
                exact emitIntBinOp_wf iop _ hla hra fun G' v₁ v₂ hsub hv => hk G' _ v₁ v₂ hsub hv
              · rw [dite_eq_right heq, dite_eq_right heq]; exact .hlt
          | _ => exact .hlt
      | _ => exact .hlt
  | Rel rop =>
      cases hlv with
      | int hla =>
          cases hrv with
          | int hra =>
              rename_i it1 _ _ _ it2 _ _ _
              dsimp only [compileBinOpVal]
              by_cases heq : it2 = it1
              · subst heq; rw [dite_eq_left rfl, dite_eq_left rfl]
                cases relOpToCmpOp? rop it2.signed with
                | none => exact .hlt
                | some _ =>
                    exact letOp2_wf _ hla hra fun v₁ v₂ =>
                      hk _ _ _ _ (fun _ hx => List.mem_cons_of_mem _ hx)
                        (.bool (.var (List.mem_cons_self ..)))
              · rw [dite_eq_right heq, dite_eq_right heq]; exact .hlt
          | _ => exact .hlt
      | ptr hlp =>
          cases hrv with
          | ptr hrp =>
              dsimp only [compileBinOpVal]
              cases relOpToCmpOp? rop .Unsigned with
              | none => exact .hlt
              | some _ =>
                  exact letOp2_wf _ hlp hrp fun v₁ v₂ =>
                    hk _ _ _ _ (fun _ hx => List.mem_cons_of_mem _ hx)
                      (.bool (.var (List.mem_cons_self ..)))
          | _ => exact .hlt
      | _ => exact .hlt
  | PtrOffset _ =>
      cases hlv with
      | ptr hlp =>
          cases hrv with
          | int hra =>
              dsimp only [compileBinOpVal]
              refine emitIntCast_wf _ _ hra fun G' ov₁ ov₂ hsub hov => ?_
              cases hov with
              | int hoi =>
                  exact letOp2_wf _ (argRel_mono hsub hlp) hoi fun v₁ v₂ =>
                    hk _ _ _ _ (fun y hy => List.mem_cons_of_mem _ (hsub y hy))
                      (.ptr (.var (List.mem_cons_self ..)))
          | _ => exact .hlt
      | _ => exact .hlt
  | _ => exact .hlt

/-! ## 3. Expression, Statement, Terminator & Function `Wf` -/

/-- PHOAS well-formedness relation on `compileExprAux` continuation results. -/
private inductive ExprResRel {V₁ V₂ : QTy → Type} (G : Ctx V₁ V₂) :
    Sum (Arg V₁ LeanQbe.T.i64 × Ty) ((s : STy) × SVal V₁ s) →
    Sum (Arg V₂ LeanQbe.T.i64 × Ty) ((s : STy) × SVal V₂ s) → Prop
  | inl {a₁ a₂ ty} : ArgRel G LeanQbe.T.i64 a₁ a₂ → ExprResRel G (.inl (a₁, ty)) (.inl (a₂, ty))
  | inr {s} {v₁ : SVal V₁ s} {v₂ : SVal V₂ s} :
      SVal.rel G v₁ v₂ → ExprResRel G (.inr ⟨s, v₁⟩) (.inr ⟨s, v₂⟩)

private theorem compileExprAux_wf {V₁ V₂ : QTy → Type} {L₁ L₂ : List QTy → Type}
    {D : Ctx L₁ L₂} {rs : List QTy} (pf : ParsedFn) :
    ∀ (fuel : Nat) (G : Ctx V₁ V₂) (e₁ : SEnv V₁ pf.localSTys) (e₂ : SEnv V₂ pf.localSTys)
      (x : Sum PlaceExpr ValueExpr)
      (k₁ : Sum (Arg V₁ LeanQbe.T.i64 × Ty) ((s : STy) × SVal V₁ s) → Expr V₁ L₁ rs)
      (k₂ : Sum (Arg V₂ LeanQbe.T.i64 × Ty) ((s : STy) × SVal V₂ s) → Expr V₂ L₂ rs),
      SEnv.rel G e₁ e₂ →
      (∀ G' r₁ r₂, (∀ y, y ∈ G → y ∈ G') → ExprResRel G' r₁ r₂ → Wf G' D (k₁ r₁) (k₂ r₂)) →
      Wf G D (compileExprAux pf e₁ fuel x k₁) (compileExprAux pf e₂ fuel x k₂)
  | 0, _, _, _, _, _, _, _, _ => .hlt
  | fuel + 1, G, e₁, e₂, .inl pe, k₁, k₂, henv, hk => by
      cases pe with
      | Deref ptrExpr ty =>
          refine compileExprAux_wf pf fuel G e₁ e₂ (.inr ptrExpr) _ _ henv ?_
          intro G' _ _ hsub hr
          cases hr with
          | inl _ => exact .hlt
          | inr hv =>
              cases hv with
              | ptr ha => exact hk G' _ _ hsub (.inl ha)
              | _ => exact .hlt
      | Field root idx =>
          dsimp only [compileExprAux]
          split
          · exact .hlt
          · refine compileExprAux_wf pf fuel G e₁ e₂ (.inl root) _ _ henv ?_
            intro G' _ _ hsub hr
            cases hr with
            | inr _ => exact .hlt
            | inl ha =>
                rename_i a₁ a₂ t₁
                cases t₁ with
                | Tuple fields _ unsized =>
                    cases unsized with
                    | some _ => exact .hlt
                    | none =>
                        dsimp only
                        cases hget : fields[idx.toNat]? with
                        | none => exact .hlt
                        | some f =>
                            rcases f with ⟨off, fty⟩
                            dsimp only
                            split
                            · exact hk G' _ _ hsub (.inl ha)
                            · exact letOp2_wf _ ha (.imm _) fun v₁ v₂ =>
                                hk _ _ _ (fun y hy => List.mem_cons_of_mem _ (hsub y hy))
                                  (.inl (.var (List.mem_cons_self ..)))
                | _ => exact .hlt
      | Index root idxExpr =>
          refine compileExprAux_wf pf fuel G e₁ e₂ (.inl root) _ _ henv ?_
          intro G' _ _ hsub hr
          cases hr with
          | inr _ => exact .hlt
          | inl ha =>
              rename_i a₁ a₂ t₁
              cases t₁ with
              | Array elem _ =>
                  dsimp only
                  cases elem.layout? X86_64 with
                  | none => exact .hlt
                  | some lay =>
                      cases lay with
                      | Sized esz _ =>
                          refine compileExprAux_wf pf fuel G' e₁ e₂ (.inr idxExpr) _ _
                            (SEnv.rel_mono hsub henv) ?_
                          intro G'' _ _ hsub2 hir
                          cases hir with
                          | inl _ => exact .hlt
                          | inr hiv =>
                              cases hiv with
                              | int hi =>
                                  rename_i it hsz _ _
                                  rcases it with ⟨sg, sz⟩
                                  cases sg with
                                  | Signed => exact .hlt
                                  | Unsigned =>
                                      refine emitIntCast_wf hsz validSize8 hi
                                        (k₁ := fun (.int _ iv64) =>
                                          letOp2 (.mul LeanQbe.T.i64) iv64
                                            (.imm (BitVec.ofNat 64 esz.bytesNat)) fun off =>
                                            letOp2 (.add LeanQbe.T.i64) a₁ (.var off) fun a' =>
                                              k₁ (.inl (.var a', elem)))
                                        (k₂ := fun (.int _ iv64) =>
                                          letOp2 (.mul LeanQbe.T.i64) iv64
                                            (.imm (BitVec.ofNat 64 esz.bytesNat)) fun off =>
                                            letOp2 (.add LeanQbe.T.i64) a₂ (.var off) fun a' =>
                                              k₂ (.inl (.var a', elem))) ?_
                                      intro G''' cv₁ cv₂ hsub3 hcv
                                      cases hcv with
                                      | int hci =>
                                          refine letOp2_wf _ hci (.imm _) fun o₁ o₂ => ?_
                                          have ha' : ArgRel (⟨LeanQbe.T.i64, o₁, o₂⟩ :: G''')
                                              LeanQbe.T.i64 a₁ a₂ :=
                                            argRel_mono (fun y hy => List.mem_cons_of_mem _
                                              (hsub3 y (hsub2 y hy))) ha
                                          exact letOp2_wf _ ha' (.var (List.mem_cons_self ..))
                                            fun n₁ n₂ => hk _ _ _
                                              (fun y hy => List.mem_cons_of_mem _
                                                (List.mem_cons_of_mem _
                                                  (hsub3 y (hsub2 y (hsub y hy)))))
                                              (.inl (.var (List.mem_cons_self ..)))
                              | _ => exact .hlt
                      | _ => exact .hlt
              | _ => exact .hlt
      | Local _ | Downcast _ _ => exact .hlt
  | fuel + 1, G, e₁, e₂, .inr ve, k₁, k₂, henv, hk => by
      cases ve with
      | Constant c ty =>
          dsimp only [compileExprAux]
          cases c <;> cases STy.ofTy ty with
          | none => exact .hlt
          | some s =>
              cases s <;> dsimp only
              all_goals first
                | exact .hlt
                | exact hk G _ _ (fun _ h => h) (.inr (.int (.imm _)))
                | exact hk G _ _ (fun _ h => h) (.inr (.bool (.imm _)))
                | exact hk G _ _ (fun _ h => h) (.inr (.ptr (.imm _)))
      | Tuple elems ty =>
          cases elems with
          | cons _ _ => exact .hlt
          | nil =>
              dsimp only [compileExprAux]
              cases STy.ofTy ty with
              | none => exact .hlt
              | some s =>
                  cases s with
                  | unit => exact hk G _ _ (fun _ h => h) (.inr .unit)
                  | _ => exact .hlt
      | Union _ _ _ | Variant _ _ _ | GetDiscriminant _ => exact .hlt
      | Load pe =>
          cases pe with
          | Local nm =>
              dsimp only [compileExprAux]
              cases findLocalIdx pf.localEntries nm with
              | none => exact .hlt
              | some pair =>
                  dsimp only
                  have hget := SEnv.rel_get pair.1 henv
                  cases hg1 : e₁.get pair.1 <;> cases hg2 : e₂.get pair.1 <;>
                    rw [hg1, hg2] at hget
                  · exact .hlt
                  · exact hget.elim
                  · exact hget.elim
                  · rename_i p₁ p₂
                    rcases p₁ with ⟨s₁, v₁⟩; rcases p₂ with ⟨s₂, v₂⟩
                    rcases hget with ⟨rfl, hv⟩
                    exact hk G _ _ (fun _ h => h) (.inr hv)
          | Deref _ _ | Field _ _ | Index _ _ | Downcast _ _ =>
              refine compileExprAux_wf pf fuel G e₁ e₂ (.inl _) _ _ henv ?_
              intro G' _ _ hsub hr
              cases hr with
              | inr _ => exact .hlt
              | inl ha =>
                  rename_i _ _ t₁
                  dsimp only
                  cases STy.ofTy t₁ with
                  | none => exact .hlt
                  | some s =>
                      exact emitLoadScalar_wf s ha fun G'' v₁ v₂ hsub2 hv =>
                        hk G'' _ _ (fun y hy => hsub2 y (hsub y hy)) (.inr hv)
      | AddrOf pe _ =>
          refine compileExprAux_wf pf fuel G e₁ e₂ (.inl pe) _ _ henv ?_
          intro G' _ _ hsub hr
          cases hr with
          | inr _ => exact .hlt
          | inl ha => exact hk G' _ _ hsub (.inr (.ptr ha))
      | UnOp op arg =>
          refine compileExprAux_wf pf fuel G e₁ e₂ (.inr arg) _ _ henv ?_
          intro G' _ _ hsub hr
          cases hr with
          | inl _ => exact .hlt
          | inr hv =>
              exact compileUnOpVal_wf op hv fun G'' s' rv₁ rv₂ hsub2 hrv =>
                hk G'' _ _ (fun y hy => hsub2 y (hsub y hy)) (.inr hrv)
      | BinOp op lhs rhs =>
          refine compileExprAux_wf pf fuel G e₁ e₂ (.inr lhs) _ _ henv ?_
          intro G' _ _ hsub hlr
          refine compileExprAux_wf pf fuel G' e₁ e₂ (.inr rhs) _ _ (SEnv.rel_mono hsub henv) ?_
          intro G'' _ _ hsub2 hrr
          cases hlr with
          | inl _ => exact .hlt
          | inr hlv =>
              cases hrr with
              | inl _ => exact .hlt
              | inr hrv =>
                  exact compileBinOpVal_wf op (SVal.rel_mono hsub2 hlv) hrv
                    fun G''' s v₁ v₂ hsub3 hv =>
                      hk G''' _ _ (fun y hy => hsub3 y (hsub2 y (hsub y hy))) (.inr hv)

private theorem compileValue_wf {V₁ V₂ : QTy → Type} {L₁ L₂ : List QTy → Type}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {rs : List QTy}
    (pf : ParsedFn) {e₁ : SEnv V₁ pf.localSTys} {e₂ : SEnv V₂ pf.localSTys}
    (henv : SEnv.rel G e₁ e₂) (ve : ValueExpr)
    {k₁ : (s : STy) → SVal V₁ s → Expr V₁ L₁ rs}
    {k₂ : (s : STy) → SVal V₂ s → Expr V₂ L₂ rs}
    (hk : ∀ G' s v₁ v₂, (∀ y, y ∈ G → y ∈ G') → SVal.rel G' v₁ v₂ → Wf G' D (k₁ s v₁) (k₂ s v₂)) :
    Wf G D (compileValue pf e₁ ve k₁) (compileValue pf e₂ ve k₂) := by
  refine compileExprAux_wf pf 32 G e₁ e₂ (.inr ve) _ _ henv ?_
  intro G' _ _ hsub hr
  cases hr with
  | inl _ => exact .hlt
  | inr hv => exact hk G' _ _ _ hsub hv

private theorem compilePlaceAddr_wf {V₁ V₂ : QTy → Type} {L₁ L₂ : List QTy → Type}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {rs : List QTy}
    (pf : ParsedFn) {e₁ : SEnv V₁ pf.localSTys} {e₂ : SEnv V₂ pf.localSTys}
    (henv : SEnv.rel G e₁ e₂) (pe : PlaceExpr)
    {k₁ : Arg V₁ LeanQbe.T.i64 → Ty → Expr V₁ L₁ rs}
    {k₂ : Arg V₂ LeanQbe.T.i64 → Ty → Expr V₂ L₂ rs}
    (hk : ∀ G' a₁ a₂ ty, (∀ y, y ∈ G → y ∈ G') →
      ArgRel G' LeanQbe.T.i64 a₁ a₂ → Wf G' D (k₁ a₁ ty) (k₂ a₂ ty)) :
    Wf G D (compilePlaceAddr pf e₁ pe k₁) (compilePlaceAddr pf e₂ pe k₂) := by
  refine compileExprAux_wf pf 32 G e₁ e₂ (.inl pe) _ _ henv ?_
  intro G' _ _ hsub hr
  cases hr with
  | inr _ => exact .hlt
  | inl ha => exact hk G' _ _ _ hsub ha

private theorem compileStmt_wf {V₁ V₂ : QTy → Type} {L₁ L₂ : List QTy → Type}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {rs : List QTy}
    (pf : ParsedFn) {e₁ : SEnv V₁ pf.localSTys} {e₂ : SEnv V₂ pf.localSTys}
    (henv : SEnv.rel G e₁ e₂) (s : Statement)
    {k₁ : SEnv V₁ pf.localSTys → Expr V₁ L₁ rs}
    {k₂ : SEnv V₂ pf.localSTys → Expr V₂ L₂ rs}
    (hk : ∀ G' e₁' e₂', (∀ y, y ∈ G → y ∈ G') → SEnv.rel G' e₁' e₂' → Wf G' D (k₁ e₁') (k₂ e₂')) :
    Wf G D (compileStmt pf e₁ s k₁) (compileStmt pf e₂ s k₂) := by
  cases s with
  | StorageLive _ | StorageDead _ =>
      exact hk G e₁ e₂ (fun _ h => h) henv
  | Validate pe _ | Deinit pe | PlaceMention pe =>
      cases pe with
      | Local _ => exact hk G e₁ e₂ (fun _ h => h) henv
      | _ => exact .hlt
  | SetDiscriminant _ _ => exact .hlt
  | Assign dst rhs =>
      cases dst with
      | Local nm =>
          dsimp only [compileStmt]
          cases findLocalIdx pf.localEntries nm with
          | none => exact .hlt
          | some pair =>
              exact compileValue_wf pf henv rhs fun G' _ v₁ v₂ hsub hv =>
                hk G' _ _ hsub (SEnv.rel_set pair.1 (SEnv.rel_mono hsub henv) hv)
      | Deref _ _ | Field _ _ | Index _ _ | Downcast _ _ =>
          refine compilePlaceAddr_wf pf henv _ fun G' a₁ a₂ ty hsub ha => ?_
          cases STy.ofTy ty with
          | none => exact .hlt
          | some sDst =>
              refine compileValue_wf pf (SEnv.rel_mono hsub henv) rhs
                fun G'' sVal v₁ v₂ hsub2 hv => ?_
              split
              · rename_i heq; subst heq
                exact emitStoreScalar_wf hv (argRel_mono hsub2 ha) fun G''' hsub3 =>
                  hk G''' e₁ e₂ (fun y hy => hsub3 y (hsub2 y (hsub y hy)))
                    (SEnv.rel_mono (fun y hy => hsub3 y (hsub2 y (hsub y hy))) henv)
              · exact .hlt

private theorem compileStmts_wf {V₁ V₂ : QTy → Type} {L₁ L₂ : List QTy → Type}
    {D : Ctx L₁ L₂} {rs : List QTy} (pf : ParsedFn) :
    ∀ (ss : List Statement) {G : Ctx V₁ V₂} {e₁ : SEnv V₁ pf.localSTys} {e₂ : SEnv V₂ pf.localSTys},
      SEnv.rel G e₁ e₂ →
      ∀ {k₁ : SEnv V₁ pf.localSTys → Expr V₁ L₁ rs}
        {k₂ : SEnv V₂ pf.localSTys → Expr V₂ L₂ rs},
        (∀ G' e₁' e₂', (∀ y, y ∈ G → y ∈ G') → SEnv.rel G' e₁' e₂' → Wf G' D (k₁ e₁') (k₂ e₂')) →
        Wf G D (compileStmts pf e₁ ss k₁) (compileStmts pf e₂ ss k₂)
  | [], _, _, _, henv, _, _, hk => hk _ _ _ (fun _ h => h) henv
  | s :: rest, _, _, _, henv, _, _, hk =>
      compileStmt_wf pf henv s fun _ _ _ hsub henv' =>
        compileStmts_wf pf rest henv' fun G'' e₁'' e₂'' hsub2 henv'' =>
          hk G'' e₁'' e₂'' (fun y hy => hsub2 y (hsub y hy)) henv''

private theorem jumpBb_wf {V₁ V₂ : QTy → Type} {L₁ L₂ : List QTy → Type}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {rs : List QTy}
    (pf : ParsedFn)
    {Js₁ : Tup L₁ (repSig (flatTysList pf.localSTys) pf.bbEntries.length)}
    {Js₂ : Tup L₂ (repSig (flatTysList pf.localSTys) pf.bbEntries.length)}
    (hD : ∀ x, x ∈ Tup.zip Js₁ Js₂ → x ∈ D)
    {e₁ : SEnv V₁ pf.localSTys} {e₂ : SEnv V₂ pf.localSTys}
    (henv : SEnv.rel G e₁ e₂) (idx : Nat) :
    Wf (rs := rs) G D
      (match lookupRepLabel Js₁ idx with | some lbl => .jump lbl e₁.toTup | none => .hlt)
      (match lookupRepLabel Js₂ idx with | some lbl => .jump lbl e₂.toTup | none => .hlt) := by
  have hm := lookupRepLabel_mem_zip pf.bbEntries.length Js₁ Js₂ idx hD
  cases h1 : lookupRepLabel Js₁ idx <;> cases h2 : lookupRepLabel Js₂ idx <;> rw [h1, h2] at hm
  · exact .hlt
  · exact hm.elim
  · exact hm.elim
  · exact .jump hm (SEnv.rel_toTup henv)

private theorem compileSwitchCases_wf {V₁ V₂ : QTy → Type} {L₁ L₂ : List QTy → Type}
    {D : Ctx L₁ L₂} {rs : List QTy}
    (pf : ParsedFn)
    {Js₁ : Tup L₁ (repSig (flatTysList pf.localSTys) pf.bbEntries.length)}
    {Js₂ : Tup L₂ (repSig (flatTysList pf.localSTys) pf.bbEntries.length)}
    (hD : ∀ x, x ∈ Tup.zip Js₁ Js₂ → x ∈ D)
    {it : IntType} (fallback : BbName) :
    ∀ (cases : List (Int × BbName)) {G : Ctx V₁ V₂}
      {e₁ : SEnv V₁ pf.localSTys} {e₂ : SEnv V₂ pf.localSTys}
      {dv₁ : Arg V₁ (.bits (it.size.raw * 8))} {dv₂ : Arg V₂ (.bits (it.size.raw * 8))},
      SEnv.rel G e₁ e₂ → ArgRel G (.bits (it.size.raw * 8)) dv₁ dv₂ →
      Wf (rs := rs) G D (compileSwitchCases pf Js₁ e₁ dv₁ fallback cases)
             (compileSwitchCases pf Js₂ e₂ dv₂ fallback cases)
  | [], _, _, _, _, _, henv, _ => by
      dsimp only [compileSwitchCases]
      cases findBbIdx pf.bbEntries fallback with
      | none => exact .hlt
      | some idx => exact jumpBb_wf pf hD henv idx
  | (key, target) :: rest, _, _, _, _, _, henv, hdv => by
      dsimp only [compileSwitchCases]
      refine letOp2_wf _ hdv (.imm _) fun eq₁ eq₂ => ?_
      refine .jnz (.var (List.mem_cons_self ..)) ?_
        (compileSwitchCases_wf pf hD fallback rest
          (SEnv.rel_mono (fun _ hx => List.mem_cons_of_mem _ hx) henv)
          (argRel_mono (fun _ hx => List.mem_cons_of_mem _ hx) hdv))
      cases findBbIdx pf.bbEntries target with
      | none => exact .hlt
      | some idx =>
          exact jumpBb_wf pf hD (SEnv.rel_mono (fun _ hx => List.mem_cons_of_mem _ hx) henv) idx

private theorem compileCallArgs_wf {V₁ V₂ : QTy → Type} {L₁ L₂ : List QTy → Type}
    {D : Ctx L₁ L₂} {rs : List QTy} (pf : ParsedFn) :
    ∀ (argTys : List STy) (args : List ArgumentExpr)
      {G : Ctx V₁ V₂} {e₁ : SEnv V₁ pf.localSTys} {e₂ : SEnv V₂ pf.localSTys},
      SEnv.rel G e₁ e₂ →
      ∀ {k₁ : Tup (Arg V₁) (flatTysList argTys) → Expr V₁ L₁ rs}
        {k₂ : Tup (Arg V₂) (flatTysList argTys) → Expr V₂ L₂ rs},
        (∀ G' a₁ a₂, (∀ y, y ∈ G → y ∈ G') → TRel (ArgRel G') a₁ a₂ → Wf G' D (k₁ a₁) (k₂ a₂)) →
        Wf G D (compileCallArgs pf e₁ argTys args k₁) (compileCallArgs pf e₂ argTys args k₂)
  | [], [], _, _, _, _, _, _, hk => hk _ () () (fun _ h => h) .nil
  | s :: restTys, .ByValue e :: restArgs, _, _, _, henv, _, _, hk =>
      compileValue_wf pf henv e fun G' s' v₁ v₂ hsub hv => by
        split
        · rename_i heq; subst heq
          refine compileCallArgs_wf pf restTys restArgs (SEnv.rel_mono hsub henv) fun G'' tl₁ tl₂
            hsub2 htl => ?_
          exact hk G'' _ _ (fun y hy => hsub2 y (hsub y hy))
            (tupAppend_trel (SVal.rel_toTup (SVal.rel_mono hsub2 hv)) htl)
        · exact .hlt
  | s :: restTys, .InPlace pe :: restArgs, _, _, _, henv, _, _, hk =>
      compileValue_wf pf henv (.Load pe) fun G' s' v₁ v₂ hsub hv => by
        split
        · rename_i heq; subst heq
          refine compileCallArgs_wf pf restTys restArgs (SEnv.rel_mono hsub henv) fun G'' tl₁ tl₂
            hsub2 htl => ?_
          exact hk G'' _ _ (fun y hy => hsub2 y (hsub y hy))
            (tupAppend_trel (SVal.rel_toTup (SVal.rel_mono hsub2 hv)) htl)
        · exact .hlt
  | [], _ :: _, _, _, _, _, _, _, _ => .hlt
  | _ :: _, [], _, _, _, _, _, _, _ => .hlt

private theorem compileTerm_wf {V₁ V₂ : QTy → Type} {L₁ L₂ : List QTy → Type}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    (sigs : FnSigEnv) (pf : ParsedFn)
    {Js₁ : Tup L₁ (repSig (flatTysList pf.localSTys) pf.bbEntries.length)}
    {Js₂ : Tup L₂ (repSig (flatTysList pf.localSTys) pf.bbEntries.length)}
    (hD : ∀ x, x ∈ Tup.zip Js₁ Js₂ → x ∈ D)
    {e₁ : SEnv V₁ pf.localSTys} {e₂ : SEnv V₂ pf.localSTys}
    (henv : SEnv.rel G e₁ e₂) (t : Terminator) :
    Wf G D (compileTerm sigs pf Js₁ e₁ t) (compileTerm sigs pf Js₂ e₂ t) := by
  cases t with
  | Goto target =>
      dsimp only [compileTerm]
      cases findBbIdx pf.bbEntries target with
      | none => exact .hlt
      | some idx => exact jumpBb_wf pf hD henv idx
  | Switch val cases fallback =>
      refine compileValue_wf pf henv val fun G' s v₁ v₂ hsub hv => ?_
      cases hv with
      | int hdv =>
          exact compileSwitchCases_wf pf hD fallback cases.entries (SEnv.rel_mono hsub henv) hdv
      | _ => exact .hlt
  | Unreachable => exact .hlt
  | Intrinsic intr args _ nextBb =>
      cases intr with
      | Abort => exact .exit mrSpecAbortSym .nil
      | Assume =>
          cases nextBb with
          | none => exact .hlt
          | some nb =>
              cases args with
              | cons cond rest =>
                  cases rest with
                  | cons _ _ => exact .hlt
                  | nil =>
                      refine compileValue_wf pf henv cond fun G' s v₁ v₂ hsub hv => ?_
                      cases hv with
                      | bool hbv =>
                          dsimp only
                          cases findBbIdx pf.bbEntries nb with
                          | none => exact .hlt
                          | some idx =>
                              dsimp only
                              have hm := lookupRepLabel_mem_zip pf.bbEntries.length Js₁ Js₂ idx hD
                              cases h1 : lookupRepLabel Js₁ idx <;>
                                cases h2 : lookupRepLabel Js₂ idx <;>
                                rw [h1, h2] at hm
                              · exact .hlt
                              · exact hm.elim
                              · exact hm.elim
                              · exact .jnz hbv (.jump hm
                                  (SEnv.rel_toTup (SEnv.rel_mono hsub henv))) .hlt
                      | _ => exact .hlt
              | nil => exact .hlt
      | _ => exact .hlt
  | Call callee _ args ret nextBb unwindBb =>
      cases callee with
      | Constant c _ =>
          cases c with
          | FnPointer calleeNm =>
              cases ret with
              | Local dest =>
                  cases nextBb with
                  | some nb =>
                      cases unwindBb with
                      | some _ => exact .hlt
                      | none =>
                          dsimp only [compileTerm]
                          cases sigs.lookup calleeNm with
                          | none => exact .hlt
                          | some sig =>
                              cases findLocalIdx pf.localEntries dest with
                              | none => exact .hlt
                              | some dpair =>
                                  rcases dpair with ⟨destIdx, destSTy⟩
                                  cases findBbIdx pf.bbEntries nb with
                                  | none => exact .hlt
                                  | some nbIdx =>
                                      dsimp only
                                      split
                                      · rename_i hret; subst hret
                                        have hm := lookupRepLabel_mem_zip
                                          pf.bbEntries.length Js₁ Js₂ nbIdx hD
                                        cases h1 : lookupRepLabel Js₁ nbIdx <;>
                                          cases h2 : lookupRepLabel Js₂ nbIdx <;>
                                          rw [h1, h2] at hm
                                        · exact .hlt
                                        · exact hm.elim
                                        · exact hm.elim
                                        · refine compileCallArgs_wf pf sig.argTys args henv
                                            fun G' qa₁ qa₂ hsub hqa =>
                                              .call sig.sym hqa fun rv₁ rv₂ => ?_
                                          have hsub' : ∀ y, y ∈ G' → y ∈ Tup.zip rv₁ rv₂ ++ G' :=
                                            fun _ hy => List.mem_append_right _ hy
                                          have hrv : SVal.rel (Tup.zip rv₁ rv₂ ++ G')
                                              (SVal.ofTup rv₁) (SVal.ofTup rv₂) :=
                                            SVal.rel_ofTup rv₁ rv₂ fun _ hx =>
                                              List.mem_append_left _ hx
                                          exact .jump hm (SEnv.rel_toTup
                                            (SEnv.rel_set destIdx
                                              (SEnv.rel_mono (fun y hy => hsub' y (hsub y hy)) henv)
                                              hrv))
                                      · exact .hlt
                  | none => exact .hlt
              | _ => exact .hlt
          | _ => exact .hlt
      | _ => exact .hlt
  | StartUnwind _ _ | StopUnwind _ | ResumeUnwind => exact .hlt
  | Return =>
      dsimp only [compileTerm]
      have hget := SEnv.rel_get pf.retIdx henv
      cases hg1 : e₁.get pf.retIdx <;> cases hg2 : e₂.get pf.retIdx <;> rw [hg1, hg2] at hget
      · exact .hlt
      · exact hget.elim
      · exact hget.elim
      · rename_i p₁ p₂
        rcases p₁ with ⟨s₁, v₁⟩; rcases p₂ with ⟨s₂, v₂⟩
        rcases hget with ⟨rfl, hv⟩
        dsimp only
        split
        · rename_i heq; subst heq; exact .ret (SVal.rel_toTup hv)
        · exact .hlt

private theorem compileBlocks_wf {V₁ V₂ : QTy → Type} {L₁ L₂ : List QTy → Type}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    (sigs : FnSigEnv) (pf : ParsedFn)
    {Js₁ : Tup L₁ (repSig (flatTysList pf.localSTys) pf.bbEntries.length)}
    {Js₂ : Tup L₂ (repSig (flatTysList pf.localSTys) pf.bbEntries.length)}
    (hD : ∀ x, x ∈ Tup.zip Js₁ Js₂ → x ∈ D) :
    ∀ (bbs : List (BbName × BasicBlock)),
      WfB G D (compileBlocks sigs pf Js₁ bbs) (compileBlocks sigs pf Js₂ bbs)
  | [] => .nil
  | (_, bb) :: rest =>
      .cons
        (fun xs₁ xs₂ =>
          let henv := SEnv.rel_ofTup pf.localSTys xs₁ xs₂ fun _ hx => List.mem_append_left _ hx
          compileStmts_wf pf bb.statements henv fun _ _ _ _ henv' =>
            compileTerm_wf sigs pf hD henv' bb.terminator)
        (compileBlocks_wf sigs pf hD rest)

/-- Structural PHOAS well-formedness (`Fn.Wf`) of any `ParsedFn` compiled by `MiniRustSpec`. -/
theorem compileParsedFn_wf (sigs : FnSigEnv) (pf : ParsedFn) :
    Fn.Wf (compileParsedFn sigs pf) := by
  intro V₁ V₂ L₁ L₂ args₁ args₂
  dsimp only [compileParsedFn, compileParsedBody]
  have henv0 : SEnv.rel (Tup.zip args₁ args₂)
      (initArgEnv (SEnv.default pf.localSTys) pf.argIdxs args₁)
      (initArgEnv (SEnv.default pf.localSTys) pf.argIdxs args₂) :=
    initArgEnv_rel pf.argIdxs args₁ args₂ (SEnv.rel_default _ _) (fun _ hx => hx)
  refine .group
    (fun Js₁ Js₂ => compileBlocks_wf sigs pf (fun _ hx => List.mem_append_left _ hx) pf.bbEntries)
    (fun Js₁ Js₂ => by
      have hm := lookupRepLabel_mem_zip pf.bbEntries.length Js₁ Js₂ pf.startBbIdx
        (fun _ hx => List.mem_append_left [] hx)
      cases h1 : lookupRepLabel Js₁ pf.startBbIdx <;>
        cases h2 : lookupRepLabel Js₂ pf.startBbIdx <;>
        rw [h1, h2] at hm
      · exact .hlt
      · exact hm.elim
      · exact hm.elim
      · exact .jump hm (SEnv.rel_toTup henv0))

/-- Structural PHOAS well-formedness (`Fn.Wf`) of any upstream `MiniRust.Function`
(`Upstream/Lang/Syntax.lean`) compiled by `compileFunc`. -/
theorem compileFunc_wf {sigs : FnSigEnv} {sym : Sym} {fn : Function} {qfn : Fn}
    (hc : compileFunc sigs sym fn = some qfn) : Fn.Wf qfn := by
  unfold compileFunc at hc
  cases hp : parseFn sym fn with
  | none => rw [hp] at hc; cases hc
  | some pf =>
      rw [hp] at hc; cases hc
      exact compileParsedFn_wf sigs pf

private theorem compileFuncs_loop_wf (sigs : FnSigEnv) (symOf : FnName → Sym) :
    ∀ (entries : List (FnName × Function)) (acc fns : List Fn),
      (∀ f ∈ acc, Fn.Wf f) →
      List.mapM.loop (m := Option) (fun (nm, fn) => compileFunc sigs (symOf nm) fn)
        entries acc = some fns →
      ∀ f ∈ fns, Fn.Wf f
  | [], acc, fns, hacc, hloop => by
      simp only [List.mapM.loop, pure, Option.some.injEq] at hloop
      subst hloop
      intro f hf
      exact hacc f (List.mem_reverse.mp hf)
  | (nm, fn) :: rest, acc, fns, hacc, hloop => by
      simp only [List.mapM.loop, bind] at hloop
      cases hcf : compileFunc sigs (symOf nm) fn with
      | none => rw [hcf] at hloop; cases hloop
      | some qfn =>
          rw [hcf] at hloop
          refine compileFuncs_loop_wf sigs symOf rest (qfn :: acc) fns ?_ hloop
          intro f hf
          rcases List.mem_cons.mp hf with rfl | hmem
          · exact compileFunc_wf hcf
          · exact hacc f hmem

/-- Structural PHOAS well-formedness (`Fn.Wf`) of every function in a `LeanQbe.T.Module`
compiled by `compileProgram`. -/
theorem compileProgram_wf {prog : Program} {symOf : FnName → Sym} {M : Module}
    (hc : compileProgram prog symOf = some M) :
    ∀ f ∈ M.fns, Fn.Wf f := by
  unfold compileProgram at hc
  cases hsig : buildSigEnv symOf prog with
  | none => rw [hsig] at hc; cases hc
  | some sigs =>
      rw [hsig] at hc
      dsimp only at hc
      cases hmap :
          prog.functions.entries.mapM (fun (nm, fn) => compileFunc sigs (symOf nm) fn) with
      | none => rw [hmap] at hc; cases hc
      | some fns =>
          rw [hmap] at hc
          cases hc
          exact compileFuncs_loop_wf sigs symOf prog.functions.entries [] fns
            (fun _ h => nomatch h) hmap

end

end LeanQbe.T.Frontend.MiniRustSpec
