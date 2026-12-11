/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.Wf

/-!
# Shared QBE PHOAS Tuple, Label & Op Combinator Kit (`Frontend.PhoasKit`)

Shared right-nested `Tup` combinators (`tupAppend`, `tupSplit`), repeat-signature CFG label lookup
(`repSig`, `lookupRepLabel`), single-result PHOAS `OpCode` emitters (`letOp1`, `letOp2`,
`letOp1Arg`, `letOp2Arg`), and their structural `LeanQbe.T.Wf` / `vals` / `TRel` / `Tup.zip`
lemmas shared across `MiniRust` and `MiniRustSpec` (`<= std3`, `0` sorry, `WPLemmas`-free).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.PhoasKit

open LeanQbe.T (Ty Arg Val Tup TRel Ctx ArgRel Wf OpCode Expr op1 op2 vals)

@[expose] public section

/-! ## 1. Right-Nested Tuple Append / Split & Repeat-Signature Label Lookup -/

/-- Concatenate two right-nested tuples. -/
def tupAppend {α : Type} {f : α → Type} :
    {xs ys : List α} → Tup f xs → Tup f ys → Tup f (xs ++ ys)
  | [] => fun _ bs => bs
  | _ :: _ => fun as bs => (as.1, tupAppend as.2 bs)

/-- Split a right-nested tuple along `xs ++ ys`. -/
def tupSplit {α : Type} {f : α → Type} :
    (xs : List α) → {ys : List α} → Tup f (xs ++ ys) → Tup f xs × Tup f ys
  | [], _, bs => ((), bs)
  | _ :: xs, _, (a, p) =>
      let (as, bs) := tupSplit xs p
      ((a, as), bs)

/-- Repeat a block parameter signature `n` times for `Expr.group`. -/
@[reducible] def repSig (ts : List Ty) (n : Nat) : List (List Ty) :=
  List.replicate n ts

/-- Look up label `idx` in a repeat-signature `Tup L (repSig ts n)`
(equivalently `Tup L (List.replicate n ts)`). -/
def lookupRepLabel {L : List Ty → Type} {ts : List Ty} :
    {n : Nat} → Tup L (repSig ts n) → Nat → Option (L ts)
  | 0 => fun _ _ => none
  | _ + 1 => fun js idx =>
      match idx with
      | 0 => some js.1
      | idx + 1 => lookupRepLabel js.2 idx

/-! ## 2. Single-Result PHOAS `OpCode` Emitters -/

/-- Emit a single-result unary operation binding the raw result variable `V r`. -/
def letOp1 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {t r : Ty}
    (c : OpCode [t] [r]) (a : Arg V t) (k : V r → Expr V L rs) :
    Expr V L rs :=
  .let_ (op1 c a) fun r => k r.1

/-- Emit a single-result binary operation binding the raw result variable `V r`. -/
def letOp2 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {t u r : Ty}
    (c : OpCode [t, u] [r]) (a : Arg V t) (b : Arg V u) (k : V r → Expr V L rs) :
    Expr V L rs :=
  .let_ (op2 c a b) fun r => k r.1

/-- Emit a single-result unary operation passing the result wrapped as `Arg.var`. -/
abbrev letOp1Arg {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {t r : Ty}
    (c : OpCode [t] [r]) (a : Arg V t) (k : Arg V r → Expr V L rs) :
    Expr V L rs :=
  letOp1 c a fun v => k (.var v)

/-- Emit a single-result binary operation passing the result wrapped as `Arg.var`. -/
abbrev letOp2Arg {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {t u r : Ty}
    (c : OpCode [t, u] [r]) (a : Arg V t) (b : Arg V u)
    (k : Arg V r → Expr V L rs) : Expr V L rs :=
  letOp2 c a b fun v => k (.var v)

end

public section

/-! ## 3. Tuple, Label-Lookup, `ArgRel` & `letOp` Parametricity Lemmas -/

theorem tupSplit_tupAppend {α : Type} {f : α → Type}
    {xs ys : List α} (a : Tup f xs) (b : Tup f ys) :
    tupSplit xs (tupAppend a b) = (a, b) := by
  induction xs with
  | nil => cases a; rfl
  | cons _ _ ih =>
      rcases a with ⟨hd, tl⟩
      dsimp only [tupAppend, tupSplit]
      rw [ih tl]

theorem tupAppend_tupSplit {α : Type} {f : α → Type}
    (xs : List α) {ys : List α} (t : Tup f (xs ++ ys)) :
    tupAppend (tupSplit xs t).1 (tupSplit xs t).2 = t := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
      rcases t with ⟨a, r⟩
      dsimp only [tupSplit, tupAppend]
      exact congrArg (Prod.mk a) (ih r)

theorem tupAppend_vals {xs ys : List Ty}
    (a : Tup (Arg Val) xs) (b : Tup (Arg Val) ys) :
    vals (tupAppend a b) = tupAppend (vals a) (vals b) := by
  induction xs with
  | nil => cases a; rfl
  | cons _ _ ih =>
      rcases a with ⟨hd, tl⟩
      dsimp only [tupAppend, vals]
      exact congrArg (Prod.mk _) (ih tl)

theorem tupAppend_trel {α : Type} {f g : α → Type} {R : ∀ a, f a → g a → Prop}
    {xs ys : List α} {a₁ : Tup f xs} {a₂ : Tup g xs} {b₁ : Tup f ys} {b₂ : Tup g ys}
    (ha : TRel R a₁ a₂) (hb : TRel R b₁ b₂) :
    TRel R (tupAppend a₁ b₁) (tupAppend a₂ b₂) := by
  induction ha with
  | nil => exact hb
  | cons h _ ih => exact .cons h ih

theorem tupSplit_zip {α : Type} {f g : α → Type}
    (xs : List α) {ys : List α} (t₁ : Tup f (xs ++ ys)) (t₂ : Tup g (xs ++ ys)) :
    Tup.zip (tupSplit xs t₁).1 (tupSplit xs t₂).1 ++
      Tup.zip (tupSplit xs t₁).2 (tupSplit xs t₂).2 = Tup.zip t₁ t₂ := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
      rcases t₁ with ⟨_, r₁⟩
      rcases t₂ with ⟨_, r₂⟩
      dsimp only [tupSplit, Tup.zip, List.cons_append]
      exact congrArg _ (ih r₁ r₂)

theorem lookupRepLabel_mem_zip {L₁ L₂ : List Ty → Type} {ts : List Ty} {D : Ctx L₁ L₂}
    {n : Nat} (Js₁ : Tup L₁ (repSig ts n)) (Js₂ : Tup L₂ (repSig ts n))
    (idx : Nat) (hsub : ∀ x, x ∈ Tup.zip Js₁ Js₂ → x ∈ D) :
    (lookupRepLabel Js₁ idx = none ∧ lookupRepLabel Js₂ idx = none) ∨
    ∃ j₁ j₂, lookupRepLabel Js₁ idx = some j₁ ∧ lookupRepLabel Js₂ idx = some j₂ ∧
      ⟨ts, j₁, j₂⟩ ∈ D := by
  induction n generalizing idx with
  | zero =>
      cases Js₁; cases Js₂
      exact Or.inl ⟨rfl, rfl⟩
  | succ _ ih =>
      rcases Js₁ with ⟨j₁, js₁⟩
      rcases Js₂ with ⟨j₂, js₂⟩
      cases idx with
      | zero =>
          exact Or.inr ⟨j₁, j₂, rfl, rfl, hsub ⟨ts, j₁, j₂⟩ (List.mem_cons_self ..)⟩
      | succ idx' =>
          exact ih js₁ js₂ idx' (fun x hx => hsub x (List.mem_cons_of_mem _ hx))

theorem argRel_mono {V₁ V₂ : Ty → Type} {G G' : Ctx V₁ V₂}
    (hsub : ∀ x, x ∈ G → x ∈ G') {t : Ty} {a₁ : Arg V₁ t} {a₂ : Arg V₂ t}
    (h : ArgRel G t a₁ a₂) : ArgRel G' t a₁ a₂ := by
  cases h with
  | var hm => exact .var (hsub _ hm)
  | imm c => exact .imm c

theorem argRel_cast {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} {t u : Ty} (h : t = u)
    {a₁ : Arg V₁ t} {a₂ : Arg V₂ t} (hr : ArgRel G t a₁ a₂) :
    ArgRel G u (h ▸ a₁) (h ▸ a₂) := by
  subst h; exact hr

theorem argRel_castBits {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} {m n : Nat} (h : m = n)
    {a₁ : Arg V₁ (.bits m)} {a₂ : Arg V₂ (.bits m)} (hr : ArgRel G (.bits m) a₁ a₂) :
    ArgRel G (.bits n) (h ▸ a₁) (h ▸ a₂) := by
  subst h; exact hr

theorem letOp1_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {t r : Ty} (c : OpCode [t] [r])
    {a₁ : Arg V₁ t} {a₂ : Arg V₂ t} (ha : ArgRel G t a₁ a₂)
    {k₁ : V₁ r → Expr V₁ L₁ rs} {k₂ : V₂ r → Expr V₂ L₂ rs}
    (hk : ∀ (v₁ : V₁ r) (v₂ : V₂ r), Wf (⟨r, v₁, v₂⟩ :: G) D (k₁ v₁) (k₂ v₂)) :
    Wf G D (letOp1 c a₁ k₁) (letOp1 c a₂ k₂) :=
  .let_ (.mk c (.cons ha .nil)) fun (v₁, ()) (v₂, ()) => hk v₁ v₂

theorem letOp2_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {t u r : Ty} (c : OpCode [t, u] [r])
    {a₁ : Arg V₁ t} {a₂ : Arg V₂ t} {b₁ : Arg V₁ u} {b₂ : Arg V₂ u}
    (ha : ArgRel G t a₁ a₂) (hb : ArgRel G u b₁ b₂)
    {k₁ : V₁ r → Expr V₁ L₁ rs} {k₂ : V₂ r → Expr V₂ L₂ rs}
    (hk : ∀ (v₁ : V₁ r) (v₂ : V₂ r), Wf (⟨r, v₁, v₂⟩ :: G) D (k₁ v₁) (k₂ v₂)) :
    Wf G D (letOp2 c a₁ b₁ k₁) (letOp2 c a₂ b₂ k₂) :=
  .let_ (.mk c (.cons ha (.cons hb .nil))) fun (v₁, ()) (v₂, ()) => hk v₁ v₂

end

end LeanQbe.T.Frontend.PhoasKit
