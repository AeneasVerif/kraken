/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.Wf
public import LeanQbe.T.WP

/-!
# Shared QBE PHOAS Tuple, Environment, Label & Op Combinator Kit (`Frontend.PhoasKit`)

Shared right-nested `Tup` combinators (`tupAppend`, `tupSplit`), repeat-signature CFG label lookup
and block groups (`repSig`, `lookupRepLabel`, `jumpRepLabel`, `mapRepBlocks`), generic typed PHOAS
local environments (`flatTysOf`, `PEnv`), single-result PHOAS `OpCode` emitters (`letOp1`, `letOp2`,
`letOp1Arg`, `letOp2Arg`), and their structural `LeanQbe.T.Wf` / `LeanQbe.T.wp` / `Closed` lemmas
shared across `Hare`, `MiniRust`, and `MiniRustSpec` (`<= std3`, `0` sorry, `WPLemmas`-free).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.PhoasKit

open LeanQbe.T (Ty Arg Val Tup TRel Ctx ArgRel Wf WfB OpCode Expr Blocks Env Cont Post XPost Closed
  op1 op2 vals)

@[expose] public section

/-! ## 1. Right-Nested Tuple Append / Split & Repeat-Signature CFG Combinators -/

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

/-- Look up label `idx` in a repeat-signature `Tup L (repSig ts n)`. -/
def lookupRepLabel {L : List Ty → Type} {ts : List Ty} :
    {n : Nat} → Tup L (repSig ts n) → Nat → Option (L ts)
  | 0 => fun _ _ => none
  | _ + 1 => fun js idx =>
      match idx with
      | 0 => some js.1
      | idx + 1 => lookupRepLabel js.2 idx

/-- Emit a `.jump` to repeat-signature label `idx` passing `args`, or `.hlt` if out of bounds. -/
def jumpRepLabel {V : Ty → Type} {L : List Ty → Type} {ts rs : List Ty} {n : Nat}
    (Js : Tup L (repSig ts n)) (idx : Nat) (args : Tup (Arg V) ts) : Expr V L rs :=
  match lookupRepLabel Js idx with
  | some lbl => .jump lbl args
  | none => .hlt

/-- Build a uniform repeat-signature `Blocks` group by mapping `f` over `xs`. -/
def mapRepBlocks {V : Ty → Type} {L : List Ty → Type} {ts rs : List Ty} {α : Type}
    (f : α → Tup V ts → Expr V L rs) :
    (xs : List α) → Blocks V L rs (repSig ts xs.length)
  | [] => .nil
  | x :: rest => .cons (f x) (mapRepBlocks f rest)

/-- Flatten a list of abstract scalar descriptors `List S` into `List Ty`. -/
@[reducible] def flatTysOf {S : Type} (flat : S → List Ty) : List S → List Ty
  | [] => []
  | s :: rest => flat s ++ flatTysOf flat rest

/-! ## 2. Generic Typed PHOAS Local Environment (`PEnv`) -/

/-- Typed PHOAS local variable environment indexed by `locals : List S`. -/
abbrev PEnv {S : Type} (ValOf : (Ty → Type) → S → Type) (V : Ty → Type) (locals : List S) : Type :=
  Tup (ValOf V) locals

namespace PEnv

def default {S : Type} {ValOf : (Ty → Type) → S → Type} {V : Ty → Type}
    (defVal : (s : S) → ValOf V s) : (locals : List S) → PEnv ValOf V locals
  | [] => ()
  | s :: rest => (defVal s, default defVal rest)

def toTup {S : Type} {ValOf : (Ty → Type) → S → Type} {V : Ty → Type}
    (flat : S → List Ty) (valToTup : {s : S} → ValOf V s → Tup (Arg V) (flat s)) :
    {locals : List S} → PEnv ValOf V locals → Tup (Arg V) (flatTysOf flat locals)
  | [], () => ()
  | _ :: _, (sv, rest) => tupAppend (valToTup sv) (toTup flat valToTup rest)

def ofTup {S : Type} {ValOf : (Ty → Type) → S → Type} {V : Ty → Type}
    (flat : S → List Ty) (valOfTup : (s : S) → Tup V (flat s) → ValOf V s) :
    (locals : List S) → Tup V (flatTysOf flat locals) → PEnv ValOf V locals
  | [], () => ()
  | s :: rest, xs =>
      let (hd, tl) := tupSplit (flat s) xs
      (valOfTup s hd, ofTup flat valOfTup rest tl)

def get {S : Type} {ValOf : (Ty → Type) → S → Type} {V : Ty → Type} :
    {locals : List S} → PEnv ValOf V locals → Nat → Option ((s : S) × ValOf V s)
  | [], (), _ => none
  | s :: _, (sv, _), 0 => some ⟨s, sv⟩
  | _ :: _, (_, rest), i + 1 => get rest i

def set {S : Type} [DecidableEq S] {ValOf : (Ty → Type) → S → Type} {V : Ty → Type} :
    {locals : List S} → PEnv ValOf V locals → Nat → {s : S} → ValOf V s → PEnv ValOf V locals
  | [], (), _, _, _ => ()
  | s' :: _, (sv, rest), 0, s, v =>
      if h : s = s' then (h ▸ v, rest) else (sv, rest)
  | _ :: _, (sv, rest), i + 1, _, v => (sv, set rest i v)

def rel {S : Type} {ValOf : (Ty → Type) → S → Type} {V₁ V₂ : Ty → Type}
    (valRel : {s : S} → ValOf V₁ s → ValOf V₂ s → Prop) :
    {locals : List S} → PEnv ValOf V₁ locals → PEnv ValOf V₂ locals → Prop
  | [], (), () => True
  | _ :: _, (v₁, e₁), (v₂, e₂) => valRel v₁ v₂ ∧ rel valRel e₁ e₂

end PEnv

/-! ## 3. Single-Result PHOAS `OpCode` Emitters -/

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

/-! ## 4. Tuple, Label-Lookup, `ArgRel`, `letOp` & `PEnv` Lemmas -/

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

theorem jumpRepLabel_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {ts rs : List Ty}
    {n : Nat} {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {Js₁ : Tup L₁ (repSig ts n)} {Js₂ : Tup L₂ (repSig ts n)}
    (hJs : ∀ x, x ∈ Tup.zip Js₁ Js₂ → x ∈ D)
    (idx : Nat) {a₁ : Tup (Arg V₁) ts} {a₂ : Tup (Arg V₂) ts}
    (ha : TRel (ArgRel G) a₁ a₂) :
    Wf G D (jumpRepLabel (rs := rs) Js₁ idx a₁) (jumpRepLabel Js₂ idx a₂) := by
  unfold jumpRepLabel
  rcases lookupRepLabel_mem_zip Js₁ Js₂ idx hJs with ⟨h1, h2⟩ | ⟨_, _, h1, h2, hl⟩
  · rw [h1, h2]; exact .hlt
  · rw [h1, h2]; exact .jump hl ha

theorem mapRepBlocks_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {ts rs : List Ty}
    {α : Type} {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {f₁ : α → Tup V₁ ts → Expr V₁ L₁ rs} {f₂ : α → Tup V₂ ts → Expr V₂ L₂ rs} :
    ∀ (xs : List α),
      (∀ x ∈ xs, ∀ (t₁ : Tup V₁ ts) (t₂ : Tup V₂ ts),
        Wf (Tup.zip t₁ t₂ ++ G) D (f₁ x t₁) (f₂ x t₂)) →
      WfB G D (mapRepBlocks f₁ xs) (mapRepBlocks f₂ xs)
  | [], _ => .nil
  | x :: rest, hf =>
      .cons (fun t₁ t₂ => hf x (List.mem_cons_self ..) t₁ t₂)
        (mapRepBlocks_wf rest fun y hy => hf y (List.mem_cons_of_mem _ hy))

theorem closed_mapRepBlocks_get {Γ : Env} {ts rs : List Ty} {Q : Post rs} {X : XPost}
    {α : Type} (f : α → Tup Val ts → Expr Val Cont rs) :
    ∀ (xs : List α) (Js : Tup Cont (repSig ts xs.length)) (idx : Nat) (x : α),
      Closed Γ Q X (mapRepBlocks f xs) Js →
      xs[idx]? = some x →
      ∃ lbl, lookupRepLabel Js idx = some lbl ∧
        ∀ args m, LeanQbe.T.wp Γ Q X (f x args) m → lbl args m
  | [], (), _, _, _, hget => by simp at hget
  | _ :: _, (j0, _), 0, _, hcl, hget => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      exact ⟨j0, rfl, hcl.1⟩
  | _ :: rest, (_, js), idx + 1, x, hcl, hget =>
      closed_mapRepBlocks_get f rest js idx x hcl.2 hget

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

theorem letOp1_wp {Γ : Env} {t u : Ty} {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : OpCode [t] [u]} {a : Arg Val t} {k : Val u → Expr Val Cont rs} {m : Mem 64}
    (h : c.wp (a.val, ()) (fun (r, ()) => LeanQbe.T.wp Γ Q X (k r) m)) :
    LeanQbe.T.wp Γ Q X (letOp1 c a k) m :=
  h

theorem letOp2_wp {Γ : Env} {t u w : Ty} {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : OpCode [t, u] [w]} {a : Arg Val t} {b : Arg Val u}
    {k : Val w → Expr Val Cont rs} {m : Mem 64}
    (h : c.wp (a.val, b.val, ()) (fun (r, ()) => LeanQbe.T.wp Γ Q X (k r) m)) :
    LeanQbe.T.wp Γ Q X (letOp2 c a b k) m :=
  h

namespace PEnv

theorem rel_mono {S : Type} {ValOf : (Ty → Type) → S → Type} {V₁ V₂ : Ty → Type}
    {r r' : {s : S} → ValOf V₁ s → ValOf V₂ s → Prop}
    (hsub : ∀ {s : S} {v₁ : ValOf V₁ s} {v₂ : ValOf V₂ s}, r v₁ v₂ → r' v₁ v₂) :
    ∀ {locals : List S} {e₁ : PEnv ValOf V₁ locals} {e₂ : PEnv ValOf V₂ locals},
      rel r e₁ e₂ → rel r' e₁ e₂
  | [], (), (), _ => trivial
  | _ :: _, (_, _), (_, _), ⟨hv, he⟩ => ⟨hsub hv, rel_mono hsub he⟩

theorem rel_default {S : Type} {ValOf : (Ty → Type) → S → Type} {V₁ V₂ : Ty → Type}
    {r : {s : S} → ValOf V₁ s → ValOf V₂ s → Prop}
    {def₁ : (s : S) → ValOf V₁ s} {def₂ : (s : S) → ValOf V₂ s}
    (hdef : ∀ s, r (def₁ s) (def₂ s)) :
    ∀ (locals : List S), rel r (default def₁ locals) (default def₂ locals)
  | [] => trivial
  | s :: rest => ⟨hdef s, rel_default hdef rest⟩

theorem rel_toTup {S : Type} {ValOf : (Ty → Type) → S → Type} {V₁ V₂ : Ty → Type}
    {G : Ctx V₁ V₂} {flat : S → List Ty}
    {r : {s : S} → ValOf V₁ s → ValOf V₂ s → Prop}
    {to₁ : {s : S} → ValOf V₁ s → Tup (Arg V₁) (flat s)}
    {to₂ : {s : S} → ValOf V₂ s → Tup (Arg V₂) (flat s)}
    (hto : ∀ {s : S} {v₁ : ValOf V₁ s} {v₂ : ValOf V₂ s},
      r v₁ v₂ → TRel (ArgRel G) (to₁ v₁) (to₂ v₂)) :
    ∀ {locals : List S} {e₁ : PEnv ValOf V₁ locals} {e₂ : PEnv ValOf V₂ locals},
      rel r e₁ e₂ → TRel (ArgRel G) (toTup flat to₁ e₁) (toTup flat to₂ e₂)
  | [], (), (), _ => .nil
  | _ :: _, (_, _), (_, _), ⟨hv, he⟩ => tupAppend_trel (hto hv) (rel_toTup hto he)

theorem rel_ofTup {S : Type} {ValOf : (Ty → Type) → S → Type} {V₁ V₂ : Ty → Type}
    {G : Ctx V₁ V₂} {flat : S → List Ty}
    {r : {s : S} → ValOf V₁ s → ValOf V₂ s → Prop}
    {of₁ : (s : S) → Tup V₁ (flat s) → ValOf V₁ s}
    {of₂ : (s : S) → Tup V₂ (flat s) → ValOf V₂ s}
    (hof : ∀ (s : S) (t₁ : Tup V₁ (flat s)) (t₂ : Tup V₂ (flat s)),
      (∀ x, x ∈ Tup.zip t₁ t₂ → x ∈ G) → r (of₁ s t₁) (of₂ s t₂)) :
    ∀ (locals : List S) (t₁ : Tup V₁ (flatTysOf flat locals)) (t₂ : Tup V₂ (flatTysOf flat locals)),
      (∀ x, x ∈ Tup.zip t₁ t₂ → x ∈ G) →
      rel r (ofTup flat of₁ locals t₁) (ofTup flat of₂ locals t₂)
  | [], (), (), _ => trivial
  | s :: rest, t₁, t₂, hsub => by
      have hzip := tupSplit_zip (flat s) t₁ t₂
      exact ⟨hof s _ _ (fun x hx => hsub x (hzip ▸ List.mem_append_left _ hx)),
        rel_ofTup hof rest _ _ (fun x hx => hsub x (hzip ▸ List.mem_append_right _ hx))⟩

theorem rel_get {S : Type} {ValOf : (Ty → Type) → S → Type} {V₁ V₂ : Ty → Type}
    {r : {s : S} → ValOf V₁ s → ValOf V₂ s → Prop} :
    ∀ {locals : List S} {e₁ : PEnv ValOf V₁ locals} {e₂ : PEnv ValOf V₂ locals} (i : Nat),
      rel r e₁ e₂ →
      match get e₁ i, get e₂ i with
      | some ⟨s₁, v₁⟩, some ⟨s₂, v₂⟩ => ∃ h : s₁ = s₂, r (h ▸ v₁) v₂
      | none, none => True
      | _, _ => False
  | [], (), (), _, _ => trivial
  | _ :: _, (_, _), (_, _), 0, ⟨hv, _⟩ => ⟨rfl, hv⟩
  | _ :: _, (_, _), (_, _), i + 1, ⟨_, he⟩ => rel_get i he

theorem rel_set {S : Type} [DecidableEq S] {ValOf : (Ty → Type) → S → Type} {V₁ V₂ : Ty → Type}
    {r : {s : S} → ValOf V₁ s → ValOf V₂ s → Prop} :
    ∀ {locals : List S} {e₁ : PEnv ValOf V₁ locals} {e₂ : PEnv ValOf V₂ locals}
      (i : Nat) {s : S} {v₁ : ValOf V₁ s} {v₂ : ValOf V₂ s},
      rel r e₁ e₂ → r v₁ v₂ → rel r (set e₁ i v₁) (set e₂ i v₂)
  | [], (), (), _, _, _, _, _, _ => trivial
  | s' :: _, (_, _), (_, _), 0, s, _, _, ⟨h0, he⟩, hv => by
      dsimp only [set]
      by_cases h : s = s'
      · subst h; rw [dite_eq_left rfl, dite_eq_left rfl]; exact ⟨hv, he⟩
      · rw [dite_eq_right h, dite_eq_right h]; exact ⟨h0, he⟩
  | _ :: _, (_, _), (_, _), i + 1, _, _, _, ⟨h0, he⟩, hv =>
      ⟨h0, rel_set i he hv⟩

theorem get_set_eq {S : Type} [DecidableEq S] {ValOf : (Ty → Type) → S → Type} {V : Ty → Type} :
    ∀ {locals : List S} (env : PEnv ValOf V locals) (i : Nat) {s : S} (sv : ValOf V s),
      locals[i]? = some s →
      get (set env i sv) i = some ⟨s, sv⟩
  | [], (), _, _, _, h => by simp at h
  | _ :: _, (_, _), 0, _, _, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      dsimp only [set, get]
      rw [dite_eq_left rfl]
  | _ :: _, (_, env), i + 1, _, sv, h =>
      get_set_eq env i sv h

theorem get_set_ne {S : Type} [DecidableEq S] {ValOf : (Ty → Type) → S → Type} {V : Ty → Type} :
    ∀ {locals : List S} (env : PEnv ValOf V locals) {i j : Nat} {s : S} (sv : ValOf V s),
      i ≠ j →
      get (set env i sv) j = get env j
  | [], (), _, _, _, _, _ => rfl
  | _ :: _, (_, _), 0, 0, _, _, hne => absurd rfl hne
  | s' :: _, (_, _), 0, _ + 1, s, _, _ => by
      dsimp only [set]
      by_cases h : s = s'
      · subst h; rw [dite_eq_left rfl]; rfl
      · rw [dite_eq_right h]
  | _ :: _, (_, _), _ + 1, 0, _, _, _ => rfl
  | _ :: _, (_, env), i + 1, j + 1, _, sv, hne =>
      get_set_ne env sv (fun h => hne (congrArg Nat.succ h))

theorem get_of_getElem? {S : Type} {ValOf : (Ty → Type) → S → Type} {V : Ty → Type} :
    ∀ {locals : List S} (env : PEnv ValOf V locals) {i : Nat} {s : S},
      locals[i]? = some s →
      ∃ sv : ValOf V s, get env i = some ⟨s, sv⟩
  | [], (), _, _, h => by simp at h
  | _ :: _, (sv, _), 0, _, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h; exact ⟨sv, rfl⟩
  | _ :: _, (_, env), _ + 1, _, h =>
      get_of_getElem? env h

theorem vals_toTup_ofTup {S : Type} {ValOf : (Ty → Type) → S → Type}
    {flat : S → List Ty}
    {valToTup : {s : S} → ValOf Val s → Tup (Arg Val) (flat s)}
    {valOfTup : (s : S) → Tup Val (flat s) → ValOf Val s}
    (hval : ∀ (s : S) (xs : Tup Val (flat s)), vals (valToTup (valOfTup s xs)) = xs) :
    ∀ (locals : List S) (xs : Tup Val (flatTysOf flat locals)),
      vals (toTup flat valToTup (ofTup flat valOfTup locals xs)) = xs
  | [], () => rfl
  | s :: rest, xs => by
      dsimp only [ofTup, toTup]
      rw [tupAppend_vals, hval s _, vals_toTup_ofTup hval rest, tupAppend_tupSplit]

theorem get_ofTup_toTup {S : Type} {ValOf : (Ty → Type) → S → Type}
    {flat : S → List Ty}
    {valToTup : {s : S} → ValOf Val s → Tup (Arg Val) (flat s)}
    {valOfTup : (s : S) → Tup Val (flat s) → ValOf Val s}
    (hval : ∀ {s : S} (sv : ValOf Val s),
      vals (valToTup (valOfTup s (vals (valToTup sv)))) = vals (valToTup sv)) :
    ∀ {locals : List S} (env : PEnv ValOf Val locals) (i : Nat),
      match get env i, get (ofTup flat valOfTup locals (vals (toTup flat valToTup env))) i with
      | some ⟨s₁, v₁⟩, some ⟨s₂, v₂⟩ =>
          ∃ h : s₁ = s₂, vals (valToTup (h ▸ v₁)) = vals (valToTup v₂)
      | none, none => True
      | _, _ => False
  | [], (), _ => trivial
  | _ :: _, (sv, _), 0 => by
      dsimp only [toTup, ofTup, get]
      rw [tupAppend_vals, tupSplit_tupAppend]
      exact ⟨rfl, (hval sv).symm⟩
  | _ :: _, (_, env), i + 1 => by
      dsimp only [toTup, ofTup, get]
      rw [tupAppend_vals, tupSplit_tupAppend]
      exact get_ofTup_toTup hval env i

end PEnv

end

end LeanQbe.T.Frontend.PhoasKit
