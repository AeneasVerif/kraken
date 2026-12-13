/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Mem
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.RodataLemmas

/-!
# Pure Workspace `StateLens` / `SetLens` / `CtxBox` Lemmas (`FrameCalcExt.StateLensLemmas`)

Pure `<= std3` workspace lens definitions (`CtxBox`, `StateLens`, `SetLens`, `Ws`, `Schema`,
`Store`), focus/unfocus framing theorems, and `c0_state_lens!` syntax categories split out of
`StateLens.lean` so proof modules share a zero-`meta` kernel lemma surface.
-/

set_option autoImplicit false

namespace LeanQbe.T.FC.Ext
open Std Std.ExtHashMap LeanQbe.T

public section

/-!
## 1. Exposed Definitions: `CtxBox`, `StateLens`, `SetLens`, `Ws`, `Schema`/`Store`
-/
/-- Opaque box wrapping pure context invariants so `fsteps` / `Grind` skip internalising them. -/
@[expose] def CtxBox (P : Prop) : Prop := P
/-- Generic multi-slice workspace lens over tag type `ι` and state type `σ`. -/
structure StateLens (ι σ : Type _) where
  tags : List ι
  nodup : tags.Nodup
  atom : ι → σ → Mem 64 → Prop
/-- Typed multi-slice workspace lens with `O(1)` `get`/`set` frame laws. -/
structure SetLens.{u, v, w} (ι : Type u) (σ : Type v) where
  tags : List ι
  nodup : tags.Nodup
  Val : ι → Type w
  get : σ → (i : ι) → Val i
  set : σ → (i : ι) → Val i → σ
  pred : (i : ι) → Val i → Mem 64 → Prop
  get_set_self : ∀ s i v, get (set s i v) i = v
  get_set_ne : ∀ s i j v, j ≠ i → get (set s i v) j = get s j
/-- Forget `get`/`set` structure to obtain a generic `StateLens ι σ`. -/
@[expose] def SetLens.toStateLens {ι σ : Type _} (L : SetLens ι σ) : StateLens ι σ :=
  ⟨L.tags, L.nodup, fun i s => L.pred i (L.get s i)⟩
namespace Ws
@[expose] def sepL : List (Mem 64 → Prop) → Mem 64 → Prop | [] => emp | p :: ps => p ⋆ sepL ps
@[expose] def sepRight : List (Mem 64 → Prop) → (Mem 64 → Prop) → Mem 64 → Prop
  | [], tail => tail | p :: ps, tail => p ⋆ sepRight ps tail
@[expose] def At {ι σ : Type _} (L : StateLens ι σ) (s : σ) : Mem 64 → Prop :=
  sepL (L.tags.map (L.atom · s))
@[expose] def Sub {ι σ : Type _} (L : StateLens ι σ) (s : σ) (sub : List ι) : Mem 64 → Prop :=
  sepL (sub.map (L.atom · s))
@[expose] def Rest {ι σ : Type _} [DecidableEq ι] (L : StateLens ι σ) (s : σ)
    (hidden : List ι) : Mem 64 → Prop :=
  sepL ((L.tags.filter (· ∉ hidden)).map (L.atom · s))
@[expose] def AgreeOutside {ι σ : Type _} [DecidableEq ι] (L : StateLens ι σ)
    (sub : List ι) (s s' : σ) : Prop :=
  ∀ k ∈ L.tags, k ∉ sub → L.atom k s' = L.atom k s
structure Schema.{u, w} (ι : Type u) where
  tags : List ι
  nodup : tags.Nodup
  Val : ι → Type w
  atom : (i : ι) → Val i → Mem 64 → Prop
@[expose, reducible] def Store.{u, w} {ι : Type u} (S : Schema.{u, w} ι) : Type (max u w) :=
  (i : ι) → S.Val i
@[expose] def Store.get {ι : Type _} {S : Schema ι} (st : Store S) (i : ι) : S.Val i := st i
@[expose] def Store.set {ι : Type _} [DecidableEq ι] {S : Schema ι} (st : Store S) (i : ι)
    (v : S.Val i) : Store S := fun j => if h : j = i then h ▸ v else st j
@[simp] theorem Store.get_set_self {ι : Type _} [DecidableEq ι] {S : Schema ι} (st : Store S)
    (i : ι) (v : S.Val i) : (st.set i v).get i = v := by simp [Store.get, Store.set]
@[simp] theorem Store.get_set_ne {ι : Type _} [DecidableEq ι] {S : Schema ι} (st : Store S)
    {i j : ι} (hne : j ≠ i) (v : S.Val i) : (st.set i v).get j = st.get j := by
  simp [Store.get, Store.set, hne]
@[expose] def Schema.toSetLens {ι : Type _} [DecidableEq ι] (S : Schema ι) :
    SetLens ι (Store S) :=
  ⟨S.tags, S.nodup, S.Val, Store.get, Store.set, S.atom,
   Store.get_set_self, fun st _ _ v h => Store.get_set_ne st h v⟩
abbrev Schema.At {ι : Type _} [DecidableEq ι] (S : Schema ι) (st : Store S) :
    Mem 64 → Prop :=
  Ws.At S.toSetLens.toStateLens st
end Ws

/-! ## 2. Pure Kernel Theorems (`<= std3`) -/

namespace CtxBox
theorem intro {P : Prop} (h : P) : CtxBox P := h
theorem elim {P : Prop} (h : CtxBox P) : P := h
theorem pair {P Q : Prop} (hp : CtxBox P) (hq : CtxBox Q) : CtxBox (P ∧ Q) := ⟨hp, hq⟩
theorem fst {P Q : Prop} (h : CtxBox (P ∧ Q)) : CtxBox P := h.1
theorem snd {P Q : Prop} (h : CtxBox (P ∧ Q)) : CtxBox Q := h.2
theorem mp {P Q : Prop} (f : P → Q) (h : CtxBox P) : CtxBox Q := f h
end CtxBox
namespace Ws
private theorem sepL_append : ∀ (xs ys : List (Mem 64 → Prop)),
    sepL (xs ++ ys) = (sepL xs ⋆ sepL ys)
  | [], _ => by dsimp only [List.nil_append, sepL]; exact (emp_sep _).symm
  | _ :: xs, ys => by dsimp only [List.cons_append, sepL]; rw [sepL_append xs ys, sep_assoc]
private theorem sepL_perm {xs ys : List (Mem 64 → Prop)} (hp : xs.Perm ys) : sepL xs = sepL ys := by
  induction hp with
  | nil => rfl | cons _ _ ih => dsimp only [sepL]; rw [ih]
  | swap x y _ => dsimp only [sepL]; rw [← sep_assoc, sep_comm y x, sep_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
private theorem list_perm_filter_partition {α : Type _} (p : α → Bool) :
    ∀ (xs : List α), xs.Perm (xs.filter p ++ xs.filter (fun x => !p x))
  | [] => by simp
  | x :: xs => by
    have ih := list_perm_filter_partition p xs
    by_cases hx : p x = true
    · simp only [List.filter_cons, hx, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.cons_append]; exact .cons x ih
    · simp only [List.filter_cons, Bool.eq_false_iff.mpr hx, Bool.false_eq_true, ↓reduceIte,
        Bool.not_false]; exact (List.Perm.cons x ih).trans List.perm_middle.symm
private theorem list_perm_of_nodup_mem_iff {α : Type _} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → ys.Nodup → (∀ a, a ∈ xs ↔ a ∈ ys) → xs.Perm ys
  | [], [], _, _, _ => .nil | [], y :: _, _, _, h => nomatch ((h y).mpr List.mem_cons_self)
  | x :: xs, ys, hndx, hndy, h => by
    have hx := (h x).mp List.mem_cons_self; have hnin := (List.nodup_cons.mp hndx).1
    have hiff : ∀ a, a ∈ xs ↔ a ∈ ys.erase x := fun a => by
      rw [hndy.mem_erase_iff]
      exact ⟨fun ha => ⟨fun e => hnin (e ▸ ha), (h a).mp (List.mem_cons_of_mem x ha)⟩,
        fun ⟨hne, hay⟩ => (List.mem_cons.mp ((h a).mpr hay)).resolve_left hne⟩
    exact (List.Perm.cons x (list_perm_of_nodup_mem_iff (List.nodup_cons.mp hndx).2
      (hndy.erase x) hiff)).trans (List.perm_cons_erase hx).symm
@[simp] theorem sepL_nil : sepL [] = emp := rfl
@[simp] theorem sepL_cons (p : Mem 64 → Prop) (ps : List _) : sepL (p :: ps) = (p ⋆ sepL ps) := rfl
@[simp] theorem Sub_nil {ι σ : Type _} (L : StateLens ι σ) (s : σ) : Sub L s [] = emp := rfl
@[simp] theorem Sub_cons {ι σ : Type _} (L : StateLens ι σ) (s : σ) (i : ι) (sub : List ι) :
    Sub L s (i :: sub) = (L.atom i s ⋆ Sub L s sub) := rfl
theorem At_congr {ι σ : Type _} (L : StateLens ι σ) {s s' : σ}
    (h : ∀ k ∈ L.tags, L.atom k s' = L.atom k s) : At L s' = At L s :=
  congrArg sepL (List.map_congr_left h)
theorem Sub_congr {ι σ : Type _} (L : StateLens ι σ) {sub : List ι} {s s' : σ}
    (h : ∀ k ∈ sub, L.atom k s' = L.atom k s) : Sub L s' sub = Sub L s sub :=
  congrArg sepL (List.map_congr_left h)
section BaseLaws
variable {ι σ : Type _} [DecidableEq ι] {Γ : Env} {rs : List Ty}
  {e : Expr LeanQbe.T.Val Cont rs} {X : XPost} {m m' : Mem 64} {R : Mem 64 → Prop}
theorem AgreeOutside.refl (L : StateLens ι σ) (sub : List ι) (s : σ) :
    AgreeOutside L sub s s := fun _ _ _ => rfl
theorem AgreeOutside.symm {L : StateLens ι σ} {sub : List ι} {s s' : σ}
    (h : AgreeOutside L sub s s') : AgreeOutside L sub s' s := fun k hk hnin => (h k hk hnin).symm
theorem AgreeOutside.trans {L : StateLens ι σ} {sub : List ι} {s₁ s₂ s₃ : σ}
    (h12 : AgreeOutside L sub s₁ s₂) (h23 : AgreeOutside L sub s₂ s₃) :
    AgreeOutside L sub s₁ s₃ := fun k hk hnin => (h23 k hk hnin).trans (h12 k hk hnin)
theorem AgreeOutside.mono {L : StateLens ι σ} {sub₁ sub₂ : List ι} {s s' : σ}
    (hsub : sub₁ ⊆ sub₂) (h : AgreeOutside L sub₁ s s') : AgreeOutside L sub₂ s s' :=
  fun k hk hnin => h k hk fun hm => hnin (hsub hm)
theorem AgreeOutside.trans_append {L : StateLens ι σ} {sub₁ sub₂ : List ι} {s₁ s₂ s₃ : σ}
    (h12 : AgreeOutside L sub₁ s₁ s₂) (h23 : AgreeOutside L sub₂ s₂ s₃) :
    AgreeOutside L (sub₁ ++ sub₂) s₁ s₃ :=
  AgreeOutside.trans
    (AgreeOutside.mono (List.subset_append_left sub₁ sub₂) h12)
    (AgreeOutside.mono (List.subset_append_right sub₁ sub₂) h23)
theorem AgreeOutside.congr_atom {L : StateLens ι σ} {sub : List ι} {s s' : σ}
    (h : AgreeOutside L sub s s') {k : ι} (hk : k ∈ L.tags) (hnin : k ∉ sub) :
    L.atom k s' = L.atom k s :=
  h k hk hnin
theorem Sub_congr_of_agreeOutside (L : StateLens ι σ) {sub₁ sub₂ : List ι} {s s' : σ}
    (hsub : sub₁ ⊆ L.tags) (hdisj : ∀ k ∈ sub₁, k ∉ sub₂) (ha : AgreeOutside L sub₂ s s') :
    Sub L s' sub₁ = Sub L s sub₁ :=
  Sub_congr L fun k hk => ha k (hsub hk) (hdisj k hk)
theorem At_congr_of_agreeOutside (L : StateLens ι σ) {sub : List ι} {s s' : σ}
    (ha : AgreeOutside L sub s s') (hsub : ∀ k ∈ sub, L.atom k s' = L.atom k s) :
    At L s' = At L s :=
  At_congr L fun k hk => if hm : k ∈ sub then hsub k hm else ha k hk hm
theorem rest_congr (L : StateLens ι σ) {hidden : List ι} {s s' : σ}
    (h : AgreeOutside L hidden s s') : Rest L s hidden = Rest L s' hidden := by
  refine congrArg sepL (List.map_congr_left fun k hk => ?_)
  simp only [List.mem_filter, decide_eq_true_eq] at hk; exact (h k hk.1 hk.2).symm
theorem rest_congr_of_subset (L : StateLens ι σ) {sub hidden : List ι} {s s' : σ}
    (hsub : sub ⊆ hidden) (h : AgreeOutside L sub s s') : Rest L s hidden = Rest L s' hidden :=
  rest_congr L (AgreeOutside.mono hsub h)
theorem focusSub (L : StateLens ι σ) (s : σ) (sub : List ι)
    (hsub : sub ⊆ L.tags) (hnd : sub.Nodup) : At L s = (Sub L s sub ⋆ Rest L s sub) := by
  have hfilt : (L.tags.filter (fun a => decide (a ∈ sub))).Perm sub := by
    refine list_perm_of_nodup_mem_iff (L.nodup.filter _) hnd fun a => ?_
    simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨(·.2), fun ha => ⟨hsub ha, ha⟩⟩
  have hnot : L.tags.filter (fun x => !decide (x ∈ sub)) = L.tags.filter (· ∉ sub) := by simp
  have hperm := hnot ▸ (list_perm_filter_partition (fun a => decide (a ∈ sub)) L.tags).trans
    (List.Perm.append hfilt (List.Perm.refl _))
  unfold At Sub Rest; rw [sepL_perm (hperm.map (L.atom · s)), List.map_append, sepL_append]
theorem unfocusSub (L : StateLens ι σ) {s s' : σ} (sub : List ι) (hsub : sub ⊆ L.tags)
    (hnd : sub.Nodup) (ha : AgreeOutside L sub s s') : (Sub L s' sub ⋆ Rest L s sub) = At L s' := by
  rw [rest_congr L ha, ← focusSub L s' sub hsub hnd]
private theorem sepL_sep_eq_sepRight :
    ∀ (ps : List (Mem 64 → Prop)) (tail : Mem 64 → Prop), (sepL ps ⋆ tail) = sepRight ps tail
  | [], tail => emp_sep tail
  | p :: ps, tail => by dsimp only [sepL, sepRight]; rw [sep_assoc, sepL_sep_eq_sepRight ps tail]
theorem focusSubRight (L : StateLens ι σ) (s : σ) (sub : List ι)
    (hsub : sub ⊆ L.tags) (hnd : sub.Nodup) :
    At L s = sepRight (sub.map (L.atom · s)) (Rest L s sub) :=
  (focusSub L s sub hsub hnd).trans (sepL_sep_eq_sepRight _ _)
theorem unfocusSubRight (L : StateLens ι σ) {s s' : σ} (sub : List ι)
    (hsub : sub ⊆ L.tags) (hnd : sub.Nodup) (ha : AgreeOutside L sub s s') :
    sepRight (sub.map (L.atom · s')) (Rest L s sub) = At L s' :=
  (sepL_sep_eq_sepRight _ _).symm.trans (unfocusSub L sub hsub hnd ha)
theorem subset_nil {α : Type _} (l : List α) : ([] : List α) ⊆ l := List.nil_subset l
theorem subset_cons {α : Type _} {x : α} {xs l : List α} (hx : x ∈ l) (hxs : xs ⊆ l) :
    (x :: xs) ⊆ l := List.cons_subset.mpr ⟨hx, hxs⟩
theorem not_mem_nil {α : Type _} (x : α) : x ∉ ([] : List α) := List.not_mem_nil
theorem not_mem_cons {α : Type _} {x y : α} {ys : List α} (hxy : x ≠ y) (hxs : x ∉ ys) :
    x ∉ (y :: ys) := List.not_mem_cons_of_ne_of_not_mem hxy hxs
theorem nodup_nil {α : Type _} : ([] : List α).Nodup := by simp
theorem nodup_cons_of {α : Type _} {x : α} {xs : List α} (hx : x ∉ xs) (hnd : xs.Nodup) :
    (x :: xs).Nodup := List.nodup_cons.mpr ⟨hx, hnd⟩
theorem focus1 (L : StateLens ι σ) (s : σ) {i : ι} (hi : i ∈ L.tags) :
    At L s = (L.atom i s ⋆ Rest L s [i]) := by
  simpa only [Sub_cons, Sub_nil, sep_emp] using focusSub L s [i] (by simp [hi]) (by simp)
theorem focus2 (L : StateLens ι σ) (s : σ) {i j : ι} (hi : i ∈ L.tags) (hj : j ∈ L.tags)
    (hij : i ≠ j) : At L s = (L.atom i s ⋆ (L.atom j s ⋆ Rest L s [i, j])) := by
  simpa only [Sub_cons, Sub_nil, sep_emp, emp_sep, sep_assoc] using
    focusSub L s [i, j] (by simp [hi, hj]) (by simp [hij])
theorem focus3 (L : StateLens ι σ) (s : σ) {i j k : ι} (hi : i ∈ L.tags) (hj : j ∈ L.tags)
    (hk : k ∈ L.tags) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    At L s = (L.atom i s ⋆ (L.atom j s ⋆ (L.atom k s ⋆ Rest L s [i, j, k]))) := by
  simpa only [Sub_cons, Sub_nil, sep_emp, emp_sep, sep_assoc] using
    focusSub L s [i, j, k] (by simp [hi, hj, hk]) (by simp [hij, hik, hjk])
theorem unfocus1 (L : StateLens ι σ) {s s' : σ} {i : ι} (hi : i ∈ L.tags)
    (ha : AgreeOutside L [i] s s') : (L.atom i s' ⋆ Rest L s [i]) = At L s' := by
  rw [rest_congr L ha, ← focus1 L s' hi]
theorem unfocus2 (L : StateLens ι σ) {s s' : σ} {i j : ι} (hi : i ∈ L.tags) (hj : j ∈ L.tags)
    (hij : i ≠ j) (ha : AgreeOutside L [i, j] s s') :
    (L.atom i s' ⋆ (L.atom j s' ⋆ Rest L s [i, j])) = At L s' := by
  rw [rest_congr L ha, ← focus2 L s' hi hj hij]
theorem unfocus3 (L : StateLens ι σ) {s s' : σ} {i j k : ι} (hi : i ∈ L.tags) (hj : j ∈ L.tags)
    (hk : k ∈ L.tags) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ha : AgreeOutside L [i, j, k] s s') :
    (L.atom i s' ⋆ (L.atom j s' ⋆ (L.atom k s' ⋆ Rest L s [i, j, k]))) = At L s' := by
  rw [rest_congr L ha, ← focus3 L s' hi hj hk hij hik hjk]
theorem focusRest1 (L : StateLens ι σ) (s : σ) (hidden : List ι) {j : ι}
    (hj : j ∈ L.tags) (hnin : j ∉ hidden) :
    Rest L s hidden = (L.atom j s ⋆ Rest L s (j :: hidden)) := by
  let rem := L.tags.filter (· ∉ hidden)
  have hfilt : (rem.filter (fun x => decide (x = j))).Perm [j] := by
    refine list_perm_of_nodup_mem_iff ((L.nodup.filter _).filter _) (by simp) fun x => ?_
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_singleton]
    exact ⟨(·.2), fun hx => by subst hx; exact ⟨List.mem_filter.mpr ⟨hj, by simp [hnin]⟩, rfl⟩⟩
  have htail : rem.filter (fun x => !decide (x = j)) = L.tags.filter (· ∉ (j :: hidden)) := by
    simp only [rem, List.filter_filter]; congr 1; funext x; by_cases hxj : x = j <;> simp [hxj]
  have hperm := (list_perm_filter_partition (fun x => decide (x = j)) rem).trans
    (List.Perm.append hfilt (List.Perm.refl _))
  rw [htail, List.singleton_append] at hperm
  unfold Rest; change sepL (rem.map (L.atom · s)) = (L.atom j s ⋆ sepL (_))
  rw [sepL_perm (hperm.map (L.atom · s)), List.map_cons, sepL_cons]
theorem unfocusRest1 (L : StateLens ι σ) {s s' : σ} (hidden : List ι) {j : ι}
    (hj : j ∈ L.tags) (hnin : j ∉ hidden) (ha : AgreeOutside L (j :: hidden) s s') :
    (L.atom j s' ⋆ Rest L s (j :: hidden)) = Rest L s' hidden := by
  rw [rest_congr L ha, ← focusRest1 L s' hidden hj hnin]

section ImplicitWs
variable {L : StateLens ι σ} {s : σ}

theorem focusSub_mem {sub : List ι} (hsub : sub ⊆ L.tags) (hnd : sub.Nodup) (hm : (At L s ⋆ R) m) :
    (Sub L s sub ⋆ (Rest L s sub ⋆ R)) m := by rwa [focusSub L s sub hsub hnd, sep_assoc] at hm
theorem unfocusSub_mem {s' : σ} {sub : List ι} (hsub : sub ⊆ L.tags) (hnd : sub.Nodup)
    (ha : AgreeOutside L sub s s') (hm : (Sub L s' sub ⋆ (Rest L s sub ⋆ R)) m) :
    (At L s' ⋆ R) m := by rwa [← sep_assoc, unfocusSub L sub hsub hnd ha] at hm
theorem focus1_mem {i : ι} (hi : i ∈ L.tags) (hm : (At L s ⋆ R) m) :
    (L.atom i s ⋆ (Rest L s [i] ⋆ R)) m := by rwa [focus1 L s hi, sep_assoc] at hm
theorem unfocus1_mem {s' : σ} {i : ι} (hi : i ∈ L.tags) (ha : AgreeOutside L [i] s s')
    (hm : (L.atom i s' ⋆ (Rest L s [i] ⋆ R)) m) :
    (At L s' ⋆ R) m := by rwa [← sep_assoc, unfocus1 L hi ha] at hm
theorem focus2_mem {i j : ι} (hi : i ∈ L.tags) (hj : j ∈ L.tags) (hij : i ≠ j)
    (hm : (At L s ⋆ R) m) : (L.atom i s ⋆ (L.atom j s ⋆ (Rest L s [i, j] ⋆ R))) m := by
  rwa [focus2 L s hi hj hij, sep_assoc, sep_assoc] at hm
theorem unfocus2_mem {s' : σ} {i j : ι} (hi : i ∈ L.tags) (hj : j ∈ L.tags) (hij : i ≠ j)
    (ha : AgreeOutside L [i, j] s s') (hm : (L.atom i s' ⋆ (L.atom j s' ⋆
      (Rest L s [i, j] ⋆ R))) m) : (At L s' ⋆ R) m := by
  rw [← unfocus2 L hi hj hij ha, sep_assoc, sep_assoc]; exact hm
theorem focus3_mem {i j k : ι} (hi : i ∈ L.tags) (hj : j ∈ L.tags) (hk : k ∈ L.tags)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hm : (At L s ⋆ R) m) :
    (L.atom i s ⋆ (L.atom j s ⋆ (L.atom k s ⋆ (Rest L s [i, j, k] ⋆ R)))) m := by
  rwa [focus3 L s hi hj hk hij hik hjk, sep_assoc, sep_assoc, sep_assoc] at hm
theorem unfocus3_mem {s' : σ} {i j k : ι} (hi : i ∈ L.tags) (hj : j ∈ L.tags) (hk : k ∈ L.tags)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (ha : AgreeOutside L [i, j, k] s s')
    (hm : (L.atom i s' ⋆ (L.atom j s' ⋆ (L.atom k s' ⋆ (Rest L s [i, j, k] ⋆ R)))) m) :
    (At L s' ⋆ R) m := by
  rw [← unfocus3 L hi hj hk hij hik hjk ha, sep_assoc, sep_assoc, sep_assoc]; exact hm
theorem focusRest1_mem {hidden : List ι} {j : ι} (hj : j ∈ L.tags) (hnin : j ∉ hidden)
    (hm : (Rest L s hidden ⋆ R) m) : (L.atom j s ⋆ (Rest L s (j :: hidden) ⋆ R)) m := by
  rwa [focusRest1 L s hidden hj hnin, sep_assoc] at hm
theorem unfocusRest1_mem {s' : σ} {hidden : List ι} {j : ι} (hj : j ∈ L.tags) (hnin : j ∉ hidden)
    (ha : AgreeOutside L (j :: hidden) s s') (hm : (L.atom j s' ⋆ (Rest L s (j :: hidden) ⋆ R)) m) :
    (Rest L s' hidden ⋆ R) m := by rwa [← sep_assoc, unfocusRest1 L hidden hj hnin ha] at hm
theorem withSlice1 {i : ι} (hi : i ∈ L.tags) {P : σ → Prop} (hm : (At L s ⋆ R) m)
    (hop : ∀ F, (L.atom i s ⋆ F) m → ∃ s', AgreeOutside L [i] s s' ∧ P s' ∧ (L.atom i s' ⋆ F) m') :
    ∃ s', P s' ∧ (At L s' ⋆ R) m' :=
  let ⟨s', ha, hp, hm'⟩ := hop _ (focus1_mem hi hm); ⟨s', hp, unfocus1_mem hi ha hm'⟩
theorem withSlice2 {i j : ι} (hi : i ∈ L.tags) (hj : j ∈ L.tags) (hij : i ≠ j) {P : σ → Prop}
    (hm : (At L s ⋆ R) m) (hop : ∀ F, (L.atom i s ⋆ (L.atom j s ⋆ F)) m →
      ∃ s', AgreeOutside L [i, j] s s' ∧ P s' ∧ (L.atom i s' ⋆ (L.atom j s' ⋆ F)) m') :
    ∃ s', P s' ∧ (At L s' ⋆ R) m' :=
  let ⟨s', ha, hp, hm'⟩ := hop _ (focus2_mem hi hj hij hm); ⟨s', hp, unfocus2_mem hi hj hij ha hm'⟩
theorem withSlice3 {i j k : ι} (hi : i ∈ L.tags) (hj : j ∈ L.tags) (hk : k ∈ L.tags)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {P : σ → Prop} (hm : (At L s ⋆ R) m)
    (hop : ∀ F, (L.atom i s ⋆ (L.atom j s ⋆ (L.atom k s ⋆ F))) m → ∃ s', AgreeOutside L [i, j, k]
      s s' ∧ P s' ∧ (L.atom i s' ⋆ (L.atom j s' ⋆ (L.atom k s' ⋆ F))) m') :
    ∃ s', P s' ∧ (At L s' ⋆ R) m' :=
  let ⟨s', ha, hp, hm'⟩ := hop _ (focus3_mem hi hj hk hij hik hjk hm)
  ⟨s', hp, unfocus3_mem hi hj hk hij hik hjk ha hm'⟩
theorem updateSlice1 {i : ι} (hi : i ∈ L.tags) {Pure : Tup LeanQbe.T.Val rs → σ → Prop}
    (hm : (At L s ⋆ R) m) (hwp : ∀ F, (L.atom i s ⋆ F) m → wp Γ (fun r m' =>
      ∃ s', AgreeOutside L [i] s s' ∧ Pure r s' ∧ (L.atom i s' ⋆ F) m') X e m) :
    wp Γ (fun r m' => ∃ s', Pure r s' ∧ (At L s' ⋆ R) m') X e m :=
  wp_mono (fun _ _ ⟨s', a, p, h⟩ => ⟨s', p, unfocus1_mem hi a h⟩) (fun _ _ _ _ x => x)
    e m (hwp _ (focus1_mem hi hm))
theorem updateSlice2 {i j : ι} (hi : i ∈ L.tags) (hj : j ∈ L.tags) (hij : i ≠ j)
    {Pure : Tup LeanQbe.T.Val rs → σ → Prop} (hm : (At L s ⋆ R) m) (hwp : ∀ F,
      (L.atom i s ⋆ (L.atom j s ⋆ F)) m → wp Γ (fun r m' => ∃ s', AgreeOutside L [i, j] s s' ∧
        Pure r s' ∧ (L.atom i s' ⋆ (L.atom j s' ⋆ F)) m') X e m) :
    wp Γ (fun r m' => ∃ s', Pure r s' ∧ (At L s' ⋆ R) m') X e m :=
  wp_mono (fun _ _ ⟨s', a, p, h⟩ => ⟨s', p, unfocus2_mem hi hj hij a h⟩) (fun _ _ _ _ x => x)
    e m (hwp _ (focus2_mem hi hj hij hm))
theorem updateSlice3 {i j k : ι} (hi : i ∈ L.tags) (hj : j ∈ L.tags) (hk : k ∈ L.tags)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {Pure : Tup LeanQbe.T.Val rs → σ → Prop}
    (hm : (At L s ⋆ R) m) (hwp : ∀ F, (L.atom i s ⋆ (L.atom j s ⋆ (L.atom k s ⋆ F))) m →
      wp Γ (fun r m' => ∃ s', AgreeOutside L [i, j, k] s s' ∧ Pure r s' ∧
        (L.atom i s' ⋆ (L.atom j s' ⋆ (L.atom k s' ⋆ F))) m') X e m) :
    wp Γ (fun r m' => ∃ s', Pure r s' ∧ (At L s' ⋆ R) m') X e m :=
  wp_mono (fun _ _ ⟨s', a, p, h⟩ => ⟨s', p, unfocus3_mem hi hj hk hij hik hjk a h⟩)
    (fun _ _ _ _ x => x) e m (hwp _ (focus3_mem hi hj hk hij hik hjk hm))
theorem updateSlice1_wpRo {ro : RoState} {i : ι} (hi : i ∈ L.tags)
    {Pure : Tup LeanQbe.T.Val rs → σ → Prop} (hm : (At L s ⋆ R) m)
    (hwp : ∀ F, (L.atom i s ⋆ F) m → wpRo ro Γ (fun r m' =>
      ∃ s', AgreeOutside L [i] s s' ∧ Pure r s' ∧ (L.atom i s' ⋆ F) m') X e m) :
    wpRo ro Γ (fun r m' => ∃ s', Pure r s' ∧ (At L s' ⋆ R) m') X e m :=
  wpRo_mono (fun _ _ ⟨s', a, p, h⟩ => ⟨s', p, unfocus1_mem hi a h⟩) (fun _ _ _ _ x => x)
    e m (hwp _ (focus1_mem hi hm))
theorem updateSlice2_wpRo {ro : RoState} {i j : ι} (hi : i ∈ L.tags) (hj : j ∈ L.tags)
    (hij : i ≠ j) {Pure : Tup LeanQbe.T.Val rs → σ → Prop} (hm : (At L s ⋆ R) m)
    (hwp : ∀ F, (L.atom i s ⋆ (L.atom j s ⋆ F)) m → wpRo ro Γ (fun r m' =>
      ∃ s', AgreeOutside L [i, j] s s' ∧ Pure r s' ∧
        (L.atom i s' ⋆ (L.atom j s' ⋆ F)) m') X e m) :
    wpRo ro Γ (fun r m' => ∃ s', Pure r s' ∧ (At L s' ⋆ R) m') X e m :=
  wpRo_mono (fun _ _ ⟨s', a, p, h⟩ => ⟨s', p, unfocus2_mem hi hj hij a h⟩)
    (fun _ _ _ _ x => x) e m (hwp _ (focus2_mem hi hj hij hm))
end ImplicitWs

end BaseLaws
end Ws
/-! ### 2.3 `O(1)` `SetLens` & `Ws.Store` Frame Laws -/
namespace SetLens
open Ws
private theorem pred_eq_atom {ι σ : Type _} (L : SetLens ι σ) {s : σ} {i : ι} {v : L.Val i}
    (h : v = L.get s i) : L.pred i v = L.toStateLens.atom i s := congrArg (L.pred i) h
theorem At_set_get {ι σ : Type _} (L : SetLens ι σ) (s : σ) (i : ι) :
    Ws.At L.toStateLens (L.set s i (L.get s i)) = Ws.At L.toStateLens s := by
  refine Ws.At_congr _ fun k _ => ?_
  by_cases hki : k = i
  · subst hki; exact congrArg (L.pred k) (L.get_set_self _ _ _)
  · exact congrArg (L.pred k) (L.get_set_ne _ _ _ _ hki)
theorem At_congr_get {ι σ : Type _} (L : SetLens ι σ) {s s' : σ}
    (h : ∀ k ∈ L.tags, L.get s' k = L.get s k) :
    Ws.At L.toStateLens s' = Ws.At L.toStateLens s :=
  Ws.At_congr _ fun k hk => congrArg (L.pred k) (h k hk)
theorem Sub_congr_get {ι σ : Type _} (L : SetLens ι σ) {sub : List ι} {s s' : σ}
    (h : ∀ k ∈ sub, L.get s' k = L.get s k) :
    Ws.Sub L.toStateLens s' sub = Ws.Sub L.toStateLens s sub :=
  Ws.Sub_congr _ fun k hk => congrArg (L.pred k) (h k hk)
theorem get_set_of_not_mem {ι σ : Type _} (L : SetLens ι σ) (s : σ) {sub : List ι} {t : ι}
    (ht : t ∉ sub) (v : L.Val t) :
    ∀ k ∈ sub, L.get (L.set s t v) k = L.get s k :=
  fun k hk => L.get_set_ne s t k v fun heq => ht (heq ▸ hk)
section SetLaws
variable {ι σ : Type _} [DecidableEq ι] {Γ : Env} {rs : List Ty}
  {e : Expr LeanQbe.T.Val Cont rs} {X : XPost} {m m' : Mem 64} {R : Mem 64 → Prop}

theorem agreeOutside_set_of_mem (L : SetLens ι σ) {sub : List ι} {s s' : σ} {t : ι}
    (ht : t ∈ sub) (v : L.Val t) (h : AgreeOutside L.toStateLens sub s s') :
    AgreeOutside L.toStateLens sub s (L.set s' t v) := fun k hk hnin =>
  (pred_eq_atom L (L.get_set_ne s' t k v fun heq => hnin (heq ▸ ht))).trans (h k hk hnin)
theorem agreeOutside_of_get_eq (L : SetLens ι σ) {sub : List ι} {s s' : σ}
    (h : ∀ k ∈ L.tags, k ∉ sub → L.get s' k = L.get s k) :
    AgreeOutside L.toStateLens sub s s' :=
  fun k hk hnin => congrArg (L.pred k) (h k hk hnin)
theorem Rest_congr_get (L : SetLens ι σ) {hidden : List ι} {s s' : σ}
    (h : ∀ k ∈ L.tags, k ∉ hidden → L.get s' k = L.get s k) :
    Ws.Rest L.toStateLens s hidden = Ws.Rest L.toStateLens s' hidden :=
  Ws.rest_congr _ (agreeOutside_of_get_eq L h)
theorem agreeOutside_set1 (L : SetLens ι σ) (s : σ) (i : ι) (v : L.Val i) :
    AgreeOutside L.toStateLens [i] s (L.set s i v) :=
  agreeOutside_set_of_mem L (List.mem_singleton_self i) v (AgreeOutside.refl _ [i] s)
theorem agreeOutside_set2 (L : SetLens ι σ) (s : σ) (i j : ι) (vi : L.Val i) (vj : L.Val j) :
    AgreeOutside L.toStateLens [i, j] s (L.set (L.set s i vi) j vj) :=
  agreeOutside_set_of_mem L (by simp) vj (agreeOutside_set_of_mem L (by simp) vi
    (AgreeOutside.refl _ [i, j] s))
theorem agreeOutside_set3 (L : SetLens ι σ) (s : σ) (i j k : ι)
    (vi : L.Val i) (vj : L.Val j) (vk : L.Val k) :
    AgreeOutside L.toStateLens [i, j, k] s (L.set (L.set (L.set s i vi) j vj) k vk) :=
  agreeOutside_set_of_mem L (by simp) vk (agreeOutside_set_of_mem L (by simp) vj
    (agreeOutside_set_of_mem L (by simp) vi (AgreeOutside.refl _ [i, j, k] s)))
theorem agreeOutside_set_cons (L : SetLens ι σ) (s : σ) (hidden : List ι) (j : ι)
    (v : L.Val j) : AgreeOutside L.toStateLens (j :: hidden) s (L.set s j v) :=
  agreeOutside_set_of_mem L List.mem_cons_self v (AgreeOutside.refl _ _ s)
theorem unfocusRest1_set (L : SetLens ι σ) (s : σ) (hidden : List ι) {j : ι}
    (hj : j ∈ L.tags) (hnin : j ∉ hidden) (v : L.Val j) :
    (L.pred j v ⋆ Ws.Rest L.toStateLens s (j :: hidden)) =
      Ws.Rest L.toStateLens (L.set s j v) hidden := by
  rw [pred_eq_atom L (L.get_set_self s j v).symm]
  exact Ws.unfocusRest1 L.toStateLens hidden hj hnin (agreeOutside_set_cons L s hidden j v)
theorem focus1 (L : SetLens ι σ) (s : σ) {i : ι} (hi : i ∈ L.tags) :
    Ws.At L.toStateLens s = (L.pred i (L.get s i) ⋆ Ws.Rest L.toStateLens s [i]) :=
  Ws.focus1 L.toStateLens s hi
theorem focus2 (L : SetLens ι σ) (s : σ) {i j : ι} (hi : i ∈ L.tags) (hj : j ∈ L.tags)
    (hij : i ≠ j) : Ws.At L.toStateLens s =
      (L.pred i (L.get s i) ⋆ (L.pred j (L.get s j) ⋆ Ws.Rest L.toStateLens s [i, j])) :=
  Ws.focus2 L.toStateLens s hi hj hij
theorem focus3 (L : SetLens ι σ) (s : σ) {i j k : ι} (hi : i ∈ L.tags) (hj : j ∈ L.tags)
    (hk : k ∈ L.tags) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Ws.At L.toStateLens s = (L.pred i (L.get s i) ⋆ (L.pred j (L.get s j) ⋆
      (L.pred k (L.get s k) ⋆ Ws.Rest L.toStateLens s [i, j, k]))) :=
  Ws.focus3 L.toStateLens s hi hj hk hij hik hjk
theorem focusSubRight (L : SetLens ι σ) (s : σ) (sub : List ι)
    (hsub : sub ⊆ L.tags) (hnd : sub.Nodup) :
    Ws.At L.toStateLens s =
      Ws.sepRight (sub.map (fun i => L.pred i (L.get s i))) (Ws.Rest L.toStateLens s sub) :=
  Ws.focusSubRight L.toStateLens s sub hsub hnd
theorem unfocus1_same (L : SetLens ι σ) (s : σ) {i : ι} (hi : i ∈ L.tags) :
    (L.pred i (L.get s i) ⋆ Ws.Rest L.toStateLens s [i]) = Ws.At L.toStateLens s :=
  (focus1 L s hi).symm
theorem unfocus1_set (L : SetLens ι σ) (s : σ) {i : ι} (hi : i ∈ L.tags) (v : L.Val i) :
    (L.pred i v ⋆ Ws.Rest L.toStateLens s [i]) = Ws.At L.toStateLens (L.set s i v) := by
  rw [pred_eq_atom L (L.get_set_self s i v).symm]
  exact Ws.unfocus1 L.toStateLens hi (agreeOutside_set1 L s i v)
theorem unfocus2_same (L : SetLens ι σ) (s : σ) {i j : ι} (hi : i ∈ L.tags) (hj : j ∈ L.tags)
    (hij : i ≠ j) :
    (L.pred i (L.get s i) ⋆ (L.pred j (L.get s j) ⋆ Ws.Rest L.toStateLens s [i, j])) =
      Ws.At L.toStateLens s :=
  (focus2 L s hi hj hij).symm
theorem unfocus2_set (L : SetLens ι σ) (s : σ) {i j : ι} (hi : i ∈ L.tags) (hj : j ∈ L.tags)
    (hij : i ≠ j) (vi : L.Val i) (vj : L.Val j) :
    (L.pred i vi ⋆ (L.pred j vj ⋆ Ws.Rest L.toStateLens s [i, j])) =
      Ws.At L.toStateLens (L.set (L.set s i vi) j vj) := by
  rw [pred_eq_atom L (s := L.set (L.set s i vi) j vj)
      (by rw [L.get_set_ne _ j i vj hij, L.get_set_self]),
    pred_eq_atom L (L.get_set_self (L.set s i vi) j vj).symm]
  exact Ws.unfocus2 L.toStateLens hi hj hij (agreeOutside_set2 L s i j vi vj)
theorem unfocus2_set_left (L : SetLens ι σ) (s : σ) {i j : ι} (hi : i ∈ L.tags) (hj : j ∈ L.tags)
    (hij : i ≠ j) (vi : L.Val i) :
    (L.pred i vi ⋆ (L.pred j (L.get s j) ⋆ Ws.Rest L.toStateLens s [i, j])) =
      Ws.At L.toStateLens (L.set s i vi) := by
  rw [pred_eq_atom L (L.get_set_self s i vi).symm,
    pred_eq_atom L (L.get_set_ne s i j vi hij.symm).symm]
  exact Ws.unfocus2 _ hi hj hij (AgreeOutside.mono (by simp) (agreeOutside_set1 L s i vi))
theorem unfocus2_set_right (L : SetLens ι σ) (s : σ) {i j : ι} (hi : i ∈ L.tags) (hj : j ∈ L.tags)
    (hij : i ≠ j) (vj : L.Val j) : (L.pred i (L.get s i) ⋆ (L.pred j vj ⋆
      Ws.Rest L.toStateLens s [i, j])) = Ws.At L.toStateLens (L.set s j vj) := by
  rw [pred_eq_atom L (L.get_set_ne s j i vj hij).symm, pred_eq_atom L (L.get_set_self s j vj).symm]
  exact Ws.unfocus2 _ hi hj hij (AgreeOutside.mono (by simp) (agreeOutside_set1 L s j vj))
theorem unfocus3_same (L : SetLens ι σ) (s : σ) {i j k : ι} (hi : i ∈ L.tags) (hj : j ∈ L.tags)
    (hk : k ∈ L.tags) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (L.pred i (L.get s i) ⋆ (L.pred j (L.get s j) ⋆ (L.pred k (L.get s k) ⋆
      Ws.Rest L.toStateLens s [i, j, k]))) = Ws.At L.toStateLens s :=
  (focus3 L s hi hj hk hij hik hjk).symm
theorem unfocus3_set (L : SetLens ι σ) (s : σ) {i j k : ι} (hi : i ∈ L.tags) (hj : j ∈ L.tags)
    (hk : k ∈ L.tags) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (vi : L.Val i) (vj : L.Val j) (vk : L.Val k) :
    (L.pred i vi ⋆ (L.pred j vj ⋆ (L.pred k vk ⋆ Ws.Rest L.toStateLens s [i, j, k]))) =
      Ws.At L.toStateLens (L.set (L.set (L.set s i vi) j vj) k vk) := by
  rw [pred_eq_atom L (s := L.set (L.set (L.set s i vi) j vj) k vk)
      (by rw [L.get_set_ne _ k i vk hik, L.get_set_ne _ j i vj hij, L.get_set_self]),
    pred_eq_atom L (s := L.set (L.set (L.set s i vi) j vj) k vk)
      (by rw [L.get_set_ne _ k j vk hjk, L.get_set_self]),
    pred_eq_atom L (L.get_set_self (L.set (L.set s i vi) j vj) k vk).symm]
  exact Ws.unfocus3 L.toStateLens hi hj hk hij hik hjk (agreeOutside_set3 L s i j k vi vj vk)
theorem unfocus3_set_last (L : SetLens ι σ) (s : σ) {i j k : ι} (hi : i ∈ L.tags) (hj : j ∈ L.tags)
    (hk : k ∈ L.tags) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (vk : L.Val k) :
    (L.pred i (L.get s i) ⋆ (L.pred j (L.get s j) ⋆ (L.pred k vk ⋆
      Ws.Rest L.toStateLens s [i, j, k]))) = Ws.At L.toStateLens (L.set s k vk) := by
  rw [pred_eq_atom L (L.get_set_ne s k i vk hik).symm,
    pred_eq_atom L (L.get_set_ne s k j vk hjk).symm, pred_eq_atom L (L.get_set_self s k vk).symm]
  exact Ws.unfocus3 _ hi hj hk hij hik hjk
    (AgreeOutside.mono (by simp) (agreeOutside_set1 L s k vk))

section ImplicitSL
variable {L : SetLens ι σ} {s : σ}
theorem unfocus1_set_mem {i : ι} (hi : i ∈ L.tags) (v : L.Val i)
    (hm : (L.pred i v ⋆ (Ws.Rest L.toStateLens s [i] ⋆ R)) m) :
    (Ws.At L.toStateLens (L.set s i v) ⋆ R) m := by rwa [← sep_assoc, unfocus1_set L s hi v] at hm
theorem unfocus2_set_mem {i j : ι} (hi : i ∈ L.tags) (hj : j ∈ L.tags) (hij : i ≠ j)
    (vi : L.Val i) (vj : L.Val j)
    (hm : (L.pred i vi ⋆ (L.pred j vj ⋆ (Ws.Rest L.toStateLens s [i, j] ⋆ R))) m) :
    (Ws.At L.toStateLens (L.set (L.set s i vi) j vj) ⋆ R) m := by
  rw [← unfocus2_set L s hi hj hij vi vj, sep_assoc, sep_assoc]; exact hm
theorem unfocus2_set_right_mem {i j : ι} (hi : i ∈ L.tags) (hj : j ∈ L.tags) (hij : i ≠ j)
    (vj : L.Val j)
    (hm : (L.pred i (L.get s i) ⋆ (L.pred j vj ⋆ (Ws.Rest L.toStateLens s [i, j] ⋆ R))) m) :
    (Ws.At L.toStateLens (L.set s j vj) ⋆ R) m := by
  rw [← unfocus2_set_right L s hi hj hij vj, sep_assoc, sep_assoc]; exact hm
theorem unfocus3_set_mem {i j k : ι} (hi : i ∈ L.tags) (hj : j ∈ L.tags) (hk : k ∈ L.tags)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (vi : L.Val i) (vj : L.Val j) (vk : L.Val k) (hm :
      (L.pred i vi ⋆ (L.pred j vj ⋆ (L.pred k vk ⋆ (Ws.Rest L.toStateLens s [i, j, k] ⋆ R)))) m) :
    (Ws.At L.toStateLens (L.set (L.set (L.set s i vi) j vj) k vk) ⋆ R) m := by
  rw [← unfocus3_set L s hi hj hk hij hik hjk vi vj vk, sep_assoc, sep_assoc, sep_assoc]; exact hm
theorem unfocus3_set_last_mem {i j k : ι} (hi : i ∈ L.tags) (hj : j ∈ L.tags) (hk : k ∈ L.tags)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (vk : L.Val k) (hm : (L.pred i (L.get s i) ⋆
      (L.pred j (L.get s j) ⋆ (L.pred k vk ⋆ (Ws.Rest L.toStateLens s [i, j, k] ⋆ R)))) m) :
    (Ws.At L.toStateLens (L.set s k vk) ⋆ R) m := by
  rw [← unfocus3_set_last L s hi hj hk hij hik hjk vk, sep_assoc, sep_assoc, sep_assoc]; exact hm
theorem withSlice1 {i : ι} (hi : i ∈ L.tags) {P : L.Val i → Prop}
    (hm : (Ws.At L.toStateLens s ⋆ R) m)
    (hop : ∀ F, (L.pred i (L.get s i) ⋆ F) m → ∃ v', P v' ∧ (L.pred i v' ⋆ F) m') :
    ∃ v', P v' ∧ (Ws.At L.toStateLens (L.set s i v') ⋆ R) m' :=
  let ⟨v', hp, hm'⟩ := hop _ (Ws.focus1_mem hi hm); ⟨v', hp, unfocus1_set_mem hi v' hm'⟩
theorem withSlice2 {i j : ι} (hi : i ∈ L.tags) (hj : j ∈ L.tags) (hij : i ≠ j)
    {P : L.Val i → L.Val j → Prop} (hm : (Ws.At L.toStateLens s ⋆ R) m)
    (hop : ∀ F, (L.pred i (L.get s i) ⋆ (L.pred j (L.get s j) ⋆ F)) m →
      ∃ vi' vj', P vi' vj' ∧ (L.pred i vi' ⋆ (L.pred j vj' ⋆ F)) m') :
    ∃ vi' vj', P vi' vj' ∧ (Ws.At L.toStateLens (L.set (L.set s i vi') j vj') ⋆ R) m' :=
  let ⟨vi', vj', hp, hm'⟩ := hop _ (Ws.focus2_mem hi hj hij hm)
  ⟨vi', vj', hp, unfocus2_set_mem hi hj hij vi' vj' hm'⟩
theorem readWriteSlice2 {i j : ι} (hi : i ∈ L.tags) (hj : j ∈ L.tags) (hij : i ≠ j)
    {P : L.Val j → Prop} (hm : (Ws.At L.toStateLens s ⋆ R) m) (hop : ∀ F,
      (L.pred i (L.get s i) ⋆ (L.pred j (L.get s j) ⋆ F)) m →
      ∃ vj', P vj' ∧ (L.pred i (L.get s i) ⋆ (L.pred j vj' ⋆ F)) m') :
    ∃ vj', P vj' ∧ (Ws.At L.toStateLens (L.set s j vj') ⋆ R) m' :=
  let ⟨vj', hp, hm'⟩ := hop _ (Ws.focus2_mem hi hj hij hm)
  ⟨vj', hp, unfocus2_set_right_mem hi hj hij vj' hm'⟩
theorem updateSlice1 {i : ι} (hi : i ∈ L.tags) {Pure : Tup LeanQbe.T.Val rs → L.Val i → Prop}
    (hm : (Ws.At L.toStateLens s ⋆ R) m) (hwp : ∀ F, (L.pred i (L.get s i) ⋆ F) m →
      wp Γ (fun r m' => ∃ v', Pure r v' ∧ (L.pred i v' ⋆ F) m') X e m) :
    wp Γ (fun r m' => ∃ v', Pure r v' ∧ (Ws.At L.toStateLens (L.set s i v') ⋆ R) m') X e m :=
  wp_mono (fun _ _ ⟨v', h, hm'⟩ => ⟨v', h, unfocus1_set_mem hi v' hm'⟩) (fun _ _ _ _ x => x)
    e m (hwp _ (Ws.focus1_mem hi hm))
theorem updateSlice2 {i j : ι} (hi : i ∈ L.tags) (hj : j ∈ L.tags) (hij : i ≠ j)
    {Pure : Tup LeanQbe.T.Val rs → L.Val i → L.Val j → Prop} (hm : (Ws.At L.toStateLens s ⋆ R) m)
    (hwp : ∀ F, (L.pred i (L.get s i) ⋆ (L.pred j (L.get s j) ⋆ F)) m → wp Γ (fun r m' =>
      ∃ a b, Pure r a b ∧ (L.pred i a ⋆ (L.pred j b ⋆ F)) m') X e m) : wp Γ (fun r m' =>
      ∃ a b, Pure r a b ∧ (Ws.At L.toStateLens (L.set (L.set s i a) j b) ⋆ R) m') X e m :=
  wp_mono (fun _ _ ⟨a, b, h, hm'⟩ => ⟨a, b, h, unfocus2_set_mem hi hj hij a b hm'⟩)
    (fun _ _ _ _ x => x) e m (hwp _ (Ws.focus2_mem hi hj hij hm))
theorem readWriteUpdate2 {i j : ι} (hi : i ∈ L.tags) (hj : j ∈ L.tags) (hij : i ≠ j)
    {Pure : Tup LeanQbe.T.Val rs → L.Val j → Prop} (hm : (Ws.At L.toStateLens s ⋆ R) m)
    (hwp : ∀ F, (L.pred i (L.get s i) ⋆ (L.pred j (L.get s j) ⋆ F)) m → wp Γ (fun r m' =>
      ∃ vj', Pure r vj' ∧ (L.pred i (L.get s i) ⋆ (L.pred j vj' ⋆ F)) m') X e m) :
    wp Γ (fun r m' => ∃ vj', Pure r vj' ∧ (Ws.At L.toStateLens (L.set s j vj') ⋆ R) m') X e m :=
  wp_mono (fun _ _ ⟨b, h, hm'⟩ => ⟨b, h, unfocus2_set_right_mem hi hj hij b hm'⟩)
    (fun _ _ _ _ x => x) e m (hwp _ (Ws.focus2_mem hi hj hij hm))
theorem updateSlice3 {i j k : ι} (hi : i ∈ L.tags) (hj : j ∈ L.tags) (hk : k ∈ L.tags)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {Pure : Tup LeanQbe.T.Val rs → L.Val i → L.Val j → L.Val k → Prop}
    (hm : (Ws.At L.toStateLens s ⋆ R) m) (hwp : ∀ F, (L.pred i (L.get s i) ⋆ (L.pred j (L.get s j)
      ⋆ (L.pred k (L.get s k) ⋆ F))) m → wp Γ (fun r m' => ∃ a b c, Pure r a b c ∧
        (L.pred i a ⋆ (L.pred j b ⋆ (L.pred k c ⋆ F))) m') X e m) : wp Γ (fun r m' => ∃ a b c,
      Pure r a b c ∧ (Ws.At L.toStateLens (L.set (L.set (L.set s i a) j b) k c) ⋆ R) m') X e m :=
  wp_mono (fun _ _ ⟨a, b, c, h, hm'⟩ => ⟨a, b, c, h,
      unfocus3_set_mem hi hj hk hij hik hjk a b c hm'⟩)
    (fun _ _ _ _ x => x) e m (hwp _ (Ws.focus3_mem hi hj hk hij hik hjk hm))
theorem read2Write1Update3 {i j k : ι} (hi : i ∈ L.tags) (hj : j ∈ L.tags) (hk : k ∈ L.tags)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {Pure : Tup LeanQbe.T.Val rs → L.Val k → Prop}
    (hm : (Ws.At L.toStateLens s ⋆ R) m) (hwp : ∀ F, (L.pred i (L.get s i) ⋆ (L.pred j (L.get s j)
      ⋆ (L.pred k (L.get s k) ⋆ F))) m → wp Γ (fun r m' => ∃ vk', Pure r vk' ∧
        (L.pred i (L.get s i) ⋆ (L.pred j (L.get s j) ⋆ (L.pred k vk' ⋆ F))) m') X e m) :
    wp Γ (fun r m' => ∃ vk', Pure r vk' ∧ (Ws.At L.toStateLens (L.set s k vk') ⋆ R) m') X e m :=
  wp_mono (fun _ _ ⟨c, h, hm'⟩ => ⟨c, h, unfocus3_set_last_mem hi hj hk hij hik hjk c hm'⟩)
    (fun _ _ _ _ x => x) e m (hwp _ (Ws.focus3_mem hi hj hk hij hik hjk hm))
theorem updateSlice1_wpRo {ro : RoState} {i : ι} (hi : i ∈ L.tags)
    {Pure : Tup LeanQbe.T.Val rs → L.Val i → Prop} (hm : (Ws.At L.toStateLens s ⋆ R) m)
    (hwp : ∀ F, (L.pred i (L.get s i) ⋆ F) m →
      wpRo ro Γ (fun r m' => ∃ v', Pure r v' ∧ (L.pred i v' ⋆ F) m') X e m) :
    wpRo ro Γ (fun r m' => ∃ v', Pure r v' ∧
      (Ws.At L.toStateLens (L.set s i v') ⋆ R) m') X e m :=
  wpRo_mono (fun _ _ ⟨v', h, hm'⟩ => ⟨v', h, unfocus1_set_mem hi v' hm'⟩) (fun _ _ _ _ x => x)
    e m (hwp _ (Ws.focus1_mem hi hm))
theorem updateSlice2_wpRo {ro : RoState} {i j : ι} (hi : i ∈ L.tags) (hj : j ∈ L.tags)
    (hij : i ≠ j) {Pure : Tup LeanQbe.T.Val rs → L.Val i → L.Val j → Prop}
    (hm : (Ws.At L.toStateLens s ⋆ R) m)
    (hwp : ∀ F, (L.pred i (L.get s i) ⋆ (L.pred j (L.get s j) ⋆ F)) m → wpRo ro Γ (fun r m' =>
      ∃ a b, Pure r a b ∧ (L.pred i a ⋆ (L.pred j b ⋆ F)) m') X e m) :
    wpRo ro Γ (fun r m' => ∃ a b, Pure r a b ∧
      (Ws.At L.toStateLens (L.set (L.set s i a) j b) ⋆ R) m') X e m :=
  wpRo_mono (fun _ _ ⟨a, b, h, hm'⟩ => ⟨a, b, h, unfocus2_set_mem hi hj hij a b hm'⟩)
    (fun _ _ _ _ x => x) e m (hwp _ (Ws.focus2_mem hi hj hij hm))
theorem readWriteUpdate2_wpRo {ro : RoState} {i j : ι} (hi : i ∈ L.tags) (hj : j ∈ L.tags)
    (hij : i ≠ j) {Pure : Tup LeanQbe.T.Val rs → L.Val j → Prop}
    (hm : (Ws.At L.toStateLens s ⋆ R) m)
    (hwp : ∀ F, (L.pred i (L.get s i) ⋆ (L.pred j (L.get s j) ⋆ F)) m → wpRo ro Γ (fun r m' =>
      ∃ vj', Pure r vj' ∧ (L.pred i (L.get s i) ⋆ (L.pred j vj' ⋆ F)) m') X e m) :
    wpRo ro Γ (fun r m' => ∃ vj', Pure r vj' ∧
      (Ws.At L.toStateLens (L.set s j vj') ⋆ R) m') X e m :=
  wpRo_mono (fun _ _ ⟨b, h, hm'⟩ => ⟨b, h, unfocus2_set_right_mem hi hj hij b hm'⟩)
    (fun _ _ _ _ x => x) e m (hwp _ (Ws.focus2_mem hi hj hij hm))
end ImplicitSL
end SetLaws
end SetLens

/-! ### 2.4 Call-Boundary Array, Prefix/Suffix, & `Array`-Backed Slice Congruence Hooks -/

section ArraySliceCongr

theorem array_congr_eq {t : Ty} {a a' : BitVec 64} {xs xs' : List (Val t)}
    (ha : a = a') (hxs : xs = xs') : array (t := t) a xs = array (t := t) a' xs' := by
  subst ha; subst hxs; rfl

theorem array64_congr_eq {a a' : BitVec 64} {xs xs' : List (BitVec 64)}
    (ha : a = a') (hxs : xs = xs') : array64 a xs = array64 a' xs' := by
  subst ha; subst hxs; rfl

theorem bytes_congr_eq {a a' : BitVec 64} {bs bs' : List UInt8}
    (ha : a = a') (hbs : bs = bs') : bytes a bs = bytes a' bs' := by
  subst ha; subst hbs; rfl

theorem array_congr_take_drop {t : Ty} (a : BitVec 64) {xs xs' : List (Val t)} (k : Nat)
    (ht : xs.take k = xs'.take k) (hd : xs.drop k = xs'.drop k) :
    array (t := t) a xs = array (t := t) a xs' := by
  rw [← List.take_append_drop k xs, ← List.take_append_drop k xs', ht, hd]

theorem array64_congr_take_drop (a : BitVec 64) {xs xs' : List (BitVec 64)} (k : Nat)
    (ht : xs.take k = xs'.take k) (hd : xs.drop k = xs'.drop k) :
    array64 a xs = array64 a xs' := by
  rw [← List.take_append_drop k xs, ← List.take_append_drop k xs', ht, hd]

theorem bytes_congr_take_drop (a : BitVec 64) {bs bs' : List UInt8} (k : Nat)
    (ht : bs.take k = bs'.take k) (hd : bs.drop k = bs'.drop k) :
    bytes a bs = bytes a bs' := by
  rw [← List.take_append_drop k bs, ← List.take_append_drop k bs', ht, hd]

theorem array_congr_slice {t : Ty} (a : BitVec 64) {xs xs' : List (Val t)} (lo len : Nat)
    (hpre : xs.take lo = xs'.take lo)
    (hmid : (xs.drop lo).take len = (xs'.drop lo).take len)
    (hsuf : xs.drop (lo + len) = xs'.drop (lo + len)) :
    array (t := t) a xs = array (t := t) a xs' := by
  refine array_congr_take_drop a lo hpre ?_
  rw [← List.take_append_drop len (xs.drop lo), ← List.take_append_drop len (xs'.drop lo),
    hmid, List.drop_drop, List.drop_drop, hsuf]

theorem array64_congr_slice (a : BitVec 64) {xs xs' : List (BitVec 64)} (lo len : Nat)
    (hpre : xs.take lo = xs'.take lo)
    (hmid : (xs.drop lo).take len = (xs'.drop lo).take len)
    (hsuf : xs.drop (lo + len) = xs'.drop (lo + len)) :
    array64 a xs = array64 a xs' := by
  refine array64_congr_take_drop a lo hpre ?_
  rw [← List.take_append_drop len (xs.drop lo), ← List.take_append_drop len (xs'.drop lo),
    hmid, List.drop_drop, List.drop_drop, hsuf]

theorem bytes_congr_slice (a : BitVec 64) {bs bs' : List UInt8} (lo len : Nat)
    (hpre : bs.take lo = bs'.take lo)
    (hmid : (bs.drop lo).take len = (bs'.drop lo).take len)
    (hsuf : bs.drop (lo + len) = bs'.drop (lo + len)) :
    bytes a bs = bytes a bs' := by
  refine bytes_congr_take_drop a lo hpre ?_
  rw [← List.take_append_drop len (bs.drop lo), ← List.take_append_drop len (bs'.drop lo),
    hmid, List.drop_drop, List.drop_drop, hsuf]

theorem array_reassemble_slice {t : Ty} {a : BitVec 64} {xs ys : List (Val t)} {lo len : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hlo : lo + len ≤ xs.length) (hy : ys.length = len)
    (hm : (array (t := t) (a + BitVec.ofNat 64 (t.bytes * lo)) ys ⋆
      (array (t := t) a (xs.take lo) ⋆
        (array (t := t) (a + BitVec.ofNat 64 (t.bytes * lo + t.bytes * len))
          (xs.drop (lo + len)) ⋆ R))) m) :
    (array (t := t) a (xs.take lo ++ ys ++ xs.drop (lo + len)) ⋆ R) m := by
  have hlen1 : (xs.take lo).length = lo := List.length_take_of_le (by omega)
  have heq : array (t := t) a (xs.take lo ++ ys ++ xs.drop (lo + len)) =
      (array (t := t) (a + BitVec.ofNat 64 (t.bytes * lo)) ys ⋆
        (array (t := t) a (xs.take lo) ⋆
          array (t := t) (a + BitVec.ofNat 64 (t.bytes * lo + t.bytes * len))
            (xs.drop (lo + len)))) := by
    rw [List.append_assoc, array_append, array_append, hlen1, hy,
      ← sep_assoc, sep_comm (array (t := t) a (xs.take lo)), sep_assoc,
      BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [heq, sep_assoc, sep_assoc]
  exact hm

theorem array64_reassemble_slice {a : BitVec 64} {xs ys : List (BitVec 64)} {lo len : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hlo : lo + len ≤ xs.length) (hy : ys.length = len)
    (hm : (array64 (a + BitVec.ofNat 64 (8 * lo)) ys ⋆
      (array64 a (xs.take lo) ⋆
        (array64 (a + BitVec.ofNat 64 (8 * lo + 8 * len)) (xs.drop (lo + len)) ⋆ R))) m) :
    (array64 a (xs.take lo ++ ys ++ xs.drop (lo + len)) ⋆ R) m := by
  have hlen1 : (xs.take lo).length = lo := List.length_take_of_le (by omega)
  have heq : array64 a (xs.take lo ++ ys ++ xs.drop (lo + len)) =
      (array64 (a + BitVec.ofNat 64 (8 * lo)) ys ⋆
        (array64 a (xs.take lo) ⋆
          array64 (a + BitVec.ofNat 64 (8 * lo + 8 * len)) (xs.drop (lo + len)))) := by
    rw [List.append_assoc, array64_append, array64_append, hlen1, hy,
      ← sep_assoc, sep_comm (array64 a (xs.take lo)), sep_assoc,
      BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [heq, sep_assoc, sep_assoc]
  exact hm

theorem bytes_reassemble_slice {a : BitVec 64} {bs ys : List UInt8} {lo len : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hlo : lo + len ≤ bs.length) (hy : ys.length = len) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes (a + BitVec.ofNat 64 lo) ys ⋆
      (bytes a (bs.take lo) ⋆
        (bytes (a + BitVec.ofNat 64 (lo + len)) (bs.drop (lo + len)) ⋆ R))) m) :
    (bytes a (bs.take lo ++ ys ++ bs.drop (lo + len)) ⋆ R) m := by
  have hlen1 : (bs.take lo).length = lo := List.length_take_of_le (by omega)
  have hlen_tail : (ys ++ bs.drop (lo + len)).length = bs.length - lo := by
    rw [List.length_append, List.length_drop, hy]; omega
  have hsep1 := Mem.At_append_sep (bs.take lo) (ys ++ bs.drop (lo + len)) a
    (by rw [hlen1, hlen_tail]; omega)
  have hsep2 := Mem.At_append_sep ys (bs.drop (lo + len)) (a + BitVec.ofNat 64 lo)
    (by rw [hy, List.length_drop]; omega)
  have heq : bytes a (bs.take lo ++ ys ++ bs.drop (lo + len)) =
      (bytes (a + BitVec.ofNat 64 lo) ys ⋆
        (bytes a (bs.take lo) ⋆
          bytes (a + BitVec.ofNat 64 (lo + len)) (bs.drop (lo + len)))) := by
    unfold bytes
    rw [List.append_assoc, hsep1, hlen1, hsep2, hy,
      ← sep_assoc, sep_comm (Eq ((bs.take lo).At a)), sep_assoc,
      BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [heq, sep_assoc, sep_assoc]
  exact hm

theorem array_toList_congr {t : Ty} (a : BitVec 64) {xs ys : Array (Val t)} (h : xs = ys) :
    array (t := t) a xs.toList = array (t := t) a ys.toList :=
  congrArg (fun arr => array (t := t) a arr.toList) h

theorem array64_toList_congr (a : BitVec 64) {xs ys : Array (BitVec 64)} (h : xs = ys) :
    array64 a xs.toList = array64 a ys.toList :=
  congrArg (fun arr => array64 a arr.toList) h

theorem bytes_toList_congr (a : BitVec 64) {xs ys : Array UInt8} (h : xs = ys) :
    bytes a xs.toList = bytes a ys.toList :=
  congrArg (fun arr => bytes a arr.toList) h

theorem array_toList_set_eq {t : Ty} (a : BitVec 64) (xs : Array (Val t)) (i : Nat)
    (v : Val t) (hi : i < xs.size) :
    array (t := t) a (xs.set i v hi).toList = array (t := t) a (xs.toList.set i v) := by
  rw [Array.toList_set]

theorem array64_toList_set_eq (a : BitVec 64) (xs : Array (BitVec 64)) (i : Nat)
    (v : BitVec 64) (hi : i < xs.size) :
    array64 a (xs.set i v hi).toList = array64 a (xs.toList.set i v) := by
  rw [Array.toList_set]

theorem bytes_toList_set_eq (a : BitVec 64) (xs : Array UInt8) (i : Nat)
    (v : UInt8) (hi : i < xs.size) :
    bytes a (xs.set i v hi).toList = bytes a (xs.toList.set i v) := by
  rw [Array.toList_set]

theorem array_toList_extract_eq {t : Ty} (a : BitVec 64) (xs : Array (Val t)) (lo hi : Nat) :
    array (t := t) a (xs.extract lo hi).toList =
      array (t := t) a ((xs.toList.drop lo).take (hi - lo)) := by
  rw [Array.toList_extract, List.extract_eq_take_drop]

theorem array64_toList_extract_eq (a : BitVec 64) (xs : Array (BitVec 64)) (lo hi : Nat) :
    array64 a (xs.extract lo hi).toList =
      array64 a ((xs.toList.drop lo).take (hi - lo)) := by
  rw [Array.toList_extract, List.extract_eq_take_drop]

theorem bytes_toList_extract_eq (a : BitVec 64) (xs : Array UInt8) (lo hi : Nat) :
    bytes a (xs.extract lo hi).toList =
      bytes a ((xs.toList.drop lo).take (hi - lo)) := by
  rw [Array.toList_extract, List.extract_eq_take_drop]

end ArraySliceCongr

/-! ## 3. Shared `c0_state_lens!` Syntax Categories -/

declare_syntax_cat c0LensBinder
syntax "(" ident+ " : " term ")" : c0LensBinder
syntax "{" ident+ " : " term "}" : c0LensBinder
declare_syntax_cat c0LensKind
syntax ident " at " term : c0LensKind
syntax "slice " "(" term:max ") " term : c0LensKind
syntax "const " term : c0LensKind
declare_syntax_cat c0LensField
syntax ident " : " c0LensKind : c0LensField
syntax ident " at " term : c0LensField

end

end LeanQbe.T.FC.Ext
