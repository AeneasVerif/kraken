/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith
public import LeanQbe.T.Examples.Clipper2.Ref.Engine
import LeanQbe.T.Examples.Clipper2.Proofs.CoreMath
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit

/-! Exact-`ℚ` scanbeam `Union` slab foundation & bridge-freedom (`NoZeroWidthBridgesQ`). -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs
open LeanQbe.T.Examples.Clipper2.Ref

public section

/-! ## 0. Arithmetic & List Micro-Helpers -/

theorem foldl_int_shift {α : Type} (f : α → Int) (l : List α) (init : Int) : l.foldl (fun
    acc e => acc + f e) init = init + l.foldl (fun acc e => acc + f e) 0 := by
  induction l generalizing init with
  | nil => exact (Int.add_zero init).symm
  | cons x xs ih =>
    simp only [List.foldl_cons]; rw [ih (init + f x), ih (0 + f x), Int.zero_add, Int.add_assoc]
theorem foldl_int_sub {α : Type} (l : List α) (g1 g2 : α → Int) : l.foldl (fun acc x => acc
    + (g1 x - g2 x)) 0 = l.foldl (fun acc x => acc + g1 x) 0 - l.foldl (fun acc x => acc + g2 x) 0
    := by
  induction l with | nil => rfl | cons y ys ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_int_shift (fun x => g1 x - g2 x), foldl_int_shift g1, foldl_int_shift g2, ih]
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc, Int.add_left_comm]
theorem foldl_int_add {α : Type} (l : List α) (g1 g2 : α → Int) : l.foldl (fun acc x => acc
    + (g1 x + g2 x)) 0 = l.foldl (fun acc x => acc + g1 x) 0 + l.foldl (fun acc x => acc + g2 x) 0
    := by
  induction l with | nil => rfl | cons y ys ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_int_shift (fun x => g1 x + g2 x), foldl_int_shift g1, foldl_int_shift g2, ih]
    simp only [Int.add_assoc, Int.add_left_comm]
theorem r_sub_ne_zero {a b : Rat} (h : a ≠ b) : a - b ≠ 0 := fun z => h (rat_eq_of_sub_zero z)
theorem r_neg_sub (a b : Rat) : -(b - a) = a - b := by
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
theorem r_add_sub_cancel (a b : Rat) : a + b - b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
private theorem r_sub_add_sub (a b c : Rat) : (a - c) + (c - b) = a - b := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc, ← Rat.add_assoc (-c) c (-b),
      Rat.neg_add_cancel, Rat.zero_add, ← Rat.sub_eq_add_neg]
theorem r_mul_div_cancel {a d : Rat} (hd : d ≠ 0) : a * d / d = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel d hd, Rat.mul_one]
private theorem r_div_mul_cancel {a d : Rat} (hd : d ≠ 0) : a / d * d = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel d hd, Rat.mul_one]
private theorem r_mul_div_assoc (a b c : Rat) : a * (b / c) = a * b / c := by
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]
private theorem r_div_neg_neg (a : Rat) {b : Rat} (hb : b ≠ 0) : (-a) / (-b) = a / b := by
  have hnb : -b ≠ 0 := fun h => hb (by rw [← Rat.neg_neg b, h]; rfl)
  have h1 : (a / b) * (-b) = -a := by rw [Rat.mul_neg, r_div_mul_cancel hb]
  rw [← h1, r_mul_div_cancel hnb]


/-! ## 1. Exact-`ℚ` Scanbeam `Union`: Bridge Freedom, Winding & Idempotence (Track A) -/

/-- Bridge-free elementary edge set: no 0-length, duplicate/opposing, or crossing edges. -/
@[expose]
def NoZeroWidthBridgesQ (es : List DirectedEdgeQ) : Prop := (∀ e ∈ es, e.a ≠ e.b) ∧ (∀ e1 ∈ es, ∀ e2
    ∈ es, canonSegQ e1 = canonSegQ e2 → e1 = e2) ∧ (∀ e1 ∈ es, ∀ e2 ∈ es, e1 ≠ e2 → ∀ p : PtQ,
    ptStrictOnSegQ p e1.a e1.b = true → ptOnClosedSegQ p e2.a e2.b = false)
private theorem ptQLt_spec (a b c : PtQ) : ptQLt a a = false ∧ (ptQLt a b = true → ptQLt b c = true
    → ptQLt a c = true) ∧ (a = b ∨ ptQLt a b = true ∨ ptQLt b a = true) := by
  unfold ptQLt; refine ⟨by simp [Rat.lt_irrefl], fun h1 h2 => ?_, ?_⟩
  · simp only [decide_eq_true_eq] at h1 h2 ⊢
    rcases h1 with h1 | ⟨hx1, hy1⟩ <;> rcases h2 with h2 | ⟨hx2, hy2⟩
    · exact Or.inl (rat_lt_trans h1 h2)
    · exact Or.inl (hx2 ▸ h1)
    · exact Or.inl (hx1.symm ▸ h2)
    · exact Or.inr ⟨hx1.trans hx2, rat_lt_trans hy1 hy2⟩
  · by_cases hx : a.x < b.x
    · exact Or.inr (Or.inl (decide_eq_true (Or.inl hx)))
    · by_cases hx' : b.x < a.x
      · exact Or.inr (Or.inr (decide_eq_true (Or.inl hx')))
      · have hxe := Rat.le_antisymm (Rat.not_lt.mp hx') (Rat.not_lt.mp hx)
        exact if hy : a.y < b.y then Or.inr (Or.inl (decide_eq_true (Or.inr ⟨hxe, hy⟩))) else if hy'
          : b.y < a.y then Or.inr (Or.inr (decide_eq_true (Or.inr ⟨hxe.symm, hy'⟩)))
          else Or.inl (by cases a; cases b; dsimp at hxe hy hy'; subst hxe
                          exact congrArg _ (Rat.le_antisymm (Rat.not_lt.mp hy') (Rat.not_lt.mp hy)))
theorem edgeQLt_spec (a b c : DirectedEdgeQ) : edgeQLt a a = false ∧ (edgeQLt a b = true →
    edgeQLt b c = true → edgeQLt a c = true) ∧ (a = b ∨ edgeQLt a b = true ∨ edgeQLt b a = true) :=
    by
  unfold edgeQLt; refine ⟨by simp [(ptQLt_spec a.b a.b a.b).1], fun h1 h2 => ?_, ?_⟩
  · by_cases hab : a.a = b.a <;> by_cases hbc : b.a = c.a
    · simp only [hab, hbc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      exact (ptQLt_spec a.b b.b c.b).2.1 h1 h2
    · simp only [hab, bne_self_eq_false, bne_iff_ne.mpr hbc, Bool.false_eq_true, ↓reduceIte]
        at h1 h2 ⊢
      exact h2
    · simp only [← hbc, bne_self_eq_false, bne_iff_ne.mpr hab, Bool.false_eq_true, ↓reduceIte]
        at h1 h2 ⊢
      exact h1
    · simp only [bne_iff_ne.mpr hab, bne_iff_ne.mpr hbc, ↓reduceIte] at h1 h2
      have hac := (ptQLt_spec a.a b.a c.a).2.1 h1 h2
      have hne : a.a ≠ c.a := fun h => by rw [h, (ptQLt_spec c.a c.a c.a).1] at hac; cases hac
      simp only [bne_iff_ne.mpr hne, ↓reduceIte]; exact hac
  · rcases (ptQLt_spec a.a b.a b.a).2.2 with ha | hlt | hgt
    · rcases (ptQLt_spec a.b b.b b.b).2.2 with hb | hlt | hgt
      · cases a; cases b; dsimp only at ha hb; subst ha hb; exact Or.inl rfl
      · exact Or.inr (Or.inl (by simp [ha, hlt]))
      · exact Or.inr (Or.inr (by simp [ha.symm, hgt]))
    · have hne : a.a ≠ b.a := fun h => by rw [h, (ptQLt_spec b.a b.a b.a).1] at hlt; cases hlt
      exact Or.inr (Or.inl (by simp [bne_iff_ne.mpr hne, hlt]))
    · have hne : b.a ≠ a.a := fun h => by rw [h, (ptQLt_spec a.a a.a a.a).1] at hgt; cases hgt
      exact Or.inr (Or.inr (by simp [bne_iff_ne.mpr hne, hgt]))
theorem ratLt_spec (a b c : Rat) : decide (a < a) = false ∧ (decide (a < b) = true → decide
    (b < c) = true → decide (a < c) = true) ∧ (a = b ∨ decide (a < b) = true ∨ decide (b < a) =
    true) := ⟨decide_eq_false Rat.lt_irrefl, fun h1 h2 => decide_eq_true (rat_lt_trans
    (of_decide_eq_true h1) (of_decide_eq_true h2)), if h1 : a < b then Or.inr (Or.inl
    (decide_eq_true h1)) else if h2 : b < a then Or.inr (Or.inr (decide_eq_true h2)) else Or.inl
    (Rat.le_antisymm (Rat.not_lt.mp h2) (Rat.not_lt.mp h1))⟩
private theorem canonSegQ_eq_iff (e1 e2 : DirectedEdgeQ) (h1 : e1.a ≠ e1.b) (h2 : e2.a ≠ e2.b) :
    canonSegQ e1 = canonSegQ e2 ↔ e1 = e2 ∨ e1 = e2.rev := by
  have hasym : ∀ p q, ptQLt p q = true → ptQLt q p = false := fun p q h => Bool.eq_false_iff.mpr fun
      h' => by
      have hc := (ptQLt_spec p q p).2.1 h h'; rw [(ptQLt_spec p p p).1] at hc; cases hc
  have hspec : ∀ e : DirectedEdgeQ, e.a ≠ e.b → canonSegQ e.rev = canonSegQ e ∧ (canonSegQ e = e ∨
      canonSegQ e = e.rev) := fun e hne => by
    unfold canonSegQ DirectedEdgeQ.rev; dsimp only
    rcases (ptQLt_spec e.a e.b e.b).2.2 with he | hlt | hgt
    · exact absurd he hne
    · simp [hlt, hasym _ _ hlt]
    · simp [hgt, hasym _ _ hgt]
  refine ⟨fun hc => ?_, fun h => h.elim (fun h => h ▸ rfl) (fun h => h ▸ (hspec e2 h2).1)⟩
  rcases (hspec e1 h1).2 with h1a | h1b <;> rcases (hspec e2 h2).2 with h2a | h2b
  · exact Or.inl (h1a.symm.trans (hc.trans h2a))
  · exact Or.inr (h1a.symm.trans (hc.trans h2b))
  · right; rw [h1b, h2a] at hc; cases e1; cases e2; cases hc; rfl
  · left; rw [h1b, h2b] at hc; cases e1; cases e2; cases hc; rfl
private theorem insertSortedDedup_cons {α : Type} [DecidableEq α] (lt : α → α → Bool) (x z : α) (zs
    : List α) : insertSortedDedup lt x (z :: zs) = if x == z then z :: zs else if lt x z then x :: z
    :: zs else z :: insertSortedDedup lt x zs := rfl
private theorem insertSortedDedup_mem {α : Type} [DecidableEq α] (lt : α → α → Bool) (x : α) (xs :
    List α) : ∀ y, y ∈ insertSortedDedup lt x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => intro y; simp [insertSortedDedup]
  | cons z zs ih =>
    intro y; rw [insertSortedDedup_cons]
    by_cases hxz : x = z
    · subst hxz; simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim Or.inl id⟩
    · simp only [beq_false_of_ne hxz, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : lt x z = true
      · simp only [hlt, ↓reduceIte, List.mem_cons]
      · simp only [Bool.eq_false_iff.mpr hlt, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
        exact ⟨fun h => h.elim (Or.inr ∘ Or.inl) fun h' => h'.elim Or.inl (Or.inr ∘ Or.inr), fun h
          => h.elim (Or.inr ∘ Or.inl) fun h' => h'.elim Or.inl (Or.inr ∘ Or.inr)⟩
theorem sortDedup_mem {α : Type} [DecidableEq α] (lt : α → α → Bool) (xs : List α) : ∀ y, y
    ∈ sortDedup lt xs ↔ y ∈ xs := by
  have hgen : ∀ (l acc : List α) (y : α), y ∈ l.foldl (fun a x => insertSortedDedup lt x a) acc ↔ y
      ∈ l ∨ y ∈ acc := fun l => by
    induction l with
    | nil => intro acc y; simp
    | cons x xs ih =>
      intro acc y; simp only [List.foldl_cons, ih, insertSortedDedup_mem, List.mem_cons]
      exact ⟨fun h => h.elim (Or.inl ∘ Or.inr) fun h' => h'.elim (Or.inl ∘ Or.inl) Or.inr, fun h =>
        h.elim (fun h' => h'.elim (Or.inr ∘ Or.inl) Or.inl) (Or.inr ∘ Or.inr)⟩
  intro y; unfold sortDedup; rw [hgen]; simp
private theorem sortDedup_pairwise {α : Type} [DecidableEq α] (lt : α → α → Bool) (htrans : ∀ a b c,
    lt a b = true → lt b c = true → lt a c = true) (htrich : ∀ a b, a = b ∨ lt a b = true ∨ lt b a =
    true) (xs : List α) : (sortDedup lt xs).Pairwise (fun a b => lt a b = true) := by
  have hins : ∀ (x : α) (l : List α), l.Pairwise (fun a b => lt a b = true) → (insertSortedDedup lt
      x l).Pairwise (fun a b => lt a b = true) := fun x l => by
    induction l with
    | nil => intro _; exact List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
    | cons z zs ih =>
      intro hl; rw [insertSortedDedup_cons]; have p := List.pairwise_cons.mp hl
      by_cases hxz : x = z
      · subst hxz; simpa using hl
      · simp only [beq_false_of_ne hxz, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : lt x z = true
        · simp only [hlt, ↓reduceIte]
          exact List.Pairwise.cons (fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ hlt) fun hm
            => htrans x z w hlt (p.1 w hm)) hl
        · have hzx : lt z x = true := (htrich x z).elim (fun h => absurd h hxz) fun h => h.elim (fun
            h' => absurd h' hlt) id
          simp only [Bool.eq_false_iff.mpr hlt, Bool.false_eq_true, ↓reduceIte]
          exact List.Pairwise.cons (fun w hw => ((insertSortedDedup_mem lt x zs w).mp hw).elim (fun
            h => h ▸ hzx) (p.1 w)) (ih p.2)
  have hgen : ∀ (l acc : List α), acc.Pairwise (fun a b => lt a b = true) →
      (l.foldl (fun a x => insertSortedDedup lt x a) acc).Pairwise (fun a b => lt a b = true) :=
    fun l => by induction l with
      | nil => exact fun _ h => h | cons x _ ih => exact fun acc h => ih _ (hins x acc h)
  exact hgen xs [] List.Pairwise.nil
theorem pairwise_lt_eq_of_mem {α : Type} (lt : α → α → Bool) (hirr : ∀ a, lt a a = false)
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true) (l1 l2 : List α) (h1 :
    l1.Pairwise (fun a b => lt a b = true)) (h2 : l2.Pairwise (fun a b => lt a b = true)) (hmem : ∀
    x, x ∈ l1 ↔ x ∈ l2) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with | nil => rfl | cons y _ => exact nomatch (hmem y).mpr (List.mem_cons_self ..)
  | cons x xs ih =>
    cases l2 with
    | nil => exact nomatch (hmem x).mp (List.mem_cons_self ..)
    | cons y ys =>
      have p1 := List.pairwise_cons.mp h1; have p2 := List.pairwise_cons.mp h2
      have hxy : x = y := (List.mem_cons.mp ((hmem x).mp (List.mem_cons_self ..))).elim id fun hx_ys
          => (List.mem_cons.mp ((hmem y).mpr (List.mem_cons_self ..))).elim Eq.symm fun hy_xs => by
            have h := htrans x y x (p1.1 y hy_xs) (p2.1 x hx_ys); rw [hirr x] at h; cases h
      subst hxy; congr 1; apply ih ys p1.2 p2.2
      have hdrop : ∀ (a : α) (as : List α), (∀ w ∈ as, lt a w = true) → ∀ z ∈ as, z ≠ a :=
        fun a as ha z hz heq => by subst heq; have h := ha z hz; rw [hirr z] at h; cases h
      exact fun z => ⟨fun hz => (List.mem_cons.mp ((hmem z).mp (List.mem_cons_of_mem _
        hz))).resolve_left (hdrop x xs p1.1 z hz), fun hz => (List.mem_cons.mp ((hmem z).mpr
        (List.mem_cons_of_mem _ hz))).resolve_left (hdrop x ys p2.1 z hz)⟩
theorem sortDedup_eq_of_mem {α : Type} [DecidableEq α] (lt : α → α → Bool) (hirr : ∀ a, lt a
    a = false) (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true) (htrich : ∀ a b, a
    = b ∨ lt a b = true ∨ lt b a = true) (l1 l2 : List α) (hmem : ∀ x, x ∈ l1 ↔ x ∈ l2) : sortDedup
    lt l1 = sortDedup lt l2 := pairwise_lt_eq_of_mem lt hirr htrans _ _
    (sortDedup_pairwise lt htrans htrich l1) (sortDedup_pairwise lt htrans htrich l2)
    fun x => by rw [sortDedup_mem, sortDedup_mem]; exact hmem x
theorem sortDedup_rat_pairwise (xs : List Rat) : (sortDedup (fun a b => decide (a < b))
    xs).Pairwise (· < ·) := List.Pairwise.imp (fun h => of_decide_eq_true h)
    (sortDedup_pairwise _ (fun a b c => (ratLt_spec a b c).2.1)
      (fun a b => (ratLt_spec a b b).2.2) xs)
theorem scanYsQ_pairwise (es : List DirectedEdgeQ) : (scanYsQ es).Pairwise (· < ·) :=
  sortDedup_rat_pairwise _
private theorem sortDedup_edgeQ_nodup (es : List DirectedEdgeQ) :
    (sortDedup edgeQLt es).Nodup :=
  List.Pairwise.imp (by intro a b h heq; subst heq; rw [(edgeQLt_spec a a a).1] at h; cases h)
    (sortDedup_pairwise edgeQLt (fun a b c => (edgeQLt_spec a b c).2.1)
      (fun a b => (edgeQLt_spec a b b).2.2) es)
theorem unionEdgesExactQ_nodup (fr : FillRule) (es : List DirectedEdgeQ) : (unionEdgesExactQ
    fr es).Nodup := sortDedup_edgeQ_nodup _
theorem totalWindingEdgesQ_append (l1 l2 : List DirectedEdgeQ) (q : PtQ) :
    totalWindingEdgesQ (l1 ++ l2) q = totalWindingEdgesQ l1 q + totalWindingEdgesQ l2 q := by
  unfold totalWindingEdgesQ; rw [List.foldl_append]
  exact foldl_int_shift (fun e => edgeWindQ e.a e.b q) l2 _
theorem totalWindingEdgesQ_cons (e : DirectedEdgeQ) (es : List DirectedEdgeQ) (q : PtQ) :
    totalWindingEdgesQ (e :: es) q = edgeWindQ e.a e.b q + totalWindingEdgesQ es q := by
  unfold totalWindingEdgesQ; simp only [List.foldl_cons, Int.zero_add]
  exact foldl_int_shift (fun x => edgeWindQ x.a x.b q) es _
theorem totalWindingEdgesQ_nodup_eq (l1 l2 : List DirectedEdgeQ) (q : PtQ) (h1 : l1.Nodup)
    (h2 : l2.Nodup) (hmem : ∀ x, x ∈ l1 ↔ x ∈ l2) : totalWindingEdgesQ l1 q = totalWindingEdgesQ l2
    q := by
  have hins : ∀ (x : DirectedEdgeQ) (acc : List DirectedEdgeQ), x ∉ acc → totalWindingEdgesQ
    (insertSortedDedup edgeQLt x acc) q = edgeWindQ x.a x.b q + totalWindingEdgesQ acc q := fun x
      acc => by
    induction acc with
    | nil => intro _; exact totalWindingEdgesQ_cons x [] q
    | cons z zs ih =>
      intro hnin; rw [insertSortedDedup_cons]
      have hxz : x ≠ z := fun h => hnin (h ▸ List.mem_cons_self ..)
      simp only [beq_false_of_ne hxz, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : edgeQLt x z = true
      · rw [ite_eq_left hlt, totalWindingEdgesQ_cons]
      · rw [ite_eq_right hlt, totalWindingEdgesQ_cons, totalWindingEdgesQ_cons, ih fun hm => hnin
          (List.mem_cons_of_mem _ hm), Int.add_left_comm]
  have hsd : ∀ (l acc : List DirectedEdgeQ), l.Nodup → (∀ y ∈ l, y ∉ acc) → totalWindingEdgesQ
      (l.foldl (fun a x => insertSortedDedup edgeQLt x a) acc) q = totalWindingEdgesQ l q +
      totalWindingEdgesQ acc q := fun l => by
    induction l with
    | nil => intro acc _ _; exact (Int.zero_add _).symm
    | cons x xs ih =>
      intro acc hnd hdisj; have p := List.nodup_cons.mp hnd; simp only [List.foldl_cons]
      rw [ih _ p.2 fun y hy hya => ((insertSortedDedup_mem edgeQLt x acc y).mp hya).elim (fun hyx =>
        p.1 (hyx ▸ hy)) (hdisj y (List.mem_cons_of_mem _ hy)), hins x acc (hdisj x
        (List.mem_cons_self ..)), totalWindingEdgesQ_cons, Int.add_assoc, Int.add_left_comm
        (totalWindingEdgesQ xs q)]
  have heq : ∀ l : List DirectedEdgeQ, l.Nodup → totalWindingEdgesQ (sortDedup edgeQLt l) q =
      totalWindingEdgesQ l q := fun l hnd => by
    unfold sortDedup; rw [hsd l [] hnd fun _ _ h => nomatch h]; exact Int.add_zero _
  rw [← heq l1 h1, ← heq l2 h2, sortDedup_eq_of_mem edgeQLt (fun a => (edgeQLt_spec a a a).1) (fun a
    b c => (edgeQLt_spec a b c).2.1) (fun a b => (edgeQLt_spec a b b).2.2) l1 l2 hmem]
theorem scanSlabsQ_mem_props {ys : List Rat} (hpw : ys.Pairwise (· < ·)) : ∀ s ∈ scanSlabsQ
    ys, s.1 < s.2 ∧ s.1 ∈ ys ∧ s.2 ∈ ys ∧ ∀ y ∈ ys, ¬ (s.1 < y ∧ y < s.2) := by
  induction ys with
  | nil => exact fun _ h => nomatch h
  | cons a rest ih =>
    have p := List.pairwise_cons.mp hpw; cases rest with
    | nil => exact fun _ h => nomatch h
    | cons b bs =>
      have pb := List.pairwise_cons.mp p.2; intro s hs
      refine (List.mem_cons.mp hs).elim (fun hse => ?_) (fun ht => ?_)
      · subst hse; exact ⟨p.1 b (List.mem_cons_self ..), List.mem_cons_self ..,
          List.mem_cons_of_mem _ (List.mem_cons_self ..), fun y hy hl =>
          (List.mem_cons.mp hy).elim (fun h => Rat.lt_irrefl (h ▸ hl.1)) fun hm =>
            (List.mem_cons.mp hm).elim (fun h => Rat.lt_irrefl (h ▸ hl.2)) fun hm' =>
              Rat.lt_irrefl (rat_lt_trans hl.2 (pb.1 y hm'))⟩
      · have r := ih p.2 s ht
        exact ⟨r.1, List.mem_cons_of_mem _ r.2.1, List.mem_cons_of_mem _ r.2.2.1, fun y hy hly =>
          (List.mem_cons.mp hy).elim (fun h => Rat.lt_irrefl (rat_lt_trans (p.1 s.1 r.2.1) (h ▸
          hly.1))) fun hm => r.2.2.2 y hm hly⟩
theorem scanSlabsQ_disjoint {ys : List Rat} (hpw : ys.Pairwise (· < ·)) : ∀ s1 ∈ scanSlabsQ
    ys, ∀ s2 ∈ scanSlabsQ ys, s1 ≠ s2 → s1.2 ≤ s2.1 ∨ s2.2 ≤ s1.1 := by
  induction ys with
  | nil => exact fun _ h => nomatch h
  | cons a rest ih =>
    have p := List.pairwise_cons.mp hpw; cases rest with
    | nil => exact fun _ h => nomatch h
    | cons b bs =>
      have pb := List.pairwise_cons.mp p.2
      have hge_b : ∀ s ∈ scanSlabsQ (b :: bs), b ≤ s.1 := fun s hs => (List.mem_cons.mp
        (scanSlabsQ_mem_props p.2 s hs).2.1).elim (fun h => h ▸ Rat.le_refl) fun hm => Rat.le_of_lt
        (pb.1 s.1 hm)
      intro s1 hs1 s2 hs2 hne
      exact (List.mem_cons.mp hs1).elim (fun e1 => (List.mem_cons.mp hs2).elim (fun e2 => absurd
        (e1.trans e2.symm) hne) fun t2 => Or.inl (e1 ▸ hge_b s2 t2)) fun t1 => (List.mem_cons.mp
        hs2).elim (fun e2 => Or.inr (e2 ▸ hge_b s1 t1)) fun t2 => ih p.2 s1 t1 s2 t2 hne
theorem scanSlabsQ_complete {ys : List Rat} (hpw : ys.Pairwise (· < ·)) : ∀ yLo yHi, yLo ∈
    ys → yHi ∈ ys → yLo < yHi → (∀ y ∈ ys, ¬ (yLo < y ∧ y < yHi)) → (yLo, yHi) ∈ scanSlabsQ ys := by
  induction ys with
  | nil => exact fun _ _ h => nomatch h
  | cons a rest ih =>
    have p := List.pairwise_cons.mp hpw; cases rest with
    | nil =>
      intro yLo yHi hlo hhi hlt _
      exact absurd (List.mem_singleton.mp hlo ▸ List.mem_singleton.mp hhi ▸ hlt) Rat.lt_irrefl
    | cons b bs =>
      have pb := List.pairwise_cons.mp p.2; intro yLo yHi hlo hhi hlt hno
      refine (List.mem_cons.mp hlo).elim (fun e1 => ?_) (fun m1 => ?_)
      · subst e1
        refine (List.mem_cons.mp hhi).elim (fun e2 => absurd (e2 ▸ hlt) Rat.lt_irrefl) fun m2 => ?_
        refine (List.mem_cons.mp m2).elim (fun e2 => e2 ▸ List.mem_cons_self ..) fun m3 => ?_
        exact absurd ⟨p.1 b (List.mem_cons_self ..), pb.1 yHi m3⟩ (hno b (List.mem_cons_of_mem _
          (List.mem_cons_self ..)))
      · refine (List.mem_cons.mp hhi).elim (fun e2 => absurd (rat_lt_trans (p.1 yLo m1) (e2 ▸ hlt))
          Rat.lt_irrefl) fun m2 => ?_
        exact List.mem_cons_of_mem _ (ih p.2 yLo yHi m1 m2 hlt fun y hy => hno y
          (List.mem_cons_of_mem _ hy))
theorem scanSlabsQ_cover {ys : List Rat} : ∀ y y0 yL, ys.head? = some y0 → ys.getLast? =
    some yL → y < y0 ∨ yL ≤ y ∨ ∃ yLo yHi, (yLo, yHi) ∈ scanSlabsQ ys ∧ yLo ≤ y ∧ y < yHi := by
  induction ys with
  | nil => exact fun _ _ _ h => nomatch h
  | cons a rest ih => cases rest with
    | nil =>
      intro y y0 yL h0 hL
      injection h0 with e0; simp only [List.getLast?_singleton, Option.some.injEq] at hL
      subst e0 hL; exact if h : y < a then Or.inl h else Or.inr (Or.inl (Rat.not_lt.mp h))
    | cons b bs =>
      intro y y0 yL h0 hL; injection h0 with e0; subst e0
      have hL' : (b :: bs).getLast? = some yL := by simpa using hL
      by_cases h1 : y < a
      · exact Or.inl h1
      · by_cases h2 : y < b
        · exact Or.inr (Or.inr ⟨a, b, List.mem_cons_self .., Rat.not_lt.mp h1, h2⟩)
        · exact (ih y b yL rfl hL').elim (fun hb => absurd hb h2) fun hr => hr.elim (Or.inr ∘
            Or.inl) fun h => h.elim fun yLo h' => h'.elim fun yHi hs => Or.inr (Or.inr ⟨yLo, yHi,
            List.mem_cons_of_mem _ hs.1, hs.2⟩)

/-! ### `xAtYQ`, `segIntersectPtQ`, and Slab Non-Crossing Lemmas -/

theorem rat_param_01 (u v y : Rat) (huv : u ≠ v) (hlo : min u v ≤ y) (hhi : y ≤ max u v) : 0
    ≤ (y - u) / (v - u) ∧ (y - u) / (v - u) ≤ 1 := by
  have hne := r_sub_ne_zero huv.symm
  rw [Rat.le_iff_sub_nonneg ((y - u) / (v - u)) 1, rat_one_sub_div hne, rat_sub_sub_cancel v y u]
  by_cases hlt : u < v
  · have hinv := Rat.le_of_lt (Rat.inv_pos.mpr ((Rat.lt_iff_sub_pos _ _).mp hlt))
    rw [rat_min_eq_left (Rat.le_of_lt hlt)] at hlo; rw [rat_max_eq_right (Rat.le_of_lt hlt)] at hhi
    rw [Rat.div_def, Rat.div_def]
    exact ⟨Rat.mul_nonneg ((Rat.le_iff_sub_nonneg _ _).mp hlo) hinv, Rat.mul_nonneg
      ((Rat.le_iff_sub_nonneg _ _).mp hhi) hinv⟩
  · have hgt : v < u := if h : v < u then h else absurd (Rat.le_antisymm (Rat.not_lt.mp h)
      (Rat.not_lt.mp hlt)) huv
    have hinv := Rat.le_of_lt (Rat.inv_pos.mpr ((Rat.lt_iff_sub_pos _ _).mp hgt))
    have hne' := r_sub_ne_zero huv
    rw [rat_min_eq_right (Rat.le_of_lt hgt)] at hlo; rw [rat_max_eq_left (Rat.le_of_lt hgt)] at hhi
    rw [← r_neg_sub y u, ← r_neg_sub v y, ← r_neg_sub v u, r_div_neg_neg _ hne', r_div_neg_neg _
      hne', Rat.div_def, Rat.div_def]
    exact ⟨Rat.mul_nonneg ((Rat.le_iff_sub_nonneg _ _).mp hhi) hinv, Rat.mul_nonneg
      ((Rat.le_iff_sub_nonneg _ _).mp hlo) hinv⟩
private theorem lerp_diff_alg (u v t : Rat) :
    v - (u + t * (v - u)) = (1 - t) * (v - u) ∧
    (u + t * (v - u)) - v = (1 - t) * (u - v) ∧
    u - (u + t * (v - u)) = t * (u - v) := ⟨by grind, by grind, by grind⟩
theorem rat_lerp_bounds (u v t : Rat) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : min u v ≤ u + t * (v -
    u) ∧ u + t * (v - u) ≤ max u v := by
  have ht1' := (Rat.le_iff_sub_nonneg _ _).mp ht1; have alg := lerp_diff_alg u v t
  by_cases h : u ≤ v
  · rw [rat_min_eq_left h, rat_max_eq_right h]; have hd := (Rat.le_iff_sub_nonneg _ _).mp h
    have h0 : u + t * (v - u) - u = t * (v - u) := by rw [Rat.add_comm u, r_add_sub_cancel]
    exact ⟨(Rat.le_iff_sub_nonneg _ _).mpr (h0.symm ▸ Rat.mul_nonneg ht0 hd), (Rat.le_iff_sub_nonneg
      _ _).mpr (alg.1 ▸ Rat.mul_nonneg ht1' hd)⟩
  · have h' := Rat.le_of_lt (Rat.not_le.mp h); rw [rat_min_eq_right h', rat_max_eq_left h']
    have hd := (Rat.le_iff_sub_nonneg _ _).mp h'
    exact ⟨(Rat.le_iff_sub_nonneg _ _).mpr (alg.2.1 ▸ Rat.mul_nonneg ht1' hd),
      (Rat.le_iff_sub_nonneg _ _).mpr (alg.2.2 ▸ Rat.mul_nonneg ht0 hd)⟩
theorem xAtYQ_left (a b : PtQ) : xAtYQ a b a.y = a.x := by
  unfold xAtYQ; rw [Rat.sub_self, Rat.zero_mul, Rat.div_def, Rat.zero_mul, Rat.add_zero]
theorem xAtYQ_right {a b : PtQ} (hnh : a.y ≠ b.y) : xAtYQ a b b.y = b.x := by
  unfold xAtYQ
  rw [Rat.mul_comm (b.y - a.y), r_mul_div_cancel (r_sub_ne_zero hnh.symm), rat_add_sub_cancel_left]
private theorem xAtYQ_diff (a b : PtQ) (y1 y2 : Rat) : xAtYQ a b y2 - xAtYQ a b y1 = (y2 - y1) *
    (b.x - a.x) / (b.y - a.y) := by
  unfold xAtYQ
  rw [Rat.add_comm a.x, Rat.add_comm a.x, rat_add_sub_add_right, ← rat_sub_div, ← rat_sub_mul,
    rat_sub_sub_cancel]
theorem xAtYQ_symm {a b : PtQ} (hnh : a.y ≠ b.y) (y : Rat) : xAtYQ b a y = xAtYQ a b y := by
  have hdy := r_sub_ne_zero hnh.symm; have hd := xAtYQ_diff a b b.y y; rw [xAtYQ_right hnh] at hd
  rw [← rat_add_sub_cancel_left b.x (xAtYQ a b y), hd]; unfold xAtYQ
  rw [← r_neg_sub a.x b.x, ← r_neg_sub a.y b.y, Rat.mul_neg, r_div_neg_neg _ hdy]
theorem crossPtQ_eq_xAtYQ {a b : PtQ} (hnh : a.y ≠ b.y) (p : PtQ) : crossPtQ a b p = (b.y -
    a.y) * (xAtYQ a b p.y - p.x) := by
  have hdy := r_sub_ne_zero hnh.symm; unfold crossPtQ xAtYQ
  have hx : a.x + (p.y - a.y) * (b.x - a.x) / (b.y - a.y) - p.x =
      (p.y - a.y) * (b.x - a.x) / (b.y - a.y) - (p.x - a.x) := by grind
  rw [hx, rat_mul_sub (b.y - a.y) (_ / _) (p.x - a.x), Rat.mul_comm (b.y - a.y) (_ / _),
    r_div_mul_cancel hdy, Rat.mul_comm (p.y - a.y)]
theorem xAtYQ_clip (a b : PtQ) (yLo yHi y : Rat) (_ : a.y ≠ b.y) (hy : yLo ≠ yHi) : xAtYQ
    ⟨xAtYQ a b yLo, yLo⟩ ⟨xAtYQ a b yHi, yHi⟩ y = xAtYQ a b y := by
  have hd := r_sub_ne_zero hy.symm
  show xAtYQ a b yLo + (y - yLo) * (xAtYQ a b yHi - xAtYQ a b yLo) / (yHi - yLo) = xAtYQ a b y
  have h1 : (xAtYQ a b yHi - xAtYQ a b yLo) / (yHi - yLo) = (b.x - a.x) / (b.y - a.y) := by
    rw [xAtYQ_diff a b yLo yHi, Rat.div_def ((yHi - yLo) * _), Rat.mul_assoc (yHi - yLo),
      Rat.mul_comm (yHi - yLo), r_mul_div_cancel hd, ← Rat.div_def]
  rw [← r_mul_div_assoc (y - yLo), h1, r_mul_div_assoc, ← xAtYQ_diff a b yLo y,
    rat_add_sub_cancel_left]
@[expose] noncomputable def clipEdgeQ (e0 : DirectedEdgeQ) (y1 y2 : Rat) : DirectedEdgeQ := ⟨⟨xAtYQ
    e0.a e0.b y1, y1⟩, ⟨xAtYQ e0.a e0.b y2, y2⟩⟩
@[expose]
noncomputable def IsClipOf (e e0 : DirectedEdgeQ) (yLo yHi : Rat) : Prop := e = clipEdgeQ e0
    yLo yHi ∨ e = clipEdgeQ e0 yHi yLo
theorem xAtYQ_clip_dir {e e0 : DirectedEdgeQ} {yLo yHi : Rat} (y : Rat) (hnh : e0.a.y ≠
    e0.b.y) (hy : yLo ≠ yHi) (hf : IsClipOf e e0 yLo yHi) : xAtYQ e.a e.b y = xAtYQ e0.a e0.b y :=
    hf.elim (fun h => h ▸ xAtYQ_clip e0.a e0.b yLo yHi y hnh hy)
    fun h => h ▸ (xAtYQ_symm hy y).trans (xAtYQ_clip e0.a e0.b yLo yHi y hnh hy)
private theorem isClipOf_ends {e e0 : DirectedEdgeQ} {a b : Rat} (hab : a < b) (hf : IsClipOf e e0 a
    b) : e.a ≠ e.b ∧ e.a.y ≠ e.b.y ∧ min e.a.y e.b.y = a ∧ max e.a.y e.b.y = b ∧ ((e.a.y = a ∧ e.b.y
    = b) ∨ (e.a.y = b ∧ e.b.y = a)) := by
  have hle := Rat.le_of_lt hab
  refine hf.elim (fun h => ?_) (fun h => ?_) <;> (subst h; unfold clipEdgeQ; dsimp only)
  · exact ⟨fun h => Rat.lt_irrefl (by have hy := congrArg PtQ.y h; dsimp at hy; rwa [hy] at hab),
      fun h => Rat.lt_irrefl (h ▸ hab), rat_min_eq_left hle, rat_max_eq_right hle, Or.inl ⟨rfl,
        rfl⟩⟩
  · exact ⟨fun h => Rat.lt_irrefl (by have hy := congrArg PtQ.y h; dsimp at hy; rwa [hy] at hab),
      fun h => Rat.lt_irrefl (h ▸ hab), rat_min_eq_right hle, rat_max_eq_left hle, Or.inr ⟨rfl,
        rfl⟩⟩
theorem ptOnClosedSegQ_iff {a b : PtQ} (hnh : a.y ≠ b.y) (p : PtQ) : ptOnClosedSegQ p a b =
    true ↔ min a.y b.y ≤ p.y ∧ p.y ≤ max a.y b.y ∧ p.x = xAtYQ a b p.y := by
  have hdy := r_sub_ne_zero hnh.symm; unfold ptOnClosedSegQ; simp only [decide_eq_true_eq]
  have hcr : crossPtQ a b p = 0 ↔ p.x = xAtYQ a b p.y := by
    rw [crossPtQ_eq_xAtYQ hnh p]
    exact ⟨fun h => (rat_eq_of_sub_zero ((rat_mul_eq_zero h).resolve_left hdy)).symm,
           fun h => by rw [h, Rat.sub_self, Rat.mul_zero]⟩
  refine ⟨fun h => ⟨h.2.2.2.1, h.2.2.2.2, hcr.mp h.1⟩, fun h => ?_⟩
  have tp := rat_param_01 a.y b.y p.y hnh h.1 h.2.1
  have hb := rat_lerp_bounds a.x b.x ((p.y - a.y) / (b.y - a.y)) tp.1 tp.2
  have hpx' : p.x = a.x + (p.y - a.y) / (b.y - a.y) * (b.x - a.x) := by
    rw [h.2.2]; unfold xAtYQ; rw [Rat.div_def, Rat.div_def, Rat.mul_assoc, Rat.mul_comm (b.x - a.x),
      ← Rat.mul_assoc]
  exact ⟨hcr.mpr h.2.2, hpx' ▸ hb.1, hpx' ▸ hb.2, h.1, h.2.1⟩
private theorem r_strict_between_iff {u v y : Rat} (hlo : min u v ≤ y) (hhi : y ≤ max u v) : (min u
    v < y ∧ y < max u v) ↔ (y ≠ u ∧ y ≠ v) := by
  by_cases h : u ≤ v
  · rw [rat_min_eq_left h] at hlo ⊢; rw [rat_max_eq_right h] at hhi ⊢; grind
  · have h' := Rat.le_of_lt (Rat.not_le.mp h)
    rw [rat_min_eq_right h'] at hlo ⊢; rw [rat_max_eq_left h'] at hhi ⊢; grind
private theorem ptStrictOnSegQ_iff {a b : PtQ} (hnh : a.y ≠ b.y) (p : PtQ) : ptStrictOnSegQ p a b =
    true ↔ min a.y b.y < p.y ∧ p.y < max a.y b.y ∧ p.x = xAtYQ a b p.y := by
  unfold ptStrictOnSegQ; simp only [Bool.and_eq_true, bne_iff_ne, ptOnClosedSegQ_iff hnh]
  have hend_iff : ∀ (c : PtQ), xAtYQ a b c.y = c.x → p.x = xAtYQ a b p.y → (p ≠ c ↔ p.y ≠ c.y) :=
    fun c hcx hpx => ⟨fun hne hy => hne (by
      have hx : p.x = c.x := by rw [hpx, hy, hcx]
      cases p; cases c; dsimp only at hx hy; subst hx hy; rfl),
      fun hny he => hny (congrArg PtQ.y he)⟩
  exact ⟨fun ⟨⟨hna, hnb⟩, hlo, hhi, hpx⟩ =>
      let hs := (r_strict_between_iff hlo hhi).mpr
        ⟨(hend_iff a (xAtYQ_left a b) hpx).mp hna, (hend_iff b (xAtYQ_right hnh) hpx).mp hnb⟩
      ⟨hs.1, hs.2, hpx⟩,
    fun ⟨hlo, hhi, hpx⟩ =>
      let hs := (r_strict_between_iff (Rat.le_of_lt hlo) (Rat.le_of_lt hhi)).mp ⟨hlo, hhi⟩
      ⟨⟨(hend_iff a (xAtYQ_left a b) hpx).mpr hs.1, (hend_iff b (xAtYQ_right hnh) hpx).mpr hs.2⟩,
       Rat.le_of_lt hlo, Rat.le_of_lt hhi, hpx⟩⟩
private theorem r_half_sum_self (a : Rat) : (a + a) / 2 = a := by
  have ht : (2 : Rat) = (1 : Rat) + (1 : Rat) := by
    change ((2 : Int) : Rat) = ((1 : Int) : Rat) + ((1 : Int) : Rat); rw [← Rat.intCast_add]; rfl
  have h2ne : (2 : Rat) ≠ 0 := rat_ne_zero_of_pos (Rat.intCast_pos.mpr (by decide : (0 : Int) < 2))
  rw [show a + a = a * 2 by rw [ht, Rat.mul_add, Rat.mul_one], r_mul_div_cancel h2ne]
theorem mid_between {a b : Rat} (h : a < b) : a < (a + b) / 2 ∧ (a + b) / 2 < b := by
  have hd := (Rat.lt_iff_sub_pos _ _).mp h
  have hhalf : 0 < (b - a) / 2 := by
    rw [Rat.div_def]
    exact Rat.mul_pos hd (Rat.inv_pos.mpr (Rat.intCast_pos.mpr (by decide : (0 : Int) < 2)))
  have h1 : (a + b) / 2 - a = (b - a) / 2 := by
    conv => lhs; arg 2; rw [← r_half_sum_self a]
    rw [← rat_sub_div, Rat.add_comm a b, rat_add_sub_add_right]
  have h2 : b - (a + b) / 2 = (b - a) / 2 := by
    conv => lhs; arg 1; rw [← r_half_sum_self b]
    rw [← rat_sub_div, rat_add_sub_add_right]
  exact ⟨(Rat.lt_iff_sub_pos _ _).mpr (h1 ▸ hhalf), (Rat.lt_iff_sub_pos _ _).mpr (h2 ▸ hhalf)⟩
theorem span_nh {e : DirectedEdgeQ} {yLo yHi : Rat} (hyLt : yLo < yHi) (hs : (e.a.y ≤ yLo ∧
    yHi ≤ e.b.y) ∨ (e.b.y ≤ yLo ∧ yHi ≤ e.a.y)) : e.a.y ≠ e.b.y := hs.elim (fun p h => Rat.lt_irrefl
    (rat_lt_of_lt_of_le hyLt (Rat.le_trans p.2 (h ▸ p.1))))
    fun p h => Rat.lt_irrefl (rat_lt_of_lt_of_le hyLt (Rat.le_trans (h ▸ p.2) p.1))
private theorem cramer_solve_alg (x2 dx1 dy1 y2 dx2 dy2 t1 t2 : Rat) :
    ((x2 + t2 * dx2 - t1 * dx1) - x2) * dy2 - ((y2 + t2 * dy2 - t1 * dy1) - y2) * dx2 =
      t1 * (dy1 * dx2 - dy2 * dx1) ∧
    ((x2 + t2 * dx2 - t1 * dx1) - x2) * dy1 - ((y2 + t2 * dy2 - t1 * dy1) - y2) * dx1 =
      t2 * (dy1 * dx2 - dy2 * dx1) := ⟨by grind, by grind⟩
private theorem cramer_solve_t12 {x1 y1 dx1 dy1 x2 y2 dx2 dy2 t1 t2 : Rat} (hx : x1 + t1 * dx1 = x2
    + t2 * dx2) (hy : y1 + t1 * dy1 = y2 + t2 * dy2) : (x1 - x2) * dy2 - (y1 - y2) * dx2 = t1 * (dy1
    * dx2 - dy2 * dx1) ∧ (x1 - x2) * dy1 - (y1 - y2) * dx1 = t2 * (dy1 * dx2 - dy2 * dx1) := by
  have hx' : x1 = x2 + t2 * dx2 - t1 * dx1 := by rw [← hx, r_add_sub_cancel]
  have hy' : y1 = y2 + t2 * dy2 - t1 * dy1 := by rw [← hy, r_add_sub_cancel]
  rw [hx', hy']; exact cramer_solve_alg x2 dx1 dy1 y2 dx2 dy2 t1 t2
private theorem cramer_num_alg (dx dy dx1 dy1 dx2 dy2 : Rat) :
    dx * (dy1 * dx2 - dy2 * dx1) + ((dx * dy2 - dy * dx2) * dx1 - (dx * dy1 - dy * dx1) * dx2) = 0 ∧
    dy * (dy1 * dx2 - dy2 * dx1) + ((dx * dy2 - dy * dx2) * dy1 - (dx * dy1 - dy * dx1) * dy2) = 0
      :=
  ⟨by grind, by grind⟩
theorem cramer_eval_eq (x1 y1 dx1 dy1 x2 y2 dx2 dy2 : Rat)
    (hdet : dy1 * dx2 - dy2 * dx1 ≠ 0) :
    let det := dy1 * dx2 - dy2 * dx1
    let t1 := ((x1 - x2) * dy2 - (y1 - y2) * dx2) / det
    let t2 := ((x1 - x2) * dy1 - (y1 - y2) * dx1) / det
    x1 + t1 * dx1 = x2 + t2 * dx2 ∧ y1 + t1 * dy1 = y2 + t2 * dy2 := by
  dsimp only; have hn := cramer_num_alg (x1 - x2) (y1 - y2) dx1 dy1 dx2 dy2
  generalize dy1 * dx2 - dy2 * dx1 = det at hdet hn ⊢
  have hcoord : ∀ u1 u2 du1 du2 n1 n2 : Rat, (u1 - u2) * det + (n1 * du1 - n2 * du2) = 0 →
      u1 + n1 / det * du1 = u2 + n2 / det * du2 := fun u1 u2 du1 du2 n1 n2 hid =>
    rat_eq_of_sub_zero ((rat_mul_eq_zero (by
      have hd : ∀ n du : Rat, n / det * du * det = n * du := fun n du => by
        rw [Rat.mul_assoc, Rat.mul_comm du, ← Rat.mul_assoc, r_div_mul_cancel hdet]
      rw [show u1 + n1 / det * du1 - (u2 + n2 / det * du2) =
            (u1 - u2) + (n1 / det * du1 - n2 / det * du2) by
            simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc, Rat.add_left_comm],
          Rat.add_mul, rat_sub_mul (n1 / det * du1), hd, hd]; exact hid)).resolve_right hdet)
  exact ⟨hcoord x1 x2 dx1 dx2 _ _ hn.1, hcoord y1 y2 dy1 dy2 _ _ hn.2⟩
private theorem cvx_lin_alg (lam a b c d : Rat) :
    (((1 - lam) * a + lam * b) - a = lam * (b - a)) ∧
    (((1 - lam) * a + lam * b) - c = (1 - lam) * (a - c) + lam * (b - c)) ∧
    (c - ((1 - lam) * a + lam * b) = (1 - lam) * (c - a) + lam * (c - b)) ∧
    (((1 - lam) * a + lam * b) - ((1 - lam) * c + lam * d) =
      lam * (b - d) - (1 - lam) * (c - a)) := ⟨by grind, by grind, by grind, by grind⟩
private theorem xAtYQ_affine (a b : PtQ) (lam y1 y2 : Rat) : xAtYQ a b ((1 - lam) * y1 + lam * y2) =
    (1 - lam) * xAtYQ a b y1 + lam * xAtYQ a b y2 := by
  apply rat_eq_of_sub_zero
  rw [← rat_sub_sub_cancel _ _ (xAtYQ a b y1),
    (cvx_lin_alg lam (xAtYQ a b y1) (xAtYQ a b y2) 0 0).1,
    xAtYQ_diff, xAtYQ_diff, (cvx_lin_alg lam y1 y2 0 0).1, r_mul_div_assoc, Rat.mul_assoc lam,
    Rat.sub_self]
theorem slab_collinear_of_eq_at (es : List DirectedEdgeQ) (yLo yHi y0 : Rat) (hslab : (yLo,
    yHi) ∈ scanSlabsQ (scanYsQ es)) (hlo : yLo < y0) (hhi : y0 < yHi) (e1 e2 : DirectedEdgeQ) (he1 :
    e1 ∈ es) (he2 : e2 ∈ es) (hs1 : (e1.a.y ≤ yLo ∧ yHi ≤ e1.b.y) ∨ (e1.b.y ≤ yLo ∧ yHi ≤ e1.a.y))
    (hs2 : (e2.a.y ≤ yLo ∧ yHi ≤ e2.b.y) ∨ (e2.b.y ≤ yLo ∧ yHi ≤ e2.a.y)) (hxeq : xAtYQ e1.a e1.b y0
    = xAtYQ e2.a e2.b y0) (y : Rat) : xAtYQ e1.a e1.b y = xAtYQ e2.a e2.b y := by
  have slp := scanSlabsQ_mem_props (scanYsQ_pairwise es) (yLo, yHi) hslab
  have hnh1 := span_nh slp.1 hs1; have hnh2 := span_nh slp.1 hs2
  have hdy1 := r_sub_ne_zero hnh1.symm; have hdy2 := r_sub_ne_zero hnh2.symm
  by_cases hdet : (e1.b.y - e1.a.y) * (e2.b.x - e2.a.x) -
      (e2.b.y - e2.a.y) * (e1.b.x - e1.a.x) = 0
  · have hsl : (e1.b.x - e1.a.x) / (e1.b.y - e1.a.y) =
        (e2.b.x - e2.a.x) / (e2.b.y - e2.a.y) := by
      have heq := (rat_eq_of_sub_zero hdet).symm
      have h1 : ((e2.b.y - e2.a.y) * (e1.b.x - e1.a.x)) / (e2.b.y - e2.a.y) =
          e1.b.x - e1.a.x := by rw [Rat.mul_comm, r_mul_div_cancel hdy2]
      have h2 : ((e1.b.y - e1.a.y) * (e2.b.x - e2.a.x)) / (e2.b.y - e2.a.y) / (e1.b.y - e1.a.y) =
          (e2.b.x - e2.a.x) / (e2.b.y - e2.a.y) := by
        rw [Rat.div_def (_ * _), Rat.mul_assoc (e1.b.y - e1.a.y), ← Rat.div_def, Rat.mul_comm
          (e1.b.y - e1.a.y), r_mul_div_cancel hdy1]
      rw [← h1, heq, h2]
    rw [← rat_add_sub_cancel_left (xAtYQ e1.a e1.b y0) (xAtYQ e1.a e1.b y),
      ← rat_add_sub_cancel_left
      (xAtYQ e2.a e2.b y0) (xAtYQ e2.a e2.b y), xAtYQ_diff, xAtYQ_diff, hxeq, ← r_mul_div_assoc, ←
      r_mul_div_assoc, hsl]
  · exfalso
    have hmin : ∀ (e : DirectedEdgeQ),
        ((e.a.y ≤ yLo ∧ yHi ≤ e.b.y) ∨ (e.b.y ≤ yLo ∧ yHi ≤ e.a.y)) →
        min e.a.y e.b.y ≤ y0 ∧ y0 ≤ max e.a.y e.b.y := fun e hs =>
      hs.elim (fun p => let hab := Rat.le_trans p.1 (Rat.le_trans (Rat.le_of_lt slp.1) p.2)
          ⟨(rat_min_eq_left hab).symm ▸ Rat.le_trans p.1 (Rat.le_of_lt hlo),
           (rat_max_eq_right hab).symm ▸ Rat.le_trans (Rat.le_of_lt hhi) p.2⟩)
        fun p => let hba := Rat.le_trans p.1 (Rat.le_trans (Rat.le_of_lt slp.1) p.2)
          ⟨(rat_min_eq_right hba).symm ▸ Rat.le_trans p.1 (Rat.le_of_lt hlo),
           (rat_max_eq_left hba).symm ▸ Rat.le_trans (Rat.le_of_lt hhi) p.2⟩
    have tp1 := rat_param_01 e1.a.y e1.b.y y0 hnh1 (hmin e1 hs1).1 (hmin e1 hs1).2
    have tp2 := rat_param_01 e2.a.y e2.b.y y0 hnh2 (hmin e2 hs2).1 (hmin e2 hs2).2
    have hx_t : ∀ (e : DirectedEdgeQ), xAtYQ e.a e.b y0 = e.a.x + ((y0 - e.a.y) / (e.b.y - e.a.y)) *
        (e.b.x - e.a.x) := fun e => by
      unfold xAtYQ; rw [Rat.div_def, Rat.div_def, Rat.mul_assoc,
        Rat.mul_comm (e.b.x - e.a.x), ← Rat.mul_assoc]
    have hx12 : e1.a.x + ((y0 - e1.a.y) / (e1.b.y - e1.a.y)) * (e1.b.x - e1.a.x) = e2.a.x + ((y0 -
        e2.a.y) / (e2.b.y - e2.a.y)) * (e2.b.x - e2.a.x) := by
      rw [← hx_t e1, ← hx_t e2]; exact hxeq
    have hy1 : e1.a.y + ((y0 - e1.a.y) / (e1.b.y - e1.a.y)) * (e1.b.y - e1.a.y) = y0 := by
      rw [r_div_mul_cancel hdy1, rat_add_sub_cancel_left]
    have hy2 : e2.a.y + ((y0 - e2.a.y) / (e2.b.y - e2.a.y)) * (e2.b.y - e2.a.y) = y0 := by
      rw [r_div_mul_cancel hdy2, rat_add_sub_cancel_left]
    have hint : segIntersectPtQ e1 e2 = some ⟨xAtYQ e1.a e1.b y0, y0⟩ := by
      unfold segIntersectPtQ; dsimp only
      simp only [beq_false_of_ne hdet, Bool.false_eq_true, ↓reduceIte]
      have hsol := cramer_solve_t12 hx12 (hy1.trans hy2.symm)
      rw [hsol.1, hsol.2, r_mul_div_cancel hdet, r_mul_div_cancel hdet]
      rw [ite_eq_left (by simp [tp1.1, tp1.2, tp2.1, tp2.2]), ← hx_t e1, hy1]
    exact slp.2.2.2 y0 ((sortDedup_mem _ _ y0).mpr (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨e1, he1,
        List.mem_filterMap.mpr ⟨e2, he2, by rw [hint]; rfl⟩⟩))) ⟨hlo, hhi⟩
theorem slab_order_preserved (es : List DirectedEdgeQ) (yLo yHi y : Rat) (hslab : (yLo, yHi)
    ∈ scanSlabsQ (scanYsQ es)) (hyLo : yLo ≤ y) (hyHi : y ≤ yHi) (e1 e2 : DirectedEdgeQ) (he1 : e1 ∈
    es) (he2 : e2 ∈ es) (hs1 : (e1.a.y ≤ yLo ∧ yHi ≤ e1.b.y) ∨ (e1.b.y ≤ yLo ∧ yHi ≤ e1.a.y)) (hs2 :
    (e2.a.y ≤ yLo ∧ yHi ≤ e2.b.y) ∨ (e2.b.y ≤ yLo ∧ yHi ≤ e2.a.y)) (hlt : xAtYQ e1.a e1.b ((yLo +
    yHi) / 2) < xAtYQ e2.a e2.b ((yLo + yHi) / 2)) : xAtYQ e1.a e1.b y ≤ xAtYQ e2.a e2.b y := by
  by_cases hle : xAtYQ e1.a e1.b y ≤ xAtYQ e2.a e2.b y
  · exact hle
  · exfalso; have r_pos_add : ∀ a b : Rat, 0 < a → 0 ≤ b → 0 < a + b := fun a b ha hb =>
      rat_lt_of_lt_of_le ha (by
        have h := rat_add_le_add (Rat.le_refl (a := a)) hb; rwa [Rat.add_zero] at h)
    have hm := mid_between (scanSlabsQ_mem_props (scanYsQ_pairwise es) (yLo, yHi) hslab).1
    let yM := (yLo + yHi) / 2; change yLo < yM ∧ yM < yHi at hm
    change xAtYQ e1.a e1.b yM < xAtYQ e2.a e2.b yM at hlt
    let d1 := xAtYQ e2.a e2.b yM - xAtYQ e1.a e1.b yM
    let d2 := xAtYQ e1.a e1.b y - xAtYQ e2.a e2.b y
    have hd1 : 0 < d1 := (Rat.lt_iff_sub_pos _ _).mp hlt
    have hd2 : 0 < d2 := (Rat.lt_iff_sub_pos _ _).mp (Rat.not_le.mp hle)
    have hsum : 0 < d1 + d2 := r_pos_add d1 d2 hd1 (Rat.le_of_lt hd2)
    have hne_s := rat_ne_zero_of_pos hsum
    have hnum : d1 + d2 - d1 = d2 := by rw [Rat.add_comm d1 d2, r_add_sub_cancel]
    let lam := d1 / (d1 + d2)
    have hl0 : 0 < lam := by
      show 0 < d1 / (d1 + d2); rw [Rat.div_def]; exact Rat.mul_pos hd1 (Rat.inv_pos.mpr hsum)
    have hl1 : 0 < 1 - lam := by
      show 0 < 1 - d1 / (d1 + d2); rw [rat_one_sub_div hne_s, hnum, Rat.div_def]
      exact Rat.mul_pos hd2 (Rat.inv_pos.mpr hsum)
    have hpos : ∀ u v : Rat, 0 < u → 0 ≤ v → 0 < (1 - lam) * u + lam * v := fun u v hu hv =>
      r_pos_add _ _ (Rat.mul_pos hl1 hu) (Rat.mul_nonneg (Rat.le_of_lt hl0) hv)
    have hyS_lo : yLo < (1 - lam) * yM + lam * y := (Rat.lt_iff_sub_pos _ _).mpr ((cvx_lin_alg lam
      yM y yLo 0).2.1 ▸ hpos _ _ ((Rat.lt_iff_sub_pos _ _).mp hm.1) ((Rat.le_iff_sub_nonneg _ _).mp
      hyLo))
    have hyS_hi : (1 - lam) * yM + lam * y < yHi := (Rat.lt_iff_sub_pos _ _).mpr ((cvx_lin_alg lam
      yM y yHi 0).2.2.1 ▸ hpos _ _ ((Rat.lt_iff_sub_pos _ _).mp hm.2) ((Rat.le_iff_sub_nonneg _
      _).mp hyHi))
    have hxeq : xAtYQ e1.a e1.b ((1 - lam) * yM + lam * y) = xAtYQ e2.a e2.b ((1 - lam) * yM + lam *
        y) := by
      rw [xAtYQ_affine, xAtYQ_affine]; apply rat_eq_of_sub_zero
      rw [(cvx_lin_alg lam (xAtYQ e1.a e1.b yM) (xAtYQ e1.a e1.b y) (xAtYQ e2.a e2.b yM) (xAtYQ e2.a
        e2.b y)).2.2.2]
      show d1 / (d1 + d2) * d2 - (1 - d1 / (d1 + d2)) * d1 = 0
      rw [rat_one_sub_div hne_s, hnum, Rat.mul_comm (d1 / _), Rat.mul_comm (d2 / _),
        r_mul_div_assoc,
        r_mul_div_assoc, Rat.mul_comm d2 d1, Rat.sub_self]
    exact Rat.lt_irrefl (slab_collinear_of_eq_at es yLo yHi _ hslab hyS_lo hyS_hi e1 e2 he1 he2 hs1
      hs2 hxeq yM ▸ hlt)

/-! ### `slabStepW` / `slabStepOpt` Abstraction for `slabSweepQ` -/

@[expose]
noncomputable def slabStepW (up dn : List DirectedEdgeQ) (yMid xm : Rat) (wPrev : Int) : Int
    := wPrev + (up.countP fun e => decide (xAtYQ e.a e.b yMid = xm)) -
    (dn.countP fun e => decide (xAtYQ e.a e.b yMid = xm))
@[expose] noncomputable def slabStepOpt (fr : FillRule) (up dn : List DirectedEdgeQ)
    (yLo yHi yMid xm : Rat) (wPrev wCurr : Int) : Option DirectedEdgeQ :=
  match (up ++ dn).find? fun e => decide (xAtYQ e.a e.b yMid = xm) with
  | none => none
  | some e =>
    if !fillPred fr wPrev && fillPred fr wCurr then some (clipEdgeQ e yLo yHi)
    else if fillPred fr wPrev && !fillPred fr wCurr then some (clipEdgeQ e yHi yLo)
    else none
theorem slabSweepQ_cons (fr : FillRule) (up dn : List DirectedEdgeQ) (yLo yHi yMid : Rat)
    (wPrev : Int) (xm : Rat) (rest : List Rat) : slabSweepQ fr up dn yLo yHi yMid wPrev (xm :: rest)
    = (slabStepOpt fr up dn yLo yHi yMid xm wPrev (slabStepW up dn yMid xm wPrev)).toList ++
    slabSweepQ fr up dn yLo yHi yMid (slabStepW up dn yMid xm wPrev) rest := by
  change (match (up ++ dn).find? fun e => decide (xAtYQ e.a e.b yMid = xm) with
    | none => []
    | some e =>
      if (!fillPred fr wPrev && fillPred fr (slabStepW up dn yMid xm wPrev)) = true then [_]
      else if (fillPred fr wPrev && !fillPred fr (slabStepW up dn yMid xm wPrev)) = true then [_]
      else []) ++ _ = _
  unfold slabStepOpt clipEdgeQ
  cases (up ++ dn).find? fun e => decide (xAtYQ e.a e.b yMid = xm) with
  | none => rfl
  | some e => cases fillPred fr wPrev <;> cases fillPred fr (slabStepW up dn yMid xm wPrev) <;> rfl
private theorem opt_toList_nodup {α : Type} (o : Option α) : o.toList.Nodup ∧ ∀ a ∈ o.toList, ∀ b ∈
    o.toList, a = b := by
  cases o with
  | none => exact ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | some x => exact ⟨List.nodup_cons.mpr ⟨fun h => (nomatch h), List.nodup_nil⟩,
      fun _ ha _ hb => (List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm⟩
theorem slabStepOpt_some (fr : FillRule) (up dn : List DirectedEdgeQ) (yLo yHi yMid xm :
    Rat) (wPrev wCurr : Int) (e : DirectedEdgeQ) (he : e ∈ (slabStepOpt fr up dn yLo yHi yMid xm
    wPrev wCurr).toList) : ∃ e0 ∈ up ++ dn, xAtYQ e0.a e0.b yMid = xm ∧ ((fillPred fr wPrev = false
    ∧ fillPred fr wCurr = true ∧ e = clipEdgeQ e0 yLo yHi) ∨ (fillPred fr wPrev = true ∧ fillPred fr
    wCurr = false ∧ e = clipEdgeQ e0 yHi yLo)) := by
  unfold slabStepOpt at he
  cases hf : (up ++ dn).find? (fun z => decide (xAtYQ z.a z.b yMid = xm)) with
  | none => rw [hf] at he; exact nomatch he
  | some e0 =>
    rw [hf] at he; have hm := List.mem_of_find?_eq_some hf
    have hx : xAtYQ e0.a e0.b yMid = xm := of_decide_eq_true (by simpa using List.find?_some hf)
    cases hL : fillPred fr wPrev <;> cases hR : fillPred fr wCurr <;>
      rw [hL, hR] at he <;> dsimp only at he
    · exact nomatch he
    · exact ⟨e0, hm, hx, Or.inl ⟨rfl, rfl, List.mem_singleton.mp he⟩⟩
    · exact ⟨e0, hm, hx, Or.inr ⟨rfl, rfl, List.mem_singleton.mp he⟩⟩
    · exact nomatch he
theorem slabStepOpt_isClip {fr : FillRule} {up dn : List DirectedEdgeQ} {yLo yHi yMid xm :
    Rat} {wPrev wCurr : Int} {e : DirectedEdgeQ} (he : e ∈ (slabStepOpt fr up dn yLo yHi yMid xm
    wPrev wCurr).toList) : ∃ e0 ∈ up ++ dn, xAtYQ e0.a e0.b yMid = xm ∧ IsClipOf e e0 yLo yHi :=
    (slabStepOpt_some fr up dn yLo yHi yMid xm wPrev wCurr e he).elim fun e0 h =>
    ⟨e0, h.1, h.2.1, h.2.2.elim (fun p => Or.inl p.2.2) (fun p => Or.inr p.2.2)⟩
theorem slabSweepQ_mem_spec (fr : FillRule) (up dn : List DirectedEdgeQ) (yLo yHi yMid :
    Rat) (hyLt : yLo < yHi) (hspan : ∀ e ∈ up ++ dn, e.a.y ≠ e.b.y) : ∀ (wPrev : Int) (xs : List
    Rat), xs.Pairwise (· < ·) → (∀ e ∈ slabSweepQ fr up dn yLo yHi yMid wPrev xs, ∃ xm ∈ xs, ∃ e0 ∈
    up ++ dn, xAtYQ e0.a e0.b yMid = xm ∧ IsClipOf e e0 yLo yHi) ∧ (∀ e1 ∈ slabSweepQ fr up dn yLo
    yHi yMid wPrev xs, ∀ e2 ∈ slabSweepQ fr up dn yLo yHi yMid wPrev xs, xAtYQ e1.a e1.b yMid =
    xAtYQ e2.a e2.b yMid → e1 = e2) ∧ (slabSweepQ fr up dn yLo yHi yMid wPrev xs).Nodup := by
  have hneY : yLo ≠ yHi := fun h => Rat.lt_irrefl (h ▸ hyLt)
  intro wPrev xs; induction xs generalizing wPrev with
  | nil => intro _; exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h),
      List.nodup_nil⟩
  | cons xm rest ih =>
    intro hpw; have p := List.pairwise_cons.mp hpw; rw [slabSweepQ_cons]
    generalize slabStepW up dn yMid xm wPrev = wNext; have hrec := ih wNext p.2
    have hsub := opt_toList_nodup (slabStepOpt fr up dn yLo yHi yMid xm wPrev wNext)
    have hhead_x : ∀ e ∈ (slabStepOpt fr up dn yLo yHi yMid xm wPrev wNext).toList, xAtYQ e.a e.b
        yMid = xm := fun e he => by
      rcases slabStepOpt_isClip he with ⟨e0, he0, hx, hf⟩
      exact (xAtYQ_clip_dir yMid (hspan e0 he0) hneY hf).trans hx
    have htail_gt : ∀ e ∈ slabSweepQ fr up dn yLo yHi yMid wNext rest, xm < xAtYQ e.a e.b yMid :=
        fun e he => by
      rcases hrec.1 e he with ⟨x, hx, e0, he0, hx0, hf⟩
      rw [xAtYQ_clip_dir yMid (hspan e0 he0) hneY hf, hx0]; exact p.1 x hx
    exact ⟨fun e he => (List.mem_append.mp he).elim (fun hh => ⟨xm, List.mem_cons_self ..,
      slabStepOpt_isClip hh⟩) (fun ht => (hrec.1 e ht).elim fun x hx => ⟨x, List.mem_cons_of_mem _
      hx.1, hx.2⟩), fun e1 h1 e2 h2 hxeq => (List.mem_append.mp h1).elim (fun hh1 =>
      (List.mem_append.mp h2).elim (hsub.2 e1 hh1 e2) fun ht2 => absurd ((hhead_x e1 hh1 ▸ hxeq) ▸
      htail_gt e2 ht2) Rat.lt_irrefl) fun ht1 => (List.mem_append.mp h2).elim (fun hh2 => absurd
      ((hhead_x e2 hh2 ▸ hxeq.symm) ▸ htail_gt e1 ht1) Rat.lt_irrefl) fun ht2 => hrec.2.1 e1 ht1 e2
      ht2 hxeq, List.nodup_append.mpr ⟨hsub.1, hrec.2.2, fun e1 hh e2 ht heq => Rat.lt_irrefl
      (hhead_x e1 hh ▸ heq ▸ htail_gt e2 ht)⟩⟩
@[expose]
noncomputable def slabUpQ (es : List DirectedEdgeQ) (yLo yHi : Rat) : List DirectedEdgeQ :=
    es.filter fun e => decide (e.a.y ≤ yLo ∧ yHi ≤ e.b.y)
@[expose]
noncomputable def slabDnQ (es : List DirectedEdgeQ) (yLo yHi : Rat) : List DirectedEdgeQ :=
    es.filter fun e => decide (e.b.y ≤ yLo ∧ yHi ≤ e.a.y)
@[expose]
noncomputable def slabXsQ (up dn : List DirectedEdgeQ) (yMid : Rat) : List Rat := sortDedup
    (fun a b => decide (a < b)) ((up ++ dn).map fun e => xAtYQ e.a e.b yMid)
theorem slabEmitQ_eq (fr : FillRule) (es : List DirectedEdgeQ) (yLo yHi : Rat) : slabEmitQ
    fr es yLo yHi = slabSweepQ fr (slabUpQ es yLo yHi) (slabDnQ es yLo yHi) yLo yHi ((yLo + yHi) /
    2) 0 (slabXsQ (slabUpQ es yLo yHi) (slabDnQ es yLo yHi) ((yLo + yHi) / 2)) := by rfl
theorem slabUpDn_span (es : List DirectedEdgeQ) (yLo yHi : Rat) : ∀ x ∈ slabUpQ es yLo yHi
    ++ slabDnQ es yLo yHi, x ∈ es ∧ ((x.a.y ≤ yLo ∧ yHi ≤ x.b.y) ∨ (x.b.y ≤ yLo ∧ yHi ≤ x.a.y)) :=
    fun x hx => by
  unfold slabUpQ slabDnQ at hx
  simp only [List.mem_append, List.mem_filter, decide_eq_true_eq] at hx
  exact hx.elim (fun h => ⟨h.1, Or.inl h.2⟩) fun h => ⟨h.1, Or.inr h.2⟩
theorem slabEmitQ_spec (fr : FillRule) (es : List DirectedEdgeQ) (yLo yHi : Rat) (hyLt : yLo
    < yHi) : (∀ e ∈ slabEmitQ fr es yLo yHi, ∃ e0 ∈ es, ((e0.a.y ≤ yLo ∧ yHi ≤ e0.b.y) ∨ (e0.b.y ≤
    yLo ∧ yHi ≤ e0.a.y)) ∧ IsClipOf e e0 yLo yHi) ∧ (∀ e1 ∈ slabEmitQ fr es yLo yHi, ∀ e2 ∈
    slabEmitQ fr es yLo yHi, xAtYQ e1.a e1.b ((yLo + yHi) / 2) = xAtYQ e2.a e2.b ((yLo + yHi) / 2) →
    e1 = e2) ∧ (slabEmitQ fr es yLo yHi).Nodup := by
  rw [slabEmitQ_eq]
  have h := slabSweepQ_mem_spec fr (slabUpQ es yLo yHi) (slabDnQ es yLo yHi) yLo yHi ((yLo + yHi) /
    2) hyLt (fun x hx => span_nh hyLt (slabUpDn_span es yLo yHi x hx).2) 0 (slabXsQ (slabUpQ es yLo
    yHi) (slabDnQ es yLo yHi) ((yLo + yHi) / 2)) (sortDedup_rat_pairwise _)
  exact ⟨fun e he => (h.1 e he).elim fun _ h1 => h1.2.elim fun e0 he0 =>
    let sp := slabUpDn_span es yLo yHi e0 he0.1; ⟨e0, sp.1, sp.2, he0.2.2⟩, h.2.1, h.2.2⟩
theorem slabEmitQ_ends {fr : FillRule} {es : List DirectedEdgeQ} {a b : Rat} (hab : a < b)
    {e : DirectedEdgeQ} (he : e ∈ slabEmitQ fr es a b) : e.a ≠ e.b ∧ e.a.y ≠ e.b.y ∧ min e.a.y e.b.y
    = a ∧ max e.a.y e.b.y = b ∧ ((e.a.y = a ∧ e.b.y = b) ∨ (e.a.y = b ∧ e.b.y = a)) :=
    ((slabEmitQ_spec fr es a b hab).1 e he).elim fun _ h => isClipOf_ends hab h.2.2
theorem unionEdgesExactQ_slab {fr : FillRule} {es : List DirectedEdgeQ} {e : DirectedEdgeQ}
    (he : e ∈ unionEdgesExactQ fr es) : ∃ a b : Rat, (a, b) ∈ scanSlabsQ (scanYsQ es) ∧ e ∈
    slabEmitQ fr es a b ∧ a < b := by
  unfold unionEdgesExactQ at he
  rcases List.mem_flatMap.mp ((sortDedup_mem edgeQLt _ e).mp he) with ⟨s, hsl, hem⟩
  exact ⟨s.1, s.2, hsl, hem, (scanSlabsQ_mem_props (scanYsQ_pairwise es) s hsl).1⟩
/-- Exact-`ℚ` scanbeam `unionEdgesExactQ` output is unconditionally bridge-free! -/
theorem unionEdgesExactQ_noZeroWidthBridges (fr : FillRule) (es : List DirectedEdgeQ) :
    NoZeroWidthBridgesQ (unionEdgesExactQ fr es) := by
  have hpwY := scanYsQ_pairwise es
  have hends : ∀ {e}, e ∈ unionEdgesExactQ fr es → e.a ≠ e.b ∧ e.a.y ≠ e.b.y := fun he =>
    let ⟨_, _, _, hem, hab⟩ := unionEdgesExactQ_slab he
    ⟨(slabEmitQ_ends hab hem).1, (slabEmitQ_ends hab hem).2.1⟩
  refine ⟨fun _ he => (hends he).1, ?_, ?_⟩
  · intro e1 he1 e2 he2 hcan
    rcases unionEdgesExactQ_slab he1 with ⟨a1, b1, _, hem1, hy1⟩
    rcases unionEdgesExactQ_slab he2 with ⟨a2, b2, _, hem2, hy2⟩
    have hc := (canonSegQ_eq_iff e1 e2 (hends he1).1 (hends he2).1).mp hcan
    have hm1 := (slabEmitQ_ends hy1 hem1).2.2; have hm2 := (slabEmitQ_ends hy2 hem2).2.2
    have ⟨ha, hb⟩ : a1 = a2 ∧ b1 = b2 := hc.elim
      (fun h => by subst h; exact ⟨hm1.1.symm.trans hm2.1, hm1.2.1.symm.trans hm2.2.1⟩)
      fun hrev => by
        have hya : e1.a.y = e2.b.y := by rw [hrev]; rfl
        have hyb : e1.b.y = e2.a.y := by rw [hrev]; rfl
        rcases hm1.2.2 with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rcases hm2.2.2 with ⟨q1, q2⟩ | ⟨q1, q2⟩
        · rw [← p1, ← p2] at hy1; rw [← q1, ← q2, ← hya, ← hyb] at hy2
          exact absurd (rat_lt_trans hy1 hy2) Rat.lt_irrefl
        · exact ⟨p1.symm.trans (hya.trans q2), p2.symm.trans (hyb.trans q1)⟩
        · exact ⟨p2.symm.trans (hyb.trans q1), p1.symm.trans (hya.trans q2)⟩
        · rw [← p1, ← p2] at hy1; rw [← q1, ← q2, ← hya, ← hyb] at hy2
          exact absurd (rat_lt_trans hy1 hy2) Rat.lt_irrefl
    subst ha hb
    have hxeq : xAtYQ e1.a e1.b ((a1 + b1) / 2) = xAtYQ e2.a e2.b ((a1 + b1) / 2) := hc.elim (fun h
      => h ▸ rfl) fun hrev => hrev ▸ xAtYQ_symm (hends he2).2 _
    exact (slabEmitQ_spec fr es a1 b1 hy1).2.1 e1 hem1 e2 hem2 hxeq
  · intro e1 he1 e2 he2 hne12 p hp1; rw [Bool.eq_false_iff]; intro hp2
    rcases unionEdgesExactQ_slab he1 with ⟨a1, b1, hsl1, hem1, hy1⟩
    rcases unionEdgesExactQ_slab he2 with ⟨a2, b2, hsl2, hem2, hy2⟩
    have sp1 := (ptStrictOnSegQ_iff (hends he1).2 p).mp hp1
    have sp2 := (ptOnClosedSegQ_iff (hends he2).2 p).mp hp2
    have hm1 := (slabEmitQ_ends hy1 hem1).2.2; have hm2 := (slabEmitQ_ends hy2 hem2).2.2
    have p1_lo : a1 < p.y := hm1.1 ▸ sp1.1; have p1_hi : p.y < b1 := hm1.2.1 ▸ sp1.2.1
    have p2_lo : a2 ≤ p.y := hm2.1 ▸ sp2.1; have p2_hi : p.y ≤ b2 := hm2.2.1 ▸ sp2.2.1
    have hsl_eq : (a1, b1) = (a2, b2) := if h : (a1, b1) = (a2, b2) then h else (scanSlabsQ_disjoint
      hpwY _ hsl1 _ hsl2 h).elim (fun hle => absurd (rat_lt_of_lt_of_le p1_hi (Rat.le_trans hle
      p2_lo)) Rat.lt_irrefl) fun hle => absurd (rat_lt_of_le_of_lt (Rat.le_trans p2_hi hle) p1_lo)
      Rat.lt_irrefl
    injection hsl_eq with ha hb; subst ha hb
    have hneY : a1 ≠ b1 := fun h => Rat.lt_irrefl (h ▸ hy1)
    rcases (slabEmitQ_spec fr es a1 b1 hy1).1 e1 hem1 with ⟨e01, hm01, hs01, hf1⟩
    rcases (slabEmitQ_spec fr es a1 b1 hy1).1 e2 hem2 with ⟨e02, hm02, hs02, hf2⟩
    have hnh01 := span_nh hy1 hs01; have hnh02 := span_nh hy1 hs02
    have hxp : xAtYQ e01.a e01.b p.y = xAtYQ e02.a e02.b p.y := by
      rw [← xAtYQ_clip_dir p.y hnh01 hneY hf1, ← xAtYQ_clip_dir p.y hnh02 hneY hf2, ← sp1.2.2, ←
        sp2.2.2]
    have hmid := slab_collinear_of_eq_at es a1 b1 p.y hsl1 p1_lo p1_hi e01 e02 hm01 hm02 hs01 hs02
      hxp ((a1 + b1) / 2)
    rw [← xAtYQ_clip_dir _ hnh01 hneY hf1, ← xAtYQ_clip_dir _ hnh02 hneY hf2] at hmid
    exact hne12 ((slabEmitQ_spec fr es a1 b1 hy1).2.1 e1 hem1 e2 hem2 hmid)

theorem edgeWindQ_xAt (a b q : PtQ) :
    (a.y ≤ q.y → q.y < b.y → edgeWindQ a b q = if xAtYQ a b q.y < q.x then 1 else 0) ∧
    (b.y ≤ q.y → q.y < a.y → edgeWindQ a b q = if xAtYQ a b q.y < q.x then -1 else 0) ∧
    ((a.y ≤ q.y ∧ b.y ≤ q.y) ∨ (q.y < a.y ∧ q.y < b.y) → edgeWindQ a b q = 0) := by
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h => ?_⟩
  · have hlt := rat_lt_of_le_of_lt h1 h2
    have hdp := (Rat.lt_iff_sub_pos _ _).mp hlt
    have hnh : a.y ≠ b.y := fun he => Rat.lt_irrefl (he ▸ hlt)
    have hiff : crossPtQ a b q < 0 ↔ xAtYQ a b q.y < q.x := by
      rw [crossPtQ_eq_xAtYQ hnh q]
      refine ⟨fun hc => if hx : xAtYQ a b q.y < q.x then hx else absurd hc (Rat.not_lt.mpr
        (Rat.mul_nonneg (Rat.le_of_lt hdp) ((Rat.le_iff_sub_nonneg _ _).mp (Rat.not_lt.mp hx)))),
        fun hx => ?_⟩
      have hm := Rat.mul_pos hdp ((Rat.lt_iff_sub_pos _ _).mp hx)
      rw [Rat.lt_iff_sub_pos, Rat.sub_eq_add_neg 0, Rat.zero_add, ← Rat.mul_neg, r_neg_sub]
      exact hm
    unfold edgeWindQ; dsimp only; simp only [h1, h2, true_and, hiff, ↓reduceIte]
  · have hlt := rat_lt_of_le_of_lt h1 h2
    have hdp := (Rat.lt_iff_sub_pos _ _).mp hlt
    have hnh : a.y ≠ b.y := fun he => Rat.lt_irrefl (he ▸ hlt)
    have hid : crossPtQ a b q = (a.y - b.y) * (q.x - xAtYQ a b q.y) := by
      rw [crossPtQ_eq_xAtYQ hnh q, ← r_neg_sub a.y b.y, ← r_neg_sub q.x (xAtYQ a b q.y),
        Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    have hiff : crossPtQ a b q > 0 ↔ xAtYQ a b q.y < q.x := by
      rw [hid]
      refine ⟨fun hc => if hx : xAtYQ a b q.y < q.x then hx else ?_,
        fun hx => Rat.mul_pos hdp ((Rat.lt_iff_sub_pos _ _).mp hx)⟩
      have hm := Rat.mul_nonneg (Rat.le_of_lt hdp)
        ((Rat.le_iff_sub_nonneg _ _).mp (Rat.not_lt.mp hx))
      rw [← r_neg_sub (xAtYQ a b q.y) q.x, Rat.mul_neg] at hm
      exact absurd hc (Rat.not_lt.mpr ((Rat.le_iff_sub_nonneg _ _).mpr
        (by rw [Rat.sub_eq_add_neg 0, Rat.zero_add]; exact hm)))
    unfold edgeWindQ; dsimp only; simp only [Rat.not_le.mpr h2, h1, true_and, hiff, ↓reduceIte]
  · unfold edgeWindQ; dsimp only
    exact h.elim (fun p => by simp [p.1, Rat.not_lt.mpr p.2])
      fun p => by simp [Rat.not_le.mpr p.1, Rat.not_le.mpr p.2]

end

end LeanQbe.T.Examples.Clipper2.Proofs
