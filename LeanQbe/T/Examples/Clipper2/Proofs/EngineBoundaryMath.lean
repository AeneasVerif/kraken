/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.Engine
public import LeanQbe.T.Examples.Clipper2.Ref.EngineBoundary
public import LeanQbe.T.Examples.Clipper2.Proofs.EngineSweepBaseMath
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.EngineBoundaryMath: Machine-checked exact 4-operation
  Boolean scanbeam winding & boundary-integrity proofs for
  `LeanQbe.T.Examples.Clipper2.Ref.EngineBoundary`:
  1. `boolEdgesExactQ_winding_eq`: exact winding semantics across `union`, `intersection`,
     `difference`, `xor`, and `noClip` for all `FillRule`s.
  2. `boolEdgesExactQ_boundary_integrity`: `NoZeroWidthBridgesQ`, `NoCrossingOrTJunctionQ`,
     strict `{0, 1}` winding everywhere, and exact 1-pass canonical idempotence under re-union.
  (Companion algebraic, hot-pixel, and `PolyTree` theorems live in `EngineBoundaryPolyMath.lean`.)

  Pure Lean 4 (`Init` only), `0 omega`, `0 grind`, `0 sorry`, `0 native_decide`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Zero-`omega`, Zero-`grind` Private Micro-Helpers -/

private theorem fillPred_zero (fr : FillRule) : fillPred fr 0 = false := by cases fr <;> rfl
private theorem boolOp_false_false (ct : ClipType) : boolOp ct false false = false := by
  cases ct <;> rfl

private theorem rat_min_le_l (a b : Rat) : min a b ≤ a := by
  change (if a ≤ b then a else b) ≤ a
  exact if h : a ≤ b then ite_eq_left h ▸ Rat.le_refl
    else ite_eq_right h ▸ Rat.le_of_lt (Rat.not_le.mp h)

private theorem rat_min_le_r (a b : Rat) : min a b ≤ b := by
  change (if a ≤ b then a else b) ≤ b
  exact if h : a ≤ b then ite_eq_left h ▸ h else ite_eq_right h ▸ Rat.le_refl

private theorem rat_le_max_l (a b : Rat) : a ≤ max a b := by
  change a ≤ (if a ≤ b then b else a)
  exact if h : a ≤ b then ite_eq_left h ▸ h else ite_eq_right h ▸ Rat.le_refl

private theorem rat_le_max_r (a b : Rat) : b ≤ max a b := by
  change b ≤ (if a ≤ b then b else a)
  exact if h : a ≤ b then ite_eq_left h ▸ Rat.le_refl
    else ite_eq_right h ▸ Rat.le_of_lt (Rat.not_le.mp h)

private theorem int_add1_sub (a b : Int) : (a + 1) - b = 1 + (a - b) := by
  rw [Int.add_comm a 1, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc]

private theorem int_sub_add1 (a b : Int) : a - (b + 1) = -1 + (a - b) := by
  rw [Int.sub_eq_add_neg, Int.neg_add, Int.add_comm (-b) (-1), ← Int.add_assoc,
      Int.add_comm a (-1), Int.add_assoc, ← Int.sub_eq_add_neg]

private theorem ptQLt_props (a b c : PtQ) :
    ptQLt a a = false ∧
    (ptQLt a b = true → ptQLt b c = true → ptQLt a c = true) ∧
    (a = b ∨ ptQLt a b = true ∨ ptQLt b a = true) := by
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
        exact if hy : a.y < b.y then Or.inr (Or.inl (decide_eq_true (Or.inr ⟨hxe, hy⟩)))
          else if hy' : b.y < a.y then Or.inr (Or.inr (decide_eq_true (Or.inr ⟨hxe.symm, hy'⟩)))
          else Or.inl (by
            cases a; cases b; dsimp at hxe hy hy'; subst hxe
            exact congrArg _ (Rat.le_antisymm (Rat.not_lt.mp hy') (Rat.not_lt.mp hy)))

private theorem canonSegQ_eq_iff_priv (e1 e2 : DirectedEdgeQ)
    (h1 : e1.a ≠ e1.b) (h2 : e2.a ≠ e2.b) :
    canonSegQ e1 = canonSegQ e2 ↔ e1 = e2 ∨ e1 = e2.rev := by
  have hasym : ∀ p q, ptQLt p q = true → ptQLt q p = false := fun p q h =>
    Bool.eq_false_iff.mpr fun h' => by
      have hc := (ptQLt_props p q p).2.1 h h'; rw [(ptQLt_props p p p).1] at hc; cases hc
  have hspec : ∀ e : DirectedEdgeQ, e.a ≠ e.b →
      canonSegQ e.rev = canonSegQ e ∧ (canonSegQ e = e ∨ canonSegQ e = e.rev) := fun e hne => by
    unfold canonSegQ DirectedEdgeQ.rev; dsimp only
    rcases (ptQLt_props e.a e.b e.b).2.2 with he | hlt | hgt
    · exact absurd he hne
    · simp [hlt, hasym _ _ hlt]
    · simp [hgt, hasym _ _ hgt]
  refine ⟨fun hc => ?_, fun h => h.elim (fun h => h ▸ rfl) (fun h => h ▸ (hspec e2 h2).1)⟩
  rcases (hspec e1 h1).2 with h1a | h1b <;> rcases (hspec e2 h2).2 with h2a | h2b
  · exact Or.inl (h1a.symm.trans (hc.trans h2a))
  · exact Or.inr (h1a.symm.trans (hc.trans h2b))
  · right; rw [h1b, h2a] at hc; cases e1; cases e2; cases hc; rfl
  · left; rw [h1b, h2b] at hc; cases e1; cases e2; cases hc; rfl

private theorem r_strict_between_iff_priv {u v y : Rat} (hlo : min u v ≤ y) (hhi : y ≤ max u v) :
    (min u v < y ∧ y < max u v) ↔ (y ≠ u ∧ y ≠ v) := by
  by_cases h : u ≤ v
  · rw [rat_min_eq_left h] at hlo ⊢; rw [rat_max_eq_right h] at hhi ⊢
    exact ⟨fun p => ⟨fun e => Rat.lt_irrefl (e ▸ p.1), fun e => Rat.lt_irrefl (e ▸ p.2)⟩,
      fun p => ⟨rat_lt_of_le_ne hlo p.1.symm, rat_lt_of_le_ne hhi p.2⟩⟩
  · have h' := Rat.le_of_lt (Rat.not_le.mp h)
    rw [rat_min_eq_right h'] at hlo ⊢; rw [rat_max_eq_left h'] at hhi ⊢
    exact ⟨fun p => ⟨fun e => Rat.lt_irrefl (e ▸ p.2), fun e => Rat.lt_irrefl (e ▸ p.1)⟩,
      fun p => ⟨rat_lt_of_le_ne hlo p.2.symm, rat_lt_of_le_ne hhi p.1⟩⟩

private theorem ptStrictOnSegQ_iff_priv {a b : PtQ} (hnh : a.y ≠ b.y) (p : PtQ) :
    ptStrictOnSegQ p a b = true ↔ min a.y b.y < p.y ∧ p.y < max a.y b.y ∧ p.x = xAtYQ a b p.y := by
  unfold ptStrictOnSegQ; simp only [Bool.and_eq_true, bne_iff_ne, ptOnClosedSegQ_iff hnh]
  have hend_iff : ∀ (c : PtQ), xAtYQ a b c.y = c.x → p.x = xAtYQ a b p.y → (p ≠ c ↔ p.y ≠ c.y) :=
    fun c hcx hpx =>
      ⟨fun hne hy => hne (by
        have hx : p.x = c.x := by rw [hpx, hy, hcx]
        cases p; cases c; dsimp only at hx hy; subst hx hy; rfl),
       fun hny he => hny (congrArg PtQ.y he)⟩
  exact ⟨fun ⟨⟨hna, hnb⟩, hlo, hhi, hpx⟩ =>
      let hs := (r_strict_between_iff_priv hlo hhi).mpr
        ⟨(hend_iff a (xAtYQ_left a b) hpx).mp hna, (hend_iff b (xAtYQ_right hnh) hpx).mp hnb⟩
      ⟨hs.1, hs.2, hpx⟩,
    fun ⟨hlo, hhi, hpx⟩ =>
      let hs := (r_strict_between_iff_priv (Rat.le_of_lt hlo) (Rat.le_of_lt hhi)).mp ⟨hlo, hhi⟩
      ⟨⟨(hend_iff a (xAtYQ_left a b) hpx).mpr hs.1, (hend_iff b (xAtYQ_right hnh) hpx).mpr hs.2⟩,
       Rat.le_of_lt hlo, Rat.le_of_lt hhi, hpx⟩⟩

private theorem ptOnClosedSegQ_ends (a b : PtQ) :
    ptOnClosedSegQ a a b = true ∧ ptOnClosedSegQ b a b = true := by
  unfold ptOnClosedSegQ crossPtQ
  refine ⟨decide_eq_true ?_, decide_eq_true ?_⟩
  · exact ⟨by simp [Rat.sub_self],
      rat_min_le_l _ _, rat_le_max_l _ _, rat_min_le_l _ _, rat_le_max_l _ _⟩
  · exact ⟨by rw [Rat.mul_comm (b.y - a.y), Rat.sub_self],
      rat_min_le_r _ _, rat_le_max_r _ _, rat_min_le_r _ _, rat_le_max_r _ _⟩

private theorem noZeroWidthBridges_to_noCrossingOrTJunction (es : List DirectedEdgeQ)
    (h : NoZeroWidthBridgesQ es) : NoCrossingOrTJunctionQ es := by
  refine ⟨h.1, h.2.1, h.2.2, fun e1 he1 e2 he2 hne => ⟨?_, ?_⟩⟩
  · rintro ⟨p, hp1, hp2⟩
    unfold ptStrictOnSegQ at hp2; simp only [Bool.and_eq_true] at hp2
    have hf := h.2.2 e1 he1 e2 he2 hne p hp1; rw [hp2.2] at hf; cases hf
  · rintro (ha | hb)
    · have hf := h.2.2 e1 he1 e2 he2 hne e2.a ha
      rw [(ptOnClosedSegQ_ends e2.a e2.b).1] at hf; cases hf
    · have hf := h.2.2 e1 he1 e2 he2 hne e2.b hb
      rw [(ptOnClosedSegQ_ends e2.a e2.b).2] at hf; cases hf

private theorem isClipOf_ends_priv {e e0 : DirectedEdgeQ} {a b : Rat}
    (hab : a < b) (hf : IsClipOf e e0 a b) :
    e.a ≠ e.b ∧ e.a.y ≠ e.b.y ∧ min e.a.y e.b.y = a ∧ max e.a.y e.b.y = b ∧
    ((e.a.y = a ∧ e.b.y = b) ∨ (e.a.y = b ∧ e.b.y = a)) := by
  have hle := Rat.le_of_lt hab
  refine hf.elim (fun h => ?_) (fun h => ?_) <;> (subst h; unfold clipEdgeQ; dsimp only)
  · exact ⟨fun h => Rat.lt_irrefl (by have hy := congrArg PtQ.y h; dsimp at hy; rwa [hy] at hab),
      fun h => Rat.lt_irrefl (h ▸ hab), rat_min_eq_left hle, rat_max_eq_right hle,
      Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨fun h => Rat.lt_irrefl (by have hy := congrArg PtQ.y h; dsimp at hy; rwa [hy] at hab),
      fun h => Rat.lt_irrefl (h ▸ hab), rat_min_eq_right hle, rat_max_eq_left hle,
      Or.inr ⟨rfl, rfl⟩⟩

private theorem insertSortedDedup_mem_priv {α : Type} [DecidableEq α] (lt : α → α → Bool)
    (x : α) (xs : List α) : ∀ y, y ∈ insertSortedDedup lt x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => intro y; simp [insertSortedDedup]
  | cons z zs ih =>
    intro y
    change y ∈ (if x == z then z :: zs else if lt x z then x :: z :: zs
      else z :: insertSortedDedup lt x zs) ↔ _
    by_cases hxz : x = z
    · subst hxz; simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim Or.inl id⟩
    · simp only [beq_false_of_ne hxz, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : lt x z = true
      · simp only [hlt, ↓reduceIte, List.mem_cons]
      · simp only [Bool.eq_false_iff.mpr hlt, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
        exact ⟨fun h => h.elim (Or.inr ∘ Or.inl) fun h' => h'.elim Or.inl (Or.inr ∘ Or.inr),
               fun h => h.elim (Or.inr ∘ Or.inl) fun h' => h'.elim Or.inl (Or.inr ∘ Or.inr)⟩

private theorem sortDedup_edgeQ_nodup_priv (es : List DirectedEdgeQ) :
    (sortDedup edgeQLt es).Nodup := by
  have hins : ∀ (x : DirectedEdgeQ) (l : List DirectedEdgeQ),
      l.Pairwise (fun a b => edgeQLt a b = true) →
      (insertSortedDedup edgeQLt x l).Pairwise (fun a b => edgeQLt a b = true) := fun x l => by
    induction l with
    | nil => intro _; exact List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
    | cons z zs ih =>
      intro hl; have p := List.pairwise_cons.mp hl
      change (if x == z then z :: zs else if edgeQLt x z then x :: z :: zs
        else z :: insertSortedDedup edgeQLt x zs).Pairwise _
      by_cases hxz : x = z
      · subst hxz; simpa using hl
      · simp only [beq_false_of_ne hxz, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : edgeQLt x z = true
        · simp only [hlt, ↓reduceIte]
          exact List.Pairwise.cons (fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ hlt)
            fun hm => (edgeQLt_spec x z w).2.1 hlt (p.1 w hm)) hl
        · have hzx : edgeQLt z x = true := (edgeQLt_spec x z z).2.2.elim
            (fun h => absurd h hxz) fun h => h.elim (fun h' => absurd h' hlt) id
          simp only [Bool.eq_false_iff.mpr hlt, Bool.false_eq_true, ↓reduceIte]
          exact List.Pairwise.cons (fun w hw =>
            ((insertSortedDedup_mem_priv edgeQLt x zs w).mp hw).elim (fun h => h ▸ hzx) (p.1 w))
            (ih p.2)
  have hgen : ∀ (l acc : List DirectedEdgeQ), acc.Pairwise (fun a b => edgeQLt a b = true) →
      (l.foldl (fun a x => insertSortedDedup edgeQLt x a) acc).Pairwise
        (fun a b => edgeQLt a b = true) := fun l => by
    induction l with
    | nil => exact fun _ h => h
    | cons x _ ih => exact fun acc h => ih _ (hins x acc h)
  exact List.Pairwise.imp (by
    intro a b h heq; subst heq; rw [(edgeQLt_spec a a a).1] at h; cases h)
    (hgen es [] List.Pairwise.nil)

private theorem pairwise_head_last_bounds_priv {l : List Rat} {a z : Rat}
    (hpw : l.Pairwise (· < ·)) (ha : l.head? = some a) (hz : l.getLast? = some z) :
    ∀ y ∈ l, a ≤ y ∧ y ≤ z := by
  induction l generalizing a with
  | nil => exact nomatch ha
  | cons x xs ihl =>
    injection ha with eax; subst eax; have p := List.pairwise_cons.mp hpw
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hz; subst hz
      exact fun y hy => let ey := List.mem_singleton.mp hy; ⟨ey ▸ Rat.le_refl, ey ▸ Rat.le_refl⟩
    | cons x2 xs2 =>
      have hz' : (x2 :: xs2).getLast? = some z := by simpa using hz
      exact fun y hy => (List.mem_cons.mp hy).elim
        (fun ey => ⟨ey ▸ Rat.le_refl, ey ▸ Rat.le_trans
          (Rat.le_of_lt (p.1 x2 (List.mem_cons_self ..)))
          (ihl p.2 rfl hz' x2 (List.mem_cons_self ..)).2⟩)
        fun hm => ⟨Rat.le_of_lt (p.1 y hm), (ihl p.2 rfl hz' y hm).2⟩

private theorem opt_toList_nodup_priv {α : Type} (o : Option α) :
    o.toList.Nodup ∧ ∀ a ∈ o.toList, ∀ b ∈ o.toList, a = b := by
  cases o with
  | none => exact ⟨List.nodup_nil, fun _ h => (nomatch h)⟩
  | some x => exact ⟨List.nodup_cons.mpr ⟨fun h => (nomatch h), List.nodup_nil⟩,
      fun _ ha _ hb => (List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm⟩

private theorem segIntersectPtQ_sound_priv {e1 e2 : DirectedEdgeQ} {p : PtQ}
    (hnh1 : e1.a.y ≠ e1.b.y) (hnh2 : e2.a.y ≠ e2.b.y)
    (hint : segIntersectPtQ e1 e2 = some p) :
    ptOnClosedSegQ p e1.a e1.b = true ∧ ptOnClosedSegQ p e2.a e2.b = true ∧ e1 ≠ e2 := by
  have hdy1 := r_sub_ne_zero hnh1.symm; have hdy2 := r_sub_ne_zero hnh2.symm
  unfold segIntersectPtQ at hint; dsimp only at hint
  by_cases hd0 : ((e1.b.y - e1.a.y) * (e2.b.x - e2.a.x) -
      (e2.b.y - e2.a.y) * (e1.b.x - e1.a.x)) == 0
  · rw [ite_eq_left hd0] at hint; cases hint
  · rw [ite_eq_right hd0] at hint
    have hdet : (e1.b.y - e1.a.y) * (e2.b.x - e2.a.x) -
        (e2.b.y - e2.a.y) * (e1.b.x - e1.a.x) ≠ 0 := fun h => hd0 (beq_iff_eq.mpr h)
    have cr := cramer_eval_eq e1.a.x e1.a.y (e1.b.x - e1.a.x) (e1.b.y - e1.a.y)
      e2.a.x e2.a.y (e2.b.x - e2.a.x) (e2.b.y - e2.a.y) hdet
    dsimp only at cr
    generalize ((e1.a.x - e2.a.x) * (e2.b.y - e2.a.y) -
      (e1.a.y - e2.a.y) * (e2.b.x - e2.a.x)) / _ = t1 at hint cr
    generalize ((e1.a.x - e2.a.x) * (e1.b.y - e1.a.y) -
      (e1.a.y - e2.a.y) * (e1.b.x - e1.a.x)) / _ = t2 at hint cr
    by_cases hb : (decide (0 ≤ t1) && decide (t1 ≤ 1) && decide (0 ≤ t2) && decide (t2 ≤ 1)) = true
    · rw [ite_eq_left hb] at hint; injection hint with hp; subst hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      have hb1 := rat_lerp_bounds e1.a.y e1.b.y t1 hb.1.1.1 hb.1.1.2
      have hb2 := rat_lerp_bounds e2.a.y e2.b.y t2 hb.1.2 hb.2
      have hx_at : ∀ (a b : PtQ) (t : Rat), b.y - a.y ≠ 0 →
          a.x + t * (b.x - a.x) = xAtYQ a b (a.y + t * (b.y - a.y)) := fun a b t hdy => by
        unfold xAtYQ; rw [Rat.add_comm a.y, r_add_sub_cancel, Rat.mul_assoc t,
          Rat.mul_comm (b.y - a.y), ← Rat.mul_assoc t, r_mul_div_cancel hdy]
      exact ⟨(ptOnClosedSegQ_iff hnh1 _).mpr ⟨hb1.1, hb1.2, hx_at e1.a e1.b t1 hdy1⟩,
        (ptOnClosedSegQ_iff hnh2 _).mpr ⟨cr.2.symm ▸ hb2.1, cr.2.symm ▸ hb2.2,
          by dsimp only; rw [cr.1, cr.2]; exact hx_at e2.a e2.b t2 hdy2⟩,
        fun h => hdet (h ▸ Rat.sub_self)⟩
    · rw [ite_eq_right hb] at hint; cases hint

private theorem countP_uniq_one_priv (l : List DirectedEdgeQ) (e : DirectedEdgeQ)
    (yMid xm : Rat) (hnd : l.Nodup) (hm : e ∈ l) (hx : xAtYQ e.a e.b yMid = xm)
    (hu : ∀ e' ∈ l, xAtYQ e'.a e'.b yMid = xm → e' = e) :
    l.countP (fun x => decide (xAtYQ x.a x.b yMid = xm)) = 1 := by
  induction l with
  | nil => exact nomatch hm
  | cons y ys ihl =>
    have p := List.nodup_cons.mp hnd; simp only [List.countP_cons]
    refine (List.mem_cons.mp hm).elim (fun hey => ?_) (fun hmt => ?_)
    · subst hey; simp [hx, List.countP_eq_zero.mpr fun z hz hd =>
        p.1 ((hu z (List.mem_cons_of_mem _ hz) (of_decide_eq_true hd)) ▸ hz)]
    · simp [show xAtYQ y.a y.b yMid ≠ xm from
          fun h => p.1 ((hu y (List.mem_cons_self ..) h) ▸ hmt),
        ihl p.2 hmt fun z hz => hu z (List.mem_cons_of_mem _ hz)]

/-! ## 1. Two-Channel Boolean Scanbeam Slab Foundation & `boolEdgesExactQ_winding_eq` -/

private noncomputable def boolStepW (up dn : List DirectedEdgeQ) (yMid xm : Rat)
    (wPrev : Int) : Int :=
  wPrev + (up.countP fun e => decide (xAtYQ e.a e.b yMid = xm)) -
    (dn.countP fun e => decide (xAtYQ e.a e.b yMid = xm))

private noncomputable def boolStepOpt (ct : ClipType) (fr : FillRule)
    (all : List DirectedEdgeQ) (yLo yHi yMid xm : Rat)
    (wSPrev wCPrev wSCurr wCCurr : Int) : Option DirectedEdgeQ :=
  match all.find? fun e => decide (xAtYQ e.a e.b yMid = xm) with
  | none => none
  | some e =>
    let inL := boolOp ct (fillPred fr wSPrev) (fillPred fr wCPrev)
    let inR := boolOp ct (fillPred fr wSCurr) (fillPred fr wCCurr)
    if !inL && inR then some (clipEdgeQ e yLo yHi)
    else if inL && !inR then some (clipEdgeQ e yHi yLo)
    else none

private theorem boolSlabSweepQ_cons (ct : ClipType) (fr : FillRule)
    (upS dnS upC dnC : List DirectedEdgeQ) (yLo yHi yMid : Rat)
    (wSPrev wCPrev : Int) (xm : Rat) (rest : List Rat) :
    boolSlabSweepQ ct fr upS dnS upC dnC yLo yHi yMid wSPrev wCPrev (xm :: rest) =
      (boolStepOpt ct fr (upS ++ dnS ++ upC ++ dnC) yLo yHi yMid xm wSPrev wCPrev
        (boolStepW upS dnS yMid xm wSPrev) (boolStepW upC dnC yMid xm wCPrev)).toList ++
      boolSlabSweepQ ct fr upS dnS upC dnC yLo yHi yMid
        (boolStepW upS dnS yMid xm wSPrev) (boolStepW upC dnC yMid xm wCPrev) rest := by
  change (match (upS ++ dnS ++ upC ++ dnC).find? fun e => decide (xAtYQ e.a e.b yMid = xm) with
    | none => []
    | some e =>
      let inL := boolOp ct (fillPred fr wSPrev) (fillPred fr wCPrev)
      let inR := boolOp ct (fillPred fr (boolStepW upS dnS yMid xm wSPrev))
                           (fillPred fr (boolStepW upC dnC yMid xm wCPrev))
      if !inL && inR then [clipEdgeQ e yLo yHi]
      else if inL && !inR then [clipEdgeQ e yHi yLo]
      else []) ++ _ = _
  unfold boolStepOpt clipEdgeQ
  cases (upS ++ dnS ++ upC ++ dnC).find? fun e => decide (xAtYQ e.a e.b yMid = xm) with
  | none => rfl
  | some e =>
    cases boolOp ct (fillPred fr wSPrev) (fillPred fr wCPrev) <;>
    cases boolOp ct (fillPred fr (boolStepW upS dnS yMid xm wSPrev))
                    (fillPred fr (boolStepW upC dnC yMid xm wCPrev)) <;> rfl

private theorem boolStepOpt_some (ct : ClipType) (fr : FillRule)
    (all : List DirectedEdgeQ) (yLo yHi yMid xm : Rat)
    (wSPrev wCPrev wSCurr wCCurr : Int) (e : DirectedEdgeQ)
    (he : e ∈ (boolStepOpt ct fr all yLo yHi yMid xm wSPrev wCPrev wSCurr wCCurr).toList) :
    ∃ e0 ∈ all, xAtYQ e0.a e0.b yMid = xm ∧
      ((boolOp ct (fillPred fr wSPrev) (fillPred fr wCPrev) = false ∧
        boolOp ct (fillPred fr wSCurr) (fillPred fr wCCurr) = true ∧ e = clipEdgeQ e0 yLo yHi) ∨
       (boolOp ct (fillPred fr wSPrev) (fillPred fr wCPrev) = true ∧
        boolOp ct (fillPred fr wSCurr) (fillPred fr wCCurr) = false ∧
        e = clipEdgeQ e0 yHi yLo)) := by
  unfold boolStepOpt at he
  cases hf : all.find? (fun z => decide (xAtYQ z.a z.b yMid = xm)) with
  | none => rw [hf] at he; exact nomatch he
  | some e0 =>
    rw [hf] at he; have hm := List.mem_of_find?_eq_some hf
    have hx : xAtYQ e0.a e0.b yMid = xm := of_decide_eq_true (by simpa using List.find?_some hf)
    dsimp only at he
    cases hL : boolOp ct (fillPred fr wSPrev) (fillPred fr wCPrev) <;>
    cases hR : boolOp ct (fillPred fr wSCurr) (fillPred fr wCCurr) <;>
      rw [hL, hR] at he
    · exact nomatch he
    · exact ⟨e0, hm, hx, Or.inl ⟨rfl, rfl, List.mem_singleton.mp he⟩⟩
    · exact ⟨e0, hm, hx, Or.inr ⟨rfl, rfl, List.mem_singleton.mp he⟩⟩
    · exact nomatch he

private theorem boolStepOpt_isClip {ct : ClipType} {fr : FillRule}
    {all : List DirectedEdgeQ} {yLo yHi yMid xm : Rat}
    {wSPrev wCPrev wSCurr wCCurr : Int} {e : DirectedEdgeQ}
    (he : e ∈ (boolStepOpt ct fr all yLo yHi yMid xm wSPrev wCPrev wSCurr wCCurr).toList) :
    ∃ e0 ∈ all, xAtYQ e0.a e0.b yMid = xm ∧ IsClipOf e e0 yLo yHi :=
  (boolStepOpt_some ct fr all yLo yHi yMid xm wSPrev wCPrev wSCurr wCCurr e he).elim
    fun e0 h => ⟨e0, h.1, h.2.1, h.2.2.elim (fun p => Or.inl p.2.2) (fun p => Or.inr p.2.2)⟩

private theorem boolSlabSweepQ_mem_spec (ct : ClipType) (fr : FillRule)
    (upS dnS upC dnC : List DirectedEdgeQ) (yLo yHi yMid : Rat) (hyLt : yLo < yHi)
    (hspan : ∀ e ∈ upS ++ dnS ++ upC ++ dnC, e.a.y ≠ e.b.y) :
    ∀ (wSPrev wCPrev : Int) (xs : List Rat), xs.Pairwise (· < ·) →
      (∀ e ∈ boolSlabSweepQ ct fr upS dnS upC dnC yLo yHi yMid wSPrev wCPrev xs,
        ∃ xm ∈ xs, ∃ e0 ∈ upS ++ dnS ++ upC ++ dnC,
          xAtYQ e0.a e0.b yMid = xm ∧ IsClipOf e e0 yLo yHi) ∧
      (∀ e1 ∈ boolSlabSweepQ ct fr upS dnS upC dnC yLo yHi yMid wSPrev wCPrev xs,
       ∀ e2 ∈ boolSlabSweepQ ct fr upS dnS upC dnC yLo yHi yMid wSPrev wCPrev xs,
        xAtYQ e1.a e1.b yMid = xAtYQ e2.a e2.b yMid → e1 = e2) ∧
      (boolSlabSweepQ ct fr upS dnS upC dnC yLo yHi yMid wSPrev wCPrev xs).Nodup := by
  have hneY : yLo ≠ yHi := fun h => Rat.lt_irrefl (h ▸ hyLt)
  intro wSPrev wCPrev xs
  induction xs generalizing wSPrev wCPrev with
  | nil => intro _; exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), List.nodup_nil⟩
  | cons xm rest ih =>
    intro hpw; have p := List.pairwise_cons.mp hpw; rw [boolSlabSweepQ_cons]
    generalize boolStepW upS dnS yMid xm wSPrev = wSN
    generalize boolStepW upC dnC yMid xm wCPrev = wCN
    have hrec := ih wSN wCN p.2
    have hsub := opt_toList_nodup_priv
      (boolStepOpt ct fr (upS ++ dnS ++ upC ++ dnC) yLo yHi yMid xm wSPrev wCPrev wSN wCN)
    have hhead_x : ∀ e ∈ (boolStepOpt ct fr (upS ++ dnS ++ upC ++ dnC) yLo yHi yMid xm
        wSPrev wCPrev wSN wCN).toList, xAtYQ e.a e.b yMid = xm := fun e he => by
      rcases boolStepOpt_isClip he with ⟨e0, he0, hx, hf⟩
      exact (xAtYQ_clip_dir yMid (hspan e0 he0) hneY hf).trans hx
    have htail_gt : ∀ e ∈ boolSlabSweepQ ct fr upS dnS upC dnC yLo yHi yMid wSN wCN rest,
        xm < xAtYQ e.a e.b yMid := fun e he => by
      rcases hrec.1 e he with ⟨x, hx, e0, he0, hx0, hf⟩
      rw [xAtYQ_clip_dir yMid (hspan e0 he0) hneY hf, hx0]; exact p.1 x hx
    exact ⟨fun e he => (List.mem_append.mp he).elim
        (fun hh => ⟨xm, List.mem_cons_self .., boolStepOpt_isClip hh⟩)
        (fun ht => (hrec.1 e ht).elim fun x hx => ⟨x, List.mem_cons_of_mem _ hx.1, hx.2⟩),
      fun e1 h1 e2 h2 hxeq => (List.mem_append.mp h1).elim
        (fun hh1 => (List.mem_append.mp h2).elim (hsub.2 e1 hh1 e2) fun ht2 =>
          absurd ((hhead_x e1 hh1 ▸ hxeq) ▸ htail_gt e2 ht2) Rat.lt_irrefl)
        (fun ht1 => (List.mem_append.mp h2).elim
          (fun hh2 => absurd ((hhead_x e2 hh2 ▸ hxeq.symm) ▸ htail_gt e1 ht1) Rat.lt_irrefl)
          fun ht2 => hrec.2.1 e1 ht1 e2 ht2 hxeq),
      List.nodup_append.mpr ⟨hsub.1, hrec.2.2, fun e1 hh e2 ht heq =>
        Rat.lt_irrefl (hhead_x e1 hh ▸ heq ▸ htail_gt e2 ht)⟩⟩

private theorem boolSlabAll_span (esSubj esClip : List DirectedEdgeQ) (yLo yHi : Rat) :
    let all := slabUpQ esSubj yLo yHi ++ slabDnQ esSubj yLo yHi ++
               slabUpQ esClip yLo yHi ++ slabDnQ esClip yLo yHi
    ∀ x ∈ all, x ∈ esSubj ++ esClip ∧
      ((x.a.y ≤ yLo ∧ yHi ≤ x.b.y) ∨ (x.b.y ≤ yLo ∧ yHi ≤ x.a.y)) := by
  intro all x hx
  rcases List.mem_append.mp hx with h123 | h4
  · rcases List.mem_append.mp h123 with h12 | h3
    · have sp := slabUpDn_span esSubj yLo yHi x h12
      exact ⟨List.mem_append_left _ sp.1, sp.2⟩
    · have sp := slabUpDn_span esClip yLo yHi x (List.mem_append_left _ h3)
      exact ⟨List.mem_append_right _ sp.1, sp.2⟩
  · have sp := slabUpDn_span esClip yLo yHi x (List.mem_append_right _ h4)
    exact ⟨List.mem_append_right _ sp.1, sp.2⟩

private theorem boolSlabEmitQ_eq (ct : ClipType) (fr : FillRule)
    (esSubj esClip : List DirectedEdgeQ) (yLo yHi : Rat) :
    boolSlabEmitQ ct fr esSubj esClip yLo yHi =
      let yMid := (yLo + yHi) / 2
      let upS := slabUpQ esSubj yLo yHi; let dnS := slabDnQ esSubj yLo yHi
      let upC := slabUpQ esClip yLo yHi; let dnC := slabDnQ esClip yLo yHi
      let all := upS ++ dnS ++ upC ++ dnC
      let xs := sortDedup (fun a b => decide (a < b)) (all.map fun e => xAtYQ e.a e.b yMid)
      boolSlabSweepQ ct fr upS dnS upC dnC yLo yHi yMid 0 0 xs := rfl

private theorem boolSlabEmitQ_spec (ct : ClipType) (fr : FillRule)
    (esSubj esClip : List DirectedEdgeQ) (yLo yHi : Rat) (hyLt : yLo < yHi) :
    (∀ e ∈ boolSlabEmitQ ct fr esSubj esClip yLo yHi,
      ∃ e0 ∈ esSubj ++ esClip,
        ((e0.a.y ≤ yLo ∧ yHi ≤ e0.b.y) ∨ (e0.b.y ≤ yLo ∧ yHi ≤ e0.a.y)) ∧
        IsClipOf e e0 yLo yHi) ∧
    (∀ e1 ∈ boolSlabEmitQ ct fr esSubj esClip yLo yHi,
     ∀ e2 ∈ boolSlabEmitQ ct fr esSubj esClip yLo yHi,
      xAtYQ e1.a e1.b ((yLo + yHi) / 2) = xAtYQ e2.a e2.b ((yLo + yHi) / 2) → e1 = e2) ∧
    (boolSlabEmitQ ct fr esSubj esClip yLo yHi).Nodup := by
  rw [boolSlabEmitQ_eq]
  let yMid := (yLo + yHi) / 2
  let upS := slabUpQ esSubj yLo yHi; let dnS := slabDnQ esSubj yLo yHi
  let upC := slabUpQ esClip yLo yHi; let dnC := slabDnQ esClip yLo yHi
  let xs := sortDedup (fun a b => decide (a < b))
    ((upS ++ dnS ++ upC ++ dnC).map fun e => xAtYQ e.a e.b yMid)
  have hsp := boolSlabAll_span esSubj esClip yLo yHi
  have h := boolSlabSweepQ_mem_spec ct fr upS dnS upC dnC yLo yHi yMid hyLt
    (fun x hx => span_nh hyLt (hsp x hx).2) 0 0 xs (sortDedup_rat_pairwise _)
  exact ⟨fun e he => (h.1 e he).elim fun _ h1 => h1.2.elim fun e0 he0 =>
    let sp := hsp e0 he0.1; ⟨e0, sp.1, sp.2, he0.2.2⟩, h.2.1, h.2.2⟩

private theorem boolSlabEmitQ_ends {ct : ClipType} {fr : FillRule}
    {esSubj esClip : List DirectedEdgeQ} {a b : Rat} (hab : a < b) {e : DirectedEdgeQ}
    (he : e ∈ boolSlabEmitQ ct fr esSubj esClip a b) :
    e.a ≠ e.b ∧ e.a.y ≠ e.b.y ∧ min e.a.y e.b.y = a ∧ max e.a.y e.b.y = b ∧
    ((e.a.y = a ∧ e.b.y = b) ∨ (e.a.y = b ∧ e.b.y = a)) :=
  ((boolSlabEmitQ_spec ct fr esSubj esClip a b hab).1 e he).elim fun _ h =>
    isClipOf_ends_priv hab h.2.2

private theorem boolEdgesExactQ_nodup (ct : ClipType) (fr : FillRule)
    (esSubj esClip : List DirectedEdgeQ) : (boolEdgesExactQ ct fr esSubj esClip).Nodup :=
  sortDedup_edgeQ_nodup_priv _

private theorem boolEdgesExactQ_slab {ct : ClipType} {fr : FillRule}
    {esSubj esClip : List DirectedEdgeQ} {e : DirectedEdgeQ}
    (he : e ∈ boolEdgesExactQ ct fr esSubj esClip) :
    ∃ a b : Rat, (a, b) ∈ scanSlabsQ (scanYsQ (esSubj ++ esClip)) ∧
      e ∈ boolSlabEmitQ ct fr esSubj esClip a b ∧ a < b := by
  unfold boolEdgesExactQ at he
  rcases List.mem_flatMap.mp ((sortDedup_mem edgeQLt _ e).mp he) with ⟨s, hsl, hem⟩
  exact ⟨s.1, s.2, hsl, hem, (scanSlabsQ_mem_props (scanYsQ_pairwise _) s hsl).1⟩

private theorem boolStepOpt_wind (ct : ClipType) (fr : FillRule)
    (all : List DirectedEdgeQ) (yLo yHi yMid xm : Rat) (q : PtQ)
    (wSPrev wCPrev wSCurr wCCurr : Int) (hyLo : yLo ≤ q.y) (hyHi : q.y < yHi)
    (hspan : ∀ x ∈ all, x.a.y ≠ x.b.y) (e0 : DirectedEdgeQ)
    (hf : all.find? (fun e => decide (xAtYQ e.a e.b yMid = xm)) = some e0) :
    totalWindingEdgesQ
      (boolStepOpt ct fr all yLo yHi yMid xm wSPrev wCPrev wSCurr wCCurr).toList q =
      if xAtYQ e0.a e0.b q.y < q.x then
        (if boolOp ct (fillPred fr wSCurr) (fillPred fr wCCurr) then 1 else 0) -
        (if boolOp ct (fillPred fr wSPrev) (fillPred fr wCPrev) then 1 else 0)
      else 0 := by
  have hneY : yLo ≠ yHi := fun h => Rat.lt_irrefl (rat_lt_of_le_of_lt hyLo (h ▸ hyHi))
  have hnh := hspan e0 (List.mem_of_find?_eq_some hf)
  unfold boolStepOpt; rw [hf]; dsimp only
  have hwu : totalWindingEdgesQ [clipEdgeQ e0 yLo yHi] q =
      if xAtYQ e0.a e0.b q.y < q.x then 1 else 0 := by
    unfold clipEdgeQ
    rw [totalWindingEdgesQ_cons, (edgeWindQ_xAt _ _ q).1 hyLo hyHi,
      xAtYQ_clip e0.a e0.b yLo yHi q.y hnh hneY]; exact Int.add_zero _
  have hwd : totalWindingEdgesQ [clipEdgeQ e0 yHi yLo] q =
      if xAtYQ e0.a e0.b q.y < q.x then -1 else 0 := by
    unfold clipEdgeQ
    rw [totalWindingEdgesQ_cons, (edgeWindQ_xAt _ _ q).2.1 hyLo hyHi,
      xAtYQ_symm hneY, xAtYQ_clip e0.a e0.b yLo yHi q.y hnh hneY]; exact Int.add_zero _
  have h0 : totalWindingEdgesQ [] q = 0 := rfl
  generalize boolOp ct (fillPred fr wSPrev) (fillPred fr wCPrev) = bL
  generalize boolOp ct (fillPred fr wSCurr) (fillPred fr wCCurr) = bR
  by_cases hx : xAtYQ e0.a e0.b q.y < q.x
  · rw [ite_eq_left hx]
    cases bL <;> cases bR
    · exact h0
    · change totalWindingEdgesQ [clipEdgeQ e0 yLo yHi] q = _; rw [hwu, ite_eq_left hx]; rfl
    · change totalWindingEdgesQ [clipEdgeQ e0 yHi yLo] q = _; rw [hwd, ite_eq_left hx]; rfl
    · exact h0
  · rw [ite_eq_right hx]
    cases bL <;> cases bR
    · exact h0
    · change totalWindingEdgesQ [clipEdgeQ e0 yLo yHi] q = _; rw [hwu, ite_eq_right hx]
    · change totalWindingEdgesQ [clipEdgeQ e0 yHi yLo] q = _; rw [hwd, ite_eq_right hx]
    · exact h0

private theorem winding_slab_decomp_priv (l : List DirectedEdgeQ) (scanY : List Rat)
    (yLo yHi : Rat) (q : PtQ) (hyLt : yLo < yHi) (hyLo : yLo ≤ q.y) (hyHi : q.y < yHi)
    (hle_y : ∀ y ∈ scanY, y ≤ yLo ∨ yHi ≤ y)
    (hall : ∀ e ∈ l, e.a.y ∈ scanY ∧ e.b.y ∈ scanY) :
    totalWindingEdgesQ l q =
      ((l.filter fun e => decide (e.a.y ≤ yLo ∧ yHi ≤ e.b.y)).countP
        (fun e => decide (xAtYQ e.a e.b q.y < q.x)) : Int) -
      ((l.filter fun e => decide (e.b.y ≤ yLo ∧ yHi ≤ e.a.y)).countP
        (fun e => decide (xAtYQ e.a e.b q.y < q.x)) : Int) := by
  have hnhi : ∀ y, y ≤ yLo → ¬ (yHi ≤ y) := fun y hy h =>
    Rat.lt_irrefl (rat_lt_of_lt_of_le hyLt (Rat.le_trans h hy))
  have hnlo : ∀ y, yHi ≤ y → ¬ (y ≤ yLo) := fun y hy h =>
    Rat.lt_irrefl (rat_lt_of_lt_of_le hyLt (Rat.le_trans hy h))
  induction l with
  | nil => rfl
  | cons e rest ih =>
    have he := hall e (List.mem_cons_self ..)
    rw [totalWindingEdgesQ_cons, ih fun x hx => hall x (List.mem_cons_of_mem _ hx)]
    rcases hle_y e.a.y he.1 with haL | haH <;> rcases hle_y e.b.y he.2 with hbL | hbH
    · rw [(edgeWindQ_xAt e.a e.b q).2.2
        (Or.inl ⟨Rat.le_trans haL hyLo, Rat.le_trans hbL hyLo⟩), Int.zero_add]
      rw [List.filter_cons, decide_eq_false (fun h => hnhi _ hbL h.2),
          List.filter_cons, decide_eq_false (fun h => hnhi _ haL h.2)]; rfl
    · rw [(edgeWindQ_xAt e.a e.b q).1 (Rat.le_trans haL hyLo) (rat_lt_of_lt_of_le hyHi hbH)]
      rw [List.filter_cons, decide_eq_true ⟨haL, hbH⟩,
          List.filter_cons, decide_eq_false (fun h => hnlo _ hbH h.1),
          ite_eq_left rfl, ite_eq_right (by decide : ¬(false = true)), List.countP_cons]
      by_cases hx : xAtYQ e.a e.b q.y < q.x
      · rw [ite_eq_left hx, decide_eq_true hx, ite_eq_left rfl, Int.natCast_add, Int.natCast_one]
        exact (int_add1_sub _ _).symm
      · rw [ite_eq_right hx, decide_eq_false hx, ite_eq_right (by decide : ¬(false = true)),
            Int.zero_add, Nat.add_zero]
    · rw [(edgeWindQ_xAt e.a e.b q).2.1 (Rat.le_trans hbL hyLo) (rat_lt_of_lt_of_le hyHi haH)]
      rw [List.filter_cons, decide_eq_false (fun h => hnlo _ haH h.1),
          List.filter_cons, decide_eq_true ⟨hbL, haH⟩,
          ite_eq_left rfl, ite_eq_right (by decide : ¬(false = true)), List.countP_cons]
      by_cases hx : xAtYQ e.a e.b q.y < q.x
      · rw [ite_eq_left hx, decide_eq_true hx, ite_eq_left rfl, Int.natCast_add, Int.natCast_one]
        exact (int_sub_add1 _ _).symm
      · rw [ite_eq_right hx, decide_eq_false hx, ite_eq_right (by decide : ¬(false = true)),
            Int.zero_add, Nat.add_zero]
    · rw [(edgeWindQ_xAt e.a e.b q).2.2
        (Or.inr ⟨rat_lt_of_lt_of_le hyHi haH, rat_lt_of_lt_of_le hyHi hbH⟩), Int.zero_add]
      rw [List.filter_cons, decide_eq_false (fun h => hnlo _ haH h.1),
          List.filter_cons, decide_eq_false (fun h => hnlo _ hbH h.1)]; rfl

private theorem bool_winding_out_eq_slab (ct : ClipType) (fr : FillRule)
    (esSubj esClip : List DirectedEdgeQ) (yLo yHi : Rat) (q : PtQ)
    (hslab : (yLo, yHi) ∈ scanSlabsQ (scanYsQ (esSubj ++ esClip)))
    (hyLo : yLo ≤ q.y) (hyHi : q.y < yHi) :
    totalWindingEdgesQ (boolEdgesExactQ ct fr esSubj esClip) q =
      totalWindingEdgesQ (boolSlabEmitQ ct fr esSubj esClip yLo yHi) q := by
  have hpwY := scanYsQ_pairwise (esSubj ++ esClip)
  have hyLt := (scanSlabsQ_mem_props hpwY (yLo, yHi) hslab).1
  have hfeq : ∀ l : List DirectedEdgeQ, totalWindingEdgesQ l q =
      totalWindingEdgesQ (l.filter fun e => decide (edgeWindQ e.a e.b q ≠ 0)) q := fun l => by
    induction l with
    | nil => rfl
    | cons e _ ih =>
      rw [totalWindingEdgesQ_cons, ih]; simp only [List.filter_cons]
      by_cases h0 : edgeWindQ e.a e.b q = 0 <;> simp [h0, totalWindingEdgesQ_cons]
  rw [hfeq (boolEdgesExactQ ct fr esSubj esClip),
      hfeq (boolSlabEmitQ ct fr esSubj esClip yLo yHi)]
  refine totalWindingEdgesQ_nodup_eq _ _ q ((boolEdgesExactQ_nodup ct fr esSubj esClip).filter _)
    ((boolSlabEmitQ_spec ct fr esSubj esClip yLo yHi hyLt).2.2.filter _) fun e => ?_
  simp only [List.mem_filter, decide_eq_true_eq]
  refine ⟨fun p => ⟨?_, p.2⟩,
    fun p => ⟨(sortDedup_mem edgeQLt _ e).mpr (List.mem_flatMap.mpr ⟨(yLo, yHi), hslab, p.1⟩), p.2⟩⟩
  rcases boolEdgesExactQ_slab p.1 with ⟨a, b, hs, he_s, hab⟩
  by_cases heq : (a, b) = (yLo, yHi)
  · injection heq with h1 h2; subst h1 h2; exact he_s
  · exfalso; have hm := (boolSlabEmitQ_ends hab he_s).2.2
    have hlo_e : a ≤ e.a.y ∧ a ≤ e.b.y := hm.2.2.elim
      (fun h => ⟨h.1 ▸ Rat.le_refl, h.2 ▸ Rat.le_of_lt hab⟩)
      fun h => ⟨h.1 ▸ Rat.le_of_lt hab, h.2 ▸ Rat.le_refl⟩
    have hhi_e : e.a.y ≤ b ∧ e.b.y ≤ b := hm.2.2.elim
      (fun h => ⟨h.1 ▸ Rat.le_of_lt hab, h.2 ▸ Rat.le_refl⟩)
      fun h => ⟨h.1 ▸ Rat.le_refl, h.2 ▸ Rat.le_of_lt hab⟩
    exact p.2 ((edgeWindQ_xAt e.a e.b q).2.2 ((scanSlabsQ_disjoint hpwY _ hs _ hslab heq).elim
      (fun hle => Or.inl ⟨Rat.le_trans hhi_e.1 (Rat.le_trans hle hyLo),
                          Rat.le_trans hhi_e.2 (Rat.le_trans hle hyLo)⟩)
      fun hle => Or.inr ⟨rat_lt_of_lt_of_le hyHi (Rat.le_trans hle hlo_e.1),
                         rat_lt_of_lt_of_le hyHi (Rat.le_trans hle hlo_e.2)⟩))

private theorem boolSlabSweepQ_winding_on_slab (ct : ClipType) (fr : FillRule)
    (esSubj esClip : List DirectedEdgeQ) (yLo yHi : Rat) (q : PtQ)
    (hslab : (yLo, yHi) ∈ scanSlabsQ (scanYsQ (esSubj ++ esClip)))
    (hyLo : yLo ≤ q.y) (hyHi : q.y < yHi) :
    let upS := slabUpQ esSubj yLo yHi; let dnS := slabDnQ esSubj yLo yHi
    let upC := slabUpQ esClip yLo yHi; let dnC := slabDnQ esClip yLo yHi
    totalWindingEdgesQ (boolSlabEmitQ ct fr esSubj esClip yLo yHi) q =
      if boolOp ct
          (fillPred fr ((upS.countP fun e => decide (xAtYQ e.a e.b q.y < q.x) : Int) -
                        (dnS.countP fun e => decide (xAtYQ e.a e.b q.y < q.x) : Int)))
          (fillPred fr ((upC.countP fun e => decide (xAtYQ e.a e.b q.y < q.x) : Int) -
                        (dnC.countP fun e => decide (xAtYQ e.a e.b q.y < q.x) : Int)))
      then 1 else 0 := by
  dsimp only; rw [boolSlabEmitQ_eq]
  let upS := slabUpQ esSubj yLo yHi; let dnS := slabDnQ esSubj yLo yHi
  let upC := slabUpQ esClip yLo yHi; let dnC := slabDnQ esClip yLo yHi
  let all := upS ++ dnS ++ upC ++ dnC; let yMid := (yLo + yHi) / 2
  let xs := sortDedup (fun a b => decide (a < b)) (all.map fun e => xAtYQ e.a e.b yMid)
  change totalWindingEdgesQ (boolSlabSweepQ ct fr upS dnS upC dnC yLo yHi yMid 0 0 xs) q = _
  have hyLt := (scanSlabsQ_mem_props (scanYsQ_pairwise (esSubj ++ esClip)) (yLo, yHi) hslab).1
  have hsp := boolSlabAll_span esSubj esClip yLo yHi
  have hpwX : xs.Pairwise (· < ·) := sortDedup_rat_pairwise _
  have hspan : ∀ x ∈ all, x.a.y ≠ x.b.y := fun x hx => span_nh hyLt (hsp x hx).2
  have hxs_m : ∀ x, x ∈ xs ↔ x ∈ all.map fun e => xAtYQ e.a e.b yMid := fun x => sortDedup_mem _ _ x
  have hmono_x : ∀ e1 ∈ all, ∀ e2 ∈ all,
      (xAtYQ e1.a e1.b yMid = xAtYQ e2.a e2.b yMid → xAtYQ e1.a e1.b q.y = xAtYQ e2.a e2.b q.y) ∧
      (xAtYQ e1.a e1.b yMid < xAtYQ e2.a e2.b yMid →
        xAtYQ e1.a e1.b q.y ≤ xAtYQ e2.a e2.b q.y) := fun e1 h1 e2 h2 =>
    let p1 := hsp e1 h1; let p2 := hsp e2 h2; let hm := mid_between hyLt
    ⟨fun heq => slab_collinear_of_eq_at (esSubj ++ esClip) yLo yHi yMid hslab hm.1 hm.2
        e1 e2 p1.1 p2.1 p1.2 p2.2 heq q.y,
     fun hlt => slab_order_preserved (esSubj ++ esClip) yLo yHi q.y hslab hyLo
        (Rat.le_of_lt hyHi) e1 e2 p1.1 p2.1 p1.2 p2.2 hlt⟩
  let isLeftX (xm : Rat) : Bool :=
    match all.find? fun e => decide (xAtYQ e.a e.b yMid = xm) with
    | none => false | some e => decide (xAtYQ e.a e.b q.y < q.x)
  let netS (xm : Rat) : Int :=
    (upS.countP fun e => decide (xAtYQ e.a e.b yMid = xm) : Int) -
    (dnS.countP fun e => decide (xAtYQ e.a e.b yMid = xm) : Int)
  let netC (xm : Rat) : Int :=
    (upC.countP fun e => decide (xAtYQ e.a e.b yMid = xm) : Int) -
    (dnC.countP fun e => decide (xAtYQ e.a e.b yMid = xm) : Int)
  have hall_xs : ∀ xm ∈ xs, ∃ e ∈ all, xAtYQ e.a e.b yMid = xm := fun xm hxm =>
    List.mem_map.mp ((hxs_m xm).mp hxm)
  have hmono_l : ∀ x1 ∈ xs, ∀ x2 ∈ xs, x1 < x2 → isLeftX x2 = true → isLeftX x1 = true := by
    intro x1 hx1 x2 _ hlt h2; rcases hall_xs x1 hx1 with ⟨e1, he1, he1x⟩
    dsimp only [isLeftX] at h2 ⊢
    cases hf1 : all.find? (fun e => decide (xAtYQ e.a e.b yMid = x1)) with
    | none => have hc := List.find?_eq_none.mp hf1 e1 he1; simp [he1x] at hc
    | some e1' =>
      cases hf2 : all.find? (fun e => decide (xAtYQ e.a e.b yMid = x2)) with
      | none => rw [hf2] at h2; cases h2
      | some e2' =>
        rw [hf2] at h2
        have x1e : xAtYQ e1'.a e1'.b yMid = x1 :=
          of_decide_eq_true (by simpa using List.find?_some hf1)
        have x2e : xAtYQ e2'.a e2'.b yMid = x2 :=
          of_decide_eq_true (by simpa using List.find?_some hf2)
        exact decide_eq_true (rat_lt_of_le_of_lt
          ((hmono_x e1' (List.mem_of_find?_eq_some hf1) e2' (List.mem_of_find?_eq_some hf2)).2
            (x1e.symm ▸ x2e.symm ▸ hlt)) (of_decide_eq_true h2))
  have htele : ∀ (xs' : List Rat) (wSPrev wCPrev : Int), xs'.Pairwise (· < ·) →
      (∀ xm ∈ xs', ∃ e ∈ all, xAtYQ e.a e.b yMid = xm) →
      (∀ x1 ∈ xs', ∀ x2 ∈ xs', x1 < x2 → isLeftX x2 = true → isLeftX x1 = true) →
      totalWindingEdgesQ (boolSlabSweepQ ct fr upS dnS upC dnC yLo yHi yMid wSPrev wCPrev xs') q =
        (if boolOp ct
            (fillPred fr (wSPrev + (xs'.filter isLeftX).foldl (fun acc xm => acc + netS xm) 0))
            (fillPred fr (wCPrev + (xs'.filter isLeftX).foldl (fun acc xm => acc + netC xm) 0))
         then 1 else 0) -
        (if boolOp ct (fillPred fr wSPrev) (fillPred fr wCPrev) then 1 else 0) := by
    intro xs'; induction xs' with
    | nil =>
      intro wSPrev wCPrev _ _ _
      change (0 : Int) = (if boolOp ct (fillPred fr (wSPrev + 0)) (fillPred fr (wCPrev + 0))
        then 1 else 0) - (if boolOp ct (fillPred fr wSPrev) (fillPred fr wCPrev) then 1 else 0)
      rw [Int.add_zero, Int.add_zero, Int.sub_self]
    | cons xm rest ih =>
      intro wSPrev wCPrev hpw hall hml; have p := List.pairwise_cons.mp hpw
      rcases hall xm (List.mem_cons_self ..) with ⟨e1, he1, he1x⟩
      cases hf : all.find? (fun e => decide (xAtYQ e.a e.b yMid = xm)) with
      | none => have hc := List.find?_eq_none.mp hf e1 he1; simp [he1x] at hc
      | some e0 =>
        have hstepS : boolStepW upS dnS yMid xm wSPrev = wSPrev + netS xm := by
          unfold boolStepW; dsimp only [netS]
          rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc]
        have hstepC : boolStepW upC dnC yMid xm wCPrev = wCPrev + netC xm := by
          unfold boolStepW; dsimp only [netC]
          rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc]
        rw [boolSlabSweepQ_cons, totalWindingEdgesQ_append,
          boolStepOpt_wind ct fr all yLo yHi yMid xm q wSPrev wCPrev _ _ hyLo hyHi hspan e0 hf,
          hstepS, hstepC, ih (wSPrev + netS xm) (wCPrev + netC xm) p.2
            (fun x hx => hall x (List.mem_cons_of_mem _ hx))
            fun x1 h1 x2 h2 => hml x1 (List.mem_cons_of_mem _ h1) x2 (List.mem_cons_of_mem _ h2)]
        have hlf : isLeftX xm = decide (xAtYQ e0.a e0.b q.y < q.x) := by
          show (match all.find? _ with | none => false | some e => _) = _; rw [hf]
        by_cases hlt : xAtYQ e0.a e0.b q.y < q.x
        · simp only [hlt, List.filter_cons, hlf.trans (decide_eq_true hlt), ↓reduceIte,
            List.foldl_cons, Int.zero_add]
          rw [foldl_int_shift netS _ (netS xm), foldl_int_shift netC _ (netC xm),
            ← Int.add_assoc wSPrev, ← Int.add_assoc wCPrev, Int.add_comm (_ - _), i_sub_add_sub]
        · have hlF := hlf.trans (decide_eq_false hlt)
          have hnil : rest.filter isLeftX = [] := List.filter_eq_nil_iff.mpr fun x hx h => by
            have hm := hml xm (List.mem_cons_self ..) x (List.mem_cons_of_mem _ hx) (p.1 x hx) h
            rw [hlF] at hm; cases hm
          simp only [hlt, List.filter_cons, hlF, Bool.false_eq_true, ↓reduceIte, hnil,
            List.foldl_nil, Int.add_zero, Int.sub_self]
  have hxs_nd : (xs.filter isLeftX).Nodup :=
    (List.Pairwise.imp (by intro a b h heq; subst heq; exact Rat.lt_irrefl h) hpwX).filter _
  have h1 : ∀ (ls : List Rat) (v : Rat), ls.Nodup →
      ls.foldl (fun acc xm => acc + (if decide (v = xm) = true then (1 : Int) else 0)) 0 =
        if v ∈ ls then 1 else 0 := fun ls v => by
    induction ls with
    | nil => exact fun _ => rfl
    | cons y t iht =>
      intro hnd'; have p := List.nodup_cons.mp hnd'
      simp only [List.foldl_cons, Int.zero_add]; rw [foldl_int_shift, iht p.2]
      by_cases hvy : v = y <;> simp [hvy, p.1]
  have hcnt : ∀ (l : List DirectedEdgeQ), (∀ e ∈ l, e ∈ all) →
      (l.countP fun e => decide (xAtYQ e.a e.b q.y < q.x) : Int) =
      (xs.filter isLeftX).foldl
        (fun acc xm => acc + (l.countP fun e => decide (xAtYQ e.a e.b yMid = xm) : Int))
        (0 : Int) := by
    intro l; induction l with
    | nil =>
      intro _; simp only [List.countP_nil, Int.natCast_zero]; symm
      induction xs.filter isLeftX with
      | nil => rfl
      | cons _ t iht => change t.foldl (fun acc _ => acc + (0 : Int)) (0 + 0) = 0; exact iht
    | cons e rest ihl =>
      intro hall; have hrec := ihl fun x hx => hall x (List.mem_cons_of_mem _ hx)
      have hsplit : (xs.filter isLeftX).foldl (fun acc xm => acc + ((e :: rest).countP fun x =>
          decide (xAtYQ x.a x.b yMid = xm) : Int)) (0 : Int) =
        (xs.filter isLeftX).foldl (fun acc xm => acc + (if decide (xAtYQ e.a e.b yMid = xm) = true
          then (1 : Int) else 0)) 0 +
        (xs.filter isLeftX).foldl (fun acc xm => acc + (rest.countP fun x =>
          decide (xAtYQ x.a x.b yMid = xm) : Int)) 0 := by
        rw [← foldl_int_add]; congr 1; funext acc xm; simp only [List.countP_cons]
        cases decide (xAtYQ e.a e.b yMid = xm) <;> simp [Int.natCast_add, Int.add_comm]
      rw [hsplit, h1 (xs.filter isLeftX) (xAtYQ e.a e.b yMid) hxs_nd, ← hrec, List.countP_cons]
      have he_all := hall e (List.mem_cons_self ..)
      have hmem_iff : xAtYQ e.a e.b q.y < q.x ↔ xAtYQ e.a e.b yMid ∈ xs.filter isLeftX := by
        simp only [List.mem_filter, (hxs_m _).mpr (List.mem_map.mpr ⟨e, he_all, rfl⟩), true_and,
          isLeftX]
        cases hf : all.find? (fun x => decide (xAtYQ x.a x.b yMid = xAtYQ e.a e.b yMid)) with
        | none => have hc := List.find?_eq_none.mp hf e he_all; simp at hc
        | some e0 =>
          have hxe0 : xAtYQ e0.a e0.b yMid = xAtYQ e.a e.b yMid :=
            of_decide_eq_true (by simpa using List.find?_some hf)
          dsimp only; rw [(hmono_x e0 (List.mem_of_find?_eq_some hf) e he_all).1 hxe0]; simp
      by_cases hlt : xAtYQ e.a e.b q.y < q.x
      · simp only [decide_eq_true hlt, ↓reduceIte, hmem_iff.mp hlt, Int.natCast_add]
        exact Int.add_comm _ 1
      · have hn : xAtYQ e.a e.b yMid ∉ xs.filter isLeftX := fun hm => hlt (hmem_iff.mpr hm)
        simp only [List.mem_filter] at hn; simp [decide_eq_false hlt, hn]
  have ht := htele xs 0 0 hpwX hall_xs hmono_l
  rw [Int.zero_add, Int.zero_add,
      foldl_int_sub (xs.filter isLeftX), foldl_int_sub (xs.filter isLeftX),
      ← hcnt upS fun _ h =>
          List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)),
      ← hcnt dnS fun _ h =>
          List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)),
      ← hcnt upC fun _ h => List.mem_append_left _ (List.mem_append_right _ h),
      ← hcnt dnC fun _ h => List.mem_append_right _ h,
      fillPred_zero, boolOp_false_false] at ht
  rw [ht]; simp only [Bool.false_eq_true, ↓reduceIte, Int.sub_zero]; rfl

/--
  `boolEdgesExactQ_winding_eq`:
  For EVERY `ct : ClipType` (`union`, `intersection`, `difference`, `xor`, `noClip`),
  EVERY `fr : FillRule`, EVERY pair of directed edge lists `(esSubj, esClip)`, and
  EVERY query point `q : PtQ`, the exact winding of `boolEdgesExactQ ct fr esSubj esClip`
  at `q` equals `1` if `boolOp ct (fillPred fr wSubj) (fillPred fr wClip)` and `0` otherwise.
-/
public theorem boolEdgesExactQ_winding_eq (ct : ClipType) (fr : FillRule)
    (esSubj esClip : List DirectedEdgeQ) (q : PtQ) :
    totalWindingEdgesQ (boolEdgesExactQ ct fr esSubj esClip) q =
      if boolOp ct (fillPred fr (totalWindingEdgesQ esSubj q))
                   (fillPred fr (totalWindingEdgesQ esClip q))
      then 1 else 0 := by
  let es := esSubj ++ esClip; have hpwY := scanYsQ_pairwise es
  have hendY : ∀ e ∈ es, e.a.y ∈ scanYsQ es ∧ e.b.y ∈ scanYsQ es := fun e hm =>
    ⟨(sortDedup_mem _ _ _).mpr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, hm, by simp⟩)),
     (sortDedup_mem _ _ _).mpr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, hm, by simp⟩))⟩
  have hendS : ∀ e ∈ esSubj, e.a.y ∈ scanYsQ es ∧ e.b.y ∈ scanYsQ es := fun e hm =>
    hendY e (List.mem_append_left _ hm)
  have hendC : ∀ e ∈ esClip, e.a.y ∈ scanYsQ es ∧ e.b.y ∈ scanYsQ es := fun e hm =>
    hendY e (List.mem_append_right _ hm)
  have hzero_all : ∀ l : List DirectedEdgeQ,
      (∀ e ∈ l, edgeWindQ e.a e.b q = 0) → totalWindingEdgesQ l q = 0 := fun l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons e _ ih =>
      intro h; rw [totalWindingEdgesQ_cons, h e (List.mem_cons_self ..),
        ih fun x hx => h x (List.mem_cons_of_mem _ hx)]; rfl
  cases hys : scanYsQ es with
  | nil =>
    have hes : es = [] := by
      cases heq : es with
      | nil => rfl
      | cons e _ =>
        have hc := (hendY e (heq ▸ List.mem_cons_self ..)).1; rw [hys] at hc; cases hc
    rcases List.append_eq_nil_iff.mp hes with ⟨rfl, rfl⟩
    rw [show boolEdgesExactQ ct fr [] [] = [] from rfl,
        show totalWindingEdgesQ [] q = 0 from rfl, fillPred_zero, boolOp_false_false]; rfl
  | cons y0 ysRest =>
    have hhead : (scanYsQ es).head? = some y0 := by rw [hys]; rfl
    have ⟨yL, hlast⟩ : ∃ yL, (scanYsQ es).getLast? = some yL := by
      cases hl : (scanYsQ es).getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp hl) (by rw [hys]; simp)
      | some y => exact ⟨y, rfl⟩
    have hy_bds := pairwise_head_last_bounds_priv hpwY hhead hlast
    have hout_ends : ∀ e ∈ boolEdgesExactQ ct fr esSubj esClip,
        e.a.y ∈ scanYsQ es ∧ e.b.y ∈ scanYsQ es := fun e he => by
      rcases boolEdgesExactQ_slab he with ⟨a, b, hsl, hem, hab⟩
      have pr := scanSlabsQ_mem_props hpwY _ hsl
      exact ((boolSlabEmitQ_ends hab hem).2.2.2.2).elim
        (fun h => ⟨h.1 ▸ pr.2.1, h.2 ▸ pr.2.2.1⟩) fun h => ⟨h.1 ▸ pr.2.2.1, h.2 ▸ pr.2.1⟩
    have h0_of : (∀ y1 ∈ scanYsQ es, ∀ y2 ∈ scanYsQ es,
        (y1 ≤ q.y ∧ y2 ≤ q.y) ∨ (q.y < y1 ∧ q.y < y2)) →
        totalWindingEdgesQ (boolEdgesExactQ ct fr esSubj esClip) q =
          if boolOp ct (fillPred fr (totalWindingEdgesQ esSubj q))
                       (fillPred fr (totalWindingEdgesQ esClip q))
          then 1 else 0 := fun hsep => by
      have hz : ∀ l, (∀ e ∈ l, e.a.y ∈ scanYsQ es ∧ e.b.y ∈ scanYsQ es) →
          totalWindingEdgesQ l q = 0 := fun l hl =>
        hzero_all l fun e hm => (edgeWindQ_xAt e.a e.b q).2.2 (hsep _ (hl e hm).1 _ (hl e hm).2)
      rw [hz esSubj hendS, hz esClip hendC, hz _ hout_ends, fillPred_zero, boolOp_false_false]; rfl
    rcases scanSlabsQ_cover q.y y0 yL hhead hlast with hlt0 | hgeL | ⟨yLo, yHi, hslab, hyLo, hyHi⟩
    · exact h0_of fun _ h1 _ h2 => Or.inr ⟨rat_lt_of_lt_of_le hlt0 (hy_bds _ h1).1,
        rat_lt_of_lt_of_le hlt0 (hy_bds _ h2).1⟩
    · exact h0_of fun _ h1 _ h2 => Or.inl ⟨Rat.le_trans (hy_bds _ h1).2 hgeL,
        Rat.le_trans (hy_bds _ h2).2 hgeL⟩
    · have slp := scanSlabsQ_mem_props hpwY (yLo, yHi) hslab
      have hle_y : ∀ y ∈ scanYsQ es, y ≤ yLo ∨ yHi ≤ y := fun y hy =>
        if h1 : y ≤ yLo then Or.inl h1
        else if h2 : yHi ≤ y then Or.inr h2
        else absurd ⟨Rat.not_le.mp h1, Rat.not_le.mp h2⟩ (slp.2.2.2 y hy)
      rw [bool_winding_out_eq_slab ct fr esSubj esClip yLo yHi q hslab hyLo hyHi,
          winding_slab_decomp_priv esSubj (scanYsQ es) yLo yHi q slp.1 hyLo hyHi hle_y hendS,
          winding_slab_decomp_priv esClip (scanYsQ es) yLo yHi q slp.1 hyLo hyHi hle_y hendC]
      exact boolSlabSweepQ_winding_on_slab ct fr esSubj esClip yLo yHi q hslab hyLo hyHi

/-! ## 2. Boundary Integrity & Exact 1-Pass Re-Union Idempotence -/

private theorem boolEdgesExactQ_noZeroWidthBridges (ct : ClipType) (fr : FillRule)
    (esSubj esClip : List DirectedEdgeQ) :
    NoZeroWidthBridgesQ (boolEdgesExactQ ct fr esSubj esClip) := by
  let es := esSubj ++ esClip; have hpwY := scanYsQ_pairwise es
  have hends : ∀ {e}, e ∈ boolEdgesExactQ ct fr esSubj esClip → e.a ≠ e.b ∧ e.a.y ≠ e.b.y :=
    fun he => let ⟨_, _, _, hem, hab⟩ := boolEdgesExactQ_slab he
      ⟨(boolSlabEmitQ_ends hab hem).1, (boolSlabEmitQ_ends hab hem).2.1⟩
  refine ⟨fun _ he => (hends he).1, ?_, ?_⟩
  · intro e1 he1 e2 he2 hcan
    rcases boolEdgesExactQ_slab he1 with ⟨a1, b1, _, hem1, hy1⟩
    rcases boolEdgesExactQ_slab he2 with ⟨a2, b2, _, hem2, hy2⟩
    have hc := (canonSegQ_eq_iff_priv e1 e2 (hends he1).1 (hends he2).1).mp hcan
    have hm1 := (boolSlabEmitQ_ends hy1 hem1).2.2; have hm2 := (boolSlabEmitQ_ends hy2 hem2).2.2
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
    have hxeq : xAtYQ e1.a e1.b ((a1 + b1) / 2) = xAtYQ e2.a e2.b ((a1 + b1) / 2) :=
      hc.elim (fun h => h ▸ rfl) fun hrev => hrev ▸ xAtYQ_symm (hends he2).2 _
    exact (boolSlabEmitQ_spec ct fr esSubj esClip a1 b1 hy1).2.1 e1 hem1 e2 hem2 hxeq
  · intro e1 he1 e2 he2 hne12 p hp1; rw [Bool.eq_false_iff]; intro hp2
    rcases boolEdgesExactQ_slab he1 with ⟨a1, b1, hsl1, hem1, hy1⟩
    rcases boolEdgesExactQ_slab he2 with ⟨a2, b2, hsl2, hem2, hy2⟩
    have sp1 := (ptStrictOnSegQ_iff_priv (hends he1).2 p).mp hp1
    have sp2 := (ptOnClosedSegQ_iff (hends he2).2 p).mp hp2
    have hm1 := (boolSlabEmitQ_ends hy1 hem1).2.2; have hm2 := (boolSlabEmitQ_ends hy2 hem2).2.2
    have p1_lo : a1 < p.y := hm1.1 ▸ sp1.1; have p1_hi : p.y < b1 := hm1.2.1 ▸ sp1.2.1
    have p2_lo : a2 ≤ p.y := hm2.1 ▸ sp2.1; have p2_hi : p.y ≤ b2 := hm2.2.1 ▸ sp2.2.1
    have hsl_eq : (a1, b1) = (a2, b2) :=
      if h : (a1, b1) = (a2, b2) then h
      else (scanSlabsQ_disjoint hpwY _ hsl1 _ hsl2 h).elim
        (fun hle => absurd (rat_lt_of_lt_of_le p1_hi (Rat.le_trans hle p2_lo)) Rat.lt_irrefl)
        fun hle => absurd (rat_lt_of_le_of_lt (Rat.le_trans p2_hi hle) p1_lo) Rat.lt_irrefl
    injection hsl_eq with ha hb; subst ha hb
    have hneY : a1 ≠ b1 := fun h => Rat.lt_irrefl (h ▸ hy1)
    rcases (boolSlabEmitQ_spec ct fr esSubj esClip a1 b1 hy1).1 e1 hem1 with ⟨e01, hm01, hs01, hf1⟩
    rcases (boolSlabEmitQ_spec ct fr esSubj esClip a1 b1 hy1).1 e2 hem2 with ⟨e02, hm02, hs02, hf2⟩
    have hnh01 := span_nh hy1 hs01; have hnh02 := span_nh hy1 hs02
    have hxp : xAtYQ e01.a e01.b p.y = xAtYQ e02.a e02.b p.y := by
      rw [← xAtYQ_clip_dir p.y hnh01 hneY hf1, ← xAtYQ_clip_dir p.y hnh02 hneY hf2,
        ← sp1.2.2, ← sp2.2.2]
    have hmid := slab_collinear_of_eq_at es a1 b1 p.y hsl1 p1_lo p1_hi e01 e02 hm01 hm02
      hs01 hs02 hxp ((a1 + b1) / 2)
    rw [← xAtYQ_clip_dir _ hnh01 hneY hf1, ← xAtYQ_clip_dir _ hnh02 hneY hf2] at hmid
    exact hne12 ((boolSlabEmitQ_spec ct fr esSubj esClip a1 b1 hy1).2.1 e1 hem1 e2 hem2 hmid)

private theorem scanYsQ_bool_subset (ct : ClipType) (fr : FillRule)
    (esSubj esClip : List DirectedEdgeQ) :
    ∀ y ∈ scanYsQ (boolEdgesExactQ ct fr esSubj esClip), y ∈ scanYsQ (esSubj ++ esClip) := by
  let es := esSubj ++ esClip
  have hbf := boolEdgesExactQ_noZeroWidthBridges ct fr esSubj esClip
  have hpwY := scanYsQ_pairwise es
  have hends : ∀ {e}, e ∈ boolEdgesExactQ ct fr esSubj esClip →
      e.a.y ≠ e.b.y ∧ e.a.y ∈ scanYsQ es ∧ e.b.y ∈ scanYsQ es := fun he => by
    rcases boolEdgesExactQ_slab he with ⟨a, b, hs, hem, hab⟩
    have pr := scanSlabsQ_mem_props hpwY _ hs; have en := boolSlabEmitQ_ends hab hem
    exact ⟨en.2.1, en.2.2.2.2.elim
      (fun h => ⟨h.1 ▸ pr.2.1, h.2 ▸ pr.2.2.1⟩) fun h => ⟨h.1 ▸ pr.2.2.1, h.2 ▸ pr.2.1⟩⟩
  intro y hy; unfold scanYsQ at hy
  rcases List.mem_append.mp ((sortDedup_mem _ _ y).mp hy) with hend | hcr
  · rcases List.mem_flatMap.mp hend with ⟨e, he, hy_e⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy_e
    exact hy_e.elim (fun h => h ▸ (hends he).2.1) fun h => h ▸ (hends he).2.2
  · rcases List.mem_flatMap.mp hcr with ⟨e1, he1, hcr'⟩
    rcases List.mem_filterMap.mp hcr' with ⟨e2, he2, hopt⟩
    cases hint : segIntersectPtQ e1 e2 with
    | none => rw [hint] at hopt; cases hopt
    | some p =>
      rw [hint] at hopt; simp only [Option.map_some, Option.some.injEq] at hopt
      have hsnd := segIntersectPtQ_sound_priv (hends he1).1 (hends he2).1 hint
      have hnot_st : ptStrictOnSegQ p e1.a e1.b = false := Bool.eq_false_iff.mpr fun h => by
        have hf := hbf.2.2 e1 he1 e2 he2 hsnd.2.2 p h; rw [hsnd.2.1] at hf; cases hf
      unfold ptStrictOnSegQ at hnot_st; rw [hsnd.1, Bool.and_true] at hnot_st; rw [← hopt]
      by_cases ha : p = e1.a
      · exact ha ▸ (hends he1).2.1
      · by_cases hb : p = e1.b
        · exact hb ▸ (hends he1).2.2
        · simp [bne_iff_ne.mpr ha, bne_iff_ne.mpr hb] at hnot_st

private theorem slabEmitQ_bool_idempotent_on_slab (ct : ClipType) (fr fr' : FillRule)
    (esSubj esClip : List DirectedEdgeQ) (h1 : fillPred fr' 1 = true) (h0 : fillPred fr' 0 = false)
    (yLo yHi : Rat) (hsl : (yLo, yHi) ∈ scanSlabsQ (scanYsQ (esSubj ++ esClip))) :
    slabEmitQ fr' (boolEdgesExactQ ct fr esSubj esClip) yLo yHi =
      boolSlabEmitQ ct fr esSubj esClip yLo yHi := by
  let es := esSubj ++ esClip; have hpwY := scanYsQ_pairwise es
  have hyLt := (scanSlabsQ_mem_props hpwY (yLo, yHi) hsl).1
  have hneY : yLo ≠ yHi := fun h => Rat.lt_irrefl (h ▸ hyLt)
  let yMid := (yLo + yHi) / 2
  let upS := slabUpQ esSubj yLo yHi; let dnS := slabDnQ esSubj yLo yHi
  let upC := slabUpQ esClip yLo yHi; let dnC := slabDnQ esClip yLo yHi
  let all := upS ++ dnS ++ upC ++ dnC
  let xs0All := sortDedup (fun a b => decide (a < b)) (all.map fun e => xAtYQ e.a e.b yMid)
  let out := boolEdgesExactQ ct fr esSubj esClip
  let up' := slabUpQ out yLo yHi; let dn' := slabDnQ out yLo yHi
  let emit := boolSlabEmitQ ct fr esSubj esClip yLo yHi; let xs' := slabXsQ up' dn' yMid
  have huniq := (boolSlabEmitQ_spec ct fr esSubj esClip yLo yHi hyLt).2.1
  have hspan : ∀ x ∈ all, x.a.y ≠ x.b.y := fun x hx =>
    span_nh hyLt (boolSlabAll_span esSubj esClip yLo yHi x hx).2
  have hsl_eq : ∀ a b, (a, b) ∈ scanSlabsQ (scanYsQ es) → a ≤ yLo → yHi ≤ b →
      a = yLo ∧ b = yHi := fun a b hs' ha hb =>
    if h : (a, b) = (yLo, yHi) then ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    else (scanSlabsQ_disjoint hpwY _ hs' _ hsl h).elim
      (fun hle => absurd (rat_lt_of_lt_of_le hyLt (Rat.le_trans hb hle)) Rat.lt_irrefl)
      fun hle => absurd (rat_lt_of_lt_of_le hyLt (Rat.le_trans hle ha)) Rat.lt_irrefl
  have hdir : ∀ e, (e ∈ up' ↔ e ∈ emit ∧ e.a.y = yLo ∧ e.b.y = yHi) ∧
      (e ∈ dn' ↔ e ∈ emit ∧ e.a.y = yHi ∧ e.b.y = yLo) := fun e => by
    show (e ∈ slabUpQ _ _ _ ↔ _) ∧ (e ∈ slabDnQ _ _ _ ↔ _)
    unfold slabUpQ slabDnQ; simp only [List.mem_filter, decide_eq_true_eq]
    have hback : e ∈ emit → e ∈ out := fun hem =>
      (sortDedup_mem edgeQLt _ e).mpr (List.mem_flatMap.mpr ⟨(yLo, yHi), hsl, hem⟩)
    refine ⟨⟨fun p => ?_, fun p => ⟨hback p.1, p.2.1 ▸ Rat.le_refl, p.2.2 ▸ Rat.le_refl⟩⟩,
            ⟨fun p => ?_, fun p => ⟨hback p.1, p.2.2 ▸ Rat.le_refl, p.2.1 ▸ Rat.le_refl⟩⟩⟩
    · rcases boolEdgesExactQ_slab p.1 with ⟨a, b, hs', hem', hlt'⟩
      have c1 := p.2.1; have c2 := p.2.2
      rcases (boolSlabEmitQ_ends hlt' hem').2.2.2.2 with ⟨ea, eb⟩ | ⟨ea, eb⟩ <;>
        (rw [ea] at c1; rw [eb] at c2)
      · have ⟨e1, e2⟩ := hsl_eq a b hs' c1 c2; subst e1 e2; exact ⟨hem', ea, eb⟩
      · exact absurd (rat_lt_of_lt_of_le hlt'
          (Rat.le_trans c1 (Rat.le_trans (Rat.le_of_lt hyLt) c2))) Rat.lt_irrefl
    · rcases boolEdgesExactQ_slab p.1 with ⟨a, b, hs', hem', hlt'⟩
      have c1 := p.2.1; have c2 := p.2.2
      rcases (boolSlabEmitQ_ends hlt' hem').2.2.2.2 with ⟨ea, eb⟩ | ⟨ea, eb⟩ <;>
        (rw [eb] at c1; rw [ea] at c2)
      · exact absurd (rat_lt_of_lt_of_le hlt'
          (Rat.le_trans c1 (Rat.le_trans (Rat.le_of_lt hyLt) c2))) Rat.lt_irrefl
      · have ⟨e1, e2⟩ := hsl_eq a b hs' c1 c2; subst e1 e2; exact ⟨hem', ea, eb⟩
  have hmem_s : ∀ e ∈ up' ++ dn', e ∈ emit := fun e he =>
    (List.mem_append.mp he).elim (fun h => ((hdir e).1.mp h).1) fun h => ((hdir e).2.mp h).1
  have hout_nd := boolEdgesExactQ_nodup ct fr esSubj esClip
  have hup'_nd : up'.Nodup := hout_nd.filter _; have hdn'_nd : dn'.Nodup := hout_nd.filter _
  have hxs' : ∀ x, x ∈ xs' ↔ ∃ e ∈ up' ++ dn', xAtYQ e.a e.b yMid = x := fun x => by
    show x ∈ slabXsQ _ _ _ ↔ _; unfold slabXsQ; rw [sortDedup_mem, List.mem_map]
  have hreemit : ∀ (xm : Rat) (isUp : Bool) (eDir : DirectedEdgeQ) (rest' : List Rat),
      eDir ∈ emit → xAtYQ eDir.a eDir.b yMid = xm →
      (if isUp then eDir.a.y = yLo ∧ eDir.b.y = yHi else eDir.a.y = yHi ∧ eDir.b.y = yLo) →
      (∃ e ∈ up' ++ dn', xAtYQ e.a e.b yMid = xm) ∧
      slabSweepQ fr' up' dn' yLo yHi yMid (if isUp then 0 else 1) (xm :: rest') =
        eDir :: slabSweepQ fr' up' dn' yLo yHi yMid (if isUp then 1 else 0) rest' :=
    fun xm isUp eDir rest' hem hxD hyD => by
      have hfind : eDir ∈ up' ++ dn' →
          (up' ++ dn').find? (fun x => decide (xAtYQ x.a x.b yMid = xm)) = some eDir :=
        fun heTm => by
          cases hf' : (up' ++ dn').find? (fun x => decide (xAtYQ x.a x.b yMid = xm)) with
          | none => have hc := List.find?_eq_none.mp hf' eDir heTm; simp [hxD] at hc
          | some e' =>
            have he'x : xAtYQ e'.a e'.b yMid = xm :=
              of_decide_eq_true (by simpa using List.find?_some hf')
            exact congrArg some (huniq e' (hmem_s e' (List.mem_of_find?_eq_some hf')) eDir hem
              (he'x.trans hxD.symm))
      have hclip_self : ∀ y1 y2, eDir.a.y = y1 → eDir.b.y = y2 → y1 ≠ y2 →
          clipEdgeQ eDir y1 y2 = eDir := fun y1 y2 ha hb hne => by
        unfold clipEdgeQ; subst ha hb
        have hpt : ∀ p : PtQ, xAtYQ eDir.a eDir.b p.y = p.x → ⟨xAtYQ eDir.a eDir.b p.y, p.y⟩ = p :=
          fun p hx => by cases p; exact congrArg (PtQ.mk · _) hx
        rw [hpt eDir.a (xAtYQ_left ..), hpt eDir.b (xAtYQ_right hne)]
      cases isUp
      · have hd_in : eDir ∈ dn' := (hdir eDir).2.mpr ⟨hem, hyD.1, hyD.2⟩
        have hm_in := List.mem_append_right up' hd_in
        have hcD := countP_uniq_one_priv dn' eDir yMid xm hdn'_nd hd_in hxD fun e' he' hxe' =>
          huniq e' (((hdir e').2.mp he').1) eDir hem (hxe'.trans hxD.symm)
        have hcU : up'.countP (fun x => decide (xAtYQ x.a x.b yMid = xm)) = 0 :=
          List.countP_eq_zero.mpr fun e' he' hd => hneY ((((hdir e').1.mp he').2.1).symm.trans
            ((huniq e' (((hdir e').1.mp he').1) eDir hem
              ((of_decide_eq_true hd).trans hxD.symm)) ▸ hyD.1))
        refine ⟨⟨eDir, hm_in, hxD⟩, ?_⟩; rw [slabSweepQ_cons]; unfold slabStepW slabStepOpt
        rw [hcU, hcD, hfind hm_in,
          show (if false = true then (0 : Int) else 1) + (0 : Nat) - (1 : Nat) = 0 from rfl,
          show (if false = true then (0 : Int) else 1) = 1 from rfl, h1, h0]
        exact congrArg (· :: _) (hclip_self yHi yLo hyD.1 hyD.2 hneY.symm)
      · have hu_in : eDir ∈ up' := (hdir eDir).1.mpr ⟨hem, hyD.1, hyD.2⟩
        have hm_in := List.mem_append_left dn' hu_in
        have hcU := countP_uniq_one_priv up' eDir yMid xm hup'_nd hu_in hxD fun e' he' hxe' =>
          huniq e' (((hdir e').1.mp he').1) eDir hem (hxe'.trans hxD.symm)
        have hcD : dn'.countP (fun x => decide (xAtYQ x.a x.b yMid = xm)) = 0 :=
          List.countP_eq_zero.mpr fun e' he' hd => hneY
            (((huniq e' (((hdir e').2.mp he').1) eDir hem
              ((of_decide_eq_true hd).trans hxD.symm)) ▸ hyD.1).symm.trans
              (((hdir e').2.mp he').2.1))
        refine ⟨⟨eDir, hm_in, hxD⟩, ?_⟩; rw [slabSweepQ_cons]; unfold slabStepW slabStepOpt
        rw [hcU, hcD, hfind hm_in,
          show (if true = true then (0 : Int) else 1) + (1 : Nat) - (0 : Nat) = 1 from rfl,
          show (if true = true then (0 : Int) else 1) = 0 from rfl, h0, h1]
        exact congrArg (· :: _) (hclip_self yLo yHi hyD.1 hyD.2 hneY)
  have hloop : ∀ (xs0 : List Rat) (wSPrev wCPrev : Int), xs0.Pairwise (· < ·) →
      (∀ e ∈ boolSlabSweepQ ct fr upS dnS upC dnC yLo yHi yMid wSPrev wCPrev xs0, e ∈ emit) →
      (∀ xm ∈ xs0, ∀ e ∈ emit, xAtYQ e.a e.b yMid = xm →
        e ∈ boolSlabSweepQ ct fr upS dnS upC dnC yLo yHi yMid wSPrev wCPrev xs0) →
      slabSweepQ fr' up' dn' yLo yHi yMid
        (if boolOp ct (fillPred fr wSPrev) (fillPred fr wCPrev) then 1 else 0)
        (xs0.filter fun xm => decide (xm ∈ xs')) =
      boolSlabSweepQ ct fr upS dnS upC dnC yLo yHi yMid wSPrev wCPrev xs0 := by
    intro xs0; induction xs0 with
    | nil => intro _ _ _ _ _; rfl
    | cons xm rest ih =>
      intro wSPrev wCPrev hpw hsub hback; have p := List.pairwise_cons.mp hpw
      have hhead_x : ∀ e ∈ (boolStepOpt ct fr all yLo yHi yMid xm wSPrev wCPrev
          (boolStepW upS dnS yMid xm wSPrev) (boolStepW upC dnC yMid xm wCPrev)).toList,
          xAtYQ e.a e.b yMid = xm := fun e he => by
        rcases boolStepOpt_isClip he with ⟨e0, he0, hx, hf⟩
        exact (xAtYQ_clip_dir yMid (hspan e0 he0) hneY hf).trans hx
      have hnot_rest : ∀ e ∈ boolSlabSweepQ ct fr upS dnS upC dnC yLo yHi yMid
          (boolStepW upS dnS yMid xm wSPrev) (boolStepW upC dnC yMid xm wCPrev) rest,
          xAtYQ e.a e.b yMid ≠ xm := fun e hm hxe => by
        rcases (boolSlabSweepQ_mem_spec ct fr upS dnS upC dnC yLo yHi yMid hyLt hspan _ _
          rest p.2).1 e hm with ⟨x, hx, e', he', he'x, hf'⟩
        rw [xAtYQ_clip_dir yMid (hspan e' he') hneY hf', he'x] at hxe
        exact Rat.lt_irrefl (hxe ▸ p.1 x hx)
      have hback_r : ∀ x ∈ rest, ∀ e ∈ emit, xAtYQ e.a e.b yMid = x →
          e ∈ boolSlabSweepQ ct fr upS dnS upC dnC yLo yHi yMid
            (boolStepW upS dnS yMid xm wSPrev) (boolStepW upC dnC yMid xm wCPrev) rest :=
        fun x hx e he hxe => by
          have hm := hback x (List.mem_cons_of_mem _ hx) e he hxe; rw [boolSlabSweepQ_cons] at hm
          exact (List.mem_append.mp hm).elim
            (fun hh => absurd ((hxe.symm.trans (hhead_x e hh)) ▸ p.1 x hx) Rat.lt_irrefl) id
      have hrec := ih (boolStepW upS dnS yMid xm wSPrev) (boolStepW upC dnC yMid xm wCPrev) p.2
        (fun e he => hsub e (by rw [boolSlabSweepQ_cons]; exact List.mem_append_right _ he))
        hback_r
      have hnin_of_none : boolStepOpt ct fr all yLo yHi yMid xm wSPrev wCPrev
          (boolStepW upS dnS yMid xm wSPrev) (boolStepW upC dnC yMid xm wCPrev) = none →
          xm ∉ xs' := fun hnone hm' => by
        rcases (hxs' xm).mp hm' with ⟨e, he, hxe⟩
        have hb := hback xm (List.mem_cons_self ..) e (hmem_s e he) hxe
        rw [boolSlabSweepQ_cons, hnone] at hb; exact hnot_rest e hb hxe
      rw [boolSlabSweepQ_cons] at hsub ⊢
      generalize hwSC : boolStepW upS dnS yMid xm wSPrev = wSCurr at hnin_of_none hrec hsub ⊢
      generalize hwCC : boolStepW upC dnC yMid xm wCPrev = wCCurr at hnin_of_none hrec hsub ⊢
      cases hopt : boolStepOpt ct fr all yLo yHi yMid xm wSPrev wCPrev wSCurr wCCurr with
      | none =>
        simp only [List.filter_cons, hnin_of_none hopt, decide_false, Bool.false_eq_true,
          ↓reduceIte, Option.toList_none, List.nil_append]
        have hsame : boolOp ct (fillPred fr wSPrev) (fillPred fr wCPrev) =
            boolOp ct (fillPred fr wSCurr) (fillPred fr wCCurr) := by
          unfold boolStepOpt at hopt
          cases hf : all.find? (fun e => decide (xAtYQ e.a e.b yMid = xm)) with
          | none =>
            have hnone := List.find?_eq_none.mp hf
            have hwS_eq : wSCurr = wSPrev := by
              rw [← hwSC]; unfold boolStepW
              rw [List.countP_eq_zero.mpr fun e he hd =>
                    hnone e (List.mem_append_left _
                      (List.mem_append_left _ (List.mem_append_left _ he))) hd,
                  List.countP_eq_zero.mpr fun e he hd =>
                    hnone e (List.mem_append_left _
                      (List.mem_append_left _ (List.mem_append_right _ he))) hd,
                  Int.natCast_zero, Int.add_zero, Int.sub_zero]
            have hwC_eq : wCCurr = wCPrev := by
              rw [← hwCC]; unfold boolStepW
              rw [List.countP_eq_zero.mpr fun e he hd =>
                    hnone e (List.mem_append_left _ (List.mem_append_right _ he)) hd,
                  List.countP_eq_zero.mpr fun e he hd =>
                    hnone e (List.mem_append_right _ he) hd,
                  Int.natCast_zero, Int.add_zero, Int.sub_zero]
            rw [hwS_eq, hwC_eq]
          | some e0 =>
            rw [hf] at hopt; dsimp only at hopt
            cases hL : boolOp ct (fillPred fr wSPrev) (fillPred fr wCPrev) <;>
            cases hR : boolOp ct (fillPred fr wSCurr) (fillPred fr wCCurr) <;>
              rw [hL, hR] at hopt <;> first | rfl | cases hopt
        rw [hsame]; exact hrec
      | some eDir =>
        have hem : eDir ∈ emit := hsub eDir (by rw [hopt]; exact List.mem_cons_self ..)
        have hmem : eDir ∈ (boolStepOpt ct fr all yLo yHi yMid xm
            wSPrev wCPrev wSCurr wCCurr).toList := by rw [hopt]; exact List.mem_cons_self ..
        rcases boolStepOpt_some ct fr all yLo yHi yMid xm wSPrev wCPrev wSCurr wCCurr eDir hmem
          with ⟨e0, he0, hx0, hbr⟩
        have hgo : ∀ (b : Bool),
            boolOp ct (fillPred fr wSPrev) (fillPred fr wCPrev) = !b →
            boolOp ct (fillPred fr wSCurr) (fillPred fr wCCurr) = b →
            IsClipOf eDir e0 yLo yHi →
            (if b then eDir.a.y = yLo ∧ eDir.b.y = yHi else eDir.a.y = yHi ∧ eDir.b.y = yLo) →
            slabSweepQ fr' up' dn' yLo yHi yMid
              (if boolOp ct (fillPred fr wSPrev) (fillPred fr wCPrev) then 1 else 0)
              ((xm :: rest).filter fun xm => decide (xm ∈ xs')) =
            (some eDir).toList ++
              boolSlabSweepQ ct fr upS dnS upC dnC yLo yHi yMid wSCurr wCCurr rest :=
          fun b hL hR hcl hyD => by
            have hxD := (xAtYQ_clip_dir yMid (hspan e0 he0) hneY hcl).trans hx0
            have re := hreemit xm b eDir (rest.filter fun xm => decide (xm ∈ xs')) hem hxD hyD
            rw [hL]; rw [hR] at hrec
            cases b <;> (simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
              List.filter_cons, (hxs' xm).mpr re.1, decide_true, Option.toList_some,
              List.singleton_append]; exact re.2.trans (congrArg (eDir :: ·) hrec))
        exact hbr.elim
          (fun h => hgo true h.1 h.2.1 (Or.inl h.2.2) ⟨h.2.2 ▸ rfl, h.2.2 ▸ rfl⟩)
          fun h => hgo false h.1 h.2.1 (Or.inr h.2.2) ⟨h.2.2 ▸ rfl, h.2.2 ▸ rfl⟩
  have hxs'_eq : xs' = xs0All.filter (fun xm => decide (xm ∈ xs')) :=
    pairwise_lt_eq_of_mem (fun a b => decide (a < b)) (fun a => (ratLt_spec a a a).1)
      (fun a b c => (ratLt_spec a b c).2.1) _ _
      (List.Pairwise.imp (fun h => decide_eq_true h) (sortDedup_rat_pairwise _))
      ((List.Pairwise.imp (fun h => decide_eq_true h) (sortDedup_rat_pairwise _)).filter _)
      fun x => by
        simp only [List.mem_filter, decide_eq_true_eq]
        refine ⟨fun hx => ⟨?_, hx⟩, (·.2)⟩
        rcases (hxs' x).mp hx with ⟨e, he, rfl⟩
        have hem_e : e ∈ boolSlabSweepQ ct fr upS dnS upC dnC yLo yHi yMid 0 0 xs0All := hmem_s e he
        rcases (boolSlabSweepQ_mem_spec ct fr upS dnS upC dnC yLo yHi yMid hyLt hspan 0 0 _
          (sortDedup_rat_pairwise _)).1 e hem_e with ⟨xm, hxm, e0, he0, he0x, hf⟩
        rwa [xAtYQ_clip_dir yMid (hspan e0 he0) hneY hf, he0x]
  have hfin := hloop xs0All 0 0 (sortDedup_rat_pairwise _) (fun _ h => h) fun _ _ _ h _ => h
  rw [fillPred_zero, boolOp_false_false] at hfin
  change slabSweepQ fr' up' dn' yLo yHi yMid 0 xs' =
    boolSlabSweepQ ct fr upS dnS upC dnC yLo yHi yMid 0 0 xs0All
  rw [hxs'_eq]; exact hfin

private theorem unionEdgesExactQ_boolEdgesExactQ_idem (ct : ClipType) (fr fr' : FillRule)
    (esSubj esClip : List DirectedEdgeQ)
    (h1 : fillPred fr' 1 = true) (h0 : fillPred fr' 0 = false) :
    unionEdgesExactQ fr' (boolEdgesExactQ ct fr esSubj esClip) =
      boolEdgesExactQ ct fr esSubj esClip := by
  let es := esSubj ++ esClip; let out := boolEdgesExactQ ct fr esSubj esClip
  have hpwY := scanYsQ_pairwise es; have hpwY' := scanYsQ_pairwise out
  have hsubY := scanYsQ_bool_subset ct fr esSubj esClip
  have hnest : ∀ (a b a' b' : Rat), (a, b) ∈ scanSlabsQ (scanYsQ es) →
      (a', b') ∈ scanSlabsQ (scanYsQ out) → a ≤ a' → b' ≤ b → a' = a ∧ b' = b :=
    fun a b a' b' hsl hsl' hlo hhi => by
      have p' := scanSlabsQ_mem_props hpwY' (a', b') hsl'
      have hno := (scanSlabsQ_mem_props hpwY (a, b) hsl).2.2.2
      exact ⟨if h : a < a' then absurd ⟨h, rat_lt_of_lt_of_le p'.1 hhi⟩ (hno a' (hsubY a' p'.2.1))
        else Rat.le_antisymm (Rat.not_lt.mp h) hlo,
        if h : b' < b then absurd ⟨rat_lt_of_le_of_lt hlo p'.1, h⟩ (hno b' (hsubY b' p'.2.2.1))
        else Rat.le_antisymm hhi (Rat.not_lt.mp h)⟩
  unfold unionEdgesExactQ boolEdgesExactQ
  apply sortDedup_eq_of_mem edgeQLt (fun a => (edgeQLt_spec a a a).1)
    (fun a b c => (edgeQLt_spec a b c).2.1) (fun a b => (edgeQLt_spec a b b).2.2)
  intro e; constructor
  · intro he; rcases List.mem_flatMap.mp he with ⟨s', hsl', hem'⟩
    have hyLt' := (scanSlabsQ_mem_props hpwY' s' hsl').1
    rcases (slabEmitQ_spec fr' out s'.1 s'.2 hyLt').1 e hem' with ⟨e0, he0_o, hs0, _⟩
    rcases boolEdgesExactQ_slab he0_o with ⟨a, b, hsl, hem0, hyLt⟩
    have hlu : a ≤ s'.1 ∧ s'.2 ≤ b := by
      rcases (boolSlabEmitQ_ends hyLt hem0).2.2.2.2 with ⟨ea, eb⟩ | ⟨ea, eb⟩ <;>
        rcases hs0 with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> rw [ea, eb] at *
      · exact ⟨x1, x2⟩
      · exact absurd (rat_lt_of_lt_of_le hyLt
          (Rat.le_trans x1 (Rat.le_trans (Rat.le_of_lt hyLt') x2))) Rat.lt_irrefl
      · exact absurd (rat_lt_of_lt_of_le hyLt
          (Rat.le_trans x1 (Rat.le_trans (Rat.le_of_lt hyLt') x2))) Rat.lt_irrefl
      · exact ⟨x1, x2⟩
    have heq := hnest a b s'.1 s'.2 hsl (by cases s'; exact hsl') hlu.1 hlu.2
    have hsl_s' : s' ∈ scanSlabsQ (scanYsQ es) := by
      cases s'; dsimp only at heq; rw [heq.1, heq.2]; exact hsl
    change e ∈ slabEmitQ fr' out s'.1 s'.2 at hem'
    rw [slabEmitQ_bool_idempotent_on_slab ct fr fr' esSubj esClip h1 h0 s'.1 s'.2
      (by cases s'; exact hsl_s')] at hem'
    exact List.mem_flatMap.mpr ⟨s', hsl_s', hem'⟩
  · intro he; rcases List.mem_flatMap.mp he with ⟨s, hsl, hem⟩
    have he_o : e ∈ out := (sortDedup_mem edgeQLt _ e).mpr he
    have p := scanSlabsQ_mem_props hpwY s hsl
    have hab_in : s.1 ∈ scanYsQ out ∧ s.2 ∈ scanYsQ out := by
      have ha_in : e.a.y ∈ scanYsQ out :=
        (sortDedup_mem _ _ _).mpr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, he_o, by simp⟩))
      have hb_in : e.b.y ∈ scanYsQ out :=
        (sortDedup_mem _ _ _).mpr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, he_o, by simp⟩))
      exact ((boolSlabEmitQ_ends p.1 hem).2.2.2.2).elim
        (fun h => ⟨h.1 ▸ ha_in, h.2 ▸ hb_in⟩) fun h => ⟨h.2 ▸ hb_in, h.1 ▸ ha_in⟩
    have hsl' : s ∈ scanSlabsQ (scanYsQ out) := by
      cases s
      exact scanSlabsQ_complete hpwY' _ _ hab_in.1 hab_in.2 p.1 fun y hy => p.2.2.2 y (hsubY y hy)
    exact List.mem_flatMap.mpr ⟨s, hsl', by
      change e ∈ slabEmitQ fr' out s.1 s.2
      rw [slabEmitQ_bool_idempotent_on_slab ct fr fr' esSubj esClip h1 h0 s.1 s.2
        (by cases s; exact hsl)]
      exact hem⟩

/--
  `boolEdgesExactQ_boundary_integrity`:
  For EVERY `ct`, `fr`, `esSubj`, `esClip`, `out := boolEdgesExactQ ct fr esSubj esClip` satisfies:
  1. `NoZeroWidthBridgesQ out` (zero degenerate edges, zero duplicate/opposing bridges, zero
     interior crossings);
  2. `NoCrossingOrTJunctionQ out` (zero proper interior crossings and zero T-junctions);
  3. Winding is strictly in `{0, 1}` at every `q : PtQ`;
  4. Exact 1-pass canonical idempotence under re-union (`unionEdgesExactQ .nonZero out = out`,
     and `unionEdgesExactQ fr' out = out` for every `fr'` with `fillPred fr' 1 = true` and
     `fillPred fr' 0 = false`).
-/
public theorem boolEdgesExactQ_boundary_integrity (ct : ClipType) (fr : FillRule)
    (esSubj esClip : List DirectedEdgeQ) :
    let out := boolEdgesExactQ ct fr esSubj esClip
    NoZeroWidthBridgesQ out ∧
    NoCrossingOrTJunctionQ out ∧
    (∀ q : PtQ, totalWindingEdgesQ out q = 0 ∨ totalWindingEdgesQ out q = 1) ∧
    unionEdgesExactQ .nonZero out = out ∧
    (∀ fr' : FillRule, fillPred fr' 1 = true → fillPred fr' 0 = false →
      unionEdgesExactQ fr' out = out) := by
  dsimp only
  have hbf := boolEdgesExactQ_noZeroWidthBridges ct fr esSubj esClip
  refine ⟨hbf, noZeroWidthBridges_to_noCrossingOrTJunction _ hbf, fun q => ?_,
    unionEdgesExactQ_boolEdgesExactQ_idem ct fr .nonZero esSubj esClip rfl rfl,
    fun fr' h1 h0 => unionEdgesExactQ_boolEdgesExactQ_idem ct fr fr' esSubj esClip h1 h0⟩
  rw [boolEdgesExactQ_winding_eq ct fr esSubj esClip q]
  cases boolOp ct (fillPred fr (totalWindingEdgesQ esSubj q))
                  (fillPred fr (totalWindingEdgesQ esClip q))
  · exact Or.inl rfl
  · exact Or.inr rfl

end LeanQbe.T.Examples.Clipper2.Proofs
