/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith
public import LeanQbe.T.Examples.Clipper2.Ref.RectClip
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit
import LeanQbe.T.Examples.Clipper2.Proofs.CoreMath

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.RectClipMath: Machine-checked Track A core proofs for
  `LeanQbe.T.Examples.Clipper2.Ref.RectClip` (legacy Fix R1, closest-crossing & `RectClipLines64`
  end-to-end proofs live in `RectClipLinesMath`, Track B fixed-width `Int64` 128/64-bit proofs
  live in `RectClipArithMath`, and IEEE-754 binary64 error bounds live in `RectClipFloatMath`).
  Proves:
  1. `getLocation_sound`: exact classification of boundary, strictly inside, and strictly
     outside points.
  2. **Track A (`getSegmentIntersectionExact_spec`)**: commit `096fe98` exact `Int`/`Rat`
     `GetSegmentIntersection` satisfies exact `SegsIntersectSpecQ ... true`, `onAxisAlignedEdge`,
     `0` normal error, AND `≤ 1/2` tangential error relative to `exactCrossingQ`.
  3. **Track A (`getRectIntersectionExact_on_boundary`)**: every crossing returned by
     `getRectIntersectionExact` lies on the returned side of `r`, inside `r`, satisfies
     `SegsIntersectSpecQ`, and has `≤ 1/2` coordinate error.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Local `Int`/`Rat`/`Bool` Helpers -/

private theorem rm_i_sub_ne {a b : Int} (h : a ≠ b) : a - b ≠ 0 :=
  fun hz => h (Int.eq_of_sub_eq_zero hz)
private theorem rm_i_min_le_max (a b : Int) : min a b ≤ max a b :=
  Int.le_trans (i_min_le_l a b) (i_le_max_l a b)
private theorem rm_i_le_min {x a b : Int} (h1 : x ≤ a) (h2 : x ≤ b) : x ≤ min a b := by
  change x ≤ (if a ≤ b then a else b)
  exact if h : a ≤ b then ite_eq_left h ▸ h1 else ite_eq_right h ▸ h2
private theorem rm_i_max_le {a b x : Int} (h1 : a ≤ x) (h2 : b ≤ x) : max a b ≤ x := by
  change (if a ≤ b then b else a) ≤ x
  exact if h : a ≤ b then ite_eq_left h ▸ h2 else ite_eq_right h ▸ h1
private theorem rm_i_min_eq_l {a b : Int} (h : a ≤ b) : min a b = a := ite_eq_left h
private theorem rm_i_min_eq_r {a b : Int} (h : b ≤ a) : min a b = b := by
  change (if a ≤ b then a else b) = b
  exact if h1 : a ≤ b then ite_eq_left h1 ▸ Int.le_antisymm h1 h else ite_eq_right h1
private theorem rm_i_max_eq_r {a b : Int} (h : a ≤ b) : max a b = b := ite_eq_left h
private theorem rm_i_max_eq_l {a b : Int} (h : b ≤ a) : max a b = a := by
  change (if a ≤ b then b else a) = a
  exact if h1 : a ≤ b then ite_eq_left h1 ▸ Int.le_antisymm h h1 else ite_eq_right h1
private theorem rm_i_between_of_iff {a b c : Int} (h : a > b ↔ a < c) :
    min b c ≤ a ∧ a ≤ max b c := by
  by_cases h1 : a > b
  · exact ⟨i_min_le_of_le (Or.inl (Int.le_of_lt h1)),
      i_le_max_of_le (Or.inr (Int.le_of_lt (h.mp h1)))⟩
  · exact ⟨i_min_le_of_le (Or.inr (Int.not_lt.mp fun hc => h1 (h.mpr hc))),
      i_le_max_of_le (Or.inl (Int.not_lt.mp h1))⟩
private theorem rm_rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem rm_rat_neg_mul_neg (a b : Rat) : -a * -b = a * b := by
  rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
private theorem rm_rat_mul_right_comm (a b c : Rat) : a * b * c = a * c * b := by
  rw [Rat.mul_assoc, Rat.mul_comm b c, ← Rat.mul_assoc]
private theorem rm_rat_add_sub_cancel_l (a b : Rat) : a + (b - a) = b := by
  rw [Rat.add_comm, Rat.sub_add_cancel]
private theorem rm_rat_zero_div_one : (0 : Rat) = ((0 : Int) : Rat) / ((1 : Int) : Rat) := by
  rw [Rat.div_def, Rat.intCast_zero, Rat.zero_mul]

public theorem rc_clampInt_bounds (v lo hi : Int) (h : lo ≤ hi) :
    lo ≤ clampInt v lo hi ∧ clampInt v lo hi ≤ hi := by
  unfold clampInt; by_cases h1 : v < lo
  · simp only [h1, ↓reduceIte]; exact ⟨Int.le_refl _, h⟩
  · simp only [h1, ↓reduceIte]
    by_cases h2 : v > hi
    · simp only [h2, ↓reduceIte]; exact ⟨h, Int.le_refl _⟩
    · simp only [h2, ↓reduceIte]; exact ⟨Int.not_lt.mp h1, Int.not_lt.mp h2⟩

private theorem rm_ite_pred {α : Type} {c : Prop} [Decidable c] {a b : α} {P : α → Prop}
    (ht : c → P a) (hf : ¬ c → P b) : P (if c then a else b) :=
  if h : c then ite_eq_left h ▸ ht h else ite_eq_right h ▸ hf h

public theorem getLocation_sound (r : Rect64) (hvalid : r.left < r.right ∧ r.top < r.bottom)
    (pt : Point64) :
    ((getLocation r pt).1 = false → r.containsPtClosed pt = true ∧
      ((getLocation r pt).2 = .left ∧ pt.x = r.left ∨
       (getLocation r pt).2 = .right ∧ pt.x = r.right ∨
       (getLocation r pt).2 = .top ∧ pt.y = r.top ∨
       (getLocation r pt).2 = .bottom ∧ pt.y = r.bottom)) ∧
    ((getLocation r pt).1 = true ∧ (getLocation r pt).2 = .inside →
      r.containsPt pt = true) ∧
    ((getLocation r pt).1 = true ∧ (getLocation r pt).2 ≠ .inside →
      r.containsPtClosed pt = false) := by
  let P : Bool × RectLocation → Prop := fun res =>
    (res.1 = false → r.containsPtClosed pt = true ∧
      (res.2 = .left ∧ pt.x = r.left ∨
       res.2 = .right ∧ pt.x = r.right ∨
       res.2 = .top ∧ pt.y = r.top ∨
       res.2 = .bottom ∧ pt.y = r.bottom)) ∧
    (res.1 = true ∧ res.2 = .inside → r.containsPt pt = true) ∧
    (res.1 = true ∧ res.2 ≠ .inside → r.containsPtClosed pt = false)
  change P (getLocation r pt); unfold getLocation
  have hcl : ∀ (h1 : r.left ≤ pt.x) (h2 : pt.x ≤ r.right)
      (h3 : r.top ≤ pt.y) (h4 : pt.y ≤ r.bottom), r.containsPtClosed pt = true := by
    intro h1 h2 h3 h4; unfold Rect64.containsPtClosed
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  have hout : ∀ (s : RectLocation), s ≠ .inside →
      (pt.x < r.left ∨ pt.x > r.right ∨ pt.y < r.top ∨ pt.y > r.bottom) → P (true, s) := by
    intro s hs hor
    refine ⟨(fun h1 => Bool.noConfusion h1), (fun h1 => absurd h1.2 hs), fun _ => ?_⟩
    unfold Rect64.containsPtClosed
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    rcases hor with h1 | h2 | h3 | h4
    · exact Or.inl (Or.inl (Or.inl (Int.not_le.mpr h1)))
    · exact Or.inl (Or.inl (Or.inr (Int.not_le.mpr h2)))
    · exact Or.inl (Or.inr (Int.not_le.mpr h3))
    · exact Or.inr (Int.not_le.mpr h4)
  apply rm_ite_pred (P := P)
  · intro hL; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL
    exact ⟨fun _ => ⟨hcl (hL.1.1 ▸ Int.le_refl _) (hL.1.1 ▸ Int.le_of_lt hvalid.1) hL.1.2 hL.2,
      Or.inl ⟨rfl, hL.1.1⟩⟩, (fun h1 => Bool.noConfusion h1.1), (fun h1 => Bool.noConfusion h1.1)⟩
  · intro hL; apply rm_ite_pred (P := P)
    · intro hR; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hR
      exact ⟨fun _ => ⟨hcl (hR.1.1 ▸ Int.le_of_lt hvalid.1) (hR.1.1 ▸ Int.le_refl _) hR.1.2 hR.2,
        Or.inr (Or.inl ⟨rfl, hR.1.1⟩)⟩, (fun h1 => Bool.noConfusion h1.1),
        (fun h1 => Bool.noConfusion h1.1)⟩
    · intro hR; apply rm_ite_pred (P := P)
      · intro hT; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hT
        exact ⟨fun _ => ⟨hcl hT.1.2 hT.2 (hT.1.1 ▸ Int.le_refl _) (hT.1.1 ▸ Int.le_of_lt hvalid.2),
          Or.inr (Or.inr (Or.inl ⟨rfl, hT.1.1⟩))⟩, (fun h1 => Bool.noConfusion h1.1),
          (fun h1 => Bool.noConfusion h1.1)⟩
      · intro hT; apply rm_ite_pred (P := P)
        · intro hB; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hB
          exact ⟨fun _ => ⟨hcl hB.1.2 hB.2 (hB.1.1 ▸ Int.le_of_lt hvalid.2)
            (hB.1.1 ▸ Int.le_refl _), Or.inr (Or.inr (Or.inr ⟨rfl, hB.1.1⟩))⟩,
            (fun h1 => Bool.noConfusion h1.1), (fun h1 => Bool.noConfusion h1.1)⟩
        · intro hB; apply rm_ite_pred (P := P)
          · intro hxL; exact hout .left (by decide) (Or.inl hxL)
          · intro hxL; apply rm_ite_pred (P := P)
            · intro hxR; exact hout .right (by decide) (Or.inr (Or.inl hxR))
            · intro hxR; apply rm_ite_pred (P := P)
              · intro hyT; exact hout .top (by decide) (Or.inr (Or.inr (Or.inl hyT)))
              · intro hyT; apply rm_ite_pred (P := P)
                · intro hyB; exact hout .bottom (by decide) (Or.inr (Or.inr (Or.inr hyB)))
                · intro hyB
                  refine ⟨(fun h1 => Bool.noConfusion h1), fun _ => ?_, fun h1 => absurd rfl h1.2⟩
                  unfold Rect64.containsPt; simp only [Bool.and_eq_true, decide_eq_true_eq]
                  have hgeL := Int.not_lt.mp hxL; have hleR := Int.not_lt.mp hxR
                  have hgeT := Int.not_lt.mp hyT; have hleB := Int.not_lt.mp hyB
                  have hne_of : ∀ {a b c d e f : Int},
                      ¬ ((a == b && decide (c ≥ d) && decide (e ≤ f)) = true) →
                      d ≤ c → e ≤ f → a ≠ b := fun h h1 h2 hab =>
                    h (by simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
                          exact ⟨⟨hab, h1⟩, h2⟩)
                  exact ⟨⟨⟨i_lt_of_le_ne hgeL (Ne.symm (hne_of hL hgeT hleB)),
                      i_lt_of_le_ne hleR (hne_of hR hgeT hleB)⟩,
                    i_lt_of_le_ne hgeT (Ne.symm (hne_of hT hgeL hleR))⟩,
                    i_lt_of_le_ne hleB (hne_of hB hgeL hleR)⟩

public theorem rc_rect_dispatch_mem {r : Rect64} {p : Point64} {loc outLoc : RectLocation}
    {ip : Point64} {oL oT oR oB : Option Point64}
    (h : (match loc with
      | .left => match oL with
        | some q => some (.left, q)
        | none => if p.y < r.top then
            match oT with
            | some q => some (.top, q)
            | none => match oB with | some q => some (.bottom, q) | none => none
          else match oB with | some q => some (.bottom, q) | none => none
      | .top => match oT with
        | some q => some (.top, q)
        | none => if p.x < r.left then
            match oL with
            | some q => some (.left, q)
            | none => match oR with | some q => some (.right, q) | none => none
          else match oR with | some q => some (.right, q) | none => none
      | .right => match oR with
        | some q => some (.right, q)
        | none => if p.y < r.top then
            match oT with
            | some q => some (.top, q)
            | none => match oB with | some q => some (.bottom, q) | none => none
          else match oB with | some q => some (.bottom, q) | none => none
      | .bottom => match oB with
        | some q => some (.bottom, q)
        | none => if p.x < r.left then
            match oL with
            | some q => some (.left, q)
            | none => match oR with | some q => some (.right, q) | none => none
          else match oR with | some q => some (.right, q) | none => none
      | .inside => match oL with
        | some q => some (.left, q)
        | none => match oT with
          | some q => some (.top, q)
          | none => match oR with
            | some q => some (.right, q)
            | none => match oB with | some q => some (.bottom, q) | none => none) =
      some (outLoc, ip)) :
    (outLoc = .left ∧ oL = some ip) ∨ (outLoc = .right ∧ oR = some ip) ∨
    (outLoc = .top ∧ oT = some ip) ∨ (outLoc = .bottom ∧ oB = some ip) := by
  have hs : ∀ (s : RectLocation) (q : Point64),
      some (s, q) = some (outLoc, ip) → outLoc = s ∧ some q = some ip := by
    intro s q h0; simp only [Option.some.injEq, Prod.mk.injEq] at h0
    rcases h0 with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  have h1 : ∀ (s : RectLocation) (o : Option Point64),
      (match o with | some q => some (s, q) | none => none) = some (outLoc, ip) →
      outLoc = s ∧ o = some ip := by
    intro s o ho; cases o with | none => cases ho | some q => exact hs s q ho
  have h2 : ∀ (s1 s2 : RectLocation) (o1 o2 : Option Point64),
      (match o1 with
       | some q => some (s1, q)
       | none => match o2 with | some q => some (s2, q) | none => none) = some (outLoc, ip) →
      (outLoc = s1 ∧ o1 = some ip) ∨ (outLoc = s2 ∧ o2 = some ip) := by
    intro s1 s2 o1 o2 ho
    cases o1 with
    | none => exact Or.inr (h1 s2 o2 ho)
    | some q => exact Or.inl (hs s1 q ho)
  have hcond : ∀ (P : Prop) [Decidable P] (s1 s2 : RectLocation) (o1 o2 : Option Point64),
      (if P then
        match o1 with
        | some q => some (s1, q)
        | none => match o2 with | some q => some (s2, q) | none => none
       else match o2 with | some q => some (s2, q) | none => none) = some (outLoc, ip) →
      (outLoc = s1 ∧ o1 = some ip) ∨ (outLoc = s2 ∧ o2 = some ip) := by
    intro P _ s1 s2 o1 o2 h0; split at h0
    · exact h2 s1 s2 o1 o2 h0
    · exact Or.inr (h1 s2 o2 h0)
  cases loc <;> dsimp only at h
  · cases hL : oL <;> rw [hL] at h
    · exact Or.inr (Or.inr (hcond (p.y < r.top) .top .bottom oT oB h))
    · exact Or.inl (hs _ _ h)
  · cases hT : oT <;> rw [hT] at h
    · exact (hcond (p.x < r.left) .left .right oL oR h).elim Or.inl (fun h' => Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inl (hs _ _ h)))
  · cases hR : oR <;> rw [hR] at h
    · exact Or.inr (Or.inr (hcond (p.y < r.top) .top .bottom oT oB h))
    · exact Or.inr (Or.inl (hs _ _ h))
  · cases hB : oB <;> rw [hB] at h
    · exact (hcond (p.x < r.left) .left .right oL oR h).elim Or.inl (fun h' => Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr (hs _ _ h)))
  · cases hL : oL <;> rw [hL] at h
    · cases hT : oT <;> rw [hT] at h
      · exact (h2 .right .bottom oR oB h).elim
          (fun h' => Or.inr (Or.inl h')) (fun h' => Or.inr (Or.inr (Or.inr h')))
      · exact Or.inr (Or.inr (Or.inl (hs _ _ h)))
    · exact Or.inl (hs _ _ h)

public theorem rc_onAxis_containsPtClosed (r : Rect64) {eA eB q : Point64}
    (hb : r.left ≤ eA.x ∧ eA.x ≤ r.right ∧ r.left ≤ eB.x ∧ eB.x ≤ r.right ∧
          r.top ≤ eA.y ∧ eA.y ≤ r.bottom ∧ r.top ≤ eB.y ∧ eB.y ≤ r.bottom)
    (hon : onAxisAlignedEdge q eA eB) :
    r.containsPtClosed q = true := by
  unfold onAxisAlignedEdge at hon; unfold Rect64.containsPtClosed
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rcases hon with ⟨_, hx, h1, h2⟩ | ⟨_, hy, h1, h2⟩
  · exact ⟨⟨⟨hx ▸ hb.1, hx ▸ hb.2.1⟩,
      Int.le_trans (rm_i_le_min hb.2.2.2.2.1 hb.2.2.2.2.2.2.1) h1⟩,
      Int.le_trans h2 (rm_i_max_le hb.2.2.2.2.2.1 hb.2.2.2.2.2.2.2)⟩
  · exact ⟨⟨⟨Int.le_trans (rm_i_le_min hb.1 hb.2.2.1) h1,
      Int.le_trans h2 (rm_i_max_le hb.2.1 hb.2.2.2.1)⟩,
      hy ▸ hb.2.2.2.2.1⟩, hy ▸ hb.2.2.2.2.2.1⟩

/-! ## Track A: Exact Arithmetic (`getSegmentIntersectionExact`, `getRectIntersectionExact`) -/

private theorem int_mul_pos_iff (a b : Int) :
    0 < a * b ↔ (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0) := by
  constructor
  · intro h
    by_cases ha : 0 < a
    · left; refine ⟨ha, ?_⟩
      by_cases hb : 0 < b
      · exact hb
      · exfalso
        have hnn :=
          Int.mul_nonneg (Int.le_of_lt ha) (Int.neg_nonneg_of_nonpos (Int.not_lt.mp hb))
        rw [Int.mul_neg] at hnn
        have hle := Int.neg_le_neg hnn; rw [Int.neg_neg, Int.neg_zero] at hle
        exact Int.not_lt.mpr hle h
    · by_cases ha0 : a = 0
      · subst ha0; rw [Int.zero_mul] at h; exact absurd h (Int.lt_irrefl 0)
      · have han : a < 0 := i_lt_of_le_ne (Int.not_lt.mp ha) ha0
        right; refine ⟨han, ?_⟩
        by_cases hb : b < 0
        · exact hb
        · exfalso
          have hnn := Int.mul_nonneg (Int.le_of_lt (Int.neg_pos_of_neg han)) (Int.not_lt.mp hb)
          rw [Int.neg_mul] at hnn
          have hle := Int.neg_le_neg hnn; rw [Int.neg_neg, Int.neg_zero] at hle
          exact Int.not_lt.mpr hle h
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact Int.mul_pos ha hb
    · have hp := Int.mul_pos (Int.neg_pos_of_neg ha) (Int.neg_pos_of_neg hb)
      rwa [Int.neg_mul_neg] at hp

private theorem rat_intCast_ne_zero {n : Int} (h : n ≠ 0) : (n : Rat) ≠ 0 :=
  fun heq => h (Rat.intCast_inj.mp (by rw [heq]; rfl))

private theorem rat_mul_right_cancel {a b c : Rat} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have h1 := congrArg (· * c⁻¹) h
  rw [Rat.mul_assoc, Rat.mul_assoc, Rat.mul_inv_cancel _ hc, Rat.mul_one, Rat.mul_one] at h1
  exact h1

public theorem rc_rat_le_iff_int {a b c d : Int} (hb : 0 < b) (hd : 0 < d) :
    (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat) ↔ a * d ≤ c * b := by
  have hbQ : (0 : Rat) < (b : Rat) := Rat.intCast_pos.mpr hb
  have hdQ : (0 : Rat) < (d : Rat) := Rat.intCast_pos.mpr hd
  have hbNe : (b : Rat) ≠ 0 := rat_intCast_ne_zero (Int.ne_of_gt hb)
  have hdNe : (d : Rat) ≠ 0 := rat_intCast_ne_zero (Int.ne_of_gt hd)
  have hbdPos : (0 : Rat) < (b : Rat) * (d : Rat) := Rat.mul_pos hbQ hdQ
  have hL : (a : Rat) / (b : Rat) * ((b : Rat) * (d : Rat)) = ((a * d : Int) : Rat) := by
    rw [Rat.div_def, Rat.intCast_mul, Rat.mul_assoc, ← Rat.mul_assoc (b : Rat)⁻¹,
      Rat.inv_mul_cancel _ hbNe, Rat.one_mul]
  have hR : (c : Rat) / (d : Rat) * ((b : Rat) * (d : Rat)) = ((c * b : Int) : Rat) := by
    rw [Rat.div_def, Rat.intCast_mul, Rat.mul_comm (b : Rat) (d : Rat), Rat.mul_assoc,
      ← Rat.mul_assoc (d : Rat)⁻¹, Rat.inv_mul_cancel _ hdNe, Rat.one_mul]
  constructor
  · intro h
    have hm := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hbdPos)
    rw [hL, hR] at hm; exact Rat.intCast_le_intCast.mp hm
  · intro h
    have hm : (a : Rat) / (b : Rat) * ((b : Rat) * (d : Rat)) ≤
        (c : Rat) / (d : Rat) * ((b : Rat) * (d : Rat)) := by
      rw [hL, hR]; exact Rat.intCast_le_intCast.mpr h
    exact Rat.le_of_mul_le_mul_right hm hbdPos

public theorem rc_rat_div_cancel_mul_left {a b c : Int} (hc : c ≠ 0) :
    (((a * c : Int) : Rat) / ((b * c : Int) : Rat)) = ((a : Rat) / (b : Rat)) := by
  have hcQ : (c : Rat) ≠ 0 := rat_intCast_ne_zero hc
  rw [Rat.intCast_mul, Rat.intCast_mul, Rat.div_def, Rat.div_def, Rat.inv_mul_rev,
    Rat.mul_assoc (a : Rat), ← Rat.mul_assoc (c : Rat), Rat.mul_inv_cancel _ hcQ, Rat.one_mul]

private theorem rat_half_nonneg : (0 : Rat) ≤ (1 : Rat) / 2 := by
  have h := (rc_rat_le_iff_int (a := 0) (b := 1) (c := 1) (d := 2) (by decide) (by decide)).mpr
    (by decide)
  rw [← rm_rat_zero_div_one] at h; exact h

private theorem ratAbs_zero : ratAbs 0 = 0 := by unfold ratAbs; decide

public theorem rc_clampInt_dist_le {v lo hi : Int} {q : Rat}
    (hlo : (lo : Rat) ≤ q) (hhi : q ≤ (hi : Rat)) :
    ratAbs ((clampInt v lo hi : Rat) - q) ≤ ratAbs ((v : Rat) - q) := by
  unfold clampInt
  by_cases h1 : v < lo
  · simp only [h1, ↓reduceIte]
    have hv_le : (v : Rat) ≤ (lo : Rat) := Rat.intCast_le_intCast.mpr (Int.le_of_lt h1)
    have hsub1 : (v : Rat) - q ≤ (lo : Rat) - q := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact Rat.add_le_add_right.mpr hv_le
    have hsub2 : (lo : Rat) - q ≤ 0 := by
      rw [Rat.le_iff_sub_nonneg, Rat.sub_eq_add_neg, Rat.zero_add, Rat.neg_sub]
      exact (Rat.le_iff_sub_nonneg _ _).mp hlo
    rw [ratAbs_le_iff]
    exact ⟨Rat.le_trans (ratAbs_le_iff.mp (Rat.le_refl (a := ratAbs ((v : Rat) - q)))).1 hsub1,
      Rat.le_trans hsub2 (ratAbs_nonneg _)⟩
  · by_cases h2 : v > hi
    · simp only [h1, h2, ↓reduceIte]
      have hv_ge : (hi : Rat) ≤ (v : Rat) := Rat.intCast_le_intCast.mpr (Int.le_of_lt h2)
      have hsub1 : (hi : Rat) - q ≤ (v : Rat) - q := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact Rat.add_le_add_right.mpr hv_ge
      have hsub0 : 0 ≤ (hi : Rat) - q := (Rat.le_iff_sub_nonneg _ _).mp hhi
      have hneg : -ratAbs ((v : Rat) - q) ≤ 0 := Rat.neg_le_neg (ratAbs_nonneg _)
      rw [ratAbs_le_iff]
      exact ⟨Rat.le_trans hneg hsub0,
        Rat.le_trans hsub1 (ratAbs_le_iff.mp (Rat.le_refl (a := ratAbs ((v : Rat) - q)))).2⟩
    · simp only [h1, h2, ↓reduceIte]; exact Rat.le_refl

private theorem cross2_cyclic (a b c : Point64) : cross2 b c a = cross2 a b c := by
  unfold cross2
  have h1 : a.y - c.y = -((c.y - b.y) + (b.y - a.y)) := by
    rw [i_sub_add_sub, Int.neg_sub]
  have h2 : a.x - c.x = -((c.x - b.x) + (b.x - a.x)) := by
    rw [i_sub_add_sub, Int.neg_sub]
  rw [h1, h2, Int.mul_neg, Int.mul_neg, Int.mul_add, Int.mul_add, Int.sub_neg, Int.neg_add,
    Int.mul_comm (c.y - b.y) (c.x - b.x), Int.add_assoc (-((c.x - b.x) * (c.y - b.y))),
    Int.add_left_comm (-((c.x - b.x) * (b.y - a.y))),
    ← Int.add_assoc (-((c.x - b.x) * (c.y - b.y))),
    i_neg_add_self, Int.zero_add, Int.add_comm, Int.mul_comm (c.y - b.y) (b.x - a.x),
    Int.mul_comm (c.x - b.x) (b.y - a.y), ← Int.sub_eq_add_neg]

private theorem cross2_swapXY (a b c : Point64) :
    cross2 ⟨a.y, a.x, a.z⟩ ⟨b.y, b.x, b.z⟩ ⟨c.y, c.x, c.z⟩ = -cross2 a b c := by
  unfold cross2; dsimp only
  rw [Int.mul_comm (b.y - a.y) (c.x - b.x), Int.mul_comm (b.x - a.x) (c.y - b.y), Int.neg_sub]

private theorem triSign_eq_zero_iff (x : Int) : triSign x = 0 ↔ x = 0 :=
  ⟨triSign_eq_zero, fun h => by subst h; rfl⟩

private theorem triSign_pos_iff (x : Int) : 0 < triSign x ↔ 0 < x := by
  unfold triSign; by_cases h1 : x > 0
  · simp [h1]
  · by_cases h2 : x < 0 <;> simp [h1, h2]

private theorem triSign_lt_zero_iff (x : Int) : triSign x < 0 ↔ x < 0 := by
  unfold triSign; by_cases h1 : x > 0
  · simp [h1, Int.not_lt.mpr (Int.le_of_lt h1)]
  · by_cases h2 : x < 0 <;> simp [h1, h2]

private theorem triSign_mul_le_zero_iff (a b : Int) :
    triSign a * triSign b ≤ 0 ↔ a * b ≤ 0 := by
  have h1 : 0 < triSign a * triSign b ↔ 0 < a * b := by
    rw [int_mul_pos_iff, int_mul_pos_iff, triSign_pos_iff, triSign_pos_iff,
      triSign_lt_zero_iff, triSign_lt_zero_iff]
  rw [← Int.not_lt, ← Int.not_lt, h1]

public theorem crossProductSign64_cyclic (a b c : Point64) :
    crossProductSign64 b c a = crossProductSign64 a b c := by
  rw [crossProductSign64_exact, crossProductSign64_exact, cross2_cyclic]

private theorem crossProductSign64_swapXY (a b c : Point64) :
    crossProductSign64 ⟨a.y, a.x, a.z⟩ ⟨b.y, b.x, b.z⟩ ⟨c.y, c.x, c.z⟩ =
      -crossProductSign64 a b c := by
  rw [crossProductSign64_exact, crossProductSign64_exact, cross2_swapXY, triSign_neg]

private theorem between_dec_iff (a b c : Int) (hab : a ≠ b) (hac : a ≠ c) :
    (decide (a > b) == decide (a < c)) = true ↔ min b c ≤ a ∧ a ≤ max b c := by
  simp only [beq_iff_eq]; rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
  constructor
  · exact rm_i_between_of_iff
  · rintro ⟨h1, h2⟩
    by_cases hbc : b ≤ c
    · rw [rm_i_min_eq_l hbc] at h1; rw [rm_i_max_eq_r hbc] at h2
      have ha1 := i_lt_of_le_ne h1 (Ne.symm hab)
      have ha2 := i_lt_of_le_ne h2 hac
      exact ⟨fun _ => ha2, fun _ => ha1⟩
    · have hcb : c ≤ b := Int.le_of_lt (Int.not_le.mp hbc)
      rw [rm_i_min_eq_r hcb] at h1; rw [rm_i_max_eq_l hcb] at h2
      have hna1 : ¬ (a > b) := Int.not_lt.mpr h2
      have hna2 : ¬ (a < c) := Int.not_lt.mpr h1
      exact ⟨fun h => absurd h hna1, fun h => absurd h hna2⟩

private theorem rat_qy_sub_eq (p1 p2 p : Point64) (ex : Int) (hpx : p.x = ex) (hne : p1.x ≠ p2.x) :
    ((p1.y : Rat) + ((ex - p1.x : Int) : Rat) * ((p2.y - p1.y : Int) : Rat) /
      ((p2.x - p1.x : Int) : Rat)) - (p.y : Rat) =
    ((-(cross2 p p1 p2) : Int) : Rat) / ((p2.x - p1.x : Int) : Rat) := by
  unfold cross2
  have hdx_ne : ((p2.x - p1.x : Int) : Rat) ≠ 0 := rat_intCast_ne_zero (rm_i_sub_ne hne.symm)
  rw [hpx, Rat.div_def, Rat.div_def]
  apply rat_mul_right_cancel hdx_ne
  rw [rm_rat_sub_mul, Rat.add_mul, Rat.mul_assoc _ ((p2.x - p1.x : Int) : Rat)⁻¹,
    Rat.inv_mul_cancel _ hdx_ne, Rat.mul_one, Rat.mul_assoc _ ((p2.x - p1.x : Int) : Rat)⁻¹,
    Rat.inv_mul_cancel _ hdx_ne, Rat.mul_one]
  have hL : (p1.y : Rat) * ((p2.x - p1.x : Int) : Rat) +
      ((ex - p1.x : Int) : Rat) * ((p2.y - p1.y : Int) : Rat) -
      (p.y : Rat) * ((p2.x - p1.x : Int) : Rat) =
      (((p1.y - p.y) * (p2.x - p1.x) - (p1.x - ex) * (p2.y - p1.y) : Int) : Rat) := by
    rw [Rat.intCast_sub ((p1.y - p.y) * (p2.x - p1.x)), Rat.intCast_mul, Rat.intCast_mul,
      Rat.intCast_sub p1.y p.y, ← Int.neg_sub ex p1.x, Rat.intCast_neg, Rat.neg_mul,
      Rat.sub_eq_add_neg (_ * _), Rat.neg_neg, rm_rat_sub_mul,
      Rat.sub_eq_add_neg ((p1.y : Rat) * _), Rat.add_assoc,
      Rat.add_comm (-((p.y : Rat) * _)), ← Rat.add_assoc, ← Rat.sub_eq_add_neg]
  have hR : ((-((p1.x - ex) * (p2.y - p1.y) - (p1.y - p.y) * (p2.x - p1.x)) : Int) : Rat) =
      (((p1.y - p.y) * (p2.x - p1.x) - (p1.x - ex) * (p2.y - p1.y) : Int) : Rat) := by
    rw [Int.neg_sub]
  rw [hL, hR]

private theorem rat_div_le_zero_iff (a b : Int) (hb : b ≠ 0) :
    (a : Rat) / (b : Rat) ≤ 0 ↔ a * b ≤ 0 := by
  by_cases hbp : 0 < b
  · rw [rm_rat_zero_div_one, rc_rat_le_iff_int hbp (by decide), Int.mul_one, Int.zero_mul]
    rw [← Int.not_lt, ← Int.not_lt, int_mul_pos_iff]
    exact not_congr ⟨fun ha => Or.inl ⟨ha, hbp⟩, fun h =>
      h.elim (fun x => x.1) (fun x => absurd (Int.lt_trans x.2 hbp) (Int.lt_irrefl _))⟩
  · have hbn : 0 < -b := Int.neg_pos_of_neg (i_lt_of_le_ne (Int.not_lt.mp hbp) hb)
    have hneg : (a : Rat) / (b : Rat) = ((-a : Int) : Rat) / ((-b : Int) : Rat) := by
      have h1 := rc_rat_div_cancel_mul_left (a := a) (b := b) (c := -1) (by decide)
      rw [Int.mul_neg, Int.mul_one, Int.mul_neg, Int.mul_one] at h1; exact h1.symm
    rw [hneg, rm_rat_zero_div_one, rc_rat_le_iff_int hbn (by decide), Int.mul_one, Int.zero_mul]
    rw [← Int.not_lt, ← Int.not_lt, int_mul_pos_iff]
    refine not_congr ⟨fun ha => Or.inr ⟨by
        have := Int.neg_neg_of_pos ha; rwa [Int.neg_neg] at this,
      i_lt_of_le_ne (Int.not_lt.mp hbp) hb⟩, fun h => ?_⟩
    rcases h with ⟨_, hb1⟩ | ⟨ha1, _⟩
    · exact absurd hb1 hbp
    · exact Int.neg_pos_of_neg ha1

private theorem int_mul_sq_le_zero_iff {a c : Int} (hc : c ≠ 0) :
    a * (c * c) ≤ 0 ↔ a ≤ 0 := by
  have hsq : 0 < c * c := (int_mul_pos_iff c c).mpr
    ((Int.lt_or_gt_of_ne hc).elim (fun h => Or.inr ⟨h, h⟩) (fun h => Or.inl ⟨h, h⟩))
  rw [← Int.not_lt, ← Int.not_lt, int_mul_pos_iff]
  exact not_congr ⟨fun h => h.elim (fun x => x.1)
    (fun x => absurd x.2 (Int.not_lt.mpr (Int.le_of_lt hsq))), fun ha => Or.inl ⟨ha, hsq⟩⟩

private theorem int_prod_le_zero_between (x a b : Int) :
    (x - a) * (x - b) ≤ 0 ↔ min a b ≤ x ∧ x ≤ max a b := by
  rw [← Int.not_lt, int_mul_pos_iff]
  constructor
  · intro h
    have h1 : ¬ (a < x ∧ b < x) :=
      fun ⟨h1, h2⟩ => h (Or.inl ⟨Int.sub_pos.mpr h1, Int.sub_pos.mpr h2⟩)
    have h2 : ¬ (x < a ∧ x < b) :=
      fun ⟨h1, h2⟩ => h (Or.inr ⟨i_sub_neg h1, i_sub_neg h2⟩)
    constructor
    · by_cases ha : a ≤ x
      · exact i_min_le_of_le (Or.inl ha)
      · exact i_min_le_of_le (Or.inr (Int.not_lt.mp fun hb => h2 ⟨Int.not_le.mp ha, hb⟩))
    · by_cases ha : x ≤ a
      · exact i_le_max_of_le (Or.inl ha)
      · exact i_le_max_of_le (Or.inr (Int.not_lt.mp fun hb => h1 ⟨Int.not_le.mp ha, hb⟩))
  · rintro ⟨h1, h2⟩ (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · have ha' : a < x := Int.sub_pos.mp ha
      have hb' : b < x := Int.sub_pos.mp hb
      exact Int.not_le.mpr (by
        by_cases hab : a ≤ b
        · rw [rm_i_max_eq_r hab]; exact hb'
        · rw [rm_i_max_eq_l (Int.le_of_lt (Int.not_le.mp hab))]; exact ha') h2
    · have ha' : x < a := Int.sub_pos.mp (by rw [← Int.neg_sub x a]; exact Int.neg_pos_of_neg ha)
      have hb' : x < b := Int.sub_pos.mp (by rw [← Int.neg_sub x b]; exact Int.neg_pos_of_neg hb)
      exact Int.not_le.mpr (by
        by_cases hab : a ≤ b
        · rw [rm_i_min_eq_l hab]; exact ha'
        · rw [rm_i_min_eq_r (Int.le_of_lt (Int.not_le.mp hab))]; exact hb') h1

public theorem rc_segsIntersectSpecQ_vert_iff (p1 p2 p3 p4 : Point64)
    (hx : p3.x = p4.x) (hny : p3.y ≠ p4.y) :
    SegsIntersectSpecQ p1 p2 p3 p4 true ↔
      p1.x ≠ p2.x ∧
      min p1.x p2.x ≤ p3.x ∧ p3.x ≤ max p1.x p2.x ∧
      let qy : Rat :=
        (p1.y : Rat) + ((p3.x - p1.x : Int) : Rat) * ((p2.y - p1.y : Int) : Rat) /
          ((p2.x - p1.x : Int) : Rat)
      ((min p3.y p4.y : Int) : Rat) ≤ qy ∧ qy ≤ ((max p3.y p4.y : Int) : Rat) := by
  rw [← segmentsIntersect_iff_exact]
  unfold segmentsIntersect; dsimp only
  rw [crossProductSign64_cyclic p3 p1 p2, crossProductSign64_cyclic p4 p1 p2,
      crossProductSign64_cyclic p1 p3 p4, crossProductSign64_cyclic p2 p3 p4]
  rw [crossProductSign64_exact, crossProductSign64_exact,
      crossProductSign64_exact, crossProductSign64_exact]
  have hc1 : cross2 p1 p3 p4 = (p3.x - p1.x) * (p4.y - p3.y) := by
    unfold cross2; rw [hx, Int.sub_self, Int.mul_zero, Int.sub_zero]
  have hc2 : cross2 p2 p3 p4 = (p3.x - p2.x) * (p4.y - p3.y) := by
    unfold cross2; rw [hx, Int.sub_self, Int.mul_zero, Int.sub_zero]
  have hdy_ne : p4.y - p3.y ≠ 0 := rm_i_sub_ne (Ne.symm hny)
  have h12_iff :
      (¬ (triSign (cross2 p1 p3 p4) = 0 ∧ triSign (cross2 p2 p3 p4) = 0) ∧
       triSign (cross2 p1 p3 p4) * triSign (cross2 p2 p3 p4) ≤ 0) ↔
      (p1.x ≠ p2.x ∧ min p1.x p2.x ≤ p3.x ∧ p3.x ≤ max p1.x p2.x) := by
    rw [triSign_eq_zero_iff, triSign_eq_zero_iff, triSign_mul_le_zero_iff, hc1, hc2]
    have hprod : ((p3.x - p1.x) * (p4.y - p3.y)) * ((p3.x - p2.x) * (p4.y - p3.y)) =
        ((p3.x - p1.x) * (p3.x - p2.x)) * ((p4.y - p3.y) * (p4.y - p3.y)) := by
      rw [Int.mul_assoc, Int.mul_left_comm (p4.y - p3.y) (p3.x - p2.x), ← Int.mul_assoc]
    rw [hprod, int_mul_sq_le_zero_iff hdy_ne, int_prod_le_zero_between,
      Int.mul_eq_zero, Int.mul_eq_zero]
    constructor
    · rintro ⟨hnb, h1, h2⟩
      refine ⟨fun heq => hnb ⟨Or.inl (Int.sub_eq_zero.mpr ?_), Or.inl (Int.sub_eq_zero.mpr ?_)⟩,
        h1, h2⟩
      · rw [heq, rm_i_min_eq_l (Int.le_refl _)] at h1
        rw [heq, rm_i_max_eq_r (Int.le_refl _)] at h2
        exact (Int.le_antisymm h2 h1).trans heq.symm
      · rw [heq, rm_i_min_eq_l (Int.le_refl _)] at h1
        rw [heq, rm_i_max_eq_r (Int.le_refl _)] at h2
        exact Int.le_antisymm h2 h1
    · rintro ⟨hne, h1, h2⟩
      refine ⟨fun ⟨ha, hb⟩ => hne ?_, h1, h2⟩
      have hx1 := Int.eq_of_sub_eq_zero (ha.resolve_right hdy_ne)
      have hx2 := Int.eq_of_sub_eq_zero (hb.resolve_right hdy_ne)
      exact hx1.symm.trans hx2
  have h34_iff : p1.x ≠ p2.x →
      ((¬ (triSign (cross2 p3 p1 p2) = 0 ∧ triSign (cross2 p4 p1 p2) = 0) ∧
        triSign (cross2 p3 p1 p2) * triSign (cross2 p4 p1 p2) ≤ 0) ↔
       let qy : Rat :=
         (p1.y : Rat) + ((p3.x - p1.x : Int) : Rat) * ((p2.y - p1.y : Int) : Rat) /
           ((p2.x - p1.x : Int) : Rat)
       ((min p3.y p4.y : Int) : Rat) ≤ qy ∧ qy ≤ ((max p3.y p4.y : Int) : Rat)) := by
    intro hpx
    rw [triSign_eq_zero_iff, triSign_eq_zero_iff, triSign_mul_le_zero_iff]
    let qy : Rat :=
      (p1.y : Rat) + ((p3.x - p1.x : Int) : Rat) * ((p2.y - p1.y : Int) : Rat) /
        ((p2.x - p1.x : Int) : Rat)
    have h3 := rat_qy_sub_eq p1 p2 p3 p3.x rfl hpx
    have h4 := rat_qy_sub_eq p1 p2 p4 p3.x hx.symm hpx
    have hdx_ne_i : p2.x - p1.x ≠ 0 := rm_i_sub_ne hpx.symm
    have hdiff : cross2 p4 p1 p2 - cross2 p3 p1 p2 = (p4.y - p3.y) * (p2.x - p1.x) := by
      unfold cross2; rw [hx]
      have hre : ∀ a b c : Int, (a - b) - (a - c) = c - b := fun a b c => by
        rw [Int.sub_eq_add_neg, Int.neg_sub, Int.add_comm, i_sub_add_sub]
      have hy : (p1.y - p3.y) - (p1.y - p4.y) = p4.y - p3.y := by
        rw [Int.sub_eq_add_neg, Int.neg_sub, Int.add_comm, i_sub_add_sub]
      rw [hre, ← Int.sub_mul, hy]
    have hnotboth : ¬ (cross2 p3 p1 p2 = 0 ∧ cross2 p4 p1 p2 = 0) := by
      rintro ⟨h3z, h4z⟩
      rw [h3z, h4z, Int.sub_self] at hdiff
      exact Int.mul_ne_zero hdy_ne hdx_ne_i hdiff.symm
    have hmul_eq : (qy - (p3.y : Rat)) * (qy - (p4.y : Rat)) =
        (((cross2 p3 p1 p2 * cross2 p4 p1 p2 : Int) : Rat)) /
        ((((p2.x - p1.x) * (p2.x - p1.x) : Int) : Rat)) := by
      change qy - (p3.y : Rat) = _ at h3
      change qy - (p4.y : Rat) = _ at h4
      rw [h3, h4, Rat.div_def, Rat.div_def, Rat.div_def]
      have hdx_ne : ((p2.x - p1.x : Int) : Rat) ≠ 0 := rat_intCast_ne_zero hdx_ne_i
      have hsq_ne : (((p2.x - p1.x) * (p2.x - p1.x) : Int) : Rat) ≠ 0 :=
        rat_intCast_ne_zero (Int.mul_ne_zero hdx_ne_i hdx_ne_i)
      apply rat_mul_right_cancel hsq_ne
      have hR : ((cross2 p3 p1 p2 * cross2 p4 p1 p2 : Int) : Rat) *
          (((p2.x - p1.x) * (p2.x - p1.x) : Int) : Rat)⁻¹ *
          (((p2.x - p1.x) * (p2.x - p1.x) : Int) : Rat) =
          (cross2 p3 p1 p2 : Rat) * (cross2 p4 p1 p2 : Rat) := by
        rw [Rat.mul_assoc, Rat.inv_mul_cancel _ hsq_ne, Rat.mul_one, Rat.intCast_mul]
      rw [hR, Rat.intCast_neg, Rat.intCast_neg, Rat.intCast_mul]
      have hL : (-(cross2 p3 p1 p2 : Rat) * ((p2.x - p1.x : Int) : Rat)⁻¹) *
          (-(cross2 p4 p1 p2 : Rat) * ((p2.x - p1.x : Int) : Rat)⁻¹) *
          (((p2.x - p1.x : Int) : Rat) * ((p2.x - p1.x : Int) : Rat)) =
          (-(cross2 p3 p1 p2 : Rat) * -(cross2 p4 p1 p2 : Rat)) *
          ((((p2.x - p1.x : Int) : Rat)⁻¹ * ((p2.x - p1.x : Int) : Rat)) *
           (((p2.x - p1.x : Int) : Rat)⁻¹ * ((p2.x - p1.x : Int) : Rat))) := by
        have hperm : ∀ u v w : Rat, (u * w) * (v * w) = (u * v) * (w * w) := fun u v w => by
          rw [Rat.mul_assoc, Rat.mul_comm w (v * w), Rat.mul_assoc v w w, ← Rat.mul_assoc]
        rw [hperm, Rat.mul_assoc (-(cross2 p3 p1 p2 : Rat) * _), ← hperm]
      rw [hL, rm_rat_neg_mul_neg, Rat.inv_mul_cancel _ hdx_ne, Rat.mul_one, Rat.mul_one]
    have hprod_le : cross2 p3 p1 p2 * cross2 p4 p1 p2 ≤ 0 ↔
        (qy - (p3.y : Rat)) * (qy - (p4.y : Rat)) ≤ 0 := by
      rw [hmul_eq, rat_div_le_zero_iff _ _ (Int.mul_ne_zero hdx_ne_i hdx_ne_i),
        int_mul_sq_le_zero_iff hdx_ne_i]
    have hbetQ : (qy - (p3.y : Rat)) * (qy - (p4.y : Rat)) ≤ 0 ↔
        ((min p3.y p4.y : Int) : Rat) ≤ qy ∧ qy ≤ ((max p3.y p4.y : Int) : Rat) := by
      have hpair : ∀ u v : Rat, u ≤ v → ((qy - u) * (qy - v) ≤ 0 ↔ u ≤ qy ∧ qy ≤ v) := by
        intro u v huv; constructor
        · intro hle; constructor
          · by_cases hu : u ≤ qy
            · exact hu
            · have h1 : qy < u := Rat.not_le.mp hu
              have h2 : qy < v := rat_lt_of_lt_of_le h1 huv
              have hp : 0 < (u - qy) * (v - qy) :=
                Rat.mul_pos ((Rat.lt_iff_sub_pos _ _).mp h1) ((Rat.lt_iff_sub_pos _ _).mp h2)
              have hneg : (qy - u) * (qy - v) = (u - qy) * (v - qy) := by
                rw [← Rat.neg_sub u qy, ← Rat.neg_sub v qy, rm_rat_neg_mul_neg]
              rw [hneg] at hle; exact absurd hp (Rat.not_lt.mpr hle)
          · by_cases hv : qy ≤ v
            · exact hv
            · have h1 : v < qy := Rat.not_le.mp hv
              have h2 : u < qy := rat_lt_of_le_of_lt huv h1
              have hp : 0 < (qy - u) * (qy - v) :=
                Rat.mul_pos ((Rat.lt_iff_sub_pos _ _).mp h2) ((Rat.lt_iff_sub_pos _ _).mp h1)
              exact absurd hp (Rat.not_lt.mpr hle)
        · rintro ⟨h1, h2⟩
          have hnn := Rat.mul_nonneg ((Rat.le_iff_sub_nonneg _ _).mp h1)
            ((Rat.le_iff_sub_nonneg _ _).mp h2)
          rw [← Rat.neg_sub qy v, Rat.mul_neg] at hnn
          exact Rat.neg_le_neg hnn |> fun h => by rwa [Rat.neg_neg] at h
      by_cases h34 : p3.y ≤ p4.y
      · rw [rm_i_min_eq_l h34, rm_i_max_eq_r h34]
        exact hpair _ _ (Rat.intCast_le_intCast.mpr h34)
      · have h43 : p4.y ≤ p3.y := Int.le_of_lt (Int.not_le.mp h34)
        rw [rm_i_min_eq_r h43, rm_i_max_eq_l h43, Rat.mul_comm]
        exact hpair _ _ (Rat.intCast_le_intCast.mpr h43)
    exact ⟨fun ⟨_, h⟩ => hbetQ.mp (hprod_le.mp h), fun h => ⟨hnotboth, hprod_le.mpr (hbetQ.mpr h)⟩⟩
  by_cases hcond1 :
      ((triSign (cross2 p3 p1 p2) == 0 && triSign (cross2 p4 p1 p2) == 0) ||
       decide (triSign (cross2 p3 p1 p2) * triSign (cross2 p4 p1 p2) > 0)) = true
  · simp only [hcond1, ↓reduceIte, Bool.false_eq_true, false_iff]
    rintro ⟨hpx, _, _, hy1, hy2⟩
    have h34 := (h34_iff hpx).mpr ⟨hy1, hy2⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond1
    rcases hcond1 with h | h
    · exact h34.1 h
    · exact Int.not_le.mpr h h34.2
  · have hcond1F := Bool.eq_false_iff.mpr hcond1
    simp only [hcond1F, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_true_eq]
    have h34_ok : ¬ (triSign (cross2 p3 p1 p2) = 0 ∧ triSign (cross2 p4 p1 p2) = 0) ∧
        triSign (cross2 p3 p1 p2) * triSign (cross2 p4 p1 p2) ≤ 0 := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond1
      exact ⟨fun h => hcond1 (Or.inl h), Int.not_lt.mp fun hgt => hcond1 (Or.inr hgt)⟩
    constructor
    · rintro ⟨hnb, hle⟩
      have h12 : p1.x ≠ p2.x ∧ min p1.x p2.x ≤ p3.x ∧ p3.x ≤ max p1.x p2.x :=
        h12_iff.mp ⟨fun ⟨a, b⟩ => hnb.elim (fun h => h a) (fun h => h b), hle⟩
      exact ⟨h12.1, h12.2.1, h12.2.2, (h34_iff h12.1).mp h34_ok⟩
    · rintro ⟨hpx, hx1, hx2, _, _⟩
      have h12 := h12_iff.mpr ⟨hpx, hx1, hx2⟩
      exact ⟨by by_cases h : triSign (cross2 p1 p3 p4) = 0
                · right; intro h2; exact h12.1 ⟨h, h2⟩
                · left; exact h,
             h12.2⟩

private theorem segsIntersectSpecQ_swapXY (p1 p2 p3 p4 : Point64) :
    SegsIntersectSpecQ p1 p2 p3 p4 true ↔
      SegsIntersectSpecQ ⟨p1.y, p1.x, p1.z⟩ ⟨p2.y, p2.x, p2.z⟩
        ⟨p3.y, p3.x, p3.z⟩ ⟨p4.y, p4.x, p4.z⟩ true := by
  rw [← segmentsIntersect_iff_exact, ← segmentsIntersect_iff_exact]
  unfold segmentsIntersect; dsimp only
  rw [crossProductSign64_swapXY p1 p2 p3, crossProductSign64_swapXY p1 p2 p4,
      crossProductSign64_swapXY p3 p4 p1, crossProductSign64_swapXY p3 p4 p2,
      Int.neg_mul_neg, Int.neg_mul_neg]
  have hz : ∀ a : Int, (-a == 0) = (a == 0) := fun a =>
    Bool.eq_iff_iff.mpr (by
      simp only [beq_iff_eq]; exact ⟨Int.neg_eq_zero.mp, fun h => by rw [h]; rfl⟩)
  rw [hz, hz, hz, hz]

public theorem rc_segsIntersectSpecQ_horz_iff (p1 p2 p3 p4 : Point64)
    (hy : p3.y = p4.y) (hnx : p3.x ≠ p4.x) :
    SegsIntersectSpecQ p1 p2 p3 p4 true ↔
      p1.y ≠ p2.y ∧
      min p1.y p2.y ≤ p3.y ∧ p3.y ≤ max p1.y p2.y ∧
      let qx : Rat :=
        (p1.x : Rat) + ((p3.y - p1.y : Int) : Rat) * ((p2.x - p1.x : Int) : Rat) /
          ((p2.y - p1.y : Int) : Rat)
      ((min p3.x p4.x : Int) : Rat) ≤ qx ∧ qx ≤ ((max p3.x p4.x : Int) : Rat) := by
  rw [segsIntersectSpecQ_swapXY]
  exact rc_segsIntersectSpecQ_vert_iff
    ⟨p1.y, p1.x, p1.z⟩ ⟨p2.y, p2.x, p2.z⟩ ⟨p3.y, p3.x, p3.z⟩ ⟨p4.y, p4.x, p4.z⟩ hy hnx

public theorem rc_crossingParamQ_vert (p1 p2 p3 p4 : Point64)
    (hx : p3.x = p4.x) (hny : p3.y ≠ p4.y) (hpx : p1.x ≠ p2.x) :
    crossingParamQ p1 p2 p3 p4 = ((p3.x - p1.x : Int) : Rat) / ((p2.x - p1.x : Int) : Rat) := by
  unfold crossingParamQ
  have hdet : (p2.y - p1.y) * (p4.x - p3.x) - (p4.y - p3.y) * (p2.x - p1.x) =
      (p2.x - p1.x) * (-(p4.y - p3.y)) := by
    rw [hx, Int.sub_self, Int.mul_zero, Int.zero_sub, Int.mul_comm, Int.mul_neg]
  have hnum : (p1.x - p3.x) * (p4.y - p3.y) - (p1.y - p3.y) * (p4.x - p3.x) =
      (p3.x - p1.x) * (-(p4.y - p3.y)) := by
    rw [← hx, Int.sub_self, Int.mul_zero, Int.sub_zero, ← Int.neg_sub p3.x p1.x, Int.neg_mul,
      ← Int.mul_neg]
  have hdy_ne : -(p4.y - p3.y) ≠ 0 :=
    fun h => hny (Int.eq_of_sub_eq_zero (Int.neg_eq_zero.mp h)).symm
  dsimp only; rw [hdet, hnum, beq_false_of_ne (Int.mul_ne_zero (rm_i_sub_ne hpx.symm) hdy_ne)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact rc_rat_div_cancel_mul_left hdy_ne

public theorem rc_crossingParamQ_horz (p1 p2 p3 p4 : Point64)
    (hy : p3.y = p4.y) (hnx : p3.x ≠ p4.x) (hpy : p1.y ≠ p2.y) :
    crossingParamQ p1 p2 p3 p4 = ((p3.y - p1.y : Int) : Rat) / ((p2.y - p1.y : Int) : Rat) := by
  unfold crossingParamQ
  have hdet : (p2.y - p1.y) * (p4.x - p3.x) - (p4.y - p3.y) * (p2.x - p1.x) =
      (p2.y - p1.y) * (p4.x - p3.x) := by
    rw [hy, Int.sub_self, Int.zero_mul, Int.sub_zero]
  have hnum : (p1.x - p3.x) * (p4.y - p3.y) - (p1.y - p3.y) * (p4.x - p3.x) =
      (p3.y - p1.y) * (p4.x - p3.x) := by
    rw [← hy, Int.sub_self, Int.mul_zero, Int.zero_sub, ← Int.neg_mul, Int.neg_sub]
  have hdx_ne : p4.x - p3.x ≠ 0 := rm_i_sub_ne hnx.symm
  dsimp only; rw [hdet, hnum, beq_false_of_ne (Int.mul_ne_zero (rm_i_sub_ne hpy.symm) hdx_ne)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact rc_rat_div_cancel_mul_left hdx_ne

public theorem rc_exactCrossingQ_vert (p1 p2 p3 p4 : Point64)
    (hx : p3.x = p4.x) (hny : p3.y ≠ p4.y) (hpx : p1.x ≠ p2.x) :
    exactCrossingQ p1 p2 p3 p4 =
      ((p3.x : Rat),
       (p1.y : Rat) + ((p3.x - p1.x : Int) : Rat) * ((p2.y - p1.y : Int) : Rat) /
         ((p2.x - p1.x : Int) : Rat)) := by
  unfold exactCrossingQ; dsimp only; rw [rc_crossingParamQ_vert p1 p2 p3 p4 hx hny hpx]
  have hne : ((p2.x - p1.x : Int) : Rat) ≠ 0 := rat_intCast_ne_zero (rm_i_sub_ne hpx.symm)
  apply Prod.ext
  · dsimp only
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.mul_one, Rat.intCast_sub,
      rm_rat_add_sub_cancel_l]
  · dsimp only
    rw [Rat.div_def, Rat.div_def, rm_rat_mul_right_comm]

public theorem rc_exactCrossingQ_horz (p1 p2 p3 p4 : Point64)
    (hy : p3.y = p4.y) (hnx : p3.x ≠ p4.x) (hpy : p1.y ≠ p2.y) :
    exactCrossingQ p1 p2 p3 p4 =
      ((p1.x : Rat) + ((p3.y - p1.y : Int) : Rat) * ((p2.x - p1.x : Int) : Rat) /
         ((p2.y - p1.y : Int) : Rat),
       (p3.y : Rat)) := by
  unfold exactCrossingQ; dsimp only; rw [rc_crossingParamQ_horz p1 p2 p3 p4 hy hnx hpy]
  have hne : ((p2.y - p1.y : Int) : Rat) ≠ 0 := rat_intCast_ne_zero (rm_i_sub_ne hpy.symm)
  apply Prod.ext
  · dsimp only
    rw [Rat.div_def, Rat.div_def, rm_rat_mul_right_comm]
  · dsimp only
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.mul_one, Rat.intCast_sub,
      rm_rat_add_sub_cancel_l]

public theorem rc_lerp_swap_eq (x1 x2 y1 y2 ex : Int) (hne : x1 ≠ x2) :
    (y2 : Rat) + (((ex - x2) * (y1 - y2) : Int) : Rat) / ((x1 - x2 : Int) : Rat) =
    (y1 : Rat) + ((ex - x1 : Int) : Rat) * ((y2 - y1 : Int) : Rat) / ((x2 - x1 : Int) : Rat) := by
  have hdx_ne : ((x2 - x1 : Int) : Rat) ≠ 0 := rat_intCast_ne_zero (rm_i_sub_ne hne.symm)
  have hneg_ne : ((x1 - x2 : Int) : Rat) ≠ 0 := rat_intCast_ne_zero (rm_i_sub_ne hne)
  have hinv : ((x1 - x2 : Int) : Rat)⁻¹ = -(((x2 - x1 : Int) : Rat)⁻¹) := by
    apply rat_mul_right_cancel hneg_ne
    rw [Rat.inv_mul_cancel _ hneg_ne, ← Int.neg_sub x2 x1, Rat.intCast_neg, rm_rat_neg_mul_neg,
      Rat.inv_mul_cancel _ hdx_ne]
  rw [Rat.intCast_mul, Rat.div_def, Rat.div_def, hinv]
  apply rat_mul_right_cancel hdx_ne
  rw [Rat.add_mul, Rat.add_mul, Rat.mul_assoc _ (-_), Rat.neg_mul, Rat.inv_mul_cancel _ hdx_ne,
    Rat.mul_neg, Rat.mul_one, Rat.mul_assoc _ ((x2 - x1 : Int) : Rat)⁻¹,
    Rat.inv_mul_cancel _ hdx_ne, Rat.mul_one]
  have heq : (ex - x2) * (y2 - y1) = (ex - x1) * (y2 - y1) - (x2 - x1) * (y2 - y1) := by
    rw [← Int.sub_mul, i_sub_sub_cancel]
  have h1 : -(((ex - x2 : Int) : Rat) * ((y1 - y2 : Int) : Rat)) =
      (((ex - x2) * (y2 - y1) : Int) : Rat) := by
    rw [← Int.neg_sub y2 y1, Rat.intCast_neg, Rat.mul_neg, Rat.neg_neg, Rat.intCast_mul]
  have h2 : (y2 : Rat) * ((x2 - x1 : Int) : Rat) -
      ((x2 - x1 : Int) : Rat) * ((y2 - y1 : Int) : Rat) =
      (y1 : Rat) * ((x2 - x1 : Int) : Rat) := by
    rw [Rat.mul_comm ((x2 - x1 : Int) : Rat) ((y2 - y1 : Int) : Rat), ← rm_rat_sub_mul,
      Rat.intCast_sub, Rat.sub_eq_add_neg (y2 : Rat), Rat.neg_sub, Rat.sub_eq_add_neg (y1 : Rat),
      Rat.add_comm (y1 : Rat), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
  rw [h1, heq, Rat.intCast_sub ((ex - x1) * (y2 - y1)), Rat.intCast_mul, Rat.intCast_mul,
    Rat.sub_eq_add_neg, ← Rat.add_assoc, Rat.add_comm ((y2 : Rat) * _), Rat.add_assoc,
    ← Rat.sub_eq_add_neg, h2, Rat.add_comm]

private theorem canon_vert_yExact_eq (p1 p2 : Point64) (ex : Int) (hpx : p1.x ≠ p2.x) :
    let (a, b) := canonicalizeSeg p1 p2
    (a.y : Rat) + (((ex - a.x) * (b.y - a.y) : Int) : Rat) / ((b.x - a.x : Int) : Rat) =
    (p1.y : Rat) + ((ex - p1.x : Int) : Rat) * ((p2.y - p1.y : Int) : Rat) /
      ((p2.x - p1.x : Int) : Rat) := by
  dsimp only [canonicalizeSeg]
  by_cases h : (decide (p2.y > p1.y) || (p2.y == p1.y && decide (p2.x < p1.x))) = true
  · rw [ite_eq_left h]; exact rc_lerp_swap_eq p1.x p2.x p1.y p2.y ex hpx
  · rw [ite_eq_right h, Rat.intCast_mul]

private theorem canon_horz_xExact_eq (p1 p2 : Point64) (ey : Int) (hpy : p1.y ≠ p2.y) :
    let (a, b) := canonicalizeSeg p1 p2
    (a.x : Rat) + (((ey - a.y) * (b.x - a.x) : Int) : Rat) / ((b.y - a.y : Int) : Rat) =
    (p1.x : Rat) + ((ey - p1.y : Int) : Rat) * ((p2.x - p1.x : Int) : Rat) /
      ((p2.y - p1.y : Int) : Rat) := by
  dsimp only [canonicalizeSeg]
  by_cases h : (decide (p2.y > p1.y) || (p2.y == p1.y && decide (p2.x < p1.x))) = true
  · rw [ite_eq_left h]; exact rc_lerp_swap_eq p1.y p2.y p1.x p2.x ey hpy
  · rw [ite_eq_right h, Rat.intCast_mul]

private theorem collinear_between_y_of_x {x1 x2 x y1 y2 y : Int}
    (h1 : (x - x1) * (y2 - y1) = (y - y1) * (x2 - x1))
    (h2 : (x2 - x) * (y2 - y1) = (y2 - y) * (x2 - x1))
    (hstrad : (x1 < x ∧ x < x2) ∨ (x2 < x ∧ x < x1)) (hyne : y1 ≠ y2) :
    min y1 y2 ≤ y ∧ y ≤ max y1 y2 ∧ y ≠ y1 ∧ y ≠ y2 := by
  have hdx1_ne : x - x1 ≠ 0 := hstrad.elim (fun h => rm_i_sub_ne (Int.ne_of_gt h.1))
    (fun h => rm_i_sub_ne (Int.ne_of_lt h.2))
  have hdx2_ne : x2 - x ≠ 0 := hstrad.elim (fun h => rm_i_sub_ne (Int.ne_of_gt h.2))
    (fun h => rm_i_sub_ne (Int.ne_of_lt h.1))
  have hdy_ne : y2 - y1 ≠ 0 := rm_i_sub_ne hyne.symm
  have hne1 : y ≠ y1 := fun h =>
    Int.mul_ne_zero hdx1_ne hdy_ne (by rw [h1, h, Int.sub_self, Int.zero_mul])
  have hne2 : y ≠ y2 := fun h =>
    Int.mul_ne_zero hdx2_ne hdy_ne (by rw [h2, h, Int.sub_self, Int.zero_mul])
  have hmul : (y - y1) * (y2 - y) * ((x2 - x1) * (x2 - x1)) =
      (x - x1) * (x2 - x) * ((y2 - y1) * (y2 - y1)) := by
    calc (y - y1) * (y2 - y) * ((x2 - x1) * (x2 - x1))
        = ((y - y1) * (x2 - x1)) * ((y2 - y) * (x2 - x1)) := by
          rw [Int.mul_assoc, Int.mul_left_comm (y2 - y), ← Int.mul_assoc]
      _ = ((x - x1) * (y2 - y1)) * ((x2 - x) * (y2 - y1)) := by rw [← h1, ← h2]
      _ = (x - x1) * (x2 - x) * ((y2 - y1) * (y2 - y1)) := by
          rw [Int.mul_assoc, Int.mul_left_comm (y2 - y1), ← Int.mul_assoc]
  have hpos_x : 0 < (x - x1) * (x2 - x) := (int_mul_pos_iff _ _).mpr
    (hstrad.elim (fun h => Or.inl ⟨Int.sub_pos.mpr h.1, Int.sub_pos.mpr h.2⟩)
      (fun h => Or.inr ⟨i_sub_neg h.2, i_sub_neg h.1⟩))
  have hdx_ne : x2 - x1 ≠ 0 :=
    hstrad.elim (fun h => rm_i_sub_ne (Int.ne_of_gt (Int.lt_trans h.1 h.2)))
      (fun h => rm_i_sub_ne (Int.ne_of_lt (Int.lt_trans h.1 h.2)))
  have hsq_y : 0 < (y2 - y1) * (y2 - y1) := (int_mul_pos_iff _ _).mpr
    ((Int.lt_or_gt_of_ne hdy_ne).elim (fun h => Or.inr ⟨h, h⟩) (fun h => Or.inl ⟨h, h⟩))
  have hpos_rhs : 0 < (y - y1) * (y2 - y) * ((x2 - x1) * (x2 - x1)) :=
    hmul ▸ Int.mul_pos hpos_x hsq_y
  have hpos_y : 0 < (y - y1) * (y2 - y) := by
    have hnot : ¬ ((y - y1) * (y2 - y) ≤ 0) := fun hle =>
      Int.not_le.mpr hpos_rhs ((int_mul_sq_le_zero_iff hdx_ne).mpr hle)
    exact Int.not_le.mp hnot
  have hprod_le : (y - y1) * (y - y2) ≤ 0 := by
    rw [← Int.neg_sub y2 y, Int.mul_neg]
    exact Int.le_of_lt (Int.neg_neg_of_pos hpos_y)
  rcases (int_prod_le_zero_between y y1 y2).mp hprod_le with ⟨hb1, hb2⟩
  exact ⟨hb1, hb2, hne1, hne2⟩

private theorem rm_ite6_pred {α : Type} {P : Option α → Prop} {c1 c2 c3 c4 c5 c6 : Bool}
    {e1 e2 e3 e4 e5 e6 f : Option α}
    (h1 : c1 = true → P e1) (h2 : c1 = false → c2 = true → P e2)
    (h3 : c1 = false → c2 = false → c3 = true → P e3)
    (h4 : c1 = false → c2 = false → c3 = false → c4 = true → P e4)
    (h5 : c1 = false → c2 = false → c3 = false → c4 = false → c5 = true → P e5)
    (h6 : c1 = false → c2 = false → c3 = false → c4 = false → c5 = false → c6 = true → P e6)
    (hf : c1 = false → c2 = false → c3 = false → c4 = false → c5 = false → c6 = false → P f) :
    P (if c1 then e1 else if c2 then e2 else if c3 then e3 else if c4 then e4 else if c5 then e5
       else if c6 then e6 else f) := by
  cases c1
  · cases c2
    · cases c3
      · cases c4
        · cases c5
          · cases c6
            · exact hf rfl rfl rfl rfl rfl rfl
            · exact h6 rfl rfl rfl rfl rfl rfl
          · exact h5 rfl rfl rfl rfl rfl
        · exact h4 rfl rfl rfl rfl
      · exact h3 rfl rfl rfl
    · exact h2 rfl rfl
  · exact h1 rfl

private theorem rm_ite6_map {α β : Type} (f : α → β)
    {c1 c2 c3 c4 c5 c6 c1' c2' c3' c4' c5' c6' : Bool}
    {e1 e2 e3 e4 e5 e6 fl : Option β} {e1' e2' e3' e4' e5' e6' fr : Option α}
    (hc1 : c1 = c1') (hc2 : c2 = c2') (hc3 : c1' = false → c2' = false → c3 = c3')
    (hc4 : c4 = c4') (hc5 : c5 = c5') (hc6 : c4' = false → c5' = false → c6 = c6')
    (h1 : c1' = true → e1 = e1'.map f) (h2 : c1' = false → c2' = true → e2 = e2'.map f)
    (h3 : c1' = false → c2' = false → c3' = true → e3 = e3'.map f)
    (h4 : c1' = false → c2' = false → c3' = false → c4' = true → e4 = e4'.map f)
    (h5 : c1' = false → c2' = false → c3' = false → c4' = false → c5' = true → e5 = e5'.map f)
    (h6 : c1' = false → c2' = false → c3' = false → c4' = false → c5' = false → c6' = true →
      e6 = e6'.map f)
    (hf : c1' = false → c2' = false → c3' = false → c4' = false → c5' = false → c6' = false →
      fl = fr.map f) :
    (if c1 then e1 else if c2 then e2 else if c3 then e3 else if c4 then e4 else if c5 then e5
     else if c6 then e6 else fl) =
    (if c1' then e1' else if c2' then e2' else if c3' then e3' else if c4' then e4'
     else if c5' then e5' else if c6' then e6' else fr).map f := by
  rw [hc1, hc2, hc4, hc5]
  cases c1'
  · cases c2'
    · rw [hc3 rfl rfl]; cases c3'
      · cases c4'
        · cases c5'
          · rw [hc6 rfl rfl]; cases c6'
            · exact hf rfl rfl rfl rfl rfl rfl
            · exact h6 rfl rfl rfl rfl rfl rfl
          · exact h5 rfl rfl rfl rfl rfl
        · exact h4 rfl rfl rfl rfl
      · exact h3 rfl rfl rfl
    · exact h2 rfl rfl
  · exact h1 rfl

private theorem rm_ite2_swap_map {α β : Type} (f : α → β) {by1 bx2 bpy1 bpy2 : Bool}
    {ep1 fl1 f21 : Option β} {ex2 ep2 fr2 f22 : Option α}
    (hby : by1 = true) (hbx : bx2 = false) (hbpy1 : bpy1 = false) (hbpy2 : bpy2 = false)
    (h : fl1 = fr2.map f) :
    (if by1 then (if bpy1 then ep1 else fl1) else f21) =
    (if bx2 then ex2 else if by1 then (if bpy2 then ep2 else fr2) else f22).map f := by
  rw [hby, hbx, hbpy1, hbpy2]; exact h

private theorem rm_i_mul_same_sign_iff {a b d : Int} (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) :
    (0 < a * d ↔ 0 < b * d) ↔ (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0) := by
  have h1 : ∀ {x : Int}, x ≠ 0 → (0 < x * d ↔ (if d > 0 then 0 < x else x < 0)) := by
    intro x hx
    by_cases hdp : d > 0
    · rw [ite_eq_left hdp, int_mul_pos_iff]
      exact ⟨fun h => h.elim And.left (fun h => absurd (Int.lt_trans h.2 hdp) (Int.lt_irrefl _)),
        fun h => Or.inl ⟨h, hdp⟩⟩
    · have hdn : d < 0 := i_lt_of_le_ne (Int.not_lt.mp hdp) hd
      rw [ite_eq_right hdp, int_mul_pos_iff]
      exact ⟨fun h => h.elim (fun h => absurd (Int.lt_trans hdn h.2) (Int.lt_irrefl _)) And.left,
        fun h => Or.inr ⟨h, hdn⟩⟩
  rw [h1 ha, h1 hb]
  by_cases hdp : d > 0
  · rw [ite_eq_left hdp, ite_eq_left hdp]
    constructor
    · intro h
      rcases Int.lt_or_gt_of_ne ha with ha' | ha'
      · exact Or.inr ⟨ha', i_lt_of_le_ne (Int.not_lt.mp fun hb' =>
          Int.lt_irrefl _ (Int.lt_trans ha' (h.mpr hb'))) hb⟩
      · exact Or.inl ⟨ha', h.mp ha'⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨fun _ => h2, fun _ => h1⟩
      · exact ⟨fun ha' => absurd (Int.lt_trans h1 ha') (Int.lt_irrefl _),
          fun hb' => absurd (Int.lt_trans h2 hb') (Int.lt_irrefl _)⟩
  · rw [ite_eq_right hdp, ite_eq_right hdp]
    constructor
    · intro h
      rcases Int.lt_or_gt_of_ne ha with ha' | ha'
      · exact Or.inr ⟨ha', h.mp ha'⟩
      · exact Or.inl ⟨ha', i_lt_of_le_ne (Int.not_lt.mp fun hb' =>
          Int.lt_irrefl _ (Int.lt_trans (h.mpr hb') ha')) hb.symm⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨fun ha' => absurd (Int.lt_trans ha' h1) (Int.lt_irrefl _),
          fun hb' => absurd (Int.lt_trans hb' h2) (Int.lt_irrefl _)⟩
      · exact ⟨fun _ => h2, fun _ => h1⟩

private theorem rm_same_sign_mul_pos_iff {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) :
    (decide (a > 0) == decide (b > 0)) = true ↔ a * b > 0 := by
  simp only [beq_iff_eq]; rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
  change (0 < a ↔ 0 < b) ↔ 0 < a * b
  rw [int_mul_pos_iff]
  constructor
  · intro h
    rcases Int.lt_or_gt_of_ne ha with ha' | ha'
    · exact Or.inr ⟨ha', i_lt_of_le_ne (Int.not_lt.mp fun hb' =>
        Int.lt_irrefl _ (Int.lt_trans ha' (h.mpr hb'))) hb⟩
    · exact Or.inl ⟨ha', h.mp ha'⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨fun _ => h2, fun _ => h1⟩
    · exact ⟨fun ha' => absurd (Int.lt_trans h1 ha') (Int.lt_irrefl _),
        fun hb' => absurd (Int.lt_trans h2 hb') (Int.lt_irrefl _)⟩

private theorem getSegmentIntersectionExact_spec_vert (p1 p2 p3 p4 : Point64)
    (hx : p3.x = p4.x) (hny : p3.y ≠ p4.y) :
    match getSegmentIntersectionExact p1 p2 p3 p4 with
    | none => ¬ SegsIntersectSpecQ p1 p2 p3 p4 true
    | some ip =>
      SegsIntersectSpecQ p1 p2 p3 p4 true ∧
      onAxisAlignedEdge ip p3 p4 ∧
      let (qx, qy) := exactCrossingQ p1 p2 p3 p4
      (p3.x = p4.x → ip.x = p3.x ∧ ratAbs ((ip.y : Rat) - qy) ≤ (1 : Rat) / 2) ∧
      (p3.y = p4.y → ip.y = p3.y ∧ ratAbs ((ip.x : Rat) - qx) ≤ (1 : Rat) / 2) := by
  have hspec := rc_segsIntersectSpecQ_vert_iff p1 p2 p3 p4 hx hny
  have hdy_ne : p4.y - p3.y ≠ 0 := rm_i_sub_ne (Ne.symm hny)
  have hr_eq0 : ∀ p : Point64, crossProductSign64 p p3 p4 = 0 ↔ p.x = p3.x := by
    intro p; rw [crossProductSign64_exact, triSign_eq_zero_iff]
    have hc : cross2 p p3 p4 = (p3.x - p.x) * (p4.y - p3.y) := by
      unfold cross2; rw [hx, Int.sub_self, Int.mul_zero, Int.sub_zero]
    rw [hc, Int.mul_eq_zero]
    exact ⟨fun h => (Int.eq_of_sub_eq_zero (h.resolve_right hdy_ne)).symm,
      fun h => Or.inl (Int.sub_eq_zero.mpr h.symm)⟩
  let P : Option Point64 → Prop := fun o =>
    match o with
    | none => ¬ SegsIntersectSpecQ p1 p2 p3 p4 true
    | some ip =>
      SegsIntersectSpecQ p1 p2 p3 p4 true ∧ onAxisAlignedEdge ip p3 p4 ∧
      let (qx, qy) := exactCrossingQ p1 p2 p3 p4
      (p3.x = p4.x → ip.x = p3.x ∧ ratAbs ((ip.y : Rat) - qy) ≤ (1 : Rat) / 2) ∧
      (p3.y = p4.y → ip.y = p3.y ∧ ratAbs ((ip.x : Rat) - qx) ≤ (1 : Rat) / 2)
  have hend : ∀ (p : Point64), p.x = p3.x → p1.x ≠ p2.x →
      (p1.y : Rat) + ((p3.x - p1.x : Int) : Rat) * ((p2.y - p1.y : Int) : Rat) /
        ((p2.x - p1.x : Int) : Rat) = (p.y : Rat) →
      min p1.x p2.x ≤ p3.x → p3.x ≤ max p1.x p2.x →
      P (if p.eq2D p3 || p.eq2D p4 then some p
         else if p3.y == p4.y then
           if decide (p.x > p3.x) == decide (p.x < p4.x) then some p else none
         else if decide (p.y > p3.y) == decide (p.y < p4.y) then some p else none) := by
    intro p hpx hne hqy hx1 hx2
    have hcr := rc_exactCrossingQ_vert p1 p2 p3 p4 hx hny hne
    have hwin : min p3.y p4.y ≤ p.y ∧ p.y ≤ max p3.y p4.y → P (some p) := by
      intro hb
      refine ⟨hspec.mpr ⟨hne, hx1, hx2, by rw [hqy]; exact Rat.intCast_le_intCast.mpr hb.1,
          by rw [hqy]; exact Rat.intCast_le_intCast.mpr hb.2⟩,
        Or.inl ⟨hx, hpx, hb.1, hb.2⟩, ?_⟩
      rw [hcr]; dsimp only
      refine ⟨fun _ => ⟨hpx, by rw [hqy, Rat.sub_self, ratAbs_zero]; exact rat_half_nonneg⟩,
        fun h => absurd h hny⟩
    by_cases he : (p.eq2D p3 || p.eq2D p4) = true
    · rw [ite_eq_left he]
      simp only [Point64.eq2D, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
      exact hwin (he.elim (fun ⟨_, h⟩ => ⟨h ▸ i_min_le_l _ _, h ▸ i_le_max_l _ _⟩)
        (fun ⟨_, h⟩ => ⟨h ▸ i_min_le_r _ _, h ▸ i_le_max_r _ _⟩))
    · have hne3 : p.y ≠ p3.y := fun h => he (by
        simp only [Point64.eq2D, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        exact Or.inl ⟨hpx, h⟩)
      have hne4 : p.y ≠ p4.y := fun h => he (by
        simp only [Point64.eq2D, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        exact Or.inr ⟨hpx.trans hx, h⟩)
      have hneF : ¬ (false = true) := by decide
      rw [ite_eq_right he, beq_false_of_ne hny, ite_eq_right hneF]
      by_cases hbet : (decide (p.y > p3.y) == decide (p.y < p4.y)) = true
      · rw [ite_eq_left hbet]; exact hwin ((between_dec_iff p.y p3.y p4.y hne3 hne4).mp hbet)
      · rw [ite_eq_right hbet]; dsimp only [P]
        rw [hspec]; intro h; have hl := h.2.2.2.1; have hr := h.2.2.2.2; rw [hqy] at hl hr
        exact hbet ((between_dec_iff p.y p3.y p4.y hne3 hne4).mpr
          ⟨Rat.intCast_le_intCast.mp hl, Rat.intCast_le_intCast.mp hr⟩)
  have hsame_iff : p1.x ≠ p3.x → p2.x ≠ p3.x →
      ((decide (crossProductSign64 p1 p3 p4 > 0) ==
        decide (crossProductSign64 p2 p3 p4 > 0)) = true ↔
       (p1.x < p3.x ∧ p2.x < p3.x) ∨ (p1.x > p3.x ∧ p2.x > p3.x)) := by
    intro hp1x hp2x
    simp only [beq_iff_eq]; rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, crossProductSign64_exact]
    have hc1 : cross2 p1 p3 p4 = (p3.x - p1.x) * (p4.y - p3.y) := by
      unfold cross2; rw [hx, Int.sub_self, Int.mul_zero, Int.sub_zero]
    have hc2 : cross2 p2 p3 p4 = (p3.x - p2.x) * (p4.y - p3.y) := by
      unfold cross2; rw [hx, Int.sub_self, Int.mul_zero, Int.sub_zero]
    change (0 < triSign (cross2 p1 p3 p4) ↔ 0 < triSign (cross2 p2 p3 p4)) ↔ _
    rw [triSign_pos_iff, triSign_pos_iff, hc1, hc2,
      rm_i_mul_same_sign_iff (rm_i_sub_ne hp1x.symm) (rm_i_sub_ne hp2x.symm) hdy_ne]
    have hlt : ∀ u v : Int, u - v < 0 ↔ u < v := fun u v =>
      ⟨fun h => Int.sub_pos.mp (by rw [← Int.neg_sub u v]; exact Int.neg_pos_of_neg h), i_sub_neg⟩
    rw [Int.sub_pos, Int.sub_pos, hlt, hlt]
  have hstrad_of : (crossProductSign64 p1 p3 p4 == 0) = false →
      (crossProductSign64 p2 p3 p4 == 0) = false →
      (decide (crossProductSign64 p1 p3 p4 > 0) ==
        decide (crossProductSign64 p2 p3 p4 > 0)) = false →
      (p1.x < p3.x ∧ p3.x < p2.x) ∨ (p2.x < p3.x ∧ p3.x < p1.x) := by
    intro hr1 hr2 hs1
    have hp1x : p1.x ≠ p3.x := fun h => by rw [(hr_eq0 p1).mpr h] at hr1; cases hr1
    have hp2x : p2.x ≠ p3.x := fun h => by rw [(hr_eq0 p2).mpr h] at hr2; cases hr2
    have hnot : ¬ ((p1.x < p3.x ∧ p2.x < p3.x) ∨ (p1.x > p3.x ∧ p2.x > p3.x)) :=
      fun h => by rw [(hsame_iff hp1x hp2x).mpr h] at hs1; cases hs1
    rcases Int.lt_or_gt_of_ne hp1x with h1 | h1
    · rcases Int.lt_or_gt_of_ne hp2x with h2 | h2
      · exact absurd (Or.inl ⟨h1, h2⟩) hnot
      · exact Or.inl ⟨h1, h2⟩
    · rcases Int.lt_or_gt_of_ne hp2x with h2 | h2
      · exact Or.inr ⟨h2, h1⟩
      · exact absurd (Or.inr ⟨h1, h2⟩) hnot
  have h34_branch : ∀ (p : Point64),
      (crossProductSign64 p1 p3 p4 == 0) = false → (crossProductSign64 p2 p3 p4 == 0) = false →
      (decide (crossProductSign64 p1 p3 p4 > 0) ==
        decide (crossProductSign64 p2 p3 p4 > 0)) = false →
      p.x = p3.x → min p3.y p4.y ≤ p.y → p.y ≤ max p3.y p4.y → crossProductSign64 p p1 p2 = 0 →
      P (if p.eq2D p1 || p.eq2D p2 then some p
         else if p1.y == p2.y then
           if decide (p.x > p1.x) == decide (p.x < p2.x) then some p else none
         else if decide (p.y > p1.y) == decide (p.y < p2.y) then some p else none) := by
    intro p hr1 hr2 hs1 hpx hy1 hy2 hcz
    have hp1x : p1.x ≠ p3.x := fun h => by rw [(hr_eq0 p1).mpr h] at hr1; cases hr1
    have hp2x : p2.x ≠ p3.x := fun h => by rw [(hr_eq0 p2).mpr h] at hr2; cases hr2
    have hstrad := hstrad_of hr1 hr2 hs1
    have hne : p1.x ≠ p2.x := hstrad.elim (fun h => Int.ne_of_lt (Int.lt_trans h.1 h.2))
      (fun h => Int.ne_of_gt (Int.lt_trans h.1 h.2))
    have hstrad_bnds : min p1.x p2.x ≤ p3.x ∧ p3.x ≤ max p1.x p2.x :=
      hstrad.elim (fun h => ⟨i_min_le_of_le (Or.inl (Int.le_of_lt h.1)),
        i_le_max_of_le (Or.inr (Int.le_of_lt h.2))⟩)
        (fun h => ⟨i_min_le_of_le (Or.inr (Int.le_of_lt h.1)),
          i_le_max_of_le (Or.inl (Int.le_of_lt h.2))⟩)
    have hcr := rc_exactCrossingQ_vert p1 p2 p3 p4 hx hny hne
    let qy : Rat := (p1.y : Rat) + ((p3.x - p1.x : Int) : Rat) * ((p2.y - p1.y : Int) : Rat) /
      ((p2.x - p1.x : Int) : Rat)
    have hqyp : qy = (p.y : Rat) := by
      rw [crossProductSign64_exact, triSign_eq_zero_iff] at hcz
      have hsub := rat_qy_sub_eq p1 p2 p p3.x hpx hne
      change qy - (p.y : Rat) = _ at hsub
      rw [hcz, Int.neg_zero, Rat.intCast_zero, Rat.div_def, Rat.zero_mul] at hsub
      have h1 := congrArg (· + (p.y : Rat)) hsub
      rwa [Rat.sub_add_cancel, Rat.zero_add] at h1
    have hcol : (if p.eq2D p1 || p.eq2D p2 then some p
        else if p1.y == p2.y then
          if decide (p.x > p1.x) == decide (p.x < p2.x) then some p else none
        else if decide (p.y > p1.y) == decide (p.y < p2.y) then some p else none) = some p := by
      have he : (p.eq2D p1 || p.eq2D p2) = false := by
        simp only [Point64.eq2D, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨Or.inl (hpx.symm ▸ Ne.symm hp1x), Or.inl (hpx.symm ▸ Ne.symm hp2x)⟩
      rw [he, ite_eq_right (by decide)]
      by_cases hpy : p1.y = p2.y
      · have hb : (decide (p.x > p1.x) == decide (p.x < p2.x)) = true := by
          rw [between_dec_iff p.x p1.x p2.x (hpx.symm ▸ Ne.symm hp1x) (hpx.symm ▸ Ne.symm hp2x),
            hpx]
          exact hstrad_bnds
        rw [beq_iff_eq.mpr hpy, ite_eq_left rfl, hb]; rfl
      · rw [crossProductSign64_exact, triSign_eq_zero_iff] at hcz
        unfold cross2 at hcz; rw [hpx] at hcz
        have hid1 : (p3.x - p1.x) * (p2.y - p1.y) = (p.y - p1.y) * (p2.x - p1.x) := by
          have h0 := Int.eq_of_sub_eq_zero hcz
          rw [← Int.neg_sub p3.x p1.x, ← Int.neg_sub p.y p1.y, Int.neg_mul, Int.neg_mul] at h0
          have h1 := congrArg (-·) h0; rwa [Int.neg_neg, Int.neg_neg] at h1
        have hid2 : (p2.x - p3.x) * (p2.y - p1.y) = (p2.y - p.y) * (p2.x - p1.x) := by
          have h1 : (p2.x - p1.x) * (p2.y - p1.y) - (p3.x - p1.x) * (p2.y - p1.y) =
              (p2.y - p1.y) * (p2.x - p1.x) - (p.y - p1.y) * (p2.x - p1.x) := by
            rw [Int.mul_comm (p2.x - p1.x) (p2.y - p1.y), hid1]
          rw [← Int.sub_mul, ← Int.sub_mul, i_sub_sub_cancel, i_sub_sub_cancel] at h1
          exact h1
        rcases collinear_between_y_of_x hid1 hid2 hstrad hpy with ⟨hy1', hy2', hne1, hne2⟩
        have hb : (decide (p.y > p1.y) == decide (p.y < p2.y)) = true := by
          rw [between_dec_iff p.y p1.y p2.y hne1 hne2]; exact ⟨hy1', hy2'⟩
        rw [beq_false_of_ne hpy, ite_eq_right (by decide), hb]; rfl
    rw [hcol]; dsimp only [P]
    refine ⟨hspec.mpr ⟨hne, hstrad_bnds.1, hstrad_bnds.2,
        by change ((min p3.y p4.y : Int) : Rat) ≤ qy; rw [hqyp]
           exact Rat.intCast_le_intCast.mpr hy1,
        by change qy ≤ ((max p3.y p4.y : Int) : Rat); rw [hqyp]
           exact Rat.intCast_le_intCast.mpr hy2⟩,
      Or.inl ⟨hx, hpx, hy1, hy2⟩, ?_⟩
    rw [hcr]; dsimp only
    exact ⟨fun _ => ⟨hpx, by
        change ratAbs ((p.y : Rat) - qy) ≤ _
        rw [hqyp, Rat.sub_self, ratAbs_zero]; exact rat_half_nonneg⟩,
      fun h => absurd h hny⟩
  have hsame2_iff : (crossProductSign64 p1 p3 p4 == 0) = false →
      (crossProductSign64 p2 p3 p4 == 0) = false →
      (decide (crossProductSign64 p1 p3 p4 > 0) ==
        decide (crossProductSign64 p2 p3 p4 > 0)) = false →
      (crossProductSign64 p3 p1 p2 == 0) = false →
      (crossProductSign64 p4 p1 p2 == 0) = false →
      ((decide (crossProductSign64 p3 p1 p2 > 0) ==
        decide (crossProductSign64 p4 p1 p2 > 0)) = true ↔
       ¬ SegsIntersectSpecQ p1 p2 p3 p4 true) := by
    intro hr1 hr2 hs1 hr3 hr4
    have h1ne : crossProductSign64 p1 p3 p4 ≠ 0 := fun h => by rw [h] at hr1; cases hr1
    have h2ne : crossProductSign64 p2 p3 p4 ≠ 0 := fun h => by rw [h] at hr2; cases hr2
    have h3ne : crossProductSign64 p3 p1 p2 ≠ 0 := fun h => by rw [h] at hr3; cases hr3
    have h4ne : crossProductSign64 p4 p1 p2 ≠ 0 := fun h => by rw [h] at hr4; cases hr4
    have h12le : crossProductSign64 p1 p3 p4 * crossProductSign64 p2 p3 p4 ≤ 0 :=
      Int.not_lt.mp fun hgt => by
        rw [(rm_same_sign_mul_pos_iff h1ne h2ne).mpr hgt] at hs1; cases hs1
    rw [← segmentsIntersect_iff_exact]; unfold segmentsIntersect; dsimp only
    rw [crossProductSign64_cyclic p3 p1 p2, crossProductSign64_cyclic p4 p1 p2,
        crossProductSign64_cyclic p1 p3 p4, crossProductSign64_cyclic p2 p3 p4,
        hr3, hr1, decide_eq_true h12le, rm_same_sign_mul_pos_iff h3ne h4ne]
    by_cases h34 : crossProductSign64 p3 p1 p2 * crossProductSign64 p4 p1 p2 > 0
    · rw [decide_eq_true h34]; exact ⟨fun _ h => Bool.noConfusion h, fun _ => h34⟩
    · rw [decide_eq_false h34]; exact ⟨fun h => absurd h h34, fun h => absurd rfl h⟩
  unfold getSegmentIntersectionExact; dsimp only
  change P _
  apply rm_ite6_pred
  · intro hr1
    have hp1x := (hr_eq0 p1).mp (beq_iff_eq.mp hr1)
    by_cases hp2x : p2.x = p3.x
    · rw [(hr_eq0 p2).mpr hp2x, beq_self_eq_true, ite_eq_left rfl]; dsimp only [P]
      rw [hspec]; intro h; exact h.1 (hp1x.trans hp2x.symm)
    · rw [beq_false_of_ne (fun h => hp2x ((hr_eq0 p2).mp h)), ite_eq_right (by decide)]
      have hqy1 : (p1.y : Rat) + ((p3.x - p1.x : Int) : Rat) * ((p2.y - p1.y : Int) : Rat) /
            ((p2.x - p1.x : Int) : Rat) = (p1.y : Rat) := by
        rw [hp1x, Int.sub_self, Rat.intCast_zero, Rat.div_def, Rat.zero_mul, Rat.zero_mul,
          Rat.add_zero]
      exact hend p1 hp1x (fun h => hp2x (h.symm.trans hp1x)) hqy1
        (hp1x ▸ i_min_le_l _ _) (hp1x ▸ i_le_max_l _ _)
  · intro hr1 hr2
    have hp1x : p1.x ≠ p3.x := fun h => by rw [(hr_eq0 p1).mpr h] at hr1; cases hr1
    have hp2x := (hr_eq0 p2).mp (beq_iff_eq.mp hr2)
    have hne12 : p1.x ≠ p2.x := fun h => hp1x (h.trans hp2x)
    have hqy2 : (p1.y : Rat) + ((p3.x - p1.x : Int) : Rat) * ((p2.y - p1.y : Int) : Rat) /
          ((p2.x - p1.x : Int) : Rat) = (p2.y : Rat) := by
      have hdx_ne : ((p2.x - p1.x : Int) : Rat) ≠ 0 :=
        rat_intCast_ne_zero (rm_i_sub_ne hne12.symm)
      rw [← hp2x, Rat.div_def, rm_rat_mul_right_comm, Rat.mul_inv_cancel _ hdx_ne, Rat.one_mul,
        Rat.intCast_sub, rm_rat_add_sub_cancel_l]
    exact hend p2 hp2x hne12 hqy2 (hp2x ▸ i_min_le_r _ _) (hp2x ▸ i_le_max_r _ _)
  · intro hr1 hr2 hs1; dsimp only [P]
    have hp1x : p1.x ≠ p3.x := fun h => by rw [(hr_eq0 p1).mpr h] at hr1; cases hr1
    have hp2x : p2.x ≠ p3.x := fun h => by rw [(hr_eq0 p2).mpr h] at hr2; cases hr2
    have hside := (hsame_iff hp1x hp2x).mp hs1
    rw [hspec]; rintro ⟨_, h1, h2, _, _⟩
    rcases hside with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Int.not_le.mpr (by
        by_cases h12 : p1.x ≤ p2.x
        · rw [rm_i_max_eq_r h12]; exact hb
        · rw [rm_i_max_eq_l (Int.le_of_lt (Int.not_le.mp h12))]; exact ha) h2
    · exact Int.not_le.mpr (by
        by_cases h12 : p1.x ≤ p2.x
        · rw [rm_i_min_eq_l h12]; exact ha
        · rw [rm_i_min_eq_r (Int.le_of_lt (Int.not_le.mp h12))]; exact hb) h1
  · intro hr1 hr2 hs1 hr3
    exact h34_branch p3 hr1 hr2 hs1 rfl (i_min_le_l _ _) (i_le_max_l _ _) (beq_iff_eq.mp hr3)
  · intro hr1 hr2 hs1 _ hr4
    exact h34_branch p4 hr1 hr2 hs1 hx.symm (i_min_le_r _ _) (i_le_max_r _ _)
      (beq_iff_eq.mp hr4)
  · intro hr1 hr2 hs1 hr3 hr4 hs2; dsimp only [P]
    exact (hsame2_iff hr1 hr2 hs1 hr3 hr4).mp hs2
  · intro hr1 hr2 hs1 hr3 hr4 hs2
    have hstrad := hstrad_of hr1 hr2 hs1
    have hne : p1.x ≠ p2.x := hstrad.elim (fun h => Int.ne_of_lt (Int.lt_trans h.1 h.2))
      (fun h => Int.ne_of_gt (Int.lt_trans h.1 h.2))
    have hseg : SegsIntersectSpecQ p1 p2 p3 p4 true :=
      Classical.byContradiction fun h => by
        rw [(hsame2_iff hr1 hr2 hs1 hr3 hr4).mpr h] at hs2; cases hs2
    have hsp := hspec.mp hseg
    let qy : Rat := (p1.y : Rat) + ((p3.x - p1.x : Int) : Rat) * ((p2.y - p1.y : Int) : Rat) /
      ((p2.x - p1.x : Int) : Rat)
    have hcan := canon_vert_yExact_eq p1 p2 p3.x hne
    dsimp only at hcan
    rw [beq_iff_eq.mpr hx, ite_eq_left rfl, beq_false_of_ne hne, ite_eq_right (by decide)]
    dsimp only [P]; rw [hcan]
    have hcb := rc_clampInt_bounds (roundEvenRat qy) (min p3.y p4.y) (max p3.y p4.y)
      (rm_i_min_le_max _ _)
    refine ⟨hseg, Or.inl ⟨hx, rfl, hcb.1, hcb.2⟩, ?_⟩
    rw [rc_exactCrossingQ_vert p1 p2 p3 p4 hx hny hne]; dsimp only
    refine ⟨fun _ => ⟨rfl, ?_⟩, fun h => absurd h hny⟩
    exact Rat.le_trans (rc_clampInt_dist_le hsp.2.2.2.1 hsp.2.2.2.2)
      (ratAbs_le_iff.mpr (roundEvenRat_error_le_half qy))

private theorem getSegmentIntersectionExact_swapXY (p1 p2 p3 p4 : Point64)
    (hy : p3.y = p4.y) (hnx : p3.x ≠ p4.x) :
    getSegmentIntersectionExact ⟨p1.y, p1.x, p1.z⟩ ⟨p2.y, p2.x, p2.z⟩
        ⟨p3.y, p3.x, p3.z⟩ ⟨p4.y, p4.x, p4.z⟩ =
      (getSegmentIntersectionExact p1 p2 p3 p4).map (fun p => ⟨p.y, p.x, p.z⟩) := by
  have hneg_eq0 : ∀ a : Int, (-a == 0) = (a == 0) := by
    intro a; by_cases h : a = 0
    · subst h; decide
    · rw [beq_false_of_ne h, beq_false_of_ne (fun hn => h (Int.neg_eq_zero.mp hn))]
  have hneg_same : ∀ a b : Int, a ≠ 0 → b ≠ 0 →
      (decide (-a > 0) == decide (-b > 0)) = (decide (a > 0) == decide (b > 0)) := by
    intro a b ha hb
    rcases Int.lt_or_gt_of_ne ha with h1 | h1 <;> rcases Int.lt_or_gt_of_ne hb with h2 | h2
    · rw [decide_eq_false (Int.not_lt.mpr (Int.le_of_lt h1)),
        decide_eq_false (Int.not_lt.mpr (Int.le_of_lt h2)),
        decide_eq_true (Int.neg_pos_of_neg h1), decide_eq_true (Int.neg_pos_of_neg h2)]; rfl
    · rw [decide_eq_false (Int.not_lt.mpr (Int.le_of_lt h1)), decide_eq_true h2,
        decide_eq_true (Int.neg_pos_of_neg h1),
        decide_eq_false (Int.not_lt.mpr (Int.le_of_lt (Int.neg_neg_of_pos h2)))]; rfl
    · rw [decide_eq_true h1, decide_eq_false (Int.not_lt.mpr (Int.le_of_lt h2)),
        decide_eq_false (Int.not_lt.mpr (Int.le_of_lt (Int.neg_neg_of_pos h1))),
        decide_eq_true (Int.neg_pos_of_neg h2)]; rfl
    · rw [decide_eq_true h1, decide_eq_true h2,
        decide_eq_false (Int.not_lt.mpr (Int.le_of_lt (Int.neg_neg_of_pos h1))),
        decide_eq_false (Int.not_lt.mpr (Int.le_of_lt (Int.neg_neg_of_pos h2)))]; rfl
  have heq2d : ∀ a b : Point64,
      Point64.eq2D ⟨a.y, a.x, a.z⟩ ⟨b.y, b.x, b.z⟩ = a.eq2D b := by
    intro a b; unfold Point64.eq2D; dsimp only; exact Bool.and_comm _ _
  have hcol_sw : ∀ p : Point64,
      (if Point64.eq2D ⟨p.y, p.x, p.z⟩ ⟨p3.y, p3.x, p3.z⟩ ||
          Point64.eq2D ⟨p.y, p.x, p.z⟩ ⟨p4.y, p4.x, p4.z⟩ then some (Point64.mk p.y p.x p.z)
       else if p3.x == p4.x then
         if decide (p.y > p3.y) == decide (p.y < p4.y) then some (Point64.mk p.y p.x p.z) else none
       else if decide (p.x > p3.x) == decide (p.x < p4.x) then some (Point64.mk p.y p.x p.z)
         else none) =
      (if p.eq2D p3 || p.eq2D p4 then some p
       else if p3.y == p4.y then
         if decide (p.x > p3.x) == decide (p.x < p4.x) then some p else none
       else if decide (p.y > p3.y) == decide (p.y < p4.y) then some p else none).map
        (fun q => Point64.mk q.y q.x q.z) := by
    intro p; rw [heq2d, heq2d, beq_false_of_ne hnx, beq_iff_eq.mpr hy]
    cases (p.eq2D p3 || p.eq2D p4)
    · cases (decide (p.x > p3.x) == decide (p.x < p4.x)) <;> rfl
    · rfl
  have hpy_ne_of : (decide (crossProductSign64 p1 p3 p4 > 0) ==
      decide (crossProductSign64 p2 p3 p4 > 0)) = false → p1.y ≠ p2.y := by
    intro hs1f hpy'
    have hc1 : cross2 p1 p3 p4 = -((p3.y - p1.y) * (p4.x - p3.x)) := by
      unfold cross2; rw [hy, Int.sub_self, Int.mul_zero, Int.zero_sub]
    have hc2 : cross2 p2 p3 p4 = -((p3.y - p2.y) * (p4.x - p3.x)) := by
      unfold cross2; rw [hy, Int.sub_self, Int.mul_zero, Int.zero_sub]
    have heq : crossProductSign64 p1 p3 p4 = crossProductSign64 p2 p3 p4 := by
      rw [crossProductSign64_exact, crossProductSign64_exact, hc1, hc2, hpy']
    rw [heq, beq_self_eq_true] at hs1f; cases hs1f
  have h34_sw_gen : ∀ p : Point64,
      (crossProductSign64 p1 p3 p4 == 0) = false → (crossProductSign64 p2 p3 p4 == 0) = false →
      (decide (crossProductSign64 p1 p3 p4 > 0) ==
        decide (crossProductSign64 p2 p3 p4 > 0)) = false →
      p.y = p3.y → crossProductSign64 p p1 p2 = 0 →
      (if Point64.eq2D ⟨p.y, p.x, p.z⟩ ⟨p1.y, p1.x, p1.z⟩ ||
          Point64.eq2D ⟨p.y, p.x, p.z⟩ ⟨p2.y, p2.x, p2.z⟩ then some (Point64.mk p.y p.x p.z)
       else if p1.x == p2.x then
         if decide (p.y > p1.y) == decide (p.y < p2.y) then some (Point64.mk p.y p.x p.z) else none
       else if decide (p.x > p1.x) == decide (p.x < p2.x) then some (Point64.mk p.y p.x p.z)
         else none) =
      (if p.eq2D p1 || p.eq2D p2 then some p
       else if p1.y == p2.y then
         if decide (p.x > p1.x) == decide (p.x < p2.x) then some p else none
       else if decide (p.y > p1.y) == decide (p.y < p2.y) then some p else none).map
        (fun q => Point64.mk q.y q.x q.z) := by
    intro p hr1f hr2f hs1f hpy hcz
    have hr1 : crossProductSign64 p1 p3 p4 ≠ 0 := fun h => by rw [h] at hr1f; cases hr1f
    have hr2 : crossProductSign64 p2 p3 p4 ≠ 0 := fun h => by rw [h] at hr2f; cases hr2f
    have hpy_ne := hpy_ne_of hs1f
    rw [heq2d, heq2d, beq_false_of_ne hpy_ne]
    cases (p.eq2D p1 || p.eq2D p2)
    · by_cases hpx : p1.x = p2.x
      · rw [beq_iff_eq.mpr hpx]
        cases (decide (p.y > p1.y) == decide (p.y < p2.y)) <;> rfl
      · rw [beq_false_of_ne hpx]
        have hbet_eq : (decide (p.x > p1.x) == decide (p.x < p2.x)) =
            (decide (p.y > p1.y) == decide (p.y < p2.y)) := by
          rw [crossProductSign64_exact, triSign_eq_zero_iff] at hcz; unfold cross2 at hcz
          have hid1 : (p.x - p1.x) * (p2.y - p1.y) = (p.y - p1.y) * (p2.x - p1.x) := by
            have h0 := Int.eq_of_sub_eq_zero hcz
            rw [← Int.neg_sub p.x p1.x, ← Int.neg_sub p.y p1.y, Int.neg_mul, Int.neg_mul] at h0
            have h1 := congrArg (-·) h0; rwa [Int.neg_neg, Int.neg_neg] at h1
          have hid2 : (p2.x - p.x) * (p2.y - p1.y) = (p2.y - p.y) * (p2.x - p1.x) := by
            have h1 : (p2.x - p1.x) * (p2.y - p1.y) - (p.x - p1.x) * (p2.y - p1.y) =
                (p2.y - p1.y) * (p2.x - p1.x) - (p.y - p1.y) * (p2.x - p1.x) := by
              rw [Int.mul_comm (p2.x - p1.x) (p2.y - p1.y), hid1]
            rw [← Int.sub_mul, ← Int.sub_mul, i_sub_sub_cancel, i_sub_sub_cancel] at h1
            exact h1
          have h1 : p.y ≠ p1.y := fun h => hr1 (by
            rw [crossProductSign64_exact, triSign_eq_zero_iff]; unfold cross2
            rw [← hy, ← hpy, h, Int.sub_self, Int.mul_zero, Int.zero_mul, Int.sub_self])
          have h2 : p.y ≠ p2.y := fun h => hr2 (by
            rw [crossProductSign64_exact, triSign_eq_zero_iff]; unfold cross2
            rw [← hy, ← hpy, h, Int.sub_self, Int.mul_zero, Int.zero_mul, Int.sub_self])
          have hx1 : p.x ≠ p1.x := fun h =>
            Int.mul_ne_zero (rm_i_sub_ne h1) (rm_i_sub_ne (Ne.symm hpx))
              (by rw [← hid1, h, Int.sub_self, Int.zero_mul])
          have hx2 : p.x ≠ p2.x := fun h =>
            Int.mul_ne_zero (rm_i_sub_ne h2.symm) (rm_i_sub_ne (Ne.symm hpx))
              (by rw [← hid2, h, Int.sub_self, Int.zero_mul])
          apply Bool.eq_iff_iff.mpr
          rw [between_dec_iff p.x p1.x p2.x hx1 hx2, between_dec_iff p.y p1.y p2.y h1 h2]
          have hprod : ((p.x - p1.x) * (p2.x - p.x)) * ((p2.y - p1.y) * (p2.y - p1.y)) =
              ((p.y - p1.y) * (p2.y - p.y)) * ((p2.x - p1.x) * (p2.x - p1.x)) := by
            calc ((p.x - p1.x) * (p2.x - p.x)) * ((p2.y - p1.y) * (p2.y - p1.y))
                = ((p.x - p1.x) * (p2.y - p1.y)) * ((p2.x - p.x) * (p2.y - p1.y)) := by
                  rw [Int.mul_assoc, Int.mul_left_comm (p2.x - p.x), ← Int.mul_assoc]
              _ = ((p.y - p1.y) * (p2.x - p1.x)) * ((p2.y - p.y) * (p2.x - p1.x)) := by
                  rw [hid1, hid2]
              _ = ((p.y - p1.y) * (p2.y - p.y)) * ((p2.x - p1.x) * (p2.x - p1.x)) := by
                  rw [Int.mul_assoc, Int.mul_left_comm (p2.x - p1.x), ← Int.mul_assoc]
          have hiff : (p.x - p1.x) * (p.x - p2.x) ≤ 0 ↔ (p.y - p1.y) * (p.y - p2.y) ≤ 0 := by
            have hl := int_mul_sq_le_zero_iff (a := (p.x - p1.x) * (p.x - p2.x))
              (rm_i_sub_ne hpy_ne.symm)
            have hr := int_mul_sq_le_zero_iff (a := (p.y - p1.y) * (p.y - p2.y))
              (rm_i_sub_ne (Ne.symm hpx))
            rw [← hl, ← hr, ← Int.neg_sub p2.x p.x, Int.mul_neg, Int.neg_mul,
              ← Int.neg_sub p2.y p.y, Int.mul_neg, Int.neg_mul, hprod]
          rwa [int_prod_le_zero_between, int_prod_le_zero_between] at hiff
        rw [hbet_eq]; cases (decide (p.y > p1.y) == decide (p.y < p2.y)) <;> rfl
    · rfl
  unfold getSegmentIntersectionExact; dsimp only
  refine rm_ite6_map (fun q : Point64 => Point64.mk q.y q.x q.z)
    (by rw [crossProductSign64_swapXY, hneg_eq0])
    (by rw [crossProductSign64_swapXY, hneg_eq0])
    (fun hr1 hr2 => by
      rw [crossProductSign64_swapXY, crossProductSign64_swapXY]
      exact hneg_same _ _ (fun h => by rw [h] at hr1; cases hr1)
        (fun h => by rw [h] at hr2; cases hr2))
    (by rw [crossProductSign64_swapXY, hneg_eq0])
    (by rw [crossProductSign64_swapXY, hneg_eq0])
    (fun hr3 hr4 => by
      rw [crossProductSign64_swapXY, crossProductSign64_swapXY]
      exact hneg_same _ _ (fun h => by rw [h] at hr3; cases hr3)
        (fun h => by rw [h] at hr4; cases hr4))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _; rw [crossProductSign64_swapXY, hneg_eq0]
    cases (crossProductSign64 p2 p3 p4 == 0)
    · exact hcol_sw p1
    · rfl
  · intro _ _; exact hcol_sw p2
  · intro _ _ _; rfl
  · intro hr1 hr2 hs1 hr3; exact h34_sw_gen p3 hr1 hr2 hs1 rfl (beq_iff_eq.mp hr3)
  · intro hr1 hr2 hs1 _ hr4; exact h34_sw_gen p4 hr1 hr2 hs1 hy.symm (beq_iff_eq.mp hr4)
  · intro _ _ _ _ _ _; rfl
  · intro _ _ hs1 _ _ _
    have hpy_ne := hpy_ne_of hs1
    apply rm_ite2_swap_map (fun q : Point64 => Point64.mk q.y q.x q.z)
      (beq_iff_eq.mpr hy) (beq_false_of_ne hnx) (beq_false_of_ne hpy_ne) (beq_false_of_ne hpy_ne)
    dsimp only [Option.map_some]
    have hc1 := canon_vert_yExact_eq ⟨p1.y, p1.x, p1.z⟩ ⟨p2.y, p2.x, p2.z⟩ p3.y hpy_ne
    have hc2 := canon_horz_xExact_eq p1 p2 p3.y hpy_ne
    dsimp only at hc1 hc2 ⊢
    rw [hc1, hc2]

/--
  **TRACK A HEADLINE THEOREM (`getSegmentIntersectionExact_spec`)**:
  For ANY non-degenerate axis-aligned segment `[p3, p4]`, our commit `096fe98` exact
  `getSegmentIntersectionExact p1 p2 p3 p4` returns:
  - `none` iff `¬ SegsIntersectSpecQ p1 p2 p3 p4 true`;
  - `some ip` iff `SegsIntersectSpecQ p1 p2 p3 p4 true`, with `onAxisAlignedEdge ip p3 p4`,
    EXACT `0` normal error, AND `≤ 1/2` tangential error relative to `exactCrossingQ p1 p2 p3 p4`!
-/
public theorem getSegmentIntersectionExact_spec (p1 p2 p3 p4 : Point64)
    (haxis : (p3.x = p4.x ∧ p3.y ≠ p4.y) ∨ (p3.y = p4.y ∧ p3.x ≠ p4.x)) :
    match getSegmentIntersectionExact p1 p2 p3 p4 with
    | none => ¬ SegsIntersectSpecQ p1 p2 p3 p4 true
    | some ip =>
      SegsIntersectSpecQ p1 p2 p3 p4 true ∧
      onAxisAlignedEdge ip p3 p4 ∧
      let (qx, qy) := exactCrossingQ p1 p2 p3 p4
      (p3.x = p4.x → ip.x = p3.x ∧ ratAbs ((ip.y : Rat) - qy) ≤ (1 : Rat) / 2) ∧
      (p3.y = p4.y → ip.y = p3.y ∧ ratAbs ((ip.x : Rat) - qx) ≤ (1 : Rat) / 2) := by
  rcases haxis with ⟨hx, hny⟩ | ⟨hy, hnx⟩
  · exact getSegmentIntersectionExact_spec_vert p1 p2 p3 p4 hx hny
  · have hv := getSegmentIntersectionExact_spec_vert
      ⟨p1.y, p1.x, p1.z⟩ ⟨p2.y, p2.x, p2.z⟩ ⟨p3.y, p3.x, p3.z⟩ ⟨p4.y, p4.x, p4.z⟩ hy hnx
    rw [getSegmentIntersectionExact_swapXY p1 p2 p3 p4 hy hnx] at hv
    cases hres : getSegmentIntersectionExact p1 p2 p3 p4 with
    | none =>
      rw [hres] at hv; dsimp only at hv
      rw [segsIntersectSpecQ_swapXY]; exact hv
    | some ip =>
      rw [hres] at hv; dsimp only [Option.map_some] at hv
      rcases hv with ⟨hseg, hon, hvx, _⟩
      have hseg' : SegsIntersectSpecQ p1 p2 p3 p4 true :=
        (segsIntersectSpecQ_swapXY p1 p2 p3 p4).mpr hseg
      have hpy_ne : p1.y ≠ p2.y := ((rc_segsIntersectSpecQ_horz_iff p1 p2 p3 p4 hy hnx).mp hseg').1
      rcases hvx hy with ⟨hvy, hvdist⟩
      have hcr1 := rc_exactCrossingQ_vert
        ⟨p1.y, p1.x, p1.z⟩ ⟨p2.y, p2.x, p2.z⟩ ⟨p3.y, p3.x, p3.z⟩ ⟨p4.y, p4.x, p4.z⟩ hy hnx hpy_ne
      have hcr2 := rc_exactCrossingQ_horz p1 p2 p3 p4 hy hnx hpy_ne
      rw [hcr1] at hvdist; dsimp only at hvy hvdist
      refine ⟨hseg', ?_, ?_⟩
      · unfold onAxisAlignedEdge at hon ⊢; dsimp only at hon
        rcases hon with ⟨_, h1, h2, h3⟩ | ⟨h1, _, _, _⟩
        · exact Or.inr ⟨hy, h1, h2, h3⟩
        · exact absurd h1 hnx
      · rw [hcr2]; dsimp only
        exact ⟨fun h => absurd h hnx, fun _ => ⟨hvy, hvdist⟩⟩

/-- Every crossing returned by `getRectIntersectionExact` lies on the returned side of `r`,
    inside `r`, satisfies `SegsIntersectSpecQ`, and has `≤ 1/2` coordinate error. -/
public theorem getRectIntersectionExact_on_boundary (r : Rect64)
    (hvalid : r.left < r.right ∧ r.top < r.bottom)
    (p p2 : Point64) (loc outLoc : RectLocation) (ip : Point64)
    (hres : getRectIntersectionExact r p p2 loc = some (outLoc, ip)) :
    let (eA, eB) := rectEdgeEndpoints r outLoc
    outLoc ≠ .inside ∧
    SegsIntersectSpecQ p p2 eA eB true ∧
    onAxisAlignedEdge ip eA eB ∧
    r.containsPtClosed ip = true ∧
    ratAbs ((ip.x : Rat) - (exactCrossingQ p p2 eA eB).1) ≤ (1 : Rat) / 2 ∧
    ratAbs ((ip.y : Rat) - (exactCrossingQ p p2 eA eB).2) ≤ (1 : Rat) / 2 := by
  have hEdge : ∀ (eA eB : Point64),
      ((eA.x = eB.x ∧ eA.y ≠ eB.y) ∨ (eA.y = eB.y ∧ eA.x ≠ eB.x)) →
      (r.left ≤ eA.x ∧ eA.x ≤ r.right ∧ r.left ≤ eB.x ∧ eB.x ≤ r.right ∧
       r.top ≤ eA.y ∧ eA.y ≤ r.bottom ∧ r.top ≤ eB.y ∧ eB.y ≤ r.bottom) →
      ∀ q, getSegmentIntersectionExact p p2 eA eB = some q →
      SegsIntersectSpecQ p p2 eA eB true ∧ onAxisAlignedEdge q eA eB ∧
      r.containsPtClosed q = true ∧
      ratAbs ((q.x : Rat) - (exactCrossingQ p p2 eA eB).1) ≤ (1 : Rat) / 2 ∧
      ratAbs ((q.y : Rat) - (exactCrossingQ p p2 eA eB).2) ≤ (1 : Rat) / 2 := by
    intro eA eB hax hb q hq
    have hsp := getSegmentIntersectionExact_spec p p2 eA eB hax
    rw [hq] at hsp
    have hcont := rc_onAxis_containsPtClosed r hb hsp.2.1
    rcases hax with ⟨hx, hny⟩ | ⟨hy, hnx⟩
    · have hv := hsp.2.2.1 hx
      have hcr := rc_exactCrossingQ_vert p p2 eA eB hx hny
        ((rc_segsIntersectSpecQ_vert_iff p p2 eA eB hx hny).mp hsp.1).1
      exact ⟨hsp.1, hsp.2.1, hcont,
        by rw [hcr]; dsimp only; rw [hv.1, Rat.sub_self, ratAbs_zero]; exact rat_half_nonneg, hv.2⟩
    · have hh := hsp.2.2.2 hy
      have hcr := rc_exactCrossingQ_horz p p2 eA eB hy hnx
        ((rc_segsIntersectSpecQ_horz_iff p p2 eA eB hy hnx).mp hsp.1).1
      exact ⟨hsp.1, hsp.2.1, hcont, hh.2,
        by rw [hcr]; dsimp only; rw [hh.1, Rat.sub_self, ratAbs_zero]; exact rat_half_nonneg⟩
  have hlr := Int.le_of_lt hvalid.1; have htb := Int.le_of_lt hvalid.2
  unfold getRectIntersectionExact at hres; dsimp only at hres
  rcases rc_rect_dispatch_mem hres with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact ⟨by decide, hEdge ⟨r.left, r.top, 0⟩ ⟨r.left, r.bottom, 0⟩
      (Or.inl ⟨rfl, Int.ne_of_lt hvalid.2⟩)
      ⟨Int.le_refl _, hlr, Int.le_refl _, hlr, Int.le_refl _, htb, htb, Int.le_refl _⟩ ip h⟩
  · exact ⟨by decide, hEdge ⟨r.right, r.top, 0⟩ ⟨r.right, r.bottom, 0⟩
      (Or.inl ⟨rfl, Int.ne_of_lt hvalid.2⟩)
      ⟨hlr, Int.le_refl _, hlr, Int.le_refl _, Int.le_refl _, htb, htb, Int.le_refl _⟩ ip h⟩
  · exact ⟨by decide, hEdge ⟨r.left, r.top, 0⟩ ⟨r.right, r.top, 0⟩
      (Or.inr ⟨rfl, Int.ne_of_lt hvalid.1⟩)
      ⟨Int.le_refl _, hlr, hlr, Int.le_refl _, Int.le_refl _, htb, Int.le_refl _, htb⟩ ip h⟩
  · exact ⟨by decide, hEdge ⟨r.right, r.bottom, 0⟩ ⟨r.left, r.bottom, 0⟩
      (Or.inr ⟨rfl, Int.ne_of_gt hvalid.1⟩)
      ⟨hlr, Int.le_refl _, Int.le_refl _, hlr, htb, Int.le_refl _, htb, Int.le_refl _⟩ ip h⟩

end LeanQbe.T.Examples.Clipper2.Proofs
