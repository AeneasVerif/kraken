/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith
public import LeanQbe.T.Examples.Clipper2.Ref.Engine
public import LeanQbe.T.Examples.Clipper2.Ref.Offset
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit
import LeanQbe.T.Examples.Clipper2.Proofs.EngineSweepMath

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.OffsetHoleMath: Machine-checked Track A & Track B
  `USINGZ` contract and unconditional hole-monotonicity proofs for
  `LeanQbe.T.Examples.Clipper2.Ref.Offset` (complementing
  `LeanQbe.T.Examples.Clipper2.Proofs.OffsetMath`).

  Headline theorems:
  1. Seth Hillbrand's `master:USINGZ.md` contract (`64b7d6e`, Audit 3a.4):
     `sharedNonZeroZ_spec`, `sethUsingZ_offset_contract`, `sethUsingZ_intraCorner_continuity`,
     `sethUsingZ_concrete_witnesses`.
  2. Track A concrete unconditional hole monotonicity (`8a2788e`, Audit 3a.5):
     `offsetTotalWindingQ_append`, `totalWindingEdgesQ_offsetPathQToEdges_eq`,
     `cleanHoleQ_winding_nonpos`, `offsetStage2InputsQ_monotonicity`,
     `offsetClosedQ_unconditional_hole_monotonicity`, `cleanHoleWinding_no_outer_leak`,
     and concrete witnesses for #1110, CX-9 (`Miter`), CX-10 (`Square`, `Round`, `|delta|<0.5`),
     and constant-delta `Bevel`.
  3. Track B fixed-width `Int64` discrete hole monotonicity (Audit 3b.4):
     `offsetTotalWinding64Q_append`, `isDiscreteHoleCleaner64_nonempty`,
     `isDiscreteHoleCleaner64_nontrivial`, `cleanHole64_winding_nonpos`,
     `saturatePath64_valid`, `clipperOffset64_stage2_input_winding_monotone`,
     `clipperOffset64_discrete_monotonicity`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Pure `Int` / `Rat` Micro-Kit -/

private theorem oh_r_zero_sub (a : Rat) : 0 - a = -a := by rw [Rat.sub_eq_add_neg, Rat.zero_add]
private theorem oh_r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem oh_r_div_cancel {a b : Rat} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hb, Rat.mul_one]
private theorem oh_r_mul_div_cancel_l {a b : Rat} (hb : b ≠ 0) : (b * a) / b = a := by
  rw [Rat.mul_comm, Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ hb, Rat.mul_one]
private theorem oh_r_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  Rat.div_def a b ▸ Rat.mul_pos ha (Rat.inv_pos.mpr hb)
private theorem oh_r_pos_mul_nonneg {c x : Rat} (hc : 0 < c) (h : 0 ≤ c * x) : 0 ≤ x := by
  have h1 := rat_mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hc))
  rw [← Rat.div_def, ← Rat.div_def, Rat.div_def 0 c, Rat.zero_mul,
    oh_r_mul_div_cancel_l (rat_ne_zero_of_pos hc)] at h1
  exact h1
private theorem oh_r_neg_pos_iff {s : Rat} : (-s > 0) ↔ (s < 0) := by
  constructor
  · intro h; rw [Rat.lt_iff_sub_pos, oh_r_zero_sub]; exact h
  · intro h; rw [Rat.lt_iff_sub_pos, oh_r_zero_sub] at h; exact h
private theorem oh_r_neg_neg_iff {s : Rat} : (-s < 0) ↔ (s > 0) := by
  constructor
  · intro h; rw [Rat.lt_iff_sub_pos, Rat.sub_eq_add_neg, Rat.neg_neg, Rat.zero_add] at h; exact h
  · intro h; rw [Rat.lt_iff_sub_pos, Rat.sub_eq_add_neg, Rat.neg_neg, Rat.zero_add]; exact h
private theorem oh_r_cross_rev (ax ay bx by_ qx qy : Rat) :
    (ax - bx) * (qy - by_) - (ay - by_) * (qx - bx) =
      -((bx - ax) * (qy - ay) - (by_ - ay) * (qx - ax)) := by grind
private theorem oh_r_cross_alt (ax ay bx by_ qx qy : Rat) :
    (bx - ax) * (qy - by_) - (by_ - ay) * (qx - bx) =
      (bx - ax) * (qy - ay) - (by_ - ay) * (qx - ax) := by grind
private theorem oh_ring_xcol (x1 y1 x2 y2 qx qy : Rat)
    (h : (y2 - y1) * (qx - x1) = (x2 - x1) * (qy - y1)) :
    (y2 - y1) * (x2 - qx) = (x2 - x1) * (y2 - qy) := by grind
private theorem oh_ring_subseg_cross (ax ay bx by_ qx qy yLo yHi d1 d2 : Rat)
    (hd1 : d1 * (by_ - ay) = (yHi - ay) * (bx - ax))
    (hd2 : d2 * (by_ - ay) = (yLo - ay) * (bx - ax)) :
    (((ax + d1) - (ax + d2)) * (qy - yLo) - (yHi - yLo) * (qx - (ax + d2))) * (by_ - ay) =
      (yHi - yLo) * ((bx - ax) * (qy - ay) - (by_ - ay) * (qx - ax)) := by grind
private theorem oh_r_cross_zero_flip {ax ay bx by_ qx qy : Rat}
    (h : (bx - ax) * (qy - ay) - (by_ - ay) * (qx - ax) = 0) :
    (ax - bx) * (qy - by_) - (ay - by_) * (qx - bx) = 0 := by
  rw [oh_r_cross_rev, h, Rat.neg_zero]
private theorem oh_r_sub_eq_zero_imp {a b : Rat} (h : a - b = 0) : a = b := by
  have := congrArg (· + b) h
  rwa [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add] at this
private theorem oh_r_min_comm (u v : Rat) : min v u = min u v := by
  simp only [min]
  by_cases h1 : v ≤ u <;> by_cases h2 : u ≤ v
  · rw [ite_eq_left h1, ite_eq_left h2]; exact Rat.le_antisymm h1 h2
  · rw [ite_eq_left h1, ite_eq_right h2]
  · rw [ite_eq_right h1, ite_eq_left h2]
  · exact absurd (Rat.le_of_lt (Rat.not_le.mp h1)) h2
private theorem oh_r_max_comm (u v : Rat) : max v u = max u v := by
  simp only [max]
  by_cases h1 : v ≤ u <;> by_cases h2 : u ≤ v
  · rw [ite_eq_left h1, ite_eq_left h2]; exact Rat.le_antisymm h2 h1
  · rw [ite_eq_left h1, ite_eq_right h2]
  · rw [ite_eq_right h1, ite_eq_left h2]
  · exact absurd (Rat.le_of_lt (Rat.not_le.mp h1)) h2
private theorem oh_i_add_le_left {a b : Int} (hb : b ≤ 0) : a + b ≤ a := by
  have := Int.add_le_add_left hb a; rwa [Int.add_zero] at this
private theorem oh_i_le_add_right {a b : Int} (hb : 0 ≤ b) : a ≤ a + b := by
  have := Int.add_le_add_left hb a; rwa [Int.add_zero] at this
private theorem oh_i_add_nonpos {a b : Int} (ha : a ≤ 0) (hb : b ≤ 0) : a + b ≤ 0 := by
  have := Int.add_le_add ha hb; rwa [Int.add_zero] at this
private theorem oh_i_foldl_add_shift {α : Type} (f : α → Int) (xs : List α) (init : Int) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => rw [List.foldl_nil, List.foldl_nil, Int.add_zero]
  | cons x rest ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (init + f x), ih (f x), Int.add_assoc]

private theorem oh_sharedZ_body (a b c d : Int) :
    let res : Option Int :=
      if a != 0 && (a == c || a == d) then some a
      else if c != 0 && c == b then some c
      else if b != 0 && b == d then some b
      else none
    (∀ z, res = some z → z ≠ 0 ∧ (z = a ∨ z = b) ∧ (z = c ∨ z = d)) ∧
    (res = none ↔ (a = 0 ∨ (a ≠ c ∧ a ≠ d)) ∧ (b = 0 ∨ (b ≠ c ∧ b ≠ d))) := by
  dsimp only
  by_cases h1 : (a != 0 && (a == c || a == d)) = true
  · rw [ite_eq_left h1]
    rcases Bool.and_eq_true _ _ |>.mp h1 with ⟨ha0, hacd⟩
    have ha0' : a ≠ 0 := bne_iff_ne.mp ha0
    have hacd' : a = c ∨ a = d := (Bool.or_eq_true _ _ |>.mp hacd).imp beq_iff_eq.mp beq_iff_eq.mp
    refine ⟨fun z hz => by injection hz with h; subst h; exact ⟨ha0', Or.inl rfl, hacd'⟩,
      Iff.intro (fun hc => nomatch hc) (fun ⟨ha, _⟩ => False.elim (ha.elim ha0' fun ⟨h1', h2'⟩ =>
        hacd'.elim (fun hc => absurd hc h1') (fun hd => absurd hd h2')))⟩
  · rw [ite_eq_right h1]
    by_cases h2 : (c != 0 && c == b) = true
    · rw [ite_eq_left h2]
      rcases Bool.and_eq_true _ _ |>.mp h2 with ⟨hc0, hcb⟩
      have hc0' : c ≠ 0 := bne_iff_ne.mp hc0; have hcb' : c = b := beq_iff_eq.mp hcb
      refine ⟨fun z hz => by injection hz with h; subst h; exact ⟨hc0', Or.inr hcb', Or.inl rfl⟩,
        Iff.intro (fun hc => nomatch hc) (fun ⟨_, hb⟩ => False.elim (hb.elim (hcb' ▸ hc0')
          fun ⟨hbc, _⟩ => absurd hcb'.symm hbc))⟩
    · rw [ite_eq_right h2]
      by_cases h3 : (b != 0 && b == d) = true
      · rw [ite_eq_left h3]
        rcases Bool.and_eq_true _ _ |>.mp h3 with ⟨hb0, hbd⟩
        have hb0' : b ≠ 0 := bne_iff_ne.mp hb0; have hbd' : b = d := beq_iff_eq.mp hbd
        refine ⟨fun z hz => by injection hz with h; subst h; exact ⟨hb0', Or.inr rfl, Or.inr hbd'⟩,
          Iff.intro (fun hc => nomatch hc) (fun ⟨_, hb⟩ => False.elim (hb.elim hb0'
            fun ⟨_, hbd0⟩ => absurd hbd' hbd0))⟩
      · rw [ite_eq_right h3]
        refine ⟨(fun _ hc => nomatch hc), ?_⟩
        refine Iff.intro (fun _ => ⟨?_, ?_⟩) (fun _ => rfl)
        · by_cases ha0 : a = 0
          · exact Or.inl ha0
          · exact Or.inr ⟨fun hac => h1 (by rw [bne_iff_ne.mpr ha0, beq_iff_eq.mpr hac]; rfl),
              fun had => h1 (by rw [bne_iff_ne.mpr ha0, beq_iff_eq.mpr had, Bool.or_true]; rfl)⟩
        · by_cases hb0 : b = 0
          · exact Or.inl hb0
          · exact Or.inr
              ⟨fun hbc => h2 (by rw [bne_iff_ne.mpr (hbc ▸ hb0), beq_iff_eq.mpr hbc.symm]; rfl),
               fun hbd => h3 (by rw [bne_iff_ne.mpr hb0, beq_iff_eq.mpr hbd]; rfl)⟩

private theorem oh_crossing_body
    (userCb : Option (Point64 → Point64 → Point64 → Point64 → Point64 → Point64))
    (b1 t1 b2 t2 ipRaw ipPre : Point64) (hx : ipPre.x = ipRaw.x) (hy : ipPre.y = ipRaw.y) :
    let res : Point64 × Nat :=
      match sharedNonZeroZ b1 t1 b2 t2 with
      | some zShared => ({ ipRaw with z := zShared }, 0)
      | none => match userCb with
        | none => (ipPre, 0)
        | some cb => ({ ipRaw with z := (cb b1 t1 b2 t2 ipPre).z }, 1)
    res.1.x = ipRaw.x ∧ res.1.y = ipRaw.y ∧
    match sharedNonZeroZ b1 t1 b2 t2 with
    | some zShared => zShared ≠ 0 ∧ res.1.z = zShared ∧ res.2 = 0
    | none => match userCb with
      | none => res.1 = ipPre ∧ res.2 = 0
      | some cb => res.1.z = (cb b1 t1 b2 t2 ipPre).z ∧ res.2 = 1 := by
  dsimp only
  cases hsh : sharedNonZeroZ b1 t1 b2 t2 with
  | some zShared =>
    have hsp := (oh_sharedZ_body b1.z t1.z b2.z t2.z).1 zShared hsh
    exact ⟨rfl, rfl, hsp.1, rfl, rfl⟩
  | none =>
    cases userCb with
    | none => exact ⟨hx, hy, rfl, rfl⟩
    | some cb => exact ⟨rfl, rfl, rfl, rfl⟩

public section

/-! ## 1. Track A — Seth Hillbrand's `master:USINGZ.md` Contract (Audit 3a.4, `64b7d6e`) -/

/-- Exact characterization of `sharedNonZeroZ` (`clipper.offset.cpp:1110-1112`). -/
theorem sharedNonZeroZ_spec (b1 t1 b2 t2 : Point64) :
    (∀ z, sharedNonZeroZ b1 t1 b2 t2 = some z →
      z ≠ 0 ∧ (z = b1.z ∨ z = t1.z) ∧ (z = b2.z ∨ z = t2.z)) ∧
    (sharedNonZeroZ b1 t1 b2 t2 = none ↔
      (b1.z = 0 ∨ (b1.z ≠ b2.z ∧ b1.z ≠ t2.z)) ∧
      (t1.z = 0 ∨ (t1.z ≠ b2.z ∧ t1.z ≠ t2.z))) :=
  oh_sharedZ_body b1.z t1.z b2.z t2.z

/--
  **2. Seth Hillbrand's `master:USINGZ.md` Contract for `ClipperOffset` (Audit 3a.4)**:
  Proves every clause of `master:USINGZ.md:13` for `ClipperOffset::ZCB` (commit `64b7d6e`)
  AND `OffsetPolygonCrossings`:
  (a) Stage-1 offset vertices and `OffsetPolygonCrossings` direct corners (`offsetDirectCornerZ`)
      preserve `(ip.x, ip.y)`, copy `vSrc.z`, and invoke `userCb` `0` times;
  (b) At Stage-2 crossings (`offsetCrossingZ`), `(ip.x, ip.y)` is never modified;
  (c) `enginePrepareZ` places Subject endpoints before Clip endpoints;
  (d) If the crossing edges share a nonzero `z` (`sharedNonZeroZ = some zShared`), then
      `zShared ≠ 0`, `ipOut.z = zShared`, and `userCb` is invoked **`0` times**;
  (e) Otherwise (`sharedNonZeroZ = none`), if `userCb = none` then `ipOut = ipPre` with `0` calls,
      and if `userCb = some cb` then `cb` is invoked **exactly `1` time** on the
      `SetZ`-prepopulated point `ipPre` with Subject endpoints before Clip endpoints!
-/
theorem sethUsingZ_offset_contract
    (defaultZ : Int)
    (userCb : Option (Point64 → Point64 → Point64 → Point64 → Point64 → Point64))
    (pt1 : PathType) (e1bot e1top e2bot e2top ipRaw : Point64) :
    let (ipOut, calls) := offsetCrossingZ defaultZ userCb pt1 e1bot e1top e2bot e2top ipRaw
    let (b1, t1, b2, t2, ipPre) := enginePrepareZ defaultZ pt1 e1bot e1top e2bot e2top ipRaw
    ipOut.x = ipRaw.x ∧ ipOut.y = ipRaw.y ∧
    (pt1 = .subject → b1 = e1bot ∧ t1 = e1top ∧ b2 = e2bot ∧ t2 = e2top) ∧
    (pt1 = .clip → b1 = e2bot ∧ t1 = e2top ∧ b2 = e1bot ∧ t2 = e1top) ∧
    (∀ vSrc : Point64,
      let (dOut, dCalls) := offsetDirectCornerZ vSrc ipRaw
      dOut.x = ipRaw.x ∧ dOut.y = ipRaw.y ∧ dOut.z = vSrc.z ∧ dCalls = 0) ∧
    match sharedNonZeroZ b1 t1 b2 t2 with
    | some zShared =>
      zShared ≠ 0 ∧ ipOut.z = zShared ∧ calls = 0
    | none =>
      match userCb with
      | none => ipOut = ipPre ∧ calls = 0
      | some cb => ipOut.z = (cb b1 t1 b2 t2 ipPre).z ∧ calls = 1 := by
  cases pt1 with
  | subject =>
    have hb := oh_crossing_body userCb e1bot e1top e2bot e2top ipRaw
      (enginePrepareZ defaultZ .subject e1bot e1top e2bot e2top ipRaw).2.2.2.2 rfl rfl
    exact ⟨hb.1, hb.2.1, (fun _ => ⟨rfl, rfl, rfl, rfl⟩), (fun h => nomatch h),
      (fun _ => ⟨rfl, rfl, rfl, rfl⟩), hb.2.2⟩
  | clip =>
    have hb := oh_crossing_body userCb e2bot e2top e1bot e1top ipRaw
      (enginePrepareZ defaultZ .clip e1bot e1top e2bot e2top ipRaw).2.2.2.2 rfl rfl
    exact ⟨hb.1, hb.2.1, (fun h => nomatch h), (fun _ => ⟨rfl, rfl, rfl, rfl⟩),
      (fun _ => ⟨rfl, rfl, rfl, rfl⟩), hb.2.2⟩

/--
  **Intra-Corner Continuity Across `OffsetPolygonCrossings` vs. Stage-2 Union (Kills CX-8)**:
  When two offset edges meeting at a corner both inherited the source corner's nonzero `vSrc.z`,
  Stage-2 `offsetCrossingZ` produces the EXACT same `(z = vSrc.z, calls = 0)` as Note-12 /
  `NonNegativeInput` `offsetDirectCornerZ`, regardless of `delta` magnitude or `userCb`.
-/
theorem sethUsingZ_intraCorner_continuity
    (defaultZ : Int)
    (userCb : Option (Point64 → Point64 → Point64 → Point64 → Point64 → Point64))
    (pt1 : PathType) (e1bot e1top e2bot e2top vSrc ipRaw : Point64)
    (hv : vSrc.z ≠ 0) (he1 : e1bot.z = vSrc.z) (he2 : e2bot.z = vSrc.z) :
    offsetCrossingZ defaultZ userCb pt1 e1bot e1top e2bot e2top ipRaw =
      offsetDirectCornerZ vSrc ipRaw := by
  have hsh : ∀ a t1 b t2 : Point64, a.z = vSrc.z → b.z = vSrc.z →
      sharedNonZeroZ a t1 b t2 = some vSrc.z := fun a t1 b t2 ha hb => by
    unfold sharedNonZeroZ; rw [ha, hb, bne_iff_ne.mpr hv, beq_self_eq_true]; rfl
  unfold offsetCrossingZ offsetDirectCornerZ
  cases pt1
  · change (match sharedNonZeroZ e1bot e1top e2bot e2top with
      | some z => ({ ipRaw with z := z }, 0) | none => _) = _
    rw [hsh e1bot e1top e2bot e2top he1 he2]
  · change (match sharedNonZeroZ e2bot e2top e1bot e1top with
      | some z => ({ ipRaw with z := z }, 0) | none => _) = _
    rw [hsh e2bot e2top e1bot e1top he2 he1]

/-- Concrete witnesses for BOTH clauses of Seth Hillbrand's `master:USINGZ.md`. -/
theorem sethUsingZ_concrete_witnesses :
    let cb := fun _ _ _ _ (p : Point64) => { p with z := 999 }
    let p7a : Point64 := ⟨0, 0, 7⟩
    let p7b : Point64 := ⟨100, 0, 7⟩
    let p8a : Point64 := ⟨0, 100, 8⟩
    let p8b : Point64 := ⟨100, 100, 8⟩
    let p0a : Point64 := ⟨0, 0, 0⟩
    let p0b : Point64 := ⟨100, 0, 0⟩
    let ip : Point64 := ⟨20, 20, 0⟩
    offsetCrossingZ 0 (some cb) .subject p7a p7b p7a p7b ip = ({ ip with z := 7 }, 0) ∧
    offsetCrossingZ 0 (some cb) .subject p7a p7b p8a p8b ip = ({ ip with z := 999 }, 1) ∧
    offsetCrossingZ 0 (some cb) .subject p0a p0b p0a p0b ip = ({ ip with z := 999 }, 1) := by
  decide

/-! ## 2. Track A — Unconditional Hole Monotonicity (Audit 3a.5, `8a2788e`) -/

theorem offsetTotalWindingQ_append (q : PointQ) (xs ys : List PathQ) :
    offsetTotalWindingQ q (xs ++ ys) =
      offsetTotalWindingQ q xs + offsetTotalWindingQ q ys := by
  unfold offsetTotalWindingQ
  rw [List.foldl_append, oh_i_foldl_add_shift]

private theorem offsetLiesOnAnyEdgeQ_append (q : PointQ) (xs ys : List PathQ) :
    OffsetLiesOnAnyEdgeQ q (xs ++ ys) ↔
      OffsetLiesOnAnyEdgeQ q xs ∨ OffsetLiesOnAnyEdgeQ q ys := by
  unfold OffsetLiesOnAnyEdgeQ
  constructor
  · rintro ⟨p, hp, hon⟩
    rcases List.mem_append.mp hp with hx | hy
    · exact Or.inl ⟨p, hx, hon⟩
    · exact Or.inr ⟨p, hy, hon⟩
  · rintro (⟨p, hx, hon⟩ | ⟨p, hy, hon⟩)
    · exact ⟨p, List.mem_append_left ys hx, hon⟩
    · exact ⟨p, List.mem_append_right xs hy, hon⟩

private theorem edgeWindQ_rev (a b q : PtQ) : edgeWindQ b a q = - edgeWindQ a b q := by
  unfold edgeWindQ crossPtQ
  rw [oh_r_cross_rev]
  generalize (b.x - a.x) * (q.y - a.y) - (b.y - a.y) * (q.x - a.x) = s
  by_cases ha : a.y ≤ q.y <;> by_cases hb : b.y ≤ q.y
  · simp [ha, hb, Rat.not_lt.mpr ha, Rat.not_lt.mpr hb]
  · simp only [ha, hb, Rat.not_le.mp hb, true_and, oh_r_neg_pos_iff, ↓reduceIte]
    by_cases hs : s < 0 <;> simp [hs]
  · simp only [ha, hb, Rat.not_le.mp ha, true_and, oh_r_neg_neg_iff, ↓reduceIte]
    by_cases hs : s > 0 <;> simp [hs]
  · simp [ha, hb]

private theorem totalWindingEdgesQ_append_eq (xs ys : List DirectedEdgeQ) (q : PtQ) :
    totalWindingEdgesQ (xs ++ ys) q = totalWindingEdgesQ xs q + totalWindingEdgesQ ys q := by
  unfold totalWindingEdgesQ; rw [List.foldl_append, oh_i_foldl_add_shift]

private theorem totalWindingEdgesQ_map_rev (es : List DirectedEdgeQ) (q : PtQ) :
    totalWindingEdgesQ (es.map DirectedEdgeQ.rev) q = - totalWindingEdgesQ es q := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    unfold totalWindingEdgesQ at ih ⊢
    simp only [List.map_cons, List.foldl_cons, Int.zero_add, DirectedEdgeQ.rev]
    rw [oh_i_foldl_add_shift _ (rest.map DirectedEdgeQ.rev), oh_i_foldl_add_shift _ rest,
      edgeWindQ_rev, ih, Int.neg_add]

private theorem x_between_of_collinear {ax ay bx by_ qx qy : Rat}
    (hcol : (bx - ax) * (qy - ay) - (by_ - ay) * (qx - ax) = 0)
    (hyne : ay ≠ by_) (hylo : min ay by_ ≤ qy) (hyhi : qy ≤ max ay by_) :
    min ax bx ≤ qx ∧ qx ≤ max ax bx := by
  have hup : ∀ {x1 y1 x2 y2 : Rat},
      (x2 - x1) * (qy - y1) - (y2 - y1) * (qx - x1) = 0 →
      y1 < y2 → y1 ≤ qy → qy ≤ y2 → min x1 x2 ≤ qx ∧ qx ≤ max x1 x2 := by
    intro x1 y1 x2 y2 hc hlt hlo hhi
    have hdy : 0 < y2 - y1 := (Rat.lt_iff_sub_pos y1 y2).mp hlt
    have hq1 : 0 ≤ qy - y1 := (Rat.le_iff_sub_nonneg y1 qy).mp hlo
    have h2q : 0 ≤ y2 - qy := (Rat.le_iff_sub_nonneg qy y2).mp hhi
    have he1 : (y2 - y1) * (qx - x1) = (x2 - x1) * (qy - y1) :=
      (oh_r_sub_eq_zero_imp hc).symm
    have he2 : (y2 - y1) * (x2 - qx) = (x2 - x1) * (y2 - qy) := oh_ring_xcol x1 y1 x2 y2 qx qy he1
    by_cases hx : x1 ≤ x2
    · simp only [min, max, ite_eq_left hx]
      have hdx : 0 ≤ x2 - x1 := (Rat.le_iff_sub_nonneg x1 x2).mp hx
      exact ⟨(Rat.le_iff_sub_nonneg x1 qx).mpr
               (oh_r_pos_mul_nonneg hdy (he1 ▸ Rat.mul_nonneg hdx hq1)),
             (Rat.le_iff_sub_nonneg qx x2).mpr
               (oh_r_pos_mul_nonneg hdy (he2 ▸ Rat.mul_nonneg hdx h2q))⟩
    · simp only [min, max, ite_eq_right hx]
      have hdx : 0 ≤ x1 - x2 := (Rat.le_iff_sub_nonneg x2 x1).mp (Rat.le_of_lt (Rat.not_le.mp hx))
      have he1' : (y2 - y1) * (x1 - qx) = (x1 - x2) * (qy - y1) := by
        rw [← Rat.neg_sub qx x1, Rat.mul_neg, he1, ← Rat.neg_mul, Rat.neg_sub]
      have he2' : (y2 - y1) * (qx - x2) = (x1 - x2) * (y2 - qy) := by
        rw [← Rat.neg_sub x2 qx, Rat.mul_neg, he2, ← Rat.neg_mul, Rat.neg_sub]
      exact ⟨(Rat.le_iff_sub_nonneg x2 qx).mpr
               (oh_r_pos_mul_nonneg hdy (he2' ▸ Rat.mul_nonneg hdx h2q)),
             (Rat.le_iff_sub_nonneg qx x1).mpr
               (oh_r_pos_mul_nonneg hdy (he1' ▸ Rat.mul_nonneg hdx hq1))⟩
  by_cases hay : ay ≤ by_
  · simp only [min, max, ite_eq_left hay] at hylo hyhi
    exact hup hcol (Rat.not_le.mp fun h => hyne (Rat.le_antisymm hay h)) hylo hyhi
  · simp only [min, max, ite_eq_right hay] at hylo hyhi
    have hres := hup (oh_r_cross_zero_flip hcol) (Rat.not_le.mp hay) hylo hyhi
    rwa [oh_r_min_comm, oh_r_max_comm] at hres

private theorem ptOnClosedSegQ_rev (q a b : PtQ) :
    ptOnClosedSegQ q b a = ptOnClosedSegQ q a b := by
  unfold ptOnClosedSegQ crossPtQ
  rw [oh_r_min_comm a.x b.x, oh_r_max_comm a.x b.x, oh_r_min_comm a.y b.y, oh_r_max_comm a.y b.y]
  have hc : ((a.x - b.x) * (q.y - b.y) - (a.y - b.y) * (q.x - b.x) = 0) ↔
      ((b.x - a.x) * (q.y - a.y) - (b.y - a.y) * (q.x - a.x) = 0) :=
    ⟨oh_r_cross_zero_flip, oh_r_cross_zero_flip⟩
  exact decide_eq_decide.mpr (by rw [hc])

private theorem mem_insertSortedDedup {α : Type} [DecidableEq α] (lt : α → α → Bool)
    (x y : α) (xs : List α) (h : y ∈ insertSortedDedup lt x xs) : y = x ∨ y ∈ xs := by
  induction xs with
  | nil =>
    change y ∈ [x] at h
    exact Or.inl (List.mem_singleton.mp h)
  | cons z zs ih =>
    change y ∈ (if x == z then z :: zs else if lt x z then x :: z :: zs
      else z :: insertSortedDedup lt x zs) at h
    by_cases h1 : (x == z) = true
    · rw [ite_eq_left h1] at h; exact Or.inr h
    · rw [ite_eq_right h1] at h
      by_cases h2 : lt x z = true
      · rw [ite_eq_left h2] at h
        exact (List.mem_cons.mp h).imp id id
      · rw [ite_eq_right h2] at h
        exact (List.mem_cons.mp h).elim (fun he => Or.inr (he ▸ List.mem_cons_self ..))
          (fun hm => (ih hm).elim Or.inl (fun hzs => Or.inr (List.mem_cons_of_mem _ hzs)))

private theorem mem_sortDedup_imp {α : Type} [DecidableEq α] (lt : α → α → Bool)
    (xs : List α) (y : α) (h : y ∈ sortDedup lt xs) : y ∈ xs := by
  have hgen : ∀ (l acc : List α),
      y ∈ l.foldl (fun a x => insertSortedDedup lt x a) acc → y ∈ l ∨ y ∈ acc := by
    intro l; induction l with
    | nil => exact fun _ hm => Or.inr hm
    | cons x rest ih =>
      intro acc hm; simp only [List.foldl_cons] at hm
      rcases ih _ hm with hr | hins
      · exact Or.inl (List.mem_cons_of_mem _ hr)
      · exact (mem_insertSortedDedup lt x y acc hins).elim
          (fun he => Or.inl (he ▸ List.mem_cons_self ..)) Or.inr
  exact (hgen xs [] h).elim id (fun hc => nomatch hc)

private theorem sortDedup_rat_lt_pairwise (ys : List Rat) :
    (sortDedup (fun a b => decide (a < b)) ys).Pairwise (· < ·) := by
  have hins : ∀ (x : Rat) (l : List Rat), l.Pairwise (· < ·) →
      (insertSortedDedup (fun a b => decide (a < b)) x l).Pairwise (· < ·) := by
    intro x l; induction l with
    | nil => intro _; exact List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
    | cons z zs ih =>
      intro hpw; rcases List.pairwise_cons.mp hpw with ⟨hz_all, hzs⟩
      change (if x == z then z :: zs else if decide (x < z) then x :: z :: zs
        else z :: insertSortedDedup (fun a b => decide (a < b)) x zs).Pairwise (· < ·)
      by_cases heq : (x == z) = true
      · rw [ite_eq_left heq]; exact hpw
      · rw [ite_eq_right heq]
        by_cases hlt : decide (x < z) = true
        · rw [ite_eq_left hlt]
          have hxz : x < z := of_decide_eq_true hlt
          exact List.Pairwise.cons (fun w hw => (List.mem_cons.mp hw).elim
            (· ▸ hxz) (fun h => rat_lt_trans hxz (hz_all w h))) hpw
        · rw [ite_eq_right hlt]
          have hzx : z < x := Rat.not_le.mp fun hle => heq (beq_iff_eq.mpr
            (Rat.le_antisymm hle (Rat.not_lt.mp fun h => hlt (decide_eq_true h))))
          exact List.Pairwise.cons (fun w hw => (mem_insertSortedDedup _ x w zs hw).elim
            (· ▸ hzx) (hz_all w)) (ih hzs)
  have hfold : ∀ (l acc : List Rat), acc.Pairwise (· < ·) →
      (l.foldl (fun a x => insertSortedDedup (fun u v => decide (u < v)) x a) acc).Pairwise
        (· < ·) := by
    intro l; induction l with
    | nil => exact fun _ h => h
    | cons x rest ih => exact fun acc h => by simp only [List.foldl_cons]; exact ih _ (hins x acc h)
  exact hfold ys [] List.Pairwise.nil

private theorem scanSlabsQ_lt_of_pairwise (ys : List Rat) (hpw : ys.Pairwise (· < ·))
    (yLo yHi : Rat) (h : (yLo, yHi) ∈ scanSlabsQ ys) : yLo < yHi := by
  induction ys with
  | nil => exact nomatch h
  | cons a rest ih =>
    cases rest with
    | nil => exact nomatch h
    | cons b tl =>
      change (yLo, yHi) ∈ (a, b) :: scanSlabsQ (b :: tl) at h
      rcases List.pairwise_cons.mp hpw with ⟨ha_all, hrest⟩
      rcases List.mem_cons.mp h with hpair | hm
      · injection hpair with h1 h2; subst h1; subst h2; exact ha_all yHi (List.mem_cons_self ..)
      · exact ih hrest hm

private theorem mem_slabSweepQ (fr : FillRule) (up dn : List DirectedEdgeQ)
    (yLo yHi yMid : Rat) (wPrev : Int) (xs : List Rat) (e : DirectedEdgeQ)
    (he : e ∈ slabSweepQ fr up dn yLo yHi yMid wPrev xs) :
    ∃ e0 ∈ up ++ dn,
      e = { a := ⟨xAtYQ e0.a e0.b yLo, yLo⟩, b := ⟨xAtYQ e0.a e0.b yHi, yHi⟩ } ∨
      e = { a := ⟨xAtYQ e0.a e0.b yHi, yHi⟩, b := ⟨xAtYQ e0.a e0.b yLo, yLo⟩ } := by
  induction xs generalizing wPrev with
  | nil => exact nomatch he
  | cons xm rest ih =>
    let dwUp : Int := (up.countP fun e => decide (xAtYQ e.a e.b yMid = xm))
    let dwDn : Int := (dn.countP fun e => decide (xAtYQ e.a e.b yMid = xm))
    let wCurr := wPrev + dwUp - dwDn
    let inL := fillPred fr wPrev
    let inR := fillPred fr wCurr
    change e ∈ (match (up ++ dn).find? (fun e => decide (xAtYQ e.a e.b yMid = xm)) with
      | none => []
      | some e0 =>
        let pLo : PtQ := ⟨xAtYQ e0.a e0.b yLo, yLo⟩
        let pHi : PtQ := ⟨xAtYQ e0.a e0.b yHi, yHi⟩
        if (!inL && inR) then [{ a := pLo, b := pHi }]
        else if (inL && !inR) then [{ a := pHi, b := pLo }]
        else []) ++ slabSweepQ fr up dn yLo yHi yMid wCurr rest at he
    rcases List.mem_append.mp he with hem | hrest
    · cases hfind : (up ++ dn).find? (fun e => decide (xAtYQ e.a e.b yMid = xm)) with
      | none => rw [hfind] at hem; exact nomatch hem
      | some e0 =>
        have he0 := List.mem_of_find?_eq_some hfind
        rw [hfind] at hem; dsimp only at hem
        by_cases hc1 : (!inL && inR) = true
        · rw [ite_eq_left hc1] at hem; exact ⟨e0, he0, Or.inl (List.mem_singleton.mp hem)⟩
        · rw [ite_eq_right hc1] at hem
          by_cases hc2 : (inL && !inR) = true
          · rw [ite_eq_left hc2] at hem; exact ⟨e0, he0, Or.inr (List.mem_singleton.mp hem)⟩
          · rw [ite_eq_right hc2] at hem; exact nomatch hem
    · exact ih wCurr hrest

private theorem ptOnClosedSegQ_subseg (a b q : PtQ) (yLo yHi : Rat)
    (hylt : yLo < yHi)
    (hspan : (a.y ≤ yLo ∧ yHi ≤ b.y) ∨ (b.y ≤ yLo ∧ yHi ≤ a.y))
    (hon : ptOnClosedSegQ q ⟨xAtYQ a b yLo, yLo⟩ ⟨xAtYQ a b yHi, yHi⟩ = true) :
    ptOnClosedSegQ q a b = true := by
  have hyne : a.y ≠ b.y := fun heq => hspan.elim
    (fun ⟨h1, h2⟩ => Rat.not_le.mpr hylt (Rat.le_trans h2 (heq ▸ h1)))
    (fun ⟨h1, h2⟩ => Rat.not_le.mpr hylt (Rat.le_trans h2 (heq.symm ▸ h1)))
  have hba_ne : b.y - a.y ≠ 0 := fun h => hyne (oh_r_sub_eq_zero_imp h).symm
  have hdy_ne : yHi - yLo ≠ 0 := rat_ne_zero_of_pos ((Rat.lt_iff_sub_pos yLo yHi).mp hylt)
  unfold ptOnClosedSegQ at hon ⊢; simp only [decide_eq_true_eq] at hon ⊢
  rcases hon with ⟨hcross, _, _, hylo, hyhi⟩
  have hylt_le := Rat.le_of_lt hylt
  simp only [min, max, ite_eq_left hylt_le] at hylo hyhi
  have hcross_ab : crossPtQ a b q = 0 := by
    unfold crossPtQ xAtYQ at hcross; dsimp only at hcross; unfold crossPtQ
    have hmul := oh_ring_subseg_cross a.x a.y b.x b.y q.x q.y yLo yHi
      ((yHi - a.y) * (b.x - a.x) / (b.y - a.y)) ((yLo - a.y) * (b.x - a.x) / (b.y - a.y))
      (oh_r_div_cancel hba_ne) (oh_r_div_cancel hba_ne)
    have h0 : (yHi - yLo) * ((b.x - a.x) * (q.y - a.y) - (b.y - a.y) * (q.x - a.x)) = 0 := by
      rw [← hmul, hcross, Rat.zero_mul]
    exact (Rat.mul_eq_zero.mp h0).elim (fun h => absurd h hdy_ne) id
  have hy_bounds : min a.y b.y ≤ q.y ∧ q.y ≤ max a.y b.y := by
    rcases hspan with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hab : a.y ≤ b.y := Rat.le_trans h1 (Rat.le_trans hylt_le h2)
      simp only [min, max, ite_eq_left hab]; exact ⟨Rat.le_trans h1 hylo, Rat.le_trans hyhi h2⟩
    · have hba : ¬ (a.y ≤ b.y) :=
        Rat.not_le.mpr (rat_lt_of_le_of_lt h1 (rat_lt_of_lt_of_le hylt h2))
      simp only [min, max, ite_eq_right hba]; exact ⟨Rat.le_trans h1 hylo, Rat.le_trans hyhi h2⟩
  have hx_bounds := x_between_of_collinear hcross_ab hyne hy_bounds.1 hy_bounds.2
  exact ⟨hcross_ab, hx_bounds.1, hx_bounds.2, hy_bounds.1, hy_bounds.2⟩

private theorem unionEdgesExactQ_off_edges (fr : FillRule) (es : List DirectedEdgeQ) (q : PtQ)
    (hoff : ∀ e ∈ es, ptOnClosedSegQ q e.a e.b = false) :
    ∀ e ∈ unionEdgesExactQ fr es, ptOnClosedSegQ q e.a e.b = false := by
  intro e he; unfold unionEdgesExactQ at he
  rcases List.mem_flatMap.mp (mem_sortDedup_imp edgeQLt _ e he) with ⟨⟨yLo, yHi⟩, hslab, hemit⟩
  have hylt := scanSlabsQ_lt_of_pairwise (scanYsQ es) (sortDedup_rat_lt_pairwise _) yLo yHi hslab
  unfold slabEmitQ at hemit
  rcases mem_slabSweepQ fr _ _ _ _ _ _ _ e hemit with ⟨e0, he0, hform⟩
  simp only [List.mem_append, List.mem_filter, decide_eq_true_eq] at he0
  cases h : ptOnClosedSegQ q e.a e.b
  · rfl
  · exfalso
    have hspan := he0.elim (Or.inl ∘ (·.2)) (Or.inr ∘ (·.2))
    have hon : ptOnClosedSegQ q e0.a e0.b = true := by
      rcases hform with rfl | rfl
      · exact ptOnClosedSegQ_subseg e0.a e0.b q yLo yHi hylt hspan h
      · rw [ptOnClosedSegQ_rev] at h
        exact ptOnClosedSegQ_subseg e0.a e0.b q yLo yHi hylt hspan h
    rw [hoff e0 (he0.elim (·.1) (·.1))] at hon; cases hon

private theorem unionEdgesExactQRev_off_edges (fr : FillRule) (rev : Bool)
    (es : List DirectedEdgeQ) (q : PtQ)
    (hoff : ∀ e ∈ es, ptOnClosedSegQ q e.a e.b = false) :
    ∀ e ∈ unionEdgesExactQRev fr rev es, ptOnClosedSegQ q e.a e.b = false := by
  unfold unionEdgesExactQRev; cases rev
  · exact unionEdgesExactQ_off_edges fr es q hoff
  · intro e he; rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
    unfold DirectedEdgeQ.rev; rw [ptOnClosedSegQ_rev]
    exact unionEdgesExactQ_off_edges fr es q hoff e0 he0

private theorem unionEdgesExactQRev_winding_eq (fr : FillRule) (rev : Bool)
    (es : List DirectedEdgeQ) (q : PtQ)
    (hoff : ∀ e ∈ es, ptOnClosedSegQ q e.a e.b = false) :
    totalWindingEdgesQ (unionEdgesExactQRev fr rev es) q =
      if fillPred fr (totalWindingEdgesQ es q) then (if rev then -1 else 1) else 0 := by
  unfold unionEdgesExactQRev; cases rev
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact unionEdgesExactQ_winding_eq fr es q hoff
  · simp only [↓reduceIte]
    rw [totalWindingEdgesQ_map_rev, unionEdgesExactQ_winding_eq fr es q hoff]
    by_cases h : fillPred fr (totalWindingEdgesQ es q) = true
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]; rfl

private def ohWindStep (q a b : PointQ) : Int :=
  if a.y ≤ q.y then (if b.y > q.y && cross2Q a b q > 0 then 1 else 0)
  else (if b.y ≤ q.y && cross2Q a b q < 0 then -1 else 0)

private theorem oh_rw_add_ew_eq (q a b : PointQ) (hnoff : ¬ pointOnSegQ q a b) :
    ohWindStep q a b + edgeWindQ a.toPtQ b.toPtQ q.toPtQ =
      (if b.y > q.y then (1 : Int) else 0) - (if a.y > q.y then 1 else 0) := by
  unfold ohWindStep edgeWindQ
  have hcr : crossPtQ a.toPtQ b.toPtQ q.toPtQ = cross2Q a b q := by
    unfold crossPtQ cross2Q PointQ.toPtQ; exact (oh_r_cross_alt ..).symm
  rw [hcr]
  have hcol_ne : (a.y ≤ q.y ∧ q.y < b.y) ∨ (b.y ≤ q.y ∧ q.y < a.y) → cross2Q a b q ≠ 0 := by
    intro hy hc; apply hnoff
    have hyne : a.y ≠ b.y := hy.elim
      (fun ⟨h1, h2⟩ h => Rat.not_le.mpr h2 (h ▸ h1))
      (fun ⟨h1, h2⟩ h => Rat.not_le.mpr h2 (h.symm ▸ h1))
    have hyb : min a.y b.y ≤ q.y ∧ q.y ≤ max a.y b.y := by
      rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [min, max, ite_eq_left (Rat.le_trans h1 (Rat.le_of_lt h2))]
        exact ⟨h1, Rat.le_of_lt h2⟩
      · simp only [min, max, ite_eq_right (Rat.not_le.mpr (rat_lt_of_le_of_lt h1 h2))]
        exact ⟨h1, Rat.le_of_lt h2⟩
    have hcol' : (b.x - a.x) * (q.y - a.y) - (b.y - a.y) * (q.x - a.x) = 0 := by
      unfold cross2Q at hc; rw [← oh_r_cross_alt]; exact hc
    have hxb := x_between_of_collinear hcol' hyne hyb.1 hyb.2
    exact ⟨hc, hxb.1, hxb.2, hyb.1, hyb.2⟩
  by_cases ha : a.y ≤ q.y <;> by_cases hb : b.y ≤ q.y
  · simp [PointQ.toPtQ, ha, Rat.not_lt.mpr ha, Rat.not_lt.mpr hb]
  · have hltb := Rat.not_le.mp hb; have hne := hcol_ne (Or.inl ⟨ha, hltb⟩)
    simp only [PointQ.toPtQ, ha, hltb, Rat.not_lt.mpr ha, decide_true, Bool.true_and,
      true_and, ↓reduceIte]
    by_cases hp : cross2Q a b q > 0
    · simp [hp, Rat.not_lt.mpr (Rat.le_of_lt hp)]
    · simp [hp, Rat.not_le.mp fun hle => hne (Rat.le_antisymm (Rat.not_lt.mp hp) hle)]
  · have hlta := Rat.not_le.mp ha; have hne := hcol_ne (Or.inr ⟨hb, hlta⟩)
    simp only [PointQ.toPtQ, ha, hb, hlta, Rat.not_lt.mpr hb, decide_true, Bool.true_and,
      true_and, ↓reduceIte]
    by_cases hn : cross2Q a b q < 0
    · simp [hn, Rat.not_lt.mpr (Rat.le_of_lt hn)]
    · simp [hn, Rat.not_le.mp fun hle => hne (Rat.le_antisymm hle (Rat.not_lt.mp hn))]
  · simp [PointQ.toPtQ, ha, hb, Rat.not_le.mp ha, Rat.not_le.mp hb]

private theorem oh_tel_fold (n : Nat) (f g stepF : Nat → Int)
    (hstep : ∀ i < n, f i + g i = stepF ((i + 1) % n) - stepF i) :
    ∀ k ≤ n, (List.range k).foldl (fun acc i => acc + f i) 0 +
      (List.range k).foldl (fun acc i => acc + g i) 0 = stepF (k % n) - stepF 0 := by
  intro k; induction k with
  | zero => intro _; simp [Nat.zero_mod n]
  | succ m ih =>
    intro hm
    rw [List.range_succ, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have hprev := ih (Nat.le_of_lt hm); rw [Nat.mod_eq_of_lt hm] at hprev
    have hre : ∀ a b c d : Int, (a + b) + (c + d) = (a + c) + (b + d) := fun a b c d => by
      rw [Int.add_assoc a b, Int.add_left_comm b c d, ← Int.add_assoc a c]
    rw [hre, hprev, hstep m hm]
    simp only [Int.sub_eq_add_neg]
    rw [Int.add_comm (stepF m + -stepF 0), Int.add_assoc (stepF ((m + 1) % n)),
      ← Int.add_assoc (-stepF m) (stepF m),
      show -stepF m + stepF m = 0 by rw [Int.add_comm, ← Int.sub_eq_add_neg, Int.sub_self],
      Int.zero_add]

/--
  Bridge theorem: on any closed rational polygon `p` and any off-edge point `q`,
  `Engine.totalWindingEdgesQ` on `offsetPathQToEdges p` agrees identically with Dan Sunday's
  `windingNumberQ q p`.
-/
theorem totalWindingEdgesQ_offsetPathQToEdges_eq (p : PathQ) (q : PointQ)
    (hq : ¬ OffsetLiesOnPathQ q p) :
    totalWindingEdgesQ (offsetPathQToEdges p) q.toPtQ = windingNumberQ q p := by
  unfold offsetPathQToEdges windingNumberQ
  by_cases hlt : p.size < 3
  · rw [ite_eq_left hlt, ite_eq_left hlt]; rfl
  · rw [ite_eq_right hlt, ite_eq_right hlt]
    have hge2 : ¬ (p.size < 2) := fun h2 => hlt (Nat.lt_trans h2 (by decide))
    unfold pathQToEdges; rw [ite_eq_right hge2, totalWindingEdgesQ_map_rev]
    let n := p.size
    let rwEdge (i : Nat) : Int := ohWindStep q p[i]! p[(i + 1) % n]!
    let ewEdge (i : Nat) : Int := edgeWindQ p[i]!.toPtQ p[(i + 1) % n]!.toPtQ q.toPtQ
    have hfold_ew :
        totalWindingEdgesQ
          ((List.range n).map fun i => { a := p[i]!.toPtQ, b := p[(i + 1) % n]!.toPtQ }) q.toPtQ =
        (List.range n).foldl (fun acc i => acc + ewEdge i) 0 := by
      unfold totalWindingEdgesQ; rw [List.foldl_map]
    have hfold_rw :
        (List.range n).foldl (fun wn i =>
          let a := p[i]!; let b := p[(i + 1) % n]!
          if a.y ≤ q.y then (if b.y > q.y && cross2Q a b q > 0 then wn + 1 else wn)
          else (if b.y ≤ q.y && cross2Q a b q < 0 then wn - 1 else wn)) 0 =
        (List.range n).foldl (fun acc i => acc + rwEdge i) 0 := by
      congr 1; funext wn i; dsimp only [rwEdge]; unfold ohWindStep
      by_cases ha : p[i]!.y ≤ q.y
      · rw [ite_eq_left ha, ite_eq_left ha]
        by_cases hc : (p[(i + 1) % n]!.y > q.y && cross2Q p[i]! p[(i + 1) % n]! q > 0) = true
        · rw [ite_eq_left hc, ite_eq_left hc]
        · rw [ite_eq_right hc, ite_eq_right hc, Int.add_zero]
      · rw [ite_eq_right ha, ite_eq_right ha]
        by_cases hc : (p[(i + 1) % n]!.y ≤ q.y && cross2Q p[i]! p[(i + 1) % n]! q < 0) = true
        · rw [ite_eq_left hc, ite_eq_left hc, Int.sub_eq_add_neg]
        · rw [ite_eq_right hc, ite_eq_right hc, Int.add_zero]
    rw [hfold_ew, hfold_rw]
    have hfin := oh_tel_fold n rwEdge ewEdge (fun k => if p[k]!.y > q.y then 1 else 0)
      (fun i hi => oh_rw_add_ew_eq q p[i]! p[(i + 1) % n]! fun hc => hq ⟨i, hi, hc⟩)
      n (Nat.le_refl n)
    rw [Nat.mod_self, Int.sub_self] at hfin
    have hneg := congrArg (fun z => z - (List.range n).foldl (fun acc i => acc + ewEdge i) 0) hfin
    rw [Int.zero_sub, Int.sub_eq_add_neg, Int.add_assoc,
      show (List.range n).foldl (fun acc i => acc + ewEdge i) 0 +
        -(List.range n).foldl (fun acc i => acc + ewEdge i) 0 = 0 by
        rw [← Int.sub_eq_add_neg, Int.sub_self], Int.add_zero] at hneg
    exact hneg.symm

/-- Every per-hole `cleanHoleQ` output contributes winding in `{-1, 0}` (`≤ 0`) off its edges. -/
theorem cleanHoleQ_winding_nonpos (rawHole : PathQ) (q : PtQ)
    (hq : ∀ e ∈ offsetPathQToEdges rawHole, ptOnClosedSegQ q e.a e.b = false) :
    totalWindingEdgesQ (cleanHoleQ rawHole) q ≤ 0 ∧
    (∀ e ∈ cleanHoleQ rawHole, ptOnClosedSegQ q e.a e.b = false) := by
  unfold cleanHoleQ
  by_cases hsz : rawHole.size ≥ 3
  · rw [ite_eq_left hsz]
    refine ⟨?_, unionEdgesExactQRev_off_edges .negative true _ q hq⟩
    rw [unionEdgesExactQRev_winding_eq .negative true _ q hq]
    by_cases h : fillPred .negative (totalWindingEdgesQ (offsetPathQToEdges rawHole) q) = true
    · rw [ite_eq_left h]; decide
    · rw [ite_eq_right h]; decide
  · rw [ite_eq_right hsz]
    exact ⟨by unfold totalWindingEdgesQ; exact Int.le_refl 0, fun _ hm => nomatch hm⟩

private theorem cleanedHoles_flatten_winding_nonpos
    (f : PathQ → PathQ) (holes : List PathQ) (q : PtQ)
    (hq : ∀ e ∈ (holes.map f).flatMap offsetPathQToEdges, ptOnClosedSegQ q e.a e.b = false) :
    totalWindingEdgesQ ((holes.map (fun h => cleanHoleQ (f h))).flatten) q ≤ 0 ∧
    (∀ e ∈ (holes.map (fun h => cleanHoleQ (f h))).flatten, ptOnClosedSegQ q e.a e.b = false) := by
  induction holes with
  | nil => exact ⟨by unfold totalWindingEdgesQ; exact Int.le_refl 0, fun _ hm => nomatch hm⟩
  | cons h rest ih =>
    simp only [List.map_cons, List.flatMap_cons, List.flatten_cons] at hq ⊢
    have h1 := cleanHoleQ_winding_nonpos (f h) q (fun e hm => hq e (List.mem_append_left _ hm))
    have h2 := ih (fun e hm => hq e (List.mem_append_right _ hm))
    rw [totalWindingEdgesQ_append_eq]
    exact ⟨oh_i_add_nonpos h1.1 h2.1,
      fun e hm => (List.mem_append.mp hm).elim (h1.2 e) (h2.2 e)⟩

/--
  **3a. Concrete Stage-2 Input Unconditional Hole Monotonicity**:
  Across ALL 4 `JoinType`s, ALL `deltaSpec` (including `delta > 0`, `delta < 0`, `|delta| < 1/2`,
  and `DeltaCallback`), and ARBITRARY `(outers, holes)` (ZERO `hCover`, ZERO `hOuter`, ZERO
  uninstantiated union hypotheses), adding `unionEdgesExactQ`-cleaned holes can ONLY decrease or
  preserve total Stage-2 winding at every `q : PtQ` off the Stage-1 raw offset edges.
-/
theorem offsetStage2InputsQ_monotonicity
    (oracle : OffsetGeomOracleQ)
    (jt : JoinType) (miterLimit arcTol : Rat) (nonNegativeInput isReversed : Bool)
    (deltaSpec : OffsetDeltaSpecQ) (outers holes : List PathQ) (q : PtQ)
    (hqOff : ∀ e ∈ offsetStage1RawEdgesQ oracle jt miterLimit arcTol nonNegativeInput isReversed
      deltaSpec outers holes, ptOnClosedSegQ q e.a e.b = false) :
    let sWith :=
      offsetStage2InputsQ oracle jt miterLimit arcTol nonNegativeInput isReversed
        deltaSpec outers holes
    let sOnly :=
      offsetStage2InputsQ oracle jt miterLimit arcTol nonNegativeInput isReversed
        deltaSpec outers []
    totalWindingEdgesQ sWith q ≤ totalWindingEdgesQ sOnly q ∧
    (fillPred .positive (totalWindingEdgesQ sWith q) = true →
     fillPred .positive (totalWindingEdgesQ sOnly q) = true) ∧
    (∀ e ∈ sWith, ptOnClosedSegQ q e.a e.b = false) := by
  unfold offsetStage1RawEdgesQ at hqOff; unfold offsetStage2InputsQ
  simp only [List.map_nil, List.flatten_nil, List.append_nil]
  have hch := cleanedHoles_flatten_winding_nonpos
    (offsetPolygonRawQ oracle jt miterLimit arcTol nonNegativeInput deltaSpec isReversed)
    holes q (fun e hm => hqOff e (List.mem_append_right _ hm))
  rw [totalWindingEdgesQ_append_eq]
  have hle := oh_i_add_le_left
    (a := totalWindingEdgesQ ((outers.map (offsetPolygonRawQ oracle jt miterLimit arcTol
      nonNegativeInput deltaSpec isReversed)).flatMap offsetPathQToEdges) q) hch.1
  refine ⟨hle, fun hpos => ?_, fun e hm => ?_⟩
  · unfold fillPred at hpos ⊢; simp only [decide_eq_true_eq] at hpos ⊢
    exact Int.lt_of_lt_of_le hpos hle
  · exact (List.mem_append.mp hm).elim (fun hL => hqOff e (List.mem_append_left _ hL)) (hch.2 e)

/--
  **3b. CONCRETE UNCONDITIONAL END-TO-END HOLE MONOTONICITY (Audit 3a.5, `8a2788e`)**:
  Models our fixed two-stage `ClipperOffset::Execute` (`8a2788e`: unconditional per-hole
  `FillRule::Negative` + `ReverseSolution=true` cleaning in BOTH `OffsetPolygon` AND the
  `|delta| < 0.5` insignificant-offset path), backed directly by `Ref.Engine`'s concrete,
  proved-exact `unionEdgesExactQ` scanbeam engine (**ZERO uninstantiated union hypotheses!**),
  across ALL 4 `JoinType`s, ALL `miterLimit`/`arcTol`/`nonNegativeInput`/`isReversed`/`reverseSol`,
  ALL `deltaSpec : OffsetDeltaSpecQ` (`delta > 0`, `delta < 0`, `|delta| < 1/2`, `DeltaCallback`),
  and ARBITRARY `outers` and `holes` (**ZERO `hCover` and ZERO `hOuter` hypotheses!**).
-/
theorem offsetClosedQ_unconditional_hole_monotonicity (oracle : OffsetGeomOracleQ)
    (jt : JoinType) (miterLimit arcTol : Rat) (nonNegativeInput isReversed reverseSol : Bool)
    (deltaSpec : OffsetDeltaSpecQ) (outers holes : List PathQ) (q : PtQ)
    (hqOff : ∀ e ∈ offsetStage1RawEdgesQ oracle jt miterLimit arcTol nonNegativeInput isReversed
      deltaSpec outers holes, ptOnClosedSegQ q e.a e.b = false) :
    let fillSign : FillRule := if reverseSol then .negative else .positive
    fillPred fillSign (totalWindingEdgesQ (offsetExecuteClosedQ oracle jt miterLimit arcTol
      nonNegativeInput isReversed reverseSol deltaSpec outers holes) q) = true →
    fillPred fillSign (totalWindingEdgesQ (offsetExecuteClosedQ oracle jt miterLimit arcTol
      nonNegativeInput isReversed reverseSol deltaSpec outers []) q) = true := by
  have hmono := offsetStage2InputsQ_monotonicity oracle jt miterLimit arcTol
    nonNegativeInput isReversed deltaSpec outers holes q hqOff
  have hqOnly : ∀ e ∈ offsetStage2InputsQ oracle jt miterLimit arcTol nonNegativeInput isReversed
      deltaSpec outers [], ptOnClosedSegQ q e.a e.b = false := by
    unfold offsetStage1RawEdgesQ at hqOff; unfold offsetStage2InputsQ
    simp only [List.map_nil, List.flatten_nil, List.append_nil]
    exact fun e hm => hqOff e (List.mem_append_left _ hm)
  unfold offsetExecuteClosedQ; dsimp only
  rw [unionEdgesExactQRev_winding_eq .positive reverseSol _ q hmono.2.2,
      unionEdgesExactQRev_winding_eq .positive reverseSol _ q hqOnly]
  intro hfill
  have hpos1 : fillPred .positive (totalWindingEdgesQ (offsetStage2InputsQ oracle jt miterLimit
      arcTol nonNegativeInput isReversed deltaSpec outers holes) q) = true := by
    cases h : fillPred .positive (totalWindingEdgesQ (offsetStage2InputsQ oracle jt miterLimit
      arcTol nonNegativeInput isReversed deltaSpec outers holes) q)
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hfill
      cases reverseSol <;> simp [fillPred] at hfill
    · rfl
  rw [hmono.2.1 hpos1]; cases reverseSol <;> decide

/-! ### 2c. Scalar Cleaned-Hole Winding Safety & Concrete Regression Witnesses -/

private theorem foldl_cleanHole_bounds (isReversed : Bool) (ws : List Int) (init : Int) :
    (!isReversed = true →
      ws.foldl (fun acc w => acc + cleanHoleWinding isReversed w) init ≤ init) ∧
    (isReversed = true →
      init ≤ ws.foldl (fun acc w => acc + cleanHoleWinding isReversed w) init) := by
  induction ws generalizing init with
  | nil => exact ⟨fun _ => Int.le_refl init, fun _ => Int.le_refl init⟩
  | cons w rest ih =>
    simp only [List.foldl_cons]
    have hstep := ih (init + cleanHoleWinding isReversed w)
    constructor
    · intro hnr; cases isReversed
      · have hcw : cleanHoleWinding false w ≤ 0 := by
          unfold cleanHoleWinding; simp only [Bool.not_false, ↓reduceIte]
          by_cases hw : w < 0
          · rw [ite_eq_left hw]; decide
          · rw [ite_eq_right hw]; decide
        exact Int.le_trans (hstep.1 rfl) (oh_i_add_le_left hcw)
      · cases hnr
    · intro hr; cases isReversed
      · cases hr
      · have hcw : 0 ≤ cleanHoleWinding true w := by
          unfold cleanHoleWinding; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases hw : w > 0
          · rw [ite_eq_left hw]; decide
          · rw [ite_eq_right hw]; decide
        exact Int.le_trans (oh_i_le_add_right hcw) (hstep.2 rfl)

/--
  Scalar hole-monotonicity theorem (ZERO `hCover`, ZERO `hOuter`): for ANY `isReversed`,
  ANY `wOuter : Int`, and ANY list of raw hole windings `wHoles`, adding cleaned holes NEVER
  turns an unfilled point into a filled point.
-/
theorem cleanHoleWinding_no_outer_leak (isReversed : Bool) (wOuter : Int) (wHoles : List Int)
    (hout : isFilledOffset isReversed wOuter = false) :
    isFilledOffset isReversed (wOuter + sumCleanedHoles isReversed wHoles) = false := by
  unfold sumCleanedHoles
  have hb := foldl_cleanHole_bounds isReversed wHoles 0
  unfold isFilledOffset at hout ⊢
  cases isReversed
  · simp only [Bool.not_false, ↓reduceIte, decide_eq_false_iff_not] at hout ⊢
    exact Int.not_lt.mpr (Int.le_trans (oh_i_add_le_left (hb.1 rfl)) (Int.not_lt.mp hout))
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not] at hout ⊢
    exact Int.not_lt.mpr (Int.le_trans (Int.not_lt.mp hout) (oh_i_le_add_right (hb.2 rfl)))

/-- Concrete witness for Issue #1110 (`DeltaCallback` / backtrack loop outside shrunk outer). -/
theorem issue1110_uncleaned_leaks_fixed_clean :
    let wOuter : Int := 0
    let wHoleBacktrack : Int := 1
    isFilledOffset false (wOuter + wHoleBacktrack) = true ∧
    isFilledOffset false (wOuter + sumCleanedHoles false [wHoleBacktrack]) = false := by
  decide

private theorem validSingleHole (outer hole : Path64)
    (ho : shoelace2 outer > 0) (hh : shoelace2 hole < 0) (hsz : hole.size ≥ 3)
    (hin : hole.toList.all (fun p => decide (pointInPolygon64 p outer = .isInside)) = true) :
    ValidSimplePolygonWithHoles outer [hole] := by
  refine ⟨ho, fun h hm => ?_⟩
  rw [List.mem_singleton.mp hm]
  exact ⟨hh, hsz, fun p hp => of_decide_eq_true (List.all_eq_true.mp hin p hp)⟩

/--
  **CX-9 Concrete Witness (`JoinType::Miter`, Constant `delta = +500`)**:
  Clean `[0, 1000]²` outer +
    strictly interior CW chevron hole `[(500,999),(518,950),(500,980),(482,950)]`:
  uncleaned `Miter` shoots a `+1` loop to `(500, 1952)` outside `[-500, 1500]²`, leaking at `(500,
    1700)`;
  `8a2788e` unconditional hole cleaning excludes it (`false`).
-/
theorem miterConstDelta_cx9_holeLeak_cleaned_safe :
    let outer : Path64 := #[⟨0, 0, 0⟩, ⟨1000, 0, 0⟩, ⟨1000, 1000, 0⟩, ⟨0, 1000, 0⟩]
    let hole : Path64 := #[⟨500, 999, 0⟩, ⟨518, 950, 0⟩, ⟨500, 980, 0⟩, ⟨482, 950, 0⟩]
    let outerMiter : Path64 := #[⟨-500, -500, 0⟩, ⟨1500, -500, 0⟩, ⟨1500, 1500, 0⟩, ⟨-500, 1500, 0⟩]
    let holeRawMiterTip : Path64 := #[⟨500, 1952, 0⟩, ⟨250, 1450, 0⟩, ⟨750, 1450, 0⟩]
    let pt : Point64 := ⟨500, 1700, 0⟩
    ValidSimplePolygonWithHoles outer [hole] ∧
    windingNumber64 pt outerMiter = 0 ∧ windingNumber64 pt holeRawMiterTip = 1 ∧
    isFilledOffset false (windingNumber64 pt outerMiter + windingNumber64 pt holeRawMiterTip) =
      true ∧
    isFilledOffset false
      (windingNumber64 pt outerMiter +
        sumCleanedHoles false [windingNumber64 pt holeRawMiterTip]) = false :=
  ⟨validSingleHole _ _ (by decide) (by decide) (by decide) (by decide),
   by decide, by decide, by decide, by decide⟩

/--
  **CX-10 Concrete Witness (`JoinType::Square`, Constant `delta = +500`)**:
  Clean convex triangle +
    interior 5-pt CW hole: acute reflex corner shoots `DoSquare` cap to `(507, 775)`
  (radius `≈ √2 * 500`, above `outerSquare`'s `y =
    595`), leaking at `(450, 680)`; `8a2788e` excludes it.
-/
theorem squareConstDelta_cx10_holeLeak_cleaned_safe :
    let outer : Path64 := #[⟨0, 0, 0⟩, ⟨2000, 0, 0⟩, ⟨500, 94, 0⟩]
    let hole : Path64 := #[⟨509, 66, 0⟩, ⟨490, 85, 0⟩, ⟨499, 74, 0⟩, ⟨483, 83, 0⟩, ⟨497, 87, 0⟩]
    let outerSquare : Path64 :=
      #[⟨2515, 469, 0⟩, ⟨500, 595, 0⟩, ⟨438, 591, 0⟩, ⟨-540, 407, 0⟩, ⟨-456, -500, 0⟩, ⟨2485,
        -500, 0⟩]
    let holeRawSquareLobe : Path64 := #[⟨507, 775, 0⟩, ⟨100, 600, 0⟩, ⟨550, 600, 0⟩]
    let pt : Point64 := ⟨450, 680, 0⟩
    ValidSimplePolygonWithHoles outer [hole] ∧
    windingNumber64 pt outerSquare = 0 ∧ windingNumber64 pt holeRawSquareLobe = 1 ∧
    isFilledOffset false (windingNumber64 pt outerSquare + windingNumber64 pt holeRawSquareLobe) =
      true ∧
    isFilledOffset false
      (windingNumber64 pt outerSquare +
        sumCleanedHoles false [windingNumber64 pt holeRawSquareLobe]) = false :=
  ⟨validSingleHole _ _ (by decide) (by decide) (by decide) (by decide),
   by decide, by decide, by decide, by decide⟩

/-- Constant-delta `JoinType::Bevel` hole-leak witness eliminated by `8a2788e`. -/
theorem bevelConstDelta_holeLoop_leaks_and_cleaned_safe :
    let outer : Path64 := #[⟨0, 0, 0⟩, ⟨100, 0, 0⟩, ⟨100, 100, 0⟩, ⟨0, 100, 0⟩]
    let hole : Path64 := #[⟨90, 99, 0⟩, ⟨98, 99, 0⟩, ⟨98, 93, 0⟩]
    let outerBevel : Path64 :=
      #[⟨0, -50, 0⟩, ⟨100, -50, 0⟩, ⟨150, 0, 0⟩, ⟨150, 100, 0⟩,
        ⟨100, 150, 0⟩, ⟨0, 150, 0⟩, ⟨-50, 100, 0⟩, ⟨-50, 0, 0⟩]
    let holeRawOffset : Path64 :=
      #[⟨120, 139, 0⟩, ⟨90, 99, 0⟩, ⟨90, 49, 0⟩, ⟨98, 49, 0⟩, ⟨98, 99, 0⟩,
        ⟨48, 99, 0⟩, ⟨48, 93, 0⟩, ⟨98, 93, 0⟩, ⟨128, 133, 0⟩]
    let pt : Point64 := ⟨122, 134, 0⟩
    ValidSimplePolygonWithHoles outer [hole] ∧
    windingNumber64 pt outerBevel = 0 ∧ windingNumber64 pt holeRawOffset = 1 ∧
    isFilledOffset false (windingNumber64 pt outerBevel + windingNumber64 pt holeRawOffset) = true ∧
    isFilledOffset false
      (windingNumber64 pt outerBevel + sumCleanedHoles false [windingNumber64 pt holeRawOffset]) =
        false :=
  ⟨validSingleHole _ _ (by decide) (by decide) (by decide) (by decide),
   by decide, by decide, by decide, by decide⟩

/-- Constant-delta inscribed `JoinType::Round` hole-leak witness eliminated by `8a2788e`. -/
theorem roundConstDelta_holeLoop_leaks_and_cleaned_safe :
    let outer : Path64 := #[⟨0, 0, 0⟩, ⟨1000, 0, 0⟩, ⟨1000, 1000, 0⟩, ⟨0, 1000, 0⟩]
    let hole : Path64 := #[⟨995, 999, 0⟩, ⟨999, 999, 0⟩, ⟨999, 996, 0⟩]
    let outerRound : Path64 :=
      #[⟨0, -500, 0⟩, ⟨1000, -500, 0⟩, ⟨1354, -354, 0⟩, ⟨1500, 0, 0⟩,
        ⟨1500, 1000, 0⟩, ⟨1354, 1354, 0⟩, ⟨1000, 1500, 0⟩, ⟨0, 1500, 0⟩,
        ⟨-354, 1354, 0⟩, ⟨-500, 1000, 0⟩, ⟨-500, 0, 0⟩, ⟨-354, -354, 0⟩]
    let holeRawOffset : Path64 :=
      #[⟨1295, 1399, 0⟩, ⟨995, 999, 0⟩, ⟨995, 499, 0⟩, ⟨999, 499, 0⟩, ⟨999, 999, 0⟩,
        ⟨499, 999, 0⟩, ⟨499, 996, 0⟩, ⟨999, 996, 0⟩, ⟨1299, 1396, 0⟩]
    let pt : Point64 := ⟨1297, 1397, 0⟩
    ValidSimplePolygonWithHoles outer [hole] ∧
    windingNumber64 pt outerRound = 0 ∧ windingNumber64 pt holeRawOffset = 1 ∧
    isFilledOffset false (windingNumber64 pt outerRound + windingNumber64 pt holeRawOffset) = true ∧
    isFilledOffset false
      (windingNumber64 pt outerRound + sumCleanedHoles false [windingNumber64 pt holeRawOffset]) =
        false :=
  ⟨validSingleHole _ _ (by decide) (by decide) (by decide) (by decide),
   by decide, by decide, by decide, by decide⟩

/--
  **CX-10 Concrete Witness (`|delta| < 0.5`, Figure-8 Hole With Net Negative Area)**:
  At `delta = 0`, `fig8Hole` has negative net shoelace area (`-3200`) so it is classified as a
  hole, yet its protruding right lobe `[90, 130] × [20, 30]` has `+1` winding at `(110, 25)`
  outside `outer = [0, 100]²`. Cleaning holes unconditionally in the `|delta| < 0.5` path
  (`8a2788e`, `clipper.offset.cpp:1353-1366`) eliminates the `+1` leak!
-/
theorem zeroDelta_cx10_fig8Hole_cleaned_safe :
    let outer : Path64 := #[⟨0, 0, 0⟩, ⟨100, 0, 0⟩, ⟨100, 100, 0⟩, ⟨0, 100, 0⟩]
    let fig8Hole : Path64 :=
      #[⟨20, 20, 0⟩, ⟨20, 80, 0⟩, ⟨80, 80, 0⟩, ⟨80, 20, 0⟩,
        ⟨90, 20, 0⟩, ⟨130, 20, 0⟩, ⟨130, 30, 0⟩, ⟨90, 30, 0⟩]
    let pt : Point64 := ⟨110, 25, 0⟩
    shoelace2 outer > 0 ∧
    shoelace2 fig8Hole < 0 ∧
    windingNumber64 pt outer = 0 ∧
    windingNumber64 pt fig8Hole = 1 ∧
    isFilledOffset false (windingNumber64 pt outer + windingNumber64 pt fig8Hole) = true ∧
    isFilledOffset false
      (windingNumber64 pt outer + sumCleanedHoles false [windingNumber64 pt fig8Hole]) = false := by
  decide

/-! ## 3. Track B — Fixed-Width `Int64` Unconditional Discrete Hole Monotonicity (Audit 3b.4) -/

theorem offsetTotalWinding64Q_append (q : PointQ) (xs ys : Array Path64) :
    offsetTotalWinding64Q q (xs ++ ys) =
      offsetTotalWinding64Q q xs + offsetTotalWinding64Q q ys := by
  unfold offsetTotalWinding64Q
  rw [Array.toList_append, List.map_append, offsetTotalWindingQ_append]

private theorem offsetLiesOnAnyEdge64Q_append (q : PointQ) (xs ys : Array Path64) :
    OffsetLiesOnAnyEdge64Q q (xs ++ ys) ↔
      OffsetLiesOnAnyEdge64Q q xs ∨ OffsetLiesOnAnyEdge64Q q ys := by
  unfold OffsetLiesOnAnyEdge64Q
  rw [Array.toList_append, List.map_append, offsetLiesOnAnyEdgeQ_append]

private def isCWBox64 (p : Path64) : Bool :=
  match p.toList with
  | [p0, p1, p2, p3] =>
    decide (p0.x < p2.x ∧ p0.y < p2.y ∧
      p1.x = p0.x ∧ p1.y = p2.y ∧
      p3.x = p2.x ∧ p3.y = p0.y)
  | _ => false

private def cwBoxCleaner64 (raw : Array Path64) : Array Path64 :=
  raw.filter isCWBox64

private theorem oh_wind4_eq (q p0 p1 p2 p3 : PointQ) :
    windingNumberQ q #[p0, p1, p2, p3] =
      ohWindStep q p0 p1 + ohWindStep q p1 p2 + ohWindStep q p2 p3 + ohWindStep q p3 p0 := by
  unfold windingNumberQ
  have hstep : ∀ (wn : Int) (a b : PointQ),
      (if a.y ≤ q.y then (if b.y > q.y && cross2Q a b q > 0 then wn + 1 else wn)
       else (if b.y ≤ q.y && cross2Q a b q < 0 then wn - 1 else wn)) = wn + ohWindStep q a b := by
    intro wn a b; unfold ohWindStep
    by_cases ha : a.y ≤ q.y
    · rw [ite_eq_left ha, ite_eq_left ha]
      by_cases hc : (b.y > q.y && cross2Q a b q > 0) = true
      · rw [ite_eq_left hc, ite_eq_left hc]
      · rw [ite_eq_right hc, ite_eq_right hc, Int.add_zero]
    · rw [ite_eq_right ha, ite_eq_right ha]
      by_cases hc : (b.y ≤ q.y && cross2Q a b q < 0) = true
      · rw [ite_eq_left hc, ite_eq_left hc, Int.sub_eq_add_neg]
      · rw [ite_eq_right hc, ite_eq_right hc, Int.add_zero]
  change (List.foldl (fun wn i =>
      let a := #[p0, p1, p2, p3][i]!
      let b := #[p0, p1, p2, p3][(i + 1) % 4]!
      if a.y ≤ q.y then (if b.y > q.y && cross2Q a b q > 0 then wn + 1 else wn)
      else (if b.y ≤ q.y && cross2Q a b q < 0 then wn - 1 else wn)) 0 [0, 1, 2, 3]) = _
  simp only [List.foldl_cons, List.foldl_nil]
  rw [hstep, hstep, hstep, hstep, Int.zero_add]; rfl

private theorem oh_windStep_horz (q a b : PointQ) (hy : a.y = b.y) : ohWindStep q a b = 0 := by
  unfold ohWindStep; rw [hy]
  by_cases h : b.y ≤ q.y
  · rw [ite_eq_left h, ite_eq_right (by simp [Rat.not_lt.mpr h])]
  · rw [ite_eq_right h, ite_eq_right (by simp [h])]

private theorem oh_cross_vert_up (x y0 y1 qx qy : Rat) (z0 z1 qz : Int) :
    cross2Q ⟨x, y0, z0⟩ ⟨x, y1, z1⟩ ⟨qx, qy, qz⟩ = (y1 - y0) * (x - qx) := by
  unfold cross2Q; dsimp only
  rw [Rat.sub_self, Rat.zero_mul, oh_r_zero_sub, ← Rat.mul_neg, Rat.neg_sub]

private theorem oh_cross_vert_dn (x y0 y1 qx qy : Rat) (z0 z1 qz : Int) :
    cross2Q ⟨x, y1, z0⟩ ⟨x, y0, z1⟩ ⟨qx, qy, qz⟩ = -((y1 - y0) * (x - qx)) := by
  unfold cross2Q; dsimp only
  rw [Rat.sub_self, Rat.zero_mul, oh_r_zero_sub, ← Rat.neg_sub y1 y0, Rat.neg_mul, Rat.neg_neg,
    ← Rat.neg_sub x qx, Rat.mul_neg]

private theorem oh_cwBoxQ_winding_nonpos (x0 x1 y0 y1 : Rat) (z0 z1 z2 z3 : Int)
    (hx : x0 < x1) (hy : y0 < y1) (q : PointQ) :
    windingNumberQ q #[⟨x0, y0, z0⟩, ⟨x0, y1, z1⟩, ⟨x1, y1, z2⟩, ⟨x1, y0, z3⟩] ≤ 0 := by
  have hdy : 0 < y1 - y0 := (Rat.lt_iff_sub_pos y0 y1).mp hy
  rw [oh_wind4_eq, oh_windStep_horz q ⟨x0, y1, z1⟩ ⟨x1, y1, z2⟩ rfl,
    oh_windStep_horz q ⟨x1, y0, z3⟩ ⟨x0, y0, z0⟩ rfl, Int.add_zero, Int.add_zero]
  cases q with | mk qx qy qz =>
    unfold ohWindStep; dsimp only
    rw [oh_cross_vert_up, oh_cross_vert_dn]
    by_cases hy0 : y0 ≤ qy <;> by_cases hy1' : y1 ≤ qy
    · simp [hy0, hy1', Rat.not_lt.mpr hy1', Rat.not_lt.mpr hy0]
    · simp only [hy0, hy1', Rat.not_le.mp hy1', decide_true, Bool.true_and, ↓reduceIte]
      by_cases h0 : (y1 - y0) * (x0 - qx) > 0
      · have hqx0 : qx < x0 := (Rat.lt_iff_sub_pos qx x0).mpr (by
          have h1 := oh_r_div_pos h0 hdy
          rwa [oh_r_mul_div_cancel_l (rat_ne_zero_of_pos hdy)] at h1)
        have hneg1 : -((y1 - y0) * (x1 - qx)) < 0 := oh_r_neg_neg_iff.mpr
          (Rat.mul_pos hdy ((Rat.lt_iff_sub_pos qx x1).mp (rat_lt_trans hqx0 hx)))
        simp [h0, hneg1]
      · rw [ite_eq_right (by simp [h0]), Int.zero_add]
        by_cases h1 : -((y1 - y0) * (x1 - qx)) < 0
        · rw [ite_eq_left (by simp [h1])]; decide
        · rw [ite_eq_right (by simp [h1])]; decide
    · exact absurd (Rat.le_trans (Rat.le_of_lt hy) hy1') hy0
    · simp [hy0, hy1']

private theorem oh_path64_4 (a b c d : Point64) :
    path64ToPathQ #[a, b, c, d] = #[a.toPointQ, b.toPointQ, c.toPointQ, d.toPointQ] := by
  unfold path64ToPathQ; simp

private theorem cwBox64_winding_nonpos (p : Path64) (h : isCWBox64 p = true) (q : PointQ) :
    windingNumberQ q (path64ToPathQ p) ≤ 0 := by
  cases p with | mk l =>
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩
  · cases h
  · cases h
  · cases h
  · cases h
  · change decide (a.x < c.x ∧ a.y < c.y ∧ b.x = a.x ∧ b.y = c.y ∧
      d.x = c.x ∧ d.y = a.y) = true at h
    rcases of_decide_eq_true h with ⟨hxlt, hylt, hx1, hy1, hx3, hy3⟩
    have hp : path64ToPathQ #[a, b, c, d] =
        #[⟨(a.x : Rat), (a.y : Rat), a.z⟩, ⟨(a.x : Rat), (c.y : Rat), b.z⟩,
          ⟨(c.x : Rat), (c.y : Rat), c.z⟩, ⟨(c.x : Rat), (a.y : Rat), d.z⟩] := by
      rw [oh_path64_4]; unfold Point64.toPointQ; rw [hx1, hy1, hx3, hy3]
    change windingNumberQ q (path64ToPathQ #[a, b, c, d]) ≤ 0
    rw [hp]
    exact oh_cwBoxQ_winding_nonpos _ _ _ _ _ _ _ _
      (Rat.intCast_lt_intCast.mpr hxlt) (Rat.intCast_lt_intCast.mpr hylt) q
  · cases h

private theorem cwBoxCleaner64_valid : IsDiscreteHoleCleaner64 cwBoxCleaner64 := by
  constructor; intro raw q _
  unfold cwBoxCleaner64 offsetTotalWinding64Q offsetTotalWindingQ
  have hgen : ∀ (ps : List Path64), (∀ p ∈ ps, isCWBox64 p = true) →
      (ps.map path64ToPathQ).foldl (fun acc p => acc + windingNumberQ q p) 0 ≤ 0 := by
    intro ps; induction ps with
    | nil => intro _; exact Int.le_refl 0
    | cons p rest ih =>
      intro hall; simp only [List.map_cons, List.foldl_cons, Int.zero_add]
      rw [oh_i_foldl_add_shift]
      exact oh_i_add_nonpos (cwBox64_winding_nonpos p (hall p (List.mem_cons_self ..)) q)
        (ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)))
  exact hgen _ (fun p hp => (Array.mem_filter.mp (Array.mem_def.mpr hp)).2)

/-- Constructive non-vacuous inhabitation of `IsDiscreteHoleCleaner64` in pure `Init`. -/
theorem isDiscreteHoleCleaner64_nonempty : ∃ c, IsDiscreteHoleCleaner64 c :=
  ⟨cwBoxCleaner64, cwBoxCleaner64_valid⟩

private theorem oh_lt4 (i : Nat) (hi : i < 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  cases i with | zero => exact Or.inl rfl | succ i1 =>
  cases i1 with | zero => exact Or.inr (Or.inl rfl) | succ i2 =>
  cases i2 with | zero => exact Or.inr (Or.inr (Or.inl rfl)) | succ i3 =>
  cases i3 with | zero => exact Or.inr (Or.inr (Or.inr rfl)) | succ i4 =>
    exact absurd hi (Nat.not_lt.mpr (Nat.le_add_left 4 i4))

/--
  Non-trivial inhabitation of `IsDiscreteHoleCleaner64`: the CW-box cleaner witness preserves
  real CW integer holes and attains strict negative winding `-1` on `[0, 10]²` at `(5, 5)`.
-/
theorem isDiscreteHoleCleaner64_nontrivial :
    ∃ c, IsDiscreteHoleCleaner64 c ∧
      ∃ raw q, ¬ OffsetLiesOnAnyEdge64Q q (c raw) ∧ offsetTotalWinding64Q q (c raw) = -1 := by
  let box : Path64 := #[⟨0, 0, 0⟩, ⟨0, 10, 0⟩, ⟨10, 10, 0⟩, ⟨10, 0, 0⟩]
  let boxQ : PathQ := #[⟨0, 0, 0⟩, ⟨0, 10, 0⟩, ⟨10, 10, 0⟩, ⟨10, 0, 0⟩]
  have hclean : cwBoxCleaner64 #[box] = #[box] := by decide
  have hboxQ : path64ToPathQ box = boxQ := oh_path64_4 _ _ _ _
  refine ⟨cwBoxCleaner64, cwBoxCleaner64_valid, #[box], ⟨5, 5, 0⟩, ?_, ?_⟩
  · rw [hclean]; rintro ⟨p, hp, i, hi, hon⟩
    change p ∈ [path64ToPathQ box] at hp
    rw [List.mem_singleton.mp hp, hboxQ] at hi hon
    rcases oh_lt4 i hi with rfl | rfl | rfl | rfl
    · exact absurd hon.2.2.1 (by decide)
    · exact absurd hon.2.2.2.1 (by decide)
    · exact absurd hon.2.1 (by decide)
    · exact absurd hon.2.2.2.2 (by decide)
  · rw [hclean]
    change 0 + windingNumberQ ⟨5, 5, 0⟩ (path64ToPathQ box) = -1
    rw [Int.zero_add, hboxQ, oh_wind4_eq, oh_windStep_horz ⟨5, 5, 0⟩ ⟨0, 10, 0⟩ ⟨10, 10, 0⟩ rfl,
      oh_windStep_horz ⟨5, 5, 0⟩ ⟨10, 0, 0⟩ ⟨0, 0, 0⟩ rfl, Int.add_zero, Int.add_zero]
    unfold ohWindStep; dsimp only
    rw [oh_cross_vert_up, oh_cross_vert_dn, oh_r_sub_zero, oh_r_zero_sub,
      show (10 : Rat) - 5 = 5 from (Rat.intCast_sub 10 5).symm,
      show (10 : Rat) * (-5) = -50 from by
        rw [Rat.mul_neg]; exact congrArg (-·) (Rat.intCast_mul 10 5).symm,
      show (10 : Rat) * 5 = 50 from (Rat.intCast_mul 10 5).symm]
    decide

/-- Every discrete cleaned integer hole contributes winding `≤ 0` off its edges. -/
theorem cleanHole64_winding_nonpos (cleanOp : Array Path64 → Array Path64)
    (hc : IsDiscreteHoleCleaner64 cleanOp) (rawHole : Path64) (q : PointQ)
    (hq : ¬ OffsetLiesOnAnyEdge64Q q (cleanHole64 cleanOp rawHole)) :
    offsetTotalWinding64Q q (cleanHole64 cleanOp rawHole) ≤ 0 := by
  unfold cleanHole64 at hq ⊢; by_cases hsz : rawHole.size ≥ 3
  · rw [ite_eq_left hsz] at hq ⊢; exact hc.winding_nonpos #[rawHole] q hq
  · rw [ite_eq_right hsz]; unfold offsetTotalWinding64Q offsetTotalWindingQ; exact Int.le_refl 0

private theorem foldl_cleanHole64_nonpos (cleanOp : Array Path64 → Array Path64)
    (hc : IsDiscreteHoleCleaner64 cleanOp) (f : Path64 → Path64)
    (hs : List Path64) (acc : Array Path64) (q : PointQ)
    (hq : ¬ OffsetLiesOnAnyEdge64Q q (hs.foldl (fun a h => a ++ cleanHole64 cleanOp (f h)) acc)) :
    offsetTotalWinding64Q q (hs.foldl (fun a h => a ++ cleanHole64 cleanOp (f h)) acc) ≤
      offsetTotalWinding64Q q acc := by
  induction hs generalizing acc with
  | nil => exact Int.le_refl _
  | cons h rest ih =>
    simp only [List.foldl_cons] at hq ⊢
    have hrec := ih (acc ++ cleanHole64 cleanOp (f h)) hq
    have hsub : ∀ (ls : List Path64) (a : Array Path64), OffsetLiesOnAnyEdge64Q q a →
        OffsetLiesOnAnyEdge64Q q (ls.foldl (fun x y => x ++ cleanHole64 cleanOp (f y)) a) := by
      intro ls; induction ls with
      | nil => exact fun _ ha => ha
      | cons x tl ihl =>
        intro a ha; simp only [List.foldl_cons]
        exact ihl _ ((offsetLiesOnAnyEdge64Q_append q _ _).mpr (Or.inl ha))
    have hq_h : ¬ OffsetLiesOnAnyEdge64Q q (cleanHole64 cleanOp (f h)) := fun hc' =>
      hq (hsub rest _ ((offsetLiesOnAnyEdge64Q_append q _ _).mpr (Or.inr hc')))
    have hch := cleanHole64_winding_nonpos cleanOp hc (f h) q hq_h
    rw [offsetTotalWinding64Q_append] at hrec
    exact Int.le_trans hrec (oh_i_add_le_left hch)

/-- `saturatePath64` guarantees every vertex lies in `[-MAX_COORD, MAX_COORD]`. -/
theorem saturatePath64_valid (p : Path64) : ∀ pt ∈ (saturatePath64 p).toList, ValidPoint pt := by
  have hsat : ∀ v : Int, ValidCoord (saturateCoord64 v) := fun v => by
    unfold ValidCoord saturateCoord64
    have hle : MIN_COORD ≤ MAX_COORD := by decide
    change MIN_COORD ≤ min MAX_COORD (max MIN_COORD v) ∧
      min MAX_COORD (max MIN_COORD v) ≤ MAX_COORD
    simp only [min, max]
    by_cases h1 : MIN_COORD ≤ v
    · rw [ite_eq_left h1]
      by_cases h2 : MAX_COORD ≤ v
      · rw [ite_eq_left h2]; exact ⟨hle, Int.le_refl _⟩
      · rw [ite_eq_right h2]; exact ⟨h1, Int.le_of_lt (Int.not_le.mp h2)⟩
    · rw [ite_eq_right h1]
      by_cases h2 : MAX_COORD ≤ MIN_COORD
      · rw [ite_eq_left h2]; exact ⟨hle, Int.le_refl _⟩
      · rw [ite_eq_right h2]; exact ⟨Int.le_refl _, hle⟩
  intro pt hmem; unfold saturatePath64 at hmem; rw [Array.toList_map, List.mem_map] at hmem
  rcases hmem with ⟨src, _, rfl⟩
  exact ⟨hsat src.x, hsat src.y⟩

private theorem offEdges64Q_to_edges_list (ls : List Path64) (q : PointQ)
    (hoff : ¬ OffsetLiesOnAnyEdgeQ q (ls.map path64ToPathQ)) :
    (∀ e ∈ ls.flatMap (fun p => offsetPathQToEdges (path64ToPathQ p)),
      ptOnClosedSegQ q.toPtQ e.a e.b = false) ∧
    totalWindingEdgesQ (ls.flatMap (fun p => offsetPathQToEdges (path64ToPathQ p))) q.toPtQ =
      offsetTotalWindingQ q (ls.map path64ToPathQ) := by
  unfold OffsetLiesOnAnyEdgeQ at hoff; unfold offsetTotalWindingQ
  induction ls with
  | nil => exact ⟨(fun _ hm => nomatch hm), rfl⟩
  | cons p rest ih =>
    have hnp : ¬ OffsetLiesOnPathQ q (path64ToPathQ p) :=
      fun hc => hoff ⟨path64ToPathQ p, List.mem_cons_self .., hc⟩
    have hrec := ih (fun ⟨p0, hm, hc⟩ => hoff ⟨p0, List.mem_cons_of_mem _ hm, hc⟩)
    simp only [List.flatMap_cons, List.map_cons, List.foldl_cons, Int.zero_add]
    rw [totalWindingEdgesQ_append_eq, oh_i_foldl_add_shift,
        totalWindingEdgesQ_offsetPathQToEdges_eq (path64ToPathQ p) q hnp, hrec.2]
    refine ⟨fun e hm => (List.mem_append.mp hm).elim (fun hL => ?_) (hrec.1 e), rfl⟩
    unfold offsetPathQToEdges at hL
    by_cases hlt3 : (path64ToPathQ p).size < 3
    · rw [ite_eq_left hlt3] at hL; cases hL
    · rw [ite_eq_right hlt3] at hL; unfold pathQToEdges at hL
      have hge2 : ¬ ((path64ToPathQ p).size < 2) := fun h2 => hlt3 (Nat.lt_trans h2 (by decide))
      rw [ite_eq_right hge2] at hL; simp only [List.mem_map] at hL
      rcases hL with ⟨e0, ⟨i, hi, rfl⟩, rfl⟩
      unfold DirectedEdgeQ.rev; rw [ptOnClosedSegQ_rev]
      cases h : ptOnClosedSegQ q.toPtQ (path64ToPathQ p)[i]!.toPtQ
          (path64ToPathQ p)[(i + 1) % (path64ToPathQ p).size]!.toPtQ
      · rfl
      · exfalso; apply hnp; refine ⟨i, List.mem_range.mp hi, ?_⟩
        unfold ptOnClosedSegQ crossPtQ PointQ.toPtQ at h; simp only [decide_eq_true_eq] at h
        unfold pointOnSegQ cross2Q
        exact ⟨(oh_r_cross_alt ..).trans h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/--
  **4a. Track B Stage-2 Input Unconditional Winding Monotonicity**:
  Under any constructively realizable `IsDiscreteHoleCleaner64 cleanOp`, across ALL 4 `JoinType`s,
  ALL `ClipperOffsetConfig64` settings, ALL `deltaSpec : OffsetDeltaSpec64` (including
  `|delta| < 0.5` and `DeltaCallback`), and ARBITRARY `(outers, holes)`:
  Stage-2 input winding with holes is unconditionally `≤` outer-only winding at every off-edge
  `q : PointQ`, so `isFilledOffset false` and `fillPred .positive` are unconditionally monotone.
-/
theorem clipperOffset64_stage2_input_winding_monotone (oracle : OffsetGeomOracleQ)
    (cleanOp : Array Path64 → Array Path64) (hc : IsDiscreteHoleCleaner64 cleanOp)
    (cfg : ClipperOffsetConfig64) (deltaSpec : OffsetDeltaSpec64)
    (outers holes : Array Path64) (q : PointQ)
    (hqIn : ¬ OffsetLiesOnAnyEdge64Q q
      (clipperOffsetStage1AndCleanHoles64 oracle cleanOp cfg deltaSpec outers holes)) :
    let sWith := clipperOffsetStage1AndCleanHoles64 oracle cleanOp cfg deltaSpec outers holes
    let sOnly := clipperOffsetStage1AndCleanHoles64 oracle cleanOp cfg deltaSpec outers #[]
    offsetTotalWinding64Q q sWith ≤ offsetTotalWinding64Q q sOnly ∧
    (isFilledOffset false (offsetTotalWinding64Q q sWith) = true →
     isFilledOffset false (offsetTotalWinding64Q q sOnly) = true) ∧
    (fillPred .positive (offsetTotalWinding64Q q sWith) = true →
     fillPred .positive (offsetTotalWinding64Q q sOnly) = true) := by
  have hfold_eq :
      holes.foldl (fun acc h =>
        acc ++ cleanHole64 cleanOp (offsetPolygonRaw64 oracle cfg deltaSpec h)) #[] =
      holes.toList.foldl (fun acc h =>
        acc ++ cleanHole64 cleanOp (offsetPolygonRaw64 oracle cfg deltaSpec h)) #[] := by
    rw [← Array.foldl_toList]
  have hq_holes : ¬ OffsetLiesOnAnyEdge64Q q (holes.toList.foldl (fun acc h =>
      acc ++ cleanHole64 cleanOp (offsetPolygonRaw64 oracle cfg deltaSpec h)) #[]) := by
    rw [← hfold_eq]; unfold clipperOffsetStage1AndCleanHoles64 at hqIn
    exact fun hc' => hqIn ((offsetLiesOnAnyEdge64Q_append q _ _).mpr (Or.inr hc'))
  have hholes_le : offsetTotalWinding64Q q (holes.foldl (fun acc h =>
      acc ++ cleanHole64 cleanOp (offsetPolygonRaw64 oracle cfg deltaSpec h)) #[]) ≤ 0 := by
    rw [hfold_eq]
    exact foldl_cleanHole64_nonpos cleanOp hc (offsetPolygonRaw64 oracle cfg deltaSpec)
      holes.toList #[] q hq_holes
  have hw_le : offsetTotalWinding64Q q
        (clipperOffsetStage1AndCleanHoles64 oracle cleanOp cfg deltaSpec outers holes) ≤
      offsetTotalWinding64Q q
        (clipperOffsetStage1AndCleanHoles64 oracle cleanOp cfg deltaSpec outers #[]) := by
    unfold clipperOffsetStage1AndCleanHoles64
    simp only [Array.foldl_empty, Array.append_empty]; rw [offsetTotalWinding64Q_append]
    exact oh_i_add_le_left hholes_le
  refine ⟨hw_le, ?_, ?_⟩
  · intro hfill; unfold isFilledOffset at hfill ⊢
    simp only [Bool.not_false, ↓reduceIte, decide_eq_true_eq] at hfill ⊢
    exact Int.lt_of_lt_of_le hfill hw_le
  · intro hpos; unfold fillPred at hpos ⊢; simp only [decide_eq_true_eq] at hpos ⊢
    exact Int.lt_of_lt_of_le hpos hw_le

/--
  **4b. Track B Unconditional Discrete `Int64` Hole Monotonicity (Audit 3b.4, `8a2788e`)**:
  Takes ONLY the constructively inhabited `IsDiscreteHoleCleaner64 cleanOp` hypothesis (ZERO
  vacuous exact-integer-union assumptions!), proving across ALL 4 `JoinType`s, ALL
  `ClipperOffsetConfig64` settings, ALL `deltaSpec : OffsetDeltaSpec64`, and ARBITRARY
  `(outers, holes)`:
  1. Stage-2 input integer contours satisfy `w(sWith) ≤ w(sOnly)` at every off-edge `q ∈ ℚ²`;
  2. Both `isFilledOffset false` and `fillPred .positive` are unconditionally monotone;
  3. Exact Stage-2 scanbeam union (`unionEdgesExactQRev .positive cfg.reverseSolution`) on the
     discrete integer Stage-2 contours is unconditionally monotone (discrete `Clipper64` Stage-2
     differs only by `≤ 1`-unit snap-rounding at non-integer crossing vertices).
-/
theorem clipperOffset64_discrete_monotonicity (oracle : OffsetGeomOracleQ)
    (cleanOp : Array Path64 → Array Path64) (hc : IsDiscreteHoleCleaner64 cleanOp)
    (cfg : ClipperOffsetConfig64) (deltaSpec : OffsetDeltaSpec64)
    (outers holes : Array Path64) (q : PointQ)
    (hqIn : ¬ OffsetLiesOnAnyEdge64Q q
      (clipperOffsetStage1AndCleanHoles64 oracle cleanOp cfg deltaSpec outers holes)) :
    let sWith := clipperOffsetStage1AndCleanHoles64 oracle cleanOp cfg deltaSpec outers holes
    let sOnly := clipperOffsetStage1AndCleanHoles64 oracle cleanOp cfg deltaSpec outers #[]
    let fillSign : FillRule := if cfg.reverseSolution then .negative else .positive
    offsetTotalWinding64Q q sWith ≤ offsetTotalWinding64Q q sOnly ∧
    (isFilledOffset false (offsetTotalWinding64Q q sWith) = true →
     isFilledOffset false (offsetTotalWinding64Q q sOnly) = true) ∧
    (fillPred .positive (offsetTotalWinding64Q q sWith) = true →
     fillPred .positive (offsetTotalWinding64Q q sOnly) = true) ∧
    (fillPred fillSign (totalWindingEdgesQ (unionEdgesExactQRev .positive cfg.reverseSolution
        (sWith.toList.flatMap (fun p => offsetPathQToEdges (path64ToPathQ p)))) q.toPtQ) = true →
     fillPred fillSign (totalWindingEdgesQ (unionEdgesExactQRev .positive cfg.reverseSolution
        (sOnly.toList.flatMap (fun p => offsetPathQToEdges (path64ToPathQ p))))
        q.toPtQ) = true) := by
  have hbase := clipperOffset64_stage2_input_winding_monotone oracle cleanOp hc cfg deltaSpec
    outers holes q hqIn
  have hqOnlyIn : ¬ OffsetLiesOnAnyEdge64Q q
      (clipperOffsetStage1AndCleanHoles64 oracle cleanOp cfg deltaSpec outers #[]) := by
    unfold clipperOffsetStage1AndCleanHoles64 at hqIn ⊢
    simp only [Array.foldl_empty, Array.append_empty]
    exact fun hc' => hqIn ((offsetLiesOnAnyEdge64Q_append q _ _).mpr (Or.inl hc'))
  have hWith := offEdges64Q_to_edges_list _ q hqIn
  have hOnly := offEdges64Q_to_edges_list _ q hqOnlyIn
  refine ⟨hbase.1, hbase.2.1, hbase.2.2, ?_⟩
  rw [unionEdgesExactQRev_winding_eq .positive cfg.reverseSolution _ q.toPtQ hWith.1, hWith.2]
  rw [unionEdgesExactQRev_winding_eq .positive cfg.reverseSolution _ q.toPtQ hOnly.1, hOnly.2]
  change (fillPred (if cfg.reverseSolution then .negative else .positive)
      (if fillPred .positive (offsetTotalWinding64Q q _) then
        (if cfg.reverseSolution then -1 else 1) else 0) = true) →
    fillPred (if cfg.reverseSolution then .negative else .positive)
      (if fillPred .positive (offsetTotalWinding64Q q _) then
        (if cfg.reverseSolution then -1 else 1) else 0) = true
  intro hfill
  have hpos1 : fillPred .positive (offsetTotalWinding64Q q
      (clipperOffsetStage1AndCleanHoles64 oracle cleanOp cfg deltaSpec outers holes)) = true := by
    cases h : fillPred .positive (offsetTotalWinding64Q q
      (clipperOffsetStage1AndCleanHoles64 oracle cleanOp cfg deltaSpec outers holes))
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hfill
      cases hrev : cfg.reverseSolution <;> simp [hrev, fillPred] at hfill
    · rfl
  rw [hbase.2.2 hpos1]; cases hrev : cfg.reverseSolution <;> simp [fillPred]

end

end LeanQbe.T.Examples.Clipper2.Proofs
