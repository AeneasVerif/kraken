/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.ProfileProd
import LeanQbe.T.Examples.BRep.Proofs.CRealBridge
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Init.Grind
import Init.Omega

/-!
# Mathematical Soundness Proofs for Verified 2D-to-3D Extrude & Lathe/Revolve Producer
  (`BRep/Proofs/ProfileProdMath.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `0` `Flint.Proofs.RealGrind`, `100%` `#assert_std3`) proofs
of exact `i64`/`u64` bounds, by-construction extrude & revolve watertightness / Euler–Poincaré
identities, and `CReal³` (`Set3`) / analytic surface exactness.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
/-! ## 0. Local `noncomputable` `Lean.Grind.Field CReal` Setup (`0` `CReal.pow`) -/
private noncomputable def profCRealPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * profCRealPowNC x n
private noncomputable def profCRealZPowNC (x : CReal) : Int → CReal
  | .ofNat n => profCRealPowNC x n
  | .negSucc n => (profCRealPowNC x (n + 1))⁻¹
private noncomputable local instance : Pow CReal Nat := ⟨profCRealPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨profCRealZPowNC⟩
private theorem prof_inv_one : (1 : CReal)⁻¹ = 1 := by
  have h := CReal.mul_inv_cancel CReal.one_ne_zero; rwa [CReal.one_mul] at h
private theorem prof_inv_inv (a : CReal) : a⁻¹⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h := CReal.mul_inv_cancel ha; rw [h0, CReal.mul_zero] at h
      exact CReal.one_ne_zero h.symm
    have h2 := congrArg (a * ·) (CReal.mul_inv_cancel hne)
    rwa [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2
private theorem prof_zpow_neg (a : CReal) (n : Int) :
    profCRealZPowNC a (-n) = (profCRealZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact prof_inv_one.symm | succ _ => rfl
  | negSucc j => exact (prof_inv_inv (profCRealPowNC a (j + 1))).symm
private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc; add_comm := CReal.add_comm; add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel; sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc; mul_comm := CReal.mul_comm; mul_one := CReal.mul_one
  one_mul := CReal.one_mul; left_distrib := CReal.mul_add; right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul; mul_zero := CReal.mul_zero
  pow_zero _ := rfl; pow_succ a n := CReal.mul_comm a (profCRealPowNC a n)
  ofNat_succ n := by
    change CReal.ofRat ((n + 1 : Nat) : Rat) = CReal.ofRat (n : Rat) + CReal.ofRat 1
    rw [Rat.natCast_add, CReal.ofRat_add]; rfl
  intCast_neg i := by
    change CReal.ofRat ((-i : Int) : Rat) = -CReal.ofRat (i : Rat)
    rw [Rat.intCast_neg, CReal.ofRat_neg]
  neg_zsmul i a := by
    change CReal.ofRat ((-i : Int) : Rat) * a = -(CReal.ofRat (i : Rat) * a)
    rw [Rat.intCast_neg, CReal.ofRat_neg, CReal.neg_mul]
  div_eq_mul_inv := CReal.div_eq_mul_inv; zero_ne_one := CReal.one_ne_zero.symm
  inv_zero := CReal.inv_zero; mul_inv_cancel := CReal.mul_inv_cancel
  zpow_zero _ := rfl
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (profCRealPowNC a n)
  zpow_neg := prof_zpow_neg
private local instance : Std.IsLinearOrder CReal where
  le_refl := CReal.le_refl; le_trans _ _ _ := CReal.le_trans
  le_antisymm _ _ := CReal.le_antisymm; le_total := CReal.le_total
private local instance : Std.LawfulOrderLT CReal where lt_iff _ _ := cReal_lt_iff
private local instance : Lean.Grind.OrderedAdd CReal where
  add_le_left_iff {a b} c := ⟨CReal.add_le_add_right c, fun h => by
    have h' := CReal.add_le_add_right (-c) h
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h'⟩
private theorem prof_mul_lt_pos_l {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    c * a < c * b := by
  refine ⟨CReal.mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => ?_⟩
  have h0 : c * (b - a) = 0 := by rw [CReal.mul_sub, heq, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp h0 with hc0 | hba0
  · exact hc.2 hc0.symm
  · exact h.2 (CReal.sub_eq_zero_iff.mp hba0).symm
private local instance : Lean.Grind.OrderedRing CReal where
  zero_lt_one := cReal_zero_lt_one
  mul_lt_mul_of_pos_left := prof_mul_lt_pos_l
  mul_lt_mul_of_pos_right {a b c} h hc := by
    rw [CReal.mul_comm a c, CReal.mul_comm b c]; exact prof_mul_lt_pos_l h hc
attribute [local grind =] CReal.ofRat_add CReal.ofRat_sub CReal.ofRat_neg CReal.ofRat_mul
  CReal.ofRat_le_iff
private theorem ofRat_iAdd (a b : Int) :
    CReal.ofRat (((a + b : Int) : Rat)) = CReal.ofRat (a : Rat) + CReal.ofRat (b : Rat) := by
  rw [Rat.intCast_add, CReal.ofRat_add]
private theorem ofRat_iSub (a b : Int) :
    CReal.ofRat (((a - b : Int) : Rat)) = CReal.ofRat (a : Rat) - CReal.ofRat (b : Rat) := by
  rw [Rat.intCast_sub, CReal.ofRat_sub]
private theorem ofRat_iNeg (a : Int) :
    CReal.ofRat (((-a : Int) : Rat)) = -CReal.ofRat (a : Rat) := by
  rw [Rat.intCast_neg, CReal.ofRat_neg]
private theorem ofRat_iMul (a b : Int) :
    CReal.ofRat (((a * b : Int) : Rat)) = CReal.ofRat (a : Rat) * CReal.ofRat (b : Rat) := by
  rw [Rat.intCast_mul, CReal.ofRat_mul]
private theorem ofRat_iZero : CReal.ofRat (((0 : Int) : Rat)) = (0 : CReal) := rfl
private theorem ofRat_iOne : CReal.ofRat (((1 : Int) : Rat)) = (1 : CReal) := rfl
private theorem ofRat_pos_ne0 {d : Int} (hd : 0 < d) : CReal.ofRat (d : Rat) ≠ (0 : CReal) := by
  intro h; have hq : (d : Rat) = 0 := CReal.ofRat_inj.mp h
  have hp : (0 : Rat) < (d : Rat) := Rat.intCast_pos.mpr hd
  rw [hq] at hp; exact absurd hp (by decide)
private theorem div_ofRat_one (x : CReal) : x / CReal.ofRat ((1 : Int) : Rat) = x := by
  change x / (1 : CReal) = x; rw [CReal.div_eq_mul_inv, prof_inv_one, CReal.mul_one]
private theorem list_getD_eq {α : Type} (xs : List α) (d : α) {i : Nat} (hi : i < xs.length) :
    xs.getD i d = xs[i]'hi := by simp [List.getD, hi]
private theorem list_getD_app_l {α : Type} (xs ys : List α) (d : α) {i : Nat}
    (hi : i < xs.length) : (xs ++ ys).getD i d = xs.getD i d := by
  rw [list_getD_eq _ _ (by rw [List.length_append]; omega), List.getElem_append_left hi,
      ← list_getD_eq _ _ hi]
private theorem list_getD_app_r {α : Type} (xs ys : List α) (d : α) {i : Nat}
    (hlo : xs.length ≤ i) (hhi : i < xs.length + ys.length) :
    (xs ++ ys).getD i d = ys.getD (i - xs.length) d := by
  rw [list_getD_eq _ _ (by rw [List.length_append]; omega),
      List.getElem_append_right hlo, ← list_getD_eq _ _ (by omega)]
private theorem int_sq_nn (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (a := -a) (b := -a) (by omega) (by omega); grind
/-! ## 1. Exact `i64` Overflow-Safety & Cayley Trigonometric Identities -/
private theorem int_mul_bnd {a b ba bb : Int} (ha : -ba ≤ a ∧ a ≤ ba) (hb : -bb ≤ b ∧ b ≤ bb) :
    -(ba * bb) ≤ a * b ∧ a * b ≤ ba * bb := by
  have := Int.mul_nonneg (a := ba - a) (b := bb - b) (by omega) (by omega)
  have := Int.mul_nonneg (a := ba + a) (b := bb + b) (by omega) (by omega)
  have := Int.mul_nonneg (a := ba - a) (b := bb + b) (by omega) (by omega)
  have := Int.mul_nonneg (a := ba + a) (b := bb - b) (by omega) (by omega)
  grind
/-- Exact squared distance `(x - cx)^2 + (y - cy)^2` stays strictly within `[0, 2^39] << 2^63`. -/
public theorem profSqDist2D_bounds {x y cx cy : Int}
    (hx : profCoordOk x) (hy : profCoordOk y) (hcx : profCoordOk cx) (hcy : profCoordOk cy) :
    0 ≤ profSqDist2D x y cx cy ∧
    profSqDist2D x y cx cy ≤ 2 * (2 * profCoordBound) * (2 * profCoordBound) := by
  unfold profCoordOk profCoordBound profSqDist2D at *
  have h1 := int_mul_bnd (a := x - cx) (b := x - cx) (ba := 524288) (bb := 524288)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have h2 := int_mul_bnd (a := y - cy) (b := y - cy) (ba := 524288) (bb := 524288)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have := int_sq_nn (x - cx); have := int_sq_nn (y - cy); omega
/-- Exact shoelace term `x0*y1 - x1*y0` stays strictly within `[-2^37, 2^37]`. -/
public theorem profShoelaceTerm_bounds {x0 y0 x1 y1 : Int}
    (hx0 : profCoordOk x0) (hy0 : profCoordOk y0)
    (hx1 : profCoordOk x1) (hy1 : profCoordOk y1) :
    -(2 * profCoordBound * profCoordBound) ≤ x0 * y1 - x1 * y0 ∧
    x0 * y1 - x1 * y0 ≤ 2 * profCoordBound * profCoordBound := by
  unfold profCoordOk profCoordBound at *
  have h1 := int_mul_bnd hx0 hy1; have h2 := int_mul_bnd hx1 hy0; omega
/-- Prefix shoelace accumulator stays strictly within `[-k * 2^37, k * 2^37] << 2^63`. -/
public theorem profLoopArea2Prefix_bounds (segs : List ProfSegModel) (start : Nat) :
    ∀ k, (∀ j, j < k →
      let s := segs.getD (start + j) default
      profCoordOk s.x0 ∧ profCoordOk s.y0 ∧ profCoordOk s.x1 ∧ profCoordOk s.y1) →
    -((k : Int) * (2 * profCoordBound * profCoordBound)) ≤ profLoopArea2Prefix segs start k ∧
    profLoopArea2Prefix segs start k ≤ (k : Int) * (2 * profCoordBound * profCoordBound)
  | 0, _ => by simp [profLoopArea2Prefix]
  | k + 1, hb => by
    have hprev := profLoopArea2Prefix_bounds segs start k (fun j hj => hb j (by omega))
    have hcur := hb k (by omega)
    have ht := profShoelaceTerm_bounds hcur.1 hcur.2.1 hcur.2.2.1 hcur.2.2.2
    simp only [profLoopArea2Prefix]; grind
/-- Exact integer Cayley trigonometric identity `rc^2 + rs^2 = dn^2` and `i64` bounds. -/
public theorem profRevEndTrig_exact {rev : ProfRevolveParamsModel}
    (hrev : ProfRevolveParamsWf rev) (hpart : rev.full360 = 0) :
    let t := profRevEndTrig rev
    0 < t.2.2 ∧ t.2.2 ≤ 2 * profCayleyDenBound * profCayleyDenBound ∧
    -t.2.2 ≤ t.1 ∧ t.1 ≤ t.2.2 ∧ -t.2.2 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
    t.1 * t.1 + t.2.1 * t.2.1 = t.2.2 * t.2.2 := by
  rcases hrev.2 hpart with ⟨hqq, htd1, htdB, htn0, htnLt, _⟩
  dsimp only; unfold profRevEndTrig profCayleyDenBound at *
  have htd2 : 1 ≤ rev.tDen * rev.tDen := Int.mul_le_mul htd1 htd1 (by omega) (by omega)
  have htn2 := int_sq_nn rev.tNum
  have htdB2 : rev.tDen * rev.tDen ≤ 16384 * 16384 :=
    Int.mul_le_mul htdB htdB (by omega) (by omega)
  have htnB2 : rev.tNum * rev.tNum ≤ 16384 * 16384 :=
    Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have := int_sq_nn (rev.tDen - rev.tNum); have := int_sq_nn (rev.tDen + rev.tNum)
  match rev.qQuads with
  | 0 | 1 | 2 | _ + 3 => exact ⟨by grind, by grind, by grind, by grind, by grind, by grind, by
    grind⟩
/-- Exact `i64` bounds on `profRevStationVert rev k r z` (max magnitude `<= 2^47 << 2^63`). -/
public theorem profRevStationVert_bounds {rev : ProfRevolveParamsModel} {k : Nat} {r z : Int}
    (hrev : ProfRevolveParamsWf rev) (hr0 : 0 ≤ r) (hrB : r ≤ profCoordBound)
    (hz : profCoordOk z) :
    let v := profRevStationVert rev k r z
    0 < v.w ∧ -(2 ^ 50 : Int) ≤ v.x ∧ v.x ≤ 2 ^ 50 ∧
    -(2 ^ 50 : Int) ≤ v.y ∧ v.y ≤ 2 ^ 50 ∧
    -(2 ^ 50 : Int) ≤ v.z ∧ v.z ≤ 2 ^ 50 ∧ v.w ≤ 2 ^ 30 := by
  dsimp only; unfold profRevStationVert profCoordOk profCoordBound at *
  split
  · simp only; omega
  · split
    · cases k with
      | zero => simp only; omega
      | succ k1 => cases k1 with
        | zero => simp only; omega
        | succ k2 => cases k2 with | zero => simp only; omega | succ _ => simp only; omega
    · have htr := profRevEndTrig_exact hrev (by rcases hrev with ⟨hf, _⟩; omega)
      dsimp only at htr; unfold profCayleyDenBound at htr
      rcases hteq : profRevEndTrig rev with ⟨rc, rs, dn⟩
      rw [hteq] at htr; dsimp only at htr; rcases htr with ⟨hd1, hd2, hrc1, hrc2, hrs1, hrs2, _⟩
      have hx := int_mul_bnd (a := r) (b := rc) (ba := 262144) (bb := 536870912)
        ⟨by omega, hrB⟩ ⟨by omega, by omega⟩
      have hy := int_mul_bnd (a := r) (b := rs) (ba := 262144) (bb := 536870912)
        ⟨by omega, hrB⟩ ⟨by omega, by omega⟩
      have hz' := int_mul_bnd (a := z) (b := dn) (ba := 262144) (bb := 536870912)
        hz ⟨by omega, by omega⟩
      simp only; omega
/-! ## 2. Partition & FlatMap Indexing Helpers -/
public theorem profLoopPrevNext_inv (start : Nat) {count j : Nat}
    (hc : 2 ≤ count) (hj : j < count) :
    let sNext := profLoopNextIdx start count j
    let sPrev := profLoopPrevIdx start count j
    start ≤ sNext ∧ sNext < start + count ∧ sNext ≠ start + j ∧
    start ≤ sPrev ∧ sPrev < start + count ∧ sPrev ≠ start + j ∧
    profLoopPrevIdx start count (sNext - start) = start + j ∧
    profLoopNextIdx start count (sPrev - start) = start + j := by
  unfold profLoopNextIdx profLoopPrevIdx
  refine ⟨by omega, by split <;> omega, by split <;> omega,
          by omega, by split <;> omega, by split <;> omega, ?_, ?_⟩
  · split <;> (split <;> omega)
  · split <;> (split <;> omega)
public theorem profLoopsPartition_sum :
    ∀ (loops : List ProfLoopModel) (cursor total : Nat),
      profLoopsPartition loops cursor total →
      cursor ≤ total ∧ (loops.map ProfLoopModel.segCount).sum = total - cursor
  | [], _, _, hp => by simp only [profLoopsPartition] at hp; simp [hp]
  | lp :: rest, cur, tot, ⟨hst, hrest⟩ => by
      have ih := profLoopsPartition_sum rest (cur + lp.segCount) tot hrest
      simp only [List.map_cons, List.sum_cons]; omega
public theorem profLoopsPartition_getElem :
    ∀ (loops : List ProfLoopModel) (cursor total : Nat),
      profLoopsPartition loops cursor total →
      ∀ (l : Nat) (hl : l < loops.length),
        cursor ≤ (loops[l]'hl).segStart ∧
        (loops[l]'hl).segStart + (loops[l]'hl).segCount ≤ total ∧
        (loops[l]'hl).segStart = cursor + ((loops.take l).map ProfLoopModel.segCount).sum
  | [], _, _, _, _, hl => absurd hl (Nat.not_lt_zero _)
  | lp :: rest, cur, tot, ⟨hst, hrest⟩, 0, _ => by
      have := (profLoopsPartition_sum rest (cur + lp.segCount) tot hrest).1
      simp [hst]; omega
  | lp :: rest, cur, tot, ⟨hst, hrest⟩, l + 1, hl => by
      have ih := profLoopsPartition_getElem rest (cur + lp.segCount) tot hrest l
        (Nat.lt_of_succ_lt_succ hl)
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons]; omega
public theorem profLoopsPartition_locate :
    ∀ (loops : List ProfLoopModel) (cursor total : Nat),
      profLoopsPartition loops cursor total →
      ∀ (s : Nat), cursor ≤ s → s < total →
        ∃ (l : Nat) (hl : l < loops.length) (j : Nat),
          j < (loops[l]'hl).segCount ∧ s = (loops[l]'hl).segStart + j
  | [], _, _, hp, _, _, _ => by simp only [profLoopsPartition] at hp; omega
  | lp :: rest, cur, tot, ⟨hst, hrest⟩, s, hlo, hhi => by
      by_cases hlt : s < cur + lp.segCount
      · refine ⟨0, Nat.zero_lt_succ _, s - cur, ?_, ?_⟩
        · simp only [List.getElem_cons_zero]; omega
        · simp only [List.getElem_cons_zero, hst]; omega
      · obtain ⟨l, hl, j, hj, hs⟩ :=
          profLoopsPartition_locate rest (cur + lp.segCount) tot hrest s (by omega) hhi
        exact ⟨l + 1, Nat.succ_lt_succ hl, j, hj, hs⟩
public theorem profLoopsPartition_disjoint {loops : List ProfLoopModel} {total : Nat}
    (hp : profLoopsPartition loops 0 total) {l1 l2 : Nat}
    (hl1 : l1 < loops.length) (hl2 : l2 < loops.length)
    {j1 j2 : Nat} (hj1 : j1 < (loops[l1]'hl1).segCount) (hj2 : j2 < (loops[l2]'hl2).segCount)
    (heq : (loops[l1]'hl1).segStart + j1 = (loops[l2]'hl2).segStart + j2) :
    l1 = l2 ∧ j1 = j2 := by
  have hmono : ∀ a b (ha : a < loops.length) (hb : b < loops.length),
      a < b → (loops[a]'ha).segStart + (loops[a]'ha).segCount ≤ (loops[b]'hb).segStart := by
    intro a b ha hb hab
    have hpa := profLoopsPartition_getElem loops 0 total hp a ha
    have hpb := profLoopsPartition_getElem loops 0 total hp b hb
    have hspl : loops.take b = loops.take (a + 1) ++ (loops.take b).drop (a + 1) := by
      have h1 := (List.take_append_drop (a + 1) (loops.take b)).symm
      rwa [List.take_take, Nat.min_eq_left (by omega)] at h1
    have hsum1 := congrArg (fun l => (l.map ProfLoopModel.segCount).sum) hspl
    rw [List.map_append, List.sum_append, List.take_succ_eq_append_getElem ha,
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at hsum1
    omega
  by_cases hlt : l1 < l2
  · have := hmono l1 l2 hl1 hl2 hlt; omega
  · by_cases hgt : l2 < l1
    · have := hmono l2 l1 hl2 hl1 hgt; omega
    · have hl : l1 = l2 := by omega
      subst hl; exact ⟨rfl, by omega⟩
private theorem flatMap_length_sum {α β : Type} (xs : List α) (f : α → List β) :
    (xs.flatMap f).length = (xs.map (fun x => (f x).length)).sum := by
  induction xs with | nil => rfl | cons x r ih => simp [List.flatMap_cons, List.length_append, ih]
private theorem sum_range_const (n c : Nat) : ((List.range n).map (fun _ => c)).sum = n * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
      List.sum_singleton, Nat.succ_mul]
private theorem sum_map_const_mul {α : Type} (xs : List α) (c : Nat) (f : α → Nat) :
    (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
  induction xs with | nil => simp | cons x r ih => simp [ih, Nat.mul_add]
private theorem range_take_eq {n k : Nat} (hk : k ≤ n) : (List.range n).take k = List.range k := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hk]
  · intro i _ _; simp
private theorem flatMap_getD_part {α β : Type} [Inhabited β]
    (xs : List α) (f : α → List β) (k : Nat) (hk : k < xs.length) (r : Nat)
    (hr : r < (f (xs[k]'hk)).length) :
    (xs.flatMap f).getD (((xs.take k).map (fun x => (f x).length)).sum + r) default =
      (f (xs[k]'hk)).getD r default := by
  induction xs generalizing k with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | cons x rest ih =>
    cases k with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add,
        List.flatMap_cons, List.getElem_cons_zero] at hr ⊢
      exact list_getD_app_l (f x) (rest.flatMap f) default hr
    | succ k' =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons,
        List.getElem_cons_succ] at hr ⊢
      have hrestLt : ((rest.take k').map (fun y => (f y).length)).sum + r <
          (rest.flatMap f).length := by
        rw [flatMap_length_sum]
        have hspl := congrArg (fun l => (l.map (fun y => (f y).length)).sum)
          (List.take_append_drop (k' + 1) rest).symm
        rw [List.map_append, List.sum_append,
            List.take_succ_eq_append_getElem (Nat.lt_of_succ_lt_succ hk),
            List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at hspl
        omega
      rw [Nat.add_assoc, list_getD_app_r (f x) (rest.flatMap f) default (by omega) (by omega),
          Nat.add_sub_cancel_left]
      exact ih k' (Nat.lt_of_succ_lt_succ hk) hr
private theorem range_flatMap_const_getD {β : Type} [Inhabited β] (n c : Nat) (f : Nat → List β)
    (hlen : ∀ i < n, (f i).length = c) {k r : Nat} (hk : k < n) (hr : r < c) :
    ((List.range n).flatMap f).getD (k * c + r) default = (f k).getD r default := by
  have hpref : (((List.range n).take k).map (fun i => (f i).length)).sum = k * c := by
    rw [range_take_eq (Nat.le_of_lt hk)]
    have hm : ((List.range k).map (fun i => (f i).length)) = (List.range k).map (fun _ => c) := by
      apply List.ext_getElem
      · simp
      · intro i h1 _; simp only [List.getElem_map, List.getElem_range]
        exact hlen i (by simp at h1; omega)
    rw [hm, sum_range_const]
  have hp := flatMap_getD_part (List.range n) f k (by simpa using hk) r
    (by simp only [List.getElem_range, hlen k hk]; exact hr)
  rw [hpref] at hp; simpa using hp
private theorem loopRange_flatMap_len {β : Type} (loops : List ProfLoopModel) (total : Nat)
    (hp : profLoopsPartition loops 0 total) (f : Nat → ProfLoopModel → List β)
    (hlen : ∀ l (hl : l < loops.length), (f l (loops[l]'hl)).length = (loops[l]'hl).segCount) :
    ((List.range loops.length).flatMap fun l => f l (loops.getD l default)).length = total := by
  have hsum := (profLoopsPartition_sum loops 0 total hp).2; simp only [Nat.sub_zero] at hsum
  rw [flatMap_length_sum]
  have hm : ((List.range loops.length).map fun l => (f l (loops.getD l default)).length) =
      loops.map ProfLoopModel.segCount := by
    apply List.ext_getElem
    · simp
    · intro i h1 _; have hi : i < loops.length := by simpa using h1
      simp only [List.getElem_map, List.getElem_range, list_getD_eq loops default hi]
      exact hlen i hi
  rw [hm, hsum]
private theorem loopRange_flatMap_getD {β : Type} [Inhabited β] (loops : List ProfLoopModel)
    (total : Nat) (hp : profLoopsPartition loops 0 total) (f : Nat → ProfLoopModel → List β)
    (hlen : ∀ l (hl : l < loops.length), (f l (loops[l]'hl)).length = (loops[l]'hl).segCount)
    {l : Nat} (hl : l < loops.length) {j : Nat} (hj : j < (loops[l]'hl).segCount) :
    ((List.range loops.length).flatMap fun l' => f l' (loops.getD l' default)).getD
      ((loops[l]'hl).segStart + j) default = (f l (loops[l]'hl)).getD j default := by
  have hge := profLoopsPartition_getElem loops 0 total hp l hl; simp only [Nat.zero_add] at hge
  have hpref : (((List.range loops.length).take l).map fun l' =>
      (f l' (loops.getD l' default)).length).sum = (loops[l]'hl).segStart := by
    rw [hge.2.2]; congr 1; apply List.ext_getElem
    · simp [Nat.min_eq_left (Nat.le_of_lt hl)]
    · intro i h1 _; have hi : i < l := by simp at h1; omega
      have hil : i < loops.length := by omega
      simp only [List.getElem_map, List.getElem_take, List.getElem_range,
        list_getD_eq loops default hil]
      exact hlen i hil
  have hp1 := flatMap_getD_part (List.range loops.length)
    (fun l' => f l' (loops.getD l' default)) l (by simpa using hl) j (by
      simp only [List.getElem_range, list_getD_eq loops default hl]; rw [hlen l hl]; exact hj)
  rw [hpref] at hp1; simpa only [List.getElem_range, list_getD_eq loops default hl] using hp1
/-! ## 3. By-Construction Extrude Watertightness & Euler–Poincaré -/
private theorem extrudeLoopSide_len (segs : List ProfSegModel) (lp : ProfLoopModel) (m : Nat) :
    (profExtrudeLoopSideHes segs lp m).length = 4 * lp.segCount := by
  unfold profExtrudeLoopSideHes; rw [flatMap_length_sum]
  have hm : ((List.range lp.segCount).map fun j =>
      (profExtrudeSideQuadHes m (lp.segStart + j)
        (profLoopPrevIdx lp.segStart lp.segCount j) (profLoopNextIdx lp.segStart lp.segCount j)
        (if (segs.getD (lp.segStart + j) default).kind = 0 then 0 else profHeFlagArc)).length) =
      (List.range lp.segCount).map (fun _ => 4) := by
    apply List.ext_getElem <;> simp [profExtrudeSideQuadHes]
  rw [hm, sum_range_const]; omega
public theorem profExtrudeHes_length {loops : List ProfLoopModel} {segs : List ProfSegModel}
    (hp : profLoopsPartition loops 0 segs.length) :
    (profExtrudeHes loops segs).length = 6 * segs.length := by
  have hsum := (profLoopsPartition_sum loops 0 segs.length hp).2; simp only [Nat.sub_zero] at hsum
  unfold profExtrudeHes; dsimp only; rw [List.length_append, List.length_append]
  have hb := loopRange_flatMap_len loops segs.length hp
    (fun l lp => profExtrudeLoopBotHes segs lp segs.length l) (fun _ _ => by
      simp [profExtrudeLoopBotHes])
  have ht := loopRange_flatMap_len loops segs.length hp
    (fun l lp => profExtrudeLoopTopHes segs lp segs.length l) (fun _ _ => by
      simp [profExtrudeLoopTopHes])
  have hs : (loops.flatMap fun lp => profExtrudeLoopSideHes segs lp segs.length).length =
      4 * segs.length := by
    rw [flatMap_length_sum]
    have hm : (loops.map fun lp => (profExtrudeLoopSideHes segs lp segs.length).length) =
        loops.map (fun lp => 4 * lp.segCount) := by
      apply List.ext_getElem <;> simp [extrudeLoopSide_len]
    rw [hm, sum_map_const_mul, hsum]
  omega
private theorem profExtrudeHes_getD_bot {loops : List ProfLoopModel} {segs : List ProfSegModel}
    (hp : profLoopsPartition loops 0 segs.length)
    {l : Nat} (hl : l < loops.length) {j : Nat} (hj : j < (loops[l]'hl).segCount) :
    (profExtrudeHes loops segs).getD ((loops[l]'hl).segStart + j) default =
      profExtrudeBotCapHe segs.length l ((loops[l]'hl).segStart + j)
        (profLoopPrevIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j)
        (profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j)
        (if (segs.getD ((loops[l]'hl).segStart + j) default).kind = 0 then 0 else profHeFlagArc) :=
          by
  have hge := profLoopsPartition_getElem loops 0 segs.length hp l hl
  have hb := loopRange_flatMap_len loops segs.length hp
    (fun l' lp => profExtrudeLoopBotHes segs lp segs.length l') (fun _ _ => by
      simp [profExtrudeLoopBotHes])
  unfold profExtrudeHes; dsimp only
  rw [list_getD_app_l _ _ default (by rw [List.length_append, hb]; omega),
      list_getD_app_l _ _ default (by rw [hb]; omega),
      loopRange_flatMap_getD loops segs.length hp
        (fun l' lp => profExtrudeLoopBotHes segs lp segs.length l')
        (fun _ _ => by simp [profExtrudeLoopBotHes]) hl hj]
  unfold profExtrudeLoopBotHes; rw [list_getD_eq _ _ (by simp; exact hj)]; simp
private theorem profExtrudeHes_getD_top {loops : List ProfLoopModel} {segs : List ProfSegModel}
    (hp : profLoopsPartition loops 0 segs.length)
    {l : Nat} (hl : l < loops.length) {j : Nat} (hj : j < (loops[l]'hl).segCount) :
    (profExtrudeHes loops segs).getD (segs.length + ((loops[l]'hl).segStart + j)) default =
      profExtrudeTopCapHe segs.length l ((loops[l]'hl).segStart + j)
        (profLoopPrevIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j)
        (profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j)
        (if (segs.getD ((loops[l]'hl).segStart + j) default).kind = 0 then 0 else profHeFlagArc) :=
          by
  have hge := profLoopsPartition_getElem loops 0 segs.length hp l hl
  have hb := loopRange_flatMap_len loops segs.length hp
    (fun l' lp => profExtrudeLoopBotHes segs lp segs.length l') (fun _ _ => by
      simp [profExtrudeLoopBotHes])
  have ht := loopRange_flatMap_len loops segs.length hp
    (fun l' lp => profExtrudeLoopTopHes segs lp segs.length l') (fun _ _ => by
      simp [profExtrudeLoopTopHes])
  unfold profExtrudeHes; dsimp only
  rw [list_getD_app_l _ _ default (by rw [List.length_append, hb, ht]; omega),
      list_getD_app_r _ _ default (by rw [hb]; omega) (by rw [hb, ht]; omega),
      hb, Nat.add_sub_cancel_left,
      loopRange_flatMap_getD loops segs.length hp
        (fun l' lp => profExtrudeLoopTopHes segs lp segs.length l')
        (fun _ _ => by simp [profExtrudeLoopTopHes]) hl hj]
  unfold profExtrudeLoopTopHes; rw [list_getD_eq _ _ (by simp; exact hj)]; simp
private theorem profExtrudeHes_getD_side {loops : List ProfLoopModel} {segs : List ProfSegModel}
    (hp : profLoopsPartition loops 0 segs.length)
    {l : Nat} (hl : l < loops.length) {j : Nat} (hj : j < (loops[l]'hl).segCount)
    {r : Nat} (hr : r < 4) :
    (profExtrudeHes loops segs).getD (2 * segs.length + 4 * ((loops[l]'hl).segStart + j) +
      r) default =
      (profExtrudeSideQuadHes segs.length ((loops[l]'hl).segStart + j)
        (profLoopPrevIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j)
        (profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j)
        (if (segs.getD ((loops[l]'hl).segStart + j) default).kind =
          0 then 0 else profHeFlagArc)).getD
        r default := by
  have hge := profLoopsPartition_getElem loops 0 segs.length hp l hl
  have hsum := (profLoopsPartition_sum loops 0 segs.length hp).2
  simp only [Nat.sub_zero, Nat.zero_add] at hge hsum
  have hb := loopRange_flatMap_len loops segs.length hp
    (fun l' lp => profExtrudeLoopBotHes segs lp segs.length l') (fun _ _ => by
      simp [profExtrudeLoopBotHes])
  have ht := loopRange_flatMap_len loops segs.length hp
    (fun l' lp => profExtrudeLoopTopHes segs lp segs.length l') (fun _ _ => by
      simp [profExtrudeLoopTopHes])
  have hsLen : (loops.flatMap fun lp => profExtrudeLoopSideHes segs lp segs.length).length =
      4 * segs.length := by
    rw [flatMap_length_sum]
    have hm : (loops.map fun lp => (profExtrudeLoopSideHes segs lp segs.length).length) =
        loops.map (fun lp => 4 * lp.segCount) := by
      apply List.ext_getElem <;> simp [extrudeLoopSide_len]
    rw [hm, sum_map_const_mul, hsum]
  unfold profExtrudeHes; dsimp only
  rw [list_getD_app_r _ _ default (by rw [List.length_append, hb, ht]; omega)
        (by rw [List.length_append, hb, ht, hsLen]; omega),
      show 2 * segs.length + 4 * ((loops[l]'hl).segStart + j) + r -
        (((List.range loops.length).flatMap fun l' =>
          profExtrudeLoopBotHes segs (loops.getD l' default) segs.length l') ++
         ((List.range loops.length).flatMap fun l' =>
          profExtrudeLoopTopHes segs (loops.getD l' default) segs.length l')).length =
        4 * (loops[l]'hl).segStart + (j * 4 + r) by rw [List.length_append, hb, ht]; omega]
  have hpref1 : ((loops.take l).map fun lp =>
      (profExtrudeLoopSideHes segs lp segs.length).length).sum = 4 * (loops[l]'hl).segStart := by
    have hm : ((loops.take l).map fun lp => (profExtrudeLoopSideHes segs lp segs.length).length) =
        (loops.take l).map (fun lp => 4 * lp.segCount) := by
      apply List.ext_getElem <;> simp [extrudeLoopSide_len]
    rw [hm, sum_map_const_mul, ← hge.2.2]
  have hp1 := flatMap_getD_part loops (fun lp => profExtrudeLoopSideHes segs lp segs.length)
    l hl (j * 4 + r) (by rw [extrudeLoopSide_len]; omega)
  rw [hpref1] at hp1; rw [hp1]; unfold profExtrudeLoopSideHes
  exact range_flatMap_const_getD (loops[l]'hl).segCount 4 _
    (fun _ _ => by simp [profExtrudeSideQuadHes]) hj hr
/-- **BY CONSTRUCTION** Watertightness Theorem for Single & Multi-Loop Exact 3D Linear Extrude. -/
public theorem prof_extrude_watertight {loops : List ProfLoopModel} {segs : List ProfSegModel}
    (hwf : ProfInputWf 0 loops segs) :
    ProfShellWatertight (2 * segs.length) (2 + segs.length) (profExtrudeHes loops segs) := by
  rcases hwf with ⟨_, hL1, _, hM2, hMBnd, hPart, hLoops⟩
  have hLen := profExtrudeHes_length hPart
  refine ⟨by omega, by unfold profMaxSegs at *; omega, by omega, by omega, by omega, ?_⟩
  intro i hi; rw [← list_getD_eq (profExtrudeHes loops segs) default hi]
  by_cases hBot : i < segs.length
  · obtain ⟨l, hl, j, hj, hs⟩ :=
      profLoopsPartition_locate loops 0 segs.length hPart i (Nat.zero_le _) hBot
    have hGe := profLoopsPartition_getElem loops 0 segs.length hPart l hl
    have hInv := profLoopPrevNext_inv (loops[l]'hl).segStart (hLoops l hl).2.2.2.2.2.1 hj
    dsimp only at hInv
    have hCur := profExtrudeHes_getD_bot hPart hl hj
    have hTw := profExtrudeHes_getD_side hPart hl hj (r := 0) (by omega)
    have hNx := profExtrudeHes_getD_bot hPart hl
      (j := profLoopPrevIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j -
        (loops[l]'hl).segStart)
      (by omega)
    have hPv := profExtrudeHes_getD_bot hPart hl
      (j := profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j -
        (loops[l]'hl).segStart)
      (by omega)
    simp only [Nat.add_zero] at hTw
    rw [Nat.add_sub_cancel' hInv.2.2.2.1] at hNx; rw [Nat.add_sub_cancel' hInv.1] at hPv
    rw [hs]; simp only [hCur, profExtrudeBotCapHe, hTw, hNx, hPv, profExtrudeSideQuadHes,
      List.getD_cons_zero]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
           by omega, by omega, trivial, trivial, trivial, hInv.2.2.2.2.2.2.2, hInv.2.2.2.2.2.2.1,
           hInv.2.2.2.2.2.2.2, trivial⟩
  · by_cases hTop : i < 2 * segs.length
    · obtain ⟨l, hl, j, hj, hs⟩ :=
        profLoopsPartition_locate loops 0 segs.length hPart (i - segs.length) (Nat.zero_le _) (by
          omega)
      have hGe := profLoopsPartition_getElem loops 0 segs.length hPart l hl
      have hInv := profLoopPrevNext_inv (loops[l]'hl).segStart (hLoops l hl).2.2.2.2.2.1 hj
      dsimp only at hInv
      have hCur := profExtrudeHes_getD_top hPart hl hj
      have hTw := profExtrudeHes_getD_side hPart hl hj (r := 2) (by omega)
      have hNx := profExtrudeHes_getD_top hPart hl
        (j := profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j -
          (loops[l]'hl).segStart)
        (by omega)
      have hPv := profExtrudeHes_getD_top hPart hl
        (j := profLoopPrevIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j -
          (loops[l]'hl).segStart)
        (by omega)
      rw [Nat.add_sub_cancel' hInv.1] at hNx; rw [Nat.add_sub_cancel' hInv.2.2.2.1] at hPv
      rw [show i = segs.length + ((loops[l]'hl).segStart + j) by omega]
      simp only [hCur, profExtrudeTopCapHe, hTw, hNx, hPv, profExtrudeSideQuadHes,
        List.getD_cons_succ, List.getD_cons_zero]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
             by omega, by omega, trivial, trivial, trivial, by congr 1; exact hInv.2.2.2.2.2.2.1,
             by congr 1; exact hInv.2.2.2.2.2.2.2, trivial, trivial⟩
    · let s := (i - 2 * segs.length) / 4; let r := (i - 2 * segs.length) % 4
      have hr : r < 4 := Nat.mod_lt _ (by omega)
      obtain ⟨l, hl, j, hj, hs⟩ :=
        profLoopsPartition_locate loops 0 segs.length hPart s (Nat.zero_le _) (by omega)
      have hGe := profLoopsPartition_getElem loops 0 segs.length hPart l hl
      have hInv := profLoopPrevNext_inv (loops[l]'hl).segStart (hLoops l hl).2.2.2.2.2.1 hj
      dsimp only at hInv
      have hq0 := profExtrudeHes_getD_side hPart hl hj (r := 0) (by omega)
      have hq1 := profExtrudeHes_getD_side hPart hl hj (r := 1) (by omega)
      have hq2 := profExtrudeHes_getD_side hPart hl hj (r := 2) (by omega)
      have hq3 := profExtrudeHes_getD_side hPart hl hj (r := 3) (by omega)
      simp only [Nat.add_zero] at hq0
      rw [show i = 2 * segs.length + 4 * ((loops[l]'hl).segStart + j) + r by omega]
      match r, hr with
      | 0, _ =>
        have hTw := profExtrudeHes_getD_bot hPart hl hj
        simp only [Nat.add_zero, hq0, hq1, hq3, hTw, profExtrudeSideQuadHes, profExtrudeBotCapHe,
          List.getD_cons_zero, List.getD_cons_succ]
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
               by omega, by omega, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
      | 1, _ =>
        have hTw := profExtrudeHes_getD_side hPart hl
          (j := profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j -
            (loops[l]'hl).segStart)
          (by omega) (r := 3) (by omega)
        rw [Nat.add_sub_cancel' hInv.1] at hTw
        simp only [hq0, hq1, hq2, hTw, profExtrudeSideQuadHes, List.getD_cons_zero,
          List.getD_cons_succ]
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
               by omega, by omega, by rw [hInv.2.2.2.2.2.2.1], trivial, trivial, trivial, trivial,
                 trivial, trivial⟩
      | 2, _ =>
        have hTw := profExtrudeHes_getD_top hPart hl hj
        simp only [hq1, hq2, hq3, hTw, profExtrudeSideQuadHes, profExtrudeTopCapHe,
          List.getD_cons_zero, List.getD_cons_succ]
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
               by omega, by omega, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
      | 3, _ =>
        have hTw := profExtrudeHes_getD_side hPart hl
          (j := profLoopPrevIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j -
            (loops[l]'hl).segStart)
          (by omega) (r := 1) (by omega)
        rw [Nat.add_sub_cancel' hInv.2.2.2.1] at hTw
        simp only [hq0, hq2, hq3, hTw, profExtrudeSideQuadHes, List.getD_cons_zero,
          List.getD_cons_succ]
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
               by omega, by omega, by rw [hInv.2.2.2.2.2.2.2], hInv.2.2.2.2.2.2.2,
               by congr 1; exact hInv.2.2.2.2.2.2.2, trivial, trivial, trivial, trivial⟩
/-- **BY CONSTRUCTION** Exact Genus-`n_holes` Euler–Poincaré Theorem for Linear Extrude. -/
public theorem prof_extrude_euler_poincare (nLoops mTotal : Nat) :
    let c := profExtrudeCounts nLoops mTotal
    let g := nLoops - 1
    c.nVerts = 2 * mTotal ∧ c.nEdges = 3 * mTotal ∧ c.nFaces = 2 + mTotal ∧
    c.nRings = 2 * g ∧ c.nHes = 2 * c.nEdges ∧
    (c.nVerts : Int) - (c.nEdges : Int) + (c.nFaces : Int) - (c.nRings : Int) = 2 - 2 * (g : Int) ∧
    c.euler = 2 - 2 * (g : Int) := by
  unfold profExtrudeCounts; dsimp only; exact ⟨rfl, rfl, rfl, rfl, by omega, by omega, rfl⟩
/-! ## 4. By-Construction Extrude `CReal³` (`Set3`) & Analytic Surface Proofs -/
/-- Exact `Set3` solid volume characterization & bottom/top cap vertex inclusion. -/
public theorem prof_extrude_set3_exact (InProfile2D : CReal → CReal → Prop)
    (ext : ProfExtrudeParamsModel) (s : ProfSegModel) (p : Pt3) :
    (ExtrudeSet3 InProfile2D ext.z0 ext.z1 p ↔
      InProfile2D p.1 p.2.1 ∧
      CReal.ofRat (ext.z0 : Rat) ≤ p.2.2 ∧ p.2.2 ≤ CReal.ofRat (ext.z1 : Rat)) ∧
    PointOnProfSurf (profVert3ToPt3 (profExtrudeBotVert ext.z0 s)) (profExtrudeBotCapSurf ext) ∧
    PointOnProfSurf (profVert3ToPt3 (profExtrudeTopVert ext.z1 s)) (profExtrudeTopCapSurf ext) := by
  refine ⟨Iff.rfl, ?_, ?_⟩
  · unfold PointOnProfSurf profVert3ToPt3 profExtrudeBotVert profExtrudeBotCapSurf profSurfPlane
    simp only [ite_true, ofRat_iNeg, ofRat_iZero, ofRat_iOne]; grind
  · unfold PointOnProfSurf profVert3ToPt3 profExtrudeTopVert profExtrudeTopCapSurf profSurfPlane
    simp only [ite_true, ofRat_iNeg, ofRat_iZero, ofRat_iOne]; grind
/-- **BY CONSTRUCTION** Planar Side-Wall Exactness (`SURF_PLANE`, outward normal `(dy, -dx, 0)`). -/
public theorem prof_extrude_line_side_exact {s : ProfSegModel} (hLine : s.kind = 0)
    (z0 : Int) (u z : CReal) :
    PointOnProfSurf (extrudeLinePt s u z) (profExtrudeSideSurf z0 s) ∧
    (profExtrudeSideSurf z0 s).kind = profSurfPlane ∧
    (profExtrudeSideSurf z0 s).p0 = s.y1 - s.y0 ∧
    (profExtrudeSideSurf z0 s).p1 = -(s.x1 - s.x0) ∧
    (profExtrudeSideSurf z0 s).p2 = 0 := by
  have hsf : profExtrudeSideSurf z0 s =
      ⟨profSurfPlane, s.y1 - s.y0, -(s.x1 - s.x0), 0,
        (s.x1 - s.x0) * s.y0 - (s.y1 - s.y0) * s.x0, 1, profTagWall, s.entityId⟩ := by
    unfold profExtrudeSideSurf; simp [hLine]
  rw [hsf]; refine ⟨?_, rfl, rfl, rfl, rfl⟩
  unfold PointOnProfSurf extrudeLinePt
  simp only [ite_true, ofRat_iSub, ofRat_iNeg, ofRat_iMul, ofRat_iZero]; grind
/-- **BY CONSTRUCTION** Cylindrical Side-Wall Exactness for extruded circular arcs. -/
public theorem prof_extrude_arc_side_exact {s : ProfSegModel} (hwf : ProfSegWf 0 s)
    (hArc : s.kind ≠ 0) (z0 : Int) (z : CReal) :
    let sf := profExtrudeSideSurf z0 s
    sf.kind = profSurfCylinder ∧ sf.orient = (if s.kind = 1 then 1 else -1) ∧
    PointOnProfSurf (CReal.ofRat (s.x0 : Rat), CReal.ofRat (s.y0 : Rat), z) sf ∧
    PointOnProfSurf (CReal.ofRat (s.x1 : Rat), CReal.ofRat (s.y1 : Rat), z) sf ∧
    ∀ (x y : CReal),
      (x - CReal.ofRat (s.cx : Rat)) * (x - CReal.ofRat (s.cx : Rat)) +
      (y - CReal.ofRat (s.cy : Rat)) * (y - CReal.ofRat (s.cy : Rat)) =
        CReal.ofRat (profSqDist2D s.x0 s.y0 s.cx s.cy : Rat) →
      PointOnProfSurf (x, y, z) sf := by
  have hEqR := (hwf.2.2.2.2.2.2.2.2.2 hArc).2
  have hsf : profExtrudeSideSurf z0 s =
      ⟨profSurfCylinder, s.cx, s.cy, z0, profSqDist2D s.x0 s.y0 s.cx s.cy,
        if s.kind = 1 then 1 else -1, profTagWall, s.entityId⟩ := by
    unfold profExtrudeSideSurf; simp [hArc]
  dsimp only; rw [hsf]; refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · unfold PointOnProfSurf profSurfPlane profSurfCylinder profSqDist2D
    simp only [show (2 : Nat) ≠ 1 by decide, ite_false, ite_true, ofRat_iAdd, ofRat_iMul,
      ofRat_iSub]
  · unfold PointOnProfSurf profSurfPlane profSurfCylinder
    simp only [show (2 : Nat) ≠ 1 by decide, ite_false, ite_true]
    rw [hEqR]; unfold profSqDist2D; simp only [ofRat_iAdd, ofRat_iMul, ofRat_iSub]
  · intro x y h; unfold PointOnProfSurf profSurfPlane profSurfCylinder
    simpa only [show (2 : Nat) ≠ 1 by decide, ite_false, ite_true] using h
/-! ## 5. By-Construction Revolve (`360°` & Partial) Watertightness & Euler–Poincaré -/
private theorem profRevNumSectors_pos {rev : ProfRevolveParamsModel}
    (hrev : ProfRevolveParamsWf rev) :
    1 ≤ profRevNumSectors rev ∧ profRevNumSectors rev ≤ 4 ∧
    (rev.full360 = 1 → profRevNumSectors rev = 4 ∧ profRevNumStations rev = 4) ∧
    (rev.full360 = 0 → profRevNumStations rev = profRevNumSectors rev + 1) := by
  unfold profRevNumStations profRevNumSectors
  by_cases h1 : rev.full360 = 1
  · simp [h1]
  · have hz : rev.full360 = 0 := by rcases hrev with ⟨h, _⟩; omega
    rcases hrev.2 hz with ⟨hqq, _, _, htn0, _, hpos⟩
    simp only [hz, show (0 : Nat) ≠ 1 by decide, ite_false]
    by_cases ht : 0 < rev.tNum
    · simp only [ht, ite_true]
      exact ⟨by omega, by omega, fun h => absurd h (by decide), fun _ => trivial⟩
    · simp only [ht, ite_false]
      exact ⟨by omega, by omega, fun h => absurd h (by decide), fun _ => trivial⟩
private theorem profRevActive_of_posR (segs : List ProfSegModel) (start : Nat) :
    ∀ k, start + k ≤ segs.length → profLoopHasPosRPrefix segs start k = true →
      ∃ j < k, profRevSegActive (segs.getD (start + j) default) = 1
  | 0, _, h => by simp [profLoopHasPosRPrefix] at h
  | k + 1, _, h => by
    simp only [profLoopHasPosRPrefix, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with hp | hc
    · obtain ⟨j, hj, ha⟩ := profRevActive_of_posR segs start k (by omega) hp
      exact ⟨j, by omega, ha⟩
    · exact ⟨k, by omega, by
        unfold profRevSegActive
        simp only [show (segs.getD (start + k) default).x0 ≠ 0 by omega, false_and, ite_false]⟩
private theorem profRevPref_mono_v (nSt : Nat) (segs : List ProfSegModel) :
    ∀ a b, a ≤ b → profRevVertPrefix nSt segs a ≤ profRevVertPrefix nSt segs b := by
  intro a b hab; induction b with
  | zero => have h : a = 0 := by omega
            subst h; exact Nat.le_refl _
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; exact Nat.le_refl _
    · have := ih (by omega); simp only [profRevVertPrefix]; omega
private theorem profRevPref_mono_a (segs : List ProfSegModel) :
    ∀ a b, a ≤ b → profRevActivePrefix segs a ≤ profRevActivePrefix segs b := by
  intro a b hab; induction b with
  | zero => have h : a = 0 := by omega
            subst h; exact Nat.le_refl _
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; exact Nat.le_refl _
    · have := ih (by omega); simp only [profRevActivePrefix]; omega
private theorem profRevPref_mono_h (nSec : Nat) (segs : List ProfSegModel) :
    ∀ a b, a ≤ b → profRevHePrefix nSec segs a ≤ profRevHePrefix nSec segs b := by
  intro a b hab; induction b with
  | zero => have h : a = 0 := by omega
            subst h; exact Nat.le_refl _
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; exact Nat.le_refl _
    · have := ih (by omega); simp only [profRevHePrefix]; omega
private theorem profRevHePrefix_bound (nSec : Nat) (segs : List ProfSegModel) :
    ∀ k, profRevHePrefix nSec segs k ≤ 4 * nSec * k
  | 0 => by simp [profRevHePrefix]
  | k + 1 => by
    have ih := profRevHePrefix_bound nSec segs k
    have h4 : profRevSegHeCnt (segs.getD k default) ≤ 4 := by
      unfold profRevSegHeCnt; split <;> (try split) <;> omega
    have hmul := Nat.mul_le_mul_left nSec h4
    simp only [profRevHePrefix]; rw [Nat.mul_succ]; omega
private theorem profRevHePrefix_even_aux (segs : List ProfSegModel) (start : Nat) :
    ∀ k, (∀ j, j < k →
      (segs.getD (start + j) default).x1 = (segs.getD (start + (j + 1) % k) default).x0) →
    (profRevHePrefix 1 segs (start + k) - profRevHePrefix 1 segs start) % 2 = 0 := by
  intro k hchain
  have hDiff : ∀ m, m ≤ k →
      (∀ j, j < m → (segs.getD (start + j) default).x1 = (segs.getD (start + j + 1) default).x0) →
      (profRevHePrefix 1 segs (start + m) - profRevHePrefix 1 segs start +
        (if (segs.getD start default).x0 = 0 then 1 else 0)) % 2 =
      (if (segs.getD (start + m) default).x0 = 0 then 1 else 0) % 2 := by
    intro m hm; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hch
      have ih' := ih (by omega) (fun j hj => hch j (by omega))
      have hmono := profRevPref_mono_h 1 segs start (start + m) (by omega)
      have hstep : profRevHePrefix 1 segs (start + (m + 1)) - profRevHePrefix 1 segs start =
          (profRevHePrefix 1 segs (start + m) - profRevHePrefix 1 segs start) +
          profRevSegHeCnt (segs.getD (start + m) default) := by
        rw [show start + (m + 1) = (start + m) + 1 by omega]; simp only [profRevHePrefix,
          Nat.one_mul]; omega
      have hlink := hch m (by omega)
      rw [hstep, show start + (m + 1) = start + m + 1 by omega, ← hlink]
      unfold profRevSegHeCnt
      by_cases hx0 : (segs.getD (start + m) default).x0 = 0 <;>
      by_cases hx1 : (segs.getD (start + m) default).x1 = 0 <;>
      simp only [hx0, hx1, and_self, and_false, false_and, or_self, or_true, true_or,
        ite_true, ite_false] at ih' ⊢ <;> omega
  cases k with
  | zero => simp
  | succ k' =>
    have hch : ∀ j, j < k' → (segs.getD (start + j) default).x1 = (segs.getD (start + j +
      1) default).x0 := by
      intro j hj; have h := hchain j (by omega); rw [Nat.mod_eq_of_lt (by omega)] at h
      simpa [Nat.add_assoc] using h
    have hlast : (segs.getD (start + k') default).x1 = (segs.getD start default).x0 := by
      have h := hchain k' (by omega); rwa [Nat.mod_self, Nat.add_zero] at h
    have ih := hDiff k' (by omega) hch
    have hmono := profRevPref_mono_h 1 segs start (start + k') (by omega)
    have hstep : profRevHePrefix 1 segs (start + (k' + 1)) - profRevHePrefix 1 segs start =
        (profRevHePrefix 1 segs (start + k') - profRevHePrefix 1 segs start) +
        profRevSegHeCnt (segs.getD (start + k') default) := by
      rw [show start + (k' + 1) = (start + k') + 1 by omega]; simp only [profRevHePrefix,
        Nat.one_mul]; omega
    rw [hstep]; unfold profRevSegHeCnt
    by_cases hx0 : (segs.getD (start + k') default).x0 = 0 <;>
    by_cases hx1 : (segs.getD (start + k') default).x1 = 0 <;>
    simp only [hx0, hx1, ← hlast, and_self, and_false, false_and, or_self, or_true, true_or,
      ite_true, ite_false] at ih ⊢ <;> omega
private theorem profRevHePrefix_mul (nSec : Nat) (segs : List ProfSegModel) :
    ∀ k, profRevHePrefix nSec segs k = nSec * profRevHePrefix 1 segs k
  | 0 => by simp [profRevHePrefix]
  | k + 1 => by
    rw [profRevHePrefix, profRevHePrefix, profRevHePrefix_mul nSec segs k, Nat.one_mul, Nat.mul_add]
public theorem profRevHePrefix_even {loops : List ProfLoopModel} {segs : List ProfSegModel}
    (hwf : ProfInputWf 1 loops segs) (nSec : Nat) :
    profRevHePrefix nSec segs segs.length % 2 = 0 := by
  rw [profRevHePrefix_mul, Nat.mul_mod]
  suffices h1 : profRevHePrefix 1 segs segs.length % 2 = 0 by simp [h1]
  rcases hwf with ⟨_, _, _, _, _, hPart, hLoops⟩
  have hrec : ∀ l, l ≤ loops.length →
      profRevHePrefix 1 segs ((loops.take l).map ProfLoopModel.segCount).sum % 2 = 0 := by
    intro l hl; induction l with
    | zero => simp [profRevHePrefix]
    | succ l ih =>
      have hl' : l < loops.length := by omega
      have hge := profLoopsPartition_getElem loops 0 segs.length hPart l hl'
      simp only [Nat.zero_add] at hge
      rw [List.take_succ_eq_append_getElem hl', List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton, ← hge.2.2]
      have hprev := ih (by omega); rw [← hge.2.2] at hprev
      have hLpWf := (hLoops l hl').2.2
      have hch : ∀ j, j < (loops[l]'hl').segCount →
          (segs.getD ((loops[l]'hl').segStart + j) default).x1 =
          (segs.getD ((loops[l]'hl').segStart + (j + 1) % (loops[l]'hl').segCount) default).x0 := by
        intro j hj; have h := (hLpWf.2.2.2.2.2.2.1 j hj).2.1; unfold profLoopNextIdx at h
        by_cases he : j + 1 = (loops[l]'hl').segCount
        · rw [he, Nat.mod_self]; simpa [he] using h
        · rw [Nat.mod_eq_of_lt (by omega)]; simpa [he] using h
      have hloop :=
        profRevHePrefix_even_aux segs (loops[l]'hl').segStart (loops[l]'hl').segCount hch
      have hmono := profRevPref_mono_h 1 segs (loops[l]'hl').segStart
        ((loops[l]'hl').segStart + (loops[l]'hl').segCount) (by omega)
      omega
  have hsum := (profLoopsPartition_sum loops 0 segs.length hPart).2
  simp only [Nat.sub_zero] at hsum
  have hall := hrec loops.length (Nat.le_refl _); rwa [List.take_length, hsum] at hall
public theorem profRevBandSectorHes_len (rev : ProfRevolveParamsModel) (segs : List ProfSegModel)
    (s sPrev sNext k f : Nat) :
    (profRevBandSectorHes rev segs s sPrev sNext k f).length =
      profRevSegHeCnt (segs.getD s default) := by
  unfold profRevBandSectorHes profRevSegHeCnt
  by_cases a : (segs.getD s default).x0 = 0 <;> by_cases b : (segs.getD s default).x1 = 0 <;>
  simp only [a, b, ne_eq, and_self, and_false, false_and, or_self, or_true, true_or,
    not_true_eq_false, not_false_eq_true, ite_true, ite_false,
    show (3 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 0 by decide, List.length_nil, List.length_cons]
private theorem profRevBandSeg_len (rev : ProfRevolveParamsModel) (segs : List ProfSegModel)
    (s sPrev sNext : Nat) :
    ((List.range (profRevNumSectors rev)).flatMap fun k =>
      profRevBandSectorHes rev segs s sPrev sNext k (profRevBandFaceId rev segs s k)).length =
    profRevNumSectors rev * profRevSegHeCnt (segs.getD s default) := by
  rw [flatMap_length_sum]
  have hm : ((List.range (profRevNumSectors rev)).map fun k =>
      (profRevBandSectorHes rev segs s sPrev sNext k (profRevBandFaceId rev segs s k)).length) =
      (List.range (profRevNumSectors rev)).map (fun _ => profRevSegHeCnt (segs.getD s default)) :=
        by
    apply List.ext_getElem <;> simp [profRevBandSectorHes_len]
  rw [hm, sum_range_const]
private theorem profRevBandHes_range_len (segs : List ProfSegModel) (rev : ProfRevolveParamsModel)
    (lp : ProfLoopModel) :
    ∀ m, ((List.range m).flatMap fun j =>
      let s := lp.segStart + j
      (List.range (profRevNumSectors rev)).flatMap fun k =>
        profRevBandSectorHes rev segs s (profLoopPrevIdx lp.segStart lp.segCount j)
          (profLoopNextIdx lp.segStart lp.segCount j) k (profRevBandFaceId rev segs s k)).length =
    profRevHePrefix (profRevNumSectors rev) segs (lp.segStart + m) -
      profRevHePrefix (profRevNumSectors rev) segs lp.segStart
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append,
        profRevBandHes_range_len segs rev lp m, List.flatMap_singleton, profRevBandSeg_len]
    have hmo := profRevPref_mono_h (profRevNumSectors rev) segs lp.segStart (lp.segStart +
      m) (by omega)
    rw [show lp.segStart + (m + 1) = (lp.segStart + m) + 1 by omega]
    change profRevHePrefix (profRevNumSectors rev) segs (lp.segStart + m) -
        profRevHePrefix (profRevNumSectors rev) segs lp.segStart +
        profRevNumSectors rev * profRevSegHeCnt (segs.getD (lp.segStart + m) default) =
      profRevHePrefix (profRevNumSectors rev) segs (lp.segStart + m) +
        profRevNumSectors rev * profRevSegHeCnt (segs.getD (lp.segStart + m) default) -
        profRevHePrefix (profRevNumSectors rev) segs lp.segStart
    omega
private theorem profRevCapHes_length {loops : List ProfLoopModel} {segs : List ProfSegModel}
    (hp : profLoopsPartition loops 0 segs.length) (rev : ProfRevolveParamsModel) :
    (profRevCapHes loops segs rev).length = if rev.full360 = 1 then 0 else 2 * segs.length := by
  unfold profRevCapHes; split
  · rfl
  · dsimp only; rw [List.length_append]
    have h1 := loopRange_flatMap_len loops segs.length hp
      (fun l lp => (List.range lp.segCount).map fun j => profRevStartCapHe rev segs l
        (lp.segStart + j) (profLoopPrevIdx lp.segStart lp.segCount j)
        (profLoopNextIdx lp.segStart lp.segCount j)) (fun _ _ => by simp)
    have h2 := loopRange_flatMap_len loops segs.length hp
      (fun l lp => (List.range lp.segCount).map fun j => profRevEndCapHe rev segs l
        (lp.segStart + j) (profLoopPrevIdx lp.segStart lp.segCount j)
        (profLoopNextIdx lp.segStart lp.segCount j)) (fun _ _ => by simp)
    omega
private theorem profRevBandHes_length {loops : List ProfLoopModel} {segs : List ProfSegModel}
    (hp : profLoopsPartition loops 0 segs.length) (rev : ProfRevolveParamsModel) :
    (profRevBandHes loops segs rev).length =
      profRevHePrefix (profRevNumSectors rev) segs segs.length := by
  unfold profRevBandHes; dsimp only; rw [flatMap_length_sum]
  have hrec : ∀ (ls : List ProfLoopModel) (cur : Nat), profLoopsPartition ls cur segs.length →
      (ls.map fun lp => ((List.range lp.segCount).flatMap fun j =>
        let s := lp.segStart + j
        (List.range (profRevNumSectors rev)).flatMap fun k =>
          profRevBandSectorHes rev segs s (profLoopPrevIdx lp.segStart lp.segCount j)
            (profLoopNextIdx lp.segStart lp.segCount j) k
            (profRevBandFaceId rev segs s k)).length).sum =
      profRevHePrefix (profRevNumSectors rev) segs segs.length -
        profRevHePrefix (profRevNumSectors rev) segs cur := by
    intro ls; induction ls with
    | nil => intro cur h; simp only [profLoopsPartition] at h; simp [h]
    | cons lp rest ih =>
      intro cur ⟨hst, hrest⟩
      have htail := ih (cur + lp.segCount) hrest
      have hhead := profRevBandHes_range_len segs rev lp lp.segCount
      have hcurLe := (profLoopsPartition_sum rest (cur + lp.segCount) segs.length hrest).1
      have hm1 := profRevPref_mono_h (profRevNumSectors rev) segs cur (cur + lp.segCount) (by omega)
      have hm2 := profRevPref_mono_h (profRevNumSectors rev) segs (cur +
        lp.segCount) segs.length hcurLe
      simp only [List.map_cons, List.sum_cons]
      rw [hhead, htail, hst]; omega
  simpa [profRevHePrefix] using hrec loops 0 hp
public theorem profRevHes_length {loops : List ProfLoopModel} {segs : List ProfSegModel}
    (hp : profLoopsPartition loops 0 segs.length) (rev : ProfRevolveParamsModel) :
    (profRevHes loops segs rev).length = (profRevCounts loops.length segs rev).nHes := by
  unfold profRevHes profRevCounts; dsimp only
  rw [List.length_append, profRevCapHes_length hp rev, profRevBandHes_length hp rev]
private theorem profRevHes_getD_startCap {loops : List ProfLoopModel} {segs : List ProfSegModel}
    {rev : ProfRevolveParamsModel} (hp : profLoopsPartition loops 0 segs.length)
    (hpart : rev.full360 = 0) {l : Nat} (hl : l < loops.length)
    {j : Nat} (hj : j < (loops[l]'hl).segCount) :
    (profRevHes loops segs rev).getD ((loops[l]'hl).segStart + j) default =
      profRevStartCapHe rev segs l ((loops[l]'hl).segStart + j)
        (profLoopPrevIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j)
        (profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j) := by
  have hge := profLoopsPartition_getElem loops 0 segs.length hp l hl
  have hcapLen := profRevCapHes_length hp rev
  simp only [hpart, show (0 : Nat) ≠ 1 by decide, ite_false] at hcapLen
  have h1 := loopRange_flatMap_len loops segs.length hp
    (fun l' lp => (List.range lp.segCount).map fun j' => profRevStartCapHe rev segs l'
      (lp.segStart + j') (profLoopPrevIdx lp.segStart lp.segCount j')
      (profLoopNextIdx lp.segStart lp.segCount j')) (fun _ _ => by simp)
  unfold profRevHes; rw [list_getD_app_l _ _ default (by rw [hcapLen]; omega)]
  unfold profRevCapHes; simp only [hpart, show (0 : Nat) ≠ 1 by decide, ite_false]
  rw [list_getD_app_l _ _ default (by rw [h1]; omega),
      loopRange_flatMap_getD loops segs.length hp
        (fun l' lp => (List.range lp.segCount).map fun j' => profRevStartCapHe rev segs l'
          (lp.segStart + j') (profLoopPrevIdx lp.segStart lp.segCount j')
          (profLoopNextIdx lp.segStart lp.segCount j')) (fun _ _ => by simp) hl hj,
      list_getD_eq _ _ (by simp; exact hj)]
  simp
private theorem profRevHes_getD_endCap {loops : List ProfLoopModel} {segs : List ProfSegModel}
    {rev : ProfRevolveParamsModel} (hp : profLoopsPartition loops 0 segs.length)
    (hpart : rev.full360 = 0) {l : Nat} (hl : l < loops.length)
    {j : Nat} (hj : j < (loops[l]'hl).segCount) :
    (profRevHes loops segs rev).getD (segs.length + ((loops[l]'hl).segStart + j)) default =
      profRevEndCapHe rev segs l ((loops[l]'hl).segStart + j)
        (profLoopPrevIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j)
        (profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j) := by
  have hge := profLoopsPartition_getElem loops 0 segs.length hp l hl
  have hcapLen := profRevCapHes_length hp rev
  simp only [hpart, show (0 : Nat) ≠ 1 by decide, ite_false] at hcapLen
  have h1 := loopRange_flatMap_len loops segs.length hp
    (fun l' lp => (List.range lp.segCount).map fun j' => profRevStartCapHe rev segs l'
      (lp.segStart + j') (profLoopPrevIdx lp.segStart lp.segCount j')
      (profLoopNextIdx lp.segStart lp.segCount j')) (fun _ _ => by simp)
  have h2 := loopRange_flatMap_len loops segs.length hp
    (fun l' lp => (List.range lp.segCount).map fun j' => profRevEndCapHe rev segs l'
      (lp.segStart + j') (profLoopPrevIdx lp.segStart lp.segCount j')
      (profLoopNextIdx lp.segStart lp.segCount j')) (fun _ _ => by simp)
  unfold profRevHes; rw [list_getD_app_l _ _ default (by rw [hcapLen]; omega)]
  unfold profRevCapHes; simp only [hpart, show (0 : Nat) ≠ 1 by decide, ite_false]
  rw [list_getD_app_r _ _ default (by rw [h1]; omega) (by rw [h1, h2]; omega),
      h1, Nat.add_sub_cancel_left,
      loopRange_flatMap_getD loops segs.length hp
        (fun l' lp => (List.range lp.segCount).map fun j' => profRevEndCapHe rev segs l'
          (lp.segStart + j') (profLoopPrevIdx lp.segStart lp.segCount j')
          (profLoopNextIdx lp.segStart lp.segCount j')) (fun _ _ => by simp) hl hj,
      list_getD_eq _ _ (by simp; exact hj)]
  simp
private theorem profRevBandIdx_lt {loops : List ProfLoopModel} {segs : List ProfSegModel}
    {rev : ProfRevolveParamsModel} (hp : profLoopsPartition loops 0 segs.length)
    {s k off : Nat} (hs : s < segs.length) (hk : k < profRevNumSectors rev)
    (hoff : off < profRevSegHeCnt (segs.getD s default)) :
    profRevSegHeBase rev segs s + k * profRevSegHeCnt (segs.getD s default) + off <
      (profRevHes loops segs rev).length := by
  rw [profRevHes_length hp rev]; unfold profRevSegHeBase profRevCounts; dsimp only
  have hm := profRevPref_mono_h (profRevNumSectors rev) segs (s + 1) segs.length (by omega)
  have hstep : profRevHePrefix (profRevNumSectors rev) segs (s + 1) =
      profRevHePrefix (profRevNumSectors rev) segs s +
      profRevNumSectors rev * profRevSegHeCnt (segs.getD s default) := rfl
  have h2 := Nat.mul_le_mul_right (profRevSegHeCnt (segs.getD s default))
    (show k + 1 ≤ profRevNumSectors rev by omega)
  rw [Nat.add_mul, Nat.one_mul] at h2; omega
private theorem profRevBandIdx_ne_seg {segs : List ProfSegModel} {rev : ProfRevolveParamsModel}
    {s1 s2 k1 k2 o1 o2 : Nat} (hne : s1 ≠ s2)
    (hk1 : k1 < profRevNumSectors rev) (hk2 : k2 < profRevNumSectors rev)
    (ho1 : o1 < profRevSegHeCnt (segs.getD s1 default))
    (ho2 : o2 < profRevSegHeCnt (segs.getD s2 default)) :
    profRevSegHeBase rev segs s1 + k1 * profRevSegHeCnt (segs.getD s1 default) + o1 ≠
    profRevSegHeBase rev segs s2 + k2 * profRevSegHeCnt (segs.getD s2 default) + o2 := by
  unfold profRevSegHeBase; dsimp only
  have h1 := Nat.mul_le_mul_right (profRevSegHeCnt (segs.getD s1 default)) (show k1 +
    1 ≤ profRevNumSectors rev by omega)
  have h2 := Nat.mul_le_mul_right (profRevSegHeCnt (segs.getD s2 default)) (show k2 +
    1 ≤ profRevNumSectors rev by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1 h2
  by_cases hlt : s1 < s2
  · have := profRevPref_mono_h (profRevNumSectors rev) segs (s1 + 1) s2 (by omega)
    have hs : profRevHePrefix (profRevNumSectors rev) segs (s1 + 1) =
        profRevHePrefix (profRevNumSectors rev) segs s1 +
        profRevNumSectors rev * profRevSegHeCnt (segs.getD s1 default) := rfl
    omega
  · have := profRevPref_mono_h (profRevNumSectors rev) segs (s2 + 1) s1 (by omega)
    have hs : profRevHePrefix (profRevNumSectors rev) segs (s2 + 1) =
        profRevHePrefix (profRevNumSectors rev) segs s2 +
        profRevNumSectors rev * profRevSegHeCnt (segs.getD s2 default) := rfl
    omega
private theorem profRevHes_getD_band {loops : List ProfLoopModel} {segs : List ProfSegModel}
    {rev : ProfRevolveParamsModel} (hp : profLoopsPartition loops 0 segs.length)
    {l : Nat} (hl : l < loops.length) {j : Nat} (hj : j < (loops[l]'hl).segCount)
    {k : Nat} (hk : k < profRevNumSectors rev)
    {off : Nat} (hoff : off < profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default)) :
    (profRevHes loops segs rev).getD
      (profRevSegHeBase rev segs ((loops[l]'hl).segStart + j) +
        k * profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) + off) default =
      (profRevBandSectorHes rev segs ((loops[l]'hl).segStart + j)
        (profLoopPrevIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j)
        (profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j) k
        (profRevBandFaceId rev segs ((loops[l]'hl).segStart + j) k)).getD off default := by
  have hge := profLoopsPartition_getElem loops 0 segs.length hp l hl
  simp only [Nat.zero_add] at hge
  have hcapLen := profRevCapHes_length hp rev; have hbandLen := profRevBandHes_length hp rev
  have hkOff : k * profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) + off <
      profRevNumSectors rev * profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) := by
    have h1 := Nat.mul_le_mul_right (profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart +
      j) default))
      (show k + 1 ≤ profRevNumSectors rev by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hmonoS := profRevPref_mono_h (profRevNumSectors rev) segs
    ((loops[l]'hl).segStart + j + 1) segs.length (by omega)
  have hstepS : profRevHePrefix (profRevNumSectors rev) segs ((loops[l]'hl).segStart + j + 1) =
      profRevHePrefix (profRevNumSectors rev) segs ((loops[l]'hl).segStart + j) +
      profRevNumSectors rev * profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) :=
        rfl
  unfold profRevHes profRevSegHeBase; dsimp only
  rw [list_getD_app_r _ _ default (by rw [hcapLen]; omega) (by rw [hcapLen, hbandLen]; omega),
      show (if rev.full360 = 1 then 0 else 2 * segs.length) +
        profRevHePrefix (profRevNumSectors rev) segs ((loops[l]'hl).segStart + j) +
        k * profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) + off -
        (profRevCapHes loops segs rev).length =
        profRevHePrefix (profRevNumSectors rev) segs ((loops[l]'hl).segStart + j) +
        k * profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) + off by
          rw [hcapLen]; omega]
  unfold profRevBandHes; dsimp only
  have hPrefLoop : ((loops.take l).map fun lp' =>
      ((List.range lp'.segCount).flatMap fun j' => let s' := lp'.segStart + j'
        (List.range (profRevNumSectors rev)).flatMap fun k' => profRevBandSectorHes rev segs s'
          (profLoopPrevIdx lp'.segStart lp'.segCount j') (profLoopNextIdx lp'.segStart
            lp'.segCount j')
          k' (profRevBandFaceId rev segs s' k')).length).sum =
      profRevHePrefix (profRevNumSectors rev) segs (loops[l]'hl).segStart := by
    have hrec : ∀ n, n ≤ loops.length →
        ((loops.take n).map fun lp' => ((List.range lp'.segCount).flatMap fun j' =>
          let s' := lp'.segStart + j'
          (List.range (profRevNumSectors rev)).flatMap fun k' => profRevBandSectorHes rev segs s'
            (profLoopPrevIdx lp'.segStart lp'.segCount j') (profLoopNextIdx lp'.segStart
              lp'.segCount j')
            k' (profRevBandFaceId rev segs s' k')).length).sum =
        profRevHePrefix (profRevNumSectors rev) segs ((loops.take n).map
          ProfLoopModel.segCount).sum := by
      intro n hn; induction n with
      | zero => simp [profRevHePrefix]
      | succ n ih =>
        have hn' : n < loops.length := by omega
        have hgn := profLoopsPartition_getElem loops 0 segs.length hp n hn'
        simp only [Nat.zero_add] at hgn
        rw [List.take_succ_eq_append_getElem hn', List.map_append, List.sum_append,
            List.map_singleton, List.sum_singleton, ih (by omega), List.map_append, List.sum_append,
            List.map_singleton, List.sum_singleton, ← hgn.2.2, profRevBandHes_range_len]
        have hm := profRevPref_mono_h (profRevNumSectors rev) segs (loops[n]'hn').segStart
          ((loops[n]'hn').segStart + (loops[n]'hn').segCount) (by omega)
        omega
    have := hrec l (by omega); rwa [← hge.2.2] at this
  have hmonoLp := profRevPref_mono_h (profRevNumSectors rev) segs
    (loops[l]'hl).segStart ((loops[l]'hl).segStart + j) (by omega)
  have hmonoEnd := profRevPref_mono_h (profRevNumSectors rev) segs
    ((loops[l]'hl).segStart + j + 1) ((loops[l]'hl).segStart + (loops[l]'hl).segCount) (by omega)
  rw [show profRevHePrefix (profRevNumSectors rev) segs ((loops[l]'hl).segStart + j) +
      k * profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) + off =
      profRevHePrefix (profRevNumSectors rev) segs (loops[l]'hl).segStart +
      (profRevHePrefix (profRevNumSectors rev) segs ((loops[l]'hl).segStart + j) -
        profRevHePrefix (profRevNumSectors rev) segs (loops[l]'hl).segStart +
        k * profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) + off) by omega]
  have hp1 := flatMap_getD_part loops
    (fun lp' => (List.range lp'.segCount).flatMap fun j' => let s' := lp'.segStart + j'
      (List.range (profRevNumSectors rev)).flatMap fun k' => profRevBandSectorHes rev segs s'
        (profLoopPrevIdx lp'.segStart lp'.segCount j') (profLoopNextIdx lp'.segStart lp'.segCount
          j')
        k' (profRevBandFaceId rev segs s' k'))
    l hl (profRevHePrefix (profRevNumSectors rev) segs ((loops[l]'hl).segStart + j) -
      profRevHePrefix (profRevNumSectors rev) segs (loops[l]'hl).segStart +
      k * profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) + off)
    (by rw [profRevBandHes_range_len]; omega)
  rw [hPrefLoop] at hp1; rw [hp1]
  have hPrefSeg : (((List.range (loops[l]'hl).segCount).take j).map fun j' =>
      ((List.range (profRevNumSectors rev)).flatMap fun k' =>
        profRevBandSectorHes rev segs ((loops[l]'hl).segStart + j')
          (profLoopPrevIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j')
          (profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j')
          k' (profRevBandFaceId rev segs ((loops[l]'hl).segStart + j') k')).length).sum =
      profRevHePrefix (profRevNumSectors rev) segs ((loops[l]'hl).segStart + j) -
      profRevHePrefix (profRevNumSectors rev) segs (loops[l]'hl).segStart := by
    rw [range_take_eq (Nat.le_of_lt hj), ← flatMap_length_sum, profRevBandHes_range_len]
  rw [show profRevHePrefix (profRevNumSectors rev) segs ((loops[l]'hl).segStart + j) -
      profRevHePrefix (profRevNumSectors rev) segs (loops[l]'hl).segStart +
      k * profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) + off =
      (profRevHePrefix (profRevNumSectors rev) segs ((loops[l]'hl).segStart + j) -
        profRevHePrefix (profRevNumSectors rev) segs (loops[l]'hl).segStart) +
      (k * profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) + off) by omega]
  have hp2 := flatMap_getD_part (List.range (loops[l]'hl).segCount)
    (fun j' => (List.range (profRevNumSectors rev)).flatMap fun k' =>
      profRevBandSectorHes rev segs ((loops[l]'hl).segStart + j')
        (profLoopPrevIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j')
        (profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j')
        k' (profRevBandFaceId rev segs ((loops[l]'hl).segStart + j') k'))
    j (by simpa using hj)
    (k * profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) + off)
    (by simp only [List.getElem_range, profRevBandSeg_len]; exact hkOff)
  rw [hPrefSeg] at hp2; rw [hp2]; simp only [List.getElem_range]
  exact range_flatMap_const_getD (profRevNumSectors rev)
    (profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default)) _
    (fun _ _ => profRevBandSectorHes_len rev segs _ _ _ _ _) hk hoff
private theorem profRevHePrefix_locate (nSec : Nat) (segs : List ProfSegModel) :
    ∀ (m idx : Nat), idx < profRevHePrefix nSec segs m →
      ∃ s < m, 0 < profRevSegHeCnt (segs.getD s default) ∧
        profRevHePrefix nSec segs s ≤ idx ∧
        idx < profRevHePrefix nSec segs s + nSec * profRevSegHeCnt (segs.getD s default)
  | 0, _, h => by simp [profRevHePrefix] at h
  | m + 1, idx, h => by
    simp only [profRevHePrefix] at h
    by_cases hlt : idx < profRevHePrefix nSec segs m
    · obtain ⟨s, hs, h1, h2, h3⟩ := profRevHePrefix_locate nSec segs m idx hlt
      exact ⟨s, by omega, h1, h2, h3⟩
    · refine ⟨m, by omega, ?_, by omega, h⟩
      by_cases h0 : profRevSegHeCnt (segs.getD m default) = 0
      · rw [h0, Nat.mul_zero, Nat.add_zero] at h; omega
      · omega
private theorem profRevVertAt_bounds {nSt : Nat} (_hnSt : 1 ≤ nSt) (segs : List ProfSegModel)
    {s st : Nat} (hs : s < segs.length) (hst : st < nSt) :
    profRevVertPrefix nSt segs s ≤ profRevVertAt nSt segs s st ∧
    profRevVertAt nSt segs s st < profRevVertPrefix nSt segs (s + 1) ∧
    profRevVertAt nSt segs s st < profRevVertPrefix nSt segs segs.length := by
  have hmono := profRevPref_mono_v nSt segs (s + 1) segs.length (by omega)
  have hstep : profRevVertPrefix nSt segs (s + 1) =
      profRevVertPrefix nSt segs s + profRevVertStride nSt (segs.getD s default) := rfl
  unfold profRevVertAt profRevVertStride at *
  by_cases hz : (segs.getD s default).x0 = 0 <;> simp only [hz, ite_true,
    ite_false] at hstep ⊢ <;> omega
private theorem profRevVertAt_ne_seg {nSt : Nat} (hnSt : 1 ≤ nSt) (segs : List ProfSegModel)
    {s1 s2 st1 st2 : Nat} (hs1 : s1 < segs.length) (hs2 : s2 < segs.length)
    (hst1 : st1 < nSt) (hst2 : st2 < nSt) (hne : s1 ≠ s2) :
    profRevVertAt nSt segs s1 st1 ≠ profRevVertAt nSt segs s2 st2 := by
  have hb1 := profRevVertAt_bounds hnSt segs hs1 hst1
  have hb2 := profRevVertAt_bounds hnSt segs hs2 hst2
  by_cases hlt : s1 < s2
  · have := profRevPref_mono_v nSt segs (s1 + 1) s2 (by omega); omega
  · have := profRevPref_mono_v nSt segs (s2 + 1) s1 (by omega); omega
private theorem profRevBandFaceId_lt {rev : ProfRevolveParamsModel} {segs : List ProfSegModel}
    {s k : Nat} (hs : s < segs.length) (hact : profRevSegActive (segs.getD s default) = 1)
    (hk : k < profRevNumSectors rev) (nLoops : Nat) :
    profRevBandFaceId rev segs s k < (profRevCounts nLoops segs rev).nFaces := by
  unfold profRevBandFaceId profRevCounts; dsimp only
  have hmono := profRevPref_mono_a segs (s + 1) segs.length (by omega)
  have hstep : profRevActivePrefix segs (s + 1) = profRevActivePrefix segs s + 1 := by
    change profRevActivePrefix segs s + profRevSegActive (segs.getD s default) = _; omega
  have hmul : (profRevActivePrefix segs s + 1) * profRevNumSectors rev ≤
      profRevNumSectors rev * profRevActivePrefix segs segs.length := by
    rw [Nat.mul_comm (profRevNumSectors rev)]; exact Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hmul; omega
/-- Shared evaluation of `e_left` (`hc - 1`), `e_right` (`rOff`), `e_bot` (`0`), and `e_top`
in `profRevBandSectorHes` (zero `simp` unfolding of `List.getD`). -/
private theorem profRevBandSec_left_eval (rev : ProfRevolveParamsModel) (segs : List ProfSegModel)
    (s sPrev sNext k fid : Nat) (hhc : 0 < profRevSegHeCnt (segs.getD s default)) :
    let hc := profRevSegHeCnt (segs.getD s default)
    let rOff := if (segs.getD s default).x0 = 0 then 0 else 1
    let nSec := profRevNumSectors rev
    let e := (profRevBandSectorHes rev segs s sPrev sNext k fid).getD (hc - 1) default
    e.v0 = profRevVertAt (profRevNumStations rev) segs sNext k ∧
    e.v1 = profRevVertAt (profRevNumStations rev) segs s k ∧
    e.twin = (if rev.full360 = 1 then profRevSegHeBase rev segs s + ((k + nSec - 1) % nSec) * hc +
      rOff
              else if 0 < k then profRevSegHeBase rev segs s + (k - 1) * hc + rOff else s) := by
  dsimp only; unfold profRevBandSectorHes
  simp only [show profRevSegHeCnt (segs.getD s default) ≠ 0 by omega, ite_false]
  unfold profRevSegHeCnt at hhc ⊢
  by_cases a : (segs.getD s default).x0 = 0 <;> by_cases b : (segs.getD s default).x1 = 0
  · simp only [a, b, and_self, ite_true] at hhc; omega
  · simp only [a, b, ne_eq, false_and, true_or, ite_true, ite_false, not_true_eq_false]
    exact ⟨rfl, rfl, rfl⟩
  · simp only [a, b, ne_eq, and_false, or_true, ite_true, ite_false, not_true_eq_false]
    exact ⟨rfl, rfl, rfl⟩
  · simp only [a, b, ne_eq, and_self, or_self, ite_false, not_false_eq_true, ite_true,
      List.getD_cons_succ, List.getD_cons_zero, show (4 : Nat) - 1 = 3 from rfl]
private theorem profRevBandSec_right_eval (rev : ProfRevolveParamsModel) (segs : List ProfSegModel)
    (s sPrev sNext k fid : Nat) (hhc : 0 < profRevSegHeCnt (segs.getD s default))
    (hLink : (segs.getD s default).x1 = (segs.getD sNext default).x0) :
    let hc := profRevSegHeCnt (segs.getD s default)
    let rOff := if (segs.getD s default).x0 = 0 then 0 else 1
    let nSec := profRevNumSectors rev
    let kNext := if rev.full360 = 1 then (k + 1) % nSec else k + 1
    let e := (profRevBandSectorHes rev segs s sPrev sNext k fid).getD rOff default
    e.v0 = profRevVertAt (profRevNumStations rev) segs s kNext ∧
    e.v1 = profRevVertAt (profRevNumStations rev) segs sNext kNext ∧
    e.twin = (if rev.full360 = 1 then profRevSegHeBase rev segs s + ((k + 1) % nSec) * hc + (hc - 1)
              else if k + 1 < nSec then profRevSegHeBase rev segs s + (k + 1) * hc + (hc - 1)
              else segs.length + s) := by
  have hPA : (segs.getD s default).x0 = 0 →
      profRevVertAt (profRevNumStations rev) segs s k =
      profRevVertAt (profRevNumStations rev) segs s
        (if rev.full360 = 1 then (k + 1) % profRevNumSectors rev else k + 1) := by
    intro hz; unfold profRevVertAt; simp only [hz, ite_true]
  have hPB : (segs.getD s default).x1 = 0 →
      profRevVertAt (profRevNumStations rev) segs sNext k =
      profRevVertAt (profRevNumStations rev) segs sNext
        (if rev.full360 = 1 then (k + 1) % profRevNumSectors rev else k + 1) := by
    intro hz; unfold profRevVertAt; simp only [← hLink, hz, ite_true]
  dsimp only; unfold profRevBandSectorHes
  simp only [show profRevSegHeCnt (segs.getD s default) ≠ 0 by omega, ite_false]
  unfold profRevSegHeCnt at hhc ⊢
  by_cases a : (segs.getD s default).x0 = 0 <;> by_cases b : (segs.getD s default).x1 = 0
  · simp only [a, b, and_self, ite_true] at hhc; omega
  · simp only [a, b, ne_eq, false_and, true_or, ite_true, ite_false, not_true_eq_false,
      List.getD_cons_zero]
    exact ⟨hPA a, trivial, trivial⟩
  · simp only [a, b, ne_eq, and_false, or_true, ite_true, ite_false, not_true_eq_false,
      List.getD_cons_succ, List.getD_cons_zero]
    exact ⟨trivial, hPB b, trivial⟩
  · simp only [a, b, ne_eq, and_self, or_self, ite_false, not_false_eq_true, ite_true,
      List.getD_cons_succ, List.getD_cons_zero]
private theorem profRevBandSec_top_eval (rev : ProfRevolveParamsModel) (segs : List ProfSegModel)
    (s sPrev sNext k fid : Nat) (hr1 : (segs.getD s default).x1 ≠ 0) :
    let topOff := if (segs.getD s default).x0 = 0 then 1 else 2
    let nSec := profRevNumSectors rev
    let kNext := if rev.full360 = 1 then (k + 1) % nSec else k + 1
    let e := (profRevBandSectorHes rev segs s sPrev sNext k fid).getD topOff default
    e.v0 = profRevVertAt (profRevNumStations rev) segs sNext kNext ∧
    e.v1 = profRevVertAt (profRevNumStations rev) segs sNext k ∧
    e.twin = profRevSegHeBase rev segs sNext + k * profRevSegHeCnt (segs.getD sNext default) := by
  dsimp only; unfold profRevBandSectorHes profRevSegHeCnt
  by_cases a : (segs.getD s default).x0 = 0
  · simp only [a, hr1, ne_eq, and_false, true_or, ite_true, ite_false, not_true_eq_false,
      show (3 : Nat) ≠ 0 by decide]; exact ⟨rfl, rfl, rfl⟩
  · simp only [a, hr1, ne_eq, and_self, or_self, ite_false, not_false_eq_true, ite_true,
      show (4 : Nat) ≠ 0 by decide, List.getD_cons_succ, List.getD_cons_zero]
private theorem profRevBandSec_bot_eval (rev : ProfRevolveParamsModel) (segs : List ProfSegModel)
    (s sPrev sNext k fid : Nat) (hr0 : (segs.getD s default).x0 ≠ 0) :
    let nSec := profRevNumSectors rev
    let kNext := if rev.full360 = 1 then (k + 1) % nSec else k + 1
    let topOffP := if (segs.getD sPrev default).x0 = 0 then 1 else 2
    let e := (profRevBandSectorHes rev segs s sPrev sNext k fid).getD 0 default
    e.v0 = profRevVertAt (profRevNumStations rev) segs s k ∧
    e.v1 = profRevVertAt (profRevNumStations rev) segs s kNext ∧
    e.twin = profRevSegHeBase rev segs sPrev + k * profRevSegHeCnt (segs.getD sPrev default) +
      topOffP := by
  dsimp only; unfold profRevBandSectorHes profRevSegHeCnt
  by_cases b : (segs.getD s default).x1 = 0
  · simp only [hr0, b, ne_eq, false_and, or_true, ite_true, ite_false, not_true_eq_false, and_false,
      show (3 : Nat) ≠ 0 by decide, List.getD_cons_zero]; exact ⟨trivial, trivial, trivial⟩
  · simp only [hr0, b, ne_eq, and_self, or_self, ite_false, not_false_eq_true, ite_true,
      show (4 : Nat) ≠ 0 by decide, List.getD_cons_zero]
private def ProfHeOkAt (nVerts nFaces : Nat) (hes : List ProfHeModel) (i : Nat) : Prop :=
  let e := hes.getD i default
  e.v0 < nVerts ∧ e.v1 < nVerts ∧ e.v0 ≠ e.v1 ∧ e.face < nFaces ∧
  e.twin < hes.length ∧ e.twin ≠ i ∧ e.next < hes.length ∧ e.next ≠ i ∧
  e.prev < hes.length ∧ e.prev ≠ i ∧
  (hes.getD e.twin default).twin = i ∧ (hes.getD e.twin default).v0 = e.v1 ∧
  (hes.getD e.twin default).v1 = e.v0 ∧ (hes.getD e.next default).prev = i ∧
  (hes.getD e.prev default).next = i ∧ (hes.getD e.next default).v0 = e.v1 ∧
  (hes.getD e.next default).face = e.face
private theorem profRev_startCap_ok {loops : List ProfLoopModel} {segs : List ProfSegModel}
    {rev : ProfRevolveParamsModel} (hwf : ProfInputWf 1 loops segs)
    (hrev : ProfRevolveParamsWf rev) (hf0 : rev.full360 = 0) {i : Nat} (hi : i < segs.length) :
    ProfHeOkAt (profRevCounts loops.length segs rev).nVerts
      (profRevCounts loops.length segs rev).nFaces (profRevHes loops segs rev) i := by
  have hPart := hwf.2.2.2.2.2.1; have hLoops := hwf.2.2.2.2.2.2
  have hSec := profRevNumSectors_pos hrev; have hStEq := hSec.2.2.2 hf0
  have hLen := profRevHes_length hPart rev
  obtain ⟨l, hl, j, hj, hs⟩ :=
    profLoopsPartition_locate loops 0 segs.length hPart i (Nat.zero_le _) hi
  have hGe := profLoopsPartition_getElem loops 0 segs.length hPart l hl
  have hLpWf := (hLoops l hl).2.2
  have hInv := profLoopPrevNext_inv (loops[l]'hl).segStart hLpWf.2.2.2.1 hj; dsimp only at hInv
  have hCur := profRevHes_getD_startCap hPart hf0 hl hj
  have hNx := profRevHes_getD_startCap hPart hf0 hl
    (j := profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j -
      (loops[l]'hl).segStart) (by omega)
  have hPv := profRevHes_getD_startCap hPart hf0 hl
    (j := profLoopPrevIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j -
      (loops[l]'hl).segStart) (by omega)
  rw [Nat.add_sub_cancel' hInv.1] at hNx; rw [Nat.add_sub_cancel' hInv.2.2.2.1] at hPv
  have hnSt1 : 1 ≤ profRevNumStations rev := by omega
  have hV0B := profRevVertAt_bounds hnSt1 segs (s := (loops[l]'hl).segStart + j) (by omega) (st :=
    0) (by omega)
  have hV1B := profRevVertAt_bounds hnSt1 segs (s :=
    profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j) (by omega) (st := 0) (by omega)
  have hVNe := profRevVertAt_ne_seg hnSt1 segs (s1 := (loops[l]'hl).segStart + j)
    (s2 := profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j)
    (st1 := 0) (st2 := 0) (by omega) (by omega) (by omega) (by omega) (Ne.symm hInv.2.2.1)
  have hF0 : 0 < (profRevCounts loops.length segs rev).nFaces := by
    unfold profRevCounts; dsimp only
    simp only [hf0, show (0 : Nat) ≠ 1 by decide, ite_false]; omega
  have h2M : 2 * segs.length ≤ (profRevHes loops segs rev).length := by
    rw [hLen]; unfold profRevCounts; dsimp only
    simp only [hf0, show (0 : Nat) ≠ 1 by decide, ite_false]; omega
  unfold ProfHeOkAt; dsimp only; rw [hs, hCur]
  by_cases hhc0 : profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) = 0
  · have hEnd := profRevHes_getD_endCap hPart hf0 hl hj
    have hrz : (segs.getD ((loops[l]'hl).segStart + j) default).x0 = 0 ∧
        (segs.getD ((loops[l]'hl).segStart + j) default).x1 = 0 := by
      unfold profRevSegHeCnt at hhc0
      by_cases a : (segs.getD ((loops[l]'hl).segStart + j) default).x0 = 0 <;>
      by_cases b : (segs.getD ((loops[l]'hl).segStart + j) default).x1 = 0 <;>
      simp only [a, b, and_self, and_false, false_and, or_self, or_true, true_or, ite_true,
        ite_false] at hhc0 <;>
      first | exact ⟨a, b⟩ | omega
    have hr1z : (segs.getD (profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j)
      default).x0 = 0 := by
      have hch := (hLpWf.2.2.2.2.2.2.1 j hj).2.1; omega
    simp only [profRevStartCapHe, hhc0, ite_true, hEnd, hNx, hPv, profRevEndCapHe]
    exact ⟨hV0B.2.2, hV1B.2.2, hVNe, hF0, by omega, by omega, by omega, by omega, by omega, by
      omega,
           trivial, by unfold profRevVertAt; simp only [hr1z, ite_true],
           by unfold profRevVertAt; simp only [hrz.1, ite_true],
           hInv.2.2.2.2.2.2.1, hInv.2.2.2.2.2.2.2, trivial, trivial⟩
  · have hhcPos : 0 < profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) := by omega
    have hTw := profRevHes_getD_band (rev := rev) hPart hl hj (k := 0) (by omega)
      (off := profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) - 1) (by omega)
    rw [Nat.zero_mul, Nat.add_zero] at hTw
    have hBnd := profRevBandIdx_lt (rev := rev) hPart (s := (loops[l]'hl).segStart +
      j) (by omega) (k := 0)
      (by omega) (off := profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart +
        j) default) - 1) (by omega)
    rw [Nat.zero_mul, Nat.add_zero] at hBnd
    have hEv := profRevBandSec_left_eval rev segs ((loops[l]'hl).segStart + j)
      (profLoopPrevIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j)
      (profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j)
      0 (profRevBandFaceId rev segs ((loops[l]'hl).segStart + j) 0) hhcPos
    dsimp only at hEv
    simp only [hf0, show (0 : Nat) ≠ 1 by decide, Nat.not_lt_zero, ite_false] at hEv
    simp only [profRevStartCapHe, hhc0, ite_false, hNx, hPv, hTw]
    exact ⟨hV0B.2.2, hV1B.2.2, hVNe, hF0, hBnd,
           by unfold profRevSegHeBase; simp only [hf0, Nat.zero_ne_one, ite_false]; omega,
           by omega, by omega, by omega, by omega,
           hEv.2.2, hEv.1, hEv.2.1, hInv.2.2.2.2.2.2.1, hInv.2.2.2.2.2.2.2, trivial, trivial⟩
private theorem profRev_endCap_ok {loops : List ProfLoopModel} {segs : List ProfSegModel}
    {rev : ProfRevolveParamsModel} (hwf : ProfInputWf 1 loops segs)
    (hrev : ProfRevolveParamsWf rev) (hf0 : rev.full360 = 0) {s : Nat} (hsLt : s < segs.length) :
    ProfHeOkAt (profRevCounts loops.length segs rev).nVerts
      (profRevCounts loops.length segs rev).nFaces (profRevHes loops segs rev) (segs.length + s) :=
        by
  have hPart := hwf.2.2.2.2.2.1; have hLoops := hwf.2.2.2.2.2.2
  have hSec := profRevNumSectors_pos hrev; have hStEq := hSec.2.2.2 hf0
  have hLen := profRevHes_length hPart rev
  obtain ⟨l, hl, j, hj, hs⟩ :=
    profLoopsPartition_locate loops 0 segs.length hPart s (Nat.zero_le _) hsLt
  have hGe := profLoopsPartition_getElem loops 0 segs.length hPart l hl
  have hLpWf := (hLoops l hl).2.2
  have hInv := profLoopPrevNext_inv (loops[l]'hl).segStart hLpWf.2.2.2.1 hj; dsimp only at hInv
  have hCur := profRevHes_getD_endCap hPart hf0 hl hj
  have hNx := profRevHes_getD_endCap hPart hf0 hl
    (j := profLoopPrevIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j -
      (loops[l]'hl).segStart) (by omega)
  have hPv := profRevHes_getD_endCap hPart hf0 hl
    (j := profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j -
      (loops[l]'hl).segStart) (by omega)
  rw [Nat.add_sub_cancel' hInv.2.2.2.1] at hNx; rw [Nat.add_sub_cancel' hInv.1] at hPv
  have hnSt1 : 1 ≤ profRevNumStations rev := by omega
  have hV0B := profRevVertAt_bounds hnSt1 segs (s :=
    profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j) (by omega) (st :=
      profRevNumSectors rev) (by omega)
  have hV1B := profRevVertAt_bounds hnSt1 segs (s := (loops[l]'hl).segStart + j) (by omega) (st :=
    profRevNumSectors rev) (by omega)
  have hVNe := profRevVertAt_ne_seg hnSt1 segs
    (s1 := profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j)
    (s2 := (loops[l]'hl).segStart + j) (st1 := profRevNumSectors rev) (st2 := profRevNumSectors rev)
    (by omega) (by omega) (by omega) (by omega) hInv.2.2.1
  have hF1 : 1 < (profRevCounts loops.length segs rev).nFaces := by
    unfold profRevCounts; dsimp only
    simp only [hf0, show (0 : Nat) ≠ 1 by decide, ite_false]; omega
  have h2M : 2 * segs.length ≤ (profRevHes loops segs rev).length := by
    rw [hLen]; unfold profRevCounts; dsimp only
    simp only [hf0, show (0 : Nat) ≠ 1 by decide, ite_false]; omega
  have hLink := (hLpWf.2.2.2.2.2.2.1 j hj).2.1
  unfold ProfHeOkAt; dsimp only; rw [hs, hCur]
  by_cases hhc0 : profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) = 0
  · have hStart := profRevHes_getD_startCap hPart hf0 hl hj
    have hrz : (segs.getD ((loops[l]'hl).segStart + j) default).x0 = 0 ∧
        (segs.getD ((loops[l]'hl).segStart + j) default).x1 = 0 := by
      unfold profRevSegHeCnt at hhc0
      by_cases a : (segs.getD ((loops[l]'hl).segStart + j) default).x0 = 0 <;>
      by_cases b : (segs.getD ((loops[l]'hl).segStart + j) default).x1 = 0 <;>
      simp only [a, b, and_self, and_false, false_and, or_self, or_true, true_or, ite_true,
        ite_false] at hhc0 <;>
      first | exact ⟨a, b⟩ | omega
    simp only [profRevEndCapHe, hhc0, ite_true, hStart, hNx, hPv, profRevStartCapHe]
    exact ⟨hV0B.2.2, hV1B.2.2, hVNe, hF1, by omega, by omega, by omega, by omega, by omega, by
      omega,
           trivial, by unfold profRevVertAt; simp only [hrz.1, ite_true],
           by unfold profRevVertAt; simp only [← hLink, hrz.2, ite_true],
           by congr 1; exact hInv.2.2.2.2.2.2.2, by congr 1; exact hInv.2.2.2.2.2.2.1,
           by rw [hInv.2.2.2.2.2.2.2], trivial⟩
  · have hhcPos : 0 < profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) := by omega
    have hROffLt : (if (segs.getD ((loops[l]'hl).segStart + j) default).x0 = 0 then 0 else 1) <
        profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) := by
      unfold profRevSegHeCnt at hhcPos ⊢
      by_cases a : (segs.getD ((loops[l]'hl).segStart + j) default).x0 = 0 <;>
      by_cases b : (segs.getD ((loops[l]'hl).segStart + j) default).x1 = 0 <;>
      simp only [a, b, and_self, and_false, false_and, or_self, or_true, true_or, ite_true,
        ite_false] at hhcPos ⊢ <;> omega
    have hTw := profRevHes_getD_band (rev := rev) hPart hl hj (k :=
      profRevNumSectors rev - 1) (by omega) hROffLt
    have hBnd := profRevBandIdx_lt (rev := rev) hPart (s := (loops[l]'hl).segStart + j) (by omega)
      (k := profRevNumSectors rev - 1) (by omega) hROffLt
    have hEv := profRevBandSec_right_eval rev segs ((loops[l]'hl).segStart + j)
      (profLoopPrevIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j)
      (profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j)
      (profRevNumSectors rev - 1)
      (profRevBandFaceId rev segs ((loops[l]'hl).segStart +
        j) (profRevNumSectors rev - 1)) hhcPos hLink
    dsimp only at hEv
    simp only [hf0, show (0 : Nat) ≠ 1 by decide, Nat.sub_add_cancel hSec.1,
      Nat.lt_irrefl, ite_false] at hEv
    simp only [profRevEndCapHe, hhc0, ite_false, hNx, hPv, hTw]
    exact ⟨hV0B.2.2, hV1B.2.2, hVNe, hF1, hBnd,
           by unfold profRevSegHeBase; simp only [hf0, show (0 : Nat) ≠ 1 by decide,
             ite_false]; omega,
           by omega, by omega, by omega, by omega, hEv.2.2, hEv.1, hEv.2.1,
           by congr 1; exact hInv.2.2.2.2.2.2.2, by congr 1; exact hInv.2.2.2.2.2.2.1,
           by rw [hInv.2.2.2.2.2.2.2], trivial⟩
private theorem profRev_band_twRight {loops : List ProfLoopModel} {segs : List ProfSegModel}
    {rev : ProfRevolveParamsModel} (hwf : ProfInputWf 1 loops segs)
    (hrev : ProfRevolveParamsWf rev) {l : Nat} (hl : l < loops.length)
    {j : Nat} (hj : j < (loops[l]'hl).segCount) {k : Nat} (hk : k < profRevNumSectors rev)
    (hhcPos : 0 < profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default)) :
    let s := (loops[l]'hl).segStart + j
    let sNext := profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j
    let hc := profRevSegHeCnt (segs.getD s default)
    let rOff := if (segs.getD s default).x0 = 0 then 0 else 1
    let nSec := profRevNumSectors rev
    let kNext := if rev.full360 = 1 then (k + 1) % nSec else k + 1
    let twR := if rev.full360 = 1 then profRevSegHeBase rev segs s + ((k + 1) % nSec) * hc +
      (hc - 1)
      else if k + 1 < nSec then profRevSegHeBase rev segs s + (k + 1) * hc +
        (hc - 1) else segs.length + s
    twR < (profRevHes loops segs rev).length ∧ twR ≠ profRevSegHeBase rev segs s + k * hc + rOff ∧
    ((profRevHes loops segs rev).getD twR default).twin = profRevSegHeBase rev segs s + k * hc +
      rOff ∧
    ((profRevHes loops segs rev).getD twR default).v0 =
      profRevVertAt (profRevNumStations rev) segs sNext kNext ∧
    ((profRevHes loops segs rev).getD twR default).v1 =
      profRevVertAt (profRevNumStations rev) segs s kNext := by
  have hPart := hwf.2.2.2.2.2.1; have hSec := profRevNumSectors_pos hrev
  have hLen := profRevHes_length hPart rev
  have hGe := profLoopsPartition_getElem loops 0 segs.length hPart l hl
  have hROffLt : (if (segs.getD ((loops[l]'hl).segStart + j) default).x0 = 0 then 0 else 1) <
      profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) := by
    unfold profRevSegHeCnt at hhcPos ⊢
    by_cases a : (segs.getD ((loops[l]'hl).segStart + j) default).x0 = 0 <;>
    by_cases b : (segs.getD ((loops[l]'hl).segStart + j) default).x1 = 0 <;>
    simp only [a, b, and_self, and_false, false_and, or_self, or_true, true_or, ite_true,
      ite_false] at hhcPos ⊢ <;> omega
  dsimp only
  by_cases hf : rev.full360 = 1
  · have h4 := (hSec.2.2.1 hf).1
    have hkN : (k + 1) % profRevNumSectors rev < profRevNumSectors rev := Nat.mod_lt _ (by omega)
    have hband := profRevHes_getD_band hPart hl hj hkN
      (off := profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) - 1) (by omega)
    have hBnd := profRevBandIdx_lt hPart (s := (loops[l]'hl).segStart + j) (by omega) hkN
      (off := profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) - 1) (by omega)
    have hEv := profRevBandSec_left_eval rev segs ((loops[l]'hl).segStart + j)
      (profLoopPrevIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j)
      (profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j)
      ((k + 1) % profRevNumSectors rev)
      (profRevBandFaceId rev segs ((loops[l]'hl).segStart + j) ((k +
        1) % profRevNumSectors rev)) hhcPos
    have hPrevK : ((k + 1) % profRevNumSectors rev + profRevNumSectors rev - 1) %
        profRevNumSectors rev = k := by rw [h4] at hk ⊢; omega
    dsimp only at hEv; simp only [hf, ite_true, hPrevK] at hEv; simp only [hf, ite_true, hband]
    refine ⟨hBnd, ?_, hEv.2.2, hEv.1, hEv.2.1⟩
    intro hEq
    have h1 : (k + 1) % profRevNumSectors rev *
        profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) +
        (profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) - 1) =
        k * profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) +
        (if (segs.getD ((loops[l]'hl).segStart + j) default).x0 = 0 then 0 else 1) := by omega
    have hd1 := Nat.add_mul_div_right (profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart +
      j) default) - 1)
      ((k + 1) % profRevNumSectors rev) hhcPos
    have hd2 := Nat.add_mul_div_right
      (if (segs.getD ((loops[l]'hl).segStart + j) default).x0 = 0 then 0 else 1) k hhcPos
    rw [Nat.add_comm] at hd1 hd2
    have hdiv0 : (profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) - 1) /
        profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) = 0 :=
      Nat.div_eq_of_lt (by omega)
    rw [hdiv0, Nat.zero_add] at hd1
    rw [Nat.div_eq_of_lt hROffLt, Nat.zero_add] at hd2
    have hdiv := congrArg (· / profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default)) h1
    rw [hd1, hd2] at hdiv; rw [h4] at hk hdiv; omega
  · have hf0 : rev.full360 = 0 := by rcases hrev with ⟨h, _⟩; omega
    by_cases hk1 : k + 1 < profRevNumSectors rev
    · have hband := profRevHes_getD_band hPart hl hj hk1
        (off := profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) - 1) (by omega)
      have hBnd := profRevBandIdx_lt hPart (s := (loops[l]'hl).segStart + j) (by omega) hk1
        (off := profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) - 1) (by omega)
      have hEv := profRevBandSec_left_eval rev segs ((loops[l]'hl).segStart + j)
        (profLoopPrevIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j)
        (profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j)
        (k + 1) (profRevBandFaceId rev segs ((loops[l]'hl).segStart + j) (k + 1)) hhcPos
      dsimp only at hEv
      simp only [hf, show 0 < k + 1 by omega, Nat.add_sub_cancel, ite_false, ite_true] at hEv
      simp only [hf, hk1, ite_false, ite_true, hband]
      exact ⟨hBnd, by rw [Nat.add_mul, Nat.one_mul]; omega, hEv.2.2, hEv.1, hEv.2.1⟩
    · have hEnd := profRevHes_getD_endCap hPart hf0 hl hj
      simp only [hf, hk1, ite_false, hEnd, profRevEndCapHe,
        show profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) ≠ 0 by omega]
      exact ⟨by rw [hLen]; unfold profRevCounts; dsimp only; simp only [hf0, show (0 : Nat) ≠ 1 by
        decide, ite_false]; omega,
             by unfold profRevSegHeBase; simp only [hf0, show (0 : Nat) ≠ 1 by decide,
               ite_false]; omega,
             by rw [show profRevNumSectors rev - 1 = k by omega],
             by congr 1; omega, by congr 1; omega⟩
private theorem profRev_band_twLeft {loops : List ProfLoopModel} {segs : List ProfSegModel}
    {rev : ProfRevolveParamsModel} (hwf : ProfInputWf 1 loops segs)
    (hrev : ProfRevolveParamsWf rev) {l : Nat} (hl : l < loops.length)
    {j : Nat} (hj : j < (loops[l]'hl).segCount) {k : Nat} (hk : k < profRevNumSectors rev)
    (hhcPos : 0 < profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default)) :
    let s := (loops[l]'hl).segStart + j
    let sNext := profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j
    let hc := profRevSegHeCnt (segs.getD s default)
    let rOff := if (segs.getD s default).x0 = 0 then 0 else 1
    let nSec := profRevNumSectors rev
    let twL := if rev.full360 = 1 then profRevSegHeBase rev segs s + ((k + nSec - 1) % nSec) * hc +
      rOff
      else if 0 < k then profRevSegHeBase rev segs s + (k - 1) * hc + rOff else s
    twL < (profRevHes loops segs rev).length ∧ twL ≠ profRevSegHeBase rev segs s + k * hc +
      (hc - 1) ∧
    ((profRevHes loops segs rev).getD twL default).twin = profRevSegHeBase rev segs s + k * hc +
      (hc - 1) ∧
    ((profRevHes loops segs rev).getD twL default).v0 =
      profRevVertAt (profRevNumStations rev) segs s k ∧
    ((profRevHes loops segs rev).getD twL default).v1 =
      profRevVertAt (profRevNumStations rev) segs sNext k := by
  have hPart := hwf.2.2.2.2.2.1; have hLoops := hwf.2.2.2.2.2.2
  have hSec := profRevNumSectors_pos hrev; have hLen := profRevHes_length hPart rev
  have hGe := profLoopsPartition_getElem loops 0 segs.length hPart l hl
  have hROffLt : (if (segs.getD ((loops[l]'hl).segStart + j) default).x0 = 0 then 0 else 1) <
      profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) := by
    unfold profRevSegHeCnt at hhcPos ⊢
    by_cases a : (segs.getD ((loops[l]'hl).segStart + j) default).x0 = 0 <;>
    by_cases b : (segs.getD ((loops[l]'hl).segStart + j) default).x1 = 0 <;>
    simp only [a, b, and_self, and_false, false_and, or_self, or_true, true_or, ite_true,
      ite_false] at hhcPos ⊢ <;> omega
  have hLink := ((hLoops l hl).2.2.2.2.2.2.2.2.1 j hj).2.1
  dsimp only
  by_cases hf : rev.full360 = 1
  · have h4 := (hSec.2.2.1 hf).1
    have hkP : (k + profRevNumSectors rev - 1) % profRevNumSectors rev < profRevNumSectors rev :=
      Nat.mod_lt _ (by omega)
    have hband := profRevHes_getD_band hPart hl hj hkP hROffLt
    have hBnd := profRevBandIdx_lt hPart (s := (loops[l]'hl).segStart + j) (by omega) hkP hROffLt
    have hEv := profRevBandSec_right_eval rev segs ((loops[l]'hl).segStart + j)
      (profLoopPrevIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j)
      (profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j)
      ((k + profRevNumSectors rev - 1) % profRevNumSectors rev)
      (profRevBandFaceId rev segs ((loops[l]'hl).segStart + j)
        ((k + profRevNumSectors rev - 1) % profRevNumSectors rev)) hhcPos hLink
    have hNK : ((k + profRevNumSectors rev - 1) % profRevNumSectors rev + 1) %
        profRevNumSectors rev = k := by rw [h4] at hk ⊢; omega
    dsimp only at hEv; simp only [hf, ite_true, hNK] at hEv; simp only [hf, ite_true, hband]
    refine ⟨hBnd, ?_, hEv.2.2, hEv.1, hEv.2.1⟩
    intro hEq
    have h1 : (k + profRevNumSectors rev - 1) % profRevNumSectors rev *
        profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) +
        (if (segs.getD ((loops[l]'hl).segStart + j) default).x0 = 0 then 0 else 1) =
        k * profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) +
        (profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) - 1) := by omega
    have hd1 := Nat.add_mul_div_right
      (if (segs.getD ((loops[l]'hl).segStart + j) default).x0 = 0 then 0 else 1)
      ((k + profRevNumSectors rev - 1) % profRevNumSectors rev) hhcPos
    have hd2 := Nat.add_mul_div_right (profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart +
      j) default) - 1)
      k hhcPos
    rw [Nat.add_comm] at hd1 hd2
    rw [Nat.div_eq_of_lt hROffLt, Nat.zero_add] at hd1
    have hdiv0 : (profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) - 1) /
        profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) = 0 :=
      Nat.div_eq_of_lt (by omega)
    rw [hdiv0, Nat.zero_add] at hd2
    have hdiv := congrArg (· / profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default)) h1
    rw [hd1, hd2] at hdiv; rw [h4] at hk hdiv; omega
  · have hf0 : rev.full360 = 0 := by rcases hrev with ⟨h, _⟩; omega
    by_cases hk0 : 0 < k
    · have hband := profRevHes_getD_band (rev := rev) hPart hl hj (k := k - 1) (by omega) hROffLt
      have hBnd := profRevBandIdx_lt (rev := rev) hPart (s := (loops[l]'hl).segStart + j) (by omega)
        (k := k - 1) (by omega) hROffLt
      have hEv := profRevBandSec_right_eval rev segs ((loops[l]'hl).segStart + j)
        (profLoopPrevIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j)
        (profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j) (k - 1)
        (profRevBandFaceId rev segs ((loops[l]'hl).segStart + j) (k - 1)) hhcPos hLink
      dsimp only at hEv
      simp only [hf, Nat.sub_add_cancel hk0, hk, ite_false, ite_true] at hEv
      simp only [hf, hk0, ite_false, ite_true, hband]
      have hmul : (k - 1) * profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) +
          profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) =
          k * profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) := by
        have hk1 : k - 1 + 1 = k := by omega
        calc (k - 1) * profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) +
              profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default)
            = (k - 1 + 1) * profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) := by
              rw [Nat.add_mul, Nat.one_mul]
          _ = k * profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) := by rw [hk1]
      exact ⟨hBnd, by omega, hEv.2.2, hEv.1, hEv.2.1⟩
    · have hStart := profRevHes_getD_startCap hPart hf0 hl hj
      have hkz : k = 0 := by omega
      subst hkz
      simp only [hf, Nat.not_lt_zero, ite_false, hStart, profRevStartCapHe,
        show profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) ≠ 0 by omega,
        Nat.zero_mul, Nat.add_zero]
      exact ⟨by rw [hLen]; unfold profRevCounts; dsimp only; simp only [hf0, show (0 : Nat) ≠ 1 by
        decide, ite_false]; omega,
             by unfold profRevSegHeBase; simp only [hf0, show (0 : Nat) ≠ 1 by decide,
               ite_false]; omega,
             trivial, trivial, trivial⟩
private theorem profRev_band_twBot {loops : List ProfLoopModel} {segs : List ProfSegModel}
    {rev : ProfRevolveParamsModel} (hwf : ProfInputWf 1 loops segs)
    {l : Nat} (hl : l < loops.length) {j : Nat} (hj : j < (loops[l]'hl).segCount)
    {k : Nat} (hk : k < profRevNumSectors rev)
    (hr0Ne : (segs.getD ((loops[l]'hl).segStart + j) default).x0 ≠ 0) :
    let s := (loops[l]'hl).segStart + j
    let sPrev := profLoopPrevIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j
    let hc := profRevSegHeCnt (segs.getD s default)
    let hcP := profRevSegHeCnt (segs.getD sPrev default)
    let topOffP := if (segs.getD sPrev default).x0 = 0 then 1 else 2
    let nSec := profRevNumSectors rev
    let kNext := if rev.full360 = 1 then (k + 1) % nSec else k + 1
    let twB := profRevSegHeBase rev segs sPrev + k * hcP + topOffP
    twB < (profRevHes loops segs rev).length ∧ twB ≠ profRevSegHeBase rev segs s + k * hc ∧
    ((profRevHes loops segs rev).getD twB default).twin = profRevSegHeBase rev segs s + k * hc ∧
    ((profRevHes loops segs rev).getD twB default).v0 =
      profRevVertAt (profRevNumStations rev) segs s kNext ∧
    ((profRevHes loops segs rev).getD twB default).v1 =
      profRevVertAt (profRevNumStations rev) segs s k := by
  have hPart := hwf.2.2.2.2.2.1; have hLoops := hwf.2.2.2.2.2.2
  have hGe := profLoopsPartition_getElem loops 0 segs.length hPart l hl
  have hLpWf := (hLoops l hl).2.2
  have hInv := profLoopPrevNext_inv (loops[l]'hl).segStart hLpWf.2.2.2.1 hj; dsimp only at hInv
  have hjPrev : profLoopPrevIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j -
    (loops[l]'hl).segStart <
      (loops[l]'hl).segCount := by omega
  have hr1P : (segs.getD (profLoopPrevIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j)
    default).x1 ≠ 0 := by
    have h := (hLpWf.2.2.2.2.2.2.1 _ hjPrev).2.1
    rw [Nat.add_sub_cancel' hInv.2.2.2.1, hInv.2.2.2.2.2.2.2] at h; omega
  have hTopLt : (if (segs.getD (profLoopPrevIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j)
    default).x0 = 0 then 1 else 2) <
      profRevSegHeCnt (segs.getD (profLoopPrevIdx (loops[l]'hl).segStart (loops[l]'hl).segCount
        j) default) := by
    unfold profRevSegHeCnt
    by_cases a : (segs.getD (profLoopPrevIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j)
      default).x0 = 0 <;>
    simp only [a, hr1P, and_false, or_false, ite_true, ite_false] <;> omega
  have hhcPos : 0 < profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) := by
    unfold profRevSegHeCnt; simp only [hr0Ne, false_and, false_or, ite_false]; split <;> omega
  have hband := profRevHes_getD_band hPart hl hjPrev hk
    (by rw [Nat.add_sub_cancel' hInv.2.2.2.1]; exact hTopLt)
  rw [Nat.add_sub_cancel' hInv.2.2.2.1] at hband
  have hBnd := profRevBandIdx_lt hPart (s :=
    profLoopPrevIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j)
    (by omega) hk hTopLt
  have hNe := profRevBandIdx_ne_seg (segs := segs) (rev := rev) hInv.2.2.2.2.2.1 hk hk hTopLt hhcPos
  rw [Nat.add_zero] at hNe
  have hEv := profRevBandSec_top_eval rev segs
    (profLoopPrevIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j)
    (profLoopPrevIdx (loops[l]'hl).segStart (loops[l]'hl).segCount
      (profLoopPrevIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j - (loops[l]'hl).segStart))
    (profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount
      (profLoopPrevIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j - (loops[l]'hl).segStart))
    k (profRevBandFaceId rev segs (profLoopPrevIdx (loops[l]'hl).segStart (loops[l]'hl).segCount
      j) k) hr1P
  dsimp only at hEv; rw [hInv.2.2.2.2.2.2.2] at hEv hband
  dsimp only; rw [hband]; exact ⟨hBnd, hNe, hEv.2.2, hEv.1, hEv.2.1⟩
private theorem profRev_band_twTop {loops : List ProfLoopModel} {segs : List ProfSegModel}
    {rev : ProfRevolveParamsModel} (hwf : ProfInputWf 1 loops segs)
    {l : Nat} (hl : l < loops.length) {j : Nat} (hj : j < (loops[l]'hl).segCount)
    {k : Nat} (hk : k < profRevNumSectors rev)
    (hr1Ne : (segs.getD ((loops[l]'hl).segStart + j) default).x1 ≠ 0) :
    let s := (loops[l]'hl).segStart + j
    let sNext := profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j
    let hc := profRevSegHeCnt (segs.getD s default)
    let hcN := profRevSegHeCnt (segs.getD sNext default)
    let topOff := if (segs.getD s default).x0 = 0 then 1 else 2
    let nSec := profRevNumSectors rev
    let kNext := if rev.full360 = 1 then (k + 1) % nSec else k + 1
    let twT := profRevSegHeBase rev segs sNext + k * hcN
    twT < (profRevHes loops segs rev).length ∧ twT ≠ profRevSegHeBase rev segs s + k * hc + topOff ∧
    ((profRevHes loops segs rev).getD twT default).twin = profRevSegHeBase rev segs s + k * hc +
      topOff ∧
    ((profRevHes loops segs rev).getD twT default).v0 =
      profRevVertAt (profRevNumStations rev) segs sNext k ∧
    ((profRevHes loops segs rev).getD twT default).v1 =
      profRevVertAt (profRevNumStations rev) segs sNext kNext := by
  have hPart := hwf.2.2.2.2.2.1; have hLoops := hwf.2.2.2.2.2.2
  have hGe := profLoopsPartition_getElem loops 0 segs.length hPart l hl
  have hLpWf := (hLoops l hl).2.2
  have hInv := profLoopPrevNext_inv (loops[l]'hl).segStart hLpWf.2.2.2.1 hj; dsimp only at hInv
  have hjNext : profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j -
    (loops[l]'hl).segStart <
      (loops[l]'hl).segCount := by omega
  have hr0N : (segs.getD (profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j)
    default).x0 ≠ 0 := by
    have := (hLpWf.2.2.2.2.2.2.1 j hj).2.1; omega
  have hhcNPos : 0 < profRevSegHeCnt (segs.getD (profLoopNextIdx (loops[l]'hl).segStart
    (loops[l]'hl).segCount j) default) := by
    unfold profRevSegHeCnt; simp only [hr0N, false_and, false_or, ite_false]; split <;> omega
  have hTopLt : (if (segs.getD ((loops[l]'hl).segStart + j) default).x0 = 0 then 1 else 2) <
      profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) := by
    unfold profRevSegHeCnt
    by_cases a : (segs.getD ((loops[l]'hl).segStart + j) default).x0 = 0 <;>
    simp only [a, hr1Ne, and_false, or_false, ite_true, ite_false] <;> omega
  have hband := profRevHes_getD_band hPart hl hjNext hk (off := 0)
    (by rw [Nat.add_sub_cancel' hInv.1]; exact hhcNPos)
  rw [Nat.add_sub_cancel' hInv.1, Nat.add_zero] at hband
  have hBnd := profRevBandIdx_lt hPart (s :=
    profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j)
    (by omega) hk hhcNPos
  rw [Nat.add_zero] at hBnd
  have hNe := profRevBandIdx_ne_seg (segs := segs) (rev := rev) hInv.2.2.1 hk hk hhcNPos hTopLt
  rw [Nat.add_zero] at hNe
  have hEv := profRevBandSec_bot_eval rev segs
    (profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j)
    (profLoopPrevIdx (loops[l]'hl).segStart (loops[l]'hl).segCount
      (profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j - (loops[l]'hl).segStart))
    (profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount
      (profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j - (loops[l]'hl).segStart))
    k (profRevBandFaceId rev segs (profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount
      j) k) hr0N
  dsimp only at hEv; rw [hInv.2.2.2.2.2.2.1] at hEv hband
  dsimp only; rw [hband]; exact ⟨hBnd, hNe, hEv.2.2, hEv.1, hEv.2.1⟩
private theorem profRev_band_ok {loops : List ProfLoopModel} {segs : List ProfSegModel}
    {rev : ProfRevolveParamsModel} (hwf : ProfInputWf 1 loops segs)
    (hrev : ProfRevolveParamsWf rev) {l : Nat} (hl : l < loops.length)
    {j : Nat} (hj : j < (loops[l]'hl).segCount) {k : Nat} (hk : k < profRevNumSectors rev)
    {off : Nat} (hoff : off < profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default)) :
    ProfHeOkAt (profRevCounts loops.length segs rev).nVerts
      (profRevCounts loops.length segs rev).nFaces (profRevHes loops segs rev)
      (profRevSegHeBase rev segs ((loops[l]'hl).segStart + j) +
        k * profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) + off) := by
  have hPart := hwf.2.2.2.2.2.1; have hLoops := hwf.2.2.2.2.2.2
  have hSec := profRevNumSectors_pos hrev; have hfLe := hrev.1
  have hGe := profLoopsPartition_getElem loops 0 segs.length hPart l hl
  have hLpWf := (hLoops l hl).2.2
  have hInv := profLoopPrevNext_inv (loops[l]'hl).segStart hLpWf.2.2.2.1 hj; dsimp only at hInv
  have hhcPos : 0 < profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) := by omega
  have hActS : profRevSegActive (segs.getD ((loops[l]'hl).segStart + j) default) = 1 := by
    unfold profRevSegActive; unfold profRevSegHeCnt at hhcPos
    by_cases a : (segs.getD ((loops[l]'hl).segStart + j) default).x0 = 0 <;>
    by_cases b : (segs.getD ((loops[l]'hl).segStart + j) default).x1 = 0 <;>
    simp only [a, b, and_self, and_false, false_and, or_self, or_true, true_or, ite_true,
      ite_false] at hhcPos ⊢ <;> omega
  have hFidLt := profRevBandFaceId_lt (rev := rev) (segs := segs)
    (s := (loops[l]'hl).segStart + j) (k := k) (by omega) hActS hk loops.length
  have hnSt1 : 1 ≤ profRevNumStations rev := by
    by_cases hf : rev.full360 = 1
    · have := (hSec.2.2.1 hf).2; omega
    · have := hSec.2.2.2 (by omega); omega
  have hkLtSt : k < profRevNumStations rev := by
    by_cases hf : rev.full360 = 1
    · have := (hSec.2.2.1 hf).2; omega
    · have := hSec.2.2.2 (by omega); omega
  have hkNextLt : (if rev.full360 = 1 then (k + 1) % profRevNumSectors rev else k + 1) <
      profRevNumStations rev := by
    by_cases hf : rev.full360 = 1
    · have h := hSec.2.2.1 hf; simp only [hf, ite_true, h.1, h.2]; exact Nat.mod_lt _ (by omega)
    · have h := hSec.2.2.2 (by omega); simp only [hf, ite_false, h]; omega
  have hkNeNext : k ≠ (if rev.full360 = 1 then (k + 1) % profRevNumSectors rev else k + 1) := by
    by_cases hf : rev.full360 = 1
    · have h4 := (hSec.2.2.1 hf).1; simp only [hf, ite_true, h4]; omega
    · simp only [hf, ite_false]; omega
  have hLink := (hLpWf.2.2.2.2.2.2.1 j hj).2.1
  have hVA0 := profRevVertAt_bounds hnSt1 segs (s := (loops[l]'hl).segStart + j) (by omega) hkLtSt
  have hVB0 := profRevVertAt_bounds hnSt1 segs (s := (loops[l]'hl).segStart + j) (by omega) hkNextLt
  have hVA1 := profRevVertAt_bounds hnSt1 segs (s :=
    profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j) (by omega) hkLtSt
  have hVB1 := profRevVertAt_bounds hnSt1 segs (s :=
    profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j) (by omega) hkNextLt
  have hVNe := fun st1 st2 h1 h2 => profRevVertAt_ne_seg hnSt1 segs
    (s1 := (loops[l]'hl).segStart + j) (s2 :=
      profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j)
    (st1 := st1) (st2 := st2) (by omega) (by omega) h1 h2 (Ne.symm hInv.2.2.1)
  have hVNeR := fun st1 st2 h1 h2 => profRevVertAt_ne_seg hnSt1 segs
    (s1 := profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j) (s2 :=
      (loops[l]'hl).segStart + j)
    (st1 := st1) (st2 := st2) (by omega) (by omega) h1 h2 hInv.2.2.1
  have hBnd : ∀ o, o < profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) →
      profRevSegHeBase rev segs ((loops[l]'hl).segStart + j) +
        k * profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) + o <
      (profRevHes loops segs rev).length :=
    fun o ho => profRevBandIdx_lt hPart (by omega) hk ho
  have hIn : ∀ o, o < profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) →
      (profRevHes loops segs rev).getD (profRevSegHeBase rev segs ((loops[l]'hl).segStart + j) +
        k * profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) + o) default =
      (profRevBandSectorHes rev segs ((loops[l]'hl).segStart + j)
        (profLoopPrevIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j)
        (profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j) k
        (profRevBandFaceId rev segs ((loops[l]'hl).segStart + j) k)).getD o default :=
    fun o ho => profRevHes_getD_band hPart hl hj hk ho
  have hTWR := profRev_band_twRight hwf hrev hl hj hk hhcPos; dsimp only at hTWR
  have hTWL := profRev_band_twLeft hwf hrev hl hj hk hhcPos; dsimp only at hTWL
  unfold ProfHeOkAt; dsimp only
  by_cases hr0 : (segs.getD ((loops[l]'hl).segStart + j) default).x0 = 0
  · have hr1 : (segs.getD ((loops[l]'hl).segStart + j) default).x1 ≠ 0 := by
      unfold profRevSegHeCnt at hhcPos
      by_cases b : (segs.getD ((loops[l]'hl).segStart + j) default).x1 = 0
      · simp only [hr0, b, and_self, ite_true] at hhcPos; omega
      · exact b
    have hhcEq : profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) = 3 := by
      unfold profRevSegHeCnt; simp only [hr0, hr1, and_false, true_or, ite_false, ite_true]
    have h0 := hIn 0 (by omega); simp only [Nat.add_zero] at h0
    have h1 := hIn 1 (by omega); have h2 := hIn 2 (by omega)
    have hb0 := hBnd 0 (by omega); have hb1 := hBnd 1 (by omega); have hb2 := hBnd 2 (by omega)
    simp only [hhcEq, Nat.add_zero] at hb0 hb1 hb2 h0 h1 h2
    have hTWT := profRev_band_twTop hwf hl hj hk hr1; dsimp only at hTWT
    simp only [hr0, ite_true, hhcEq, Nat.add_zero] at hTWR hTWL hTWT
    have hVNeC : profRevVertAt (profRevNumStations rev) segs
        (profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j)
        (if rev.full360 = 1 then (k + 1) % profRevNumSectors rev else k + 1) ≠
        profRevVertAt (profRevNumStations rev) segs
        (profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j) k := by
      unfold profRevVertAt; simp only [← hLink, hr1, ite_false]; omega
    simp only [hhcEq]
    match off, (show off < 3 by omega) with
    | 0, _ =>
      simp only [Nat.add_zero, h0]; unfold profRevBandSectorHes
      simp only [hhcEq, show (3 : Nat) ≠ 0 by decide, ne_eq, hr0, not_true_eq_false, false_and,
        ite_false, ite_true, List.getD_cons_zero]
      simp only [h1, h2]; unfold profRevBandSectorHes
      simp only [hhcEq, show (3 : Nat) ≠ 0 by decide, ne_eq, hr0, not_true_eq_false, false_and,
        ite_false, ite_true, List.getD_cons_zero, List.getD_cons_succ]
      exact ⟨hVA0.2.2, hVB1.2.2, hVNe k _ hkLtSt hkNextLt, hFidLt,
             hTWR.1, hTWR.2.1, hb1, by omega, hb2, by omega,
             hTWR.2.2.1, hTWR.2.2.2.1, by rw [hTWR.2.2.2.2]; unfold profRevVertAt; simp only [hr0,
               ite_true],
             trivial, trivial, trivial, trivial⟩
    | 1, _ =>
      simp only [h1]; unfold profRevBandSectorHes
      simp only [hhcEq, show (3 : Nat) ≠ 0 by decide, ne_eq, hr0, not_true_eq_false, false_and,
        ite_false, ite_true, List.getD_cons_zero, List.getD_cons_succ]
      simp only [h0, h2]; unfold profRevBandSectorHes
      simp only [hhcEq, show (3 : Nat) ≠ 0 by decide, ne_eq, hr0, not_true_eq_false, false_and,
        ite_false, ite_true, List.getD_cons_zero, List.getD_cons_succ]
      exact ⟨hVB1.2.2, hVA1.2.2, hVNeC, hFidLt, hTWT.1, hTWT.2.1, hb2, by omega, hb0, by omega,
             hTWT.2.2.1, hTWT.2.2.2.1, hTWT.2.2.2.2, trivial, trivial, trivial, trivial⟩
    | 2, _ =>
      simp only [h2]; unfold profRevBandSectorHes
      simp only [hhcEq, show (3 : Nat) ≠ 0 by decide, ne_eq, hr0, not_true_eq_false, false_and,
        ite_false, ite_true, List.getD_cons_zero, List.getD_cons_succ]
      simp only [h0, h1]; unfold profRevBandSectorHes
      simp only [hhcEq, show (3 : Nat) ≠ 0 by decide, ne_eq, hr0, not_true_eq_false, false_and,
        ite_false, ite_true, List.getD_cons_zero, List.getD_cons_succ]
      exact ⟨hVA1.2.2, hVA0.2.2, hVNeR k k hkLtSt hkLtSt, hFidLt, hTWL.1, hTWL.2.1,
             hb0, by omega, hb1, by omega,
             hTWL.2.2.1, hTWL.2.2.2.1, hTWL.2.2.2.2, trivial, trivial, trivial, trivial⟩
  · by_cases hr1 : (segs.getD ((loops[l]'hl).segStart + j) default).x1 = 0
    · have hhcEq : profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) = 3 := by
        unfold profRevSegHeCnt; simp only [hr0, hr1, false_and, or_true, ite_false, ite_true]
      have h0 := hIn 0 (by omega); simp only [Nat.add_zero] at h0
      have h1 := hIn 1 (by omega); have h2 := hIn 2 (by omega)
      have hb0 := hBnd 0 (by omega); have hb1 := hBnd 1 (by omega); have hb2 := hBnd 2 (by omega)
      simp only [hhcEq, Nat.add_zero] at hb0 hb1 hb2 h0 h1 h2
      have hTWB := profRev_band_twBot hwf hl hj hk hr0; dsimp only at hTWB
      simp only [hr0, ite_false, hhcEq] at hTWR hTWL hTWB
      have hVNeC : profRevVertAt (profRevNumStations rev) segs ((loops[l]'hl).segStart + j) k ≠
          profRevVertAt (profRevNumStations rev) segs ((loops[l]'hl).segStart + j)
          (if rev.full360 = 1 then (k + 1) % profRevNumSectors rev else k + 1) := by
        unfold profRevVertAt; simp only [hr0, ite_false]; omega
      simp only [hhcEq]
      match off, (show off < 3 by omega) with
      | 0, _ =>
        simp only [Nat.add_zero, h0]; unfold profRevBandSectorHes
        simp only [hhcEq, show (3 : Nat) ≠ 0 by decide, ne_eq, hr0, hr1, not_true_eq_false,
          and_false, ite_false, List.getD_cons_zero]
        simp only [h1, h2]; unfold profRevBandSectorHes
        simp only [hhcEq, show (3 : Nat) ≠ 0 by decide, ne_eq, hr0, hr1, not_true_eq_false,
          and_false, ite_false, List.getD_cons_zero, List.getD_cons_succ]
        exact ⟨hVA0.2.2, hVB0.2.2, hVNeC, hFidLt, hTWB.1, hTWB.2.1, hb1, by omega, hb2, by omega,
               hTWB.2.2.1, hTWB.2.2.2.1, hTWB.2.2.2.2, trivial, trivial, trivial, trivial⟩
      | 1, _ =>
        simp only [h1]; unfold profRevBandSectorHes
        simp only [hhcEq, show (3 : Nat) ≠ 0 by decide, ne_eq, hr0, hr1, not_true_eq_false,
          and_false, ite_false, List.getD_cons_zero, List.getD_cons_succ]
        simp only [h0, h2]; unfold profRevBandSectorHes
        simp only [hhcEq, show (3 : Nat) ≠ 0 by decide, ne_eq, hr0, hr1, not_true_eq_false,
          and_false, ite_false, List.getD_cons_zero, List.getD_cons_succ]
        exact ⟨hVB0.2.2, hVA1.2.2, hVNe _ k hkNextLt hkLtSt, hFidLt, hTWR.1, hTWR.2.1,
               hb2, by omega, hb0, by omega,
               hTWR.2.2.1, by rw [hTWR.2.2.2.1]; unfold profRevVertAt; simp only [← hLink, hr1,
                 ite_true],
               hTWR.2.2.2.2, trivial, trivial, trivial, trivial⟩
      | 2, _ =>
        simp only [h2]; unfold profRevBandSectorHes
        simp only [hhcEq, show (3 : Nat) ≠ 0 by decide, ne_eq, hr0, hr1, not_true_eq_false,
          and_false, ite_false, List.getD_cons_zero, List.getD_cons_succ]
        simp only [h0, h1]; unfold profRevBandSectorHes
        simp only [hhcEq, show (3 : Nat) ≠ 0 by decide, ne_eq, hr0, hr1, not_true_eq_false,
          and_false, ite_false, List.getD_cons_zero, List.getD_cons_succ]
        exact ⟨hVA1.2.2, hVA0.2.2, hVNeR k k hkLtSt hkLtSt, hFidLt, hTWL.1, hTWL.2.1,
               hb0, by omega, hb1, by omega,
               hTWL.2.2.1, hTWL.2.2.2.1, hTWL.2.2.2.2, trivial, trivial, trivial, trivial⟩
    · have hhcEq : profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) = 4 := by
        unfold profRevSegHeCnt; simp only [hr0, hr1, and_self, or_self, ite_false]
      have h0 := hIn 0 (by omega); simp only [Nat.add_zero] at h0
      have h1 := hIn 1 (by omega); have h2 := hIn 2 (by omega); have h3 := hIn 3 (by omega)
      have hb0 := hBnd 0 (by omega); have hb1 := hBnd 1 (by omega)
      have hb2 := hBnd 2 (by omega); have hb3 := hBnd 3 (by omega)
      simp only [hhcEq, Nat.add_zero] at hb0 hb1 hb2 hb3 h0 h1 h2 h3
      have hTWB := profRev_band_twBot hwf hl hj hk hr0; dsimp only at hTWB
      have hTWT := profRev_band_twTop hwf hl hj hk hr1; dsimp only at hTWT
      simp only [hr0, ite_false, hhcEq] at hTWR hTWL hTWB hTWT
      have hVNeC0 : profRevVertAt (profRevNumStations rev) segs ((loops[l]'hl).segStart + j) k ≠
          profRevVertAt (profRevNumStations rev) segs ((loops[l]'hl).segStart + j)
          (if rev.full360 = 1 then (k + 1) % profRevNumSectors rev else k + 1) := by
        unfold profRevVertAt; simp only [hr0, ite_false]; omega
      have hVNeC1 : profRevVertAt (profRevNumStations rev) segs
          (profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j)
          (if rev.full360 = 1 then (k + 1) % profRevNumSectors rev else k + 1) ≠
          profRevVertAt (profRevNumStations rev) segs
          (profLoopNextIdx (loops[l]'hl).segStart (loops[l]'hl).segCount j) k := by
        unfold profRevVertAt; simp only [← hLink, hr1, ite_false]; omega
      simp only [hhcEq]
      match off, (show off < 4 by omega) with
      | 0, _ =>
        simp only [Nat.add_zero, h0]; unfold profRevBandSectorHes
        simp only [hhcEq, show (4 : Nat) ≠ 0 by decide, ne_eq, hr0, hr1, not_false_eq_true,
          and_self, ite_false, ite_true, List.getD_cons_zero]
        simp only [h1, h3]; unfold profRevBandSectorHes
        simp only [hhcEq, show (4 : Nat) ≠ 0 by decide, ne_eq, hr0, hr1, not_false_eq_true,
          and_self, ite_false, ite_true, List.getD_cons_zero, List.getD_cons_succ]
        exact ⟨hVA0.2.2, hVB0.2.2, hVNeC0, hFidLt, hTWB.1, hTWB.2.1, hb1, by omega, hb3, by omega,
               hTWB.2.2.1, hTWB.2.2.2.1, hTWB.2.2.2.2, trivial⟩
      | 1, _ =>
        simp only [h1]; unfold profRevBandSectorHes
        simp only [hhcEq, show (4 : Nat) ≠ 0 by decide, ne_eq, hr0, hr1, not_false_eq_true,
          and_self, ite_false, ite_true, List.getD_cons_zero, List.getD_cons_succ]
        simp only [h0, h2]; unfold profRevBandSectorHes
        simp only [hhcEq, show (4 : Nat) ≠ 0 by decide, ne_eq, hr0, hr1, not_false_eq_true,
          and_self, ite_false, ite_true, List.getD_cons_zero, List.getD_cons_succ]
        exact ⟨hVB0.2.2, hVB1.2.2, hVNe _ _ hkNextLt hkNextLt, hFidLt, hTWR.1, hTWR.2.1,
               hb2, by omega, hb0, by omega,
               hTWR.2.2.1, hTWR.2.2.2.1, hTWR.2.2.2.2, trivial⟩
      | 2, _ =>
        simp only [h2]; unfold profRevBandSectorHes
        simp only [hhcEq, show (4 : Nat) ≠ 0 by decide, ne_eq, hr0, hr1, not_false_eq_true,
          and_self, ite_false, ite_true, List.getD_cons_zero, List.getD_cons_succ]
        simp only [h1, h3]; unfold profRevBandSectorHes
        simp only [hhcEq, show (4 : Nat) ≠ 0 by decide, ne_eq, hr0, hr1, not_false_eq_true,
          and_self, ite_false, ite_true, List.getD_cons_zero, List.getD_cons_succ]
        exact ⟨hVB1.2.2, hVA1.2.2, hVNeC1, hFidLt, hTWT.1, hTWT.2.1, hb3, by omega, hb1, by omega,
               hTWT.2.2.1, hTWT.2.2.2.1, hTWT.2.2.2.2, trivial⟩
      | 3, _ =>
        simp only [h3]; unfold profRevBandSectorHes
        simp only [hhcEq, show (4 : Nat) ≠ 0 by decide, ne_eq, hr0, hr1, not_false_eq_true,
          and_self, ite_false, ite_true, List.getD_cons_zero, List.getD_cons_succ]
        simp only [h0, h2]; unfold profRevBandSectorHes
        simp only [hhcEq, show (4 : Nat) ≠ 0 by decide, ne_eq, hr0, hr1, not_false_eq_true,
          and_self, ite_false, ite_true, List.getD_cons_zero, List.getD_cons_succ]
        exact ⟨hVA1.2.2, hVA0.2.2, hVNeR k k hkLtSt hkLtSt, hFidLt, hTWL.1, hTWL.2.1,
               hb0, by omega, hb2, by omega,
               hTWL.2.2.1, hTWL.2.2.2.1, hTWL.2.2.2.2, trivial⟩
/-- **BY CONSTRUCTION** Unified Watertightness Theorem for BOTH `360°` (off-axis genus-1 AND
pole-touching `r = 0` genus-0) AND Partial Cayley Lathe/Revolve With Meridian End Caps. -/
public theorem prof_revolve_watertight {loops : List ProfLoopModel} {segs : List ProfSegModel}
    {rev : ProfRevolveParamsModel}
    (hwf : ProfInputWf 1 loops segs) (hrev : ProfRevolveParamsWf rev) :
    let c := profRevCounts loops.length segs rev
    ProfShellWatertight c.nVerts c.nFaces (profRevHes loops segs rev) := by
  have hL1 := hwf.2.1; have hM2 := hwf.2.2.2.1; have hMBnd := hwf.2.2.2.2.1
  have hPart := hwf.2.2.2.2.2.1; have hLoops := hwf.2.2.2.2.2.2
  have hSec := profRevNumSectors_pos hrev; have hLen := profRevHes_length hPart rev
  have h0 := (hLoops 0 (by omega)).2.2
  have hge0 := profLoopsPartition_getElem loops 0 segs.length hPart 0 (by omega)
  obtain ⟨j0, hj0, hact0⟩ := profRevActive_of_posR segs (loops[0]'(by omega)).segStart
    (loops[0]'(by omega)).segCount (by omega) (h0.2.2.2.2.2.2.2.2 rfl)
  have hHasAct : 1 ≤ profRevActivePrefix segs segs.length := by
    have hm := profRevPref_mono_a segs ((loops[0]'(by omega)).segStart + j0 +
      1) segs.length (by omega)
    have hs1 : profRevActivePrefix segs ((loops[0]'(by omega)).segStart + j0 + 1) =
        profRevActivePrefix segs ((loops[0]'(by omega)).segStart + j0) + 1 := by
      change profRevActivePrefix segs _ + profRevSegActive (segs.getD _ default) = _; omega
    omega
  have hBandPos : 1 ≤ profRevHePrefix (profRevNumSectors rev) segs segs.length := by
    have hhc : 3 ≤ profRevSegHeCnt (segs.getD ((loops[0]'(by omega)).segStart + j0) default) := by
      unfold profRevSegActive at hact0; unfold profRevSegHeCnt
      by_cases a : (segs.getD ((loops[0]'(by omega)).segStart + j0) default).x0 = 0 <;>
      by_cases b : (segs.getD ((loops[0]'(by omega)).segStart + j0) default).x1 = 0 <;>
      simp only [a, b, and_self, and_false, false_and, or_self, or_true, true_or, ite_true,
        ite_false] at hact0 ⊢ <;> omega
    have hm := profRevPref_mono_h (profRevNumSectors rev) segs
      ((loops[0]'(by omega)).segStart + j0 + 1) segs.length (by omega)
    have hs1 : profRevHePrefix (profRevNumSectors rev) segs ((loops[0]'(by omega)).segStart + j0 +
      1) =
        profRevHePrefix (profRevNumSectors rev) segs ((loops[0]'(by omega)).segStart + j0) +
        profRevNumSectors rev * profRevSegHeCnt (segs.getD ((loops[0]'(by omega)).segStart +
          j0) default) := rfl
    have hmul := Nat.mul_le_mul hSec.1 hhc; omega
  have hVertPos : 1 ≤ (profRevCounts loops.length segs rev).nVerts := by
    unfold profRevCounts; dsimp only
    have hm := profRevPref_mono_v (profRevNumStations rev) segs 1 segs.length (by omega)
    have hnSt1 : 1 ≤ profRevNumStations rev := by
      by_cases hf : rev.full360 = 1
      · have := (hSec.2.2.1 hf).2; omega
      · have := hSec.2.2.2 (by rcases hrev with ⟨h, _⟩; omega); omega
    have hs1 : profRevVertPrefix (profRevNumStations rev) segs 1 =
        profRevVertStride (profRevNumStations rev) (segs.getD 0 default) := by
          simp [profRevVertPrefix]
    unfold profRevVertStride at hs1; split at hs1 <;> omega
  have hFacePos : 1 ≤ (profRevCounts loops.length segs rev).nFaces := by
    unfold profRevCounts; dsimp only; have := Nat.mul_le_mul hSec.1 hHasAct; omega
  have hHesBnd : (profRevHes loops segs rev).length ≤ 32 * profMaxSegs := by
    rw [hLen]; unfold profRevCounts; dsimp only
    have hpb := profRevHePrefix_bound (profRevNumSectors rev) segs segs.length
    have h1 := Nat.mul_le_mul_right segs.length (show 4 * profRevNumSectors rev ≤ 16 by omega)
    split <;> omega
  have hHesEven : (profRevHes loops segs rev).length % 2 = 0 := by
    rw [hLen]; unfold profRevCounts; dsimp only
    have hev := profRevHePrefix_even hwf (profRevNumSectors rev); split <;> omega
  refine ⟨by rw [hLen]; unfold profRevCounts; dsimp only; omega, hHesBnd, hHesEven,
          hVertPos, hFacePos, ?_⟩
  intro i hi
  have hEq := (list_getD_eq (profRevHes loops segs rev) default hi).symm
  suffices hOk : ProfHeOkAt (profRevCounts loops.length segs rev).nVerts
      (profRevCounts loops.length segs rev).nFaces (profRevHes loops segs rev) i by
    unfold ProfHeOkAt at hOk; rwa [hEq]
  by_cases hInCap : i < (if rev.full360 = 1 then 0 else 2 * segs.length)
  · have hf0 : rev.full360 = 0 := by
      by_cases h1 : rev.full360 = 1
      · simp [h1] at hInCap
      · rcases hrev with ⟨h, _⟩; omega
    by_cases hSt : i < segs.length
    · exact profRev_startCap_ok hwf hrev hf0 hSt
    · have hEnd := profRev_endCap_ok hwf hrev hf0 (s := i - segs.length)
        (by simp [hf0] at hInCap; omega)
      rwa [Nat.add_sub_cancel' (by omega)] at hEnd
  · have hIdxLt : i - (if rev.full360 = 1 then 0 else 2 * segs.length) <
        profRevHePrefix (profRevNumSectors rev) segs segs.length := by
      rw [hLen] at hi; unfold profRevCounts at hi; dsimp only at hi; omega
    obtain ⟨s, hsLt, hhcPos, hLo, hHi⟩ :=
      profRevHePrefix_locate (profRevNumSectors rev) segs segs.length _ hIdxLt
    let hc := profRevSegHeCnt (segs.getD s default)
    let rel := (i - (if rev.full360 = 1 then 0 else 2 * segs.length)) -
      profRevHePrefix (profRevNumSectors rev) segs s
    have hoff : rel % hc < hc := Nat.mod_lt rel hhcPos
    have hk : rel / hc < profRevNumSectors rev := (Nat.div_lt_iff_lt_mul hhcPos).mpr (by omega)
    obtain ⟨l, hl, j, hj, hs⟩ :=
      profLoopsPartition_locate loops 0 segs.length hPart s (Nat.zero_le _) hsLt
    have hBand := profRev_band_ok hwf hrev hl hj hk (off := rel % hc) (by rwa [← hs])
    have hiEq : profRevSegHeBase rev segs ((loops[l]'hl).segStart + j) +
        (rel / hc) * profRevSegHeCnt (segs.getD ((loops[l]'hl).segStart + j) default) + rel % hc =
          i := by
      rw [← hs]; unfold profRevSegHeBase; dsimp only
      have hdiv := Nat.div_add_mod rel hc
      dsimp only [rel, hc] at hdiv ⊢
      rw [Nat.mul_comm] at hdiv; omega
    rwa [hiEq] at hBand
/-- **BY CONSTRUCTION** `360°` Lathe/Revolve Watertightness Corollary. -/
public theorem prof_revolve_360_watertight {loops : List ProfLoopModel} {segs : List ProfSegModel}
    {rev : ProfRevolveParamsModel} (hwf : ProfInputWf 1 loops segs)
    (hrev : ProfRevolveParamsWf rev) (_h360 : rev.full360 = 1) :
    let c := profRevCounts loops.length segs rev
    ProfShellWatertight c.nVerts c.nFaces (profRevHes loops segs rev) :=
  prof_revolve_watertight hwf hrev
/-- **BY CONSTRUCTION** Partial Cayley Revolve Watertightness Corollary. -/
public theorem prof_revolve_partial_watertight {loops : List ProfLoopModel} {segs : List
  ProfSegModel}
    {rev : ProfRevolveParamsModel} (hwf : ProfInputWf 1 loops segs)
    (hrev : ProfRevolveParamsWf rev) (_hpart : rev.full360 = 0) :
    let c := profRevCounts loops.length segs rev
    ProfShellWatertight c.nVerts c.nFaces (profRevHes loops segs rev) :=
  prof_revolve_watertight hwf hrev
/-- Exact Genus-1 Euler–Poincaré Theorem for `360°` off-axis revolved shells (`r > 0`
  everywhere). -/
public theorem prof_revolve_euler_offaxis_360 {segs : List ProfSegModel}
    {rev : ProfRevolveParamsModel} (h360 : rev.full360 = 1)
    (hoff : ∀ s < segs.length, (segs.getD s default).x0 ≠ 0 ∧ (segs.getD s default).x1 ≠ 0) :
    let c := profRevCounts 1 segs rev
    c.nVerts = 4 * segs.length ∧ c.nEdges = 8 * segs.length ∧
    c.nFaces = 4 * segs.length ∧ c.nRings = 0 ∧ c.euler = 0 := by
  have hv : ∀ k, k ≤ segs.length → profRevVertPrefix 4 segs k = 4 * k := by
    intro k hk; induction k with
    | zero => simp [profRevVertPrefix]
    | succ k ih =>
      have h0 := (hoff k (by omega)).1
      simp only [profRevVertPrefix, profRevVertStride, h0, ite_false, ih (by omega)]; omega
  have ha : ∀ k, k ≤ segs.length → profRevActivePrefix segs k = k := by
    intro k hk; induction k with
    | zero => simp [profRevActivePrefix]
    | succ k ih =>
      have h0 := (hoff k (by omega)).1
      simp only [profRevActivePrefix, profRevSegActive, h0, false_and, ite_false, ih (by omega)]
  have hh : ∀ k, k ≤ segs.length → profRevHePrefix 4 segs k = 16 * k := by
    intro k hk; induction k with
    | zero => simp [profRevHePrefix]
    | succ k ih =>
      have h0 := hoff k (by omega)
      simp only [profRevHePrefix, profRevSegHeCnt, h0.1, h0.2, and_self, or_self, ite_false,
        ih (by omega)]; omega
  simp only [profRevCounts, profRevNumStations, profRevNumSectors, h360, ite_true,
    hv segs.length (Nat.le_refl _), ha segs.length (Nat.le_refl _), hh segs.length (Nat.le_refl _)]
  refine ⟨trivial, by omega, by omega, trivial, by omega⟩
/-- Exact Genus-`n_holes` Euler–Poincaré Theorem for partial off-axis revolved shells. -/
public theorem prof_revolve_euler_offaxis_partial {nLoops : Nat} {segs : List ProfSegModel}
    {rev : ProfRevolveParamsModel} (hpart : rev.full360 = 0)
    (hoff : ∀ s < segs.length, (segs.getD s default).x0 ≠ 0 ∧ (segs.getD s default).x1 ≠ 0) :
    let c := profRevCounts nLoops segs rev
    let nSec := profRevNumSectors rev; let g := nLoops - 1
    c.nVerts = (nSec + 1) * segs.length ∧ c.nEdges = (1 + 2 * nSec) * segs.length ∧
    c.nFaces = 2 + nSec * segs.length ∧ c.nRings = 2 * g ∧ c.euler = 2 - 2 * (g : Int) := by
  let nSec := profRevNumSectors rev
  have hv : ∀ k, k ≤ segs.length → profRevVertPrefix (nSec + 1) segs k = (nSec + 1) * k := by
    intro k hk; induction k with
    | zero => simp [profRevVertPrefix]
    | succ k ih =>
      have h0 := (hoff k (by omega)).1
      simp only [profRevVertPrefix, profRevVertStride, h0, ite_false, ih (by omega), Nat.mul_succ]
  have ha : ∀ k, k ≤ segs.length → profRevActivePrefix segs k = k := by
    intro k hk; induction k with
    | zero => simp [profRevActivePrefix]
    | succ k ih =>
      have h0 := (hoff k (by omega)).1
      simp only [profRevActivePrefix, profRevSegActive, h0, false_and, ite_false, ih (by omega)]
  have hh : ∀ k, k ≤ segs.length → profRevHePrefix nSec segs k = 4 * nSec * k := by
    intro k hk; induction k with
    | zero => simp [profRevHePrefix]
    | succ k ih =>
      have h0 := hoff k (by omega)
      simp only [profRevHePrefix, profRevSegHeCnt, h0.1, h0.2, and_self, or_self, ite_false,
        ih (by omega)]
      grind
  have hDiv : (2 * segs.length + 4 * nSec * segs.length) / 2 = (1 + 2 * nSec) * segs.length := by
    rw [show 2 * segs.length + 4 * nSec * segs.length = 2 * ((1 + 2 * nSec) * segs.length) by grind,
        Nat.mul_div_right _ (by omega)]
  simp only [profRevCounts, profRevNumStations, hpart, show (0 : Nat) ≠ 1 by decide, ite_false]
  rw [hv segs.length (Nat.le_refl _), ha segs.length (Nat.le_refl _),
    hh segs.length (Nat.le_refl _), hDiv]
  refine ⟨rfl, rfl, rfl, trivial, ?_⟩; grind
/-! ## 6. By-Construction Revolve `CReal³` (`Set3`) & Analytic Surface Proofs -/
/-- Exact cylindrical radius & axial preservation for EVERY revolved station vertex. -/
public theorem profRevStationVert_radius_exact {rev : ProfRevolveParamsModel}
    (hrev : ProfRevolveParamsWf rev) (k : Nat) (r z : Int) :
    let p := profVert3ToPt3 (profRevStationVert rev k r z)
    p.1 * p.1 + p.2.1 * p.2.1 = CReal.ofRat (r : Rat) * CReal.ofRat (r : Rat) ∧
    p.2.2 = CReal.ofRat (z : Rat) := by
  dsimp only; unfold profVert3ToPt3 profRevStationVert
  by_cases hr : r = 0
  · subst hr; simp only [ite_true, div_ofRat_one, ofRat_iZero]; exact ⟨by grind, trivial⟩
  · simp only [hr, ite_false]
    by_cases hcard : rev.full360 = 1 ∨ k ≤ rev.qQuads
    · simp only [hcard, ite_true]
      cases k with
      | zero => simp only [div_ofRat_one, ofRat_iZero]; exact ⟨by grind, trivial⟩
      | succ k1 => cases k1 with
        | zero => simp only [div_ofRat_one, ofRat_iZero]; exact ⟨by grind, trivial⟩
        | succ k2 => cases k2 with
          | zero => simp only [div_ofRat_one, ofRat_iZero, ofRat_iNeg]; exact ⟨by grind, trivial⟩
          | succ _ => simp only [div_ofRat_one, ofRat_iZero, ofRat_iNeg]; exact ⟨by grind, trivial⟩
    · simp only [hcard, ite_false]
      have htr := profRevEndTrig_exact hrev (by rcases hrev with ⟨h, _⟩; omega)
      dsimp only at htr; rcases hteq : profRevEndTrig rev with ⟨rc, rs, dn⟩; rw [hteq] at htr
      have hdnNe := ofRat_pos_ne0 htr.1
      have hPythR : CReal.ofRat (rc : Rat) * CReal.ofRat (rc : Rat) +
          CReal.ofRat (rs : Rat) * CReal.ofRat (rs : Rat) =
          CReal.ofRat (dn : Rat) * CReal.ofRat (dn : Rat) := by
        rw [← ofRat_iMul, ← ofRat_iMul, ← ofRat_iAdd, htr.2.2.2.2.2.2, ofRat_iMul]
      simp only [ofRat_iMul]; exact ⟨by grind, by grind⟩
/-- **BY CONSTRUCTION** Revolve Meridian Start/End Caps Exactness. -/
public theorem prof_revolve_caps_exact {rev : ProfRevolveParamsModel}
    (hrev : ProfRevolveParamsWf rev) (hpart : rev.full360 = 0) (r z : Int) :
    PointOnProfSurf (profVert3ToPt3 (profRevStationVert rev 0 r z)) (profRevStartCapSurf rev) ∧
    PointOnProfSurf (profVert3ToPt3 (profRevStationVert rev (profRevNumSectors rev) r z))
      (profRevEndCapSurf rev) := by
  rcases hrev.2 hpart with ⟨hqq, htd1, htdB, htn0, htnLt, hpos⟩
  refine ⟨?_, ?_⟩
  · unfold PointOnProfSurf profVert3ToPt3 profRevStationVert profRevStartCapSurf profSurfPlane
    simp only [ite_true]
    by_cases hr : r = 0
    · simp only [hr, ite_true, div_ofRat_one, ofRat_iZero]; grind
    · simp only [hr, ite_false, Nat.zero_le, or_true, ite_true, div_ofRat_one, ofRat_iZero]; grind
  · unfold PointOnProfSurf profVert3ToPt3 profRevStationVert profRevEndCapSurf profRevNumSectors
      profSurfPlane
    simp only [hpart, show (0 : Nat) ≠ 1 by decide, ite_false, ite_true]
    by_cases hr : r = 0
    · simp only [hr, ite_true, div_ofRat_one, ofRat_iZero]; grind
    · simp only [hr, ite_false]
      by_cases htnPos : 0 < rev.tNum
      · simp only [htnPos, ite_true, show ¬ (rev.qQuads + 1 ≤ rev.qQuads) by omega]
        have htr := profRevEndTrig_exact hrev hpart; dsimp only at htr
        rcases hteq : profRevEndTrig rev with ⟨rc, rs, dn⟩; rw [hteq] at htr
        have hdnNe := ofRat_pos_ne0 htr.1
        simp only [ofRat_iNeg, ofRat_iZero]; grind
      · simp only [htnPos, ite_false, Nat.add_zero]
        rcases hq : rev.qQuads with _ | _ | _ | _
        · omega
        · simp only [Nat.le_refl, or_true, ite_true, ofRat_iNeg, ofRat_iZero, ofRat_iOne]; grind
        · simp only [Nat.le_refl, or_true, ite_true, ofRat_iNeg, ofRat_iZero, ofRat_iOne]; grind
        · simp only [Nat.le_refl, or_true, ite_true, ofRat_iNeg, ofRat_iZero, ofRat_iOne]; grind
/-- **BY CONSTRUCTION** Analytic Surface Inclusion Theorem for ALL 5 Revolved Surface Kinds
(`PLANE`, `CYLINDER`, `CONE`, `SPHERE`, `TORUS`). -/
public theorem prof_revolve_surfaces_exact {s : ProfSegModel} {rev : ProfRevolveParamsModel}
    (hwf : ProfSegWf 1 s) (_hact : profRevSegActive s = 1) (hrev : ProfRevolveParamsWf rev) :
    let sf := profRevClassifySeg s
    (∀ k, PointOnProfSurf (profVert3ToPt3 (profRevStationVert rev k s.x0 s.y0)) sf ∧
          PointOnProfSurf (profVert3ToPt3 (profRevStationVert rev k s.x1 s.y1)) sf) ∧
    (∀ (c sAng : CReal), c * c + sAng * sAng = (1 : CReal) →
      (s.kind = 0 → s.y0 = s.y1 →
        ∀ rho : CReal,
          PointOnProfSurf (revolveMeridianPt rho (CReal.ofRat (s.y0 : Rat)) c sAng) sf) ∧
      (s.kind = 0 → s.y0 ≠ s.y1 → s.x0 = s.x1 →
        ∀ z : CReal, PointOnProfSurf (revolveMeridianPt (CReal.ofRat (s.x0 : Rat)) z c sAng) sf) ∧
      (s.kind = 0 → s.y0 ≠ s.y1 → s.x0 ≠ s.x1 →
        ∀ t : CReal,
          let rho := CReal.ofRat (s.x0 : Rat) + t * CReal.ofRat ((s.x1 - s.x0) : Rat)
          let z := CReal.ofRat (s.y0 : Rat) + t * CReal.ofRat ((s.y1 - s.y0) : Rat)
          PointOnProfSurf (revolveMeridianPt rho z c sAng) sf) ∧
      (s.kind ≠ 0 → s.cx = 0 →
        ∀ (rho z : CReal),
          rho * rho + (z - CReal.ofRat (s.cy : Rat)) * (z - CReal.ofRat (s.cy : Rat)) =
            CReal.ofRat (profSqDist2D s.x0 s.y0 s.cx s.cy : Rat) →
          PointOnProfSurf (revolveMeridianPt rho z c sAng) sf) ∧
      (s.kind ≠ 0 → s.cx ≠ 0 →
        ∀ (rho z : CReal),
          (rho - CReal.ofRat (s.cx : Rat)) * (rho - CReal.ofRat (s.cx : Rat)) +
            (z - CReal.ofRat (s.cy : Rat)) * (z - CReal.ofRat (s.cy : Rat)) =
            CReal.ofRat (profSqDist2D s.x0 s.y0 s.cx s.cy : Rat) →
          PointOnProfSurf (revolveMeridianPt rho z c sAng) sf)) := by
  have hPtOn : ∀ (x y z rho : CReal), x * x + y * y = rho * rho →
      (s.kind = 0 → s.y0 = s.y1 → z = CReal.ofRat (s.y0 : Rat) →
        PointOnProfSurf (x, y, z) (profRevClassifySeg s)) ∧
      (s.kind = 0 → s.y0 ≠ s.y1 → s.x0 = s.x1 → rho = CReal.ofRat (s.x0 : Rat) →
        PointOnProfSurf (x, y, z) (profRevClassifySeg s)) ∧
      (s.kind = 0 → s.y0 ≠ s.y1 → s.x0 ≠ s.x1 →
        rho * CReal.ofRat ((s.y1 - s.y0) : Rat) =
          CReal.ofRat (s.x0 : Rat) * CReal.ofRat ((s.y1 - s.y0) : Rat) +
          (z - CReal.ofRat (s.y0 : Rat)) * CReal.ofRat ((s.x1 - s.x0) : Rat) →
        PointOnProfSurf (x, y, z) (profRevClassifySeg s)) ∧
      (s.kind ≠ 0 → s.cx = 0 →
        rho * rho + (z - CReal.ofRat (s.cy : Rat)) * (z - CReal.ofRat (s.cy : Rat)) =
          CReal.ofRat (profSqDist2D s.x0 s.y0 s.cx s.cy : Rat) →
        PointOnProfSurf (x, y, z) (profRevClassifySeg s)) ∧
      (s.kind ≠ 0 → s.cx ≠ 0 →
        (rho - CReal.ofRat (s.cx : Rat)) * (rho - CReal.ofRat (s.cx : Rat)) +
          (z - CReal.ofRat (s.cy : Rat)) * (z - CReal.ofRat (s.cy : Rat)) =
          CReal.ofRat (profSqDist2D s.x0 s.y0 s.cx s.cy : Rat) →
        PointOnProfSurf (x, y, z) (profRevClassifySeg s)) := by
    intro x y z rho hxy; refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hk hz hzeq; unfold PointOnProfSurf profRevClassifySeg profSurfPlane
      simp only [hk, hz, ite_true, hzeq, ofRat_iNeg, ofRat_iMul, ofRat_iZero]; grind
    · intro hk hzne hr hreq
      unfold PointOnProfSurf profRevClassifySeg profSurfPlane profSurfCylinder
      simp only [hk, hzne, hr, ite_true, ite_false, show (2 : Nat) ≠ 1 by decide, ofRat_iMul,
        ofRat_iZero]
      grind
    · intro hk hzne hrne hlin
      unfold PointOnProfSurf profRevClassifySeg profSurfPlane profSurfCylinder profSurfCone
      simp only [hk, hzne, hrne, ite_true, ite_false, show (3 : Nat) ≠ 1 by decide,
        show (3 : Nat) ≠ 2 by decide]
      simp only [ofRat_iSub] at hlin ⊢; grind
    · intro hArc hcx hsph
      unfold PointOnProfSurf profRevClassifySeg profSurfPlane profSurfCylinder profSurfCone
        profSurfSphere
      simp only [hArc, hcx, ite_false, ite_true, show (4 : Nat) ≠ 1 by decide,
        show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 3 by decide]; grind
    · intro hArc hcx htor
      unfold PointOnProfSurf profRevClassifySeg profSurfPlane profSurfCylinder profSurfCone
        profSurfSphere profSurfTorus
      simp only [hArc, hcx, ite_false, ite_true, show (5 : Nat) ≠ 1 by decide, show (5 : Nat) ≠ 2 by
        decide,
        show (5 : Nat) ≠ 3 by decide, show (5 : Nat) ≠ 4 by decide]
      have hq : x * x + y * y + (z - CReal.ofRat (s.cy : Rat)) * (z - CReal.ofRat (s.cy : Rat)) +
          CReal.ofRat (s.cx : Rat) * CReal.ofRat (s.cx : Rat) -
          CReal.ofRat (profSqDist2D s.x0 s.y0 s.cx s.cy : Rat) =
          CReal.ofRat (2 : Rat) * CReal.ofRat (s.cx : Rat) * rho := by
        change _ = (2 : CReal) * CReal.ofRat (s.cx : Rat) * rho; grind
      rw [hq]
      change ((2 : CReal) * CReal.ofRat (s.cx : Rat) * rho) * ((2 : CReal) * CReal.ofRat (s.cx :
        Rat) * rho) =
        (4 : CReal) * (CReal.ofRat (s.cx : Rat) * CReal.ofRat (s.cx : Rat)) * (x * x + y * y); grind
  refine ⟨?_, ?_⟩
  · intro k
    have hp0 := profRevStationVert_radius_exact hrev k s.x0 s.y0
    have hp1 := profRevStationVert_radius_exact hrev k s.x1 s.y1
    have h0 := hPtOn (profVert3ToPt3 (profRevStationVert rev k s.x0 s.y0)).1
      (profVert3ToPt3 (profRevStationVert rev k s.x0 s.y0)).2.1
      (profVert3ToPt3 (profRevStationVert rev k s.x0 s.y0)).2.2 (CReal.ofRat (s.x0 : Rat)) hp0.1
    have h1 := hPtOn (profVert3ToPt3 (profRevStationVert rev k s.x1 s.y1)).1
      (profVert3ToPt3 (profRevStationVert rev k s.x1 s.y1)).2.1
      (profVert3ToPt3 (profRevStationVert rev k s.x1 s.y1)).2.2 (CReal.ofRat (s.x1 : Rat)) hp1.1
    refine ⟨?_, ?_⟩
    · by_cases hk : s.kind = 0
      · by_cases hz : s.y0 = s.y1
        · exact h0.1 hk hz hp0.2
        · by_cases hr : s.x0 = s.x1
          · exact h0.2.1 hk hz hr rfl
          · exact h0.2.2.1 hk hz hr (by rw [hp0.2]; grind)
      · by_cases hcx : s.cx = 0
        · apply h0.2.2.2.1 hk hcx; rw [hp0.2]; unfold profSqDist2D
          simp only [hcx, Int.sub_zero, ofRat_iAdd, ofRat_iMul, ofRat_iSub]
        · apply h0.2.2.2.2 hk hcx; rw [hp0.2]; unfold profSqDist2D
          simp only [ofRat_iAdd, ofRat_iMul, ofRat_iSub]
    · by_cases hk : s.kind = 0
      · by_cases hz : s.y0 = s.y1
        · exact h1.1 hk hz (by rw [hp1.2, hz])
        · by_cases hr : s.x0 = s.x1
          · exact h1.2.1 hk hz hr (by rw [hr])
          · exact h1.2.2.1 hk hz hr (by rw [hp1.2]; grind)
      · have hEqR := (hwf.2.2.2.2.2.2.2.2.2 hk).2
        by_cases hcx : s.cx = 0
        · apply h1.2.2.2.1 hk hcx; rw [hp1.2, hEqR]; unfold profSqDist2D
          simp only [hcx, Int.sub_zero, ofRat_iAdd, ofRat_iMul, ofRat_iSub]
        · apply h1.2.2.2.2 hk hcx; rw [hp1.2, hEqR]; unfold profSqDist2D
          simp only [ofRat_iAdd, ofRat_iMul, ofRat_iSub]
  · intro c sAng hcs
    have hxy : ∀ rho : CReal, (rho * c) * (rho * c) + (rho * sAng) * (rho * sAng) = rho * rho := by
      intro rho; grind
    exact ⟨fun hk hz rho => (hPtOn _ _ _ rho (hxy rho)).1 hk hz rfl,
           fun hk hzne hr z => (hPtOn _ _ _ (CReal.ofRat (s.x0 : Rat)) (hxy _)).2.1 hk hzne hr rfl,
           fun hk hzne hrne t => (hPtOn _ _ _ _ (hxy _)).2.2.1 hk hzne hrne (by grind),
           fun hArc hcx rho z hsph => (hPtOn _ _ _ rho (hxy rho)).2.2.2.1 hArc hcx hsph,
           fun hArc hcx rho z htor => (hPtOn _ _ _ rho (hxy rho)).2.2.2.2 hArc hcx htor⟩
/-- **BY CONSTRUCTION** Exact `Set3` Revolved-Solid Equivalence. -/
public theorem prof_revolve_set3_membership_iff (InMeridian2D : CReal → CReal → Prop)
    {rho z c sAng : CReal} (hrho : (0 : CReal) ≤ rho) (hcs : c * c + sAng * sAng = (1 : CReal)) :
    RevolveSet3Full InMeridian2D (revolveMeridianPt rho z c sAng) ↔ InMeridian2D rho z := by
  unfold RevolveSet3Full revolveMeridianPt
  constructor
  · rintro ⟨rho', hrho', heq, hin⟩
    have hdiff : (rho' - rho) * (rho' + rho) = (0 : CReal) := by grind
    rcases CReal.mul_eq_zero_iff.mp hdiff with h1 | h2
    · have hreq := CReal.sub_eq_zero_iff.mp h1; rwa [← hreq]
    · have hle : rho' ≤ (0 : CReal) := by grind
      have hrho'0 := CReal.le_antisymm hle hrho'
      have hrho0 : rho = (0 : CReal) := by grind
      rwa [hrho0, ← hrho'0]
  · intro hin; exact ⟨rho, hrho, by grind, hin⟩
public theorem list_getD_eq_pp {α : Type} [Inhabited α] (xs : List α) (i : Nat)
    (hi : i < xs.length) : xs.getD i default = xs[i]'hi := by simp [List.getD, hi]
public theorem list_take_succ_drop_pp {α : Type} (xs : List α) (st j : Nat)
    (h : st + j < xs.length) :
    (xs.drop st).take (j + 1) = (xs.drop st).take j ++ [xs[st + j]'h] := by
  rw [List.take_succ_eq_append_getElem (by simp; omega), List.getElem_drop]
public theorem list_range_succ_map_pp {α : Type} (n : Nat) (f : Nat → α) :
    (List.range (n + 1)).map f = (List.range n).map f ++ [f n] := by
  rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
public theorem list_range_succ_flatMap_pp {α : Type} (n : Nat) (f : Nat → List α) :
    (List.range (n + 1)).flatMap f = (List.range n).flatMap f ++ f n := by
  rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
public theorem list_take_add_pp {α : Type} (xs : List α) (a b : Nat) :
    xs.take (a + b) = xs.take a ++ (xs.drop a).take b := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    cases a with
    | zero => simp
    | succ a => simp only [Nat.succ_add, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
                exact congrArg (x :: ·) (ih a)
public theorem profRevVerts_take_len_pp (segs : List ProfSegModel) (rev : ProfRevolveParamsModel)
    (k : Nat) (hk : k ≤ segs.length) :
    ((segs.take k).flatMap (profRevSegVerts rev)).length =
      profRevVertPrefix (profRevNumStations rev) segs k := by
  induction k with
  | zero => simp [profRevVertPrefix]
  | succ k ih =>
    have hlt : k < segs.length := by omega
    rw [List.take_succ_eq_append_getElem hlt, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append, ih (by omega)]
    simp only [profRevVertPrefix, list_getD_eq_pp segs k hlt, profRevSegVerts, profRevVertStride]
    split <;> simp
public theorem profRevPrefix_mono_pp (nSt : Nat) (segs : List ProfSegModel) {a b : Nat}
    (hab : a ≤ b) :
    profRevVertPrefix nSt segs a ≤ profRevVertPrefix nSt segs b ∧
    profRevActivePrefix segs a ≤ profRevActivePrefix segs b ∧
    ∀ nSec, profRevHePrefix nSec segs a ≤ profRevHePrefix nSec segs b := by
  induction hab with
  | refl => exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ => Nat.le_refl _⟩
  | step _ ih =>
    exact ⟨by simp only [profRevVertPrefix]; omega, by simp only [profRevActivePrefix]; omega,
      fun nSec => by simp only [profRevHePrefix]; have := ih.2.2 nSec; omega⟩
public theorem profRevPrefix_bounds_pp (segs : List ProfSegModel) (rev : ProfRevolveParamsModel)
    (hWf : ProfRevolveParamsWf rev) (k : Nat) :
    profRevVertPrefix (profRevNumStations rev) segs k ≤ 5 * k ∧
    profRevActivePrefix segs k ≤ k ∧
    profRevHePrefix (profRevNumSectors rev) segs k ≤ 16 * k := by
  have hSec : profRevNumSectors rev ≤ 4 := by
    unfold profRevNumSectors; rcases hWf with ⟨hf, h0⟩
    by_cases h1 : rev.full360 = 1
    · simp [h1]
    · have := h0 (by omega); simp [h1]; split <;> omega
  have hSt : profRevNumStations rev ≤ 5 := by unfold profRevNumStations; split <;> omega
  induction k with
  | zero => simp [profRevVertPrefix, profRevActivePrefix, profRevHePrefix]
  | succ k ih =>
    have h1 : profRevVertStride (profRevNumStations rev) (segs.getD k default) ≤ 5 := by
      unfold profRevVertStride; split <;> omega
    have h2 : profRevSegActive (segs.getD k default) ≤ 1 := by
      unfold profRevSegActive; split <;> omega
    have h3 : profRevSegHeCnt (segs.getD k default) ≤ 4 := by
      unfold profRevSegHeCnt; split <;> (try split) <;> omega
    refine ⟨by simp only [profRevVertPrefix]; omega, by simp only [profRevActivePrefix]; omega, ?_⟩
    simp only [profRevHePrefix]
    have hmul : profRevNumSectors rev * profRevSegHeCnt (segs.getD k default) ≤ 16 :=
      Nat.mul_le_mul hSec h3
    omega
public theorem profRevCap_len_pp (loops : List ProfLoopModel) (k : Nat) (hk : k ≤ loops.length)
    (f : Nat → Nat → ProfHeModel) :
    ((List.range k).flatMap fun l =>
      (List.range (loops.getD l default).segCount).map (f l)).length =
      ((loops.take k).map ProfLoopModel.segCount).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [list_range_succ_flatMap_pp, List.length_append, ih (by omega),
      list_getD_eq_pp loops k (by omega), List.take_succ_eq_append_getElem (by omega),
      List.map_append, List.sum_append]; simp
public theorem profRevBandSurfs_take_len (segs : List ProfSegModel) :
    ∀ k, k ≤ segs.length → ((segs.take k).flatMap fun s =>
        if profRevSegActive s = 0 then [] else [profRevClassifySeg s]).length =
      profRevActivePrefix segs k
  | 0, _ => by simp [profRevActivePrefix]
  | k + 1, hk => by
    rw [List.take_succ_eq_append_getElem (by omega), List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append, profRevBandSurfs_take_len segs k
        (by omega)]
    simp only [profRevActivePrefix, list_getD_eq_pp segs k (by omega)]
    unfold profRevSegActive; split <;> simp
/-! ## 7. `100%` `#assert_std3` Guard on All Public Theorems -/
#assert_std3 list_getD_eq_pp
#assert_std3 list_take_succ_drop_pp
#assert_std3 list_range_succ_map_pp
#assert_std3 list_range_succ_flatMap_pp
#assert_std3 list_take_add_pp
#assert_std3 profRevVerts_take_len_pp
#assert_std3 profRevPrefix_mono_pp
#assert_std3 profRevPrefix_bounds_pp
#assert_std3 profRevCap_len_pp
#assert_std3 profRevBandSurfs_take_len
#assert_std3 profSqDist2D_bounds
#assert_std3 profShoelaceTerm_bounds
#assert_std3 profLoopArea2Prefix_bounds
#assert_std3 profRevEndTrig_exact
#assert_std3 profRevStationVert_bounds
#assert_std3 profLoopPrevNext_inv
#assert_std3 profLoopsPartition_sum
#assert_std3 profLoopsPartition_getElem
#assert_std3 profLoopsPartition_locate
#assert_std3 profLoopsPartition_disjoint
#assert_std3 profExtrudeHes_length
#assert_std3 prof_extrude_watertight
#assert_std3 prof_extrude_euler_poincare
#assert_std3 prof_extrude_set3_exact
#assert_std3 prof_extrude_line_side_exact
#assert_std3 prof_extrude_arc_side_exact
#assert_std3 profRevHePrefix_even
#assert_std3 profRevHes_length
#assert_std3 prof_revolve_watertight
#assert_std3 prof_revolve_360_watertight
#assert_std3 prof_revolve_partial_watertight
#assert_std3 prof_revolve_euler_offaxis_360
#assert_std3 prof_revolve_euler_offaxis_partial
#assert_std3 profRevStationVert_radius_exact
#assert_std3 prof_revolve_caps_exact
#assert_std3 prof_revolve_surfaces_exact
#assert_std3 prof_revolve_set3_membership_iff
#assert_std3 profRevBandSectorHes_len
end LeanQbe.T.Examples.BRep.Proofs
