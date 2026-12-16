/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.Engine
public import LeanQbe.T.Examples.Clipper2.Proofs.EngineSweepBaseMath
import LeanQbe.T.Examples.Clipper2.Proofs.CoreMath
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit

/-! Exact-`ℚ` scanbeam `Union` winding equivalence & canonical idempotence. -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

public section

/-! ### Off-Boundary Winding Equivalence (`unionEdgesExactQ_winding_eq`) -/

private theorem edgeWindQ_xAt (a b q : PtQ) : (a.y ≤ q.y → q.y < b.y → edgeWindQ a b q = if xAtYQ a
    b q.y < q.x then 1 else 0) ∧ (b.y ≤ q.y → q.y < a.y → edgeWindQ a b q = if xAtYQ a b q.y < q.x
    then -1 else 0) ∧ ((a.y ≤ q.y ∧ b.y ≤ q.y) ∨ (q.y < a.y ∧ q.y < b.y) → edgeWindQ a b q = 0) :=
    by
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h => ?_⟩
  · have hlt := rat_lt_of_le_of_lt h1 h2; have hdp := (Rat.lt_iff_sub_pos _ _).mp hlt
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
  · have hlt := rat_lt_of_le_of_lt h1 h2; have hdp := (Rat.lt_iff_sub_pos _ _).mp hlt
    have hnh : a.y ≠ b.y := fun he => Rat.lt_irrefl (he ▸ hlt)
    have hid : crossPtQ a b q = (a.y - b.y) * (q.x - xAtYQ a b q.y) := by
      rw [crossPtQ_eq_xAtYQ hnh q]; grind
    have hiff : crossPtQ a b q > 0 ↔ xAtYQ a b q.y < q.x := by
      rw [hid]; refine ⟨fun hc => if hx : xAtYQ a b q.y < q.x then hx else ?_, fun hx => Rat.mul_pos
        hdp ((Rat.lt_iff_sub_pos _ _).mp hx)⟩
      have hm := Rat.mul_nonneg (Rat.le_of_lt hdp) ((Rat.le_iff_sub_nonneg _ _).mp (Rat.not_lt.mp
        hx))
      rw [← r_neg_sub (xAtYQ a b q.y) q.x, Rat.mul_neg] at hm
      exact absurd hc (Rat.not_lt.mpr ((Rat.le_iff_sub_nonneg _ _).mpr
        (by rw [Rat.sub_eq_add_neg 0, Rat.zero_add]; exact hm)))
    unfold edgeWindQ; dsimp only; simp only [Rat.not_le.mpr h2, h1, true_and, hiff, ↓reduceIte]
  · unfold edgeWindQ; dsimp only
    exact h.elim (fun p => by simp [p.1, Rat.not_lt.mpr p.2])
      fun p => by simp [Rat.not_le.mpr p.1, Rat.not_le.mpr p.2]
private theorem fillPred_zero (fr : FillRule) : fillPred fr 0 = false := by cases fr <;> rfl
private theorem slabStepOpt_wind (fr : FillRule) (up dn : List DirectedEdgeQ) (yLo yHi yMid xm :
    Rat) (q : PtQ) (wPrev wCurr : Int) (hyLo : yLo ≤ q.y) (hyHi : q.y < yHi) (hspan : ∀ x ∈ up ++
    dn, x.a.y ≠ x.b.y) (e0 : DirectedEdgeQ) (hf : (up ++ dn).find? (fun e => decide (xAtYQ e.a e.b
    yMid = xm)) = some e0) : totalWindingEdgesQ (slabStepOpt fr up dn yLo yHi yMid xm wPrev
    wCurr).toList q = if xAtYQ e0.a e0.b q.y < q.x then (if fillPred fr wCurr then 1 else 0) - (if
    fillPred fr wPrev then 1 else 0) else 0 := by
  have hneY : yLo ≠ yHi := fun h => Rat.lt_irrefl (rat_lt_of_le_of_lt hyLo (h ▸ hyHi))
  have hnh := hspan e0 (List.mem_of_find?_eq_some hf); unfold slabStepOpt; rw [hf]
  have hwu : totalWindingEdgesQ [clipEdgeQ e0 yLo yHi] q = if xAtYQ e0.a e0.b q.y < q.x then 1 else
      0 := by
    unfold clipEdgeQ; rw [totalWindingEdgesQ_cons, (edgeWindQ_xAt _ _ q).1 hyLo hyHi,
      xAtYQ_clip e0.a e0.b yLo yHi q.y hnh hneY]; exact Int.add_zero _
  have hwd : totalWindingEdgesQ [clipEdgeQ e0 yHi yLo] q = if xAtYQ e0.a e0.b q.y < q.x then -1 else
      0 := by
    unfold clipEdgeQ; rw [totalWindingEdgesQ_cons, (edgeWindQ_xAt _ _ q).2.1 hyLo hyHi,
      xAtYQ_symm hneY, xAtYQ_clip e0.a e0.b yLo yHi q.y hnh hneY]; exact Int.add_zero _
  have h0 : totalWindingEdgesQ [] q = 0 := rfl
  cases fillPred fr wPrev <;> cases fillPred fr wCurr <;> dsimp only <;>
    by_cases hx : xAtYQ e0.a e0.b q.y < q.x <;> simp [hwu, hwd, h0, hx]
private theorem pairwise_head_last_bounds {l : List Rat} {a z : Rat} (hpw : l.Pairwise (· < ·)) (ha
    : l.head? = some a) (hz : l.getLast? = some z) : ∀ y ∈ l, a ≤ y ∧ y ≤ z := by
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
      exact fun y hy => (List.mem_cons.mp hy).elim (fun ey => ⟨ey ▸ Rat.le_refl, ey ▸ Rat.le_trans
        (Rat.le_of_lt (p.1 x2 (List.mem_cons_self ..))) (ihl p.2 rfl hz' x2 (List.mem_cons_self
        ..)).2⟩) fun hm => ⟨Rat.le_of_lt (p.1 y hm), (ihl p.2 rfl hz' y hm).2⟩
private theorem winding_slab_decomp (l : List DirectedEdgeQ) (scanY : List Rat) (yLo yHi : Rat) (q :
    PtQ) (hyLt : yLo < yHi) (hyLo : yLo ≤ q.y) (hyHi : q.y < yHi) (hle_y : ∀ y ∈ scanY, y ≤ yLo ∨
    yHi ≤ y) (hall : ∀ e ∈ l, e.a.y ∈ scanY ∧ e.b.y ∈ scanY) : totalWindingEdgesQ l q = ((l.filter
    fun e => decide (e.a.y ≤ yLo ∧ yHi ≤ e.b.y)).countP (fun e => decide (xAtYQ e.a e.b q.y < q.x))
    : Int) - ((l.filter fun e => decide (e.b.y ≤ yLo ∧ yHi ≤ e.a.y)).countP (fun e => decide (xAtYQ
    e.a e.b q.y < q.x)) : Int) := by
  have hnhi : ∀ y, y ≤ yLo → ¬ (yHi ≤ y) := fun y hy h => Rat.lt_irrefl (rat_lt_of_lt_of_le hyLt
    (Rat.le_trans h hy))
  have hnlo : ∀ y, yHi ≤ y → ¬ (y ≤ yLo) := fun y hy h => Rat.lt_irrefl (rat_lt_of_lt_of_le hyLt
    (Rat.le_trans hy h))
  induction l with
  | nil => rfl
  | cons e rest ih =>
    have he := hall e (List.mem_cons_self ..)
    rw [totalWindingEdgesQ_cons, ih fun x hx => hall x (List.mem_cons_of_mem _ hx)]
    rcases hle_y e.a.y he.1 with haL | haH <;> rcases hle_y e.b.y he.2 with hbL | hbH
    · rw [(edgeWindQ_xAt e.a e.b q).2.2 (Or.inl ⟨Rat.le_trans haL hyLo, Rat.le_trans hbL hyLo⟩),
        Int.zero_add]
      simp [hnhi _ haL, hnhi _ hbL]
    · rw [(edgeWindQ_xAt e.a e.b q).1 (Rat.le_trans haL hyLo) (rat_lt_of_lt_of_le hyHi hbH)]
      simp only [List.filter_cons, haL, hbH, hnlo _ hbH, and_self, false_and, decide_true,
        decide_false, Bool.false_eq_true, ↓reduceIte, List.countP_cons]
      by_cases hx : xAtYQ e.a e.b q.y < q.x <;> simp [hx, Int.natCast_add] <;> grind
    · rw [(edgeWindQ_xAt e.a e.b q).2.1 (Rat.le_trans hbL hyLo) (rat_lt_of_lt_of_le hyHi haH)]
      simp only [List.filter_cons, hbL, haH, hnlo _ haH, and_self, false_and, decide_true,
        decide_false, Bool.false_eq_true, ↓reduceIte, List.countP_cons]
      by_cases hx : xAtYQ e.a e.b q.y < q.x <;> simp [hx, Int.natCast_add] <;> grind
    · rw [(edgeWindQ_xAt e.a e.b q).2.2 (Or.inr ⟨rat_lt_of_lt_of_le hyHi haH, rat_lt_of_lt_of_le
        hyHi hbH⟩), Int.zero_add]
      simp [hnlo _ haH, hnlo _ hbH]
private theorem winding_out_eq_slab (fr : FillRule) (es : List DirectedEdgeQ) (yLo yHi : Rat) (q :
    PtQ) (hslab : (yLo, yHi) ∈ scanSlabsQ (scanYsQ es)) (hyLo : yLo ≤ q.y) (hyHi : q.y < yHi) :
    totalWindingEdgesQ (unionEdgesExactQ fr es) q = totalWindingEdgesQ (slabEmitQ fr es yLo yHi) q
    := by
  have hpwY := scanYsQ_pairwise es; have hyLt := (scanSlabsQ_mem_props hpwY (yLo, yHi) hslab).1
  have hfeq : ∀ l : List DirectedEdgeQ, totalWindingEdgesQ l q = totalWindingEdgesQ (l.filter fun e
      => decide (edgeWindQ e.a e.b q ≠ 0)) q := fun l => by
    induction l with
    | nil => rfl
    | cons e _ ih =>
      rw [totalWindingEdgesQ_cons, ih]; simp only [List.filter_cons]
      by_cases h0 : edgeWindQ e.a e.b q = 0 <;> simp [h0, totalWindingEdgesQ_cons]
  rw [hfeq (unionEdgesExactQ fr es), hfeq (slabEmitQ fr es yLo yHi)]
  refine totalWindingEdgesQ_nodup_eq _ _ q ((unionEdgesExactQ_nodup fr es).filter _)
    ((slabEmitQ_spec fr es yLo yHi hyLt).2.2.filter _) fun e => ?_
  simp only [List.mem_filter, decide_eq_true_eq]
  refine ⟨fun p => ⟨?_, p.2⟩, fun p => ⟨(sortDedup_mem edgeQLt _ e).mpr (List.mem_flatMap.mpr ⟨(yLo,
    yHi), hslab, p.1⟩), p.2⟩⟩
  rcases unionEdgesExactQ_slab p.1 with ⟨a, b, hs, he_s, hab⟩
  by_cases heq : (a, b) = (yLo, yHi)
  · injection heq with h1 h2; subst h1 h2; exact he_s
  · exfalso; have hm := (slabEmitQ_ends hab he_s).2.2
    have hlo_e : a ≤ e.a.y ∧ a ≤ e.b.y := hm.2.2.elim (fun h => ⟨h.1 ▸ Rat.le_refl, h.2 ▸
      Rat.le_of_lt hab⟩) fun h => ⟨h.1 ▸ Rat.le_of_lt hab, h.2 ▸ Rat.le_refl⟩
    have hhi_e : e.a.y ≤ b ∧ e.b.y ≤ b := hm.2.2.elim (fun h => ⟨h.1 ▸ Rat.le_of_lt hab, h.2 ▸
      Rat.le_refl⟩) fun h => ⟨h.1 ▸ Rat.le_refl, h.2 ▸ Rat.le_of_lt hab⟩
    exact p.2 ((edgeWindQ_xAt e.a e.b q).2.2 ((scanSlabsQ_disjoint hpwY _ hs _ hslab heq).elim (fun
      hle => Or.inl ⟨Rat.le_trans hhi_e.1 (Rat.le_trans hle hyLo), Rat.le_trans hhi_e.2
      (Rat.le_trans hle hyLo)⟩) fun hle => Or.inr ⟨rat_lt_of_lt_of_le hyHi (Rat.le_trans hle
      hlo_e.1), rat_lt_of_lt_of_le hyHi (Rat.le_trans hle hlo_e.2)⟩))
private theorem slabSweepQ_winding_on_slab (fr : FillRule) (es : List DirectedEdgeQ)
    (yLo yHi : Rat) (q : PtQ) (hslab : (yLo, yHi) ∈ scanSlabsQ (scanYsQ es))
    (hyLo : yLo ≤ q.y) (hyHi : q.y < yHi) :
    let up := slabUpQ es yLo yHi; let dn := slabDnQ es yLo yHi
    totalWindingEdgesQ (slabEmitQ fr es yLo yHi) q =
      if fillPred fr ((up.countP fun e => decide (xAtYQ e.a e.b q.y < q.x) : Int) -
                      (dn.countP fun e => decide (xAtYQ e.a e.b q.y < q.x) : Int))
      then 1 else 0 := by
  dsimp only; rw [slabEmitQ_eq]
  let up := slabUpQ es yLo yHi; let dn := slabDnQ es yLo yHi
  let yMid := (yLo + yHi) / 2; let xs := slabXsQ up dn yMid
  change totalWindingEdgesQ (slabSweepQ fr up dn yLo yHi yMid 0 xs) q = _
  have hyLt := (scanSlabsQ_mem_props (scanYsQ_pairwise es) (yLo, yHi) hslab).1
  have hsp := slabUpDn_span es yLo yHi; have hpwX : xs.Pairwise (· < ·) := sortDedup_rat_pairwise _
  have hspan : ∀ x ∈ up ++ dn, x.a.y ≠ x.b.y := fun x hx => span_nh hyLt (hsp x hx).2
  have hxs_m : ∀ x, x ∈ xs ↔ x ∈ (up ++ dn).map fun e => xAtYQ e.a e.b yMid := fun x =>
    sortDedup_mem _ _ x
  have hmono_x : ∀ e1 ∈ up ++ dn, ∀ e2 ∈ up ++ dn,
      (xAtYQ e1.a e1.b yMid = xAtYQ e2.a e2.b yMid → xAtYQ e1.a e1.b q.y = xAtYQ e2.a e2.b q.y) ∧
      (xAtYQ e1.a e1.b yMid < xAtYQ e2.a e2.b yMid → xAtYQ e1.a e1.b q.y ≤ xAtYQ e2.a e2.b q.y) :=
    fun e1 h1 e2 h2 =>
      let p1 := hsp e1 h1; let p2 := hsp e2 h2; let hm := mid_between hyLt
      ⟨fun heq => slab_collinear_of_eq_at es yLo yHi yMid hslab hm.1 hm.2 e1 e2 p1.1 p2.1 p1.2 p2.2
        heq q.y,
       fun hlt => slab_order_preserved es yLo yHi q.y hslab hyLo (Rat.le_of_lt hyHi) e1 e2 p1.1 p2.1
         p1.2 p2.2 hlt⟩
  let isLeftX (xm : Rat) : Bool :=
    match (up ++ dn).find? fun e => decide (xAtYQ e.a e.b yMid = xm) with
    | none => false | some e => decide (xAtYQ e.a e.b q.y < q.x)
  let netStep (xm : Rat) : Int :=
    (up.countP fun e => decide (xAtYQ e.a e.b yMid = xm) : Int) -
    (dn.countP fun e => decide (xAtYQ e.a e.b yMid = xm) : Int)
  have hall_xs : ∀ xm ∈ xs, ∃ e ∈ up ++ dn, xAtYQ e.a e.b yMid = xm := fun xm hxm => List.mem_map.mp
    ((hxs_m xm).mp hxm)
  have hmono_l : ∀ x1 ∈ xs, ∀ x2 ∈ xs, x1 < x2 → isLeftX x2 = true → isLeftX x1 = true := by
    intro x1 hx1 x2 _ hlt h2; rcases hall_xs x1 hx1 with ⟨e1, he1, he1x⟩
    dsimp only [isLeftX] at h2 ⊢
    cases hf1 : (up ++ dn).find? (fun e => decide (xAtYQ e.a e.b yMid = x1)) with
    | none => have hc := List.find?_eq_none.mp hf1 e1 he1; simp [he1x] at hc
    | some e1' =>
      cases hf2 : (up ++ dn).find? (fun e => decide (xAtYQ e.a e.b yMid = x2)) with
      | none => rw [hf2] at h2; cases h2
      | some e2' =>
        rw [hf2] at h2
        have x1e : xAtYQ e1'.a e1'.b yMid = x1 :=
          of_decide_eq_true (by simpa using List.find?_some hf1)
        have x2e : xAtYQ e2'.a e2'.b yMid = x2 :=
          of_decide_eq_true (by simpa using List.find?_some hf2)
        exact decide_eq_true (rat_lt_of_le_of_lt ((hmono_x e1' (List.mem_of_find?_eq_some hf1) e2'
          (List.mem_of_find?_eq_some hf2)).2 (x1e.symm ▸ x2e.symm ▸ hlt)) (of_decide_eq_true h2))
  have htele : ∀ (xs' : List Rat) (wPrev : Int), xs'.Pairwise (· < ·) → (∀ xm ∈ xs', ∃ e ∈ up ++ dn,
      xAtYQ e.a e.b yMid = xm) → (∀ x1 ∈ xs', ∀ x2 ∈ xs', x1 < x2 → isLeftX x2 = true → isLeftX x1 =
      true) → totalWindingEdgesQ (slabSweepQ fr up dn yLo yHi yMid wPrev xs') q = (if fillPred fr
      (wPrev + (xs'.filter isLeftX).foldl (fun acc xm => acc + netStep xm) 0) then 1 else 0) - (if
      fillPred fr wPrev then 1 else 0) := by
    intro xs'; induction xs' with
    | nil => intro wPrev _ _ _; simp [slabSweepQ, totalWindingEdgesQ]
    | cons xm rest ih =>
      intro wPrev hpw hall hml; have p := List.pairwise_cons.mp hpw
      rcases hall xm (List.mem_cons_self ..) with ⟨e1, he1, he1x⟩
      cases hf : (up ++ dn).find? (fun e => decide (xAtYQ e.a e.b yMid = xm)) with
      | none => have hc := List.find?_eq_none.mp hf e1 he1; simp [he1x] at hc
      | some e0 =>
        have hstep : slabStepW up dn yMid xm wPrev = wPrev + netStep xm := by
          unfold slabStepW; dsimp only [netStep]; rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg,
            Int.add_assoc]
        rw [slabSweepQ_cons, totalWindingEdgesQ_append, slabStepOpt_wind fr up dn yLo yHi yMid xm q
          wPrev _ hyLo hyHi hspan e0 hf, hstep, ih (wPrev + netStep xm) p.2 (fun x hx => hall x
          (List.mem_cons_of_mem _ hx)) fun x1 h1 x2 h2 => hml x1 (List.mem_cons_of_mem _ h1) x2
          (List.mem_cons_of_mem _ h2)]
        have hlf : isLeftX xm = decide (xAtYQ e0.a e0.b q.y < q.x) := by
          show (match (up ++ dn).find? _ with | none => false | some e => _) = _; rw [hf]
        by_cases hlt : xAtYQ e0.a e0.b q.y < q.x
        · simp only [hlt, List.filter_cons, hlf.trans (decide_eq_true hlt), ↓reduceIte,
            List.foldl_cons, Int.zero_add]
          rw [foldl_int_shift netStep _ (netStep xm), ← Int.add_assoc, Int.add_comm (_ - _),
            i_sub_add_sub]
        · have hlF := hlf.trans (decide_eq_false hlt)
          have hnil : rest.filter isLeftX = [] := List.filter_eq_nil_iff.mpr fun x hx h => by
            have hm := hml xm (List.mem_cons_self ..) x (List.mem_cons_of_mem _ hx) (p.1 x hx) h
            rw [hlF] at hm; cases hm
          simp only [hlt, List.filter_cons, hlF, Bool.false_eq_true, ↓reduceIte, hnil,
            List.foldl_nil, Int.add_zero, Int.sub_self]
  have hxs_nd : (xs.filter isLeftX).Nodup :=
    (List.Pairwise.imp (by intro a b h heq; subst heq; exact Rat.lt_irrefl h) hpwX).filter _
  have h1 : ∀ (ls : List Rat) (v : Rat), ls.Nodup → ls.foldl (fun acc xm => acc + (if decide (v =
      xm) = true then (1 : Int) else 0)) 0 = if v ∈ ls then 1 else 0 := fun ls v => by
    induction ls with
    | nil => exact fun _ => rfl
    | cons y t iht =>
      intro hnd'; have p := List.nodup_cons.mp hnd'
      simp only [List.foldl_cons, Int.zero_add]; rw [foldl_int_shift, iht p.2]
      by_cases hvy : v = y <;> simp [hvy, p.1]
  have hcnt : ∀ (l : List DirectedEdgeQ), (∀ e ∈ l, e ∈ up ++ dn) → (l.countP fun e => decide (xAtYQ
      e.a e.b q.y < q.x) : Int) = (xs.filter isLeftX).foldl (fun acc xm => acc + (l.countP fun e =>
      decide (xAtYQ e.a e.b yMid = xm) : Int)) (0 : Int) := by
    intro l; induction l with
    | nil =>
      intro _; simp only [List.countP_nil, Int.natCast_zero]; symm
      induction xs.filter isLeftX with
      | nil => rfl
      | cons _ t iht => change t.foldl (fun acc _ => acc + (0 : Int)) (0 + 0) = 0; exact iht
    | cons e rest ihl =>
      intro hall; have hrec := ihl fun x hx => hall x (List.mem_cons_of_mem _ hx)
      have hsplit : (xs.filter isLeftX).foldl (fun acc xm => acc + ((e :: rest).countP fun x =>
          decide (xAtYQ x.a x.b yMid = xm) : Int)) (0 : Int) = (xs.filter isLeftX).foldl (fun acc xm
          => acc + (if decide (xAtYQ e.a e.b yMid = xm) = true then (1 : Int) else 0)) 0 +
          (xs.filter isLeftX).foldl (fun acc xm => acc + (rest.countP fun x => decide (xAtYQ x.a x.b
          yMid = xm) : Int)) 0 := by
        rw [← foldl_int_add]; congr 1; funext acc xm; simp only [List.countP_cons]
        cases decide (xAtYQ e.a e.b yMid = xm) <;> simp [Int.natCast_add, Int.add_comm]
      rw [hsplit, h1 (xs.filter isLeftX) (xAtYQ e.a e.b yMid) hxs_nd, ← hrec, List.countP_cons]
      have he_all := hall e (List.mem_cons_self ..)
      have hmem_iff : xAtYQ e.a e.b q.y < q.x ↔ xAtYQ e.a e.b yMid ∈ xs.filter isLeftX := by
        simp only [List.mem_filter, (hxs_m _).mpr (List.mem_map.mpr ⟨e, he_all, rfl⟩), true_and,
          isLeftX]
        cases hf : (up ++ dn).find? (fun x => decide (xAtYQ x.a x.b yMid = xAtYQ e.a e.b yMid)) with
        | none => have hc := List.find?_eq_none.mp hf e he_all; simp at hc
        | some e0 =>
          have hxe0 : xAtYQ e0.a e0.b yMid = xAtYQ e.a e.b yMid :=
            of_decide_eq_true (by simpa using List.find?_some hf)
          dsimp only; rw [(hmono_x e0 (List.mem_of_find?_eq_some hf) e he_all).1 hxe0]; simp
      by_cases hlt : xAtYQ e.a e.b q.y < q.x
      · simp only [decide_eq_true hlt, ↓reduceIte, hmem_iff.mp hlt, Int.natCast_add]; exact
          Int.add_comm _ 1
      · have hn : xAtYQ e.a e.b yMid ∉ xs.filter isLeftX := fun hm => hlt (hmem_iff.mpr hm)
        simp only [List.mem_filter] at hn; simp [decide_eq_false hlt, hn]
  have ht := htele xs 0 hpwX hall_xs hmono_l
  rw [Int.zero_add, foldl_int_sub (xs.filter isLeftX), ← hcnt up fun _ h => List.mem_append_left _
    h, ← hcnt dn fun _ h => List.mem_append_right _ h, fillPred_zero] at ht
  rw [ht]; simp only [Bool.false_eq_true, ↓reduceIte, Int.sub_zero]; rfl
/-- Exact off-boundary winding equivalence of `unionEdgesExactQ` across ALL of `ℚ²`. -/
theorem unionEdgesExactQ_winding_eq (fr : FillRule) (es : List DirectedEdgeQ) (q : PtQ) (hoff : ∀ e
    ∈ es, ptOnClosedSegQ q e.a e.b = false) : totalWindingEdgesQ (unionEdgesExactQ fr es) q = if
    fillPred fr (totalWindingEdgesQ es q) then 1 else 0 := by
  let _ := hoff; have hpwY := scanYsQ_pairwise es
  have hendY : ∀ e ∈ es, e.a.y ∈ scanYsQ es ∧ e.b.y ∈ scanYsQ es := fun e hm =>
    ⟨(sortDedup_mem _ _ _).mpr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, hm, by simp⟩)),
     (sortDedup_mem _ _ _).mpr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, hm, by simp⟩))⟩
  have hzero_all : ∀ l : List DirectedEdgeQ, (∀ e ∈ l, edgeWindQ e.a e.b q = 0) → totalWindingEdgesQ
      l q = 0 := fun l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons e _ ih =>
      intro h; rw [totalWindingEdgesQ_cons, h e (List.mem_cons_self ..),
        ih fun x hx => h x (List.mem_cons_of_mem _ hx)]; rfl
  cases hys : scanYsQ es with
  | nil =>
    have hes : es = [] := by
      cases es with
      | nil => rfl
      | cons e _ => have hc := (hendY e (List.mem_cons_self ..)).1; rw [hys] at hc; cases hc
    subst hes
    rw [show unionEdgesExactQ fr [] = [] from rfl, show totalWindingEdgesQ [] q = 0 from rfl,
      fillPred_zero]; rfl
  | cons y0 ysRest =>
    have hhead : (scanYsQ es).head? = some y0 := by rw [hys]; rfl
    have ⟨yL, hlast⟩ : ∃ yL, (scanYsQ es).getLast? = some yL := by
      cases hl : (scanYsQ es).getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp hl) (by rw [hys]; simp)
      | some y => exact ⟨y, rfl⟩
    have hy_bds := pairwise_head_last_bounds hpwY hhead hlast
    have hout_ends : ∀ e ∈ unionEdgesExactQ fr es, e.a.y ∈ scanYsQ es ∧ e.b.y ∈ scanYsQ es := fun e
        he => by
        rcases unionEdgesExactQ_slab he with ⟨a, b, hsl, hem, hab⟩
        have pr := scanSlabsQ_mem_props hpwY _ hsl
        exact ((slabEmitQ_ends hab hem).2.2.2.2).elim (fun h => ⟨h.1 ▸ pr.2.1, h.2 ▸ pr.2.2.1⟩) fun
          h => ⟨h.1 ▸ pr.2.2.1, h.2 ▸ pr.2.1⟩
    have h0_of : (∀ y1 ∈ scanYsQ es, ∀ y2 ∈ scanYsQ es, (y1 ≤ q.y ∧ y2 ≤ q.y) ∨ (q.y < y1 ∧ q.y <
        y2)) → totalWindingEdgesQ (unionEdgesExactQ fr es) q = if fillPred fr (totalWindingEdgesQ es
        q) then 1 else 0 := fun hsep => by
      have hz : ∀ l, (∀ e ∈ l, e.a.y ∈ scanYsQ es ∧ e.b.y ∈ scanYsQ es) → totalWindingEdgesQ l q = 0
        := fun l hl => hzero_all l fun e hm => (edgeWindQ_xAt e.a e.b q).2.2 (hsep _ (hl e hm).1 _
        (hl e hm).2)
      rw [hz es hendY, hz _ hout_ends, fillPred_zero]; rfl
    rcases scanSlabsQ_cover q.y y0 yL hhead hlast with hlt0 | hgeL | ⟨yLo, yHi, hslab, hyLo, hyHi⟩
    · exact h0_of fun _ h1 _ h2 => Or.inr ⟨rat_lt_of_lt_of_le hlt0 (hy_bds _ h1).1,
        rat_lt_of_lt_of_le hlt0 (hy_bds _ h2).1⟩
    · exact h0_of fun _ h1 _ h2 => Or.inl ⟨Rat.le_trans (hy_bds _ h1).2 hgeL, Rat.le_trans (hy_bds _
        h2).2 hgeL⟩
    · have slp := scanSlabsQ_mem_props hpwY (yLo, yHi) hslab
      have hle_y : ∀ y ∈ scanYsQ es, y ≤ yLo ∨ yHi ≤ y := fun y hy => if h1 : y ≤ yLo then Or.inl h1
        else if h2 : yHi ≤ y then Or.inr h2 else absurd ⟨Rat.not_le.mp h1, Rat.not_le.mp h2⟩
        (slp.2.2.2 y hy)
      rw [winding_out_eq_slab fr es yLo yHi q hslab hyLo hyHi, winding_slab_decomp es (scanYsQ es)
        yLo yHi q slp.1 hyLo hyHi hle_y hendY]
      exact slabSweepQ_winding_on_slab fr es yLo yHi q hslab hyLo hyHi

/-! ### Exact Canonical Idempotence (`unionEdgesExactQ_idempotent`) -/

private theorem segIntersectPtQ_sound {e1 e2 : DirectedEdgeQ} {p : PtQ} (hnh1 : e1.a.y ≠ e1.b.y)
    (hnh2 : e2.a.y ≠ e2.b.y) (hint : segIntersectPtQ e1 e2 = some p) : ptOnClosedSegQ p e1.a e1.b =
    true ∧ ptOnClosedSegQ p e2.a e2.b = true ∧ e1 ≠ e2 := by
  have hdy1 := r_sub_ne_zero hnh1.symm; have hdy2 := r_sub_ne_zero hnh2.symm
  unfold segIntersectPtQ at hint; dsimp only at hint
  by_cases hd0 : ((e1.b.y - e1.a.y) * (e2.b.x - e2.a.x) -
      (e2.b.y - e2.a.y) * (e1.b.x - e1.a.x)) == 0
  · rw [ite_eq_left hd0] at hint; cases hint
  · rw [ite_eq_right hd0] at hint
    have hdet : (e1.b.y - e1.a.y) * (e2.b.x - e2.a.x) - (e2.b.y - e2.a.y) * (e1.b.x - e1.a.x) ≠ 0 :=
      fun h => hd0 (beq_iff_eq.mpr h)
    have cr := cramer_eval_eq e1.a.x e1.a.y (e1.b.x - e1.a.x) (e1.b.y - e1.a.y) e2.a.x e2.a.y
      (e2.b.x - e2.a.x) (e2.b.y - e2.a.y) hdet
    dsimp only at cr
    generalize ((e1.a.x - e2.a.x) * (e2.b.y - e2.a.y) - (e1.a.y - e2.a.y) * (e2.b.x - e2.a.x)) / _ =
      t1 at hint cr
    generalize ((e1.a.x - e2.a.x) * (e1.b.y - e1.a.y) - (e1.a.y - e2.a.y) * (e1.b.x - e1.a.x)) / _ =
      t2 at hint cr
    by_cases hb : (decide (0 ≤ t1) && decide (t1 ≤ 1) && decide (0 ≤ t2) && decide (t2 ≤ 1)) = true
    · rw [ite_eq_left hb] at hint; injection hint with hp; subst hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      have hb1 := rat_lerp_bounds e1.a.y e1.b.y t1 hb.1.1.1 hb.1.1.2
      have hb2 := rat_lerp_bounds e2.a.y e2.b.y t2 hb.1.2 hb.2
      have hx_at : ∀ (a b : PtQ) (t : Rat), b.y - a.y ≠ 0 → a.x + t * (b.x - a.x) = xAtYQ a b (a.y +
          t * (b.y - a.y)) := fun a b t hdy => by
        unfold xAtYQ; rw [Rat.add_comm a.y, r_add_sub_cancel, Rat.mul_assoc t,
          Rat.mul_comm (b.y - a.y), ← Rat.mul_assoc t, r_mul_div_cancel hdy]
      exact ⟨(ptOnClosedSegQ_iff hnh1 _).mpr ⟨hb1.1, hb1.2, hx_at e1.a e1.b t1 hdy1⟩,
        (ptOnClosedSegQ_iff hnh2 _).mpr ⟨cr.2.symm ▸ hb2.1, cr.2.symm ▸ hb2.2,
          by dsimp only; rw [cr.1, cr.2]; exact hx_at e2.a e2.b t2 hdy2⟩,
        fun h => hdet (h ▸ Rat.sub_self)⟩
    · rw [ite_eq_right hb] at hint; cases hint
private theorem scanYsQ_union_subset (fr : FillRule) (es : List DirectedEdgeQ) : ∀ y ∈ scanYsQ
    (unionEdgesExactQ fr es), y ∈ scanYsQ es := by
  have hbf := unionEdgesExactQ_noZeroWidthBridges fr es; have hpwY := scanYsQ_pairwise es
  have hends : ∀ {e}, e ∈ unionEdgesExactQ fr es → e.a.y ≠ e.b.y ∧ e.a.y ∈ scanYsQ es ∧ e.b.y ∈
      scanYsQ es := fun he => by
    rcases unionEdgesExactQ_slab he with ⟨a, b, hs, hem, hab⟩
    have pr := scanSlabsQ_mem_props hpwY _ hs; have en := slabEmitQ_ends hab hem
    exact ⟨en.2.1, en.2.2.2.2.elim (fun h => ⟨h.1 ▸ pr.2.1, h.2 ▸ pr.2.2.1⟩) fun h => ⟨h.1 ▸
      pr.2.2.1, h.2 ▸ pr.2.1⟩⟩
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
      have hsnd := segIntersectPtQ_sound (hends he1).1 (hends he2).1 hint
      have hnot_st : ptStrictOnSegQ p e1.a e1.b = false := Bool.eq_false_iff.mpr fun h => by
        have hf := hbf.2.2 e1 he1 e2 he2 hsnd.2.2 p h; rw [hsnd.2.1] at hf; cases hf
      unfold ptStrictOnSegQ at hnot_st; rw [hsnd.1, Bool.and_true] at hnot_st; rw [← hopt]
      by_cases ha : p = e1.a
      · exact ha ▸ (hends he1).2.1
      · by_cases hb : p = e1.b
        · exact hb ▸ (hends he1).2.2
        · simp [bne_iff_ne.mpr ha, bne_iff_ne.mpr hb] at hnot_st
private theorem countP_uniq_one (l : List DirectedEdgeQ) (e : DirectedEdgeQ) (yMid xm : Rat) (hnd :
    l.Nodup) (hm : e ∈ l) (hx : xAtYQ e.a e.b yMid = xm) (hu : ∀ e' ∈ l, xAtYQ e'.a e'.b yMid = xm →
    e' = e) : l.countP (fun x => decide (xAtYQ x.a x.b yMid = xm)) = 1 := by
  induction l with
  | nil => exact nomatch hm
  | cons y ys ihl =>
    have p := List.nodup_cons.mp hnd; simp only [List.countP_cons]
    refine (List.mem_cons.mp hm).elim (fun hey => ?_) (fun hmt => ?_)
    · subst hey; simp [hx, List.countP_eq_zero.mpr fun z hz hd =>
        p.1 ((hu z (List.mem_cons_of_mem _ hz) (of_decide_eq_true hd)) ▸ hz)]
    · simp [show xAtYQ y.a y.b yMid ≠ xm from fun h => p.1 ((hu y (List.mem_cons_self ..) h) ▸ hmt),
        ihl p.2 hmt fun z hz => hu z (List.mem_cons_of_mem _ hz)]
private theorem slabEmitQ_idempotent_on_slab (fr fr' : FillRule) (es : List DirectedEdgeQ) (h1 :
    fillPred fr' 1 = true) (h0 : fillPred fr' 0 = false) (yLo yHi : Rat) (hsl : (yLo, yHi) ∈
    scanSlabsQ (scanYsQ es)) : slabEmitQ fr' (unionEdgesExactQ fr es) yLo yHi = slabEmitQ fr es yLo
    yHi := by
  have hpwY := scanYsQ_pairwise es; have hyLt := (scanSlabsQ_mem_props hpwY (yLo, yHi) hsl).1
  have hneY : yLo ≠ yHi := fun h => Rat.lt_irrefl (h ▸ hyLt)
  let yMid := (yLo + yHi) / 2
  let up := slabUpQ es yLo yHi; let dn := slabDnQ es yLo yHi
  let up' := slabUpQ (unionEdgesExactQ fr es) yLo yHi
  let dn' := slabDnQ (unionEdgesExactQ fr es) yLo yHi
  let emit := slabEmitQ fr es yLo yHi; let xs' := slabXsQ up' dn' yMid
  have huniq := (slabEmitQ_spec fr es yLo yHi hyLt).2.1
  have hspan : ∀ x ∈ up ++ dn, x.a.y ≠ x.b.y := fun x hx => span_nh hyLt (slabUpDn_span es yLo yHi x
    hx).2
  have hsl_eq : ∀ a b, (a, b) ∈ scanSlabsQ (scanYsQ es) → a ≤ yLo → yHi ≤ b → a = yLo ∧ b = yHi :=
    fun a b hs' ha hb => if h : (a, b) = (yLo, yHi) then ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    else (scanSlabsQ_disjoint hpwY _ hs' _ hsl h).elim (fun hle => absurd (rat_lt_of_lt_of_le hyLt
    (Rat.le_trans hb hle)) Rat.lt_irrefl) fun hle => absurd (rat_lt_of_lt_of_le hyLt (Rat.le_trans
    hle ha)) Rat.lt_irrefl
  have hdir : ∀ e, (e ∈ up' ↔ e ∈ emit ∧ e.a.y = yLo ∧ e.b.y = yHi) ∧ (e ∈ dn' ↔ e ∈ emit ∧ e.a.y =
      yHi ∧ e.b.y = yLo) := fun e => by
    show (e ∈ slabUpQ _ _ _ ↔ _) ∧ (e ∈ slabDnQ _ _ _ ↔ _)
    unfold slabUpQ slabDnQ; simp only [List.mem_filter, decide_eq_true_eq]
    have hback : e ∈ emit → e ∈ unionEdgesExactQ fr es := fun hem => (sortDedup_mem edgeQLt _ e).mpr
      (List.mem_flatMap.mpr ⟨(yLo, yHi), hsl, hem⟩)
    refine ⟨⟨fun p => ?_, fun p => ⟨hback p.1, p.2.1 ▸ Rat.le_refl, p.2.2 ▸ Rat.le_refl⟩⟩, ⟨fun p =>
      ?_, fun p => ⟨hback p.1, p.2.2 ▸ Rat.le_refl, p.2.1 ▸ Rat.le_refl⟩⟩⟩
    · rcases unionEdgesExactQ_slab p.1 with ⟨a, b, hs', hem', hlt'⟩
      have c1 := p.2.1; have c2 := p.2.2
      rcases (slabEmitQ_ends hlt' hem').2.2.2.2 with ⟨ea, eb⟩ | ⟨ea, eb⟩ <;>
        (rw [ea] at c1; rw [eb] at c2)
      · have ⟨e1, e2⟩ := hsl_eq a b hs' c1 c2; subst e1 e2; exact ⟨hem', ea, eb⟩
      · exact absurd (rat_lt_of_lt_of_le hlt' (Rat.le_trans c1 (Rat.le_trans (Rat.le_of_lt hyLt)
          c2))) Rat.lt_irrefl
    · rcases unionEdgesExactQ_slab p.1 with ⟨a, b, hs', hem', hlt'⟩
      have c1 := p.2.1; have c2 := p.2.2
      rcases (slabEmitQ_ends hlt' hem').2.2.2.2 with ⟨ea, eb⟩ | ⟨ea, eb⟩ <;>
        (rw [eb] at c1; rw [ea] at c2)
      · exact absurd (rat_lt_of_lt_of_le hlt' (Rat.le_trans c1 (Rat.le_trans (Rat.le_of_lt hyLt)
          c2))) Rat.lt_irrefl
      · have ⟨e1, e2⟩ := hsl_eq a b hs' c1 c2; subst e1 e2; exact ⟨hem', ea, eb⟩
  have hmem_s : ∀ e ∈ up' ++ dn', e ∈ emit := fun e he => (List.mem_append.mp he).elim (fun h =>
    ((hdir e).1.mp h).1) fun h => ((hdir e).2.mp h).1
  have hout_nd := unionEdgesExactQ_nodup fr es
  have hup'_nd : up'.Nodup := hout_nd.filter _; have hdn'_nd : dn'.Nodup := hout_nd.filter _
  have hxs' : ∀ x, x ∈ xs' ↔ ∃ e ∈ up' ++ dn', xAtYQ e.a e.b yMid = x := fun x => by
    show x ∈ slabXsQ _ _ _ ↔ _; unfold slabXsQ; rw [sortDedup_mem, List.mem_map]
  have hreemit : ∀ (xm : Rat) (isUp : Bool) (eDir : DirectedEdgeQ) (rest' : List Rat), eDir ∈ emit →
    xAtYQ eDir.a eDir.b yMid = xm → (if isUp then eDir.a.y = yLo ∧ eDir.b.y = yHi else eDir.a.y =
    yHi ∧ eDir.b.y = yLo) → (∃ e ∈ up' ++ dn', xAtYQ e.a e.b yMid = xm) ∧ slabSweepQ fr' up' dn' yLo
    yHi yMid (if isUp then 0 else 1) (xm :: rest') = eDir :: slabSweepQ fr' up' dn' yLo yHi
      yMid (if isUp then 1 else 0) rest' := fun xm isUp eDir rest' hem hxD hyD => by
      have hfind : eDir ∈ up' ++ dn' → (up' ++ dn').find? (fun x => decide (xAtYQ x.a x.b yMid =
          xm)) = some eDir := fun heTm => by
        cases hf' : (up' ++ dn').find? (fun x => decide (xAtYQ x.a x.b yMid = xm)) with
        | none => have hc := List.find?_eq_none.mp hf' eDir heTm; simp [hxD] at hc
        | some e' =>
          have he'x : xAtYQ e'.a e'.b yMid = xm :=
            of_decide_eq_true (by simpa using List.find?_some hf')
          exact congrArg some (huniq e' (hmem_s e' (List.mem_of_find?_eq_some hf')) eDir hem
            (he'x.trans hxD.symm))
      have hclip_self : ∀ y1 y2, eDir.a.y = y1 → eDir.b.y = y2 → y1 ≠ y2 → clipEdgeQ eDir y1 y2 =
          eDir := fun y1 y2 ha hb hne => by
        unfold clipEdgeQ; subst ha hb
        have hpt : ∀ p : PtQ, xAtYQ eDir.a eDir.b p.y = p.x → ⟨xAtYQ eDir.a eDir.b p.y, p.y⟩ = p :=
          fun p hx => by cases p; exact congrArg (PtQ.mk · _) hx
        rw [hpt eDir.a (xAtYQ_left ..), hpt eDir.b (xAtYQ_right hne)]
      cases isUp
      · have hd_in : eDir ∈ dn' := (hdir eDir).2.mpr ⟨hem, hyD.1, hyD.2⟩
        have hm_in := List.mem_append_right up' hd_in
        have hcD := countP_uniq_one dn' eDir yMid xm hdn'_nd hd_in hxD fun e' he' hxe' => huniq e'
          (((hdir e').2.mp he').1) eDir hem (hxe'.trans hxD.symm)
        have hcU : up'.countP (fun x => decide (xAtYQ x.a x.b yMid = xm)) = 0 :=
          List.countP_eq_zero.mpr fun e' he' hd => hneY ((((hdir e').1.mp he').2.1).symm.trans
          ((huniq e' (((hdir e').1.mp he').1) eDir hem ((of_decide_eq_true hd).trans hxD.symm)) ▸
          hyD.1))
        refine ⟨⟨eDir, hm_in, hxD⟩, ?_⟩; rw [slabSweepQ_cons]; unfold slabStepW slabStepOpt
        rw [hcU, hcD, hfind hm_in, show (if false = true then (0 : Int) else 1) + (0 : Nat) - (1 :
          Nat) = 0 from rfl, show (if false = true then (0 : Int) else 1) = 1 from rfl, h1, h0]
        exact congrArg (· :: _) (hclip_self yHi yLo hyD.1 hyD.2 hneY.symm)
      · have hu_in : eDir ∈ up' := (hdir eDir).1.mpr ⟨hem, hyD.1, hyD.2⟩
        have hm_in := List.mem_append_left dn' hu_in
        have hcU := countP_uniq_one up' eDir yMid xm hup'_nd hu_in hxD fun e' he' hxe' => huniq e'
          (((hdir e').1.mp he').1) eDir hem (hxe'.trans hxD.symm)
        have hcD : dn'.countP (fun x => decide (xAtYQ x.a x.b yMid = xm)) = 0 :=
          List.countP_eq_zero.mpr fun e' he' hd => hneY (((huniq e' (((hdir e').2.mp he').1) eDir
          hem ((of_decide_eq_true hd).trans hxD.symm)) ▸ hyD.1).symm.trans (((hdir e').2.mp
          he').2.1))
        refine ⟨⟨eDir, hm_in, hxD⟩, ?_⟩; rw [slabSweepQ_cons]; unfold slabStepW slabStepOpt
        rw [hcU, hcD, hfind hm_in, show (if true = true then (0 : Int) else 1) + (1 : Nat) - (0 :
          Nat) = 1 from rfl, show (if true = true then (0 : Int) else 1) = 0 from rfl, h0, h1]
        exact congrArg (· :: _) (hclip_self yLo yHi hyD.1 hyD.2 hneY)
  have hloop : ∀ (xs0 : List Rat) (wPrev : Int), xs0.Pairwise (· < ·) → (∀ e ∈ slabSweepQ fr up dn
    yLo yHi yMid wPrev xs0, e ∈ emit) → (∀ xm ∈ xs0, ∀ e ∈ emit, xAtYQ e.a e.b yMid = xm → e ∈
    slabSweepQ fr up dn yLo yHi yMid wPrev xs0) → slabSweepQ fr' up' dn' yLo yHi yMid (if fillPred
    fr wPrev then 1 else 0) (xs0.filter fun xm => decide (xm ∈ xs')) = slabSweepQ fr up dn yLo yHi
      yMid wPrev xs0 := by
    intro xs0; induction xs0 with
    | nil => intro _ _ _ _; rfl
    | cons xm rest ih =>
      intro wPrev hpw hsub hback; have p := List.pairwise_cons.mp hpw
      have hhead_x : ∀ e ∈ (slabStepOpt fr up dn yLo yHi yMid xm wPrev (slabStepW up dn yMid xm
          wPrev)).toList, xAtYQ e.a e.b yMid = xm := fun e he => by
        rcases slabStepOpt_isClip he with ⟨e0, he0, hx, hf⟩
        exact (xAtYQ_clip_dir yMid (hspan e0 he0) hneY hf).trans hx
      have hnot_rest : ∀ e ∈ slabSweepQ fr up dn yLo yHi yMid (slabStepW up dn yMid xm wPrev) rest,
          xAtYQ e.a e.b yMid ≠ xm := fun e hm hxe => by
        rcases (slabSweepQ_mem_spec fr up dn yLo yHi yMid hyLt hspan _ rest p.2).1 e hm
          with ⟨x, hx, e', he', he'x, hf'⟩
        rw [xAtYQ_clip_dir yMid (hspan e' he') hneY hf', he'x] at hxe
        exact Rat.lt_irrefl (hxe ▸ p.1 x hx)
      have hback_r : ∀ x ∈ rest, ∀ e ∈ emit, xAtYQ e.a e.b yMid = x → e ∈ slabSweepQ fr up dn yLo
          yHi yMid (slabStepW up dn yMid xm wPrev) rest := fun x hx e he hxe => by
          have hm := hback x (List.mem_cons_of_mem _ hx) e he hxe; rw [slabSweepQ_cons] at hm
          exact (List.mem_append.mp hm).elim (fun hh => absurd ((hxe.symm.trans (hhead_x e hh)) ▸
            p.1 x hx) Rat.lt_irrefl) id
      have hrec := ih (slabStepW up dn yMid xm wPrev) p.2
        (fun e he => hsub e (by rw [slabSweepQ_cons]; exact List.mem_append_right _ he)) hback_r
      have hnin_of_none : slabStepOpt fr up dn yLo yHi yMid xm wPrev (slabStepW up dn yMid xm wPrev)
          = none → xm ∉ xs' := fun hnone hm' => by
        rcases (hxs' xm).mp hm' with ⟨e, he, hxe⟩
        have hb := hback xm (List.mem_cons_self ..) e (hmem_s e he) hxe
        rw [slabSweepQ_cons, hnone] at hb; exact hnot_rest e hb hxe
      rw [slabSweepQ_cons] at hsub ⊢
      generalize hwC : slabStepW up dn yMid xm wPrev = wCurr at hnin_of_none hrec hsub ⊢
      cases hopt : slabStepOpt fr up dn yLo yHi yMid xm wPrev wCurr with
      | none =>
        simp only [List.filter_cons, hnin_of_none hopt, decide_false, Bool.false_eq_true,
          ↓reduceIte, Option.toList_none, List.nil_append]
        have hsame : fillPred fr wPrev = fillPred fr wCurr := by
          unfold slabStepOpt at hopt
          cases hf : (up ++ dn).find? (fun e => decide (xAtYQ e.a e.b yMid = xm)) with
          | none =>
            have hnone := List.find?_eq_none.mp hf
            have hw_eq : wCurr = wPrev := by
              rw [← hwC]; unfold slabStepW
              rw [List.countP_eq_zero.mpr fun e he hd => by
                    have hc := hnone e (List.mem_append_left _ he); simp [hd] at hc,
                  List.countP_eq_zero.mpr fun e he hd => by
                    have hc := hnone e (List.mem_append_right _ he); simp [hd] at hc]; simp
            rw [hw_eq]
          | some e0 =>
            rw [hf] at hopt
            cases hL : fillPred fr wPrev <;> cases hR : fillPred fr wCurr <;>
              rw [hL, hR] at hopt <;> first | rfl | cases hopt
        rw [hsame]; exact hrec
      | some eDir =>
        have hem : eDir ∈ emit := hsub eDir (by rw [hopt]; exact List.mem_cons_self ..)
        have hmem : eDir ∈ (slabStepOpt fr up dn yLo yHi yMid xm wPrev wCurr).toList := by
          rw [hopt]; exact List.mem_cons_self ..
        rcases slabStepOpt_some fr up dn yLo yHi yMid xm wPrev wCurr eDir hmem with
          ⟨e0, he0, hx0, hbr⟩
        have hgo : ∀ (b : Bool), fillPred fr wPrev = !b → fillPred fr wCurr = b → IsClipOf eDir e0
          yLo yHi → (if b then eDir.a.y = yLo ∧ eDir.b.y = yHi else eDir.a.y = yHi ∧ eDir.b.y = yLo)
          → slabSweepQ fr' up' dn' yLo yHi yMid (if fillPred fr wPrev then 1 else 0) ((xm ::
          rest).filter fun xm => decide (xm ∈ xs')) = (some eDir).toList ++ slabSweepQ fr up dn
            yLo yHi yMid wCurr rest := fun b hL hR hcl hyD => by
            have hxD := (xAtYQ_clip_dir yMid (hspan e0 he0) hneY hcl).trans hx0
            have re := hreemit xm b eDir (rest.filter fun xm => decide (xm ∈ xs')) hem hxD hyD
            rw [hL]; rw [hR] at hrec
            cases b <;> (simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
              List.filter_cons, (hxs' xm).mpr re.1, decide_true, Option.toList_some,
              List.singleton_append]; exact re.2.trans (congrArg (eDir :: ·) hrec))
        exact hbr.elim (fun h => hgo true h.1 h.2.1 (Or.inl h.2.2) ⟨h.2.2 ▸ rfl, h.2.2 ▸ rfl⟩) fun h
          => hgo false h.1 h.2.1 (Or.inr h.2.2) ⟨h.2.2 ▸ rfl, h.2.2 ▸ rfl⟩
  have hxs'_eq : xs' = (slabXsQ up dn yMid).filter (fun xm => decide (xm ∈ xs')) :=
      pairwise_lt_eq_of_mem (fun a b => decide (a < b)) (fun a => (ratLt_spec a a a).1) (fun a b c
      => (ratLt_spec a b c).2.1) _ _ (List.Pairwise.imp (fun h => decide_eq_true h)
      (sortDedup_rat_pairwise _)) ((List.Pairwise.imp (fun h => decide_eq_true h)
      (sortDedup_rat_pairwise _)).filter _) fun x => by
        simp only [List.mem_filter, decide_eq_true_eq]; refine ⟨fun hx => ⟨?_, hx⟩, (·.2)⟩
        rcases (hxs' x).mp hx with ⟨e, he, rfl⟩
        have hem_e : e ∈ slabSweepQ fr up dn yLo yHi yMid 0 (slabXsQ up dn yMid) := hmem_s e he
        rcases (slabSweepQ_mem_spec fr up dn yLo yHi yMid hyLt hspan 0 _
          (sortDedup_rat_pairwise _)).1 e hem_e with ⟨xm, hxm, e0, he0, he0x, hf⟩
        rwa [xAtYQ_clip_dir yMid (hspan e0 he0) hneY hf, he0x]
  have hfin := hloop (slabXsQ up dn yMid) 0 (sortDedup_rat_pairwise _) (fun _ h => h) fun _ _ _ h _
    => h
  rw [fillPred_zero] at hfin
  change slabSweepQ fr' up' dn' yLo yHi yMid 0 xs' = slabSweepQ fr up dn yLo yHi yMid 0 (slabXsQ up
    dn yMid)
  rw [hxs'_eq]; exact hfin
/-- Exact canonical idempotence of `unionEdgesExactQ` (`Union(Union(X)) = Union(X)` literally!). -/
theorem unionEdgesExactQ_idempotent (fr fr' : FillRule) (es : List DirectedEdgeQ) (h1 : fillPred fr'
    1 = true) (h0 : fillPred fr' 0 = false) : unionEdgesExactQ fr' (unionEdgesExactQ fr es) =
    unionEdgesExactQ fr es := by
  have hpwY := scanYsQ_pairwise es; have hpwY' := scanYsQ_pairwise (unionEdgesExactQ fr es)
  have hsubY := scanYsQ_union_subset fr es
  have hnest : ∀ (a b a' b' : Rat), (a, b) ∈ scanSlabsQ (scanYsQ es) → (a', b') ∈ scanSlabsQ
    (scanYsQ (unionEdgesExactQ fr es)) → a ≤ a' → b' ≤ b → a' = a ∧ b' = b := fun a b a' b' hsl
      hsl' hlo hhi => by
    have p' := scanSlabsQ_mem_props hpwY' (a', b') hsl'
    have hno := (scanSlabsQ_mem_props hpwY (a, b) hsl).2.2.2
    exact ⟨if h : a < a' then absurd ⟨h, rat_lt_of_lt_of_le p'.1 hhi⟩ (hno a' (hsubY a' p'.2.1))
      else Rat.le_antisymm (Rat.not_lt.mp h) hlo, if h : b' < b then absurd ⟨rat_lt_of_le_of_lt hlo
      p'.1, h⟩ (hno b' (hsubY b' p'.2.2.1)) else Rat.le_antisymm hhi (Rat.not_lt.mp h)⟩
  unfold unionEdgesExactQ
  apply sortDedup_eq_of_mem edgeQLt (fun a => (edgeQLt_spec a a a).1) (fun a b c => (edgeQLt_spec a
    b c).2.1) (fun a b => (edgeQLt_spec a b b).2.2)
  intro e; constructor
  · intro he; rcases List.mem_flatMap.mp he with ⟨s', hsl', hem'⟩
    have hyLt' := (scanSlabsQ_mem_props hpwY' s' hsl').1
    rcases (slabEmitQ_spec fr' (unionEdgesExactQ fr es) s'.1 s'.2 hyLt').1 e hem' with
      ⟨e0, he0_o, hs0, _⟩
    rcases unionEdgesExactQ_slab he0_o with ⟨a, b, hsl, hem0, hyLt⟩
    have hlu : a ≤ s'.1 ∧ s'.2 ≤ b := by
      rcases (slabEmitQ_ends hyLt hem0).2.2.2.2 with ⟨ea, eb⟩ | ⟨ea, eb⟩ <;>
        rcases hs0 with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> rw [ea, eb] at *
      · exact ⟨x1, x2⟩
      · exact absurd (rat_lt_of_lt_of_le hyLt (Rat.le_trans x1 (Rat.le_trans (Rat.le_of_lt hyLt')
          x2))) Rat.lt_irrefl
      · exact absurd (rat_lt_of_lt_of_le hyLt (Rat.le_trans x1 (Rat.le_trans (Rat.le_of_lt hyLt')
          x2))) Rat.lt_irrefl
      · exact ⟨x1, x2⟩
    have heq := hnest a b s'.1 s'.2 hsl (by cases s'; exact hsl') hlu.1 hlu.2
    have hsl_s' : s' ∈ scanSlabsQ (scanYsQ es) := by
      cases s'; dsimp only at heq; rw [heq.1, heq.2]; exact hsl
    change e ∈ slabEmitQ fr' (unionEdgesExactQ fr es) s'.1 s'.2 at hem'
    rw [slabEmitQ_idempotent_on_slab fr fr' es h1 h0 s'.1 s'.2 (by cases s'; exact hsl_s')] at hem'
    exact List.mem_flatMap.mpr ⟨s', hsl_s', hem'⟩
  · intro he; rcases List.mem_flatMap.mp he with ⟨s, hsl, hem⟩
    have he_o : e ∈ unionEdgesExactQ fr es := (sortDedup_mem edgeQLt _ e).mpr he
    have p := scanSlabsQ_mem_props hpwY s hsl
    have hab_in : s.1 ∈ scanYsQ (unionEdgesExactQ fr es) ∧ s.2 ∈ scanYsQ (unionEdgesExactQ fr es) :=
        by
      have ha_in : e.a.y ∈ scanYsQ (unionEdgesExactQ fr es) :=
        (sortDedup_mem _ _ _).mpr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, he_o, by simp⟩))
      have hb_in : e.b.y ∈ scanYsQ (unionEdgesExactQ fr es) :=
        (sortDedup_mem _ _ _).mpr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, he_o, by simp⟩))
      exact ((slabEmitQ_ends p.1 hem).2.2.2.2).elim (fun h => ⟨h.1 ▸ ha_in, h.2 ▸ hb_in⟩) fun h =>
        ⟨h.2 ▸ hb_in, h.1 ▸ ha_in⟩
    have hsl' : s ∈ scanSlabsQ (scanYsQ (unionEdgesExactQ fr es)) := by
      cases s
      exact scanSlabsQ_complete hpwY' _ _ hab_in.1 hab_in.2 p.1 fun y hy => p.2.2.2 y (hsubY y hy)
    exact List.mem_flatMap.mpr ⟨s, hsl',
      by change e ∈ slabEmitQ fr' (unionEdgesExactQ fr es) s.1 s.2
         rw [slabEmitQ_idempotent_on_slab fr fr' es h1 h0 s.1 s.2 (by cases s; exact hsl)]
         exact hem⟩
/-- HEADLINE TRACK-A THEOREM 5 (`noZeroWidthBridges_and_union_idempotent_exact`). -/
theorem noZeroWidthBridges_and_union_idempotent_exact (fr : FillRule) (subj : Array PathQ) :
    NoZeroWidthBridgesQ (unionExactQ fr subj) ∧ (∀ q : PtQ, (∀ e ∈ pathsQToEdges subj,
    ptOnClosedSegQ q e.a e.b = false) → totalWindingEdgesQ (unionExactQ fr subj) q = if fillPred fr
    (totalWindingQ q subj) then 1 else 0) ∧ canonicalizeEdgesQ (unionExactQ fr subj) = unionExactQ
    fr subj ∧ unionEdgesExactQ .nonZero (unionExactQ fr subj) = unionExactQ fr subj ∧ (∀ fr' :
    FillRule, fillPred fr' 1 = true → fillPred fr' 0 = false → unionEdgesExactQ fr' (unionExactQ fr
    subj) = unionExactQ fr subj) := by
  refine ⟨unionEdgesExactQ_noZeroWidthBridges fr _, fun q hq => unionEdgesExactQ_winding_eq fr _ q
    hq, ?_, unionEdgesExactQ_idempotent fr .nonZero _ rfl rfl, fun fr' h1 h0 =>
    unionEdgesExactQ_idempotent fr fr' _ h1 h0⟩
  unfold canonicalizeEdgesQ unionExactQ unionEdgesExactQ
  exact sortDedup_eq_of_mem edgeQLt (fun a => (edgeQLt_spec a a a).1) (fun a b c => (edgeQLt_spec a
    b c).2.1) (fun a b => (edgeQLt_spec a b b).2.2) _ _ fun x => sortDedup_mem edgeQLt _ x

end
end LeanQbe.T.Examples.Clipper2.Proofs
