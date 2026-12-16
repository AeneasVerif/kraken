/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith
public import LeanQbe.T.Examples.Clipper2.Ref.Triangulation
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit
import LeanQbe.T.Examples.Clipper2.Proofs.CoreMath
import LeanQbe.T.Examples.Clipper2.Proofs.TriangulationMeshMath

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.TriangulationMeshMathFlip: Track A machine-checked
  Edelsbrunner–Shah Delaunay flip worklist termination and local Delaunay legality proofs
  (complementing `TriangulationMeshMath`):
  1. `flip_preserves_area`, `lifting_volume_decrease_eq_inCircleDet`, `absLiftVol6_nonneg`,
     `shouldFlipEdge_pos_props`.
  2. `forceLegalLoop_terminates_and_locally_delaunay`.

  Pure Lean 4 `Init` only, `0` `sorry`, `0` `native_decide`, `<= std3` axioms.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Compact `triSign`, `TriMesh.valid` Abstractions & Algebraic Helpers -/

private theorem f_i_add_neg_self (c : Int) : c + -c = 0 := by
  rw [← Int.sub_eq_add_neg, Int.sub_self]

private theorem f_triSign_pos_iff {z : Int} : triSign z = 1 ↔ z > 0 := by
  unfold triSign; by_cases hp : z > 0
  · rw [ite_eq_left hp]; exact ⟨fun _ => hp, fun _ => rfl⟩
  · rw [ite_eq_right hp]; by_cases hn : z < 0
    · rw [ite_eq_left hn]; exact ⟨fun h => absurd h (d_false rfl), fun h => absurd h hp⟩
    · rw [ite_eq_right hn]; exact ⟨fun h => absurd h (d_false rfl), fun h => absurd h hp⟩

private theorem f_triSign_neg_iff {z : Int} : triSign z = -1 ↔ z < 0 := by
  have h := f_triSign_pos_iff (z := -z); rw [triSign_neg] at h
  refine ⟨fun h1 => Int.neg_pos.mp (h.mp (by rw [h1]; rfl)), fun h1 => ?_⟩
  have h2 := congrArg (- ·) (h.mpr (Int.neg_pos_of_neg h1)); rwa [Int.neg_neg] at h2

private theorem f_triSign_zero_iff {z : Int} : triSign z = 0 ↔ z = 0 :=
  ⟨triSign_eq_zero, fun h => by rw [h]; rfl⟩

private theorem f_triSign_gt0_iff {z : Int} : triSign z > 0 ↔ z > 0 := by
  unfold triSign; by_cases hp : z > 0
  · rw [ite_eq_left hp]; exact ⟨fun _ => hp, fun _ => d_true rfl⟩
  · rw [ite_eq_right hp]; by_cases hn : z < 0
    · rw [ite_eq_left hn]; exact ⟨fun h => absurd h (d_false rfl), fun h => absurd h hp⟩
    · rw [ite_eq_right hn]; exact ⟨fun h => absurd h (d_false rfl), fun h => absurd h hp⟩

private theorem f_triSign_lt0_iff {z : Int} : triSign z < 0 ↔ z < 0 := by
  have h := f_triSign_gt0_iff (z := -z); rw [triSign_neg] at h
  exact ⟨fun h1 => Int.neg_pos.mp (h.mp (Int.neg_pos_of_neg h1)),
         fun h1 => Int.neg_pos.mp (h.mpr (Int.neg_pos_of_neg h1))⟩

private theorem if_bool_true_eq {α : Type} {c : Bool} {a b r : α} (hc : c = true)
    (h : (if c = true then a else b) = r) : a = r := by rw [ite_eq_left hc] at h; exact h

private theorem if_bool_false_eq {α : Type} {c : Bool} {a b r : α} (hc : c = false)
    (h : (if c = true then a else b) = r) : b = r := by
  rw [hc, ite_eq_right Bool.false_ne_true] at h; exact h

private theorem opt5_elim {P : Prop} {a1 b1 c1 d1 e1 a2 b2 c2 d2 e2 : Nat}
    (h : some (a1, b1, c1, d1, e1) = some (a2, b2, c2, d2, e2))
    (k : a2 = a1 → b2 = b1 → c2 = c1 → d2 = d1 → e2 = e1 → P) : P := by
  have h0 := Option.some.inj h
  exact k (congrArg Prod.fst h0).symm (congrArg (fun p => p.2.1) h0).symm
    (congrArg (fun p => p.2.2.1) h0).symm (congrArg (fun p => p.2.2.2.1) h0).symm
    (congrArg (fun p => p.2.2.2.2) h0).symm

private theorem orientTri_eBC (t : MeshTri) :
    orientTriForEdge t t.eBC = some (t.a, t.b, t.c, t.eAB, t.eCA) := by
  unfold orientTriForEdge; rw [beq_self_eq_true]; rfl

private theorem orientTri_eCA (t : MeshTri) (h : t.eBC ≠ t.eCA) :
    orientTriForEdge t t.eCA = some (t.b, t.c, t.a, t.eBC, t.eAB) := by
  unfold orientTriForEdge; rw [beq_false_of_ne h, beq_self_eq_true]; rfl

private theorem orientTri_eAB (t : MeshTri) (h1 : t.eBC ≠ t.eAB) (h2 : t.eCA ≠ t.eAB) :
    orientTriForEdge t t.eAB = some (t.c, t.a, t.b, t.eCA, t.eBC) := by
  unfold orientTriForEdge; rw [beq_false_of_ne h1, beq_false_of_ne h2, beq_self_eq_true]; rfl

private theorem orientTri_elim {P : Prop} {t : MeshTri} {ei vA u v eAu evA : Nat}
    (hor : orientTriForEdge t ei = some (vA, u, v, eAu, evA))
    (hBC : t.eBC = ei → vA = t.a → u = t.b → v = t.c → eAu = t.eAB → evA = t.eCA → P)
    (hCA : t.eCA = ei → vA = t.b → u = t.c → v = t.a → eAu = t.eBC → evA = t.eAB → P)
    (hAB : t.eAB = ei → vA = t.c → u = t.a → v = t.b → eAu = t.eCA → evA = t.eBC → P) : P := by
  unfold orientTriForEdge at hor
  by_cases c1 : t.eBC = ei
  · exact opt5_elim (if_bool_true_eq (beq_iff_eq.mpr c1) hor) (hBC c1)
  · have hor2 := if_bool_false_eq (beq_false_of_ne c1) hor
    by_cases c2 : t.eCA = ei
    · exact opt5_elim (if_bool_true_eq (beq_iff_eq.mpr c2) hor2) (hCA c2)
    · have hor3 := if_bool_false_eq (beq_false_of_ne c2) hor2
      by_cases c3 : t.eAB = ei
      · exact opt5_elim (if_bool_true_eq (beq_iff_eq.mpr c3) hor3) (hAB c3)
      · exact nomatch (if_bool_false_eq (beq_false_of_ne c3) hor3)

-- Compact named predicates for `TriMesh.valid` slices to keep `Eq.rec` motives tiny.
private def TriValidAt (verts : Array Point64) (edges : Array MeshEdge) (ti : Nat)
    (t : MeshTri) : Prop :=
  t.a < verts.size ∧ t.b < verts.size ∧ t.c < verts.size ∧
  t.eAB < edges.size ∧ t.eBC < edges.size ∧ t.eCA < edges.size ∧
  t.eAB ≠ t.eBC ∧ t.eBC ≠ t.eCA ∧ t.eCA ≠ t.eAB ∧
  (edges[t.eAB]!).hasEndpoints t.a t.b ∧ (edges[t.eBC]!).hasEndpoints t.b t.c ∧
  (edges[t.eCA]!).hasEndpoints t.c t.a ∧
  ((edges[t.eAB]!).triA = some ti ∨ (edges[t.eAB]!).triB = some ti) ∧
  ((edges[t.eBC]!).triA = some ti ∨ (edges[t.eBC]!).triB = some ti) ∧
  ((edges[t.eCA]!).triA = some ti ∨ (edges[t.eCA]!).triB = some ti) ∧
  cross2 verts[t.a]! verts[t.b]! verts[t.c]! > 0

private def EdgeValidAt (verts : Array Point64) (tris : Array MeshTri) (ej : Nat)
    (ed : MeshEdge) : Prop :=
  ed.vL < verts.size ∧ ed.vR < verts.size ∧
  (∀ t1, ed.triA = some t1 → t1 < tris.size ∧ (tris[t1]!).hasEdge ej) ∧
  (∀ t2, ed.triB = some t2 → t2 < tris.size ∧ (tris[t2]!).hasEdge ej) ∧
  (∀ t1 t2, ed.triA = some t1 → ed.triB = some t2 →
    t1 ≠ t2 ∧ ∃ vA vB u v eAu evA eBv euB,
      orientTriForEdge tris[t1]! ej = some (vA, u, v, eAu, evA) ∧
      orientTriForEdge tris[t2]! ej = some (vB, v, u, eBv, euB)) ∧
  (∀ ti, ti < tris.size → (tris[ti]!).hasEdge ej → ed.triA = some ti ∨ ed.triB = some ti)

private def StepPost (m : TriMesh) (ei : Nat) (rest : List Nat)
    (res : TriMesh × List Nat) : Prop :=
  res.1.valid ∧ res.1.verts = m.verts ∧ res.1.edges.size = m.edges.size ∧
  res.1.tris.size = m.tris.size ∧ meshArea2 res.1 = meshArea2 m ∧
  meshLiftVolNat res.1 ≤ meshLiftVolNat m ∧
  4 * meshLiftVolNat res.1 + res.2.length < 4 * meshLiftVolNat m + (ei :: rest).length ∧
  (∀ ej, ej < res.1.edges.size → res.1.edges[ej]!.kind = .loose →
    edgeShouldFlip res.1 ej = true → ej ∈ res.2)

private theorem tv_verts {m : TriMesh} (hv : m.valid) {t : Nat} (ht : t < m.tris.size) :
    m.tris[t]!.a < m.verts.size ∧ m.tris[t]!.b < m.verts.size ∧ m.tris[t]!.c < m.verts.size := by
  have h := hv.1 t ht; exact ⟨h.1, h.2.1, h.2.2.1⟩

private theorem tv_edges {m : TriMesh} (hv : m.valid) {t : Nat} (ht : t < m.tris.size) :
    m.tris[t]!.eAB < m.edges.size ∧ m.tris[t]!.eBC < m.edges.size ∧
    m.tris[t]!.eCA < m.edges.size := by
  have h := (hv.1 t ht).2.2.2; exact ⟨h.1, h.2.1, h.2.2.1⟩

private theorem tv_ne {m : TriMesh} (hv : m.valid) {t : Nat} (ht : t < m.tris.size) :
    m.tris[t]!.eAB ≠ m.tris[t]!.eBC ∧ m.tris[t]!.eBC ≠ m.tris[t]!.eCA ∧
    m.tris[t]!.eCA ≠ m.tris[t]!.eAB := by
  have h := (hv.1 t ht).2.2.2.2.2.2; exact ⟨h.1, h.2.1, h.2.2.1⟩

private theorem tv_ep {m : TriMesh} (hv : m.valid) {t : Nat} (ht : t < m.tris.size) :
    (m.edges[m.tris[t]!.eAB]!).hasEndpoints m.tris[t]!.a m.tris[t]!.b ∧
    (m.edges[m.tris[t]!.eBC]!).hasEndpoints m.tris[t]!.b m.tris[t]!.c ∧
    (m.edges[m.tris[t]!.eCA]!).hasEndpoints m.tris[t]!.c m.tris[t]!.a := by
  have h := (hv.1 t ht).2.2.2.2.2.2.2.2.2; exact ⟨h.1, h.2.1, h.2.2.1⟩

private theorem tv_inc {m : TriMesh} (hv : m.valid) {t : Nat} (ht : t < m.tris.size) :
    ((m.edges[m.tris[t]!.eAB]!).triA = some t ∨ (m.edges[m.tris[t]!.eAB]!).triB = some t) ∧
    ((m.edges[m.tris[t]!.eBC]!).triA = some t ∨ (m.edges[m.tris[t]!.eBC]!).triB = some t) ∧
    ((m.edges[m.tris[t]!.eCA]!).triA = some t ∨ (m.edges[m.tris[t]!.eCA]!).triB = some t) := by
  have h := (hv.1 t ht).2.2.2.2.2.2.2.2.2.2.2.2; exact ⟨h.1, h.2.1, h.2.2.1⟩

private theorem tv_pos {m : TriMesh} (hv : m.valid) {t : Nat} (ht : t < m.tris.size) :
    cross2 m.verts[m.tris[t]!.a]! m.verts[m.tris[t]!.b]! m.verts[m.tris[t]!.c]! > 0 :=
  (hv.1 t ht).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem ev_vLR {m : TriMesh} (hv : m.valid) {e : Nat} (he : e < m.edges.size) :
    m.edges[e]!.vL < m.verts.size ∧ m.edges[e]!.vR < m.verts.size := by
  have h := hv.2 e he; exact ⟨h.1, h.2.1⟩

private theorem ev_triA {m : TriMesh} (hv : m.valid) {e : Nat} (he : e < m.edges.size) {t1 : Nat}
    (h1 : m.edges[e]!.triA = some t1) : t1 < m.tris.size ∧ m.tris[t1]!.hasEdge e :=
  (hv.2 e he).2.2.1 t1 h1

private theorem ev_triB {m : TriMesh} (hv : m.valid) {e : Nat} (he : e < m.edges.size) {t2 : Nat}
    (h2 : m.edges[e]!.triB = some t2) : t2 < m.tris.size ∧ m.tris[t2]!.hasEdge e :=
  (hv.2 e he).2.2.2.1 t2 h2

private theorem ev_both {m : TriMesh} (hv : m.valid) {e : Nat} (he : e < m.edges.size)
    {t1 t2 : Nat} (h1 : m.edges[e]!.triA = some t1) (h2 : m.edges[e]!.triB = some t2) :
    t1 ≠ t2 ∧ ∃ vA vB u v eAu evA eBv euB,
      orientTriForEdge m.tris[t1]! e = some (vA, u, v, eAu, evA) ∧
      orientTriForEdge m.tris[t2]! e = some (vB, v, u, eBv, euB) :=
  (hv.2 e he).2.2.2.2.1 t1 t2 h1 h2

private theorem ev_cov {m : TriMesh} (hv : m.valid) {e : Nat} (he : e < m.edges.size) {ti : Nat}
    (hti : ti < m.tris.size) (hh : m.tris[ti]!.hasEdge e) :
    m.edges[e]!.triA = some ti ∨ m.edges[e]!.triB = some ti :=
  (hv.2 e he).2.2.2.2.2 ti hti hh

private theorem valid_tri_preserve_edges {m : TriMesh} {edges3 : Array MeshEdge}
    (hv : m.valid) (hszE : edges3.size = m.edges.size) {ti : Nat} (hti : ti < m.tris.size)
    (hpresE : ∀ ek, ek < m.edges.size → m.tris[ti]!.hasEdge ek →
      (edges3[ek]!).vL = (m.edges[ek]!).vL ∧ (edges3[ek]!).vR = (m.edges[ek]!).vR ∧
      ((edges3[ek]!).triA = some ti ∨ (edges3[ek]!).triB = some ti)) :
    TriValidAt m.verts edges3 ti m.tris[ti]! := by
  have hv0 := tv_verts hv hti; have he0 := tv_edges hv hti
  have hne := tv_ne hv hti; have hep := tv_ep hv hti
  have hAB := hpresE _ he0.1 (Or.inl rfl)
  have hBC := hpresE _ he0.2.1 (Or.inr (Or.inl rfl))
  have hCA := hpresE _ he0.2.2 (Or.inr (Or.inr rfl))
  exact ⟨hv0.1, hv0.2.1, hv0.2.2, hszE.symm ▸ he0.1, hszE.symm ▸ he0.2.1, hszE.symm ▸ he0.2.2,
    hne.1, hne.2.1, hne.2.2,
    by unfold MeshEdge.hasEndpoints; rw [hAB.1, hAB.2.1]; exact hep.1,
    by unfold MeshEdge.hasEndpoints; rw [hBC.1, hBC.2.1]; exact hep.2.1,
    by unfold MeshEdge.hasEndpoints; rw [hCA.1, hCA.2.1]; exact hep.2.2,
    hAB.2.2, hBC.2.2, hCA.2.2, tv_pos hv hti⟩

public theorem tmesh_list_foldl_add_shift {α : Type} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => rw [List.foldl_nil, List.foldl_nil, Int.add_zero]
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, Int.zero_add, ih (init + f x), ih (f x), Int.add_assoc]

public section

/-! ## 1. Edelsbrunner–Shah & Worklist `forceLegalLoop` Termination & Local Delaunay Legality -/

theorem flip_preserves_area (vA u v vB : Point64) :
    cross2 vA u v + cross2 vB v u = cross2 u vB vA + cross2 v vA vB := by
  unfold cross2; grind

theorem lifting_volume_decrease_eq_inCircleDet (vA u v vB : Point64) :
    (liftVol6 vA u v + liftVol6 vB v u) - (liftVol6 u vB vA + liftVol6 v vA vB) =
      inCircleDet vA u v vB := by
  unfold liftVol6 cross2 inCircleDet; grind

theorem absLiftVol6_nonneg (a b c : Point64) : 0 ≤ absLiftVol6 a b c := by
  unfold absLiftVol6 liftVol6
  have hsq : 0 ≤ (a.x * a.x + a.y * a.y) + (b.x * b.x + b.y * b.y) + (c.x * c.x + c.y * c.y) :=
    Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _))
      (Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _)))
      (Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _))
  by_cases h : cross2 a b c ≥ 0
  · rw [ite_eq_left h]; exact Int.mul_nonneg h hsq
  · rw [ite_eq_right h, ← Int.neg_mul]
    exact Int.mul_nonneg (Int.le_of_lt (Int.neg_pos_of_neg (Int.not_le.mp h))) hsq

private theorem liftVol6_cyc (a b c : Point64) : liftVol6 a b c = liftVol6 b c a := by
  unfold liftVol6; rw [cross2_cyc a b c, Int.add_assoc, Int.add_comm (a.x * a.x + a.y * a.y)]

private theorem f_mul_neg_of_triSign_mul_neg {x y : Int} (h : triSign x * triSign y < 0) :
    x * y < 0 := by
  cases Int.lt_trichotomy x 0 with
  | inl hx =>
    have hy : 0 < y := Int.not_le.mp fun hle => by
      cases Int.lt_or_eq_of_le hle with
      | inl hy => rw [f_triSign_neg_iff.mpr hx, f_triSign_neg_iff.mpr hy] at h; exact d_false rfl h
      | inr hy => rw [hy, show triSign 0 = 0 from rfl, Int.mul_zero] at h; exact d_false rfl h
    exact Int.mul_neg_of_neg_of_pos hx hy
  | inr hx => cases hx with
    | inl hx =>
      rw [hx, show triSign 0 = 0 from rfl, Int.zero_mul] at h; exact absurd h (d_false rfl)
    | inr hx =>
      have hy : y < 0 := Int.not_le.mp fun hge => by
        cases Int.lt_or_eq_of_le hge with
        | inl hy =>
          rw [f_triSign_pos_iff.mpr hx, f_triSign_pos_iff.mpr hy] at h; exact d_false rfl h
        | inr hy => rw [← hy, show triSign 0 = 0 from rfl, Int.mul_zero] at h; exact d_false rfl h
      exact Int.mul_neg_of_pos_of_neg hx hy

theorem shouldFlipEdge_pos_props {vA u v vB : Point64} (hposA : cross2 vA u v > 0)
    (hflip : shouldFlipEdge vA u v vB = true) :
    cross2 vB v u > 0 ∧ cross2 u vB vA > 0 ∧ cross2 v vA vB > 0 ∧
    inCircleDet vA u v vB > 0 ∧
    absLiftVol6 u vB vA + absLiftVol6 v vA vB < absLiftVol6 vA u v + absLiftVol6 vB v u ∧
    shouldFlipEdge u vB vA v = false := by
  have hneg : inCircleDet u vB vA v = -inCircleDet vA u v vB := by
    rw [← lifting_volume_decrease_eq_inCircleDet u vB vA v,
      ← lifting_volume_decrease_eq_inCircleDet vA u v vB, Int.neg_sub,
      liftVol6_cyc vB v u, liftVol6_cyc v u vB, liftVol6_cyc vA u v, liftVol6_cyc u v vA,
      liftVol6_cyc v vA vB, liftVol6_cyc vA vB v, Int.add_comm (liftVol6 u vB v)]
  have hpos_lv : ∀ a b c : Point64, cross2 a b c > 0 → absLiftVol6 a b c = liftVol6 a b c :=
    fun a b c h => by unfold absLiftVol6; rw [ite_eq_left (Int.le_of_lt h)]
  unfold shouldFlipEdge at hflip; dsimp only at hflip
  have hoA : crossProductSign64 vA u v = 1 := by
    rw [crossProductSign64_exact, f_triSign_pos_iff]; exact hposA
  rw [hoA, show ((1 : Int) == 0) = false from rfl, Bool.false_or, Int.one_mul] at hflip
  have hBneg_sign : crossProductSign64 vB u v < 0 := Int.not_le.mp fun hge => by
    rw [decide_eq_true hge, ite_eq_left rfl] at hflip; exact Bool.false_ne_true hflip
  rw [decide_eq_false (Int.not_le.mpr hBneg_sign), ite_eq_right Bool.false_ne_true] at hflip
  have hUVneg : crossProductSign64 vA vB u * crossProductSign64 vA vB v < 0 :=
    Int.not_le.mp fun hge => by rw [ite_eq_left hge] at hflip; exact Bool.false_ne_true hflip
  rw [ite_eq_right (Int.not_le.mpr hUVneg), Bool.and_eq_true, bne_iff_ne] at hflip
  have hposB : cross2 vB v u > 0 := by
    have hlt := f_triSign_lt0_iff.mp (crossProductSign64_exact vB u v ▸ hBneg_sign)
    rw [cross2_swap_mid vB u v] at hlt; exact Int.neg_neg (cross2 vB v u) ▸ Int.neg_pos_of_neg hlt
  have hmul_neg : cross2 vA vB u * cross2 vA vB v < 0 := f_mul_neg_of_triSign_mul_neg
    (by rwa [crossProductSign64_exact, crossProductSign64_exact] at hUVneg)
  have hc1 : cross2 u vB vA = -cross2 vA vB u := by rw [cross2_cyc, cross2_cyc, cross2_swap_mid]
  have hc2 : cross2 v vA vB = cross2 vA vB v := cross2_cyc v vA vB
  have hsum_pos := (flip_preserves_area vA u v vB).symm ▸ Int.add_pos hposA hposB
  have hposC1 : cross2 u vB vA > 0 := Int.not_le.mp fun h => by
    have h2 : cross2 v vA vB > 0 := Int.not_le.mp fun h2 =>
      Int.not_le.mpr hsum_pos (Int.add_nonpos h h2)
    have h3 := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.le_of_lt h2)
    rw [hc1, Int.neg_neg, hc2] at h3; exact Int.not_lt.mpr h3 hmul_neg
  have hposC2 : cross2 v vA vB > 0 := Int.not_le.mp fun h => by
    have h3 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hposC1) h
    rw [hc1, Int.neg_mul, hc2] at h3; exact Int.not_lt.mpr h3 (Int.neg_pos_of_neg hmul_neg)
  have hic_pos : inCircleDet vA u v vB > 0 := by
    have hne' : inCircleDet vA u v vB ≠ 0 := mt f_triSign_zero_iff.mpr hflip.1
    cases Int.lt_trichotomy (inCircleDet vA u v vB) 0 with
    | inl hlt =>
      have hgt := hflip.2; unfold inCircleSign at hgt
      rw [decide_eq_true (f_triSign_lt0_iff.mpr hlt)] at hgt; cases hgt
    | inr h => exact h.elim (fun heq => absurd heq hne') id
  have hvol : absLiftVol6 u vB vA + absLiftVol6 v vA vB <
      absLiftVol6 vA u v + absLiftVol6 vB v u := by
    rw [hpos_lv _ _ _ hposC1, hpos_lv _ _ _ hposC2, hpos_lv _ _ _ hposA, hpos_lv _ _ _ hposB]
    exact Int.sub_pos.mp ((lifting_volume_decrease_eq_inCircleDet vA u v vB).symm ▸ hic_pos)
  have hno2 : shouldFlipEdge u vB vA v = false := by
    unfold shouldFlipEdge; dsimp only
    rw [show crossProductSign64 u vB vA = 1 by
      rw [crossProductSign64_exact, f_triSign_pos_iff]; exact hposC1]
    by_cases h1 : ((1 : Int) == 0 || decide (1 * crossProductSign64 v vB vA ≥ 0)) = true
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1]
      by_cases h2 : crossProductSign64 u v vB * crossProductSign64 u v vA ≥ 0
      · rw [ite_eq_left h2]
      · rw [ite_eq_right h2]; unfold inCircleSign
        rw [hneg, decide_eq_true (f_triSign_lt0_iff.mpr (Int.neg_neg_of_pos hic_pos)),
          show decide ((1 : Int) > 0) = true from rfl,
          show (true != true) = false from rfl, Bool.and_false]
  exact ⟨hposB, hposC1, hposC2, hic_pos, hvol, hno2⟩

private theorem list_foldl_set {α : Type} (l : List α) (f : α → Int) (idx : Nat) (v : α)
    (hidx : idx < l.length) :
    (l.set idx v).foldl (fun acc x => acc + f x) 0 =
      l.foldl (fun acc x => acc + f x) 0 - f l[idx] + f v := by
  induction l generalizing idx with
  | nil => cases hidx
  | cons a tl ih =>
    cases idx with
    | zero =>
      rw [List.set_cons_zero, List.foldl_cons, List.foldl_cons, Int.zero_add, Int.zero_add,
        tmesh_list_foldl_add_shift tl f (f v), tmesh_list_foldl_add_shift tl f (f a),
        List.getElem_cons_zero, Int.sub_eq_add_neg, Int.add_comm (f a),
        Int.add_assoc _ (f a) (-(f a)), f_i_add_neg_self, Int.add_zero, Int.add_comm]
    | succ j =>
      rw [List.set_cons_succ, List.foldl_cons, List.foldl_cons, Int.zero_add,
        tmesh_list_foldl_add_shift (tl.set j v) f (f a), tmesh_list_foldl_add_shift tl f (f a),
        ih j (Nat.lt_of_succ_lt_succ hidx), List.getElem_cons_succ, Int.sub_eq_add_neg,
        Int.sub_eq_add_neg, ← Int.add_assoc (f a) (_ + _), ← Int.add_assoc (f a)]

private theorem array_foldl_set! {α : Type} [Inhabited α] (a : Array α) (f : α → Int)
    (idx : Nat) (hidx : idx < a.size) (v : α) :
    (a.set! idx v).foldl (fun acc x => acc + f x) 0 =
      a.foldl (fun acc x => acc + f x) 0 - f a[idx]! + f v := by
  rw [Array.set!_eq_setIfInBounds, ← Array.foldl_toList, ← Array.foldl_toList,
    Array.toList_setIfInBounds,
    list_foldl_set a.toList f idx v (by rw [Array.length_toList]; exact hidx),
    getElem!_pos a idx hidx, Array.getElem_toList]

private theorem array_foldl_nonneg {α : Type} [Inhabited α] (a : Array α) (f : α → Int)
    (h : ∀ i, i < a.size → 0 ≤ f a[i]!) : 0 ≤ a.foldl (fun acc x => acc + f x) 0 := by
  rw [← Array.foldl_toList]
  suffices ∀ (l : List α), (∀ x ∈ l, 0 ≤ f x) → 0 ≤ l.foldl (fun acc x => acc + f x) 0 by
    apply this; intro x hx
    rcases List.getElem_of_mem hx with ⟨i, hi, heq⟩
    have hia : i < a.size := Array.length_toList ▸ hi
    rw [show x = a[i]! by rw [getElem!_pos a i hia, ← Array.getElem_toList]; exact heq.symm]
    exact h i hia
  intro l; induction l with
  | nil => intro _; exact Int.le_refl 0
  | cons x xs ih =>
    intro hall; rw [List.foldl_cons, Int.zero_add, tmesh_list_foldl_add_shift]
    exact Int.add_nonneg (hall x List.mem_cons_self)
      (ih (fun y hy => hall y (List.mem_cons_of_mem x hy)))

private theorem absLiftVol6_cyc (a b c : Point64) : absLiftVol6 a b c = absLiftVol6 b c a := by
  unfold absLiftVol6; rw [cross2_cyc a b c, liftVol6_cyc a b c]

private theorem orientTri_verts {m : TriMesh} {ti ei vA u v eAu evA : Nat}
    (hv : m.valid) (hti : ti < m.tris.size)
    (hor : orientTriForEdge m.tris[ti]! ei = some (vA, u, v, eAu, evA)) :
    vA < m.verts.size ∧ u < m.verts.size ∧ v < m.verts.size :=
  have h := tv_verts hv hti
  orientTri_elim hor (fun _ h1 h2 h3 _ _ => ⟨h1 ▸ h.1, h2 ▸ h.2.1, h3 ▸ h.2.2⟩)
    (fun _ h1 h2 h3 _ _ => ⟨h1 ▸ h.2.1, h2 ▸ h.2.2, h3 ▸ h.1⟩)
    (fun _ h1 h2 h3 _ _ => ⟨h1 ▸ h.2.2, h2 ▸ h.1, h3 ▸ h.2.1⟩)

private theorem orientTri_edges {m : TriMesh} {ti ei vA u v eAu evA : Nat}
    (hv : m.valid) (hti : ti < m.tris.size)
    (hor : orientTriForEdge m.tris[ti]! ei = some (vA, u, v, eAu, evA)) :
    eAu < m.edges.size ∧ evA < m.edges.size :=
  have h := tv_edges hv hti
  orientTri_elim hor (fun _ _ _ _ h4 h5 => ⟨h4 ▸ h.1, h5 ▸ h.2.2⟩)
    (fun _ _ _ _ h4 h5 => ⟨h4 ▸ h.2.1, h5 ▸ h.1⟩)
    (fun _ _ _ _ h4 h5 => ⟨h4 ▸ h.2.2, h5 ▸ h.2.1⟩)

private theorem orientTri_endpoints {m : TriMesh} {ti ei vA u v eAu evA : Nat}
    (hv : m.valid) (hti : ti < m.tris.size)
    (hor : orientTriForEdge m.tris[ti]! ei = some (vA, u, v, eAu, evA)) :
    (m.edges[ei]!).hasEndpoints u v ∧ (m.edges[eAu]!).hasEndpoints vA u ∧
    (m.edges[evA]!).hasEndpoints v vA :=
  have h := tv_ep hv hti
  orientTri_elim hor
    (fun hc h1 h2 h3 h4 h5 => by subst hc h1 h2 h3 h4 h5; exact ⟨h.2.1, h.1, h.2.2⟩)
    (fun hc h1 h2 h3 h4 h5 => by subst hc h1 h2 h3 h4 h5; exact ⟨h.2.2, h.2.1, h.1⟩)
    (fun hc h1 h2 h3 h4 h5 => by subst hc h1 h2 h3 h4 h5; exact ⟨h.1, h.2.2, h.2.1⟩)

private theorem orientTri_inc {m : TriMesh} {ti ei vA u v eAu evA : Nat}
    (hv : m.valid) (hti : ti < m.tris.size)
    (hor : orientTriForEdge m.tris[ti]! ei = some (vA, u, v, eAu, evA)) :
    ((m.edges[eAu]!).triA = some ti ∨ (m.edges[eAu]!).triB = some ti) ∧
    ((m.edges[evA]!).triA = some ti ∨ (m.edges[evA]!).triB = some ti) :=
  have h := tv_inc hv hti
  orientTri_elim hor (fun _ _ _ _ h4 h5 => ⟨h4 ▸ h.1, h5 ▸ h.2.2⟩)
    (fun _ _ _ _ h4 h5 => ⟨h4 ▸ h.2.1, h5 ▸ h.1⟩)
    (fun _ _ _ _ h4 h5 => ⟨h4 ▸ h.2.2, h5 ▸ h.2.1⟩)

private theorem orientTri_hasEdge {t : MeshTri} {ei vA u v eAu evA : Nat}
    (hor : orientTriForEdge t ei = some (vA, u, v, eAu, evA)) (ej : Nat) :
    t.hasEdge ej ↔ ej = ei ∨ ej = eAu ∨ ej = evA :=
  orientTri_elim hor
    (fun hc _ _ _ h4 h5 => by
      subst hc h4 h5; unfold MeshTri.hasEdge
      exact ⟨fun h => h.elim (fun e => Or.inr (Or.inl e.symm))
          (·.elim (fun e => Or.inl e.symm) (fun e => Or.inr (Or.inr e.symm))),
        fun h => h.elim (fun e => Or.inr (Or.inl e.symm))
          (·.elim (fun e => Or.inl e.symm) (fun e => Or.inr (Or.inr e.symm)))⟩)
    (fun hc _ _ _ h4 h5 => by
      subst hc h4 h5; unfold MeshTri.hasEdge
      exact ⟨fun h => h.elim (fun e => Or.inr (Or.inr e.symm))
          (·.elim (fun e => Or.inr (Or.inl e.symm)) (fun e => Or.inl e.symm)),
        fun h => h.elim (fun e => Or.inr (Or.inr e.symm))
          (·.elim (fun e => Or.inr (Or.inl e.symm)) (fun e => Or.inl e.symm))⟩)
    (fun hc _ _ _ h4 h5 => by
      subst hc h4 h5; unfold MeshTri.hasEdge
      exact ⟨fun h => h.elim (fun e => Or.inl e.symm)
          (·.elim (fun e => Or.inr (Or.inr e.symm)) (fun e => Or.inr (Or.inl e.symm))),
        fun h => h.elim (fun e => Or.inl e.symm)
          (·.elim (fun e => Or.inr (Or.inr e.symm)) (fun e => Or.inr (Or.inl e.symm)))⟩)

private theorem orientTri_area_vol {m : TriMesh} {ti ei vA u v eAu evA : Nat}
    (hor : orientTriForEdge m.tris[ti]! ei = some (vA, u, v, eAu, evA)) :
    cross2 m.verts[m.tris[ti]!.a]! m.verts[m.tris[ti]!.b]! m.verts[m.tris[ti]!.c]! =
      cross2 m.verts[vA]! m.verts[u]! m.verts[v]! ∧
    absLiftVol6 m.verts[m.tris[ti]!.a]! m.verts[m.tris[ti]!.b]! m.verts[m.tris[ti]!.c]! =
      absLiftVol6 m.verts[vA]! m.verts[u]! m.verts[v]! :=
  orientTri_elim hor
    (fun _ h1 h2 h3 _ _ => by subst h1 h2 h3; exact ⟨rfl, rfl⟩)
    (fun _ h1 h2 h3 _ _ => by subst h1 h2 h3; exact ⟨cross2_cyc _ _ _, absLiftVol6_cyc _ _ _⟩)
    (fun _ h1 h2 h3 _ _ => by
      subst h1 h2 h3
      exact ⟨(cross2_cyc _ _ _).trans (cross2_cyc _ _ _),
        (absLiftVol6_cyc _ _ _).trans (absLiftVol6_cyc _ _ _)⟩)

private theorem orientTriForEdge_rotate (t : MeshTri) (ei vA u v eAu evA : Nat)
    (h12 : t.eAB ≠ t.eBC) (h23 : t.eBC ≠ t.eCA) (h31 : t.eCA ≠ t.eAB)
    (hor : orientTriForEdge t ei = some (vA, u, v, eAu, evA)) :
    orientTriForEdge t eAu = some (v, vA, u, evA, ei) ∧
    orientTriForEdge t evA = some (u, v, vA, ei, eAu) :=
  orientTri_elim hor
    (fun hc h1 h2 h3 h4 h5 => by
      subst hc h1 h2 h3 h4 h5; exact ⟨orientTri_eAB t h12.symm h31, orientTri_eCA t h23⟩)
    (fun hc h1 h2 h3 h4 h5 => by
      subst hc h1 h2 h3 h4 h5; exact ⟨orientTri_eBC t, orientTri_eAB t h12.symm h31⟩)
    (fun hc h1 h2 h3 h4 h5 => by
      subst hc h1 h2 h3 h4 h5; exact ⟨orientTri_eCA t h23, orientTri_eBC t⟩)

private theorem orientTriForEdge_hasEdge {t : MeshTri} {ej o1 x1 y1 f1 f2 : Nat}
    (h : orientTriForEdge t ej = some (o1, x1, y1, f1, f2)) : t.hasEdge ej :=
  orientTri_elim h (fun hc _ _ _ _ _ => Or.inr (Or.inl hc))
    (fun hc _ _ _ _ _ => Or.inr (Or.inr hc)) (fun hc _ _ _ _ _ => Or.inl hc)

private theorem getElem!_set!_eq {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (v : α)
    (hi : i < a.size) (hj : j < a.size) : (a.set! i v)[j]! = if i = j then v else a[j]! := by
  rw [Array.set!_eq_setIfInBounds,
    getElem!_pos _ j (by rw [Array.size_setIfInBounds]; exact hj)]
  simp only [Array.setIfInBounds, hi, ↓reduceDIte]
  by_cases h : i = j
  · subst h; rw [Array.getElem_set_self, ite_eq_left rfl]
  · rw [ite_eq_right h, Array.getElem_set_ne hi hj h, ← getElem!_pos a j hj]

private theorem getElem!_modify_eq {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (f : α → α)
    (hj : j < a.size) : (a.modify i f)[j]! = if i = j then f a[j]! else a[j]! := by
  rw [getElem!_pos _ j (by rw [Array.size_modify]; exact hj), Array.getElem_modify]
  by_cases h : i = j
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, ← getElem!_pos a i hj]
  · rw [ite_eq_right h, ite_eq_right h, ← getElem!_pos a j hj]

private theorem getElem!_tris2 (tris : Array MeshTri) (tA tB : Nat) (tA' tB' : MeshTri)
    (htA : tA < tris.size) (htB : tB < tris.size) (ti : Nat) (hti : ti < tris.size) :
    ((tris.set! tA tA').set! tB tB')[ti]! =
      if ti = tB then tB' else if ti = tA then tA' else tris[ti]! := by
  have hsz : (tris.set! tA tA').size = tris.size := Array.size_set! _ _ _
  rw [getElem!_set!_eq _ tB ti tB' (hsz.symm ▸ htB) (hsz.symm ▸ hti)]
  by_cases h1 : ti = tB
  · rw [ite_eq_left h1.symm, ite_eq_left h1]
  · rw [ite_eq_right (Ne.symm h1), ite_eq_right h1, getElem!_set!_eq _ tA ti tA' htA hti]
    by_cases h2 : ti = tA
    · rw [ite_eq_left h2.symm, ite_eq_left h2]
    · rw [ite_eq_right (Ne.symm h2), ite_eq_right h2]

private theorem getElem!_edges3 (edges : Array MeshEdge) (ei euB evA tA tB : Nat) (e' : MeshEdge)
    (hei : ei < edges.size) (heuB : euB < edges.size) (hevA : evA < edges.size)
    (hne_i_vA : ei ≠ evA) (hne_i_uB : ei ≠ euB) (hne_vA_uB : evA ≠ euB)
    (ej : Nat) (hej : ej < edges.size) :
    (((edges.set! ei e').modify euB (·.replaceTri tB tA)).modify evA (·.replaceTri tA tB))[ej]! =
      if ej = evA then (edges[evA]!).replaceTri tA tB
      else if ej = euB then (edges[euB]!).replaceTri tB tA
      else if ej = ei then e' else edges[ej]! := by
  have hs1 : (edges.set! ei e').size = edges.size := Array.size_set! _ _ _
  have hs2 : ((edges.set! ei e').modify euB (·.replaceTri tB tA)).size = edges.size :=
    (Array.size_modify).trans hs1
  rw [getElem!_modify_eq _ evA ej _ (hs2.symm ▸ hej)]
  by_cases h1 : ej = evA
  · rw [ite_eq_left h1.symm, ite_eq_left h1, h1,
      getElem!_modify_eq _ euB evA _ (hs1.symm ▸ hevA), ite_eq_right hne_vA_uB.symm,
      getElem!_set!_eq _ ei evA e' hei hevA, ite_eq_right hne_i_vA]
  · rw [ite_eq_right (Ne.symm h1), ite_eq_right h1, getElem!_modify_eq _ euB ej _ (hs1.symm ▸ hej)]
    by_cases h2 : ej = euB
    · rw [ite_eq_left h2.symm, ite_eq_left h2, h2,
        getElem!_set!_eq _ ei euB e' hei heuB, ite_eq_right hne_i_uB]
    · rw [ite_eq_right (Ne.symm h2), ite_eq_right h2, getElem!_set!_eq _ ei ej e' hei hej]
      by_cases h3 : ej = ei
      · rw [ite_eq_left h3.symm, ite_eq_left h3]
      · rw [ite_eq_right (Ne.symm h3), ite_eq_right h3]

private theorem edge_and_step_eval (m : TriMesh) (ei tA tB vA vB u v eAu evA eBv euB : Nat)
    (hei : ei < m.edges.size) (hkind : m.edges[ei]!.kind = .loose)
    (hA : m.edges[ei]!.triA = some tA) (hB : m.edges[ei]!.triB = some tB)
    (htA : tA < m.tris.size) (htB : tB < m.tris.size) (hneAB : tA ≠ tB)
    (horA : orientTriForEdge m.tris[tA]! ei = some (vA, u, v, eAu, evA))
    (horB : orientTriForEdge m.tris[tB]! ei = some (vB, v, u, eBv, euB))
    (hvA : vA < m.verts.size) (hvB : vB < m.verts.size)
    (hu : u < m.verts.size) (hv : v < m.verts.size) :
    edgeShouldFlip m ei = shouldFlipEdge m.verts[vA]! m.verts[u]! m.verts[v]! m.verts[vB]! ∧
    ∀ rest, forceLegalStep m ei rest =
      if shouldFlipEdge m.verts[vA]! m.verts[u]! m.verts[v]! m.verts[vB]! = true then
        let tA' : MeshTri := { a := u, b := vB, c := vA, eAB := euB, eBC := ei, eCA := eAu }
        let tB' : MeshTri := { a := v, b := vA, c := vB, eAB := evA, eBC := ei, eCA := eBv }
        let tris' := (m.tris.set! tA tA').set! tB tB'
        let e' : MeshEdge :=
          { vL := vA, vR := vB, kind := .loose, triA := some tA, triB := some tB }
        let edges3 :=
          ((m.edges.set! ei e').modify euB (·.replaceTri tB tA)).modify evA (·.replaceTri tA tB)
        let st4 := pushIfLoose edges3 eBv (pushIfLoose edges3 evA
          (pushIfLoose edges3 euB (pushIfLoose edges3 eAu rest)))
        ({ verts := m.verts, edges := edges3, tris := tris' }, st4)
      else (m, rest) := by
  have hbad : ((tA == tB) || decide (tA ≥ m.tris.size) || decide (tB ≥ m.tris.size)) = false := by
    rw [beq_false_of_ne hneAB, decide_eq_false (Nat.not_le.mpr htA),
      decide_eq_false (Nat.not_le.mpr htB)]; rfl
  have hok : ((u == u) && (v == v) && decide (vA < m.verts.size) && decide (vB < m.verts.size) &&
      decide (u < m.verts.size) && decide (v < m.verts.size)) = true := by
    rw [beq_self_eq_true, beq_self_eq_true, decide_eq_true hvA, decide_eq_true hvB,
      decide_eq_true hu, decide_eq_true hv]; rfl
  constructor
  · unfold edgeShouldFlip; dsimp only
    rw [ite_eq_right (Nat.not_le.mpr hei), hkind,
      show (EdgeKind.loose != EdgeKind.loose) = false from rfl, ite_eq_right (d_false rfl), hA, hB]
    dsimp only; rw [hbad, ite_eq_right (d_false rfl), horA, horB]; dsimp only
    rw [hok, ite_eq_left rfl]
  · intro rest; unfold forceLegalStep; dsimp only
    rw [ite_eq_right (Nat.not_le.mpr hei), hkind,
      show (EdgeKind.loose != EdgeKind.loose) = false from rfl, ite_eq_right (d_false rfl), hA, hB]
    dsimp only; rw [hbad, ite_eq_right (d_false rfl), horA, horB]; dsimp only
    rw [hok, Bool.true_and]

private theorem pushIfLoose_spec (edges : Array MeshEdge) (ej : Nat) (stack : List Nat) :
    (pushIfLoose edges ej stack).length ≤ stack.length + 1 ∧
    (∀ x ∈ stack, x ∈ pushIfLoose edges ej stack) ∧
    (ej < edges.size → edges[ej]!.kind = .loose → ej ∈ pushIfLoose edges ej stack) := by
  unfold pushIfLoose
  by_cases h : (decide (ej < edges.size) && (edges[ej]!.kind == .loose)) = true
  · rw [ite_eq_left h, List.length_cons]
    exact ⟨Nat.le_refl _, fun x hx => List.mem_cons_of_mem ej hx, fun _ _ => List.mem_cons_self⟩
  · rw [ite_eq_right h]
    exact ⟨Nat.le_succ _, fun _ hx => hx,
      fun h1 h2 => False.elim (h (by rw [decide_eq_true h1, h2]; rfl))⟩

private theorem replaceTri_eq_cases (ed : MeshEdge) (oldT newT : Nat)
    (hhas : ed.triA = some oldT ∨ ed.triB = some oldT)
    (hnoA : ed.triA ≠ some newT) (hnoB : ed.triB ≠ some newT) :
    (ed.triA = some oldT ∧ ed.replaceTri oldT newT = { ed with triA := some newT }) ∨
    (ed.triA ≠ some oldT ∧ ed.triB = some oldT ∧
      ed.replaceTri oldT newT = { ed with triB := some newT }) := by
  have hn : (ed.triA == some newT || ed.triB == some newT) = false := by
    rw [beq_false_of_ne hnoA, beq_false_of_ne hnoB]; rfl
  unfold MeshEdge.replaceTri; rw [hn, ite_eq_right (d_false rfl)]
  by_cases h1 : ed.triA = some oldT
  · exact Or.inl ⟨h1, by rw [h1, beq_self_eq_true, ite_eq_left rfl]⟩
  · have h2 := hhas.resolve_left h1
    exact Or.inr ⟨h1, h2, by
      rw [beq_false_of_ne h1, ite_eq_right (d_false rfl), h2, beq_self_eq_true, ite_eq_left rfl]⟩

private theorem replaceTri_vLvR {ed : MeshEdge} {oldT newT : Nat}
    (hhas : ed.triA = some oldT ∨ ed.triB = some oldT)
    (hnoA : ed.triA ≠ some newT) (hnoB : ed.triB ≠ some newT) :
    (ed.replaceTri oldT newT).vL = ed.vL ∧ (ed.replaceTri oldT newT).vR = ed.vR ∧
    ((ed.replaceTri oldT newT).triA = some newT ∨ (ed.replaceTri oldT newT).triB = some newT) := by
  rcases replaceTri_eq_cases ed oldT newT hhas hnoA hnoB with ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [h]
  · exact ⟨rfl, rfl, Or.inl rfl⟩
  · exact ⟨rfl, rfl, Or.inr rfl⟩

private theorem replaceTri_other {ed : MeshEdge} {oldT newT x : Nat}
    (hhas : ed.triA = some oldT ∨ ed.triB = some oldT)
    (hnoA : ed.triA ≠ some newT) (hnoB : ed.triB ≠ some newT)
    (hxN : x ≠ newT) (hxO : x ≠ oldT) :
    ((ed.replaceTri oldT newT).triA = some x ↔ ed.triA = some x) ∧
    ((ed.replaceTri oldT newT).triB = some x ↔ ed.triB = some x) := by
  rcases replaceTri_eq_cases ed oldT newT hhas hnoA hnoB with ⟨h1, h⟩ | ⟨_, h2, h⟩ <;> rw [h]
  · exact ⟨⟨fun e => absurd (Option.some.inj e).symm hxN,
      fun e => absurd (Option.some.inj (h1.symm.trans e)).symm hxO⟩, Iff.rfl⟩
  · exact ⟨Iff.rfl, ⟨fun e => absurd (Option.some.inj e).symm hxN,
      fun e => absurd (Option.some.inj (h2.symm.trans e)).symm hxO⟩⟩

private theorem replaceTri_new_old {ed : MeshEdge} {oldT newT : Nat}
    (hhas : ed.triA = some oldT ∨ ed.triB = some oldT)
    (hnoA : ed.triA ≠ some newT) (hnoB : ed.triB ≠ some newT)
    (hdisj : ed.triA = some oldT → ed.triB ≠ some oldT) :
    (ed.replaceTri oldT newT).triA ≠ some oldT ∧ (ed.replaceTri oldT newT).triB ≠ some oldT ∧
    ((ed.replaceTri oldT newT).triA = some newT ↔ ed.triA = some oldT) ∧
    ((ed.replaceTri oldT newT).triB = some newT ↔ ed.triB = some oldT) := by
  have hneON : oldT ≠ newT := fun e => by subst e; exact hhas.elim hnoA hnoB
  rcases replaceTri_eq_cases ed oldT newT hhas hnoA hnoB with ⟨h1, h⟩ | ⟨h1, h2, h⟩ <;> rw [h]
  · exact ⟨fun e => hneON (Option.some.inj e).symm, hdisj h1,
      ⟨fun _ => h1, fun _ => rfl⟩, ⟨fun e => absurd e hnoB, fun e => absurd e (hdisj h1)⟩⟩
  · exact ⟨h1, fun e => hneON (Option.some.inj e).symm,
      ⟨fun e => absurd e hnoA, fun e => absurd e h1⟩, ⟨fun _ => h2, fun _ => rfl⟩⟩

private theorem replacedEdge_valid (m : TriMesh) (tris' : Array MeshTri)
    (eX oldT newT x1 y1 oOld oNew f1o f2o f1n f2n : Nat)
    (hvalid : m.valid) (heX : eX < m.edges.size) (hnewLt : newT < m.tris.size)
    (hszT : tris'.size = m.tris.size)
    (hinc : (m.edges[eX]!).triA = some oldT ∨ (m.edges[eX]!).triB = some oldT)
    (hnoNew : (m.edges[eX]!).triA ≠ some newT ∧ (m.edges[eX]!).triB ≠ some newT)
    (hotherT : ∀ ti, ti < m.tris.size → ti ≠ oldT → ti ≠ newT → tris'[ti]! = m.tris[ti]!)
    (hnewHas : (tris'[newT]!).hasEdge eX) (holdNotHas : ¬ (tris'[oldT]!).hasEdge eX)
    (horOld : orientTriForEdge m.tris[oldT]! eX = some (oOld, x1, y1, f1o, f2o))
    (horNew : orientTriForEdge tris'[newT]! eX = some (oNew, x1, y1, f1n, f2n)) :
    EdgeValidAt m.verts tris' eX ((m.edges[eX]!).replaceTri oldT newT) := by
  have hvLR := ev_vLR hvalid heX
  have hdisj : (m.edges[eX]!).triA = some oldT → (m.edges[eX]!).triB ≠ some oldT :=
    fun h1 h2 => (ev_both hvalid heX h1 h2).1 rfl
  have hLR := replaceTri_vLvR hinc hnoNew.1 hnoNew.2
  have hNO := replaceTri_new_old hinc hnoNew.1 hnoNew.2 hdisj
  unfold EdgeValidAt; rw [hszT]
  refine ⟨hLR.1.symm ▸ hvLR.1, hLR.2.1.symm ▸ hvLR.2,
    fun t1 ht1 => ?_, fun t2 ht2 => ?_, fun t1 t2 ht1 ht2 => ?_, fun ti hti hhas => ?_⟩
  · by_cases h1 : t1 = newT
    · rw [h1]; exact ⟨hnewLt, hnewHas⟩
    · have hneO : t1 ≠ oldT := fun e => hNO.1 (e ▸ ht1)
      have hA := ev_triA hvalid heX ((replaceTri_other hinc hnoNew.1 hnoNew.2 h1 hneO).1.mp ht1)
      exact ⟨hA.1, by rw [hotherT t1 hA.1 hneO h1]; exact hA.2⟩
  · by_cases h1 : t2 = newT
    · rw [h1]; exact ⟨hnewLt, hnewHas⟩
    · have hneO : t2 ≠ oldT := fun e => hNO.2.1 (e ▸ ht2)
      have hB := ev_triB hvalid heX ((replaceTri_other hinc hnoNew.1 hnoNew.2 h1 hneO).2.mp ht2)
      exact ⟨hB.1, by rw [hotherT t2 hB.1 hneO h1]; exact hB.2⟩
  · by_cases h1N : t1 = newT
    · rw [h1N] at ht1 ⊢
      have h2neN : t2 ≠ newT := fun e =>
        (ev_both hvalid heX (hNO.2.2.1.mp ht1) (hNO.2.2.2.mp (e ▸ ht2))).1 rfl
      have h2neO : t2 ≠ oldT := fun e => hNO.2.1 (e ▸ ht2)
      have ht1o := hNO.2.2.1.mp ht1
      have ht2o := (replaceTri_other hinc hnoNew.1 hnoNew.2 h2neN h2neO).2.mp ht2
      refine ⟨Ne.symm h2neN, ?_⟩
      rcases (ev_both hvalid heX ht1o ht2o).2 with ⟨oA, oB, px, py, e1, e2, e3, e4, ho1, ho2⟩
      exact opt5_elim (horOld.symm.trans ho1) fun _ hx hy _ _ =>
        ⟨oNew, oB, x1, y1, f1n, f2n, e3, e4, horNew,
          by rw [hotherT t2 (ev_triB hvalid heX ht2o).1 h2neO h2neN, ← hx, ← hy]; exact ho2⟩
    · have h2N : t2 = newT := by
        by_cases h2 : t2 = newT
        · exact h2
        · exact False.elim (hLR.2.2.elim (fun hA' => h1N (Option.some.inj (ht1.symm.trans hA')))
            (fun hB' => h2 (Option.some.inj (ht2.symm.trans hB'))))
      rw [h2N] at ht2 ⊢
      have h1neO : t1 ≠ oldT := fun e => hNO.1 (e ▸ ht1)
      have ht1o := (replaceTri_other hinc hnoNew.1 hnoNew.2 h1N h1neO).1.mp ht1
      have ht2o := hNO.2.2.2.mp ht2
      refine ⟨h1N, ?_⟩
      rcases (ev_both hvalid heX ht1o ht2o).2 with ⟨oA, oB, px, py, e1, e2, e3, e4, ho1, ho2⟩
      exact opt5_elim (horOld.symm.trans ho2) fun _ hy hx _ _ =>
        ⟨oA, oNew, y1, x1, e1, e2, f1n, f2n,
          by rw [hotherT t1 (ev_triA hvalid heX ht1o).1 h1neO h1N, ← hx, ← hy]; exact ho1, horNew⟩
  · by_cases h1 : ti = newT
    · rw [h1]; exact hLR.2.2
    · by_cases h2 : ti = oldT
      · rw [h2] at hhas; exact absurd hhas holdNotHas
      · rw [hotherT ti hti h2 h1] at hhas
        have hxy := replaceTri_other hinc hnoNew.1 hnoNew.2 h1 h2
        exact (ev_cov hvalid heX hti hhas).elim (fun h => Or.inl (hxy.1.mpr h))
          (fun h => Or.inr (hxy.2.mpr h))

private theorem flip_other_edge_valid (m : TriMesh) (tris' : Array MeshTri)
    (ei tA tB vA vB u v eAu evA eBv euB ej : Nat)
    (hvalid : m.valid) (hej : ej < m.edges.size) (hszT : tris'.size = m.tris.size)
    (hT_tB : tris'[tB]! = { a := v, b := vA, c := vB, eAB := evA, eBC := ei, eCA := eBv })
    (hT_tA : tris'[tA]! = { a := u, b := vB, c := vA, eAB := euB, eBC := ei, eCA := eAu })
    (hT_other : ∀ ti, ti < m.tris.size → ti ≠ tA → ti ≠ tB → tris'[ti]! = m.tris[ti]!)
    (hInc_Au : (m.edges[eAu]!).triA = some tA ∨ (m.edges[eAu]!).triB = some tA)
    (hInc_Bv : (m.edges[eBv]!).triA = some tB ∨ (m.edges[eBv]!).triB = some tB)
    (hHasA : ∀ ek, (m.tris[tA]!).hasEdge ek ↔ ek = ei ∨ ek = eAu ∨ ek = evA)
    (hHasB : ∀ ek, (m.tris[tB]!).hasEdge ek ↔ ek = ei ∨ ek = eBv ∨ ek = euB)
    (horA_Au : orientTriForEdge m.tris[tA]! eAu = some (v, vA, u, evA, ei))
    (horB_Bv : orientTriForEdge m.tris[tB]! eBv = some (u, vB, v, euB, ei))
    (horA'_Au : orientTriForEdge tris'[tA]! eAu = some (vB, vA, u, ei, euB))
    (horB'_Bv : orientTriForEdge tris'[tB]! eBv = some (vA, vB, v, ei, evA))
    (c1 : ej ≠ evA) (c2 : ej ≠ euB) (c3 : ej ≠ ei) :
    EdgeValidAt m.verts tris' ej m.edges[ej]! := by
  unfold EdgeValidAt; rw [hszT]
  have hvLR := ev_vLR hvalid hej
  have htri_upd : ∀ ti, ti < m.tris.size → (m.tris[ti]!).hasEdge ej → (tris'[ti]!).hasEdge ej :=
    fun ti hti hh => by
      by_cases htb : ti = tB
      · rw [htb] at hh ⊢; rw [hT_tB]
        exact ((hHasB ej).mp hh).elim (absurd · c3)
          (·.elim (fun h => Or.inr (Or.inr h.symm)) (absurd · c2))
      · by_cases hta : ti = tA
        · rw [hta] at hh ⊢; rw [hT_tA]
          exact ((hHasA ej).mp hh).elim (absurd · c3)
            (·.elim (fun h => Or.inr (Or.inr h.symm)) (absurd · c1))
        · rw [hT_other ti hti hta htb]; exact hh
  have hor_same : ∀ ti o1 x1 y1 f1 f2, ti < m.tris.size →
      orientTriForEdge m.tris[ti]! ej = some (o1, x1, y1, f1, f2) →
      ∃ o' f1' f2', orientTriForEdge tris'[ti]! ej = some (o', x1, y1, f1', f2') :=
    fun ti o1 x1 y1 f1 f2 hti ho => by
      by_cases htb : ti = tB
      · rw [htb] at ho ⊢
        exact ((hHasB ej).mp (orientTriForEdge_hasEdge ho)).elim (absurd · c3)
          (·.elim (fun h => opt5_elim (horB_Bv.symm.trans (h ▸ ho)) fun _ hx hy _ _ =>
              ⟨vA, ei, evA, by rw [h, hx, hy]; exact horB'_Bv⟩) (absurd · c2))
      · by_cases hta : ti = tA
        · rw [hta] at ho ⊢
          exact ((hHasA ej).mp (orientTriForEdge_hasEdge ho)).elim (absurd · c3)
            (·.elim (fun h => opt5_elim (horA_Au.symm.trans (h ▸ ho)) fun _ hx hy _ _ =>
                ⟨vB, ei, euB, by rw [h, hx, hy]; exact horA'_Au⟩) (absurd · c1))
        · rw [hT_other ti hti hta htb]; exact ⟨o1, f1, f2, ho⟩
  refine ⟨hvLR.1, hvLR.2,
    fun t1 h1 => have hA := ev_triA hvalid hej h1; ⟨hA.1, htri_upd t1 hA.1 hA.2⟩,
    fun t2 h2 => have hB := ev_triB hvalid hej h2; ⟨hB.1, htri_upd t2 hB.1 hB.2⟩,
    fun t1 t2 h1 h2 => ?_, fun ti hti hhas => ?_⟩
  · have hBo := ev_both hvalid hej h1 h2; refine ⟨hBo.1, ?_⟩
    rcases hBo.2 with ⟨oA, oB, x1, y1, e1, e2, e3, e4, ho1, ho2⟩
    rcases hor_same t1 oA x1 y1 e1 e2 (ev_triA hvalid hej h1).1 ho1 with ⟨oA', f1', f2', ho1'⟩
    rcases hor_same t2 oB y1 x1 e3 e4 (ev_triB hvalid hej h2).1 ho2 with ⟨oB', f3', f4', ho2'⟩
    exact ⟨oA', oB', x1, y1, f1', f2', f3', f4', ho1', ho2'⟩
  · by_cases htb : ti = tB
    · rw [htb] at hhas ⊢; rw [hT_tB] at hhas
      exact hhas.elim (fun h => absurd h.symm c1)
        (·.elim (fun h => absurd h.symm c3) (fun h => h ▸ hInc_Bv))
    · by_cases hta : ti = tA
      · rw [hta] at hhas ⊢; rw [hT_tA] at hhas
        exact hhas.elim (fun h => absurd h.symm c2)
          (·.elim (fun h => absurd h.symm c3) (fun h => h ▸ hInc_Au))
      · rw [hT_other ti hti hta htb] at hhas; exact ev_cov hvalid hej hti hhas

private theorem flip_tris_valid_core (m : TriMesh) (tris' : Array MeshTri) (edges3 : Array MeshEdge)
    (ei tA tB vA vB u v eAu evA eBv euB : Nat)
    (hvalid : m.valid) (hei_lt : ei < m.edges.size) (htA_lt : tA < m.tris.size)
    (htB_lt : tB < m.tris.size)
    (hA : (m.edges[ei]!).triA = some tA) (hB : (m.edges[ei]!).triB = some tB)
    (horA : orientTriForEdge m.tris[tA]! ei = some (vA, u, v, eAu, evA))
    (horB : orientTriForEdge m.tris[tB]! ei = some (vB, v, u, eBv, euB))
    (hposC1 : cross2 m.verts[u]! m.verts[vB]! m.verts[vA]! > 0)
    (hposC2 : cross2 m.verts[v]! m.verts[vA]! m.verts[vB]! > 0)
    (hne_i_Au : ei ≠ eAu) (hne_i_vA : ei ≠ evA) (hne_i_Bv : ei ≠ eBv) (hne_i_uB : ei ≠ euB)
    (hne_Au_uB : eAu ≠ euB) (hne_vA_Bv : evA ≠ eBv) (hne_vA_uB : evA ≠ euB)
    (huB_noA : (m.edges[euB]!).triA ≠ some tA ∧ (m.edges[euB]!).triB ≠ some tA)
    (hvA_noB : (m.edges[evA]!).triA ≠ some tB ∧ (m.edges[evA]!).triB ≠ some tB)
    (hszE : edges3.size = m.edges.size) (hszT : tris'.size = m.tris.size)
    (hT_tB : tris'[tB]! = { a := v, b := vA, c := vB, eAB := evA, eBC := ei, eCA := eBv })
    (hT_tA : tris'[tA]! = { a := u, b := vB, c := vA, eAB := euB, eBC := ei, eCA := eAu })
    (hT_other : ∀ ti, ti < m.tris.size → ti ≠ tA → ti ≠ tB → tris'[ti]! = m.tris[ti]!)
    (hgetE : ∀ ej, ej < m.edges.size →
      edges3[ej]! = if ej = evA then (m.edges[evA]!).replaceTri tA tB
        else if ej = euB then (m.edges[euB]!).replaceTri tB tA
        else if ej = ei then
          { vL := vA, vR := vB, kind := .loose, triA := some tA, triB := some tB }
        else m.edges[ej]!)
    (hE_eAu : edges3[eAu]! = m.edges[eAu]!) (hE_eBv : edges3[eBv]! = m.edges[eBv]!) :
    ∀ ti, ti < tris'.size → TriValidAt m.verts edges3 ti tris'[ti]! := by
  have hvA := orientTri_verts hvalid htA_lt horA; have hvB := orientTri_verts hvalid htB_lt horB
  have heA := orientTri_edges hvalid htA_lt horA; have heB := orientTri_edges hvalid htB_lt horB
  have hepA := orientTri_endpoints hvalid htA_lt horA
  have hepB := orientTri_endpoints hvalid htB_lt horB
  have hincA := orientTri_inc hvalid htA_lt horA; have hincB := orientTri_inc hvalid htB_lt horB
  have hLR_uB := replaceTri_vLvR hincB.2 huB_noA.1 huB_noA.2
  have hLR_vA := replaceTri_vLvR hincA.2 hvA_noB.1 hvA_noB.2
  have hE_ei : edges3[ei]! =
      { vL := vA, vR := vB, kind := .loose, triA := some tA, triB := some tB } := by
    rw [hgetE ei hei_lt, ite_eq_right hne_i_vA, ite_eq_right hne_i_uB, ite_eq_left rfl]
  have hE_evA : edges3[evA]! = (m.edges[evA]!).replaceTri tA tB := by
    rw [hgetE evA heA.2, ite_eq_left rfl]
  have hE_euB : edges3[euB]! = (m.edges[euB]!).replaceTri tB tA := by
    rw [hgetE euB heB.2, ite_eq_right hne_vA_uB.symm, ite_eq_left rfl]
  intro ti hti; rw [hszT] at hti
  by_cases h1 : ti = tB
  · rw [h1, hT_tB]
    exact ⟨hvA.2.2, hvA.1, hvB.1, hszE.symm ▸ heA.2, hszE.symm ▸ hei_lt, hszE.symm ▸ heB.1,
      hne_i_vA.symm, hne_i_Bv, hne_vA_Bv.symm,
      by rw [hE_evA]; unfold MeshEdge.hasEndpoints; rw [hLR_vA.1, hLR_vA.2.1]; exact hepA.2.2,
      by rw [hE_ei]; exact Or.inl ⟨rfl, rfl⟩, by rw [hE_eBv]; exact hepB.2.1,
      by rw [hE_evA]; exact hLR_vA.2.2, by rw [hE_ei]; exact Or.inr rfl,
      by rw [hE_eBv]; exact hincB.1, hposC2⟩
  · by_cases h2 : ti = tA
    · rw [h2, hT_tA]
      exact ⟨hvA.2.1, hvB.1, hvA.1, hszE.symm ▸ heB.2, hszE.symm ▸ hei_lt, hszE.symm ▸ heA.1,
        hne_i_uB.symm, hne_i_Au, hne_Au_uB,
        by rw [hE_euB]; unfold MeshEdge.hasEndpoints; rw [hLR_uB.1, hLR_uB.2.1]; exact hepB.2.2,
        by rw [hE_ei]; exact Or.inr ⟨rfl, rfl⟩, by rw [hE_eAu]; exact hepA.2.1,
        by rw [hE_euB]; exact hLR_uB.2.2, by rw [hE_ei]; exact Or.inl rfl,
        by rw [hE_eAu]; exact hincA.1, hposC1⟩
    · rw [hT_other ti hti h2 h1]
      refine valid_tri_preserve_edges hvalid hszE hti (fun ek hek hh => ?_)
      have hneI : ek ≠ ei := fun e => (ev_cov hvalid hei_lt hti (e ▸ hh)).elim
        (fun ha' => h2 (Option.some.inj (ha'.symm.trans hA)))
        (fun hb' => h1 (Option.some.inj (hb'.symm.trans hB)))
      have hinc := ev_cov hvalid hek hti hh; rw [hgetE ek hek]
      by_cases c1 : ek = evA
      · rw [ite_eq_left c1]; rw [c1] at hinc ⊢
        have hxy := replaceTri_other hincA.2 hvA_noB.1 hvA_noB.2 h1 h2
        exact ⟨hLR_vA.1, hLR_vA.2.1,
          hinc.elim (fun h => Or.inl (hxy.1.mpr h)) (fun h => Or.inr (hxy.2.mpr h))⟩
      · by_cases c2 : ek = euB
        · rw [ite_eq_right c1, ite_eq_left c2]; rw [c2] at hinc ⊢
          have hxy := replaceTri_other hincB.2 huB_noA.1 huB_noA.2 h2 h1
          exact ⟨hLR_uB.1, hLR_uB.2.1,
            hinc.elim (fun h => Or.inl (hxy.1.mpr h)) (fun h => Or.inr (hxy.2.mpr h))⟩
        · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right hneI]; exact ⟨rfl, rfl, hinc⟩

private theorem flip_edge_ei_valid (m : TriMesh) (tris' : Array MeshTri)
    (ei tA tB vA vB u v eAu evA eBv euB : Nat)
    (hvalid : m.valid) (hei_lt : ei < m.edges.size)
    (htA_lt : tA < m.tris.size) (htB_lt : tB < m.tris.size) (hneAB : tA ≠ tB)
    (hvA_lt : vA < m.verts.size) (hvB_lt : vB < m.verts.size)
    (hA : (m.edges[ei]!).triA = some tA) (hB : (m.edges[ei]!).triB = some tB)
    (hszT : tris'.size = m.tris.size)
    (hT_tB : tris'[tB]! = { a := v, b := vA, c := vB, eAB := evA, eBC := ei, eCA := eBv })
    (hT_tA : tris'[tA]! = { a := u, b := vB, c := vA, eAB := euB, eBC := ei, eCA := eAu })
    (hT_other : ∀ ti, ti < m.tris.size → ti ≠ tA → ti ≠ tB → tris'[ti]! = m.tris[ti]!) :
    EdgeValidAt m.verts tris' ei
      { vL := vA, vR := vB, kind := .loose, triA := some tA, triB := some tB } := by
  unfold EdgeValidAt; rw [hszT]
  refine ⟨hvA_lt, hvB_lt,
    fun t1 h1 => by rw [(Option.some.inj h1).symm, hT_tA]; exact ⟨htA_lt, Or.inr (Or.inl rfl)⟩,
    fun t2 h2 => by rw [(Option.some.inj h2).symm, hT_tB]; exact ⟨htB_lt, Or.inr (Or.inl rfl)⟩,
    fun t1 t2 h1 h2 => by
      rw [(Option.some.inj h1).symm, (Option.some.inj h2).symm, hT_tA, hT_tB]
      exact ⟨hneAB, u, v, vB, vA, euB, eAu, evA, eBv, orientTri_eBC _, orientTri_eBC _⟩,
    fun ti hti hhas => ?_⟩
  by_cases htb : ti = tB
  · exact Or.inr (congrArg some htb.symm)
  · by_cases hta : ti = tA
    · exact Or.inl (congrArg some hta.symm)
    · rw [hT_other ti hti hta htb] at hhas
      exact False.elim ((ev_cov hvalid hei_lt hti hhas).elim
        (fun h1 => hta (Option.some.inj (h1.symm.trans hA)))
        (fun h2 => htb (Option.some.inj (h2.symm.trans hB))))

private theorem flip_mesh_valid_core (m : TriMesh) (tris' : Array MeshTri) (edges3 : Array MeshEdge)
    (ei tA tB vA vB u v eAu evA eBv euB : Nat)
    (hvalid : m.valid) (hei_lt : ei < m.edges.size) (htA_lt : tA < m.tris.size)
    (htB_lt : tB < m.tris.size) (hneAB : tA ≠ tB)
    (hA : (m.edges[ei]!).triA = some tA) (hB : (m.edges[ei]!).triB = some tB)
    (horA : orientTriForEdge m.tris[tA]! ei = some (vA, u, v, eAu, evA))
    (horB : orientTriForEdge m.tris[tB]! ei = some (vB, v, u, eBv, euB))
    (hposC1 : cross2 m.verts[u]! m.verts[vB]! m.verts[vA]! > 0)
    (hposC2 : cross2 m.verts[v]! m.verts[vA]! m.verts[vB]! > 0)
    (hne_i_Au : ei ≠ eAu) (hne_i_vA : ei ≠ evA) (hne_i_Bv : ei ≠ eBv) (hne_i_uB : ei ≠ euB)
    (hne_Au_vA : eAu ≠ evA) (hne_Au_uB : eAu ≠ euB) (hne_vA_Bv : evA ≠ eBv)
    (hne_vA_uB : evA ≠ euB) (hne_Bv_uB : eBv ≠ euB)
    (hszE : edges3.size = m.edges.size) (hszT : tris'.size = m.tris.size)
    (hgetT : ∀ ti, ti < m.tris.size →
      tris'[ti]! = if ti = tB then { a := v, b := vA, c := vB, eAB := evA, eBC := ei, eCA := eBv }
        else if ti = tA then { a := u, b := vB, c := vA, eAB := euB, eBC := ei, eCA := eAu }
        else m.tris[ti]!)
    (hgetE : ∀ ej, ej < m.edges.size →
      edges3[ej]! = if ej = evA then (m.edges[evA]!).replaceTri tA tB
        else if ej = euB then (m.edges[euB]!).replaceTri tB tA
        else if ej = ei then
          { vL := vA, vR := vB, kind := .loose, triA := some tA, triB := some tB }
        else m.edges[ej]!) :
    TriMesh.valid { verts := m.verts, edges := edges3, tris := tris' } := by
  have hvA := orientTri_verts hvalid htA_lt horA; have hvB := orientTri_verts hvalid htB_lt horB
  have heA := orientTri_edges hvalid htA_lt horA; have heB := orientTri_edges hvalid htB_lt horB
  have hincA := orientTri_inc hvalid htA_lt horA; have hincB := orientTri_inc hvalid htB_lt horB
  have hHasA := orientTri_hasEdge horA; have hHasB := orientTri_hasEdge horB
  have hnot_mem3 : ∀ {x a b c : Nat}, x ≠ a → x ≠ b → x ≠ c → ¬(x = a ∨ x = b ∨ x = c) :=
    fun h1 h2 h3 h => h.elim h1 (·.elim h2 h3)
  have huB_noA : (m.edges[euB]!).triA ≠ some tA ∧ (m.edges[euB]!).triB ≠ some tA :=
    ⟨fun h => hnot_mem3 hne_i_uB.symm hne_Au_uB.symm hne_vA_uB.symm
        ((hHasA euB).mp (ev_triA hvalid heB.2 h).2),
     fun h => hnot_mem3 hne_i_uB.symm hne_Au_uB.symm hne_vA_uB.symm
        ((hHasA euB).mp (ev_triB hvalid heB.2 h).2)⟩
  have hvA_noB : (m.edges[evA]!).triA ≠ some tB ∧ (m.edges[evA]!).triB ≠ some tB :=
    ⟨fun h => hnot_mem3 hne_i_vA.symm hne_vA_Bv hne_vA_uB
        ((hHasB evA).mp (ev_triA hvalid heA.2 h).2),
     fun h => hnot_mem3 hne_i_vA.symm hne_vA_Bv hne_vA_uB
        ((hHasB evA).mp (ev_triB hvalid heA.2 h).2)⟩
  have hT_tB : tris'[tB]! = { a := v, b := vA, c := vB, eAB := evA, eBC := ei, eCA := eBv } := by
    rw [hgetT tB htB_lt, ite_eq_left rfl]
  have hT_tA : tris'[tA]! = { a := u, b := vB, c := vA, eAB := euB, eBC := ei, eCA := eAu } := by
    rw [hgetT tA htA_lt, ite_eq_right hneAB, ite_eq_left rfl]
  have hT_other : ∀ ti, ti < m.tris.size → ti ≠ tA → ti ≠ tB → tris'[ti]! = m.tris[ti]! :=
    fun ti hti h1 h2 => by rw [hgetT ti hti, ite_eq_right h2, ite_eq_right h1]
  have hE_eAu : edges3[eAu]! = m.edges[eAu]! := by
    rw [hgetE eAu heA.1, ite_eq_right hne_Au_vA, ite_eq_right hne_Au_uB, ite_eq_right hne_i_Au.symm]
  have hE_eBv : edges3[eBv]! = m.edges[eBv]! := by
    rw [hgetE eBv heB.1, ite_eq_right hne_vA_Bv.symm, ite_eq_right hne_Bv_uB,
      ite_eq_right hne_i_Bv.symm]
  refine ⟨flip_tris_valid_core m tris' edges3 ei tA tB vA vB u v eAu evA eBv euB hvalid hei_lt
      htA_lt htB_lt hA hB horA horB hposC1 hposC2 hne_i_Au hne_i_vA hne_i_Bv hne_i_uB hne_Au_uB
      hne_vA_Bv hne_vA_uB huB_noA hvA_noB hszE hszT hT_tB hT_tA hT_other hgetE hE_eAu hE_eBv,
    fun ej hej => ?_⟩
  change EdgeValidAt m.verts tris' ej edges3[ej]!
  rw [hszE] at hej
  have hAne := tv_ne hvalid htA_lt; have hBne := tv_ne hvalid htB_lt
  have hrotA := orientTriForEdge_rotate m.tris[tA]! ei vA u v eAu evA hAne.1 hAne.2.1 hAne.2.2 horA
  have hrotB := orientTriForEdge_rotate m.tris[tB]! ei vB v u eBv euB hBne.1 hBne.2.1 hBne.2.2 horB
  by_cases c1 : ej = evA
  · rw [c1, hgetE evA heA.2, ite_eq_left rfl]
    exact replacedEdge_valid m tris' evA tA tB v vA u vB ei eAu eBv ei hvalid heA.2 htB_lt
      hszT hincA.2 hvA_noB hT_other (by rw [hT_tB]; exact Or.inl rfl)
      (by rw [hT_tA]; exact fun h => h.elim hne_vA_uB.symm (·.elim hne_i_vA hne_Au_vA))
      hrotA.2 (by rw [hT_tB]; exact orientTri_eAB _ hne_i_vA hne_vA_Bv.symm)
  · by_cases c2 : ej = euB
    · rw [c2, hgetE euB heB.2, ite_eq_right hne_vA_uB.symm, ite_eq_left rfl]
      exact replacedEdge_valid m tris' euB tB tA u vB v vA ei eBv eAu ei hvalid heB.2 htA_lt
        hszT hincB.2 huB_noA (fun ti hti h1 h2 => hT_other ti hti h2 h1)
        (by rw [hT_tA]; exact Or.inl rfl)
        (by rw [hT_tB]; exact fun h => h.elim hne_vA_uB (·.elim hne_i_uB hne_Bv_uB))
        hrotB.2 (by rw [hT_tA]; exact orientTri_eAB _ hne_i_uB hne_Au_uB)
    · by_cases c3 : ej = ei
      · rw [c3, hgetE ei hei_lt, ite_eq_right hne_i_vA, ite_eq_right hne_i_uB, ite_eq_left rfl]
        exact flip_edge_ei_valid m tris' ei tA tB vA vB u v eAu evA eBv euB hvalid hei_lt
          htA_lt htB_lt hneAB hvA.1 hvB.1 hA hB hszT hT_tB hT_tA hT_other
      · rw [hgetE ej hej, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3]
        exact flip_other_edge_valid m tris' ei tA tB vA vB u v eAu evA eBv euB ej hvalid hej hszT
          hT_tB hT_tA hT_other hincA.1 hincB.1 hHasA hHasB hrotA.1 hrotB.1
          (by rw [hT_tA]; exact orientTri_eCA _ hne_i_Au)
          (by rw [hT_tB]; exact orientTri_eCA _ hne_i_Bv) c1 c2 c3

private theorem endpoints_ne {ed : MeshEdge} {x1 y1 x2 y2 : Nat}
    (h1 : ed.hasEndpoints x1 y1) (h2 : ed.hasEndpoints x2 y2) :
    (x1 = x2 ∧ y1 = y2) ∨ (x1 = y2 ∧ y1 = x2) := by
  rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
  · exact Or.inl ⟨ha1.symm.trans ha2, hb1.symm.trans hb2⟩
  · exact Or.inr ⟨ha1.symm.trans ha2, hb1.symm.trans hb2⟩
  · exact Or.inr ⟨hb1.symm.trans hb2, ha1.symm.trans ha2⟩
  · exact Or.inl ⟨hb1.symm.trans hb2, ha1.symm.trans ha2⟩

private theorem flip_area_vol_core (m m' : TriMesh) (tA tB vA vB u v : Nat)
    (tA' tB' : MeshTri)
    (htA'_def : tA' = { a := u, b := vB, c := vA, eAB := tA'.eAB, eBC := tA'.eBC, eCA := tA'.eCA })
    (htB'_def : tB' = { a := v, b := vA, c := vB, eAB := tB'.eAB, eBC := tB'.eBC, eCA := tB'.eCA })
    (hv_eq : m'.verts = m.verts) (ht_eq : m'.tris = (m.tris.set! tA tA').set! tB tB')
    (htA_lt : tA < m.tris.size) (htB_lt : tB < m.tris.size) (hneAB : tA ≠ tB)
    (hCrA : cross2 m.verts[m.tris[tA]!.a]! m.verts[m.tris[tA]!.b]! m.verts[m.tris[tA]!.c]! =
      cross2 m.verts[vA]! m.verts[u]! m.verts[v]!)
    (hCrB : cross2 m.verts[m.tris[tB]!.a]! m.verts[m.tris[tB]!.b]! m.verts[m.tris[tB]!.c]! =
      cross2 m.verts[vB]! m.verts[v]! m.verts[u]!)
    (hLvA : absLiftVol6 m.verts[m.tris[tA]!.a]! m.verts[m.tris[tA]!.b]! m.verts[m.tris[tA]!.c]! =
      absLiftVol6 m.verts[vA]! m.verts[u]! m.verts[v]!)
    (hLvB : absLiftVol6 m.verts[m.tris[tB]!.a]! m.verts[m.tris[tB]!.b]! m.verts[m.tris[tB]!.c]! =
      absLiftVol6 m.verts[vB]! m.verts[v]! m.verts[u]!)
    (hvol_lt : absLiftVol6 m.verts[u]! m.verts[vB]! m.verts[vA]! +
        absLiftVol6 m.verts[v]! m.verts[vA]! m.verts[vB]! <
      absLiftVol6 m.verts[vA]! m.verts[u]! m.verts[v]! +
        absLiftVol6 m.verts[vB]! m.verts[v]! m.verts[u]!) :
    meshArea2 m' = meshArea2 m ∧ meshLiftVolNat m' + 1 ≤ meshLiftVolNat m := by
  have hs1 : (m.tris.set! tA tA').size = m.tris.size := Array.size_set! _ _ _
  have hta : tA'.a = u ∧ tA'.b = vB ∧ tA'.c = vA := by rw [htA'_def]; exact ⟨rfl, rfl, rfl⟩
  have htb : tB'.a = v ∧ tB'.b = vA ∧ tB'.c = vB := by rw [htB'_def]; exact ⟨rfl, rfl, rfl⟩
  have hsub2 : ∀ S a1 a2 b1 b2 : Int, S - a1 + b1 - a2 + b2 = S - (a1 + a2) + (b1 + b2) :=
    fun S a1 a2 b1 b2 => by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add,
        Int.add_assoc (S + -a1) b1 (-a2), Int.add_comm b1 (-a2), ← Int.add_assoc (S + -a1) (-a2) b1,
        Int.add_assoc S (-a1) (-a2), Int.add_assoc (S + (-a1 + -a2)) b1 b2]
  have harea : meshArea2 m' = meshArea2 m := by
    unfold meshArea2; rw [hv_eq, ht_eq, array_foldl_set! _ _ tB (hs1.symm ▸ htB_lt) tB',
      array_foldl_set! _ _ tA htA_lt tA', getElem!_set!_eq _ tA tB tA' htA_lt htB_lt,
      ite_eq_right hneAB, hCrA, hCrB, hta.1, hta.2.1, hta.2.2, htb.1, htb.2.1, htb.2.2, hsub2,
      ← flip_preserves_area m.verts[vA]! m.verts[u]! m.verts[v]! m.verts[vB]!, Int.sub_add_cancel]
  have hvol_nn : 0 ≤ meshLiftVol m' := array_foldl_nonneg _ _ (fun _ _ => absLiftVol6_nonneg _ _ _)
  have hvol_lt_m : meshLiftVol m' < meshLiftVol m := by
    unfold meshLiftVol; rw [hv_eq, ht_eq, array_foldl_set! _ _ tB (hs1.symm ▸ htB_lt) tB',
      array_foldl_set! _ _ tA htA_lt tA', getElem!_set!_eq _ tA tB tA' htA_lt htB_lt,
      ite_eq_right hneAB, hLvA, hLvB, hta.1, hta.2.1, hta.2.2, htb.1, htb.2.1, htb.2.2, hsub2]
    have hlt' := Int.add_lt_add_left hvol_lt (meshLiftVol m -
      (absLiftVol6 m.verts[vA]! m.verts[u]! m.verts[v]! +
       absLiftVol6 m.verts[vB]! m.verts[v]! m.verts[u]!))
    rwa [Int.sub_add_cancel] at hlt'
  refine ⟨harea, Int.ofNat_lt.mp ?_⟩
  unfold meshLiftVolNat
  rwa [Int.toNat_of_nonneg hvol_nn,
    Int.toNat_of_nonneg (Int.le_trans hvol_nn (Int.le_of_lt hvol_lt_m))]

private theorem edgeShouldFlip_congr {m m' : TriMesh} {ej : Nat}
    (hv_eq : m'.verts = m.verts) (hszE : m'.edges.size = m.edges.size)
    (hszT : m'.tris.size = m.tris.size) (hej_eq : m'.edges[ej]! = m.edges[ej]!)
    (htris : ∀ t, ((m.edges[ej]!).triA = some t ∨ (m.edges[ej]!).triB = some t) →
      t < m.tris.size → m'.tris[t]! = m.tris[t]!) :
    edgeShouldFlip m' ej = edgeShouldFlip m ej := by
  unfold edgeShouldFlip; dsimp only; rw [hv_eq, hszE, hszT, hej_eq]
  by_cases hoob : ej ≥ m.edges.size
  · rw [ite_eq_left hoob, ite_eq_left hoob]
  · rw [ite_eq_right hoob, ite_eq_right hoob]
    by_cases hk : (m.edges[ej]!.kind != EdgeKind.loose) = true
    · rw [ite_eq_left hk, ite_eq_left hk]
    · rw [ite_eq_right hk, ite_eq_right hk]
      cases h1 : (m.edges[ej]!).triA with
      | none => rfl
      | some t1 =>
        cases h2 : (m.edges[ej]!).triB with
        | none => rfl
        | some t2 =>
          dsimp only
          by_cases hbad : ((t1 == t2) || decide (t1 ≥ m.tris.size) ||
              decide (t2 ≥ m.tris.size)) = true
          · rw [ite_eq_left hbad, ite_eq_left hbad]
          · rw [ite_eq_right hbad, ite_eq_right hbad]
            have ht1 : t1 < m.tris.size := Nat.not_le.mp fun h =>
              hbad (by rw [decide_eq_true h, Bool.or_true, Bool.true_or])
            have ht2 : t2 < m.tris.size := Nat.not_le.mp fun h =>
              hbad (by rw [decide_eq_true h, Bool.or_true])
            rw [htris t1 (Or.inl h1) ht1, htris t2 (Or.inr h2) ht2]

private theorem flip_worklist_core (m m' : TriMesh) (ei tA tB vA vB u v eAu evA eBv euB : Nat)
    (tA' tB' : MeshTri) (e' : MeshEdge) (rest st4 : List Nat)
    (hv_eq : m'.verts = m.verts)
    (hszE : m'.edges.size = m.edges.size) (hszT : m'.tris.size = m.tris.size)
    (hvalid : m.valid) (hei_lt : ei < m.edges.size) (htA_lt : tA < m.tris.size)
    (htB_lt : tB < m.tris.size) (hneAB : tA ≠ tB)
    (hvA_lt : vA < m.verts.size) (hvB_lt : vB < m.verts.size)
    (hu_lt : u < m.verts.size) (hv_lt : v < m.verts.size)
    (hne_i_vA : ei ≠ evA) (hne_i_uB : ei ≠ euB)
    (he'_def : e' = { vL := vA, vR := vB, kind := .loose, triA := some tA, triB := some tB })
    (horA'_i : orientTriForEdge tA' ei = some (u, vB, vA, euB, eAu))
    (horB'_i : orientTriForEdge tB' ei = some (v, vA, vB, evA, eBv))
    (hno2 : shouldFlipEdge m.verts[u]! m.verts[vB]! m.verts[vA]! m.verts[v]! = false)
    (hHasA : ∀ ek, (m.tris[tA]!).hasEdge ek ↔ ek = ei ∨ ek = eAu ∨ ek = evA)
    (hHasB : ∀ ek, (m.tris[tB]!).hasEdge ek ↔ ek = ei ∨ ek = eBv ∨ ek = euB)
    (hgetT : ∀ ti, ti < m.tris.size →
      m'.tris[ti]! = if ti = tB then tB' else if ti = tA then tA' else m.tris[ti]!)
    (hgetE : ∀ ej, ej < m.edges.size →
      m'.edges[ej]! = if ej = evA then (m.edges[evA]!).replaceTri tA tB
        else if ej = euB then (m.edges[euB]!).replaceTri tB tA
        else if ej = ei then e' else m.edges[ej]!)
    (hwork : ∀ ej, ej < m.edges.size → m.edges[ej]!.kind = .loose →
      edgeShouldFlip m ej = true → ej ∈ ei :: rest)
    (hst4 : st4 = pushIfLoose m'.edges eBv (pushIfLoose m'.edges evA
      (pushIfLoose m'.edges euB (pushIfLoose m'.edges eAu rest)))) :
    st4.length ≤ rest.length + 4 ∧
    (∀ ej, ej < m'.edges.size → m'.edges[ej]!.kind = .loose →
      edgeShouldFlip m' ej = true → ej ∈ st4) := by
  have hp1 := pushIfLoose_spec m'.edges eAu rest
  have hp2 := pushIfLoose_spec m'.edges euB (pushIfLoose m'.edges eAu rest)
  have hp3 :=
    pushIfLoose_spec m'.edges evA (pushIfLoose m'.edges euB (pushIfLoose m'.edges eAu rest))
  have hp4 := pushIfLoose_spec m'.edges eBv (pushIfLoose m'.edges evA
    (pushIfLoose m'.edges euB (pushIfLoose m'.edges eAu rest)))
  refine ⟨by rw [hst4]; exact Nat.le_trans hp4.1 (Nat.le_trans (Nat.add_le_add_right hp3.1 1)
      (Nat.le_trans (Nat.add_le_add_right hp2.1 2) (Nat.add_le_add_right hp1.1 3))), ?_⟩
  intro ej hej hlk hfl'; rw [hst4]
  have hej0 : ej < m.edges.size := hszE ▸ hej
  by_cases cAu : ej = eAu
  · rw [cAu] at hej hlk ⊢; exact hp4.2.1 _ (hp3.2.1 _ (hp2.2.1 _ (hp1.2.2 hej hlk)))
  · by_cases cuB : ej = euB
    · rw [cuB] at hej hlk ⊢; exact hp4.2.1 _ (hp3.2.1 _ (hp2.2.2 hej hlk))
    · by_cases cvA : ej = evA
      · rw [cvA] at hej hlk ⊢; exact hp4.2.1 _ (hp3.2.2 hej hlk)
      · by_cases cBv : ej = eBv
        · rw [cBv] at hej hlk ⊢; exact hp4.2.2 hej hlk
        · by_cases ci : ej = ei
          · exfalso; rw [ci] at hfl'
            have he'_eq : m'.edges[ei]! = e' := by
              rw [hgetE ei hei_lt, ite_eq_right hne_i_vA, ite_eq_right hne_i_uB, ite_eq_left rfl]
            have htA'_eq : m'.tris[tA]! = tA' := by
              rw [hgetT tA htA_lt, ite_eq_right hneAB, ite_eq_left rfl]
            have htB'_eq : m'.tris[tB]! = tB' := by rw [hgetT tB htB_lt, ite_eq_left rfl]
            have hev := (edge_and_step_eval m' ei tA tB u v vB vA euB eAu evA eBv
              (hszE.symm ▸ hei_lt) (by rw [he'_eq, he'_def]) (by rw [he'_eq, he'_def])
              (by rw [he'_eq, he'_def]) (hszT.symm ▸ htA_lt) (hszT.symm ▸ htB_lt) hneAB
              (by rw [htA'_eq]; exact horA'_i) (by rw [htB'_eq]; exact horB'_i)
              (hv_eq.symm ▸ hu_lt) (hv_eq.symm ▸ hv_lt)
              (hv_eq.symm ▸ hvB_lt) (hv_eq.symm ▸ hvA_lt)).1
            rw [hev, hv_eq, hno2] at hfl'; exact Bool.false_ne_true hfl'
          · have hej_eq : m'.edges[ej]! = m.edges[ej]! := by
              rw [hgetE ej hej0, ite_eq_right cvA, ite_eq_right cuB, ite_eq_right ci]
            have hnot_mem3 : ∀ {x a b c : Nat}, x ≠ a → x ≠ b → x ≠ c →
                ¬(x = a ∨ x = b ∨ x = c) := fun h1 h2 h3 h => h.elim h1 (·.elim h2 h3)
            have hfl_old : edgeShouldFlip m ej = true := by
              rw [← edgeShouldFlip_congr hv_eq hszE hszT hej_eq fun t ht hlt => by
                have hh := ht.elim (fun h => (ev_triA hvalid hej0 h).2)
                  (fun h => (ev_triB hvalid hej0 h).2)
                have hneA : t ≠ tA := fun e => hnot_mem3 ci cAu cvA ((hHasA ej).mp (e ▸ hh))
                have hneB : t ≠ tB := fun e => hnot_mem3 ci cBv cuB ((hHasB ej).mp (e ▸ hh))
                rw [hgetT t hlt, ite_eq_right hneB, ite_eq_right hneA]]
              exact hfl'
            exact hp4.2.1 _ (hp3.2.1 _ (hp2.2.1 _ (hp1.2.1 _
              ((List.mem_cons.mp (hwork ej hej0 (hej_eq ▸ hlk) hfl_old)).resolve_left ci))))

private theorem flip_edges_distinct (m : TriMesh) (ei vA vB u v eAu evA eBv euB : Nat)
    (hepA : (m.edges[ei]!).hasEndpoints u v ∧ (m.edges[eAu]!).hasEndpoints vA u ∧
      (m.edges[evA]!).hasEndpoints v vA)
    (hepB : (m.edges[ei]!).hasEndpoints v u ∧ (m.edges[eBv]!).hasEndpoints vB v ∧
      (m.edges[euB]!).hasEndpoints u vB)
    (hposA : cross2 m.verts[vA]! m.verts[u]! m.verts[v]! > 0)
    (hposB : cross2 m.verts[vB]! m.verts[v]! m.verts[u]! > 0)
    (hposC1 : cross2 m.verts[u]! m.verts[vB]! m.verts[vA]! > 0) :
    ei ≠ eAu ∧ ei ≠ evA ∧ ei ≠ eBv ∧ ei ≠ euB ∧
    eAu ≠ evA ∧ eAu ≠ euB ∧ evA ≠ eBv ∧ evA ≠ euB ∧ eBv ≠ euB := by
  have hne_Au : vA ≠ u := fun h => by rw [h, cross2_eq_zero_l] at hposA; exact Int.lt_irrefl 0 hposA
  have hne_Av : vA ≠ v := fun h => by
    rw [h, cross2_eq_zero_mid] at hposA; exact Int.lt_irrefl 0 hposA
  have hne_uv : u ≠ v := fun h => by rw [h, cross2_eq_zero_r] at hposA; exact Int.lt_irrefl 0 hposA
  have hne_Bv : vB ≠ v := fun h => by rw [h, cross2_eq_zero_l] at hposB; exact Int.lt_irrefl 0 hposB
  have hne_Bu : vB ≠ u := fun h => by
    rw [h, cross2_eq_zero_mid] at hposB; exact Int.lt_irrefl 0 hposB
  have hne_AB : vA ≠ vB := fun h => by
    rw [h, cross2_eq_zero_r] at hposC1; exact Int.lt_irrefl 0 hposC1
  have hed_ne : ∀ (e1 e2 x1 y1 x2 y2 : Nat), (m.edges[e1]!).hasEndpoints x1 y1 →
      (m.edges[e2]!).hasEndpoints x2 y2 →
      ¬((x1 = x2 ∧ y1 = y2) ∨ (x1 = y2 ∧ y1 = x2)) → e1 ≠ e2 :=
    fun _ _ _ _ _ _ h1 h2 hneq heq => hneq (endpoints_ne (heq ▸ h1) h2)
  exact ⟨hed_ne _ _ _ _ _ _ hepA.1 hepA.2.1
      (·.elim (fun p => hne_Au p.1.symm) (fun p => hne_Av p.2.symm)),
    hed_ne _ _ _ _ _ _ hepA.1 hepA.2.2 (·.elim (fun p => hne_uv p.1) (fun p => hne_Au p.1.symm)),
    hed_ne _ _ _ _ _ _ hepA.1 hepB.2.1 (·.elim (fun p => hne_Bu p.1.symm) (fun p => hne_uv p.1)),
    hed_ne _ _ _ _ _ _ hepA.1 hepB.2.2
      (·.elim (fun p => hne_Bv p.2.symm) (fun p => hne_Bu p.1.symm)),
    hed_ne _ _ _ _ _ _ hepA.2.1 hepA.2.2 (·.elim (fun p => hne_Av p.1) (fun p => hne_uv p.2)),
    hed_ne _ _ _ _ _ _ hepA.2.1 hepB.2.2 (·.elim (fun p => hne_Au p.1) (fun p => hne_AB p.1)),
    hed_ne _ _ _ _ _ _ hepA.2.2 hepB.2.1 (·.elim (fun p => hne_Bv p.1.symm) (fun p => hne_AB p.2)),
    hed_ne _ _ _ _ _ _ hepA.2.2 hepB.2.2
      (·.elim (fun p => hne_uv p.1.symm) (fun p => hne_Bv p.1.symm)),
    hed_ne _ _ _ _ _ _ hepB.2.1 hepB.2.2 (·.elim (fun p => hne_Bu p.1) (fun p => hne_uv p.2.symm))⟩

private theorem flip_pot_lt {v1 v2 l1 l2 : Nat} (hv : v1 + 1 ≤ v2) (hl : l1 ≤ l2 + 4) :
    4 * v1 + l1 < 4 * v2 + (l2 + 1) := by
  have hm1 : 4 * v1 + 4 ≤ 4 * v2 := by
    have h := Nat.mul_le_mul_left 4 hv; rwa [Nat.mul_add, Nat.mul_one] at h
  have h1 := Nat.add_le_add_left hl (4 * v1); rw [Nat.add_comm l2 4, ← Nat.add_assoc] at h1
  exact Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.add_le_add_right hm1 l2)) (Nat.lt_succ_self _)

private theorem forceLegalStep_flip_case (m : TriMesh) (ei tA tB vA vB u v eAu evA eBv euB : Nat)
    (rest : List Nat) (hvalid : m.valid)
    (hwork : ∀ ej, ej < m.edges.size → m.edges[ej]!.kind = .loose →
      edgeShouldFlip m ej = true → ej ∈ ei :: rest)
    (hei_lt : ei < m.edges.size) (hA : (m.edges[ei]!).triA = some tA)
    (hB : (m.edges[ei]!).triB = some tB) (htA_lt : tA < m.tris.size) (htB_lt : tB < m.tris.size)
    (hneAB : tA ≠ tB) (horA : orientTriForEdge m.tris[tA]! ei = some (vA, u, v, eAu, evA))
    (horB : orientTriForEdge m.tris[tB]! ei = some (vB, v, u, eBv, euB))
    (hfl : shouldFlipEdge m.verts[vA]! m.verts[u]! m.verts[v]! m.verts[vB]! = true) :
    let tA' : MeshTri := { a := u, b := vB, c := vA, eAB := euB, eBC := ei, eCA := eAu }
    let tB' : MeshTri := { a := v, b := vA, c := vB, eAB := evA, eBC := ei, eCA := eBv }
    let tris' := (m.tris.set! tA tA').set! tB tB'
    let e' : MeshEdge := { vL := vA, vR := vB, kind := .loose, triA := some tA, triB := some tB }
    let edges3 :=
      ((m.edges.set! ei e').modify euB (·.replaceTri tB tA)).modify evA (·.replaceTri tA tB)
    let st4 := pushIfLoose edges3 eBv (pushIfLoose edges3 evA
      (pushIfLoose edges3 euB (pushIfLoose edges3 eAu rest)))
    StepPost m ei rest ({ verts := m.verts, edges := edges3, tris := tris' }, st4) := by
  intro tA' tB' tris' e' edges3 st4
  let m' : TriMesh := { verts := m.verts, edges := edges3, tris := tris' }
  have hvA := orientTri_verts hvalid htA_lt horA; have hvB := orientTri_verts hvalid htB_lt horB
  have heA := orientTri_edges hvalid htA_lt horA; have heB := orientTri_edges hvalid htB_lt horB
  have havA := orientTri_area_vol horA; have havB := orientTri_area_vol horB
  have hposA : cross2 m.verts[vA]! m.verts[u]! m.verts[v]! > 0 := havA.1 ▸ tv_pos hvalid htA_lt
  have hsp := shouldFlipEdge_pos_props hposA hfl
  have hd := flip_edges_distinct m ei vA vB u v eAu evA eBv euB
    (orientTri_endpoints hvalid htA_lt horA) (orientTri_endpoints hvalid htB_lt horB)
    hposA hsp.1 hsp.2.1
  have hszE : edges3.size = m.edges.size :=
    (Array.size_modify).trans ((Array.size_modify).trans (Array.size_set! _ _ _))
  have hszT : tris'.size = m.tris.size := (Array.size_set! _ _ _).trans (Array.size_set! _ _ _)
  have hgetT := getElem!_tris2 m.tris tA tB tA' tB' htA_lt htB_lt
  have hgetE := getElem!_edges3 m.edges ei euB evA tA tB e' hei_lt heB.2 heA.2
    hd.2.1 hd.2.2.2.1 hd.2.2.2.2.2.2.2.1
  have hvalid' : m'.valid :=
    flip_mesh_valid_core m tris' edges3 ei tA tB vA vB u v eAu evA eBv euB
      hvalid hei_lt htA_lt htB_lt hneAB hA hB horA horB hsp.2.1 hsp.2.2.1
      hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2.1 hd.2.2.2.2.2.2.1
      hd.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2 hszE hszT hgetT hgetE
  have hav := flip_area_vol_core m m' tA tB vA vB u v tA' tB' rfl rfl rfl rfl
    htA_lt htB_lt hneAB havA.1 havB.1 havA.2 havB.2 hsp.2.2.2.2.1
  have hwl := flip_worklist_core m m' ei tA tB vA vB u v eAu evA eBv euB tA' tB' e'
    rest st4 rfl hszE hszT hvalid hei_lt htA_lt htB_lt hneAB hvA.1 hvB.1 hvA.2.1 hvA.2.2
    hd.2.1 hd.2.2.2.1 rfl (orientTri_eBC tA') (orientTri_eBC tB') hsp.2.2.2.2.2
    (orientTri_hasEdge horA) (orientTri_hasEdge horB) hgetT hgetE hwork rfl
  exact ⟨hvalid', rfl, hszE, hszT, hav.1, Nat.le_trans (Nat.le_succ _) hav.2,
    by rw [List.length_cons]; exact flip_pot_lt hav.2 hwl.1, hwl.2⟩

private theorem forceLegalStep_spec (m : TriMesh) (ei : Nat) (rest : List Nat)
    (hvalid : m.valid)
    (hwork : ∀ ej, ej < m.edges.size → m.edges[ej]!.kind = .loose →
      edgeShouldFlip m ej = true → ej ∈ ei :: rest) :
    StepPost m ei rest (forceLegalStep m ei rest) := by
  have hnoop : edgeShouldFlip m ei = false → forceLegalStep m ei rest = (m, rest) →
      StepPost m ei rest (forceLegalStep m ei rest) := fun hno heq => by
    rw [heq]; refine ⟨hvalid, rfl, rfl, rfl, rfl, Nat.le_refl _,
      by rw [List.length_cons]; exact Nat.lt_succ_self _, fun ej hej hlk hfl => ?_⟩
    exact (List.mem_cons.mp (hwork ej hej hlk hfl)).resolve_left
      (fun h => Bool.false_ne_true (hno.symm.trans (h ▸ hfl)))
  by_cases hei : ei ≥ m.edges.size
  · exact hnoop (by unfold edgeShouldFlip; rw [ite_eq_left hei])
      (by unfold forceLegalStep; rw [ite_eq_left hei])
  · have hei_lt : ei < m.edges.size := Nat.not_le.mp hei
    by_cases hkind : m.edges[ei]!.kind ≠ .loose
    · have hb : (m.edges[ei]!.kind != .loose) = true := bne_iff_ne.mpr hkind
      exact hnoop (by unfold edgeShouldFlip; dsimp only; rw [ite_eq_right hei, ite_eq_left hb])
        (by unfold forceLegalStep; dsimp only; rw [ite_eq_right hei, ite_eq_left hb])
    · have hkindL : m.edges[ei]!.kind = .loose := Classical.byContradiction hkind
      have hb : (m.edges[ei]!.kind != .loose) = false := by rw [hkindL]; rfl
      cases hA : (m.edges[ei]!).triA with
      | none =>
        exact hnoop
          (by unfold edgeShouldFlip; dsimp only
              rw [ite_eq_right hei, hb, ite_eq_right (d_false rfl), hA])
          (by unfold forceLegalStep; dsimp only
              rw [ite_eq_right hei, hb, ite_eq_right (d_false rfl), hA])
      | some tA =>
        cases hB : (m.edges[ei]!).triB with
        | none =>
          exact hnoop
            (by unfold edgeShouldFlip; dsimp only
                rw [ite_eq_right hei, hb, ite_eq_right (d_false rfl), hA, hB])
            (by unfold forceLegalStep; dsimp only
                rw [ite_eq_right hei, hb, ite_eq_right (d_false rfl), hA, hB])
        | some tB =>
          have htA_lt := (ev_triA hvalid hei_lt hA).1; have htB_lt := (ev_triB hvalid hei_lt hB).1
          have hBo := ev_both hvalid hei_lt hA hB
          rcases hBo.2 with ⟨vA, vB, u, v, eAu, evA, eBv, euB, horA, horB⟩
          have hvA := orientTri_verts hvalid htA_lt horA
          have hvB := orientTri_verts hvalid htB_lt horB
          have hev := edge_and_step_eval m ei tA tB vA vB u v eAu evA eBv euB
            hei_lt hkindL hA hB htA_lt htB_lt hBo.1 horA horB hvA.1 hvB.1 hvA.2.1 hvA.2.2
          by_cases hfl : shouldFlipEdge m.verts[vA]! m.verts[u]! m.verts[v]! m.verts[vB]! = true
          · rw [hev.2 rest, ite_eq_left hfl]
            exact forceLegalStep_flip_case m ei tA tB vA vB u v eAu evA eBv euB rest
              hvalid hwork hei_lt hA hB htA_lt htB_lt hBo.1 horA horB hfl
          · exact hnoop (hev.1.trans (Bool.eq_false_iff.mpr hfl))
              (by rw [hev.2 rest, ite_eq_right hfl])

private theorem forceLegalLoopFuel_spec (fuel : Nat) (m : TriMesh) (stack : List Nat)
    (hvalid : m.valid) (hfuel : 4 * meshLiftVolNat m + stack.length ≤ fuel)
    (hwork : ∀ ej, ej < m.edges.size → m.edges[ej]!.kind = .loose →
      edgeShouldFlip m ej = true → ej ∈ stack) :
    let (m', st') := forceLegalLoopFuel fuel m stack
    st' = [] ∧ m'.valid ∧ m'.verts = m.verts ∧ m'.tris.size = m.tris.size ∧
    meshArea2 m' = meshArea2 m ∧ meshLiftVolNat m' ≤ meshLiftVolNat m ∧
    locallyDelaunayMesh m' := by
  induction fuel generalizing m stack with
  | zero =>
    have hnil := List.eq_nil_of_length_eq_zero
      (Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _) hfuel))
    subst hnil; unfold forceLegalLoopFuel
    refine ⟨rfl, hvalid, rfl, rfl, rfl, Nat.le_refl _, fun ej hej hlk => ?_⟩
    rw [Bool.eq_false_iff]; intro hfl; cases hwork ej hej hlk hfl
  | succ f ih =>
    unfold forceLegalLoopFuel
    cases stack with
    | nil =>
      refine ⟨rfl, hvalid, rfl, rfl, rfl, Nat.le_refl _, fun ej hej hlk => ?_⟩
      rw [Bool.eq_false_iff]; intro hfl; cases hwork ej hej hlk hfl
    | cons ei rest =>
      dsimp only
      have hstep := forceLegalStep_spec m ei rest hvalid hwork
      rcases hstep_eq : forceLegalStep m ei rest with ⟨m1, st1⟩
      rw [hstep_eq] at hstep
      have hrec := ih m1 st1 hstep.1
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hstep.2.2.2.2.2.2.1 hfuel)) hstep.2.2.2.2.2.2.2
      rcases hres_eq : forceLegalLoopFuel f m1 st1 with ⟨m', st'⟩
      rw [hres_eq] at hrec; dsimp only at hrec ⊢
      exact ⟨hrec.1, hrec.2.1, hrec.2.2.1.trans hstep.2.1,
        hrec.2.2.2.1.trans hstep.2.2.2.1, hrec.2.2.2.2.1.trans hstep.2.2.2.2.1,
        Nat.le_trans hrec.2.2.2.2.2.1 hstep.2.2.2.2.2.1, hrec.2.2.2.2.2.2⟩

/--
  **TRACK A THEOREM 5 (`forceLegalLoop_terminates_and_locally_delaunay`)**:
  Global termination and Constrained Delaunay legality of the full worklist `forceLegalLoop`
  (starting from `allLooseEdges m` with Edelsbrunner–Shah bound `4 * meshLiftVolNat m + |stack|`):
  the worklist empties cleanly (`st' = []`), preserving mesh validity, vertex array, triangle count,
  strictly positive triangle orientation (`cross2 > 0`), and exact total signed doubled area
  `meshArea2`, while strictly decreasing or preserving `meshLiftVolNat` and reaching global
  `locallyDelaunayMesh m'` on ALL loose edges!
-/
theorem forceLegalLoop_terminates_and_locally_delaunay (m : TriMesh) (hvalid : m.valid) :
    let (m', st') := forceLegalLoop m (allLooseEdges m)
    st' = [] ∧ m'.valid ∧ m'.tris.size = m.tris.size ∧
    meshArea2 m' = meshArea2 m ∧ meshLiftVolNat m' ≤ meshLiftVolNat m ∧
    (∀ ti, ti < m'.tris.size →
      cross2 m'.verts[m'.tris[ti]!.a]! m'.verts[m'.tris[ti]!.b]! m'.verts[m'.tris[ti]!.c]! > 0) ∧
    locallyDelaunayMesh m' := by
  unfold forceLegalLoop
  have hwork : ∀ ej, ej < m.edges.size → m.edges[ej]!.kind = .loose →
      edgeShouldFlip m ej = true → ej ∈ allLooseEdges m := fun ej hej hlk _ => by
    unfold allLooseEdges; rw [List.mem_filter]; exact ⟨List.mem_range.mpr hej, by rw [hlk]; rfl⟩
  have h := forceLegalLoopFuel_spec (4 * meshLiftVolNat m + (allLooseEdges m).length) m
    (allLooseEdges m) hvalid (Nat.le_refl _) hwork
  rcases hres : forceLegalLoopFuel (4 * meshLiftVolNat m +
    (allLooseEdges m).length) m (allLooseEdges m) with ⟨m', st'⟩
  rw [hres] at h; dsimp only at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    fun ti hti => tv_pos h.2.1 hti, h.2.2.2.2.2.2⟩

end

end LeanQbe.T.Examples.Clipper2.Proofs
