/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith
public import LeanQbe.T.Examples.Clipper2.Ref.Triangulation
public import LeanQbe.T.Examples.Clipper2.Ref.TriangulationE2E
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit
import LeanQbe.T.Examples.Clipper2.Proofs.CoreMath
import LeanQbe.T.Examples.Clipper2.Proofs.CoreArithMath
import LeanQbe.T.Examples.Clipper2.Proofs.CoreArithMathBig
import LeanQbe.T.Examples.Clipper2.Proofs.TriangulationMeshMath
import LeanQbe.T.Examples.Clipper2.Proofs.TriangulationMeshMathFlip

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.TriangulationE2EMath: End-to-end machine-checked proofs
  discharging `hst0` completely via computable ear-clipping mesh construction -> `forceLegalLoop`,
  plus multi-path 192-bit `Triangulate(Paths64)` orientation normalization.
  Pure Lean 4 (`Init` only), `0` `omega`, `0` `grind`, `0` `sorry`, `0` `native_decide`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Compact `List`, `Array`, and `shoelace2` Rotation / Erasure Helpers -/

private theorem e2e_lt_of_lt_succ_ne {ti n : Nat} (h : ti < n + 1) (hne : ti ≠ n) : ti < n :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hne

private theorem e2e_list_ge3_decomp {α : Type} (l : List α) (h3 : 3 ≤ l.length) :
    (∃ a b c, l = [a, b, c]) ∨ (∃ a b c d tl, l = a :: b :: c :: d :: tl) := by
  cases l with
  | nil => exact absurd h3 (d_false rfl)
  | cons a r1 => cases r1 with
    | nil => exact absurd h3 (d_false rfl)
    | cons b r2 => cases r2 with
      | nil => exact absurd h3 (d_false rfl)
      | cons c r3 => cases r3 with
        | nil => exact Or.inl ⟨a, b, c, rfl⟩
        | cons d tl => exact Or.inr ⟨a, b, c, d, tl, rfl⟩

private theorem e2e_list_ge4_decomp {α : Type} (l : List α) (h4 : 4 ≤ l.length) :
    ∃ a b c d tl, l = a :: b :: c :: d :: tl :=
  (e2e_list_ge3_decomp l (Nat.le_trans (d_true rfl) h4)).elim
    (fun ⟨_, _, _, heq⟩ => absurd (heq ▸ h4) (d_false rfl)) id

private theorem e2e_getElem!_push_lt {α : Type} [Inhabited α] (a : Array α) (x : α) (k : Nat)
    (hk : k < a.size) : (a.push x)[k]! = a[k]! := by
  rw [getElem!_pos _ k (by rw [Array.size_push]; exact Nat.lt_trans hk (Nat.lt_succ_self _)),
    Array.getElem_push_lt hk, ← getElem!_pos a k hk]

private theorem e2e_getElem!_push_eq {α : Type} [Inhabited α] (a : Array α) (x : α) :
    (a.push x)[a.size]! = x := by
  rw [getElem!_pos _ a.size (by rw [Array.size_push]; exact Nat.lt_succ_self _),
    Array.getElem_push_eq]

private theorem e2e_getElem!_modify_eq {α : Type} [Inhabited α] (a : Array α) (i j : Nat)
    (f : α → α) (hj : j < a.size) :
    (a.modify i f)[j]! = if i = j then f a[j]! else a[j]! := by
  rw [getElem!_pos _ j (by rw [Array.size_modify]; exact hj), Array.getElem_modify]
  by_cases h : i = j
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, ← getElem!_pos a i hj]
  · rw [ite_eq_right h, ite_eq_right h, ← getElem!_pos a j hj]

private theorem e2e_array_foldl_push {α : Type} (a : Array α) (x : α) (f : α → Int) :
    (a.push x).foldl (fun acc t => acc + f t) 0 = a.foldl (fun acc t => acc + f t) 0 + f x := by
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append]; rfl

private theorem e2e_list_getElem!_toArray {α : Type} [Inhabited α] (l : List α) (k : Nat)
    (hk : k < l.length) : l.toArray[k]! = l[k]! := by
  rw [getElem!_pos l.toArray k (by rw [List.size_toArray]; exact hk),
    getElem!_pos l k hk, List.getElem_toArray]

private theorem e2e_range_map_toArray {α : Type} [Inhabited α] (a : Array α) :
    ((List.range a.size).map (fun i => a[i]!)).toArray = a := by
  apply Array.ext
  · rw [List.size_toArray, List.length_map, List.length_range]
  · intro i _ hi2
    rw [List.getElem_toArray, List.getElem_map, List.getElem_range, getElem!_pos a i hi2]

private theorem e2e_removeIdx_eq_take_drop {α : Type} (l : List α) (idx : Nat) :
    removeIdx l idx = l.take idx ++ l.drop (idx + 1) := by
  unfold removeIdx; induction l generalizing idx with
  | nil => cases idx <;> rfl
  | cons x xs ih =>
    cases idx with
    | zero => rfl
    | succ k =>
      change x :: listEraseIdx xs k = _
      rw [List.take_succ_cons, List.drop_succ_cons, List.cons_append, ih k]

private theorem e2e_removeIdx_toArray_eq_eraseAt (l : List Point64) (idx : Nat) :
    (removeIdx l idx).toArray = eraseAtPath l.toArray idx := by
  apply Array.toList_inj.mp
  rw [List.toList_toArray, e2e_removeIdx_eq_take_drop]; unfold eraseAtPath
  rw [Array.toList_append, Array.toList_extract, Array.toList_extract, List.toList_toArray,
    List.size_toArray, List.extract_eq_take_drop, List.extract_eq_take_drop, List.drop_zero,
    Nat.sub_zero, List.take_of_length_le (l := l.drop (idx + 1))
      (by rw [List.length_drop]; exact Nat.le_refl _)]

private theorem e2e_foldl_add_congr {α : Type} (l : List α) (f g : α → Int) (init : Int)
    (h : ∀ x ∈ l, f x = g x) :
    l.foldl (fun acc x => acc + f x) init = l.foldl (fun acc x => acc + g x) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a tl ih =>
    rw [List.foldl_cons, List.foldl_cons, h a List.mem_cons_self]
    exact ih _ fun x hx => h x (List.mem_cons_of_mem a hx)

private theorem e2e_shoelace2List_fold (l : List Point64) (h3 : 3 ≤ l.length) :
    shoelace2List l = (List.range l.length).foldl (fun acc i =>
      acc + tmesh_edgeShoe l[(i + l.length - 1) % l.length]! l[i]!) 0 := by
  unfold shoelace2List shoelace2
  rw [List.size_toArray, ite_eq_right (Nat.not_lt.mpr h3)]
  have hpos : 0 < l.length := Nat.lt_of_lt_of_le (d_true rfl) h3
  exact e2e_foldl_add_congr (List.range l.length) _ _ 0 fun i hi => by
    have hilt := List.mem_range.mp hi
    rw [e2e_list_getElem!_toArray l _ (Nat.mod_lt _ hpos), e2e_list_getElem!_toArray l i hilt]; rfl

private theorem e2e_shoelace2List_rot1 (x : Point64) (xs : List Point64) (h2 : 2 ≤ xs.length) :
    shoelace2List (xs ++ [x]) = shoelace2List (x :: xs) := by
  let n := xs.length + 1
  have hn3 : 3 ≤ n := Nat.succ_le_succ h2
  have hl1 : (x :: xs).length = n := rfl
  have hl2 : (xs ++ [x]).length = n := by rw [List.length_append, List.length_singleton]
  rw [e2e_shoelace2List_fold (xs ++ [x]) (hl2.symm ▸ hn3),
    e2e_shoelace2List_fold (x :: xs) (hl1.symm ▸ hn3), hl1, hl2]
  have hlt : ∀ k, k < xs.length → (xs ++ [x])[k]! = (x :: xs)[k + 1]! := fun k hk => by
    rw [getElem!_pos (xs ++ [x]) k (hl2.symm ▸ Nat.lt_trans hk (Nat.lt_succ_self _)),
      List.getElem_append_left hk, getElem!_pos (x :: xs) (k + 1) (Nat.succ_lt_succ hk),
      List.getElem_cons_succ]
  have hlastE : (xs ++ [x])[xs.length]! = x := by
    rw [getElem!_pos (xs ++ [x]) xs.length (hl2.symm ▸ Nat.lt_succ_self _),
      List.getElem_append_right (Nat.le_refl _)]; exact List.getElem_singleton _
  let f1 : Nat → Int := fun i => tmesh_edgeShoe (x :: xs)[(i + n - 1) % n]! (x :: xs)[i]!
  let f2 : Nat → Int := fun i => tmesh_edgeShoe (xs ++ [x])[(i + n - 1) % n]! (xs ++ [x])[i]!
  have hsh : ∀ k, k < xs.length → f2 k = f1 (k + 1) := fun k hk => by
    dsimp only [f2, f1]
    have hm1 : (k + 1 + n - 1) % n = k := by
      rw [Nat.add_right_comm k 1 n, Nat.add_sub_cancel, Nat.add_mod_right,
        Nat.mod_eq_of_lt (Nat.lt_trans hk (Nat.lt_succ_self _))]
    rw [hm1, hlt k hk]
    cases k with
    | zero =>
      rw [Nat.zero_add, show n - 1 = xs.length from Nat.add_sub_cancel xs.length 1,
        Nat.mod_eq_of_lt (Nat.lt_succ_self _), hlastE]; rfl
    | succ j =>
      have hj := Nat.lt_trans (Nat.lt_succ_self j) hk
      rw [show j + 1 + n - 1 = j + n by rw [Nat.add_right_comm j 1 n, Nat.add_sub_cancel],
        Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_trans hj (Nat.lt_succ_self _)), hlt j hj]
  have hfin : f2 xs.length = f1 0 := by
    dsimp only [f2, f1]
    have hpos : 0 < xs.length := Nat.lt_of_lt_of_le (d_true rfl) h2
    have hmlt := Nat.sub_lt hpos Nat.zero_lt_one
    have hmL : (xs.length + n - 1) % n = xs.length - 1 := by
      rw [show xs.length + n - 1 = (xs.length - 1) + n by
        rw [Nat.add_comm xs.length n, Nat.add_sub_assoc hpos n, Nat.add_comm],
        Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_trans hmlt (Nat.lt_succ_self _))]
    have hm0 : (0 + n - 1) % n = xs.length := by
      rw [Nat.zero_add, show n - 1 = xs.length from Nat.add_sub_cancel xs.length 1,
        Nat.mod_eq_of_lt (Nat.lt_succ_self _)]
    rw [hmL, hm0, hlastE, hlt (xs.length - 1) hmlt, Nat.sub_add_cancel hpos]; rfl
  change (List.range n).foldl (fun acc i => acc + f2 i) 0 =
    (List.range n).foldl (fun acc i => acc + f1 i) 0
  conv => lhs; rw [show n = xs.length + 1 from rfl, List.range_succ, List.foldl_append]
  dsimp only [List.foldl_cons, List.foldl_nil]
  conv => rhs; rw [show n = xs.length + 1 from rfl, List.range_succ_eq_map, List.foldl_cons,
    Int.zero_add, tmesh_list_foldl_add_shift, List.foldl_map]
  rw [e2e_foldl_add_congr (List.range xs.length) f2 (fun k => f1 (k + 1)) 0
    (fun k hk => hsh k (List.mem_range.mp hk)), hfin, Int.add_comm]

private theorem e2e_shoelace2Ring_rot1 (pts : Array Point64) (a : Nat) (rem : List Nat)
    (h2 : 2 ≤ rem.length) :
    shoelace2Ring pts (rem ++ [a]) = shoelace2Ring pts (a :: rem) := by
  unfold shoelace2Ring; rw [List.map_append, List.map_cons]
  exact e2e_shoelace2List_rot1 pts[a]! (rem.map fun i => pts[i]!)
    (by rw [List.length_map]; exact h2)

private theorem e2e_shoelace2Ring_clipFront (pts : Array Point64) (a b c : Nat) (rest : List Nat)
    (hne : 1 ≤ rest.length) :
    shoelace2Ring pts (a :: b :: c :: rest) =
      shoelace2Ring pts (a :: c :: rest) + cross2 pts[a]! pts[b]! pts[c]! := by
  unfold shoelace2Ring shoelace2List
  let l : List Point64 := (a :: b :: c :: rest).map fun i => pts[i]!
  have h4 : 4 ≤ l.length := by
    dsimp only [l]; rw [List.length_map]; exact Nat.add_le_add_right hne 3
  have h1 := shoelace2_eraseAtPath l.toArray 1 (by rw [List.size_toArray]; exact h4)
    (by rw [List.size_toArray]; exact Nat.lt_of_lt_of_le (d_true rfl) h4)
  have hm1 : (1 + l.length - 1) % l.length = 0 := by
    rw [Nat.add_comm 1, Nat.add_sub_cancel, Nat.mod_self]
  have hm2 : (1 + 1) % l.length = 2 := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (d_true rfl) h4)
  rw [List.size_toArray, hm1, hm2,
    e2e_list_getElem!_toArray l 0 (Nat.lt_of_lt_of_le (d_true rfl) h4),
    e2e_list_getElem!_toArray l 1 (Nat.lt_of_lt_of_le (d_true rfl) h4),
    e2e_list_getElem!_toArray l 2 (Nat.lt_of_lt_of_le (d_true rfl) h4),
    ← e2e_removeIdx_toArray_eq_eraseAt] at h1
  exact h1

private theorem e2e_shoelace2Ring_tri3 (pts : Array Point64) (a b c : Nat) :
    shoelace2Ring pts [a, b, c] = cross2 pts[a]! pts[b]! pts[c]! :=
  shoelace2_tri #[pts[a]!, pts[b]!, pts[c]!] rfl

private theorem e2e_shoelace2Ring_range (pts : Array Point64) :
    shoelace2Ring pts (List.range pts.size) = shoelace2 pts := by
  unfold shoelace2Ring shoelace2List; rw [e2e_range_map_toArray]

private theorem e2e_trisIdxArea2_eq_meshArea2 (m : TriMesh) :
    trisIdxArea2 m.verts (m.tris.toList.map fun t => (t.a, t.b, t.c)) = meshArea2 m := by
  unfold trisIdxArea2 meshArea2; rw [List.foldl_map, ← Array.foldl_toList]

/-! ## 1. Inductive Ear-Attachment `TriMesh.valid` & Ring-Chain Invariant -/

private def OpenRingEdge (m : TriMesh) (u v : Nat) (optE : Option Nat) : Prop :=
  ∀ ei, optE = some ei →
    ei < m.edges.size ∧ (m.edges[ei]!).hasEndpoints u v ∧ (m.edges[ei]!).triB = none ∧
    ∃ tA vA e1 e2, (m.edges[ei]!).triA = some tA ∧ tA < m.tris.size ∧
      orientTriForEdge m.tris[tA]! ei = some (vA, v, u, e1, e2)

private def OptEdgeNe (o1 o2 : Option Nat) : Prop :=
  ∀ e1 e2, o1 = some e1 → o2 = some e2 → e1 ≠ e2

private def AttachedEdgeSpec (e0 e3 : Array MeshEdge) (u v : Nat) (optE : Option Nat)
    (k : EdgeKind) (newT ej : Nat) : Prop :=
  (optE = none ∧ e0.size ≤ ej ∧
    e3[ej]! = { vL := u, vR := v, kind := k, triA := some newT, triB := none }) ∨
  (optE = some ej ∧ ej < e0.size ∧ e3[ej]! = { e0[ej]! with triB := some newT })

private def AttachPost (eA eB : Array MeshEdge) (u v : Nat) (optE : Option Nat)
    (k : EdgeKind) (newT ej : Nat) : Prop :=
  eA.size ≤ eB.size ∧ ej < eB.size ∧
  (∀ j, j < eA.size → j ≠ ej → eB[j]! = eA[j]!) ∧
  (∀ j, j < eB.size → j ≠ ej → j < eA.size) ∧
  ((optE = none ∧ ej = eA.size ∧
    eB[ej]! = { vL := u, vR := v, kind := k, triA := some newT, triB := none }) ∨
   (optE = some ej ∧ ej < eA.size ∧ eB[ej]! = { eA[ej]! with triB := some newT }))

private def E2eTriValid (verts : Array Point64) (edges : Array MeshEdge) (ti : Nat)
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

private def E2eEdgeValid (verts : Array Point64) (tris : Array MeshTri) (ej : Nat)
    (e : MeshEdge) : Prop :=
  e.vL < verts.size ∧ e.vR < verts.size ∧
  (∀ tA, e.triA = some tA → tA < tris.size ∧ (tris[tA]!).hasEdge ej) ∧
  (∀ tB, e.triB = some tB → tB < tris.size ∧ (tris[tB]!).hasEdge ej) ∧
  (∀ tA tB, e.triA = some tA → e.triB = some tB → tA ≠ tB ∧
    ∃ vA vB x y eAu evA eBv euB,
      orientTriForEdge tris[tA]! ej = some (vA, x, y, eAu, evA) ∧
      orientTriForEdge tris[tB]! ej = some (vB, y, x, eBv, euB)) ∧
  (∀ ti, ti < tris.size → (tris[ti]!).hasEdge ej → e.triA = some ti ∨ e.triB = some ti)

private theorem e2e_attachRingEdge_post (edges : Array MeshEdge) (u v : Nat) (optE : Option Nat)
    (k : EdgeKind) (newT : Nat) (hlt : ∀ ei, optE = some ei → ei < edges.size) :
    AttachPost edges (attachRingEdge edges u v optE k newT).1 u v optE k newT
      (attachRingEdge edges u v optE k newT).2 := by
  cases optE with
  | none =>
    unfold attachRingEdge AttachPost; dsimp only
    exact ⟨by rw [Array.size_push]; exact Nat.le_succ _,
      by rw [Array.size_push]; exact Nat.lt_succ_self _,
      (fun j hj _ => e2e_getElem!_push_lt _ _ j hj),
      (fun j hj hne => e2e_lt_of_lt_succ_ne (Array.size_push _ ▸ hj) hne),
      Or.inl ⟨rfl, rfl, e2e_getElem!_push_eq _ _⟩⟩
  | some ei =>
    have hei := hlt ei rfl; unfold attachRingEdge AttachPost; dsimp only
    refine ⟨by rw [Array.size_modify]; exact Nat.le_refl _,
      by rw [Array.size_modify]; exact hei,
      (fun j hj hne => by rw [e2e_getElem!_modify_eq edges ei j _ hj, ite_eq_right (Ne.symm hne)]),
      (fun j hj _ => Array.size_modify ▸ hj),
      Or.inr ⟨rfl, hei, by rw [e2e_getElem!_modify_eq edges ei ei _ hei, ite_eq_left rfl]⟩⟩

private theorem e2e_attach_ne {eA eB eC eD : Array MeshEdge} {u1 v1 u2 v2 nT e1 e2 : Nat}
    {o1 o2 : Option Nat} {k1 k2 : EdgeKind}
    (h1 : AttachPost eA eB u1 v1 o1 k1 nT e1) (h2 : AttachPost eC eD u2 v2 o2 k2 nT e2)
    (hBC : eB.size ≤ eC.size) (h2lt : ∀ ei, o2 = some ei → ei < eA.size) (hne : OptEdgeNe o1 o2) :
    e1 ≠ e2 := by
  rcases h2.2.2.2.2 with ⟨_, rfl, _⟩ | ⟨hs2, _, _⟩
  · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le h1.2.1 hBC)
  · rcases h1.2.2.2.2 with ⟨_, rfl, _⟩ | ⟨hs1, _, _⟩
    · exact Nat.ne_of_gt (h2lt e2 hs2)
    · exact hne e1 e2 hs1 hs2

private theorem e2e_attached_ep_inc {e0 e3 : Array MeshEdge} {u v newT ej : Nat}
    {optE : Option Nat} {k : EdgeKind} (h : AttachedEdgeSpec e0 e3 u v optE k newT ej)
    (hop : ∀ ei, optE = some ei → (e0[ei]!).hasEndpoints u v) :
    (e3[ej]!).hasEndpoints u v ∧ ((e3[ej]!).triA = some newT ∨ (e3[ej]!).triB = some newT) := by
  rcases h with ⟨_, _, heq⟩ | ⟨hs, _, heq⟩
  · rw [heq]; exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inl rfl⟩
  · rw [heq]; exact ⟨hop ej hs, Or.inr rfl⟩

private theorem e2e_attached_pres {e0 e3 : Array MeshEdge} {u v newT ej : Nat}
    {optE : Option Nat} {k : EdgeKind} (h : AttachedEdgeSpec e0 e3 u v optE k newT ej)
    (hlt : ej < e0.size) (hB : ∀ ei, optE = some ei → (e0[ei]!).triB = none) :
    (e3[ej]!).vL = (e0[ej]!).vL ∧ (e3[ej]!).vR = (e0[ej]!).vR ∧
    (e3[ej]!).triA = (e0[ej]!).triA ∧
    (∀ x, (e0[ej]!).triB = some x → (e3[ej]!).triB = some x) := by
  rcases h with ⟨_, hge, _⟩ | ⟨hs, _, heq⟩
  · exact absurd hlt (Nat.not_lt.mpr hge)
  · rw [heq]; exact ⟨rfl, rfl, rfl, fun _ hx => by rw [hB ej hs] at hx; cases hx⟩

private theorem e2e_attached_ne_ek {e0 e3 : Array MeshEdge} {u v newT ej ek : Nat}
    {optE : Option Nat} {k : EdgeKind} (h : AttachedEdgeSpec e0 e3 u v optE k newT ej)
    (hk : ek < e0.size) (hne : optE ≠ some ek) : ek ≠ ej :=
  fun heq => h.elim (fun h1 => Nat.not_lt.mpr h1.2.1 (heq ▸ hk)) (fun h2 => hne (heq ▸ h2.1))

private theorem e2e_push_hasEdge {tris : Array MeshTri} {tNew : MeshTri} {ti ej : Nat}
    (hti : ti < tris.size) (hh : tris[ti]!.hasEdge ej) : (tris.push tNew)[ti]!.hasEdge ej :=
  (e2e_getElem!_push_lt tris tNew ti hti).symm ▸ hh

private theorem e2e_push_hasEdge_rev {tris : Array MeshTri} {tNew : MeshTri} {ti ej : Nat}
    (hti : ti < tris.size) (hh : (tris.push tNew)[ti]!.hasEdge ej) : tris[ti]!.hasEdge ej :=
  (e2e_getElem!_push_lt tris tNew ti hti) ▸ hh

private theorem e2e_push_orient {tris : Array MeshTri} {tNew : MeshTri} {ti ej : Nat}
    {res : Option (Nat × Nat × Nat × Nat × Nat)} (hti : ti < tris.size)
    (ho : orientTriForEdge tris[ti]! ej = res) :
    orientTriForEdge (tris.push tNew)[ti]! ej = res :=
  (e2e_getElem!_push_lt tris tNew ti hti).symm ▸ ho

private theorem e2e_orientTri_eAB (t : MeshTri) (h1 : t.eBC ≠ t.eAB) (h2 : t.eCA ≠ t.eAB) :
    orientTriForEdge t t.eAB = some (t.c, t.a, t.b, t.eCA, t.eBC) := by
  unfold orientTriForEdge; rw [beq_false_of_ne h1, beq_false_of_ne h2, beq_self_eq_true]; rfl

private theorem e2e_orientTri_eBC (t : MeshTri) :
    orientTriForEdge t t.eBC = some (t.a, t.b, t.c, t.eAB, t.eCA) := by
  unfold orientTriForEdge; rw [beq_self_eq_true]; rfl

private theorem e2e_orientTri_eCA (t : MeshTri) (h : t.eBC ≠ t.eCA) :
    orientTriForEdge t t.eCA = some (t.b, t.c, t.a, t.eBC, t.eAB) := by
  unfold orientTriForEdge; rw [beq_false_of_ne h, beq_self_eq_true]; rfl

private theorem e2e_fresh_edge_valid (m : TriMesh) (tNew : MeshTri) (u v ej : Nat) (k : EdgeKind)
    (hv0 : m.valid) (hu : u < m.verts.size) (hv : v < m.verts.size)
    (hge : m.edges.size ≤ ej) (hhas : tNew.hasEdge ej) :
    E2eEdgeValid m.verts (m.tris.push tNew) ej
      { vL := u, vR := v, kind := k, triA := some m.tris.size, triB := none } := by
  have hszT : (m.tris.push tNew).size = m.tris.size + 1 := Array.size_push _
  refine ⟨hu, hv,
    (fun tA htA => by
      have := Option.some.inj htA; subst this
      exact ⟨hszT ▸ Nat.lt_succ_self _, (e2e_getElem!_push_eq m.tris tNew).symm ▸ hhas⟩),
    (fun _ h => by cases h), (fun _ _ _ h => by cases h), fun ti hti hh => ?_⟩
  by_cases htiN : ti = m.tris.size
  · exact Or.inl (congrArg some htiN.symm)
  · have hltT := e2e_lt_of_lt_succ_ne (hszT ▸ hti) htiN
    have htv := hv0.1 ti hltT
    exact absurd ((e2e_push_hasEdge_rev hltT hh).elim (· ▸ htv.2.2.2.1)
      (·.elim (· ▸ htv.2.2.2.2.1) (· ▸ htv.2.2.2.2.2.1))) (Nat.not_lt.mpr hge)

private theorem e2e_closed_edge_valid (m : TriMesh) (tNew : MeshTri) (u v opp f1 f2 ej : Nat)
    (hv0 : m.valid) (hlt0 : ej < m.edges.size) (hopen : OpenRingEdge m u v (some ej))
    (hhas : tNew.hasEdge ej) (horNew : orientTriForEdge tNew ej = some (opp, u, v, f1, f2)) :
    E2eEdgeValid m.verts (m.tris.push tNew) ej { m.edges[ej]! with triB := some m.tris.size } := by
  have hszT : (m.tris.push tNew).size = m.tris.size + 1 := Array.size_push _
  have hop := hopen ej rfl; have hev := hv0.2 ej hlt0
  rcases hop.2.2.2 with ⟨tA0, vA0, e10, e20, htA0_eq, htA0_lt, horA0⟩
  refine ⟨hev.1, hev.2.1,
    (fun tA htA => let hA := hev.2.2.1 tA htA
      ⟨hszT ▸ Nat.lt_trans hA.1 (Nat.lt_succ_self _), e2e_push_hasEdge hA.1 hA.2⟩),
    (fun tB htB => by
      have := Option.some.inj htB; subst this
      exact ⟨hszT ▸ Nat.lt_succ_self _, (e2e_getElem!_push_eq m.tris tNew).symm ▸ hhas⟩),
    (fun tA tB htA htB => by
      have := Option.some.inj htB; subst this
      have := Option.some.inj (htA0_eq.symm.trans htA); subst this
      exact ⟨Nat.ne_of_lt htA0_lt, vA0, opp, v, u, e10, e20, f1, f2,
        e2e_push_orient htA0_lt horA0, (e2e_getElem!_push_eq m.tris tNew).symm ▸ horNew⟩),
    fun ti hti hh => ?_⟩
  by_cases htiN : ti = m.tris.size
  · exact Or.inr (congrArg some htiN.symm)
  · have hltT := e2e_lt_of_lt_succ_ne (hszT ▸ hti) htiN
    exact (hev.2.2.2.2.2 ti hltT (e2e_push_hasEdge_rev hltT hh)).elim Or.inl
      (fun hB => by rw [hop.2.2.1] at hB; cases hB)

private theorem e2e_attached_edge_valid (m : TriMesh) (e3 : Array MeshEdge) (tNew : MeshTri)
    (u v opp f1 f2 ej : Nat) (optE : Option Nat) (k : EdgeKind)
    (hv0 : m.valid) (hu : u < m.verts.size) (hv : v < m.verts.size)
    (hopen : OpenRingEdge m u v optE) (hhas : tNew.hasEdge ej)
    (horNew : orientTriForEdge tNew ej = some (opp, u, v, f1, f2))
    (hval : AttachedEdgeSpec m.edges e3 u v optE k m.tris.size ej) :
    E2eEdgeValid m.verts (m.tris.push tNew) ej e3[ej]! :=
  hval.elim
    (fun h => h.2.2.symm ▸ e2e_fresh_edge_valid m tNew u v ej k hv0 hu hv h.2.1 hhas)
    (fun h => h.2.2.symm ▸ e2e_closed_edge_valid m tNew u v opp f1 f2 ej hv0 h.2.1
      (fun _ hx => Option.some.inj hx ▸ hopen ej h.1) hhas horNew)

private theorem e2e_old_tri_valid (m : TriMesh) (e3 : Array MeshEdge) (ti : Nat)
    (hvalid : m.valid) (hsz03 : m.edges.size ≤ e3.size) (hti : ti < m.tris.size)
    (hpres : ∀ ek, ek < m.edges.size →
      (e3[ek]!).vL = (m.edges[ek]!).vL ∧ (e3[ek]!).vR = (m.edges[ek]!).vR ∧
      (e3[ek]!).triA = (m.edges[ek]!).triA ∧
      (∀ x, (m.edges[ek]!).triB = some x → (e3[ek]!).triB = some x)) :
    E2eTriValid m.verts e3 ti m.tris[ti]! := by
  have htv := hvalid.1 ti hti
  have hpAB := hpres _ htv.2.2.2.1; have hpBC := hpres _ htv.2.2.2.2.1
  have hpCA := hpres _ htv.2.2.2.2.2.1
  have hep : ∀ {ek u v : Nat}, (e3[ek]!).vL = (m.edges[ek]!).vL →
      (e3[ek]!).vR = (m.edges[ek]!).vR → (m.edges[ek]!).hasEndpoints u v →
      (e3[ek]!).hasEndpoints u v := fun h1 h2 h => by
    unfold MeshEdge.hasEndpoints; rw [h1, h2]; exact h
  exact ⟨htv.1, htv.2.1, htv.2.2.1,
    Nat.lt_of_lt_of_le htv.2.2.2.1 hsz03, Nat.lt_of_lt_of_le htv.2.2.2.2.1 hsz03,
    Nat.lt_of_lt_of_le htv.2.2.2.2.2.1 hsz03,
    htv.2.2.2.2.2.2.1, htv.2.2.2.2.2.2.2.1, htv.2.2.2.2.2.2.2.2.1,
    hep hpAB.1 hpAB.2.1 htv.2.2.2.2.2.2.2.2.2.1, hep hpBC.1 hpBC.2.1 htv.2.2.2.2.2.2.2.2.2.2.1,
    hep hpCA.1 hpCA.2.1 htv.2.2.2.2.2.2.2.2.2.2.2.1,
    htv.2.2.2.2.2.2.2.2.2.2.2.2.1.elim (fun h => Or.inl (hpAB.2.2.1.trans h))
      (fun h => Or.inr (hpAB.2.2.2 ti h)),
    htv.2.2.2.2.2.2.2.2.2.2.2.2.2.1.elim (fun h => Or.inl (hpBC.2.2.1.trans h))
      (fun h => Or.inr (hpBC.2.2.2 ti h)),
    htv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.elim (fun h => Or.inl (hpCA.2.2.1.trans h))
      (fun h => Or.inr (hpCA.2.2.2 ti h)),
    htv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem e2e_other_edge_valid (m : TriMesh) (tNew : MeshTri) (ej : Nat)
    (hvalid : m.valid) (hej : ej < m.edges.size) (hnot : ¬ tNew.hasEdge ej) :
    E2eEdgeValid m.verts (m.tris.push tNew) ej m.edges[ej]! := by
  have hszT : (m.tris.push tNew).size = m.tris.size + 1 := Array.size_push _
  have hev := hvalid.2 ej hej
  refine ⟨hev.1, hev.2.1,
    (fun tA htA => let hA := hev.2.2.1 tA htA
      ⟨hszT ▸ Nat.lt_trans hA.1 (Nat.lt_succ_self _), e2e_push_hasEdge hA.1 hA.2⟩),
    (fun tB htB => let hB := hev.2.2.2.1 tB htB
      ⟨hszT ▸ Nat.lt_trans hB.1 (Nat.lt_succ_self _), e2e_push_hasEdge hB.1 hB.2⟩),
    (fun tA tB htA htB => by
      have hA := hev.2.2.1 tA htA; have hB := hev.2.2.2.1 tB htB
      rcases hev.2.2.2.2.1 tA tB htA htB with ⟨hne, vA, vB, x, y, f1, f2, f3, f4, ho1, ho2⟩
      exact ⟨hne, vA, vB, x, y, f1, f2, f3, f4,
        e2e_push_orient hA.1 ho1, e2e_push_orient hB.1 ho2⟩),
    fun ti hti hh => ?_⟩
  by_cases htiN : ti = m.tris.size
  · exact absurd ((htiN ▸ (e2e_getElem!_push_eq m.tris tNew)) ▸ hh) hnot
  · have hltT := e2e_lt_of_lt_succ_ne (hszT ▸ hti) htiN
    exact hev.2.2.2.2.2 ti hltT (e2e_push_hasEdge_rev hltT hh)

private theorem e2e_addMeshTri_valid_core (m : TriMesh) (e3 : Array MeshEdge)
    (a b c eAB eBC eCA : Nat) (optAB optBC optCA : Option Nat) (kAB kBC kCA : EdgeKind)
    (hvalid : m.valid) (ha : a < m.verts.size) (hb : b < m.verts.size) (hc : c < m.verts.size)
    (hpos : cross2 m.verts[a]! m.verts[b]! m.verts[c]! > 0) (hsz03 : m.edges.size ≤ e3.size)
    (heAB : eAB < e3.size) (heBC : eBC < e3.size) (heCA : eCA < e3.size)
    (hne1 : eAB ≠ eBC) (hne2 : eBC ≠ eCA) (hne3 : eCA ≠ eAB)
    (hAB : OpenRingEdge m a b optAB) (hBC : OpenRingEdge m b c optBC)
    (hCA : OpenRingEdge m c a optCA)
    (hvalAB : AttachedEdgeSpec m.edges e3 a b optAB kAB m.tris.size eAB)
    (hvalBC : AttachedEdgeSpec m.edges e3 b c optBC kBC m.tris.size eBC)
    (hvalCA : AttachedEdgeSpec m.edges e3 c a optCA kCA m.tris.size eCA)
    (hotherE : ∀ ej, ej < e3.size → ej ≠ eAB → ej ≠ eBC → ej ≠ eCA →
      ej < m.edges.size ∧ e3[ej]! = m.edges[ej]!) :
    let tNew : MeshTri := { a := a, b := b, c := c, eAB := eAB, eBC := eBC, eCA := eCA }
    TriMesh.valid { verts := m.verts, edges := e3, tris := m.tris.push tNew } := by
  let tNew : MeshTri := { a := a, b := b, c := c, eAB := eAB, eBC := eBC, eCA := eCA }
  have hszT : (m.tris.push tNew).size = m.tris.size + 1 := Array.size_push _
  have hpres : ∀ ek, ek < m.edges.size →
      (e3[ek]!).vL = (m.edges[ek]!).vL ∧ (e3[ek]!).vR = (m.edges[ek]!).vR ∧
      (e3[ek]!).triA = (m.edges[ek]!).triA ∧
      (∀ x, (m.edges[ek]!).triB = some x → (e3[ek]!).triB = some x) := fun ek hek => by
    by_cases c1 : ek = eAB
    · exact c1 ▸ e2e_attached_pres hvalAB (c1 ▸ hek) (fun ei h => (hAB ei h).2.2.1)
    · by_cases c2 : ek = eBC
      · exact c2 ▸ e2e_attached_pres hvalBC (c2 ▸ hek) (fun ei h => (hBC ei h).2.2.1)
      · by_cases c3 : ek = eCA
        · exact c3 ▸ e2e_attached_pres hvalCA (c3 ▸ hek) (fun ei h => (hCA ei h).2.2.1)
        · rw [(hotherE ek (Nat.lt_of_lt_of_le hek hsz03) c1 c2 c3).2]
          exact ⟨rfl, rfl, rfl, fun _ hx => hx⟩
  have hABi := e2e_attached_ep_inc hvalAB (fun ei h => (hAB ei h).2.1)
  have hBCi := e2e_attached_ep_inc hvalBC (fun ei h => (hBC ei h).2.1)
  have hCAi := e2e_attached_ep_inc hvalCA (fun ei h => (hCA ei h).2.1)
  constructor
  · intro ti hti; by_cases htiN : ti = m.tris.size
    · subst htiN; dsimp only; rw [e2e_getElem!_push_eq m.tris tNew]
      exact ⟨ha, hb, hc, heAB, heBC, heCA, hne1, hne2, hne3,
        hABi.1, hBCi.1, hCAi.1, hABi.2, hBCi.2, hCAi.2, hpos⟩
    · have hltT := e2e_lt_of_lt_succ_ne (hszT ▸ hti) htiN
      dsimp only; rw [e2e_getElem!_push_lt m.tris tNew ti hltT]
      exact e2e_old_tri_valid m e3 ti hvalid hsz03 hltT hpres
  · intro ej hej; by_cases c1 : ej = eAB
    · subst c1; exact e2e_attached_edge_valid m e3 tNew a b c eCA eBC ej optAB kAB hvalid ha hb
        hAB (Or.inl rfl) (e2e_orientTri_eAB tNew (Ne.symm hne1) hne3) hvalAB
    · by_cases c2 : ej = eBC
      · subst c2; exact e2e_attached_edge_valid m e3 tNew b c a eAB eCA ej optBC kBC hvalid hb hc
          hBC (Or.inr (Or.inl rfl)) (e2e_orientTri_eBC tNew) hvalBC
      · by_cases c3 : ej = eCA
        · subst c3; exact e2e_attached_edge_valid m e3 tNew c a b eBC eAB ej optCA kCA hvalid hc ha
            hCA (Or.inr (Or.inr rfl)) (e2e_orientTri_eCA tNew hne2) hvalCA
        · have ho := hotherE ej hej c1 c2 c3; dsimp only; rw [ho.2]
          exact e2e_other_edge_valid m tNew ej hvalid ho.1
            fun hh => hh.elim (fun h => c1 h.symm)
              (·.elim (fun h => c2 h.symm) (fun h => c3 h.symm))

private theorem e2e_attach3_valid (m : TriMesh) (e1 e2 e3 : Array MeshEdge)
    (a b c eAB eBC eCA : Nat) (optAB optBC optCA : Option Nat) (kAB kBC kCA : EdgeKind)
    (hvalid : m.valid) (ha : a < m.verts.size) (hb : b < m.verts.size) (hc : c < m.verts.size)
    (hpos : cross2 m.verts[a]! m.verts[b]! m.verts[c]! > 0)
    (hAB : OpenRingEdge m a b optAB) (hBC : OpenRingEdge m b c optBC)
    (hCA : OpenRingEdge m c a optCA)
    (hne1 : OptEdgeNe optAB optBC) (hne2 : OptEdgeNe optBC optCA) (hne3 : OptEdgeNe optCA optAB)
    (hsp1 : AttachPost m.edges e1 a b optAB kAB m.tris.size eAB)
    (hsp2 : AttachPost e1 e2 b c optBC kBC m.tris.size eBC)
    (hsp3 : AttachPost e2 e3 c a optCA kCA m.tris.size eCA) :
    let m' : TriMesh :=
      { verts := m.verts, edges := e3,
        tris := m.tris.push { a := a, b := b, c := c, eAB := eAB, eBC := eBC, eCA := eCA } }
    m'.valid ∧ m'.verts = m.verts ∧ m'.tris.size = m.tris.size + 1 ∧
    meshArea2 m' = meshArea2 m + cross2 m.verts[a]! m.verts[b]! m.verts[c]! ∧
    (optCA = none → OpenRingEdge m' a c (some eCA) ∧ m.edges.size ≤ eCA) ∧
    (∀ x y ek, OpenRingEdge m x y (some ek) →
      optAB ≠ some ek → optBC ≠ some ek → optCA ≠ some ek → OpenRingEdge m' x y (some ek)) := by
  have hsz02 := Nat.le_trans hsp1.1 hsp2.1; have hsz03 := Nat.le_trans hsz02 hsp3.1
  have heAB_lt2 := Nat.lt_of_lt_of_le hsp1.2.1 hsp2.1
  have heAB_lt3 := Nat.lt_of_lt_of_le heAB_lt2 hsp3.1
  have heBC_lt3 := Nat.lt_of_lt_of_le hsp2.2.1 hsp3.1
  have hneAB_BC := e2e_attach_ne hsp1 hsp2 (Nat.le_refl _) (fun ei h => (hBC ei h).1) hne1
  have hneBC_CA := e2e_attach_ne hsp2 hsp3 (Nat.le_refl _)
    (fun ei h => Nat.lt_of_lt_of_le (hCA ei h).1 hsp1.1) hne2
  have hneCA_AB := Ne.symm (e2e_attach_ne hsp1 hsp3 hsp2.1 (fun ei h => (hCA ei h).1)
    (fun x y hx hy => Ne.symm (hne3 y x hy hx)))
  have hvalAB : AttachedEdgeSpec m.edges e3 a b optAB kAB m.tris.size eAB := by
    have h23 := (hsp3.2.2.1 eAB heAB_lt2 (Ne.symm hneCA_AB)).trans
      (hsp2.2.2.1 eAB hsp1.2.1 hneAB_BC)
    exact hsp1.2.2.2.2.elim (fun h => Or.inl ⟨h.1, h.2.1 ▸ Nat.le_refl _, h23.trans h.2.2⟩)
      (fun h => Or.inr ⟨h.1, h.2.1, h23.trans h.2.2⟩)
  have hvalBC : AttachedEdgeSpec m.edges e3 b c optBC kBC m.tris.size eBC := by
    have h3 := hsp3.2.2.1 eBC hsp2.2.1 hneBC_CA
    exact hsp2.2.2.2.2.elim (fun h => Or.inl ⟨h.1, h.2.1 ▸ hsp1.1, h3.trans h.2.2⟩) fun h =>
      let hlt0 := (hBC eBC h.1).1
      Or.inr ⟨h.1, hlt0, by rw [h3, h.2.2, hsp1.2.2.1 eBC hlt0 (Ne.symm hneAB_BC)]⟩
  have hvalCA : AttachedEdgeSpec m.edges e3 c a optCA kCA m.tris.size eCA :=
    hsp3.2.2.2.2.elim (fun h => Or.inl ⟨h.1, h.2.1 ▸ hsz02, h.2.2⟩) fun h =>
      let hlt0 := (hCA eCA h.1).1
      Or.inr ⟨h.1, hlt0, by
        rw [h.2.2, hsp2.2.2.1 eCA (Nat.lt_of_lt_of_le hlt0 hsp1.1) (Ne.symm hneBC_CA),
          hsp1.2.2.1 eCA hlt0 hneCA_AB]⟩
  have hotherE : ∀ ej, ej < e3.size → ej ≠ eAB → ej ≠ eBC → ej ≠ eCA →
      ej < m.edges.size ∧ e3[ej]! = m.edges[ej]! := fun ej hej c1 c2 c3 =>
    let h2 := hsp3.2.2.2.1 ej hej c3; let h1 := hsp2.2.2.2.1 ej h2 c2
    let h0 := hsp1.2.2.2.1 ej h1 c1
    ⟨h0, (hsp3.2.2.1 ej h2 c3).trans ((hsp2.2.2.1 ej h1 c2).trans (hsp1.2.2.1 ej h0 c1))⟩
  let tNew : MeshTri := { a := a, b := b, c := c, eAB := eAB, eBC := eBC, eCA := eCA }
  have hszT : (m.tris.push tNew).size = m.tris.size + 1 := Array.size_push _
  refine ⟨e2e_addMeshTri_valid_core m e3 a b c eAB eBC eCA optAB optBC optCA kAB kBC kCA hvalid
    ha hb hc hpos hsz03 heAB_lt3 heBC_lt3 hsp3.2.1 hneAB_BC hneBC_CA hneCA_AB hAB hBC hCA
    hvalAB hvalBC hvalCA hotherE,
    rfl, hszT, by unfold meshArea2; exact e2e_array_foldl_push m.tris tNew _,
    fun hnone => ?_, fun x y ek hop hneA hneB hneC ei hei => ?_⟩
  · rcases hvalCA with ⟨_, hge, heq⟩ | ⟨hs, _, _⟩
    · refine ⟨fun ei hei => ?_, hge⟩; have := Option.some.inj hei; subst this
      exact ⟨hsp3.2.1, by rw [heq]; exact Or.inr ⟨rfl, rfl⟩, by rw [heq],
        m.tris.size, b, eBC, eAB, by rw [heq], hszT ▸ Nat.lt_succ_self _,
        (e2e_getElem!_push_eq m.tris tNew).symm ▸ e2e_orientTri_eCA tNew hneBC_CA⟩
    · rw [hnone] at hs; cases hs
  · have := Option.some.inj hei; subst this; have h0 := hop ek rfl
    have hek3 := Nat.lt_of_lt_of_le h0.1 hsz03
    have heqE := (hotherE ek hek3 (e2e_attached_ne_ek hvalAB h0.1 hneA)
      (e2e_attached_ne_ek hvalBC h0.1 hneB) (e2e_attached_ne_ek hvalCA h0.1 hneC)).2
    rcases h0.2.2.2 with ⟨tA, vA, f1, f2, htA, htAlt, hor⟩
    exact ⟨hek3, heqE.symm ▸ h0.2.1, heqE.symm ▸ h0.2.2.1, tA, vA, f1, f2,
      heqE.symm ▸ htA, hszT ▸ Nat.lt_trans htAlt (Nat.lt_succ_self _), e2e_push_orient htAlt hor⟩

private theorem e2e_addMeshTri_valid (m : TriMesh) (a b c : Nat)
    (optAB optBC optCA : Option Nat) (kAB kBC kCA : EdgeKind)
    (hvalid : m.valid) (ha : a < m.verts.size) (hb : b < m.verts.size) (hc : c < m.verts.size)
    (hpos : cross2 m.verts[a]! m.verts[b]! m.verts[c]! > 0)
    (hAB : OpenRingEdge m a b optAB) (hBC : OpenRingEdge m b c optBC)
    (hCA : OpenRingEdge m c a optCA)
    (hne1 : OptEdgeNe optAB optBC) (hne2 : OptEdgeNe optBC optCA) (hne3 : OptEdgeNe optCA optAB) :
    let r := addMeshTri m a b c optAB optBC optCA kAB kBC kCA
    r.1.valid ∧ r.1.verts = m.verts ∧ r.1.tris.size = m.tris.size + 1 ∧
    meshArea2 r.1 = meshArea2 m + cross2 m.verts[a]! m.verts[b]! m.verts[c]! ∧
    (optCA = none → OpenRingEdge r.1 a c (some r.2.2.2) ∧ m.edges.size ≤ r.2.2.2) ∧
    (∀ x y ek, OpenRingEdge m x y (some ek) →
      optAB ≠ some ek → optBC ≠ some ek → optCA ≠ some ek → OpenRingEdge r.1 x y (some ek)) := by
  have h1 := e2e_attachRingEdge_post m.edges a b optAB kAB m.tris.size (fun ei h => (hAB ei h).1)
  have h2 := e2e_attachRingEdge_post _ b c optBC kBC m.tris.size
    (fun ei h => Nat.lt_of_lt_of_le (hBC ei h).1 h1.1)
  have h3 := e2e_attachRingEdge_post _ c a optCA kCA m.tris.size
    (fun ei h => Nat.lt_of_lt_of_le (hCA ei h).1 (Nat.le_trans h1.1 h2.1))
  exact e2e_attach3_valid m _ _ _ a b c _ _ _ optAB optBC optCA kAB kBC kCA
    hvalid ha hb hc hpos hAB hBC hCA hne1 hne2 hne3 h1 h2 h3

private def RingChain (m : TriMesh) (firstV : Nat) : List EarRingNode → Prop
  | [] => True
  | [n] => n.v < m.verts.size ∧ OpenRingEdge m n.v firstV n.outEdge
  | n1 :: n2 :: rest =>
    n1.v < m.verts.size ∧ OpenRingEdge m n1.v n2.v n1.outEdge ∧ RingChain m firstV (n2 :: rest)

private theorem e2e_ringChain_init (pts : Array Point64) (firstV : Nat) (rem : List Nat)
    (hvb : ∀ i ∈ rem, i < pts.size) :
    RingChain { verts := pts, edges := #[], tris := #[] } firstV
      (rem.map fun i => { v := i, outEdge := none }) := by
  induction rem with
  | nil => trivial
  | cons a tl ih =>
    cases tl with
    | nil => exact ⟨hvb a List.mem_cons_self, fun _ h => by cases h⟩
    | cons b bs =>
      exact ⟨hvb a List.mem_cons_self, (fun _ h => by cases h),
        ih fun i hi => hvb i (List.mem_cons_of_mem a hi)⟩

private theorem e2e_ringChain_append_one (m : TriMesh) (firstV : Nat) (n0 : EarRingNode)
    (l : List EarRingNode) (hne : l ≠ []) (hc : RingChain m n0.v l)
    (hv0 : n0.v < m.verts.size) (ho0 : OpenRingEdge m n0.v firstV n0.outEdge) :
    RingChain m firstV (l ++ [n0]) := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a tl ih =>
    cases tl with
    | nil => exact ⟨hc.1, hc.2, hv0, ho0⟩
    | cons b bs => exact ⟨hc.1, hc.2.1, ih (by intro h; cases h) hc.2.2⟩

private theorem e2e_ringChain_mono (m m' : TriMesh) (firstV : Nat) (l : List EarRingNode)
    (hv : m'.verts = m.verts)
    (hmono : ∀ x y ei, ei ∈ l.filterMap EarRingNode.outEdge →
      OpenRingEdge m x y (some ei) → OpenRingEdge m' x y (some ei))
    (hc : RingChain m firstV l) : RingChain m' firstV l := by
  induction l with
  | nil => trivial
  | cons a tl ih =>
    have hstep : ∀ y, OpenRingEdge m a.v y a.outEdge → OpenRingEdge m' a.v y a.outEdge :=
      fun y ho ei hei => hmono a.v y ei (List.mem_filterMap.mpr ⟨a, List.mem_cons_self, hei⟩)
        (fun x hx => Option.some.inj hx ▸ ho ei hei) ei rfl
    cases tl with
    | nil => exact ⟨hv.symm ▸ hc.1, hstep firstV hc.2⟩
    | cons b bs =>
      exact ⟨hv.symm ▸ hc.1, hstep b.v hc.2.1, ih (fun x y ei hmem =>
        hmono x y ei (by
          rcases List.mem_filterMap.mp hmem with ⟨nd, hnd, hopt⟩
          exact List.mem_filterMap.mpr ⟨nd, List.mem_cons_of_mem a hnd, hopt⟩)) hc.2.2⟩

private theorem e2e_ringChain_edge_lt (m : TriMesh) (firstV : Nat) (l : List EarRingNode)
    (hc : RingChain m firstV l) (ei : Nat) (hmem : ei ∈ l.filterMap EarRingNode.outEdge) :
    ei < m.edges.size := by
  induction l with
  | nil => cases hmem
  | cons a tl ih =>
    rcases List.mem_filterMap.mp hmem with ⟨nd, hnd, hopt⟩
    rcases List.mem_cons.mp hnd with rfl | htl
    · cases tl with
      | nil => exact (hc.2 ei hopt).1
      | cons _ _ => exact (hc.2.1 ei hopt).1
    · cases tl with
      | nil => cases htl
      | cons _ _ => exact ih hc.2.2 (List.mem_filterMap.mpr ⟨nd, htl, hopt⟩)

private theorem e2e_nodup_filterMap_cons {n : EarRingNode} {tl : List EarRingNode}
    (h : List.Nodup ((n :: tl).filterMap EarRingNode.outEdge)) :
    (∀ ei, n.outEdge = some ei → ei ∉ tl.filterMap EarRingNode.outEdge) ∧
    List.Nodup (tl.filterMap EarRingNode.outEdge) := by
  rw [List.filterMap_cons] at h
  cases ho : n.outEdge with
  | none => rw [ho] at h; exact ⟨(fun _ hb => by cases hb), h⟩
  | some x =>
    rw [ho] at h; have hc := List.nodup_cons.mp h
    exact ⟨fun ei hb => Option.some.inj hb ▸ hc.1, hc.2⟩

private theorem e2e_nodup_filterMap_rot1 (n0 : EarRingNode) (tl : List EarRingNode)
    (h : List.Nodup ((n0 :: tl).filterMap EarRingNode.outEdge)) :
    List.Nodup ((tl ++ [n0]).filterMap EarRingNode.outEdge) := by
  have hc := e2e_nodup_filterMap_cons h
  rw [List.filterMap_append]
  cases ho : n0.outEdge with
  | none =>
    rw [show [n0].filterMap EarRingNode.outEdge = [] by rw [List.filterMap_cons, ho]; rfl,
      List.append_nil]; exact hc.2
  | some ei =>
    rw [show [n0].filterMap EarRingNode.outEdge = [ei] by rw [List.filterMap_cons, ho]; rfl,
      List.nodup_append]
    exact ⟨hc.2, List.pairwise_singleton _ ei, fun a ha b hb heq => by
      rw [List.mem_singleton.mp hb] at heq; exact hc.1 ei ho (heq ▸ ha)⟩

private theorem e2e_nodup_cons2_opt {n0 n1 : EarRingNode} {tl : List EarRingNode}
    (h : List.Nodup ((n0 :: n1 :: tl).filterMap EarRingNode.outEdge)) :
    OptEdgeNe n0.outEdge n1.outEdge ∧
    (∀ ei ∈ tl.filterMap EarRingNode.outEdge, n0.outEdge ≠ some ei ∧ n1.outEdge ≠ some ei) ∧
    List.Nodup (tl.filterMap EarRingNode.outEdge) := by
  have h1 := e2e_nodup_filterMap_cons h; have h2 := e2e_nodup_filterMap_cons h1.2
  refine ⟨fun e1 e2 ha hb heq =>
      h1.1 e1 ha (List.mem_filterMap.mpr ⟨n1, List.mem_cons_self, heq ▸ hb⟩),
    fun ei hei => ⟨fun ha => h1.1 ei ha (by
      rcases List.mem_filterMap.mp hei with ⟨nd, hnd, ho⟩
      exact List.mem_filterMap.mpr ⟨nd, List.mem_cons_of_mem n1 hnd, ho⟩),
      fun hb => h2.1 ei hb hei⟩, h2.2⟩

private def EarMeshInv (pts : Array Point64) (orig : List Nat) (st : EarMeshState) : Prop :=
  let m : TriMesh := { verts := st.verts, edges := st.edges, tris := st.tris }
  st.verts = pts ∧ m.valid ∧ 3 ≤ st.ring.length ∧
  st.tris.size + (st.ring.length - 2) = orig.length - 2 ∧
  meshArea2 m + shoelace2Ring pts (st.ring.map EarRingNode.v) = shoelace2Ring pts orig ∧
  (match st.ring with | [] => True | n0 :: _ => RingChain m n0.v st.ring) ∧
  List.Nodup (st.ring.filterMap EarRingNode.outEdge)

private theorem e2e_initEarMeshRing_inv (pts : Array Point64) (rem : List Nat)
    (h3 : 3 ≤ rem.length) (hvb : ∀ i ∈ rem, i < pts.size) :
    EarMeshInv pts rem (initEarMeshRing pts rem) := by
  unfold EarMeshInv initEarMeshRing; dsimp only
  have hlen : (rem.map fun i => ({ v := i, outEdge := none } : EarRingNode)).length = rem.length :=
    List.length_map _
  have hmapV : (rem.map fun i => ({ v := i, outEdge := none } : EarRingNode)).map EarRingNode.v =
      rem := by rw [List.map_map]; exact List.map_id _
  have hfm : ∀ l : List Nat, (l.map fun i => ({ v := i, outEdge := none } : EarRingNode)).filterMap
      EarRingNode.outEdge = [] := fun l => by
    induction l with
    | nil => rfl
    | cons _ _ ih => rw [List.map_cons, List.filterMap_cons]; exact ih
  refine ⟨rfl, ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩,
    hlen.symm ▸ h3, (by rw [hlen]; exact Nat.zero_add _),
    (by rw [hmapV]; unfold meshArea2; exact Int.zero_add _), ?_,
    by rw [hfm rem]; exact List.nodup_nil⟩
  cases rem with
  | nil => trivial
  | cons a tl => exact e2e_ringChain_init pts a (a :: tl) hvb

private theorem e2e_rotateToEar_spec (pts : Array Point64) (orig : List Nat) (m : TriMesh)
    (k : Nat) (r r' : List EarRingNode) (h4 : 4 ≤ r.length)
    (hinv : EarMeshInv pts orig { verts := m.verts, edges := m.edges, tris := m.tris, ring := r })
    (hok : rotateToEar pts k r = some r') :
    EarMeshInv pts orig { verts := m.verts, edges := m.edges, tris := m.tris, ring := r' } ∧
    ∃ n0 n1 n2 rest, r' = n0 :: n1 :: n2 :: rest ∧ 1 ≤ rest.length ∧
      cross2 pts[n0.v]! pts[n1.v]! pts[n2.v]! > 0 := by
  induction k generalizing r with
  | zero => cases hok
  | succ k' ih =>
    rcases e2e_list_ge4_decomp r h4 with ⟨n0, n1, n2, n3, tl, rfl⟩
    dsimp only [rotateToEar] at hok
    by_cases hear : isFrontEar pts n0.v n1.v n2.v ((n3 :: tl).map EarRingNode.v) = true
    · rw [ite_eq_left hear] at hok; have := Option.some.inj hok; subst this
      unfold isFrontEar at hear
      exact ⟨hinv, n0, n1, n2, n3 :: tl, rfl, Nat.succ_pos _,
        of_decide_eq_true (Bool.and_eq_true_iff.mp hear).1⟩
    · rw [ite_eq_right hear] at hok
      rcases hinv with ⟨hvEq, hval, h3, hcnt, harea, hch, hnd⟩; dsimp only at *
      have hlenR : (n1 :: n2 :: n3 :: tl ++ [n0]).length = (n0 :: n1 :: n2 :: n3 :: tl).length := by
        rw [List.length_append, List.length_singleton]; rfl
      have hareaR : shoelace2Ring pts ((n1 :: n2 :: n3 :: tl ++ [n0]).map EarRingNode.v) =
          shoelace2Ring pts ((n0 :: n1 :: n2 :: n3 :: tl).map EarRingNode.v) := by
        rw [List.map_append, List.map_cons]
        exact e2e_shoelace2Ring_rot1 pts n0.v ((n1 :: n2 :: n3 :: tl).map EarRingNode.v)
          (by rw [List.length_map]; exact Nat.le_add_left 2 (n3 :: tl).length)
      have hinv1 : EarMeshInv pts orig
          { verts := m.verts, edges := m.edges, tris := m.tris,
            ring := n1 :: n2 :: n3 :: tl ++ [n0] } :=
        ⟨hvEq, hval, hlenR.symm ▸ h3, hlenR.symm ▸ hcnt, hareaR.symm ▸ harea,
          e2e_ringChain_append_one m n1.v n0 (n1 :: n2 :: n3 :: tl) (by intro h; cases h)
            hch.2.2 hch.1 hch.2.1,
          e2e_nodup_filterMap_rot1 n0 (n1 :: n2 :: n3 :: tl) hnd⟩
      exact ih (n1 :: n2 :: n3 :: tl ++ [n0]) (hlenR.symm ▸ Nat.le_add_left 4 tl.length) hinv1 hok

private theorem e2e_close3_step (pts : Array Point64) (orig : List Nat) (se : Array MeshEdge)
    (str : Array MeshTri) (n0 n1 n2 : EarRingNode)
    (hinv : EarMeshInv pts orig { verts := pts, edges := se, tris := str, ring := [n0, n1, n2] })
    (hpos : cross2 pts[n0.v]! pts[n1.v]! pts[n2.v]! > 0) :
    let m1 := (addMeshTri { verts := pts, edges := se, tris := str } n0.v n1.v n2.v
      n0.outEdge n1.outEdge n2.outEdge .ascend .ascend .ascend).1
    m1.valid ∧ m1.verts = pts ∧ m1.tris.size = orig.length - 2 ∧
    meshArea2 m1 = shoelace2Ring pts orig := by
  rcases hinv with ⟨_, hval, _, hcnt, harea, hch, hnd⟩; dsimp only at *
  have hnd2 := e2e_nodup_cons2_opt hnd
  have hadd := e2e_addMeshTri_valid { verts := pts, edges := se, tris := str }
    n0.v n1.v n2.v n0.outEdge n1.outEdge n2.outEdge .ascend .ascend .ascend
    hval hch.1 hch.2.2.1 hch.2.2.2.2.1 hpos hch.2.1 hch.2.2.2.1 hch.2.2.2.2.2 hnd2.1
    (fun e1 _ ha hb heq =>
      (hnd2.2.1 e1 (List.mem_filterMap.mpr ⟨n2, List.mem_cons_self, heq ▸ hb⟩)).2 ha)
    (fun _ e2 ha hb heq =>
      (hnd2.2.1 e2 (List.mem_filterMap.mpr ⟨n2, List.mem_cons_self, heq.symm ▸ ha⟩)).1 hb)
  refine ⟨hadd.1, hadd.2.1, by rw [hadd.2.2.1]; exact hcnt, ?_⟩
  rw [hadd.2.2.2.1, ← e2e_shoelace2Ring_tri3 pts n0.v n1.v n2.v]; exact harea

private theorem e2e_clipFront_step (pts : Array Point64) (orig : List Nat) (se : Array MeshEdge)
    (str : Array MeshTri) (n0 n1 n2 : EarRingNode) (rest : List EarRingNode)
    (hinv : EarMeshInv pts orig
      { verts := pts, edges := se, tris := str, ring := n0 :: n1 :: n2 :: rest })
    (hrest1 : 1 ≤ rest.length) (hpos : cross2 pts[n0.v]! pts[n1.v]! pts[n2.v]! > 0) :
    let r := addMeshTri { verts := pts, edges := se, tris := str } n0.v n1.v n2.v
      n0.outEdge n1.outEdge none .ascend .ascend .loose
    EarMeshInv pts orig
      { verts := r.1.verts, edges := r.1.edges, tris := r.1.tris,
        ring := { v := n0.v, outEdge := some r.2.2.2 } :: n2 :: rest } := by
  rcases hinv with ⟨_, hval, _, hcnt, harea, hch, hnd⟩; dsimp only at *
  have hnd2 := e2e_nodup_cons2_opt hnd
  have hv2 : n2.v < pts.size := by cases rest <;> exact hch.2.2.2.2.1
  have hadd := e2e_addMeshTri_valid { verts := pts, edges := se, tris := str }
    n0.v n1.v n2.v n0.outEdge n1.outEdge none .ascend .ascend .loose
    hval hch.1 hch.2.2.1 hv2 hpos hch.2.1 hch.2.2.2.1 (fun _ h => by cases h)
    hnd2.1 (fun _ _ _ h => by cases h) (fun _ _ h _ => by cases h)
  have heNP := hadd.2.2.2.2.1 rfl
  have hchRest := e2e_ringChain_mono { verts := pts, edges := se, tris := str } _ n0.v (n2 :: rest)
    hadd.2.1 (fun x y ei hmem hop =>
      hadd.2.2.2.2.2 x y ei hop (hnd2.2.1 ei hmem).1 (hnd2.2.1 ei hmem).2 (fun h => by cases h))
    hch.2.2.2.2
  have heNP_notMem : _ ∉ (n2 :: rest).filterMap EarRingNode.outEdge := fun hmem =>
    Nat.not_lt.mpr heNP.2 (e2e_ringChain_edge_lt { verts := pts, edges := se, tris := str }
      n0.v (n2 :: rest) hch.2.2.2.2 _ hmem)
  refine ⟨hadd.2.1, hadd.1, Nat.succ_le_succ (Nat.succ_le_succ hrest1), ?_, ?_,
    ⟨hadd.2.1.symm ▸ hch.1, heNP.1, hchRest⟩, ?_⟩
  · rw [hadd.2.2.1, Nat.add_assoc,
      show 1 + (({ v := n0.v, outEdge := some _ } :: n2 :: rest).length - 2) =
        (n0 :: n1 :: n2 :: rest).length - 2 from Nat.add_comm 1 rest.length]
    exact hcnt
  · dsimp only; rw [hadd.2.2.2.1, List.map_cons, List.map_cons, Int.add_assoc,
      Int.add_comm (cross2 _ _ _), ← e2e_shoelace2Ring_clipFront pts n0.v n1.v n2.v
        (rest.map EarRingNode.v) (by rw [List.length_map]; exact hrest1)]
    exact harea
  · rw [List.filterMap_cons]; exact List.nodup_cons.mpr ⟨heNP_notMem, hnd2.2.2⟩

private theorem e2e_earMeshLoop_spec (pts : Array Point64) (orig : List Nat) (fuel : Nat)
    (st : EarMeshState) (mOut : TriMesh) (hinv : EarMeshInv pts orig st)
    (hok : earMeshLoop fuel st = some mOut) :
    mOut.valid ∧ mOut.verts = pts ∧ mOut.tris.size = orig.length - 2 ∧
    meshArea2 mOut = shoelace2Ring pts orig := by
  induction fuel generalizing st with
  | zero => cases hok
  | succ f ih =>
    cases st with | mk sv se str sring =>
    have hvEq : sv = pts := hinv.1; subst sv
    have h3 : 3 ≤ sring.length := hinv.2.2.1
    rcases e2e_list_ge3_decomp sring h3 with ⟨n0, n1, n2, rfl⟩ | ⟨n0, n1, n2, n3, tl, rfl⟩
    · dsimp only [earMeshLoop] at hok
      by_cases hpos : cross2 pts[n0.v]! pts[n1.v]! pts[n2.v]! > 0
      · rw [ite_eq_left hpos] at hok; have := Option.some.inj hok; subst this
        exact e2e_close3_step pts orig se str n0 n1 n2 hinv hpos
      · rw [ite_eq_right hpos] at hok; cases hok
    · dsimp only [earMeshLoop] at hok
      cases hrot : rotateToEar pts (n0 :: n1 :: n2 :: n3 :: tl).length
          (n0 :: n1 :: n2 :: n3 :: tl) with
      | none => rw [hrot] at hok; cases hok
      | some r' =>
        rw [hrot] at hok
        have hrotSp := e2e_rotateToEar_spec pts orig { verts := pts, edges := se, tris := str }
          _ (n0 :: n1 :: n2 :: n3 :: tl) r' (Nat.le_add_left 4 tl.length) hinv hrot
        rcases hrotSp.2 with ⟨a0, a1, a2, rest, rfl, hrest1, hpos⟩
        dsimp only at hok
        exact ih _ (e2e_clipFront_step pts orig se str a0 a1 a2 rest hrotSp.1 hrest1 hpos) hok

private theorem e2e_convex_isFrontEar {pts : Array Point64} {a b c : Nat} {rest : List Nat}
    (hconv : StrictlyConvexPoly pts) (hpw : List.Pairwise (· < ·) (a :: b :: c :: rest))
    (hvb : ∀ i ∈ a :: b :: c :: rest, i < pts.size) :
    isFrontEar pts a b c rest = true := by
  have h1 := List.pairwise_cons.mp hpw; have h2 := List.pairwise_cons.mp h1.2
  have h3 := List.pairwise_cons.mp h2.2
  have hab := h1.1 b List.mem_cons_self; have hbc := h2.1 c List.mem_cons_self
  have hac := h1.1 c (List.mem_cons_of_mem b List.mem_cons_self)
  have hcLt := hvb c (List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self))
  unfold isFrontEar; rw [Bool.and_eq_true, decide_eq_true (hconv.2 a b c hab hbc hcLt),
    List.all_eq_true]
  refine ⟨rfl, fun v hv => ?_⟩
  have hvLt := hvb v (List.mem_cons_of_mem a (List.mem_cons_of_mem b (List.mem_cons_of_mem c hv)))
  have hneg : cross2 pts[c]! pts[a]! pts[v]! < 0 := by
    rw [cross2_swap_mid]; exact Int.neg_neg_of_pos (by
      have hc := hconv.2 a c v hac (h3.1 v hv) hvLt; rw [cross2_cyc] at hc; exact hc)
  have hptF : pointInClosedTri pts[a]! pts[b]! pts[c]! pts[v]! = false := by
    unfold pointInClosedTri; exact decide_eq_false fun h => Int.not_le.mpr hneg h.2.2
  rw [hptF]; rfl

private theorem e2e_convex_earMeshLoop_some (pts : Array Point64) (hconv : StrictlyConvexPoly pts)
    (fuel : Nat) (st : EarMeshState) (hv : st.verts = pts)
    (hpw : List.Pairwise (· < ·) (st.ring.map EarRingNode.v))
    (hvb : ∀ i ∈ st.ring.map EarRingNode.v, i < pts.size)
    (h3 : 3 ≤ st.ring.length) (hfuel : st.ring.length - 2 ≤ fuel) :
    ∃ m0, earMeshLoop fuel st = some m0 := by
  induction fuel generalizing st with
  | zero =>
    exact absurd (Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero hfuel))
      (Nat.not_le.mpr (Nat.lt_of_lt_of_le (d_true rfl) h3))
  | succ f ih =>
    cases st with | mk sv se str sring =>
    dsimp only at hv hpw hvb h3 hfuel; subst sv
    rcases e2e_list_ge3_decomp sring h3 with ⟨n0, n1, n2, rfl⟩ | ⟨n0, n1, n2, n3, tl, rfl⟩
    · dsimp only [earMeshLoop]
      have h1 := List.pairwise_cons.mp hpw; have h2 := List.pairwise_cons.mp h1.2
      have hpos := hconv.2 n0.v n1.v n2.v (h1.1 n1.v List.mem_cons_self)
        (h2.1 n2.v List.mem_cons_self)
        (hvb n2.v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      rw [ite_eq_left hpos]; exact ⟨_, rfl⟩
    · dsimp only [earMeshLoop]
      have hear := e2e_convex_isFrontEar hconv hpw hvb
      have hrot : rotateToEar pts (n0 :: n1 :: n2 :: n3 :: tl).length
          (n0 :: n1 :: n2 :: n3 :: tl) = some (n0 :: n1 :: n2 :: n3 :: tl) := by
        change (if isFrontEar pts n0.v n1.v n2.v ((n3 :: tl).map EarRingNode.v) = true then
          some (n0 :: n1 :: n2 :: n3 :: tl) else _) = _
        rw [ite_eq_left hear]
      rw [hrot]; dsimp only
      have h1 := List.pairwise_cons.mp hpw; have h2 := List.pairwise_cons.mp h1.2
      have hpw' : List.Pairwise (· < ·) (n0.v :: n2.v :: (n3 :: tl).map EarRingNode.v) :=
        List.pairwise_cons.mpr ⟨fun y hy => h1.1 y (List.mem_cons_of_mem n1.v hy), h2.2⟩
      have hvb' : ∀ i ∈ n0.v :: n2.v :: (n3 :: tl).map EarRingNode.v, i < pts.size :=
        fun i hi => (List.mem_cons.mp hi).elim (fun e => hvb i (e ▸ List.mem_cons_self))
          (fun h => hvb i (List.mem_cons_of_mem n0.v (List.mem_cons_of_mem n1.v h)))
      exact ih _ rfl hpw' hvb' (Nat.le_add_left 3 tl.length) (Nat.le_of_succ_le_succ hfuel)

private theorem e2e_edgeShouldFlip_false_of_locallyDelaunay {m : TriMesh}
    (hld : locallyDelaunayMesh m) (ei : Nat) (hei : ei < m.edges.size) :
    edgeShouldFlip m ei = false := by
  by_cases hlk : m.edges[ei]!.kind = .loose
  · exact hld ei hei hlk
  · unfold edgeShouldFlip; dsimp only
    rw [ite_eq_right (Nat.not_le.mpr hei), bne_iff_ne.mpr hlk, ite_eq_left rfl]

/-! ## 2. Multi-Path 192-Bit Accumulator Exactness Helpers -/

private theorem e2e_int192Acc_empty_toInt : ({} : Int192Acc).toInt = 0 := by
  unfold Int192Acc.toInt; have h0 : (0 : Int64).toInt = 0 := rfl; simp [h0]

private theorem e2e_neg_natAbs_lt {x : Int} {B : Nat} (h : x.natAbs < B) : -(B : Int) < x := by
  have h1 : (-x : Int) ≤ (x.natAbs : Int) := by rw [← Int.natAbs_neg x]; exact Int.le_natAbs
  have h2 := Int.neg_lt_neg (Int.lt_of_le_of_lt h1 (Int.ofNat_lt.mpr h)); rwa [Int.neg_neg] at h2

private theorem e2e_mul_add_lt {a b B C : Nat} (ha : a < C) (hb : b < B) : a * B + b < C * B := by
  have hm := Nat.mul_le_mul_right B ha; rw [Nat.succ_mul] at hm
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb (a * B)) hm

private theorem e2e_int192Acc_s2_headroom (a : Int192Acc) (h : Int64)
    (hb : a.toInt.natAbs < 2 ^ 185) :
    -(2 ^ 63 : Int) ≤ a.s2.toInt + (if h < 0 then -1 else 0) ∧
    a.s2.toInt + (if h < 0 then -1 else 0) + 2 < 2 ^ 63 := by
  unfold Int192Acc.toInt at hb
  have hrem_nn : (0 : Int) ≤ (a.s1.toNat : Int) * 2 ^ 64 + (a.s0.toNat : Int) :=
    Int.add_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (by decide)) (Int.natCast_nonneg _)
  have hrem_lt : (a.s1.toNat : Int) * 2 ^ 64 + (a.s0.toNat : Int) < 2 ^ 128 := by
    have h2 := Int.ofNat_lt.mpr (e2e_mul_add_lt (u64_lt_pow64 a.s1) (u64_lt_pow64 a.s0))
    simpa only [Int.natCast_add, Int.natCast_mul, i_cast_pow2 64,
      show (2 ^ 64 : Int) * 2 ^ 64 = 2 ^ 128 by decide] using h2
  have h185 : (2 ^ 57 : Int) * 2 ^ 128 = 2 ^ 185 := by decide
  have hs2Lo : -(2 ^ 57 : Int) ≤ a.s2.toInt := Int.not_lt.mp fun hlt => by
    have hle : a.s2.toInt ≤ -(2 ^ 57 : Int) - 1 := by
      have h2 := Int.add_le_add_right (Int.lt_iff_add_one_le.mp hlt) (-1 : Int)
      rwa [Int.add_neg_cancel_right, ← Int.sub_eq_add_neg] at h2
    have hm := Int.mul_le_mul_of_nonneg_right hle (by decide : (0 : Int) ≤ 2 ^ 128)
    rw [Int.sub_mul, Int.one_mul, Int.neg_mul, h185] at hm
    have hsum := Int.add_lt_add_of_le_of_lt hm hrem_lt
    rw [Int.sub_add_cancel, ← Int.add_assoc] at hsum
    exact Int.not_le.mpr (i_cast_pow2 185 ▸ e2e_neg_natAbs_lt hb) (Int.le_of_lt hsum)
  have hs2Hi : a.s2.toInt < 2 ^ 57 := Int.lt_of_not_ge fun hge => by
    have hm := Int.mul_le_mul_of_nonneg_right hge (by decide : (0 : Int) ≤ 2 ^ 128)
    rw [h185] at hm
    have hsum := Int.add_le_add hm hrem_nn; rw [Int.add_zero, ← Int.add_assoc] at hsum
    exact Int.not_le.mpr
      (Int.lt_of_le_of_lt Int.le_natAbs (i_cast_pow2 185 ▸ Int.ofNat_lt.mpr hb)) hsum
  have hsx : (-1 : Int) ≤ (if h < 0 then -1 else 0) ∧ (if h < 0 then -1 else 0) ≤ 0 := by
    by_cases hc : h < 0 <;> simp [hc]
  exact ⟨Int.le_trans (by decide) (Int.add_le_add hs2Lo hsx.1),
    Int.lt_trans (Int.add_lt_add_right (Int.add_lt_add_of_lt_of_le hs2Hi hsx.2) 2) (by decide)⟩

private theorem e2e_area192_step (acc0 : Int192Acc) (p0 pi pj : PointI64) (k : Nat)
    (hv0 : ValidI64 p0) (hvi : ValidI64 pi) (hvj : ValidI64 pj)
    (hbd : acc0.toInt.natAbs ≤ k * 2 ^ 125) (hk : k + 1 < 2 ^ 60) :
    let p1 := multiplyInt64Portable (pi.x - p0.x) (pj.y - p0.y)
    let p2 := multiplyInt64Portable (pi.y - p0.y) (pj.x - p0.x)
    let np2 := negInt128PartsBitwise p2
    let acc2 := addInt128To192 (addInt128To192 acc0 p1.lo p1.hi) np2.lo np2.hi
    acc2.toInt = acc0.toInt +
      ((pi.x.toInt - p0.x.toInt) * (pj.y.toInt - p0.y.toInt) -
       (pi.y.toInt - p0.y.toInt) * (pj.x.toInt - p0.x.toInt)) ∧
    acc2.toInt.natAbs ≤ (k + 1) * 2 ^ 125 := by
  let p1 := multiplyInt64Portable (pi.x - p0.x) (pj.y - p0.y)
  let p2 := multiplyInt64Portable (pi.y - p0.y) (pj.x - p0.x)
  let np2 := negInt128PartsBitwise p2; let acc1 := addInt128To192 acc0 p1.lo p1.hi
  have hp1 := multiplyInt64Portable_exact (pi.x - p0.x) (pj.y - p0.y)
  have hp2 := multiplyInt64Portable_exact (pi.y - p0.y) (pj.x - p0.x)
  have hp1Lt : p1.toInt.natAbs < 2 ^ 124 := by
    rw [hp1, Int.natAbs_mul]
    exact mul_natAbs_lt_pow124 (validCoord_sub_natAbs_lt hvi.1 hv0.1)
      (validCoord_sub_natAbs_lt hvj.2 hv0.2)
  have hp2Lt : p2.toInt.natAbs < 2 ^ 124 := by
    rw [hp2, Int.natAbs_mul]
    exact mul_natAbs_lt_pow124 (validCoord_sub_natAbs_lt hvi.2 hv0.2)
      (validCoord_sub_natAbs_lt hvj.1 hv0.1)
  have hnp2 : np2.toInt = -p2.toInt := negInt128PartsBitwise_exact p2 (i_cast_pow2 127 ▸
    e2e_neg_natAbs_lt (Nat.lt_trans hp2Lt
      (Nat.pow_lt_pow_right (by decide) (show 124 < 127 by decide))))
  have hk1_lt : (k + 1) * 2 ^ 125 < 2 ^ 185 := by
    have h := Nat.mul_lt_mul_of_pos_right hk (Nat.two_pow_pos 125); rwa [← Nat.pow_add] at h
  have hacc1 : acc1.toInt = acc0.toInt + p1.toInt := addInt128To192_exact acc0 p1.lo p1.hi
    (e2e_int192Acc_s2_headroom acc0 p1.hi (Nat.lt_of_le_of_lt hbd
      (Nat.lt_trans (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self k) (Nat.two_pow_pos 125))
        hk1_lt)))
  have hacc1_lt : acc1.toInt.natAbs < 2 ^ 185 := by
    rw [hacc1]
    have h1 := Nat.le_trans (Int.natAbs_add_le acc0.toInt p1.toInt) (Nat.add_le_add hbd
      (Nat.le_of_lt (Nat.lt_trans hp1Lt
        (Nat.pow_lt_pow_right (by decide) (show 124 < 125 by decide)))))
    rw [← Nat.succ_mul] at h1; exact Nat.lt_of_le_of_lt h1 hk1_lt
  have hacc2 := addInt128To192_exact acc1 np2.lo np2.hi
    (e2e_int192Acc_s2_headroom acc1 np2.hi hacc1_lt)
  change (addInt128To192 acc1 np2.lo np2.hi).toInt = _ ∧
    (addInt128To192 acc1 np2.lo np2.hi).toInt.natAbs ≤ _
  rw [hacc2, hacc1, hnp2]; refine ⟨?_, ?_⟩
  · rw [hp1, hp2, (validCoord_sub_exact hvi.1 hv0.1).2, (validCoord_sub_exact hvi.2 hv0.2).2,
      (validCoord_sub_exact hvj.1 hv0.1).2, (validCoord_sub_exact hvj.2 hv0.2).2,
      Int.add_assoc, ← Int.sub_eq_add_neg]
  · have h1 := Nat.le_trans (Int.natAbs_add_le (acc0.toInt + p1.toInt) (-p2.toInt))
      (Nat.add_le_add (Int.natAbs_add_le acc0.toInt p1.toInt)
        (by rw [Int.natAbs_neg]; exact Nat.le_refl _))
    have h2 : p1.toInt.natAbs + p2.toInt.natAbs ≤ 2 ^ 125 := by
      rw [Nat.pow_succ 2 124, Nat.mul_two]
      exact Nat.add_le_add (Nat.le_of_lt hp1Lt) (Nat.le_of_lt hp2Lt)
    rw [Nat.add_assoc] at h1
    exact Nat.le_trans h1 (by rw [Nat.succ_mul]; exact Nat.add_le_add hbd h2)

private theorem e2e_triAccumPathArea2_192_exact (acc0 : Int192Acc) (path : Array PointI64)
    (k0 : Nat)
    (hvalid : ∀ pt ∈ path, ValidI64 pt) (hbd : acc0.toInt.natAbs ≤ k0 * 2 ^ 125)
    (hlim : k0 + path.size < 2 ^ 60) :
    (triAccumPathArea2_192 acc0 path).toInt =
      acc0.toInt + shoelace2 (path.map PointI64.toPoint64) ∧
    (triAccumPathArea2_192 acc0 path).toInt.natAbs ≤ (k0 + path.size) * 2 ^ 125 := by
  unfold triAccumPathArea2_192 accumPathArea2_192 accumCross192; dsimp only
  by_cases hlt3 : path.size < 3
  · rw [ite_eq_left hlt3]
    have hsh0 : shoelace2 (path.map PointI64.toPoint64) = 0 := by
      unfold shoelace2; rw [Array.size_map, ite_eq_left hlt3]
    rw [hsh0, Int.add_zero]
    exact ⟨rfl, Nat.le_trans hbd (Nat.mul_le_mul_right _ (Nat.le_add_right k0 path.size))⟩
  · rw [ite_eq_right hlt3]; have hge3 := Nat.not_lt.mp hlt3
    have hv0 := array_getBang_valid path hvalid 0 (Nat.lt_of_lt_of_le (d_true rfl) hge3)
    let step : Int192Acc → Nat → Int192Acc := fun a k =>
      let i := k + 1
      let p1 := multiplyInt64Portable (path[i]!.x - path[0]!.x) (path[i + 1]!.y - path[0]!.y)
      let p2 := multiplyInt64Portable (path[i]!.y - path[0]!.y) (path[i + 1]!.x - path[0]!.x)
      let np2 := negInt128PartsBitwise p2
      addInt128To192 (addInt128To192 a p1.lo p1.hi) np2.lo np2.hi
    have hshift : ∀ m, m ≤ path.size - 2 →
        ((List.range m).foldl step acc0).toInt =
          acc0.toInt + ((List.range m).foldl step {}).toInt ∧
        ((List.range m).foldl step acc0).toInt.natAbs ≤ (k0 + m) * 2 ^ 125 ∧
        ((List.range m).foldl step {}).toInt.natAbs ≤ m * 2 ^ 125 := by
      intro m; induction m with
      | zero =>
        intro _; rw [List.range_zero, List.foldl_nil, List.foldl_nil, e2e_int192Acc_empty_toInt,
          Int.add_zero, Nat.add_zero]; exact ⟨rfl, hbd, Nat.le_refl _⟩
      | succ k ih =>
        intro hle; have hprev := ih (Nat.le_trans (Nat.le_succ k) hle)
        have hk2_lt : k + 2 < path.size := by
          have h1 := Nat.add_le_add_right hle 2
          rw [Nat.sub_add_cancel (Nat.le_trans (d_true rfl : 2 ≤ 3) hge3)] at h1
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1
        have hk1_lt := Nat.lt_trans (Nat.lt_succ_self _) hk2_lt
        have hk0k := Nat.lt_trans (Nat.add_lt_add_left hk1_lt k0) hlim
        have hsA := e2e_area192_step ((List.range k).foldl step acc0) path[0]! path[k + 1]!
          path[k + 2]! (k0 + k) hv0 (array_getBang_valid path hvalid (k + 1) hk1_lt)
          (array_getBang_valid path hvalid (k + 2) hk2_lt) hprev.2.1 hk0k
        have hs0 := e2e_area192_step ((List.range k).foldl step {}) path[0]! path[k + 1]!
          path[k + 2]! k hv0 (array_getBang_valid path hvalid (k + 1) hk1_lt)
          (array_getBang_valid path hvalid (k + 2) hk2_lt) hprev.2.2
          (Nat.lt_of_le_of_lt (Nat.le_add_left _ k0) hk0k)
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact ⟨by rw [hsA.1, hs0.1, hprev.1, Int.add_assoc], hsA.2, hs0.2⟩
    have hfin := hshift (path.size - 2) (Nat.le_refl _)
    have hcor := (area2I64_192_correct path hvalid
      (Nat.lt_of_le_of_lt (Nat.le_add_left _ k0) hlim)).1
    have hacc0_eq : ((List.range (path.size - 2)).foldl step {}).toInt = area2I64_192 path := by
      unfold area2I64_192 area2I64_192Acc; rw [ite_eq_right hlt3]
    refine ⟨?_, Nat.le_trans hfin.2.1
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.sub_le path.size 2) k0))⟩
    change ((List.range (path.size - 2)).foldl step acc0).toInt = _
    rw [hfin.1, hacc0_eq, hcor]

private theorem e2e_pathsTotalVerts_cons (p : Array PointI64) (ps : List (Array PointI64)) :
    pathsTotalVerts (p :: ps) = p.size + pathsTotalVerts ps := by
  unfold pathsTotalVerts; rw [List.foldl_cons, Nat.zero_add]
  suffices ∀ (l : List (Array PointI64)) (init : Nat),
      l.foldl (fun acc q => acc + q.size) init = init + l.foldl (fun acc q => acc + q.size) 0 from
    this ps p.size
  intro l; induction l with
  | nil => intro init; rw [List.foldl_nil, List.foldl_nil, Nat.add_zero]
  | cons q qs ih =>
    intro init
    rw [List.foldl_cons, List.foldl_cons, Nat.zero_add, ih (init + q.size), ih q.size,
      Nat.add_assoc]

private theorem e2e_pathsArea2_cons (p : Path64) (ps : List Path64) :
    pathsArea2 (p :: ps) = shoelace2 p + pathsArea2 ps := by
  unfold pathsArea2; rw [List.foldl_cons, Int.zero_add]
  exact tmesh_list_foldl_add_shift ps shoelace2 _

private theorem e2e_array_map_reverse (p : Array PointI64) :
    p.reverse.map PointI64.toPoint64 = (p.map PointI64.toPoint64).reverse := by
  apply Array.toList_inj.mp
  rw [Array.toList_map, Array.toList_reverse, Array.toList_reverse, Array.toList_map,
    List.map_reverse]

private theorem e2e_pathsArea2_reverse_i64 (paths : List (Array PointI64)) :
    pathsArea2 ((paths.map Array.reverse).map fun p => p.map PointI64.toPoint64) =
      -pathsArea2 (paths.map fun p => p.map PointI64.toPoint64) := by
  induction paths with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, e2e_pathsArea2_cons, e2e_pathsArea2_cons,
      e2e_array_map_reverse, shoelace2_reverse, ih, Int.neg_add]

private theorem e2e_pathsTotalVerts_reverse (paths : List (Array PointI64)) :
    pathsTotalVerts (paths.map Array.reverse) = pathsTotalVerts paths := by
  induction paths with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons, e2e_pathsTotalVerts_cons, e2e_pathsTotalVerts_cons, Array.size_reverse, ih]

private theorem e2e_valid_reverse (p : Array PointI64) (h : ∀ pt ∈ p, ValidI64 pt) :
    ∀ pt ∈ p.reverse, ValidI64 pt := fun pt hpt => by
  rw [Array.mem_def, Array.toList_reverse, List.mem_reverse, ← Array.mem_def] at hpt; exact h pt hpt

private theorem e2e_valid_of_all_inRange {ps : List (Array PointI64)}
    (h : ps.all (fun p => p.toList.all pointI64InRange) = true) :
    ∀ p ∈ ps, ∀ pt ∈ p, ValidI64 pt := fun p hp pt hpt => by
  have hp1 := List.all_eq_true.mp (List.all_eq_true.mp h p hp) pt (Array.mem_def.mp hpt)
  have hc := of_decide_eq_true hp1
  exact ⟨⟨hc.1, hc.2.1⟩, ⟨hc.2.2.1, hc.2.2.2⟩⟩

/-! ## 3. Public Headline Theorems -/

public section

/--
  **HEADLINE 1 (`earClip_step_shoelace2_exact`)**:
  Removing any vertex `curr = ring[idx]!` between cyclic neighbors `prev` and `next` from a ring
  of length `≥ 4` conserves exact doubled signed area:
  `shoelace2List ring = shoelace2List (removeIdx ring idx) + cross2 prev curr next`.
-/
theorem earClip_step_shoelace2_exact (ring : List Point64) (idx : Nat)
    (h4 : 4 ≤ ring.length) (hidx : idx < ring.length) :
    shoelace2List ring =
      shoelace2List (removeIdx ring idx) +
        cross2 ring[(idx + ring.length - 1) % ring.length]!
          ring[idx]! ring[(idx + 1) % ring.length]! := by
  unfold shoelace2List
  have hm0 : 0 < ring.length := Nat.lt_of_lt_of_le (d_true rfl) h4
  have h1 := shoelace2_eraseAtPath ring.toArray idx (by rw [List.size_toArray]; exact h4)
    (by rw [List.size_toArray]; exact hidx)
  rw [List.size_toArray, e2e_list_getElem!_toArray ring _ (Nat.mod_lt _ hm0),
    e2e_list_getElem!_toArray ring idx hidx, e2e_list_getElem!_toArray ring _ (Nat.mod_lt _ hm0),
    ← e2e_removeIdx_toArray_eq_eraseAt] at h1
  exact h1

/--
  **HEADLINE 2 (`earClipList_area_and_pos`)**:
  Whenever `earClipList` succeeds on an in-bounds ring `rem` of length `n ≥ 3`, it emits `n - 2`
  triangles, EVERY triangle has strictly positive area (`cross2 > 0`), and total triangle area
  equals exact `shoelace2Ring pts rem`.
-/
theorem earClipList_area_and_pos (pts : Array Point64) (rem : List Nat)
    (tris : List (Nat × Nat × Nat)) (h3 : 3 ≤ rem.length) (hvb : ∀ i ∈ rem, i < pts.size)
    (hok : earClipList pts rem = some tris) :
    tris.length = rem.length - 2 ∧
    (∀ t ∈ tris, cross2 pts[t.1]! pts[t.2.1]! pts[t.2.2]! > 0) ∧
    trisIdxArea2 pts tris = shoelace2Ring pts rem := by
  unfold earClipList earClipLoop at hok
  cases hm : earMeshLoop rem.length (initEarMeshRing pts rem) with
  | none => rw [hm] at hok; cases hok
  | some mOut =>
    rw [hm] at hok; have heq := Option.some.inj hok; subst heq
    have hsp := e2e_earMeshLoop_spec pts rem rem.length (initEarMeshRing pts rem) mOut
      (e2e_initEarMeshRing_inv pts rem h3 hvb) hm
    refine ⟨by rw [List.length_map, Array.length_toList, hsp.2.2.1], ?_, ?_⟩
    · intro t ht
      rcases List.mem_map.mp ht with ⟨mt, hmt, rfl⟩
      rcases List.getElem_of_mem hmt with ⟨ti, hti, hmtEq⟩
      have htiA : ti < mOut.tris.size := Array.length_toList ▸ hti
      have hmt' : mt = mOut.tris[ti]! := by
        rw [getElem!_pos mOut.tris ti htiA, ← Array.getElem_toList]; exact hmtEq.symm
      rw [hmt', ← hsp.2.1]; exact (hsp.1.1 ti htiA).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · rw [← hsp.2.1, e2e_trisIdxArea2_eq_meshArea2, hsp.2.2.2, hsp.2.1]

/--
  **HEADLINE 3 (`convexPolygon_buildEarTriMesh_some`)**:
  Computable conforming `TriMesh` builder `buildEarTriMesh` ALWAYS succeeds on EVERY strictly
  convex polygon `pts` (`n ≥ 3`).
-/
theorem convexPolygon_buildEarTriMesh_some (pts : Array Point64) (hconv : StrictlyConvexPoly pts) :
    ∃ m0, buildEarTriMesh pts = some m0 := by
  unfold buildEarTriMesh buildEarTriMeshRing
  rw [List.length_range, ite_eq_right (Nat.not_lt.mpr hconv.1)]
  have hlen : (initEarMeshRing pts (List.range pts.size)).ring.length = pts.size := by
    unfold initEarMeshRing; dsimp only; rw [List.length_map, List.length_range]
  have hmapV : (initEarMeshRing pts (List.range pts.size)).ring.map EarRingNode.v =
      List.range pts.size := by
    unfold initEarMeshRing; dsimp only; rw [List.map_map]; exact List.map_id _
  exact e2e_convex_earMeshLoop_some pts hconv pts.size (initEarMeshRing pts (List.range pts.size))
    rfl (hmapV.symm ▸ List.pairwise_lt_range) (fun i hi => List.mem_range.mp (hmapV ▸ hi))
    (hlen.symm ▸ hconv.1) (hlen.symm ▸ Nat.sub_le pts.size 2)

/--
  **HEADLINE 4 (`convexPolygon_earClip_succeeds`)**:
  Computable ear clipping (`earClipList`) ALWAYS succeeds on EVERY strictly convex polygon of
  arbitrary size `n ≥ 3`, emitting `n - 2` positive triangles summing to `shoelace2 pts`.
-/
theorem convexPolygon_earClip_succeeds (pts : Array Point64) (hconv : StrictlyConvexPoly pts) :
    ∃ tris, earClipList pts (List.range pts.size) = some tris ∧
      tris.length = pts.size - 2 ∧
      (∀ t ∈ tris, cross2 pts[t.1]! pts[t.2.1]! pts[t.2.2]! > 0) ∧
      trisIdxArea2 pts tris = shoelace2 pts := by
  rcases convexPolygon_buildEarTriMesh_some pts hconv with ⟨m0, hm0⟩
  unfold buildEarTriMesh buildEarTriMeshRing at hm0
  rw [List.length_range, ite_eq_right (Nat.not_lt.mpr hconv.1)] at hm0
  have hcl : earClipList pts (List.range pts.size) =
      some (m0.tris.toList.map fun t => (t.a, t.b, t.c)) := by
    unfold earClipList earClipLoop; rw [List.length_range, hm0]; rfl
  have hsp := earClipList_area_and_pos pts (List.range pts.size) _
    (by rw [List.length_range]; exact hconv.1) (fun i hi => List.mem_range.mp hi) hcl
  exact ⟨_, hcl, by rw [hsp.1, List.length_range], hsp.2.1, (e2e_shoelace2Ring_range pts) ▸ hsp.2.2⟩

/--
  **HEADLINE 5 (`triangulateEarAndForceLegal_end_to_end`)** *(ZERO `hst0` ASSUMPTION!)*:
  For ANY polygon `pts` with `buildEarTriMesh pts = some m0`, `m0.valid` holds automatically,
  `forceLegalLoop m0 (allLooseEdges m0)` terminates with `st' = []`, preserves `m'.valid`,
  triangle count `pts.size - 2`, strict positivity (`cross2 > 0`), exact area `shoelace2 pts`,
  and achieves 100% local Constrained Delaunay legality on every edge.
-/
theorem triangulateEarAndForceLegal_end_to_end (pts : Array Point64) (m0 : TriMesh)
    (hbuild : buildEarTriMesh pts = some m0) :
    m0.valid ∧ m0.tris.size = pts.size - 2 ∧ meshArea2 m0 = shoelace2 pts ∧
    let (m', st') := forceLegalLoop m0 (allLooseEdges m0)
    st' = [] ∧ m'.valid ∧ m'.tris.size = pts.size - 2 ∧
    (∀ ti, ti < m'.tris.size →
      cross2 m'.verts[m'.tris[ti]!.a]! m'.verts[m'.tris[ti]!.b]!
        m'.verts[m'.tris[ti]!.c]! > 0) ∧
    meshArea2 m' = shoelace2 pts ∧ locallyDelaunayMesh m' ∧
    (∀ ei, ei < m'.edges.size → edgeShouldFlip m' ei = false) := by
  unfold buildEarTriMesh buildEarTriMeshRing at hbuild; rw [List.length_range] at hbuild
  by_cases hlt3 : pts.size < 3
  · rw [ite_eq_left hlt3] at hbuild; cases hbuild
  · rw [ite_eq_right hlt3] at hbuild
    have hm0 := e2e_earMeshLoop_spec pts (List.range pts.size) pts.size
      (initEarMeshRing pts (List.range pts.size)) m0
      (e2e_initEarMeshRing_inv pts (List.range pts.size)
        (by rw [List.length_range]; exact Nat.not_lt.mp hlt3) (fun i hi => List.mem_range.mp hi))
      hbuild
    rw [List.length_range, e2e_shoelace2Ring_range] at hm0
    have hfl := forceLegalLoop_terminates_and_locally_delaunay m0 hm0.1
    rcases hres : forceLegalLoop m0 (allLooseEdges m0) with ⟨m', st'⟩
    rw [hres] at hfl; dsimp only at hfl ⊢
    exact ⟨hm0.1, hm0.2.2.1, hm0.2.2.2, hfl.1, hfl.2.1, hfl.2.2.1.trans hm0.2.2.1,
      hfl.2.2.2.2.2.1, hfl.2.2.2.1.trans hm0.2.2.2, hfl.2.2.2.2.2.2,
      fun ei hei => e2e_edgeShouldFlip_false_of_locallyDelaunay hfl.2.2.2.2.2.2 ei hei⟩

private theorem e2e_pack_e2e (pts : Array Point64) (m0 : TriMesh)
    (hbuild : buildEarTriMesh pts = some m0) :
    ∃ m', triangulateEarAndForceLegal pts = some (m', []) ∧
      m0.valid ∧ m'.valid ∧ m'.tris.size = pts.size - 2 ∧
      (∀ ti, ti < m'.tris.size →
        cross2 m'.verts[m'.tris[ti]!.a]! m'.verts[m'.tris[ti]!.b]!
          m'.verts[m'.tris[ti]!.c]! > 0) ∧
      meshArea2 m' = shoelace2 pts ∧ locallyDelaunayMesh m' ∧
      (∀ ei, ei < m'.edges.size → edgeShouldFlip m' ei = false) := by
  have he2e := triangulateEarAndForceLegal_end_to_end pts m0 hbuild
  rcases hfl : forceLegalLoop m0 (allLooseEdges m0) with ⟨m', st'⟩
  rw [hfl] at he2e; dsimp only at he2e
  rcases he2e with ⟨hv0, _, _, hst, hv', hsz, hpos, harea, hld, hnoflip⟩; subst hst
  exact ⟨m', by unfold triangulateEarAndForceLegal; rw [hbuild]; dsimp only; rw [hfl],
    hv0, hv', hsz, hpos, harea, hld, hnoflip⟩

/--
  **HEADLINE 6 (`convexPolygon_triangulate_end_to_end`)**:
  Unconditional end-to-end Constrained Delaunay triangulation theorem for EVERY strictly convex
  polygon `pts` (`n ≥ 3`) with ZERO `hst0` and ZERO external mesh hypotheses.
-/
theorem convexPolygon_triangulate_end_to_end (pts : Array Point64)
    (hconv : StrictlyConvexPoly pts) :
    ∃ m0 m',
      buildEarTriMesh pts = some m0 ∧ triangulateEarAndForceLegal pts = some (m', []) ∧
      m0.valid ∧ m'.valid ∧ m'.tris.size = pts.size - 2 ∧
      (∀ ti, ti < m'.tris.size →
        cross2 m'.verts[m'.tris[ti]!.a]! m'.verts[m'.tris[ti]!.b]!
          m'.verts[m'.tris[ti]!.c]! > 0) ∧
      meshArea2 m' = shoelace2 pts ∧ locallyDelaunayMesh m' ∧
      (∀ ei, ei < m'.edges.size → edgeShouldFlip m' ei = false) := by
  rcases convexPolygon_buildEarTriMesh_some pts hconv with ⟨m0, hbuild⟩
  rcases e2e_pack_e2e pts m0 hbuild with ⟨m', htri, hv0, hv', hsz, hpos, harea, hld, hnoflip⟩
  exact ⟨m0, m', hbuild, htri, hv0, hv', hsz, hpos, harea, hld, hnoflip⟩

/--
  **HEADLINE 7 (`lShape_triangulate_e2e_witness`)**:
  Concrete non-convex 6-vertex L-shaped polygon with reflex vertex `(2, 2)` blocking `(v5, v0, v1)`
  where `forceLegalLoop` genuinely flips a non-Delaunay diagonal
  (`meshLiftVolNat m' < meshLiftVolNat m0`) and achieves `m0.valid`, `m'.valid`, 4 positive tris,
  exact area `72`, and 100% local Constrained Delaunay legality.
-/
theorem lShape_triangulate_e2e_witness :
    let L : Path64 := #[⟨0, 0, 0⟩, ⟨10, 0, 0⟩, ⟨10, 2, 0⟩, ⟨2, 2, 0⟩, ⟨2, 10, 0⟩, ⟨0, 10, 0⟩]
    cross2 L[2]! L[3]! L[4]! < 0 ∧ isFrontEar L 5 0 1 [2, 3, 4] = false ∧
    ∃ m0 m',
      buildEarTriMesh L = some m0 ∧ triangulateEarAndForceLegal L = some (m', []) ∧
      m0.valid ∧ m'.valid ∧ m'.tris.size = 4 ∧ meshArea2 m' = 72 ∧ shoelace2 L = 72 ∧
      meshLiftVolNat m' < meshLiftVolNat m0 ∧
      (∀ ti, ti < m'.tris.size →
        cross2 m'.verts[m'.tris[ti]!.a]! m'.verts[m'.tris[ti]!.b]!
          m'.verts[m'.tris[ti]!.c]! > 0) ∧
      (∀ ei, ei < m'.edges.size → edgeShouldFlip m' ei = false) := by
  let L : Path64 := #[⟨0, 0, 0⟩, ⟨10, 0, 0⟩, ⟨10, 2, 0⟩, ⟨2, 2, 0⟩, ⟨2, 10, 0⟩, ⟨0, 10, 0⟩]
  have hbuild : ∃ m0, buildEarTriMesh L = some m0 := by
    cases hb : buildEarTriMesh L with
    | none => exact absurd hb (by decide)
    | some m0 => exact ⟨m0, rfl⟩
  rcases hbuild with ⟨m0, hm0⟩
  rcases e2e_pack_e2e L m0 hm0 with ⟨m', htri, hv0, hv', hsz, hpos, harea, _, hnoflip⟩
  have hshoe : shoelace2 L = 72 := by decide
  have hvol : meshLiftVolNat m' < meshLiftVolNat m0 := by
    have hcomp : (match buildEarTriMesh L, triangulateEarAndForceLegal L with
      | some ma, some (mb, _) => decide (meshLiftVolNat mb < meshLiftVolNat ma)
      | _, _ => false) = true := by decide
    rw [hm0, htri] at hcomp; exact of_decide_eq_true hcomp
  exact ⟨by decide, by decide, m0, m', hm0, htri, hv0, hv', hsz, harea.trans hshoe, hshoe,
    hvol, hpos, hnoflip⟩

/--
  **HEADLINE 8 (`concaveNotch_triangulate_e2e_witness`)**:
  Concrete non-convex 5-vertex concave-notch polygon (`(4, 3)` reflex notch): proves both
  `earClipList` (3 positive tris summing to `140`) and full `buildEarTriMesh` -> `forceLegalLoop`.
-/
theorem concaveNotch_triangulate_e2e_witness :
    let D : Path64 := #[⟨0, 0, 0⟩, ⟨10, 0, 0⟩, ⟨4, 3, 0⟩, ⟨10, 10, 0⟩, ⟨0, 10, 0⟩]
    cross2 D[1]! D[2]! D[3]! < 0 ∧
    (∃ tris, earClipList D (List.range 5) = some tris ∧ tris.length = 3 ∧
      (∀ t ∈ tris, cross2 D[t.1]! D[t.2.1]! D[t.2.2]! > 0) ∧ trisIdxArea2 D tris = 140) ∧
    (∃ m0 m',
      buildEarTriMesh D = some m0 ∧ triangulateEarAndForceLegal D = some (m', []) ∧
      m0.valid ∧ m'.valid ∧ m'.tris.size = 3 ∧ meshArea2 m' = 140 ∧ shoelace2 D = 140 ∧
      (∀ ti, ti < m'.tris.size →
        cross2 m'.verts[m'.tris[ti]!.a]! m'.verts[m'.tris[ti]!.b]!
          m'.verts[m'.tris[ti]!.c]! > 0) ∧
      (∀ ei, ei < m'.edges.size → edgeShouldFlip m' ei = false)) := by
  let D : Path64 := #[⟨0, 0, 0⟩, ⟨10, 0, 0⟩, ⟨4, 3, 0⟩, ⟨10, 10, 0⟩, ⟨0, 10, 0⟩]
  have hshoe : shoelace2 D = 140 := by decide
  have hbuild : ∃ m0, buildEarTriMesh D = some m0 := by
    cases hb : buildEarTriMesh D with
    | none => exact absurd hb (by decide)
    | some m0 => exact ⟨m0, rfl⟩
  rcases hbuild with ⟨m0, hm0⟩
  have htris : earClipList D (List.range 5) =
      some (m0.tris.toList.map fun t => (t.a, t.b, t.c)) := by
    have hm' := hm0; unfold buildEarTriMesh buildEarTriMeshRing at hm'
    rw [show D.size = 5 from rfl, List.length_range, ite_eq_right (d_false rfl)] at hm'
    unfold earClipList earClipLoop; rw [List.length_range, hm']; rfl
  have htrSp := earClipList_area_and_pos D (List.range 5) _ (by decide)
    (fun i hi => List.mem_range.mp hi) htris
  rcases e2e_pack_e2e D m0 hm0 with ⟨m', htri, hv0, hv', hsz, hpos, harea, _, hnoflip⟩
  exact ⟨by decide,
    ⟨_, htris, htrSp.1, htrSp.2.1, htrSp.2.2.trans ((e2e_shoelace2Ring_range D).trans hshoe)⟩,
    ⟨m0, m', hm0, htri, hv0, hv', hsz, harea.trans hshoe, hshoe, hpos, hnoflip⟩⟩

/--
  **HEADLINE 9 (`pathsArea2I64_192_exact`)**:
  Shared-accumulator 192-bit multi-path doubled signed area (`Area(Paths64)`) NEVER overflows
  `s2 : Int64` and has ZERO cross-path cancellation for ANY `ValidI64` paths with `< 2^60` verts.
-/
theorem pathsArea2I64_192_exact (paths : List (Array PointI64))
    (hvalid : ∀ p ∈ paths, ∀ pt ∈ p, ValidI64 pt) (hn : pathsTotalVerts paths < 2 ^ 60) :
    pathsArea2I64_192 paths = pathsArea2 (paths.map fun p => p.map PointI64.toPoint64) := by
  suffices ∀ (ps : List (Array PointI64)) (acc0 : Int192Acc) (k0 : Nat),
      (∀ p ∈ ps, ∀ pt ∈ p, ValidI64 pt) → acc0.toInt.natAbs ≤ k0 * 2 ^ 125 →
      k0 + pathsTotalVerts ps < 2 ^ 60 →
      (ps.foldl triAccumPathArea2_192 acc0).toInt =
        acc0.toInt + pathsArea2 (ps.map fun p => p.map PointI64.toPoint64) by
    have h := this paths {} 0 hvalid (by rw [e2e_int192Acc_empty_toInt]; exact Nat.le_refl 0)
      (by rwa [Nat.zero_add])
    unfold pathsArea2I64_192 area2PathsI64_192 area2PathsI64_192Acc
    rwa [e2e_int192Acc_empty_toInt, Int.zero_add] at h
  intro ps; induction ps with
  | nil => intro acc0 _ _ _ _; rw [List.foldl_nil, List.map_nil]; exact (Int.add_zero _).symm
  | cons p tl ih =>
    intro acc0 k0 hv hbd hlim; rw [e2e_pathsTotalVerts_cons] at hlim
    have h1 := e2e_triAccumPathArea2_192_exact acc0 p k0 (hv p List.mem_cons_self) hbd
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_right p.size _) k0) hlim)
    have h2 := ih (triAccumPathArea2_192 acc0 p) (k0 + p.size)
      (fun q hq => hv q (List.mem_cons_of_mem p hq)) h1.2 (Nat.add_assoc k0 p.size _ ▸ hlim)
    rw [List.foldl_cons, List.map_cons, e2e_pathsArea2_cons, h2, h1.1, Int.add_assoc]

/--
  **HEADLINE 10 (`triangulateOrientNorm_positive_exact`)**:
  Reversing every path iff `pathsArea2I64_192 paths < 0` conserves `|∑ shoelace2|` exactly and
  guarantees strictly positive exact net signed area (`> 0`) whenever input net area is nonzero.
-/
theorem triangulateOrientNorm_positive_exact (paths : List (Array PointI64))
    (hvalid : ∀ p ∈ paths, ∀ pt ∈ p, ValidI64 pt) (hn : pathsTotalVerts paths < 2 ^ 60) :
    let to64 := fun ps : List (Array PointI64) => ps.map (fun p => p.map PointI64.toPoint64)
    let area192 := pathsArea2I64_192 paths
    let norm := triangulateOrientNormPaths paths area192
    area192 = pathsArea2 (to64 paths) ∧
    pathsArea2 (to64 norm) = ((pathsArea2 (to64 paths)).natAbs : Int) ∧
    pathsArea2I64_192 norm = ((pathsArea2 (to64 paths)).natAbs : Int) ∧
    (pathsArea2 (to64 paths) ≠ 0 → pathsArea2 (to64 norm) > 0 ∧ pathsArea2I64_192 norm > 0) := by
  dsimp only; have h192 := pathsArea2I64_192_exact paths hvalid hn
  have hnormArea : pathsArea2 ((triangulateOrientNormPaths paths (pathsArea2I64_192 paths)).map
      fun p => p.map PointI64.toPoint64) =
      ((pathsArea2 (paths.map fun p => p.map PointI64.toPoint64)).natAbs : Int) := by
    unfold triangulateOrientNormPaths; rw [h192]
    by_cases hneg : pathsArea2 (paths.map fun p => p.map PointI64.toPoint64) < 0
    · rw [ite_eq_left hneg, e2e_pathsArea2_reverse_i64]
      rcases Int.natAbs_eq (pathsArea2 (paths.map fun p => p.map PointI64.toPoint64)) with he | he
      · exact absurd (he ▸ Int.natCast_nonneg _) (Int.not_le.mpr hneg)
      · conv => lhs; rw [he]; rw [Int.neg_neg]
    · rw [ite_eq_right hneg]; exact (Int.natAbs_of_nonneg (Int.not_lt.mp hneg)).symm
  have hnormValid : ∀ p ∈ triangulateOrientNormPaths paths (pathsArea2I64_192 paths),
      ∀ pt ∈ p, ValidI64 pt := by
    unfold triangulateOrientNormPaths; by_cases hneg : pathsArea2I64_192 paths < 0
    · rw [ite_eq_left hneg]; intro p hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact e2e_valid_reverse q (hvalid q hq)
    · rw [ite_eq_right hneg]; exact hvalid
  have hnormLim : pathsTotalVerts (triangulateOrientNormPaths paths (pathsArea2I64_192 paths)) <
      2 ^ 60 := by
    unfold triangulateOrientNormPaths; by_cases hneg : pathsArea2I64_192 paths < 0
    · rw [ite_eq_left hneg, e2e_pathsTotalVerts_reverse]; exact hn
    · rw [ite_eq_right hneg]; exact hn
  have hnorm192 := (pathsArea2I64_192_exact _ hnormValid hnormLim).trans hnormArea
  refine ⟨h192, hnormArea, hnorm192, fun hne => ?_⟩
  have hpos := Int.natCast_pos.mpr (Int.natAbs_pos.mpr hne)
  exact ⟨hnormArea.symm ▸ hpos, hnorm192.symm ▸ hpos⟩

/--
  **HEADLINE 11 (`pinchLowermost_192bit_orient_witness`)**:
  Concrete `2^60`-scale `{holeNeg, outerPos}` / `{holePos, outerNeg}` pinching at lowermost vertex
  `(0, 2^60)`: outer `+2^121` and hole `-(2^121 - 6*2^60 + 4)` cancel 60 bits (annihilating binary64
  to `0.0`), while `holeNeg`'s corner at `(0, 2^60)` has `cross2 < 0` (`innerLM = true`). Yet
  192-bit `triangulateOrientNorm192` normalizes BOTH orientations to exact `+6 * 2^60 - 4 > 0`.
-/
theorem pinchLowermost_192bit_orient_witness :
    let L : Int64 := Int64.ofInt (2 ^ 60)
    let Lm1 : Int64 := Int64.ofInt (2 ^ 60 - 1)
    let outerPos : Array PointI64 := #[⟨0, 0, 0⟩, ⟨L, 0, 0⟩, ⟨L, L, 0⟩, ⟨0, L, 0⟩]
    let holeNeg : Array PointI64 := #[⟨0, L, 0⟩, ⟨Lm1, Lm1, 0⟩, ⟨Lm1, 1, 0⟩, ⟨1, 1, 0⟩]
    let outerNeg : Array PointI64 := outerPos.reverse
    let holePos : Array PointI64 := holeNeg.reverse
    let to64 := fun ps : List (Array PointI64) => ps.map (fun p => p.map PointI64.toPoint64)
    (∀ p ∈ [holeNeg, outerPos], ∀ pt ∈ p, ValidI64 pt) ∧
    cross2 holeNeg[3]!.toPoint64 holeNeg[0]!.toPoint64 holeNeg[1]!.toPoint64 < 0 ∧
    cross2 outerPos[2]!.toPoint64 outerPos[3]!.toPoint64 outerPos[0]!.toPoint64 > 0 ∧
    pathsArea2I64_192 [holeNeg, outerPos] = 6 * 2 ^ 60 - 4 ∧
    pathsArea2I64_192 [holePos, outerNeg] = -(6 * 2 ^ 60 - 4) ∧
    triangulateOrientNorm192 [holeNeg, outerPos] = [holeNeg, outerPos] ∧
    pathsArea2 (to64 (triangulateOrientNorm192 [holeNeg, outerPos])) = 6 * 2 ^ 60 - 4 ∧
    pathsArea2 (to64 (triangulateOrientNorm192 [holePos, outerNeg])) = 6 * 2 ^ 60 - 4 ∧
    pathsArea2I64_192 (triangulateOrientNorm192 [holePos, outerNeg]) = 6 * 2 ^ 60 - 4 := by
  let L : Int64 := Int64.ofInt (2 ^ 60)
  let Lm1 : Int64 := Int64.ofInt (2 ^ 60 - 1)
  let outerPos : Array PointI64 := #[⟨0, 0, 0⟩, ⟨L, 0, 0⟩, ⟨L, L, 0⟩, ⟨0, L, 0⟩]
  let holeNeg : Array PointI64 := #[⟨0, L, 0⟩, ⟨Lm1, Lm1, 0⟩, ⟨Lm1, 1, 0⟩, ⟨1, 1, 0⟩]
  let psPos : List (Array PointI64) := [holeNeg, outerPos]
  let psNeg : List (Array PointI64) := [holeNeg.reverse, outerPos.reverse]
  have hval : ∀ p ∈ psPos, ∀ pt ∈ p, ValidI64 pt := e2e_valid_of_all_inRange (by decide)
  have hvalNeg : ∀ p ∈ psNeg, ∀ pt ∈ p, ValidI64 pt := fun p hp => by
    have hEq : psNeg = psPos.map Array.reverse := rfl
    rw [hEq] at hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact e2e_valid_reverse q (hval q hq)
  have hlimPos : pathsTotalVerts psPos < 2 ^ 60 := by decide
  have hlimNeg : pathsTotalVerts psNeg < 2 ^ 60 := by
    have hEq : psNeg = psPos.map Array.reverse := rfl
    rw [hEq, e2e_pathsTotalVerts_reverse]; exact hlimPos
  have ha192Pos : pathsArea2I64_192 psPos = 6 * 2 ^ 60 - 4 := by decide
  have hnormP := triangulateOrientNorm_positive_exact psPos hval hlimPos
  have hnormN := triangulateOrientNorm_positive_exact psNeg hvalNeg hlimNeg
  have ha64Pos : pathsArea2 (psPos.map fun p => p.map PointI64.toPoint64) = 6 * 2 ^ 60 - 4 :=
    hnormP.1.symm.trans ha192Pos
  have ha64Neg : pathsArea2 (psNeg.map fun p => p.map PointI64.toPoint64) = -(6 * 2 ^ 60 - 4) := by
    have hEq : psNeg = psPos.map Array.reverse := rfl
    rw [hEq, e2e_pathsArea2_reverse_i64, ha64Pos]
  have ha192Neg : pathsArea2I64_192 psNeg = -(6 * 2 ^ 60 - 4) := hnormN.1.trans ha64Neg
  have habsN : ((-(6 * 2 ^ 60 - 4 : Int)).natAbs : Int) = 6 * 2 ^ 60 - 4 := by decide
  have hstay : triangulateOrientNorm192 psPos = psPos := by
    unfold triangulateOrientNorm192 triangulateOrientNormPaths
    rw [ha192Pos, ite_eq_right (by decide)]
  exact ⟨hval, by decide, by decide, ha192Pos, ha192Neg, hstay, by rw [hstay, ha64Pos],
    by change pathsArea2 ((triangulateOrientNormPaths psNeg (pathsArea2I64_192 psNeg)).map _) = _
       rw [hnormN.2.1, ha64Neg, habsN],
    by change pathsArea2I64_192 (triangulateOrientNormPaths psNeg (pathsArea2I64_192 psNeg)) = _
       rw [hnormN.2.2.1, ha64Neg, habsN]⟩

end

end LeanQbe.T.Examples.Clipper2.Proofs
