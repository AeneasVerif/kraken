/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Linarith.OrderProgram
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# `GrindCheckers.Linarith.OrderProofs`: WP Proofs for Direct C0 Bellman-Ford Solver

Proves `order_zero_wp`, `order_relax_pass_wp`, `order_check_words_wp`, `order_check_unsat_bytes_wp`,
and `orderModule_ok : ModuleOk orderEnv ordC0_module` (`<= std3`, zero `sorry`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.Linarith

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.GrindCheckers
open scoped LeanQbe.T.C0Grind

/-! ## 1. Pure Arithmetic & `decodeEdges` Helpers -/

private theorem toInt_add_of_no_ov (a b : BitVec 64)
    (h : (((a ^^^ (a + b)) &&& (b ^^^ (a + b))) >>> (63 : BitVec 64)) = 0#64) :
    (a + b).toInt = a.toInt + b.toInt :=
  Common.bv64_add_no_ovf_toInt a b h

private theorem decodeEdges_length (ws : List (BitVec 64)) :
    ∀ (off n : Nat), (decodeEdges ws off n).length = n
  | _, 0 => rfl
  | off, n + 1 => by
    simp only [decodeEdges, List.length_cons, decodeEdges_length ws (off + 2) n]

private theorem decodeEdges_getElem (ws : List (BitVec 64)) :
    ∀ (off n i : Nat) (hi : i < n),
      (decodeEdges ws off n)[i]'(by rw [decodeEdges_length]; exact hi) =
        ⟨(ws.getD (off + 2 * i) 0#64).toNat % 2 ^ 32,
         (ws.getD (off + 2 * i) 0#64).toNat / 2 ^ 32,
         (ws.getD (off + 2 * i + 1) 0#64).toInt⟩
  | _, 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | off, n + 1, 0, _ => by
    simp only [decodeEdges, List.getElem_cons_zero, Nat.mul_zero, Nat.add_zero]
  | off, n + 1, i + 1, hi => by
    simp only [decodeEdges, List.getElem_cons_succ]
    rw [decodeEdges_getElem ws (off + 2) n i (Nat.lt_of_succ_lt_succ hi)]
    have h1 : off + 2 + 2 * i = off + 2 * (i + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_comm 2 (2 * i)]
    rw [h1]

private theorem decodeEdges_drop (ws : List (BitVec 64)) (d : Nat) :
    ∀ (off n : Nat), decodeEdges (ws.drop d) off n = decodeEdges ws (d + off) n
  | _, 0 => rfl
  | off, n + 1 => by
    simp only [decodeEdges, List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [decodeEdges_drop ws d (off + 2) n, ← Nat.add_assoc d off 1, ← Nat.add_assoc d off 2]

private theorem mem_take_succ_iff {α : Type} (l : List α) {i : Nat} (hi : i < l.length) (x : α) :
    x ∈ l.take (i + 1) ↔ x ∈ l.take i ∨ x = l[i]'hi := by
  rw [List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_singleton]

private theorem getElem_getD0 (ws : List (BitVec 64)) (i : Nat) (h : i < ws.length) :
    ws[i] = ws.getD i 0#64 :=
  Common.getElem_eq_getD ws 0#64 h rfl

private theorem distI_set_eq (ds : List (BitVec 64)) {u : Nat} (hu : u < ds.length)
    (v : BitVec 64) : distI (ds.set u v) u = v.toInt := by
  simp only [distI, Common.getD_set_self ds u v 0#64 hu]

private theorem distI_set_ne (ds : List (BitVec 64)) {u w : Nat} (hne : w ≠ u)
    (v : BitVec 64) : distI (ds.set u v) w = distI ds w := by
  simp only [distI, Common.getD_set_ne ds u w v 0#64 hne]

private theorem toNat_shr3 (x : BitVec 64) : (x >>> (3 : Nat)).toNat = x.toNat / 8 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv_and_mask32 (w : BitVec 64) :
    (w &&& 4294967295#64).toNat = w.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_and, show (4294967295#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide]
  exact Nat.and_two_pow_sub_one_eq_mod _ 32

private theorem bv_shr32 (w : BitVec 64) :
    (w >>> (32 : BitVec 64)).toNat = w.toNat / 2 ^ 32 := by
  change (w >>> (32 : Nat)).toNat = w.toNat / 2 ^ 32
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem order_sub_succ_lt {e n : BitVec 64} (hlt : e.toNat < n.toNat)
    (he1 : (e + 1).toNat = e.toNat + 1) : n.toNat - (e + 1).toNat < n.toNat - e.toNat := by
  rw [he1]; exact Nat.sub_succ_lt_self _ _ hlt

private theorem order_edge_bounds {es : List (BitVec 64)} {nEdges e : BitVec 64}
    (hesl : es.length = 2 * nEdges.toNat) (hefit : es.length < 2 ^ 58)
    (hlt : e.toNat < nEdges.toNat) :
    (e + 1).toNat = e.toNat + 1 ∧ e.toNat + 1 ≤ nEdges.toNat ∧
    2 * e.toNat < es.length ∧ 2 * e.toNat + 1 < es.length := by
  have hn58 : nEdges.toNat < 2 ^ 58 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide))
      (Nat.le_of_eq hesl.symm)) hefit
  have he1 : (e + 1).toNat = e.toNat + 1 :=
    Common.bv64_add1_toNat e
      (Nat.lt_of_le_of_lt hlt (Nat.lt_trans hn58 (by decide : 2 ^ 58 < 2 ^ 64)))
  have h2le : 2 * (e.toNat + 1) ≤ es.length := hesl ▸ Nat.mul_le_mul_left 2 hlt
  have h2e1 : 2 * e.toNat + 1 < es.length := by
    rw [Nat.mul_add, Nat.mul_one] at h2le
    exact h2le
  exact ⟨he1, hlt, Nat.lt_trans (Nat.lt_succ_self _) h2e1, h2e1⟩

private theorem order_relax_edge_info {es ds' ds : List (BitVec 64)} {nVars nEdges e : BitVec 64}
    (hnv : nVars.toNat ≤ ds.length) (hdl : ds'.length = ds.length)
    (hlt : e.toNat < nEdges.toNat)
    (h2e : 2 * e.toNat < es.length) (h2e1 : 2 * e.toNat + 1 < es.length)
    (hc_u : ¬ nVars.toNat ≤ (es[2 * e.toNat]'h2e &&& 4294967295#64).toNat)
    (hc_v : ¬ nVars.toNat ≤ (es[2 * e.toNat]'h2e >>> (32 : BitVec 64)).toNat) :
    let uvW := es[2 * e.toNat]'h2e
    let kW := es[2 * e.toNat + 1]'h2e1
    let u := uvW.toNat % 2 ^ 32
    let v := uvW.toNat / 2 ^ 32
    u < nVars.toNat ∧ v < nVars.toNat ∧ u < ds'.length ∧ v < ds'.length ∧
    (decodeEdges es 0 nEdges.toNat)[e.toNat]'(by rw [decodeEdges_length]; exact hlt) =
      ⟨u, v, kW.toInt⟩ := by
  have hu : (es[2 * e.toNat]'h2e).toNat % 2 ^ 32 < nVars.toNat := by
    rw [bv_and_mask32] at hc_u; exact Nat.lt_of_not_le hc_u
  have hv : (es[2 * e.toNat]'h2e).toNat / 2 ^ 32 < nVars.toNat := by
    rw [bv_shr32] at hc_v; exact Nat.lt_of_not_le hc_v
  have hed := decodeEdges_getElem es 0 nEdges.toNat e.toNat hlt
  rw [Nat.zero_add, ← getElem_getD0 es (2 * e.toNat) h2e,
    ← getElem_getD0 es (2 * e.toNat + 1) h2e1] at hed
  exact ⟨hu, hv, hdl ▸ Nat.lt_of_lt_of_le hu hnv, hdl ▸ Nat.lt_of_lt_of_le hv hnv, hed⟩

private theorem order_relax_upd_inv {edges : List OrdEdge} {ds ds' : List (BitVec 64)}
    {nVars e u v : Nat} {kW s : BitVec 64}
    (he_lt : e < edges.length) (hu_lt : u < nVars) (hv_lt : v < nVars)
    (hu_ds' : u < ds'.length)
    (hed_eq : edges[e]'he_lt = ⟨u, v, kW.toInt⟩)
    (hs_toInt : s.toInt = distI ds' v + kW.toInt)
    (hs_lt : s.toInt < distI ds' u)
    (hval : ∀ ed ∈ edges.take e, ed.u < nVars ∧ ed.v < nVars)
    (hall' : AllWalks edges nVars ds')
    (hmono : ∀ w < nVars, distI ds' w ≤ distI ds w)
    (hrel : ∀ ed ∈ edges.take e, distI ds' ed.u ≤ distI ds ed.v + ed.k) :
    let ds'' := ds'.set u s
    (∀ ed ∈ edges.take (e + 1), ed.u < nVars ∧ ed.v < nVars) ∧
    AllWalks edges nVars ds'' ∧
    (∀ w < nVars, distI ds'' w ≤ distI ds w) ∧
    (∀ ed ∈ edges.take (e + 1), distI ds'' ed.u ≤ distI ds ed.v + ed.k) ∧
    (∃ ed ∈ edges.take (e + 1), ∃ t len dv du,
      Nonempty (Walk edges ed.v t len dv) ∧ du ≤ distI ds ed.u ∧ dv + ed.k < du) := by
  intro ds''
  have hed_mem : (⟨u, v, kW.toInt⟩ : OrdEdge) ∈ edges := hed_eq ▸ List.getElem_mem he_lt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ed hed
    rcases (mem_take_succ_iff edges he_lt ed).mp hed with hprev | rfl
    · exact hval ed hprev
    · rw [hed_eq]; exact ⟨hu_lt, hv_lt⟩
  · intro w hw
    by_cases hwu : w = u
    · subst hwu
      obtain ⟨t, len, ⟨pw⟩⟩ := hall' v hv_lt
      rw [distI_set_eq ds' hu_ds' s, hs_toInt, Int.add_comm]
      exact ⟨t, len + 1, ⟨.cons hed_mem pw⟩⟩
    · rw [distI_set_ne ds' hwu s]; exact hall' w hw
  · intro w hw
    by_cases hwu : w = u
    · subst hwu
      rw [distI_set_eq ds' hu_ds' s]
      exact Int.le_trans (Int.le_of_lt hs_lt) (hmono w hw)
    · rw [distI_set_ne ds' hwu s]; exact hmono w hw
  · intro ed hed
    rcases (mem_take_succ_iff edges he_lt ed).mp hed with hprev | rfl
    · have hpr := hrel ed hprev
      by_cases hwu : ed.u = u
      · rw [hwu, distI_set_eq ds' hu_ds' s]
        rw [hwu] at hpr
        exact Int.le_trans (Int.le_of_lt hs_lt) hpr
      · rw [distI_set_ne ds' hwu s]; exact hpr
    · rw [hed_eq]
      show distI ds'' u ≤ distI ds v + kW.toInt
      rw [distI_set_eq ds' hu_ds' s, hs_toInt]
      exact Int.add_le_add_right (hmono v hv_lt) kW.toInt
  · obtain ⟨t, len, ⟨pw⟩⟩ := hall' v hv_lt
    refine ⟨edges[e]'he_lt, (mem_take_succ_iff edges he_lt _).mpr (Or.inr rfl),
      t, len, distI ds' v, distI ds' u, ?_, ?_, ?_⟩
    · rw [hed_eq]; exact ⟨pw⟩
    · rw [hed_eq]; exact hmono u hu_lt
    · rw [hed_eq]; show distI ds' v + kW.toInt < distI ds' u; rwa [← hs_toInt]

private theorem order_relax_keep_inv {edges : List OrdEdge} {ds ds' : List (BitVec 64)}
    {nVars e u v : Nat} {kW s changed : BitVec 64}
    (he_lt : e < edges.length) (hu_lt : u < nVars) (hv_lt : v < nVars)
    (hed_eq : edges[e]'he_lt = ⟨u, v, kW.toInt⟩)
    (hs_toInt : s.toInt = distI ds' v + kW.toInt)
    (hs_ge : distI ds' u ≤ s.toInt)
    (hval : ∀ ed ∈ edges.take e, ed.u < nVars ∧ ed.v < nVars)
    (hmono : ∀ w < nVars, distI ds' w ≤ distI ds w)
    (hrel : ∀ ed ∈ edges.take e, distI ds' ed.u ≤ distI ds ed.v + ed.k)
    (hch1 : changed = 1#64 → ∃ ed ∈ edges.take e, ∃ t len dv du,
      Nonempty (Walk edges ed.v t len dv) ∧ du ≤ distI ds ed.u ∧ dv + ed.k < du) :
    (∀ ed ∈ edges.take (e + 1), ed.u < nVars ∧ ed.v < nVars) ∧
    (∀ ed ∈ edges.take (e + 1), distI ds' ed.u ≤ distI ds ed.v + ed.k) ∧
    (changed = 1#64 → ∃ ed ∈ edges.take (e + 1), ∃ t len dv du,
      Nonempty (Walk edges ed.v t len dv) ∧ du ≤ distI ds ed.u ∧ dv + ed.k < du) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ed hed
    rcases (mem_take_succ_iff edges he_lt ed).mp hed with hprev | rfl
    · exact hval ed hprev
    · rw [hed_eq]; exact ⟨hu_lt, hv_lt⟩
  · intro ed hed
    rcases (mem_take_succ_iff edges he_lt ed).mp hed with hprev | rfl
    · exact hrel ed hprev
    · rw [hed_eq]
      show distI ds' u ≤ distI ds v + kW.toInt
      exact Int.le_trans hs_ge (hs_toInt ▸ Int.add_le_add_right (hmono v hv_lt) kW.toInt)
  · intro h1
    obtain ⟨ed, hed, t, len, dv, du, hw, hdu, hlt⟩ := hch1 h1
    exact ⟨ed, (mem_take_succ_iff edges he_lt ed).mpr (Or.inl hed), t, len, dv, du, hw, hdu, hlt⟩

/-! ## 2. WP Proofs (`order_zero`, `order_relax_pass`, `order_check_words`, `order_check_unsat`) -/

private theorem ord_load64 {m : Mem 64} {p a : BitVec 64} {i : Nat}
    {xs : List (BitVec 64)} {R : Mem 64 → Prop} {P : BitVec 64 → Prop}
    (hi : i < xs.length) (hm : (array64 a xs ⋆ R) m)
    (heq : p = a + BitVec.ofNat 64 (8 * i)) (hk : P xs[i]) :
    ∃ v, loadVal m i64 p = some v ∧ P v :=
  ⟨xs[i], heq ▸ loadVal_array64 hi hm, hk⟩

private theorem ord_store64 {m : Mem 64} {p a : BitVec 64} {i : Nat}
    {xs : List (BitVec 64)} (v : BitVec 64) {R : Mem 64 → Prop} {P : Prop}
    (hi : i < xs.length) (hm : (array64 a xs ⋆ R) m)
    (heq : p = a + BitVec.ofNat 64 (8 * i))
    (hk : (array64 a (xs.set i v) ⋆ R) (storeMem m i64 p v) → P) :
    storeOk m i64 p ∧ P := by
  obtain ⟨h1, h2⟩ := store_array64 v hi hm
  rw [← heq] at h1 h2
  exact ⟨h1, hk h2⟩

private theorem ord_addr_mul2_add (p e : BitVec 64) (d : Nat)
    (h2e : 2 * e.toNat + d < 2 ^ 58) :
    (p + (2 * e + BitVec.ofNat 64 d) * 8) =
      p + BitVec.ofNat 64 (8 * (2 * e.toNat + d)) := by
  have h2lt : 2 * e.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_right _ d) h2e) (by decide)
  have h2eq : (2 * e).toNat = 2 * e.toNat := by
    rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt h2lt]
  have hdeq : (2 * e + BitVec.ofNat 64 d).toNat = 2 * e.toNat + d := by
    rw [BitVec.toNat_add, h2eq,
      Common.toNat_ofNat_lt64
        (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_left d _) h2e) (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans h2e (by decide))]
  exact Common.addr_mul8 p (2 * e + BitVec.ofNat 64 d) (2 * e.toNat + d) hdeq

private theorem ord_sep_assoc_r {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m := sep_cast h (by ac_rfl)

private theorem ord_sep_swap {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ R) m) : (B ⋆ (A ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem ord_sep_unswap {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ R)) m) : (A ⋆ B ⋆ R) m := sep_cast h (by ac_rfl)

/-- `order_zero` satisfies `orderZeroSpec`. -/
theorem order_zero_wp (Γ : Env) :
    ∀ xs m Q X, orderZeroSpec xs m Q X → Func.wp Γ order_zero_body xs m Q X := by
  rintro ⟨dist, n, ⟨⟩⟩ mem Q X ⟨ds, R, hm, hlen, hfit, hQ⟩
  unfold Func.wp order_zero_body
  wp_unfold
  refine wp_loop_inv (ts := [i64])
    (fun (i, ()) ml => ∃ ds' : List (BitVec 64),
      ds'.length = ds.length ∧ i.toNat ≤ n.toNat ∧
      (∀ j < i.toNat, ds'.getD j 0#64 = 0#64) ∧
      (array64 dist ds' ⋆ R) ml)
    (fun (i, ()) _ => n.toNat - i.toNat) (fun J hJ => ?_) (fun J (i, ()) ml hi ih => ?_)
  · wp_unfold
    exact hJ (0#64, ()) mem ⟨ds, rfl, Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _), hm⟩
  · rcases hi with ⟨ds', hdl, hil, hzero, hml⟩
    dsimp only [Blocks.get_here]; wp_unfold
    refine ⟨fun hc => ?_, fun hge => ?_⟩
    · have hlt_i : i.toNat < n.toNat := BitVec.ult_iff_toNat_lt.mp hc
      have hi1 : (i + 1).toNat = i.toNat + 1 :=
        Common.bv64_add1_toNat i (Nat.lt_of_le_of_lt hlt_i (Nat.lt_trans
          (Nat.lt_of_le_of_lt hlen hfit) (by decide : 2 ^ 60 < 2 ^ 64)))
      have hlt : i.toNat < ds'.length := hdl ▸ Nat.lt_of_lt_of_le hlt_i hlen
      refine ord_store64 0#64 hlt hml (Common.addr_mul8 dist i i.toNat rfl) fun hm' => ?_
      refine ih (i + 1, ()) _ (order_sub_succ_lt hlt_i hi1)
        ⟨ds'.set i.toNat 0#64, (List.length_set ..).trans hdl, hi1 ▸ hlt_i, fun j hj => ?_, hm'⟩
      rw [hi1] at hj
      by_cases heq : j = i.toNat
      · subst heq; exact Common.getD_set_self ds' i.toNat 0#64 0#64 hlt
      · rw [Common.getD_set_ne ds' i.toNat j 0#64 0#64 heq]
        exact hzero j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) heq)
    · have hge' : n.toNat ≤ i.toNat := Nat.le_of_not_lt fun h =>
        Bool.false_ne_true (hge.symm.trans (BitVec.ult_iff_toNat_lt.mpr h))
      exact hQ ds' ml hdl (fun j hj => hzero j (Nat.lt_of_lt_of_le hj hge')) hml

/-- `order_relax_pass` satisfies `orderRelaxPassSpec`. -/
theorem order_relax_pass_wp (Γ : Env) :
    ∀ xs m Q X, orderRelaxPassSpec xs m Q X → Func.wp Γ order_relax_pass_body xs m Q X := by
  rintro ⟨edgesPtr, nVars, nEdges, distPtr, ⟨⟩⟩ mem Q X
    ⟨es, ds, R, hm, hesl, hnv, hefit, _hdfit, _hnv32, hall, hQ⟩
  let edges := decodeEdges es 0 nEdges.toNat
  have hedLen : edges.length = nEdges.toNat := decodeEdges_length es 0 nEdges.toNat
  unfold Func.wp order_relax_pass_body
  wp_unfold
  refine wp_loop_inv (ts := [i64, i64])
    (fun (changed, e, ()) ml => ∃ ds' : List (BitVec 64),
      ds'.length = ds.length ∧ e.toNat ≤ nEdges.toNat ∧
      (array64 edgesPtr es ⋆ array64 distPtr ds' ⋆ R) ml ∧
      (∀ ed ∈ edges.take e.toNat, ed.u < nVars.toNat ∧ ed.v < nVars.toNat) ∧
      AllWalks edges nVars.toNat ds' ∧
      (∀ u < nVars.toNat, distI ds' u ≤ distI ds u) ∧
      (∀ ed ∈ edges.take e.toNat, distI ds' ed.u ≤ distI ds ed.v + ed.k) ∧
      (changed = 0#64 ∨ changed = 1#64) ∧
      (changed = 1#64 → ∃ ed ∈ edges.take e.toNat, ∃ t len dv du,
        Nonempty (Walk edges ed.v t len dv) ∧ du ≤ distI ds ed.u ∧ dv + ed.k < du))
    (fun (_, e, ()) _ => nEdges.toNat - e.toNat) (fun J hJ => ?_)
    (fun J (changed, e, ()) ml hi ih => ?_)
  · wp_unfold
    exact hJ (0#64, 0#64, ()) mem
      ⟨ds, rfl, Nat.zero_le _, hm,
        fun _ h => by
          rw [show (0#64 : BitVec 64).toNat = 0 from rfl, List.take_zero] at h
          exact absurd h List.not_mem_nil,
        hall, fun _ _ => Int.le_refl _,
        fun _ h => by
          rw [show (0#64 : BitVec 64).toNat = 0 from rfl, List.take_zero] at h
          exact absurd h List.not_mem_nil,
        Or.inl rfl, fun h => absurd h (by decide)⟩
  · rcases hi with ⟨ds', hdl, hel, hml, hval, hall', hmono, hrel, hch, hch1⟩
    have hfail2 : Q (2#64, ()) ml := hQ 2#64 ds' ml hdl hml (fun h => absurd h (by decide))
    dsimp only [Blocks.get_here]; wp_unfold
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · have hlt_e : e.toNat < nEdges.toNat := BitVec.ult_iff_toNat_lt.mp hlt
      obtain ⟨he1, hel1, h2e, h2e1⟩ := order_edge_bounds hesl hefit hlt_e
      have he_lt : e.toNat < edges.length := hedLen ▸ hlt_e
      have h2e_58 : 2 * e.toNat + 0 < 2 ^ 58 := Nat.lt_trans h2e hefit
      have h2e1_58 : 2 * e.toNat + 1 < 2 ^ 58 := Nat.lt_trans h2e1 hefit
      refine ord_load64 h2e (ord_sep_assoc_r hml)
        (by
          have h0 := ord_addr_mul2_add edgesPtr e 0 h2e_58
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h0
          exact h0) ?_
      refine ⟨fun _ => hfail2, fun hc_u => ⟨fun _ => hfail2, fun hc_v => ?_⟩⟩
      have hc_u' : ¬ nVars.toNat ≤ (es[2 * e.toNat]'h2e &&& 4294967295#64).toNat := by
        simpa [BitVec.ule] using hc_u
      have hc_v' : ¬ nVars.toNat ≤ (es[2 * e.toNat]'h2e >>> (32 : BitVec 64)).toNat := by
        simpa [BitVec.ule] using hc_v
      obtain ⟨hu_lt, hv_lt, hu_ds', hv_ds', hed_eq⟩ :=
        order_relax_edge_info hnv hdl hlt_e h2e h2e1 hc_u' hc_v'
      let uvW := es[2 * e.toNat]'h2e
      let kW := es[2 * e.toNat + 1]'h2e1
      let u := uvW.toNat % 2 ^ 32
      let v := uvW.toNat / 2 ^ 32
      have huv_u : (uvW &&& 4294967295#64).toNat = u := bv_and_mask32 uvW
      have huv_v : (uvW >>> (32 : BitVec 64)).toNat = v := bv_shr32 uvW
      refine ord_load64 h2e1 (ord_sep_assoc_r hml) (ord_addr_mul2_add edgesPtr e 1 h2e1_58) ?_
      refine ord_load64 hv_ds' (ord_sep_swap hml)
        (Common.addr_mul8 distPtr (uvW >>> (32 : BitVec 64)) v huv_v) ?_
      refine ord_load64 hu_ds' (ord_sep_swap hml)
        (Common.addr_mul8 distPtr (uvW &&& 4294967295#64) u huv_u) ?_
      refine ⟨fun _ => hfail2, fun hnov => ?_⟩
      let s := ds'[v]'hv_ds' + kW
      have hnov' : (((ds'[v]'hv_ds' ^^^ s) &&& (kW ^^^ s)) >>> (63 : BitVec 64)) = 0#64 := by
        simpa [s] using hnov
      have hs_toInt : s.toInt = distI ds' v + kW.toInt := by
        rw [distI, ← getElem_getD0 ds' v hv_ds']
        exact toInt_add_of_no_ov (ds'[v]'hv_ds') kW hnov'
      refine Common.gc_wp_join_tup (ts := [i64]) _ _
        (fun (ch', ()) m' => ∃ ds'' : List (BitVec 64),
          ds''.length = ds.length ∧
          (array64 edgesPtr es ⋆ array64 distPtr ds'' ⋆ R) m' ∧
          (∀ ed ∈ edges.take (e + 1).toNat, ed.u < nVars.toNat ∧ ed.v < nVars.toNat) ∧
          AllWalks edges nVars.toNat ds'' ∧
          (∀ u < nVars.toNat, distI ds'' u ≤ distI ds u) ∧
          (∀ ed ∈ edges.take (e + 1).toNat, distI ds'' ed.u ≤ distI ds ed.v + ed.k) ∧
          (ch' = 0#64 ∨ ch' = 1#64) ∧
          (ch' = 1#64 → ∃ ed ∈ edges.take (e + 1).toNat, ∃ t len dv du,
            Nonempty (Walk edges ed.v t len dv) ∧ du ≤ distI ds ed.u ∧ dv + ed.k < du))
        (fun (ch', ()) m' ⟨ds'', hdl'', hm'', hval'', hall'', hmono'', hrel'', hch'', hch1''⟩ => by
          wp_unfold
          exact ih (ch', e + 1, ()) m' (order_sub_succ_lt hlt_e he1)
            ⟨ds'', hdl'', he1 ▸ hel1, hm'', hval'', hall'', hmono'', hrel'', hch'', hch1''⟩)
        (fun Js hJs => ?_)
      wp_unfold
      refine ⟨fun hcmp => ?_, fun hcmp => ?_⟩
      · have hs_lt : s.toInt < distI ds' u := by
          have hcmp' : s.slt (ds'[u]'hu_ds') = true := by simpa [s] using hcmp
          rw [BitVec.slt, decide_eq_true_eq] at hcmp'
          rwa [distI, ← getElem_getD0 ds' u hu_ds']
        refine ord_store64 s hu_ds' (ord_sep_swap hml)
          (Common.addr_mul8 distPtr (uvW &&& 4294967295#64) u huv_u) fun hm' => ?_
        obtain ⟨hval', hall'', hmono', hrel', hch1'⟩ :=
          order_relax_upd_inv he_lt hu_lt hv_lt hu_ds' hed_eq hs_toInt hs_lt
            hval hall' hmono hrel
        exact hJs (1#64, ()) _
          ⟨ds'.set u s, (List.length_set ..).trans hdl, ord_sep_unswap hm',
            he1 ▸ hval', hall'', hmono', he1 ▸ hrel', Or.inr rfl, fun _ => he1 ▸ hch1'⟩
      · have hs_ge : distI ds' u ≤ s.toInt := by
          have hcmp' : s.slt (ds'[u]'hu_ds') = false := by simpa [s] using hcmp
          rw [BitVec.slt, decide_eq_false_iff_not] at hcmp'
          rw [distI, ← getElem_getD0 ds' u hu_ds']
          exact Int.not_lt.mp hcmp'
        obtain ⟨hval', hrel', hch1'⟩ :=
          order_relax_keep_inv he_lt hu_lt hv_lt hed_eq hs_toInt hs_ge
            hval hmono hrel hch1
        exact hJs (changed, ()) ml
          ⟨ds', hdl, hml, he1 ▸ hval', hall', hmono, he1 ▸ hrel', hch, he1 ▸ hch1'⟩
    · have he_eq : e.toNat = nEdges.toNat :=
        Nat.le_antisymm hel (Nat.le_of_not_lt fun h =>
          Bool.false_ne_true (hge.symm.trans (BitVec.ult_iff_toNat_lt.mpr h)))
      have htake : edges.take e.toNat = edges := by
        rw [he_eq, ← hedLen, List.take_length]
      rw [htake] at hval hrel hch1
      exact hQ changed ds' ml hdl hml fun h1 => ⟨hval, hall', hmono, hrel, hch1 h1⟩

private theorem walk_bound_step {edges : List OrdEdge} {nVars r : Nat}
    {ds ds' : List (BitVec 64)}
    (hvalid : ∀ e ∈ edges, e.u < nVars ∧ e.v < nVars)
    (hmono : ∀ u < nVars, distI ds' u ≤ distI ds u)
    (hrel : ∀ e ∈ edges, distI ds' e.u ≤ distI ds e.v + e.k)
    (hprev : ∀ u < nVars, ∀ t len w, len ≤ r → Nonempty (Walk edges u t len w) →
      distI ds u ≤ w) :
    ∀ u < nVars, ∀ t len w, len ≤ r + 1 → Nonempty (Walk edges u t len w) →
      distI ds' u ≤ w := by
  intro u hu t len w hlen ⟨p⟩
  cases p with
  | nil _ =>
    exact Int.le_trans (hmono u hu) (hprev u hu u 0 0 (Nat.zero_le r) ⟨.nil u⟩)
  | @cons _ v _ len' k w' he rest =>
    have hv : v < nVars := (hvalid ⟨u, v, k⟩ he).2
    have h1 := hprev v hv t len' w' (Nat.le_of_succ_le_succ hlen) ⟨rest⟩
    have h2 := hrel ⟨u, v, k⟩ he
    dsimp only at h2
    exact Int.le_trans h2 (Int.add_comm k w' ▸ Int.add_le_add_right h1 k)

private theorem order_rejoin_mem {probPtr workPtr : BitVec 64}
    {pws wws' : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hsplit : array64 probPtr pws =
      (array64 probPtr (pws.take 2) ⋆ array64 (probPtr + BitVec.ofNat 64 (8 * 2)) (pws.drop 2)))
    (hptr2 : probPtr + 2#64 * 8#64 = probPtr + BitVec.ofNat 64 (8 * 2))
    (hm : (array64 probPtr (pws.take 2) ⋆ array64 (probPtr + 2#64 * 8#64) (pws.drop 2) ⋆
      array64 workPtr wws' ⋆ R) m) :
    (array64 probPtr pws ⋆ array64 workPtr wws' ⋆ R) m := by
  rw [hptr2] at hm
  have hm' : ((array64 probPtr (pws.take 2) ⋆
      array64 (probPtr + BitVec.ofNat 64 (8 * 2)) (pws.drop 2)) ⋆
      (array64 workPtr wws' ⋆ R)) m := sep_cast hm (by ac_rfl)
  rw [← hsplit] at hm'
  exact sep_cast hm' (by ac_rfl)

private theorem order_check_words_bounds {plenW wlenW nVarsBv nEdgesBv : BitVec 64}
    {pwsLen wwsLen : Nat}
    (hpl : plenW.toNat = pwsLen) (hwl : wlenW.toNat = wwsLen)
    (hne0 : nVarsBv ≠ 0#64)
    (hnv_le_raw : ¬ (1048576 : BitVec 64).toNat < nVarsBv.toNat)
    (hne_le_raw : ¬ (16777216 : BitVec 64).toNat < nEdgesBv.toNat)
    (hpl_bv : plenW = 2 + 2 * nEdgesBv)
    (hwl_raw : ¬ wlenW.toNat < nVarsBv.toNat) :
    0 < nVarsBv.toNat ∧ nVarsBv.toNat ≤ 0x100000 ∧ nEdgesBv.toNat ≤ 0x1000000 ∧
    pwsLen = 2 + 2 * nEdgesBv.toNat ∧ nVarsBv.toNat ≤ wwsLen ∧
    (nVarsBv - 1#64).toNat = nVarsBv.toNat - 1 := by
  have hnv_pos : 0 < nVarsBv.toNat :=
    Nat.pos_of_ne_zero fun hz => hne0 (BitVec.eq_of_toNat_eq hz)
  have hnv_le : nVarsBv.toNat ≤ 0x100000 := Nat.le_of_not_lt hnv_le_raw
  have hne_le : nEdgesBv.toNat ≤ 0x1000000 := Nat.le_of_not_lt hne_le_raw
  have h2ne_lt : 2 * nEdgesBv.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hne_le) (by decide)
  have h2ne : (2 * nEdgesBv).toNat = 2 * nEdgesBv.toNat := by
    rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt h2ne_lt]
  have hsum_lt : (2 : BitVec 64).toNat + (2 * nEdgesBv).toNat < 2 ^ 64 := by
    rw [h2ne]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hne_le) 2)
      (by decide)
  have hpl_eq : pwsLen = 2 + 2 * nEdgesBv.toNat := by
    have h1 := congrArg BitVec.toNat hpl_bv
    rw [hpl, BitVec.toNat_add, Nat.mod_eq_of_lt hsum_lt, h2ne] at h1
    exact h1
  have hwl_ge : nVarsBv.toNat ≤ wwsLen := hwl ▸ Nat.le_of_not_lt hwl_raw
  have hrounds : (nVarsBv - 1#64).toNat = nVarsBv.toNat - 1 :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr hnv_pos)
  exact ⟨hnv_pos, hnv_le, hne_le, hpl_eq, hwl_ge, hrounds⟩

private theorem order_check_words_witness {pws wws' : List (BitVec 64)}
    {nVarsBv nEdgesBv : BitVec 64}
    (h1eq : nEdgesBv = pws.getD 1 0#64)
    (hpl_eq : pws.length = 2 + 2 * nEdgesBv.toNat)
    (hwl_ge : nVarsBv.toNat ≤ wws'.length)
    (hval : ∀ e ∈ decodeEdges pws 2 nEdgesBv.toNat, e.u < nVarsBv.toNat ∧ e.v < nVarsBv.toNat)
    (hbound : ∀ u < nVarsBv.toNat, ∀ t len w, len ≤ nVarsBv.toNat - 1 →
      Nonempty (Walk (decodeEdges pws 2 nEdgesBv.toNat) u t len w) → distI wws' u ≤ w)
    (hneg : ∃ e ∈ decodeEdges pws 2 nEdgesBv.toNat, ∃ t len dv du,
      Nonempty (Walk (decodeEdges pws 2 nEdgesBv.toNat) e.v t len dv) ∧
      du ≤ distI wws' e.u ∧ dv + e.k < du) :
    OrderUnsatWitness pws := by
  refine ⟨nVarsBv.toNat, nEdgesBv.toNat, wws'.map BitVec.toInt,
    Nat.le_of_eq hpl_eq.symm, by rw [← h1eq], hval, ?_, ?_⟩
  · intro u hu t len w hlen pw
    have hu_w : u < wws'.length := Nat.lt_of_lt_of_le hu hwl_ge
    have hgd : (wws'.map BitVec.toInt).getD u 0 = distI wws' u := by
      simp only [distI, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hu_w, Option.map_some, Option.getD_some]
    rw [hgd]
    exact hbound u hu t len w (Nat.le_pred_of_lt hlen) pw
  · obtain ⟨e, he, t, len, dv, du, hw, hdu, hlt⟩ := hneg
    have hu_w : e.u < wws'.length := Nat.lt_of_lt_of_le (hval e he).1 hwl_ge
    have hgd : (wws'.map BitVec.toInt).getD e.u 0 = distI wws' e.u := by
      simp only [distI, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hu_w, Option.map_some, Option.getD_some]
    exact ⟨e, he, t, len, dv, du, hw, by rw [hgd]; exact hdu, hlt⟩

private theorem order_relax_call {Γ : Env}
    (hRelax : Γ.Has "order_relax_pass" orderRelaxPassSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    {probPtr workPtr nVarsBv nEdgesBv : BitVec 64}
    {pws wws' : List (BitVec 64)} {R : Mem 64 → Prop} {ml : Mem 64}
    (hpfit : pws.length < 2 ^ 58) (hwfit : wws'.length < 2 ^ 58)
    (hpl_eq : pws.length = 2 + 2 * nEdgesBv.toNat)
    (hnv_ge : nVarsBv.toNat ≤ wws'.length) (hnv_le : nVarsBv.toNat ≤ 0x100000)
    (hall' : AllWalks (decodeEdges pws 2 nEdgesBv.toNat) nVarsBv.toNat wws')
    (hm : (array64 probPtr (pws.take 2) ⋆
      array64 (probPtr + 2#64 * 8#64) (pws.drop 2) ⋆ array64 workPtr wws' ⋆ R) ml)
    (hk : ∀ st wws1 m1, wws1.length = wws'.length →
      (array64 probPtr (pws.take 2) ⋆
        array64 (probPtr + 2#64 * 8#64) (pws.drop 2) ⋆ array64 workPtr wws1 ⋆ R) m1 →
      (st = 1#64 →
        (∀ e ∈ decodeEdges pws 2 nEdgesBv.toNat, e.u < nVarsBv.toNat ∧ e.v < nVarsBv.toNat) ∧
        AllWalks (decodeEdges pws 2 nEdgesBv.toNat) nVarsBv.toNat wws1 ∧
        (∀ u < nVarsBv.toNat, distI wws1 u ≤ distI wws' u) ∧
        (∀ e ∈ decodeEdges pws 2 nEdgesBv.toNat, distI wws1 e.u ≤ distI wws' e.v + e.k) ∧
        (∃ e ∈ decodeEdges pws 2 nEdgesBv.toNat, ∃ t len dv du,
          Nonempty (Walk (decodeEdges pws 2 nEdgesBv.toNat) e.v t len dv) ∧
          du ≤ distI wws' e.u ∧ dv + e.k < du)) →
      wp Γ Q X (k (st, ())) m1) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "order_relax_pass"
      (Arg.var (probPtr + 2#64 * 8#64), Arg.var nVarsBv, Arg.var nEdgesBv,
        Arg.var workPtr, ()) k) ml := by
  have hdl : (pws.drop 2).length = 2 * nEdgesBv.toNat := by
    rw [List.length_drop, hpl_eq, Nat.add_sub_cancel_left]
  have hdfit : (pws.drop 2).length < 2 ^ 58 := by
    rw [List.length_drop]; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hpfit
  have hnv32 : nVarsBv.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt hnv_le (by decide)
  have hed_drop : decodeEdges (pws.drop 2) 0 nEdgesBv.toNat = decodeEdges pws 2 nEdgesBv.toNat :=
    decodeEdges_drop pws 2 0 nEdgesBv.toNat
  have hm_in : (array64 (probPtr + 2#64 * 8#64) (pws.drop 2) ⋆ array64 workPtr wws' ⋆
      (array64 probPtr (pws.take 2) ⋆ R)) ml := sep_cast hm (by ac_rfl)
  refine ⟨fun r m1 => ∃ wws1 : List (BitVec 64), wws1.length = wws'.length ∧
      (array64 probPtr (pws.take 2) ⋆
        array64 (probPtr + 2#64 * 8#64) (pws.drop 2) ⋆ array64 workPtr wws1 ⋆ R) m1 ∧
      (r.1 = 1#64 →
        (∀ e ∈ decodeEdges pws 2 nEdgesBv.toNat, e.u < nVarsBv.toNat ∧ e.v < nVarsBv.toNat) ∧
        AllWalks (decodeEdges pws 2 nEdgesBv.toNat) nVarsBv.toNat wws1 ∧
        (∀ u < nVarsBv.toNat, distI wws1 u ≤ distI wws' u) ∧
        (∀ e ∈ decodeEdges pws 2 nEdgesBv.toNat, distI wws1 e.u ≤ distI wws' e.v + e.k) ∧
        (∃ e ∈ decodeEdges pws 2 nEdgesBv.toNat, ∃ t len dv du,
          Nonempty (Walk (decodeEdges pws 2 nEdgesBv.toNat) e.v t len dv) ∧
          du ≤ distI wws' e.u ∧ dv + e.k < du)),
    X, ?_, fun ⟨st, ⟨⟩⟩ m1 ⟨wws1, hwl1, hm1, hst⟩ => hk st wws1 m1 hwl1 hm1 hst,
    fun _ _ _ _ h => h⟩
  exact hRelax _ ml _ X ⟨pws.drop 2, wws', _, hm_in, hdl, hnv_ge, hdfit, hwfit, hnv32,
    hed_drop ▸ hall', fun rc wws1 m1 hwl1 hm1 hrc => ⟨wws1, hwl1, sep_cast hm1 (by ac_rfl),
      fun h1 => hed_drop ▸ hrc h1⟩⟩

/-- `order_check_words` satisfies `orderCheckWordsSpec`. -/
theorem order_check_words_wp (Γ : Env)
    (hZero : Γ.Has "order_zero" orderZeroSpec)
    (hRelax : Γ.Has "order_relax_pass" orderRelaxPassSpec) :
    ∀ xs m Q X, orderCheckWordsSpec xs m Q X → Func.wp Γ order_check_words_body xs m Q X := by
  rintro ⟨probPtr, plenW, workPtr, wlenW, ⟨⟩⟩ mem Q X
    ⟨pws, wws, R, hm, hpl, hwl, hpfit, hwfit, hQ⟩
  have hret0 : Q (0#64, ()) mem := hQ 0#64 wws mem rfl hm (fun h => absurd h (by decide))
  unfold Func.wp order_check_words_body
  wp_unfold
  refine ⟨fun _ => hret0, fun hp2_ok => ?_⟩
  have hlen2 : 2 ≤ pws.length := by
    have : ¬ plenW.toNat < (2 : BitVec 64).toNat := by simpa [BitVec.ult] using hp2_ok
    exact hpl ▸ Nat.le_of_not_lt this
  have h0lt : 0 < pws.length := Nat.lt_of_lt_of_le (by decide) hlen2
  have h1lt : 1 < pws.length := Nat.lt_of_lt_of_le (by decide) hlen2
  have hm_p : (array64 probPtr pws ⋆ (array64 workPtr wws ⋆ R)) mem := sep_cast hm (by ac_rfl)
  have hld0 : loadVal mem i64 (probPtr + 0 * 8) = some (pws[0]'h0lt) := by
    rw [Common.addr_mul8 probPtr 0 0 rfl]; exact loadVal_array64 h0lt hm_p
  have hld1 : loadVal mem i64 (probPtr + 1 * 8) = some (pws[1]'h1lt) := by
    rw [Common.addr_mul8 probPtr 1 1 rfl]; exact loadVal_array64 h1lt hm_p
  let nVarsBv : BitVec 64 := pws[0]'h0lt >>> (32 : BitVec 64)
  let nEdgesBv : BitVec 64 := pws[1]'h1lt
  have h1eq : nEdgesBv = pws.getD 1 0#64 := getElem_getD0 pws 1 h1lt
  refine ⟨pws[0]'h0lt, hld0, fun _ => hret0, fun _ => ⟨pws[1]'h1lt, hld1,
    fun _ => hret0, fun hne0 => ⟨fun _ => hret0, fun hnv_ok => ⟨fun _ => hret0,
    fun hne_ok => ⟨fun _ => hret0, fun hpl_ok => ⟨fun _ => hret0, fun hwl_ok => ?_⟩⟩⟩⟩⟩⟩
  have hnv_le_raw : ¬ (1048576 : BitVec 64).toNat < nVarsBv.toNat := by
    simpa [BitVec.ult, nVarsBv] using hnv_ok
  have hne_le_raw : ¬ (16777216 : BitVec 64).toNat < nEdgesBv.toNat := by
    simpa [BitVec.ult, nEdgesBv] using hne_ok
  have hpl_bv : plenW = 2 + 2 * nEdgesBv := hpl_ok
  have hwl_raw : ¬ wlenW.toNat < nVarsBv.toNat := by simpa [BitVec.ult, nVarsBv] using hwl_ok
  obtain ⟨hnv_pos, hnv_le, hne_le, hpl_eq, hwl_ge, hrounds⟩ :=
    order_check_words_bounds hpl hwl hne0 hnv_le_raw hne_le_raw hpl_bv hwl_raw
  have hsplit := array64_split probPtr pws 2 hlen2
    (Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.le_of_lt hpfit)) (by decide))
  have hptr2 : probPtr + 2#64 * 8#64 = probPtr + BitVec.ofNat 64 (8 * 2) :=
    Common.addr_mul8 probPtr 2#64 2 rfl
  let edges := decodeEdges pws 2 nEdgesBv.toNat
  refine ⟨fun _ m0 => ∃ wws0 : List (BitVec 64), wws0.length = wws.length ∧
      (∀ i < nVarsBv.toNat, wws0.getD i 0#64 = 0#64) ∧
      (array64 workPtr wws0 ⋆ (array64 probPtr pws ⋆ R)) m0,
    X, ?_, ?_, fun _ _ _ _ h => h⟩
  · exact hZero _ mem _ X ⟨wws, _, sep_cast hm (by ac_rfl), hwl_ge,
      Nat.lt_trans hwfit (by decide), fun wws0 m0 hwl0 hz0 hm0 => ⟨wws0, hwl0, hz0, hm0⟩⟩
  · rintro ⟨⟩ m0 ⟨wws0, hwl0, hzero0, hm0⟩
    have hm0_split : (array64 probPtr (pws.take 2) ⋆
        array64 (probPtr + 2#64 * 8#64) (pws.drop 2) ⋆ array64 workPtr wws0 ⋆ R) m0 := by
      have hm0' : (array64 probPtr pws ⋆ (array64 workPtr wws0 ⋆ R)) m0 :=
        sep_cast hm0 (by ac_rfl)
      rw [hsplit] at hm0'
      rw [hptr2]
      exact sep_cast hm0' (by ac_rfl)
    have hall0 : AllWalks edges nVarsBv.toNat wws0 := fun u hu =>
      ⟨u, 0, by rw [distI, hzero0 u hu]; exact ⟨.nil u⟩⟩
    have hbound0 : ∀ u < nVarsBv.toNat, ∀ t len w, len ≤ 0 →
        Nonempty (Walk edges u t len w) → distI wws0 u ≤ w := by
      intro u hu t len w hlen ⟨p⟩
      cases p with
      | nil _ => rw [distI, hzero0 u hu]; exact Int.le_refl 0
      | cons _ _ => exact absurd hlen (Nat.not_le_of_gt (Nat.zero_lt_succ _))
    let rounds := nVarsBv - 1#64
    wp_unfold
    refine wp_loop_inv (ts := [i64])
      (fun (r, ()) ml => ∃ wws' : List (BitVec 64),
        wws'.length = wws.length ∧ r.toNat ≤ rounds.toNat ∧
        (array64 probPtr (pws.take 2) ⋆
          array64 (probPtr + 2#64 * 8#64) (pws.drop 2) ⋆ array64 workPtr wws' ⋆ R) ml ∧
        AllWalks edges nVarsBv.toNat wws' ∧
        (∀ u < nVarsBv.toNat, ∀ t len w, len ≤ r.toNat →
          Nonempty (Walk edges u t len w) → distI wws' u ≤ w))
      (fun (r, ()) _ => rounds.toNat - r.toNat) (fun J hJ => ?_)
      (fun J (r, ()) ml hi ih => ?_)
    · wp_unfold
      exact hJ (0#64, ()) m0 ⟨wws0, hwl0, Nat.zero_le _, hm0_split, hall0, hbound0⟩
    · rcases hi with ⟨wws', hwl', hrl, hml, hall', hbound'⟩
      have hwfit' : wws'.length < 2 ^ 58 := hwl' ▸ hwfit
      have hnv_ge' : nVarsBv.toNat ≤ wws'.length := hwl' ▸ hwl_ge
      dsimp only [Blocks.get_here]; wp_unfold
      refine ⟨fun hlt => ?_, fun hge => ?_⟩
      · have hr_lt : r.toNat < rounds.toNat := BitVec.ult_iff_toNat_lt.mp hlt
        have hr1 : (r + 1).toNat = r.toNat + 1 :=
          Common.bv64_add1_toNat r (Nat.lt_of_le_of_lt hr_lt (Nat.lt_of_le_of_lt
            (hrounds ▸ Nat.sub_le _ _) (Nat.lt_of_le_of_lt hnv_le (by decide : 0x100000 < 2 ^ 64))))
        refine order_relax_call hRelax hpfit hwfit' hpl_eq hnv_ge' hnv_le hall' hml
          fun st wws1 m1 hwl1 hm1 hst => ?_
        wp_unfold
        refine ⟨fun _ => hQ 0#64 wws1 m1 (hwl1.trans hwl')
            (order_rejoin_mem hsplit hptr2 hm1) (fun h => absurd h (by decide)),
          fun hst1 => ?_⟩
        obtain ⟨hval, hall1, hmono1, hrel1, _⟩ := hst hst1
        refine ih (r + 1, ()) m1 (order_sub_succ_lt hr_lt hr1)
          ⟨wws1, hwl1.trans hwl', hr1 ▸ hr_lt, hm1, hall1, ?_⟩
        rw [hr1]
        exact walk_bound_step hval hmono1 hrel1 hbound'
      · have hr_ge : rounds.toNat ≤ r.toNat := Nat.le_of_not_lt fun h =>
          Bool.false_ne_true (hge.symm.trans (BitVec.ult_iff_toNat_lt.mpr h))
        have hr_eq : r.toNat = nVarsBv.toNat - 1 :=
          Nat.le_antisymm (hrounds ▸ hrl) (hrounds ▸ hr_ge)
        refine order_relax_call hRelax hpfit hwfit' hpl_eq hnv_ge' hnv_le hall' hml
          fun fin wws2 m2 hwl2 hm2 hfin => ?_
        wp_unfold
        refine ⟨fun hfin1 => ?_, fun _ => hQ 0#64 wws2 m2 (hwl2.trans hwl')
            (order_rejoin_mem hsplit hptr2 hm2) (fun h => absurd h (by decide))⟩
        obtain ⟨hval, _, _, _, hneg⟩ := hfin hfin1
        refine hQ 1#64 wws2 m2 (hwl2.trans hwl') (order_rejoin_mem hsplit hptr2 hm2) fun _ =>
          order_check_words_witness h1eq hpl_eq hnv_ge' hval (hr_eq ▸ hbound') hneg

/-- `order_check_unsat_bytes` satisfies `orderCheckBytesSpec`. -/
public theorem order_check_unsat_bytes_wp (Γ : Env)
    (hWords : Γ.Has "order_check_words" orderCheckWordsSpec) :
    ∀ xs m Q X, orderCheckBytesSpec xs m Q X →
      Func.wp Γ order_check_unsat_bytes_body xs m Q X := by
  rintro ⟨probPtr, probLen, auxPtr, auxLen, workPtr, workLen, ⟨⟩⟩ mem Q X
    ⟨pb, ab, wb, R, hm, hpl, hal, hwl, hpb, hab, hwb, hQ⟩
  let wn := wb.length / 8
  have hwn_le : 8 * wn ≤ wb.length := Nat.mul_div_le wb.length 8
  have hwb64 : wb.length ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_trans hwb (by decide : 2 ^ 60 < 2 ^ 64))
  rw [Common.bytes_split_at workPtr wb (8 * wn) hwn_le hwb64] at hm
  unfold Func.wp order_check_unsat_bytes_body
  wp_unfold
  refine ⟨fun _ => ?_, fun hp8_ok => ?_⟩
  · have hm0 : (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb ⋆ R) mem := by
      rw [Common.bytes_split_at workPtr wb (8 * wn) hwn_le hwb64]; exact hm
    exact hQ 0#64 wb mem rfl hm0 (fun h => absurd h (by decide))
  · have hp8 := Common.toNat_mod8_of_and7 probLen hp8_ok
    have hpb_div : pb.length = 8 * (pb.length / 8) :=
      (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (hpl ▸ hp8))).symm
    obtain ⟨pws, hpws, hpbEq⟩ := exists_words (pb.length / 8) pb hpb_div
    have htk_len : (wb.take (8 * wn)).length = 8 * wn := List.length_take_of_le hwn_le
    obtain ⟨wws, hwws, hwbEq⟩ := exists_words wn (wb.take (8 * wn)) htk_len
    have hpws_fit : pws.length < 2 ^ 58 := by
      rw [hpws]; exact Nat.div_lt_of_lt_mul (Nat.lt_trans hpb (by decide : 2 ^ 60 < 2 ^ 58 * 8))
    have hwws_fit : wws.length < 2 ^ 58 := by
      rw [hwws]; exact Nat.div_lt_of_lt_mul (Nat.lt_trans hwb (by decide : 2 ^ 60 < 2 ^ 58 * 8))
    have hpws_64 : 8 * pws.length ≤ 2 ^ 64 :=
      Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.le_of_lt hpws_fit)) (by decide)
    have hwws_64 : 8 * wws.length ≤ 2 ^ 64 :=
      Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.le_of_lt hwws_fit)) (by decide)
    have hm' : (array64 probPtr pws ⋆ array64 workPtr wws ⋆
        (bytes auxPtr ab ⋆ bytes (workPtr + BitVec.ofNat 64 (8 * wn))
          (wb.drop (8 * wn)) ⋆ R)) mem := by
      rw [array64_eq_bytes probPtr pws hpws_64, array64_eq_bytes workPtr wws hwws_64, hpbEq, hwbEq]
      exact sep_cast hm (by ac_rfl)
    refine ⟨fun r m' => ∃ wws' : List (BitVec 64), wws'.length = wn ∧
        (array64 probPtr pws ⋆ array64 workPtr wws' ⋆
          (bytes auxPtr ab ⋆ bytes (workPtr + BitVec.ofNat 64 (8 * wn))
            (wb.drop (8 * wn)) ⋆ R)) m' ∧
        (r.1 = 1#64 → OrderUnsatWitness pws),
      X, ?_, ?_, fun _ _ _ _ h => h⟩
    · exact hWords _ mem _ X ⟨pws, wws, _, hm',
        by dsimp only [Arg.val]; rw [toNat_shr3, hpl, hpws],
        by dsimp only [Arg.val]; rw [toNat_shr3, hwl, hwws],
        hpws_fit, hwws_fit, fun rc wws' m' hwl' hm_out hrc => ⟨wws', hwl'.trans hwws, hm_out, hrc⟩⟩
    · rintro ⟨rc, ⟨⟩⟩ m' ⟨wws', hwl', hm_out, hrc⟩
      wp_unfold
      let wb' := bytes64 wws' ++ wb.drop (8 * wn)
      have hlen_w : (bytes64 wws').length = 8 * wn := by rw [bytes64_length_eq, hwl']
      have hwb'len : wb'.length = wb.length := by
        rw [List.length_append, hlen_w, List.length_drop, Nat.add_sub_cancel' hwn_le]
      have hm_out' : (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb' ⋆ R) m' := by
        have hsp := Common.bytes_split_at workPtr wb' (8 * wn)
          (hwb'len ▸ hwn_le) (hwb'len ▸ hwb64)
        have htk : wb'.take (8 * wn) = bytes64 wws' := by
          dsimp only [wb']; rw [← hlen_w, List.take_left]
        have hdr : wb'.drop (8 * wn) = wb.drop (8 * wn) := by
          dsimp only [wb']; rw [← hlen_w, List.drop_left]
        rw [hsp, htk, hdr]
        rw [array64_eq_bytes probPtr pws hpws_64,
          array64_eq_bytes workPtr wws' (hwl' ▸ hwws ▸ hwws_64), hpbEq] at hm_out
        exact sep_cast hm_out (by ac_rfl)
      exact hQ rc wb' m' hwb'len hm_out' fun h1 => ⟨pws, hpbEq, hrc h1⟩

/-! ## 3. Verified Module (`orderModule_ok`) -/

private theorem ordC0_module_acyclic : ordC0_module.checkAcyclic = true := by t_kernel_rfl

/-- Every function in `ordC0_module` is well-formed and satisfies its contract in `orderEnv`. -/
public theorem orderModule_ok : ModuleOk orderEnv ordC0_module := by
  refine Module.moduleOk_of_checkAcyclic ordC0_module_acyclic (fun fn hfn => ?_)
    (fun fn hfn => ?_)
  · simp only [ordC0_module, ordC0_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl
    · exact order_zero_wf
    · exact order_relax_pass_wf
    · exact order_check_words_wf
    · exact order_check_unsat_bytes_wf
  · simp only [ordC0_module, ordC0_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl
    · exact order_zero_wp orderEnv
    · exact order_relax_pass_wp orderEnv
    · exact order_check_words_wp orderEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact order_check_unsat_bytes_wp orderEnv (fun _ _ _ _ h => h)

end LeanQbe.T.Examples.GrindCheckers.Linarith
