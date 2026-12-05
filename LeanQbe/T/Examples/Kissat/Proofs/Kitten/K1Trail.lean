/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten.Base
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.InternalBase
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Mem
import LeanQbe.T.Logic.Arith

/-!
# Shared `KittenInv` / Trail / Semantic-Entailment / `kittenTailEq` Lemmas (`Proofs.Kitten.K1Trail`)

Pure `FullMem`-free invariant, trail, semantic entailment, and `kittenTailEq` preservation lemmas
for K1 (`0` `Proof.*` imports, `0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-! ## 1. List & `Nodup` Helpers -/

public theorem k1_list_nodup_getElem_inj {α : Type} {xs : List α} (hnd : xs.Nodup)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (hij : xs[i] = xs[j]) :
    i = j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x tl ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hnd_tl⟩
    cases i <;> cases j
    · rfl
    · exfalso; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hij
      exact hnot (hij ▸ List.getElem_mem (by simp at hj; omega))
    · exfalso; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hij
      exact hnot (hij ▸ List.getElem_mem (by simp at hi; omega))
    · simp only [List.getElem_cons_succ] at hij
      exact congrArg Nat.succ (ih hnd_tl (by simp at hi; omega) (by simp at hj; omega) hij)

private theorem k1_count_set_eq {α : Type} [BEq α] [LawfulBEq α] (xs : List α) {i : Nat}
    (hi : i < xs.length) (v a : α) :
    (xs.set i v).count a + (if xs[i] == a then 1 else 0) =
      xs.count a + (if v == a then 1 else 0) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x tl ih => cases i with
    | zero =>
      simp only [List.set_cons_zero, List.count_cons, List.getElem_cons_zero]
      by_cases hxa : x == a <;> by_cases hva : v == a <;> simp [hxa, hva] <;> omega
    | succ j =>
      simp only [List.set_cons_succ, List.count_cons, List.getElem_cons_succ]
      have h := ih (by simp at hi; omega)
      omega

private theorem k1_nodup_not_mem_erase {α : Type} [DecidableEq α] :
    ∀ {xs : List α} {m : α}, xs.Nodup → m ∉ xs.erase m
  | [], _, _ => by simp
  | x :: xs, m, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.erase_cons]; split
    · next he => have : x = m := beq_iff_eq.mp he; subst this; exact hnd.1
    · next hne =>
      rw [List.mem_cons]; rintro (rfl | hm)
      · simp at hne
      · exact k1_nodup_not_mem_erase hnd.2 hm

private theorem k1_nodup_subset_length {n : Nat} :
    ∀ {xs : List Nat}, xs.Nodup → (∀ x ∈ xs, x < n) → xs.length ≤ n := by
  induction n with
  | zero =>
    intro xs _ hlt; cases xs with
    | nil => exact Nat.zero_le 0
    | cons x _ => exfalso; exact Nat.not_lt_zero x (hlt x List.mem_cons_self)
  | succ m ih =>
    intro xs hnd hlt
    by_cases hm : m ∈ xs
    · have hnd' : (xs.erase m).Nodup := hnd.erase m
      have hlt' : ∀ x ∈ xs.erase m, x < m := fun x hx => by
        have hne : x ≠ m := fun heq => by subst heq; exact k1_nodup_not_mem_erase hnd hx
        have hx_xs := List.mem_of_mem_erase hx
        have hxm := hlt x hx_xs
        omega
      have hlen := ih hnd' hlt'
      have hle : xs.length ≤ (xs.erase m).length + 1 := by
        rw [List.length_erase_of_mem hm]; cases xs <;> simp_all <;> omega
      omega
    · exact Nat.le_trans (ih hnd fun x hx => by
        have h1 := hlt x hx; have hne : x ≠ m := fun heq => hm (heq ▸ hx); omega) (Nat.le_succ m)

public theorem k1_nodup_mem_of_length_ge {n : Nat} {xs : List Nat} (hnd : xs.Nodup)
    (hlt : ∀ x ∈ xs, x < n) (hlen : n ≤ xs.length) {v : Nat} (hv : v < n) : v ∈ xs := by
  by_cases hmem : v ∈ xs
  · exact hmem
  · exfalso
    have hle := k1_nodup_subset_length (List.nodup_cons.mpr ⟨hmem, hnd⟩) fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hv
      · exact hlt x hx'
    simp at hle; omega

public theorem k1_list_flatten_set_perm {α : Type} (xs : List (List α)) {i : Nat}
    (hi : i < xs.length) (a : α) :
    (xs.set i (a :: xs[i])).flatten.Perm (a :: xs.flatten) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x tl ih =>
    cases i with
    | zero => simp
    | succ i' =>
      simp only [List.set_cons_succ, List.flatten_cons, List.getElem_cons_succ]
      exact (List.Perm.append_left x (ih (by simp at hi; omega))).trans List.perm_middle

/-! ## 2. Semantic Entailment & `KittenInv` Field Helpers -/

public theorem kittenSemEntails_mono {P P' : (Nat → Bool) → Prop} {cl : List Nat}
    (himp : ∀ β, P' β → P β) (h : kittenSemEntails P cl) : kittenSemEntails P' cl :=
  fun β hβ => h β (himp β hβ)

public theorem kittenSemEntails_subset {P : (Nat → Bool) → Prop} {c1 c2 : List Nat}
    (hsub : ∀ l ∈ c1, l ∈ c2) (h : kittenSemEntails P c1) : kittenSemEntails P c2 := fun β hβ => by
  obtain ⟨l, hl, hs⟩ := (clause_sat_cnfClause_iff β c1).mp (h β hβ)
  exact (clause_sat_cnfClause_iff β c2).mpr ⟨l, hsub l hl, hs⟩

public theorem kittenSemEntails_perm {P : (Nat → Bool) → Prop} {c1 c2 : List Nat}
    (hp : c1.Perm c2) (h : kittenSemEntails P c1) : kittenSemEntails P c2 :=
  kittenSemEntails_subset (fun _ hl => hp.mem_iff.mp hl) h

public theorem kittenSemEntails_unsat_of_nil {P : (Nat → Bool) → Prop}
    (h : kittenSemEntails P []) : ∀ β, ¬ P β := fun β hβ => by
  obtain ⟨_, hm, _⟩ := (clause_sat_cnfClause_iff β []).mp (h β hβ); cases hm

public theorem kittenSemEntails_unit_of_falsified {P : (Nat → Bool) → Prop} {c : List Nat} {u : Nat}
    (hc : kittenSemEntails P c)
    (hoth : ∀ x ∈ c, x ≠ u → kittenSemEntails P [x ^^^ 1]) :
    kittenSemEntails P [u] := fun β hβ => by
  obtain ⟨x, hx, hxs⟩ := (clause_sat_cnfClause_iff β c).mp (hc β hβ)
  by_cases hxu : x = u
  · rw [hxu] at hxs; exact (sat_cnfClause_singleton β u).mpr hxs
  · have hneg := hoth x hx hxu β hβ
    exact absurd ((sat_cnfClause_singleton β x).mpr hxs)
      ((sat_cnfClause_litNeg_iff β x).mp hneg)

public theorem kittenSemEntails_unsat_of_falsified {P : (Nat → Bool) → Prop} {c : List Nat}
    (hc : kittenSemEntails P c) (hfals : ∀ x ∈ c, kittenSemEntails P [x ^^^ 1]) :
    ∀ β, ¬ P β := fun β hβ => by
  obtain ⟨x, hx, hxs⟩ := (clause_sat_cnfClause_iff β c).mp (hc β hβ)
  exact (sat_cnfClause_litNeg_iff β x).mp (hfals x hx β hβ) ((sat_cnfClause_singleton β x).mpr hxs)

public theorem kittenSemEntails_resolve {P : (Nat → Bool) → Prop} {p : Nat}
    {c1 c2 res : List Nat}
    (h1 : kittenSemEntails P c1) (h2 : kittenSemEntails P c2)
    (hr1 : ∀ l ∈ c1, l ≠ p → l ∈ res) (hr2 : ∀ l ∈ c2, l ≠ p ^^^ 1 → l ∈ res) :
    kittenSemEntails P res := fun β hβ => by
  obtain ⟨l1, hm1, hs1⟩ := (clause_sat_cnfClause_iff β c1).mp (h1 β hβ)
  by_cases h1p : l1 = p
  · subst h1p
    obtain ⟨l2, hm2, hs2⟩ := (clause_sat_cnfClause_iff β c2).mp (h2 β hβ)
    by_cases h2p : l2 = l1 ^^^ 1
    · rw [h2p] at hs2
      exact absurd ((sat_cnfClause_singleton β l1).mpr hs1)
        ((sat_cnfClause_litNeg_iff β l1).mp ((sat_cnfClause_singleton β (litNeg l1)).mpr hs2))
    · exact (clause_sat_cnfClause_iff β res).mpr ⟨l2, hr2 l2 hm2 h2p, hs2⟩
  · exact (clause_sat_cnfClause_iff β res).mpr ⟨l1, hr1 l1 hm1 h1p, hs1⟩

public theorem kittenInv_sub_eq_of_mv {E : KittenSub} {ks : KittenState}
    (hE : E.Valid) (hmv : ks.max_v = E.mv32) : kittenSubOf E.cap ks.max_v.toNat = E := by
  rw [hmv, kittenSub_mv32_toNat hE]; exact kittenSubOf_eq hE

public theorem kittenInv_shapes_at {E : KittenSub} {P : (Nat → Bool) → Prop} {ks : KittenState}
    (hE : E.Valid) (h : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32) : ks.ShapesOk E := by
  have hs := h.shapes; rwa [kittenInv_sub_eq_of_mv hE hmv] at hs

public theorem kittenInv_clauses_at {E : KittenSub} {P : (Nat → Bool) → Prop} {ks : KittenState}
    (hE : E.Valid) (h : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32) :
    KittenClausesOk E P ks := by
  have hc := h.clauses; rwa [kittenInv_sub_eq_of_mv hE hmv] at hc

public theorem kittenInv_of_sub {E : KittenSub} {P : (Nat → Bool) → Prop} {ks : KittenState}
    (hE : E.Valid) (hsh : ks.ShapesOk E) (hcl : KittenClausesOk E P ks) (hw : KittenWatchesOk ks)
    (ha : KittenBaseAssignOk P ks) (hr : KittenReasonOk ks) : KittenInv E.cap P ks := by
  have htn : ks.max_v.toNat = E.effV := by
    rw [hcl.max_v_eq]; exact kittenSub_mv32_toNat hE
  have hsub : kittenSubOf E.cap ks.max_v.toNat = E := by rw [htn]; exact kittenSubOf_eq hE
  exact ⟨htn ▸ hE.2, by rw [hsub]; exact hsh, by rw [hsub]; exact hcl, hw, ha, hr⟩

public theorem kittenTrailSynced_cast {ks ks' : KittenState} (hs : KittenTrailSynced ks)
    (h_te : ks'.trl_end = ks.trl_end := by rfl)
    (h_tr : ks'.trl = ks.trl := by rfl)
    (h_va : ks'.vals = ks.vals := by rfl) :
    KittenTrailSynced ks' := fun i hi => by
  dsimp only; rw [h_tr, h_va]; exact hs i (h_te ▸ hi)

public theorem kittenClausesOk_cast {E : KittenSub} {P : (Nat → Bool) → Prop} {ks ks' : KittenState}
    (hc : KittenClausesOk E P ks)
    (h1 : ks'.acap = ks.acap := by rfl)
    (h2 : ks'.max_v = ks.max_v := by rfl)
    (h3 : ks'.max_orig = ks.max_orig := by rfl)
    (h4 : ks'.max_cl = ks.max_cl := by rfl)
    (h5 : ks'.nv = ks.nv := by rfl)
    (h6 : ks'.nc = ks.nc := by rfl)
    (h7 : ks'.alen = ks.alen := by rfl)
    (h8 : ks'.nassump = ks.nassump := by rfl)
    (h9 : ks'.incons = ks.incons ∨ (ks'.incons ≠ 0#32 → ∀ β, ¬ P β) := by exact Or.inl rfl)
    (h10 : ks'.assump = ks.assump := by rfl)
    (h11 : ks'.clOff = ks.clOff := by rfl)
    (h12 : ks'.clSz = ks.clSz := by rfl)
    (h13 : ks'.arena = ks.arena := by rfl)
    (h_nkl : ks'.nkl = ks.nkl ∨ ks'.nkl.toNat ≤ E.effV := by exact Or.inl rfl)
    (h_nana : ks'.nana = ks.nana ∨ ks'.nana.toNat ≤ E.effV := by exact Or.inl rfl)
    (h_fl : ks'.flags = ks.flags ∨
      (∀ v < ks'.nv.toNat, (ks'.flags[v]?.getD 0#32 &&& 2#32) = 0#32) := by exact Or.inl rfl)
    (h_ht : ks'.hdrTail = ks.hdrTail := by rfl)
    (h_un : ks'.units = ks.units := by rfl) :
    KittenClausesOk E P ks' :=
  ⟨h1.trans hc.acap_eq, h2.trans hc.max_v_eq, h3.trans hc.max_orig_eq, h4.trans hc.max_cl_eq,
   h5 ▸ hc.nv_le, h6 ▸ hc.nc_le, h7 ▸ hc.alen_le, h8 ▸ hc.nassump_le,
   h_nkl.elim (fun h => h ▸ hc.nkl_le) id, h_nana.elim (fun h => h ▸ hc.nana_le) id,
   h_ht ▸ hc.nunits_le,
   fun cid hcid => by
     rw [h6] at hcid; simp only [kittenClauseSize, kittenClauseOff, kittenClauseLits, h11, h12,
       h13, h7, h5]
     exact hc.cl_wf cid hcid,
   fun c1 c2 hlt hcid => by
     rw [h6] at hcid; simp only [kittenClauseSize, kittenClauseOff, h11, h12]
     exact hc.cl_mono c1 c2 hlt hcid,
   fun i hi => by
     rw [h_ht] at hi; rw [h_un, h6]; simp only [kittenClauseSize, h12]; exact hc.units_ok i hi,
   by rw [h_ht, h6]; exact hc.fail_cid_ok,
   h9.elim (fun h => h ▸ hc.incons_ok) id,
   fun i hi => by rw [h8] at hi; rw [h10, h5]; exact hc.assump_ok i hi,
   h_fl.elim (fun h v hv => by rw [h5] at hv; rw [h]; exact hc.flags_clean v hv) id⟩

public theorem kittenBaseAssignOk_cast {P : (Nat → Bool) → Prop} {ks ks' : KittenState}
    (ha : KittenBaseAssignOk P ks)
    (h1 : ks'.nv = ks.nv := by rfl)
    (h2 : ks'.trl_end = ks.trl_end := by rfl)
    (h3 : ks'.prop = ks.prop := by rfl)
    (h4 : ks'.unass = ks.unass := by rfl)
    (h5 : ks'.vals = ks.vals := by rfl)
    (h6 : ks'.trl = ks.trl := by rfl)
    (h7 : ks'.lvl = ks.lvl := by rfl)
    (h8 : ks'.lvlArr = ks.lvlArr := by rfl)
    (h9 : ks'.rsn = ks.rsn := by rfl) :
    KittenBaseAssignOk P ks' :=
  ⟨by rw [h2, h1]; exact ha.trl_end_le, by rw [h3, h2]; exact ha.prop_le,
   by rw [h4, h2, h1]; exact ha.unass_eq,
   fun l hl => by rw [h1] at hl; rw [h5]; exact ha.vals_dom l hl,
   fun l hl => by rw [h1] at hl; rw [h5]; exact ha.vals_neg_iff l hl,
   fun l hl => by rw [h1] at hl; rw [h5, h2, h6]; exact ha.vals_nz_iff_trl l hl,
   by unfold kittenTrailLits; rw [h6, h2]; exact ha.trl_nodup,
   fun l hl => by unfold kittenTrailLits at hl; rw [h6, h2] at hl; rw [h1]; exact ha.trl_lt l hl,
   fun v hv => by rw [h1] at hv; rw [h8, h7]; exact ha.trl_lvl_le v hv,
   fun v hv hz => by rw [h1] at hv; rw [h5] at hz; rw [h8, h9]; exact ha.unass_lvl_zero v hv hz,
   fun i j hij hj => by rw [h2] at hj; rw [h8, h6]; exact ha.trl_lvl_mono i j hij hj,
   fun i j hji hi hp heq => by
     rw [h2] at hi; rw [h8, h6] at hp heq; rw [h9, h6]; exact ha.dec_earliest i j hji hi hp heq,
   fun i hi => by rw [h2] at hi; dsimp only; rw [h6, h8, h5]; exact ha.lvl0_ok i hi⟩

public theorem kittenInv_cast {L : KittenLayout} {P : (Nat → Bool) → Prop} {ks ks' : KittenState}
    (hinv : KittenInv L P ks) (hsh : ks'.ShapesOk (kittenSubOf L ks.max_v.toNat))
    (h1 : ks'.acap = ks.acap := by rfl)
    (h2 : ks'.max_v = ks.max_v := by rfl)
    (h3 : ks'.max_orig = ks.max_orig := by rfl)
    (h4 : ks'.max_cl = ks.max_cl := by rfl)
    (h5 : ks'.nv = ks.nv := by rfl)
    (h6 : ks'.nc = ks.nc := by rfl)
    (h7 : ks'.alen = ks.alen := by rfl)
    (h8 : ks'.nassump = ks.nassump := by rfl)
    (h9 : ks'.incons = ks.incons ∨ (ks'.incons ≠ 0#32 → ∀ β, ¬ P β) := by exact Or.inl rfl)
    (h10 : ks'.lvl = ks.lvl := by rfl)
    (h11 : ks'.prop = ks.prop := by rfl)
    (h12 : ks'.trl_end = ks.trl_end := by rfl)
    (h13 : ks'.unass = ks.unass := by rfl)
    (h14 : ks'.lvlArr = ks.lvlArr := by rfl)
    (h15 : ks'.rsn = ks.rsn := by rfl)
    (h16 : ks'.trl = ks.trl := by rfl)
    (h17 : ks'.assump = ks.assump := by rfl)
    (h18 : ks'.vals = ks.vals := by rfl)
    (h19 : ks'.whead = ks.whead := by rfl)
    (h20 : ks'.wnext = ks.wnext := by rfl)
    (h21 : ks'.wblit = ks.wblit := by rfl)
    (h22 : ks'.clOff = ks.clOff := by rfl)
    (h23 : ks'.clSz = ks.clSz := by rfl)
    (h24 : ks'.arena = ks.arena := by rfl)
    (h_nkl : ks'.nkl = ks.nkl ∨ ks'.nkl.toNat ≤ (kittenSubOf L ks.max_v.toNat).effV :=
      by exact Or.inl rfl)
    (h_nana : ks'.nana = ks.nana ∨ ks'.nana.toNat ≤ (kittenSubOf L ks.max_v.toNat).effV :=
      by exact Or.inl rfl)
    (h_fl : ks'.flags = ks.flags ∨
      (∀ v < ks'.nv.toNat, (ks'.flags[v]?.getD 0#32 &&& 2#32) = 0#32) := by exact Or.inl rfl)
    (h_ht : ks'.hdrTail = ks.hdrTail := by rfl)
    (h_wt : ks'.wtail = ks.wtail := by rfl)
    (h_un : ks'.units = ks.units := by rfl) :
    KittenInv L P ks' := by
  refine ⟨h2 ▸ hinv.heff, (by rw [h2]; exact hsh),
    (by rw [h2]; exact kittenClausesOk_cast hinv.clauses h1 h2 h3 h4 h5 h6 h7 h8 h9 h17 h22 h23 h24
          h_nkl h_nana h_fl h_ht h_un),
    ?_, kittenBaseAssignOk_cast hinv.assign h5 h12 h11 h13 h18 h16 h10 h14 h15, ?_⟩
  · obtain ⟨ch, ws, hch1, hch2, hws, hch3, hch4⟩ := hinv.watches
    refine ⟨ch, ws, h5 ▸ hch1, hch2, h6 ▸ hws,
      fun l hl => by rw [h5] at hl; rw [h20, h19, h_wt]; exact hch3 l hl,
      fun l hl w hw => by
        rw [h5] at hl
        simp only [kittenClauseSize, kittenClauseOff, kittenClauseLits, h5, h6, h22, h23, h24, h21]
        exact hch4 l hl w hw⟩
  · intro i hi; rw [h12] at hi
    simpa only [h16, h15, h6, kittenClauseLits, kittenClauseOff, kittenClauseSize, h22, h23, h24]
      using hinv.reasons i hi

public theorem kittenAddTicks_preserves_inv {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} (hinv : KittenInv L P ks) (tk' : BitVec 32) :
    KittenInv L P { ks with ticks := tk' } :=
  kittenInv_cast hinv { hinv.shapes with }

/-! ## 3. Trail, Clause-Literal, & Refutation Helpers -/

public theorem kitten_mem_clauseLits_iff {ks : KittenState} {cid : Nat}
    (hbd : kittenClauseOff ks cid + kittenClauseSize ks cid ≤ ks.arena.length) {l : Nat} :
    l ∈ kittenClauseLits ks cid ↔
      ∃ n < kittenClauseSize ks cid,
        (ks.arena[kittenClauseOff ks cid + n]?.getD 0#32).toNat = l := by
  unfold kittenClauseLits; rw [List.mem_map]; constructor
  · rintro ⟨b, hb, rfl⟩; obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hb
    have hns : n < kittenClauseSize ks cid := by simp [List.length_take] at hn; omega
    exact ⟨n, hns, by simp [List.getElem_take, List.getElem_drop,
      List.getElem?_eq_getElem (by omega : kittenClauseOff ks cid + n < ks.arena.length)]⟩
  · rintro ⟨n, hn, rfl⟩
    have hlt : kittenClauseOff ks cid + n < ks.arena.length := by omega
    refine ⟨ks.arena[kittenClauseOff ks cid + n]'hlt, List.mem_iff_getElem.mpr ⟨n,
      by simp [List.length_take, List.length_drop]; omega, by
        simp [List.getElem_take, List.getElem_drop]⟩,
      by simp [List.getElem?_eq_getElem hlt]⟩

public theorem kitten_mem_trailLits_of_lt {ks : KittenState} {i : Nat}
    (hi : i < ks.trl_end.toNat) (hle : ks.trl_end.toNat ≤ ks.trl.length) :
    (ks.trl[i]?.getD 0#32).toNat ∈ kittenTrailLits ks := by
  unfold kittenTrailLits; rw [List.mem_map]
  exact ⟨ks.trl[i]'(by omega), List.mem_iff_getElem.mpr ⟨i, by simp [List.length_take]; omega,
    by simp⟩,
    by simp [List.getElem?_eq_getElem (by omega : i < ks.trl.length)]⟩

public theorem kitten_trl_nodup_var_ne {E : KittenSub} {P : (Nat → Bool) → Prop} {ks : KittenState}
    (hsh : ks.ShapesOk E) (hnv : ks.nv.toNat ≤ E.effV) (hba : KittenBaseAssignOk P ks)
    {i j : Nat} (hi : i < ks.trl_end.toNat) (hj : j < ks.trl_end.toNat) (hne : i ≠ j) :
    (ks.trl[i]?.getD 0#32).toNat / 2 ≠ (ks.trl[j]?.getD 0#32).toNat / 2 := by
  have hte := hba.trl_end_le
  have hlen : ks.trl_end.toNat ≤ ks.trl.length := by rw [hsh.trl_len]; omega
  have hnd := hba.trl_nodup; unfold kittenTrailLits at hnd; rw [List.map_map] at hnd
  have hm_len : (List.map ((fun x => x / 2) ∘ BitVec.toNat)
      (ks.trl.take ks.trl_end.toNat)).length = ks.trl_end.toNat := by
    simp [List.length_take]; omega
  intro heq
  exact hne (k1_list_nodup_getElem_inj hnd (by omega) (by omega) (by
    simp only [List.getElem_map, List.getElem_take, Function.comp_def]
    rw [List.getElem?_eq_getElem (by omega : i < ks.trl.length),
      List.getElem?_eq_getElem (by omega : j < ks.trl.length), Option.getD_some,
      Option.getD_some] at heq; exact heq))

public theorem kitten_trl_end_lt_of_unassigned {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks : KittenState} (hsh : ks.ShapesOk E) (hnv : ks.nv.toNat ≤ E.effV)
    (hba : KittenBaseAssignOk P ks) {l : Nat} (hl : l < 2 * ks.nv.toNat)
    (h0 : ks.vals[l]?.getD 0#8 = 0#8) : ks.trl_end.toNat < ks.nv.toNat := by
  have hle := hba.trl_end_le
  by_cases hlt : ks.trl_end.toNat < ks.nv.toNat
  · exact hlt
  · exfalso; have htrl_len : ks.trl_end.toNat ≤ ks.trl.length := by rw [hsh.trl_len]; omega
    have hv_mem := k1_nodup_mem_of_length_ge (n := ks.nv.toNat) hba.trl_nodup (fun x hx => by
      rw [List.mem_map] at hx; obtain ⟨t, ht, rfl⟩ := hx; have := hba.trl_lt t ht; omega)
      (by simp [kittenTrailLits, List.length_take]; omega) (v := l / 2) (by omega)
    rw [List.mem_map] at hv_mem; obtain ⟨t, ht, htv⟩ := hv_mem
    unfold kittenTrailLits at ht; rw [List.mem_map] at ht; obtain ⟨bv, hbv, rfl⟩ := ht
    obtain ⟨i, hi, heq_bv⟩ := List.getElem_of_mem hbv
    have hi_te : i < ks.trl_end.toNat := by simp [List.length_take] at hi; omega
    simp only [List.getElem_take] at heq_bv
    exact (hba.vals_nz_iff_trl l hl).mpr ⟨i, hi_te, by
      rw [List.getElem?_eq_getElem (by omega : i < ks.trl.length), Option.getD_some, heq_bv]
      exact htv⟩ h0

public theorem kitten_vals_xor1_zero {L : KittenLayout} {P : (Nat → Bool) → Prop} {ks : KittenState}
    (hinv : KittenInv L P ks) {l : Nat} (hl : l < 2 * ks.nv.toNat)
    (hz : ks.vals[l]?.getD 0#8 = 0#8) : ks.vals[l ^^^ 1]?.getD 0#8 = 0#8 := by
  have hnl : l ^^^ 1 < 2 * ks.nv.toNat := by
    rcases k1_nat_xor1_cases l with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  rcases hinv.assign.vals_dom (l ^^^ 1) hnl with h0 | h1 | h2
  · exact h0
  · exfalso; have hneg := (hinv.assign.vals_neg_iff (l ^^^ 1) hnl).mp h1
    rw [k1_nat_xor1_xor1, hz] at hneg; cases hneg
  · exfalso; have hneg := (hinv.assign.vals_neg_iff l hl).mpr h2; rw [hz] at hneg; cases hneg

public theorem kitten_falsified_to_trail {P : (Nat → Bool) → Prop} {ks : KittenState}
    (hba : KittenBaseAssignOk P ks) (hsync : KittenTrailSynced ks) {l : Nat}
    (hl : l < 2 * ks.nv.toNat) (hfals : ks.vals[l]? = some 2#8) :
    ∃ i < ks.trl_end.toNat, (ks.trl[i]?.getD 0#32).toNat = l ^^^ 1 := by
  obtain ⟨i, hi, hveq⟩ := (hba.vals_nz_iff_trl l hl).mp (by simp [hfals])
  have hs := hsync i hi
  rcases (litVar_eq_iff (ks.trl[i]?.getD 0#32).toNat l).mp (by simpa [litVar] using hveq) with
      h | h
  · change ks.vals[(ks.trl[i]?.getD 0#32).toNat]? = some 1#8 ∧ _ at hs
    rw [h, hfals] at hs; cases hs.1
  · exact ⟨i, hi, h⟩

/-! ## 4. Assignment Step & `kittenTailEq` Preservation -/

public theorem kittenAssignStep_preserves_shapes {E : KittenSub} {ks : KittenState}
    (h : ks.ShapesOk E) (lit rsn : BitVec 32) : (kittenAssignStep ks lit rsn).ShapesOk E :=
  { h with lvlArr_len := by simp [kittenAssignStep, h.lvlArr_len]
           rsn_len := by simp [kittenAssignStep, h.rsn_len]
           trl_len := by simp [kittenAssignStep, h.trl_len]
           flags_len := by simp [kittenAssignStep, h.flags_len]
           vals_len := by simp [kittenAssignStep, h.vals_len] }

private theorem k1_flags_bit1_preserved (fl : BitVec 32) (b : Bool) :
    ((if b then fl ||| 1#32 else fl &&& ~~~1#32) &&& 2#32) = (fl &&& 2#32) := by
  cases b
  · simp [BitVec.and_assoc]
  · simp [BitVec.and_or_distrib_right]

public theorem k1_lit_var_cases {l m : Nat} (h : l / 2 = m / 2) :
    (l = m ∧ l ^^^ 1 = m ^^^ 1) ∨ (l = m ^^^ 1 ∧ l ^^^ 1 = m) := by
  rcases k1_nat_xor1_cases l with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases k1_nat_xor1_cases m with ⟨_, _⟩ | ⟨_, _⟩ <;>
    (first | exact Or.inl ⟨by omega, by omega⟩ | exact Or.inr ⟨by omega, by omega⟩)

public theorem kittenAssignStep_preserves_inv {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} (hL : L.Valid) (hinv : KittenInv L P ks) (hsync : KittenTrailSynced ks)
    {lit rsn : BitVec 32} (hlit : lit.toNat < 2 * ks.nv.toNat)
    (hun : ks.vals[lit.toNat]? = some 0#8)
    (hlvl0 : ks.lvl = 0#32 → kittenSemEntails P [lit.toNat])
    (hdec : 0 < ks.lvl.toNat → rsn = 0xFFFFFFFF#32 →
      ∀ i < ks.trl_end.toNat, ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32 ≠ ks.lvl)
    (hrsn_ok : rsn = 0xFFFFFFFF#32 ∨
      (rsn.toNat < ks.nc.toNat ∧ lit.toNat ∈ kittenClauseLits ks rsn.toNat ∧
       ∀ x ∈ kittenClauseLits ks rsn.toNat, x ≠ lit.toNat →
         ∃ j < ks.trl_end.toNat, (ks.trl[j]?.getD 0#32).toNat = x ^^^ 1)) :
    KittenInv L P (kittenAssignStep ks lit rsn) ∧
      KittenTrailSynced (kittenAssignStep ks lit rsn) := by
  have hm := kittenSub_effV_bounds (kittenSubOf_valid hL ks.max_v.toNat)
  have hnv := hinv.clauses.nv_le; let ks' := kittenAssignStep ks lit rsn
  have hsh' := kittenAssignStep_preserves_shapes hinv.shapes lit rsn
  have hte_lt := kitten_trl_end_lt_of_unassigned hinv.shapes hnv hinv.assign hlit (by simp [hun])
  have hun_pos : 0 < ks.unass.toNat := by have := hinv.assign.unass_eq; omega
  have e_te : ks'.trl_end.toNat = ks.trl_end.toNat + 1 := by
    dsimp only [ks', kittenAssignStep]; bv_omega
  have e_un : ks'.unass.toNat = ks.unass.toNat - 1 := by
    dsimp only [ks', kittenAssignStep]; simp only [hun_pos, ite_true]; bv_omega
  have hnl_eq : (lit ^^^ 1#32).toNat = lit.toNat ^^^ 1 := by simp
  have hv_eq : (lit >>> 1).toNat = lit.toNat / 2 := (k1_bv32_div2_lt hlit).1
  have hxor_l := k1_nat_xor1_cases lit.toNat
  have hne_nl : lit.toNat ≠ lit.toNat ^^^ 1 := by rcases hxor_l with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hnot_trl : ∀ i < ks.trl_end.toNat, (ks.trl[i]?.getD 0#32).toNat / 2 ≠ lit.toNat / 2 :=
    fun i hi heq => by
      have := (hinv.assign.vals_nz_iff_trl lit.toNat hlit).mpr ⟨i, hi, heq⟩; simp [hun] at this
  have hvals_lit : ks'.vals[lit.toNat]? = some 1#8 := by
    dsimp only [ks', kittenAssignStep]
    rw [hnl_eq, List.getElem?_set_ne hne_nl.symm,
      List.getElem?_set_self (by rw [hinv.shapes.vals_len]; omega)]
  have hvals_nl : ks'.vals[lit.toNat ^^^ 1]? = some 2#8 := by
    dsimp only [ks', kittenAssignStep]
    rw [hnl_eq, List.getElem?_set_self (by simp [hinv.shapes.vals_len]; omega)]
  have hvals_other : ∀ x, x / 2 ≠ lit.toNat / 2 → ks'.vals[x]? = ks.vals[x]? := fun x hne => by
    have hx2 : lit.toNat ^^^ 1 ≠ x := fun h =>
      hne (by rw [← h]; rcases hxor_l with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
    dsimp only [ks', kittenAssignStep]
    rw [hnl_eq, List.getElem?_set_ne hx2, List.getElem?_set_ne (fun h => hne (by rw [← h]))]
  have htrl_lt_idx : ∀ i < ks.trl_end.toNat, ks'.trl[i]? = ks.trl[i]? := fun i hi =>
    List.getElem?_set_ne (by omega)
  have htrl_end_idx : ks'.trl[ks.trl_end.toNat]? = some lit :=
    List.getElem?_set_self (by rw [hinv.shapes.trl_len]; omega)
  have hvar_other : ∀ v, v ≠ lit.toNat / 2 →
      ks'.lvlArr[v]? = ks.lvlArr[v]? ∧ ks'.rsn[v]? = ks.rsn[v]? ∧
      ks'.flags[v]? = ks.flags[v]? := fun v hne => by
    dsimp only [ks', kittenAssignStep]; rw [hv_eq]
    exact ⟨List.getElem?_set_ne hne.symm, List.getElem?_set_ne hne.symm,
      List.getElem?_set_ne hne.symm⟩
  have hlvl_v : ks'.lvlArr[lit.toNat / 2]? = some ks.lvl := by
    dsimp only [ks', kittenAssignStep]; rw [hv_eq]
    exact List.getElem?_set_self (by rw [hinv.shapes.lvlArr_len]; omega)
  have hrsn_v : ks'.rsn[lit.toNat / 2]? = some rsn := by
    dsimp only [ks', kittenAssignStep]; rw [hv_eq]
    exact List.getElem?_set_self (by rw [hinv.shapes.rsn_len]; omega)
  have hcl' : KittenClausesOk (kittenSubOf L ks.max_v.toNat) P ks' :=
    { hinv.clauses with
      flags_clean := fun v hv => by
        by_cases hvv : v = lit.toNat / 2
        · subst hvv
          have hfl : ks'.flags[lit.toNat / 2]?.getD 0#32 =
              if (lit &&& 1#32) ≠ 0#32 then ks.flags[lit.toNat / 2]?.getD 0#32 ||| 1#32
              else ks.flags[lit.toNat / 2]?.getD 0#32 &&& ~~~1#32 := by
            dsimp only [ks', kittenAssignStep]
            rw [hv_eq, List.getElem?_set_self (by rw [hinv.shapes.flags_len]; omega),
              Option.getD_some]
          rw [hfl]; split
          · exact (k1_flags_bit1_preserved _ true).trans (hinv.clauses.flags_clean _ hv)
          · exact (k1_flags_bit1_preserved _ false).trans (hinv.clauses.flags_clean _ hv)
        · rw [(hvar_other v hvv).2.2]; exact hinv.clauses.flags_clean v hv }
  have hsync' : KittenTrailSynced ks' := fun i hi => by
    rw [e_te] at hi; by_cases hie : i = ks.trl_end.toNat
    · subst hie
      change ks'.vals[(ks'.trl[ks.trl_end.toNat]?.getD 0#32).toNat]? = some 1#8 ∧
        ks'.vals[(ks'.trl[ks.trl_end.toNat]?.getD 0#32).toNat ^^^ 1]? = some 2#8
      rw [htrl_end_idx, Option.getD_some]; exact ⟨hvals_lit, hvals_nl⟩
    · have hi' : i < ks.trl_end.toNat := by omega
      let l := (ks.trl[i]?.getD 0#32).toNat
      have hne_vx : (l ^^^ 1) / 2 ≠ lit.toNat / 2 := by
        have := hnot_trl i hi'; rcases k1_nat_xor1_cases l with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      change ks'.vals[(ks'.trl[i]?.getD 0#32).toNat]? = some 1#8 ∧
        ks'.vals[(ks'.trl[i]?.getD 0#32).toNat ^^^ 1]? = some 2#8
      rw [htrl_lt_idx i hi']; change ks'.vals[l]? = some 1#8 ∧ ks'.vals[l ^^^ 1]? = some 2#8
      rw [hvals_other l (hnot_trl i hi'), hvals_other (l ^^^ 1) hne_vx]; exact hsync i hi'
  have htrl_take : ks'.trl.take ks'.trl_end.toNat = ks.trl.take ks.trl_end.toNat ++ [lit] := by
    change (ks.trl.set ks.trl_end.toNat lit).take ks'.trl_end.toNat = _
    rw [e_te, List.take_add_one, List.take_set_of_le (Nat.le_refl _),
      List.getElem?_set_self (by rw [hinv.shapes.trl_len]; omega), Option.toList_some]
  have hba' : KittenBaseAssignOk P ks' := by
    refine ⟨by change ks'.trl_end.toNat ≤ ks.nv.toNat; omega,
      by change ks.prop.toNat ≤ ks'.trl_end.toNat; have := hinv.assign.prop_le; omega,
      by change ks'.unass.toNat + ks'.trl_end.toNat = ks.nv.toNat
         have := hinv.assign.unass_eq; omega,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l hl; by_cases hv : l / 2 = lit.toNat / 2
      · rcases k1_lit_var_cases hv with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inr (Or.inl (by simp [hvals_lit]))
        · exact Or.inr (Or.inr (by simp [hvals_nl]))
      · rw [hvals_other l hv]; exact hinv.assign.vals_dom l hl
    · intro l hl; by_cases hv : l / 2 = lit.toNat / 2
      · rcases k1_lit_var_cases hv with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ <;> simp [hx, hvals_lit, hvals_nl]
      · have hvx : (l ^^^ 1) / 2 ≠ lit.toNat / 2 := by
          rcases k1_nat_xor1_cases l with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        rw [hvals_other l hv, hvals_other (l ^^^ 1) hvx]; exact hinv.assign.vals_neg_iff l hl
    · intro l hl; constructor
      · intro hnz; by_cases hv : l / 2 = lit.toNat / 2
        · exact ⟨ks.trl_end.toNat, by omega, by rw [htrl_end_idx, Option.getD_some]; exact hv.symm⟩
        · rw [hvals_other l hv] at hnz
          obtain ⟨i, hi, hiv⟩ := (hinv.assign.vals_nz_iff_trl l hl).mp hnz
          exact ⟨i, by omega, by rw [htrl_lt_idx i hi]; exact hiv⟩
      · rintro ⟨i, hi, hiv⟩; rw [e_te] at hi; by_cases hie : i = ks.trl_end.toNat
        · subst hie; rw [htrl_end_idx, Option.getD_some] at hiv
          rcases k1_lit_var_cases hiv.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [hvals_lit, hvals_nl]
        · have hi' : i < ks.trl_end.toNat := by omega
          rw [htrl_lt_idx i hi'] at hiv
          rw [hvals_other l (hiv ▸ hnot_trl i hi')]
          exact (hinv.assign.vals_nz_iff_trl l hl).mpr ⟨i, hi', hiv⟩
    · unfold kittenTrailLits; rw [htrl_take, List.map_append, List.map_append, List.nodup_append]
      refine ⟨hinv.assign.trl_nodup, by simp, fun x hx y hy heq => ?_⟩
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy; subst hy; subst heq
      rw [List.mem_map] at hx; obtain ⟨l0, hl0, hlv⟩ := hx; rw [List.mem_map] at hl0
      obtain ⟨b, hb, rfl⟩ := hl0; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      have hi' : i < ks.trl_end.toNat := by simp [List.length_take] at hi; omega
      simp only [List.getElem_take] at hlv
      exact hnot_trl i hi' (by
        rw [List.getElem?_eq_getElem (by rw [hinv.shapes.trl_len]; omega), Option.getD_some]
        exact hlv)
    · intro l hl; unfold kittenTrailLits at hl
      rw [htrl_take, List.map_append, List.mem_append] at hl
      rcases hl with hl | hl
      · exact hinv.assign.trl_lt l hl
      · simp at hl; subst hl; exact hlit
    · intro v hv; by_cases hvv : v = lit.toNat / 2
      · subst hvv; rw [hlvl_v, Option.getD_some]; exact Nat.le_refl _
      · rw [(hvar_other v hvv).1]; exact hinv.assign.trl_lvl_le v hv
    · intro v hv hz
      have hne : v ≠ lit.toNat / 2 := fun h => by
        subst h; rcases hxor_l with ⟨hm0, _⟩ | ⟨hm1, hx1⟩
        · have heq : 2 * (lit.toNat / 2) = lit.toNat := by omega
          rw [heq, hvals_lit] at hz; cases hz
        · have heq : 2 * (lit.toNat / 2) = lit.toNat ^^^ 1 := by omega
          rw [heq, hvals_nl] at hz; cases hz
      rw [hvals_other (2 * v) (by omega)] at hz; rw [(hvar_other v hne).1, (hvar_other v hne).2.1]
      exact hinv.assign.unass_lvl_zero v hv hz
    · intro i j hij hj; rw [e_te] at hj; by_cases hje : j = ks.trl_end.toNat
      · subst hje; rw [htrl_end_idx, Option.getD_some, hlvl_v, Option.getD_some]
        by_cases hie : i = ks.trl_end.toNat
        · subst hie; rw [htrl_end_idx, Option.getD_some, hlvl_v, Option.getD_some]
          exact Nat.le_refl _
        · have hi' : i < ks.trl_end.toNat := by omega
          rw [htrl_lt_idx i hi', (hvar_other _ (hnot_trl i hi')).1]
          have hli := hinv.assign.trl_lt _
            (kitten_mem_trailLits_of_lt hi' (by rw [hinv.shapes.trl_len]; omega))
          exact hinv.assign.trl_lvl_le _ (by omega)
      · have hj' : j < ks.trl_end.toNat := by omega
        have hi' : i < ks.trl_end.toNat := by omega
        rw [htrl_lt_idx i hi', htrl_lt_idx j hj', (hvar_other _ (hnot_trl i hi')).1,
          (hvar_other _ (hnot_trl j hj')).1]; exact hinv.assign.trl_lvl_mono i j hij hj'
    · intro i j hji hi hpos hlvl_eq; rw [e_te] at hi; by_cases hie : i = ks.trl_end.toNat
      · subst hie; have hj' : j < ks.trl_end.toNat := by omega
        rw [htrl_end_idx, Option.getD_some, hlvl_v, Option.getD_some] at hpos hlvl_eq
        rw [htrl_lt_idx j hj', (hvar_other _ (hnot_trl j hj')).1] at hlvl_eq
        rw [htrl_end_idx, Option.getD_some, hrsn_v, Option.getD_some]
        exact fun hrs_eq => hdec hpos hrs_eq j hj' hlvl_eq
      · have hi' : i < ks.trl_end.toNat := by omega
        have hj' : j < ks.trl_end.toNat := by omega
        rw [htrl_lt_idx i hi', (hvar_other _ (hnot_trl i hi')).1] at hpos hlvl_eq
        rw [htrl_lt_idx j hj', (hvar_other _ (hnot_trl j hj')).1] at hlvl_eq
        rw [htrl_lt_idx i hi', (hvar_other _ (hnot_trl i hi')).2.1]
        exact hinv.assign.dec_earliest i j hji hi' hpos hlvl_eq
    · intro i hi; dsimp only; intro hl0; rw [e_te] at hi; by_cases hie : i = ks.trl_end.toNat
      · subst hie; rw [htrl_end_idx, Option.getD_some, hlvl_v, Option.getD_some] at hl0
        rw [htrl_end_idx, Option.getD_some]; exact ⟨hvals_lit, hvals_nl, hlvl0 hl0⟩
      · have hi' : i < ks.trl_end.toNat := by omega
        let l := (ks.trl[i]?.getD 0#32).toNat
        have hne_vx : (l ^^^ 1) / 2 ≠ lit.toNat / 2 := by
          have := hnot_trl i hi'; rcases k1_nat_xor1_cases l with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        rw [htrl_lt_idx i hi'] at hl0 ⊢; change ks'.lvlArr[l / 2]?.getD 0#32 = 0#32 at hl0
        rw [(hvar_other (l / 2) (hnot_trl i hi')).1] at hl0
        change ks'.vals[l]? = some 1#8 ∧ ks'.vals[l ^^^ 1]? = some 2#8 ∧ kittenSemEntails P [l]
        rw [hvals_other l (hnot_trl i hi'), hvals_other (l ^^^ 1) hne_vx]
        exact hinv.assign.lvl0_ok i hi' hl0
  have hre' : KittenReasonOk ks' := fun i hi => by
    rw [e_te] at hi; by_cases hie : i = ks.trl_end.toNat
    · subst hie; change let l := (ks'.trl[ks.trl_end.toNat]?.getD 0#32).toNat
             let r := ks'.rsn[l / 2]?.getD 0#32; _
      rw [htrl_end_idx, Option.getD_some, hrsn_v, Option.getD_some]
      rcases hrsn_ok with rfl | ⟨hr_lt, hmem, hoth⟩
      · exact Or.inl rfl
      · right; exact ⟨hr_lt, hmem, fun x hx hne => let ⟨j, hj, hje⟩ := hoth x hx hne
          ⟨j, hj, by rw [htrl_lt_idx j hj]; exact hje⟩⟩
    · have hi' : i < ks.trl_end.toNat := by omega
      change let l := (ks'.trl[i]?.getD 0#32).toNat; let r := ks'.rsn[l / 2]?.getD 0#32; _
      rw [htrl_lt_idx i hi', (hvar_other _ (hnot_trl i hi')).2.1]
      rcases hinv.reasons i hi' with hnone | ⟨hr_lt, hmem, hoth⟩
      · exact Or.inl hnone
      · right; exact ⟨hr_lt, hmem, fun x hx hne => let ⟨j, hj, hje⟩ := hoth x hx hne
          ⟨j, by omega, by rw [htrl_lt_idx j (by omega)]; exact hje⟩⟩
  exact ⟨⟨hinv.heff, hsh', hcl', hinv.watches, hba', hre'⟩, hsync'⟩

public theorem kittenTailEq_refl (L : KittenLayout) (ks : KittenState) :
    kittenTailEq L ks ks :=
  ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

public theorem kittenTailEq_trans {L : KittenLayout} {ks1 ks2 ks3 : KittenState}
    (h12 : kittenTailEq L ks1 ks2) (h23 : kittenTailEq L ks2 ks3) :
    kittenTailEq L ks1 ks3 := by
  refine ⟨h23.1.trans h12.1, h23.2.1.trans h12.2.1, fun v hv1 hv2 => ?_⟩
  have a := h12.2.2 v hv1 hv2
  have b := h23.2.2 v (h12.1 ▸ hv1) (h12.2.1 ▸ hv2)
  exact ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1,
    b.2.2.2.1.trans a.2.2.2.1, b.2.2.2.2.1.trans a.2.2.2.2.1,
    b.2.2.2.2.2.1.trans a.2.2.2.2.2.1, b.2.2.2.2.2.2.1.trans a.2.2.2.2.2.2.1,
    b.2.2.2.2.2.2.2.1.trans a.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.trans a.2.2.2.2.2.2.2.2⟩

public theorem kittenTailEq_putVal {L : KittenLayout} {ks : KittenState} {i : Nat}
    (hi : i < 2 * ks.nv.toNat) (b : BitVec 8) :
    kittenTailEq L ks { ks with vals := ks.vals.set i b } :=
  ⟨rfl, rfl, fun v hv _ => ⟨rfl, rfl, rfl, List.getElem?_set_ne (by omega),
    List.getElem?_set_ne (by omega), rfl, rfl, rfl, rfl⟩⟩

public theorem kittenTailEq_of_ticks {L : KittenLayout} (ks : KittenState) (tk : BitVec 32) :
    kittenTailEq L ks { ks with ticks := tk } :=
  ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

public theorem kittenTailEq_of_whead {L : KittenLayout} {ks : KittenState} {i : Nat}
    (hi : i < 2 * ks.nv.toNat) (v : BitVec 32) :
    kittenTailEq L ks { ks with whead := ks.whead.set i v } :=
  ⟨rfl, rfl, fun w hw _ => ⟨rfl, rfl, rfl, rfl, rfl,
    List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), rfl, rfl⟩⟩

public theorem kittenTailEq_of_assignStep {L : KittenLayout} {ks : KittenState}
    (lit rsn : BitVec 32) (hlit : lit.toNat < 2 * ks.nv.toNat) :
    kittenTailEq L ks (kittenAssignStep ks lit rsn) := by
  have hdiv : (lit >>> 1).toNat = lit.toNat / 2 := (k1_bv32_div2_lt hlit).1
  have hxor : (lit ^^^ 1#32).toNat = lit.toNat ^^^ 1 := by simp [BitVec.toNat_xor]
  refine ⟨rfl, rfl, fun v hv1 _ => ?_⟩
  have hdiv_x : (lit.toNat ^^^ 1) / 2 = lit.toNat / 2 := by
    rcases k1_nat_xor1_cases lit.toNat with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hne_v : lit.toNat / 2 ≠ v := by omega
  have hne_l0 : lit.toNat ≠ 2 * v := by omega
  have hne_l1 : lit.toNat ≠ 2 * v + 1 := by omega
  have hne_x0 : lit.toNat ^^^ 1 ≠ 2 * v := by omega
  have hne_x1 : lit.toNat ^^^ 1 ≠ 2 * v + 1 := by omega
  dsimp only [kittenAssignStep]
  rw [hdiv, hxor]
  refine ⟨List.getElem?_set_ne hne_v, List.getElem?_set_ne hne_v, List.getElem?_set_ne hne_v, ?_,
    ?_, rfl, rfl, rfl, rfl⟩
  · rw [List.getElem?_set_ne hne_x0, List.getElem?_set_ne hne_l0]
  · rw [List.getElem?_set_ne hne_x1, List.getElem?_set_ne hne_l1]

public theorem kittenTailEq_of_flipFinish {L : KittenLayout} {ks : KittenState}
    (lit : BitVec 32) (hlit : lit.toNat < 2 * ks.nv.toNat) :
    kittenTailEq L ks
      { ks with vals := (ks.vals.set lit.toNat 2#8).set (lit ^^^ 1#32).toNat 1#8 } := by
  have hx_lt := (k1_bv32_xor1_lt hlit).2
  have h1 := kittenTailEq_putVal (L := L) hlit 2#8
  have h2 := kittenTailEq_putVal (L := L) (ks := { ks with vals := ks.vals.set lit.toNat 2#8 })
    hx_lt 1#8
  exact kittenTailEq_trans h1 h2

public theorem kittenPropPreserved_refl (ks : KittenState) : KittenPropPreserved ks ks :=
  ⟨rfl, Nat.le_refl _, rfl, rfl, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem kittenPropPreserved_trans {ks1 ks2 ks3 : KittenState}
    (h12 : KittenPropPreserved ks1 ks2) (h23 : KittenPropPreserved ks2 ks3) :
    KittenPropPreserved ks1 ks3 :=
  ⟨h23.nv.trans h12.nv, Nat.le_trans h12.nc_ge h23.nc_ge, h23.lvl.trans h12.lvl,
   h23.incons.trans h12.incons, Nat.le_trans h12.alen_ge h23.alen_ge,
   fun hl =>
     have h1 := h12.lvl_pos_unchanged hl
     have h2 := h23.lvl_pos_unchanged (h12.lvl ▸ hl)
     ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩,
   h23.acap.trans h12.acap, h23.nassump.trans h12.nassump, h23.status.trans h12.status,
   h23.openCnt.trans h12.openCnt, h23.max_v.trans h12.max_v,
   h23.max_orig.trans h12.max_orig, h23.max_cl.trans h12.max_cl,
   h23.neq.trans h12.neq, h23.assump.trans h12.assump⟩

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
