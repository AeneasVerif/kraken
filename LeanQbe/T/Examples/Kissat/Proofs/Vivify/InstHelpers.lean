/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.Base
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.DepsV2
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic

/-!
# Pure Helpers for `kissat_vivify_instantiate` / `finish` (`Proofs.Vivify.InstHelpers`)

Clause-entailment bookkeeping for instantiation (resolution with the original clause, the
subsumption-witness case), prefix/permutation facts on `tmp_lits`, and the arena keep relation.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Vivify

/-! ## 1. List Helpers -/

public theorem inst_bv32_xor1_toNat (x : BitVec 32) : (x ^^^ 1#32).toNat = x.toNat ^^^ 1 := by
  simp [BitVec.toNat_xor]

public theorem inst_take_snoc {α : Type} {xs : List α} {n : Nat} (hn : 0 < n)
    (hle : n ≤ xs.length) :
    xs.take n = xs.take (n - 1) ++ [xs[n - 1]'(by omega)] := by
  refine List.ext_getElem? fun k => ?_
  by_cases hk1 : k < n - 1
  · rw [List.getElem?_take, ite_eq_left (by omega),
      List.getElem?_append_left (by rw [List.length_take]; omega), List.getElem?_take,
      ite_eq_left hk1]
  · by_cases hk2 : k = n - 1
    · subst hk2
      rw [List.getElem?_take, ite_eq_left (by omega),
        List.getElem?_append_right (by rw [List.length_take]; omega)]
      have hlen : (xs.take (n - 1)).length = n - 1 := by rw [List.length_take]; omega
      rw [hlen, Nat.sub_self, List.getElem?_cons_zero, List.getElem?_eq_getElem (by omega)]
    · rw [List.getElem?_take, ite_eq_right (by omega),
        List.getElem?_append_right (by rw [List.length_take]; omega)]
      have hlen : (xs.take (n - 1)).length = n - 1 := by rw [List.length_take]; omega
      rw [hlen, show k - (n - 1) = (k - n) + 1 by omega, List.getElem?_cons_succ,
        List.getElem?_nil]

public theorem inst_entails_of_perm {F : CNF Nat} {xs ys : List Nat}
    (hp : xs.Perm ys) (h : F.EntailsClause (cnfClause ys)) :
    F.EntailsClause (cnfClause xs) := by
  rw [CNF.entails_clause_def] at h ⊢
  intro α hsat
  rw [clause_sat_cnfClause_iff]
  obtain ⟨l, hl, hls⟩ := (clause_sat_cnfClause_iff α ys).mp (h α hsat)
  exact ⟨l, hp.mem_iff.mpr hl, hls⟩

public theorem inst_take_eq_of_copy {ws2 tmp : List (BitVec 32)} {n : Nat}
    (hcp : ∀ j < n, ws2[j]? = tmp[j]?) : ws2.take n = tmp.take n := by
  refine List.ext_getElem? fun j => ?_
  by_cases hj : j < n
  · rw [List.getElem?_take, ite_eq_left hj, List.getElem?_take, ite_eq_left hj]; exact hcp j hj
  · rw [List.getElem?_take, ite_eq_right hj, List.getElem?_take, ite_eq_right hj]

public theorem inst_nodup_prefix_of_perm {xs : List (BitVec 32)} {lits : List Nat} {sz : Nat}
    (hsz : 1 ≤ sz) (hperm : ((xs.take sz).map BitVec.toNat).Perm lits)
    (hnd : (lits.map (· / 2)).Nodup) :
    ((xs.take (sz - 1)).map fun x => x.toNat / 2).Nodup := by
  have hnd_sz : (((xs.take sz).map BitVec.toNat).map (· / 2)).Nodup :=
    (hperm.map (· / 2)).nodup_iff.mpr hnd
  rw [List.map_map] at hnd_sz
  have htake : xs.take (sz - 1) = (xs.take sz).take (sz - 1) := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  rw [htake, List.map_take]
  exact hnd_sz.sublist (List.take_sublist _ _)

/-- Members of a permuted prefix are clause literals. -/
public theorem inst_tmp_mem_of_perm {tmp : List (BitVec 32)} {lits : List Nat} {sz : Nat}
    (hlen : sz ≤ tmp.length) (hperm : ((tmp.take sz).map BitVec.toNat).Perm lits) :
    ∀ k < sz, (tmp[k]?.getD 0#32).toNat ∈ lits := by
  intro k hk
  apply hperm.mem_iff.mp
  rw [List.mem_map]
  refine ⟨tmp[k]'(by omega), ?_, ?_⟩
  · rw [List.mem_iff_getElem]
    exact ⟨k, by rw [List.length_take]; omega, by simp [List.getElem_take]⟩
  · rw [List.getElem?_eq_getElem (by omega), Option.getD_some]

/-! ## 2. Entailment Helpers -/

public theorem inst_resolve_entails {F : CNF Nat} {out rest : List Nat} {lit : Nat}
    (hout : F.EntailsClause (cnfClause out))
    (hfull : F.EntailsClause (cnfClause (rest ++ [lit])))
    (hsub : ∀ x ∈ out, x = lit ^^^ 1 ∨ x ∈ rest) :
    F.EntailsClause (cnfClause rest) := by
  rw [CNF.entails_clause_def] at hout hfull ⊢
  intro α hα
  obtain ⟨x, hx_mem, hx_sat⟩ := (clause_sat_cnfClause_iff α _).mp (hout α hα)
  rcases hsub x hx_mem with hx_eq | hx_rest
  · obtain ⟨y, hy_mem, hy_sat⟩ := (clause_sat_cnfClause_iff α _).mp (hfull α hα)
    rw [List.mem_append, List.mem_singleton] at hy_mem
    rcases hy_mem with hy_rest | hy_eq
    · exact (clause_sat_cnfClause_iff α _).mpr ⟨y, hy_rest, hy_sat⟩
    · exfalso
      rw [hx_eq] at hx_sat; rw [hy_eq] at hy_sat
      have hx_neg : (cnfClause [lit ^^^ 1]).Sat α := (sat_cnfClause_singleton α _).mpr hx_sat
      have hy_pos : (cnfClause [lit]).Sat α := (sat_cnfClause_singleton α _).mpr hy_sat
      exact ((sat_cnfClause_litNeg_iff α lit).mp hx_neg) hy_pos
  · exact (clause_sat_cnfClause_iff α _).mpr ⟨x, hx_rest, hx_sat⟩

/-- Instantiation from the deduced clause: `out ⊆ tmp[0 ..< sz - 1) ∪ {¬lit}` resolves with the
original clause `tmp[0 ..< sz)` (`tmp[sz - 1] = lit`). -/
public theorem inst_entails_of_deduce {F_cur : List (List Nat)} {tmp ws2 : List (BitVec 32)}
    {sz iolen : Nat} {lit : BitVec 32}
    (hsz1 : 1 ≤ sz) (hsz_tmp : sz ≤ tmp.length)
    (hclause : (cnfOfClauses F_cur).EntailsClause (cnfClause ((tmp.take sz).map BitVec.toNat)))
    (hlit_eq : lit = tmp[sz - 1]'(by omega))
    (hiol_le : iolen ≤ ws2.length)
    (hws2_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((ws2.take iolen).map BitVec.toNat)))
    (hsub_ic : ∀ i < iolen,
      ws2[i]?.getD 0#32 = lit ^^^ 1#32 ∨
      ∃ j, j + 1 < sz ∧ ws2[i]?.getD 0#32 = tmp[j]?.getD 0#32) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause ((tmp.take (sz - 1)).map BitVec.toNat)) := by
  have hfull : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (((tmp.take (sz - 1)).map BitVec.toNat) ++ [lit.toNat])) := by
    have hsnoc : (tmp.take sz).map BitVec.toNat =
        ((tmp.take (sz - 1)).map BitVec.toNat) ++ [lit.toNat] := by
      rw [inst_take_snoc (by omega) hsz_tmp, List.map_append, List.map_singleton, ← hlit_eq]
    rw [← hsnoc]; exact hclause
  refine inst_resolve_entails hws2_ent hfull fun x hx => ?_
  rw [List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [List.mem_iff_getElem] at hy
  obtain ⟨idx, hidx, hyeq⟩ := hy
  have hidx_lt : idx < iolen := by rw [List.length_take] at hidx; omega
  have hyeq' : ws2[idx]?.getD 0#32 = y := by
    have hlt_w : idx < ws2.length := by omega
    rw [List.getElem?_eq_getElem hlt_w, Option.getD_some]
    simpa [List.getElem_take] using hyeq
  rcases hsub_ic idx hidx_lt with heq_not | ⟨j, hj, heq_j⟩
  · left; rw [← hyeq', heq_not, inst_bv32_xor1_toNat]
  · right; rw [List.mem_map]
    refine ⟨y, ?_, rfl⟩
    rw [List.mem_iff_getElem]
    refine ⟨j, by rw [List.length_take]; omega, ?_⟩
    rw [List.getElem_take, ← hyeq', heq_j]
    have hlt_t : j < tmp.length := by omega
    rw [List.getElem?_eq_getElem hlt_t, Option.getD_some]

/-- Instantiation from a subsumption witness: the decision literal `tmp[sz - 1]` (true, no
reason) cannot occur in the witness, so the witness lies in `tmp[0 ..< sz - 1)` up to root-level
false literals. -/
public theorem inst_sub_witness_entails {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs) {sz : Nat}
    (hsz : 1 ≤ sz) (hsz_tmp : sz ≤ vs.tmp_lits.length)
    (hsub : VivDeduceSubWitness F_cur h vs sz)
    (hlit_val : vs.values[(vs.tmp_lits[sz - 1]'(by omega)).toNat]?.getD 0#8 = 1#8)
    (hlit_rsn : vs.reason[(vs.tmp_lits[sz - 1]'(by omega)).toNat / 2]?.getD 0xFFFFFFFF#32 =
      0xFFFFFFFF#32) :
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vs.tmp_lits.take (sz - 1)).map BitVec.toNat)) := by
  obtain ⟨sub, hent, hmem⟩ := hsub
  refine entails_of_mem_or_false hent fun l hl => ?_
  obtain ⟨hl_lt, hcase⟩ := hmem l hl
  rcases hcase with ⟨⟨k, hk, hkeq⟩, hnot⟩ | ⟨hff, hlvl0⟩
  · left
    have hkne : k ≠ sz - 1 := by
      intro hk_eq; subst hk_eq
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hkeq
      simp only [hkeq] at hlit_val hlit_rsn
      rcases hnot with hv | hr
      · exact hv hlit_val
      · exact hr hlit_rsn
    rw [List.mem_map]
    refine ⟨vs.tmp_lits[k]'(by omega), ?_, ?_⟩
    · rw [List.mem_iff_getElem]
      exact ⟨k, by simp [List.length_take]; omega, by simp [List.getElem_take]⟩
    · rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at hkeq
  · right
    have h1 := (hw.vals_neg_iff l hl_lt).mp hff
    have hlt1 : l ^^^ 1 < 2 * h.cur_vars.toNat := xor1_lt_two_mul hl_lt
    exact hw.vals_level0_sound (l ^^^ 1) hlt1 h1
      (by rw [show (l ^^^ 1) / 2 = l / 2 from litVar_litNeg l]; exact hlvl0)

/-! ## 3. V2 Direct Instantiation Entailment & Length Bounds -/

private theorem inst_nodup_len_le {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | a :: xs, ys, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ ys := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ xs, x ∈ ys.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun h => hnd.1 (by rw [← h]; exact hx))).mpr
        (hsub x (List.mem_cons_of_mem a hx))
    have ih := inst_nodup_len_le hnd.2 hsub'
    have hlen : (ys.erase a).length + 1 = ys.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < ys.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

/-- V2 direct instantiation soundness: if propagating `lit` on top of decision levels
`1 ..< cur_level` (whose negations lie in `kept`) hits a conflict (`VivConflictOk`), and every
literal of live clause `cref` is `lit`, level-0 false, or in `kept`, then `F_cur ⊨ kept`. -/
public theorem inst_kept_entails {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {cref lit : Nat} {kept : List Nat}
    (hw : CoreWitnessInv F0 F_cur h vs) (hconf : VivConflictOk F_cur h vs)
    (hcref : cref ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hgarb : arenaClauseGarb vs.arena cref = false)
    (hdec : ∀ i < h.trail_end.toNat,
      let p := (vs.trail[i]?.getD 0#32).toNat
      0 < (vs.level[p / 2]?.getD 0#32).toNat →
      vs.reason[p / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 →
      p = lit ∨ p ^^^ 1 ∈ kept)
    (hclause : ∀ l ∈ arenaClauseLits vs.arena cref,
      l = lit ∨
      (vs.values[l]?.getD 0#8 = 0xFF#8 ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0) ∨
      l ∈ kept) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause kept) := by
  rw [CNF.entails_clause_def]
  intro α hα
  refine Classical.byContradiction fun hnk => ?_
  have hnot_kept : ∀ x ∈ kept, ¬(cnfClause [x]).Sat α := fun x hx hxs =>
    hnk ((clause_sat_cnfClause_iff α kept).mpr ⟨x, hx, (sat_cnfClause_singleton α x).mp hxs⟩)
  have hl0_false : ∀ l < 2 * h.cur_vars.toNat,
      vs.values[l]?.getD 0#8 = 0xFF#8 → (vs.level[l / 2]?.getD 0#32).toNat = 0 →
      ¬(cnfClause [l]).Sat α := fun l hl hff hlvl0 => by
    have h1 := (hw.vals_neg_iff l hl).mp hff
    have hlt1 : l ^^^ 1 < 2 * h.cur_vars.toNat := xor1_lt_two_mul hl
    have hent := hw.vals_level0_sound (l ^^^ 1) hlt1 h1
      (by rw [show (l ^^^ 1) / 2 = l / 2 from litVar_litNeg l]; exact hlvl0)
    exact (sat_cnfClause_litNeg_iff α l).mp ((CNF.entails_clause_def.mp hent) α hα)
  have hlit_sat : (cnfClause [lit]).Sat α := by
    have hent := (CNF.entails_clause_def.mp (hw.arena.entails cref hcref hgarb)) α hα
    obtain ⟨l, hl_mem, hl_sat⟩ := (clause_sat_cnfClause_iff α _).mp hent
    have hl_sat1 : (cnfClause [l]).Sat α := (sat_cnfClause_singleton α l).mpr hl_sat
    rcases hclause l hl_mem with rfl | ⟨hff, hlvl0⟩ | hmem_k
    · exact hl_sat1
    · exact absurd hl_sat1 (hl0_false l (hw.arena.lits_lt cref hcref hgarb l hl_mem) hff hlvl0)
    · exact absurd hl_sat1 (hnot_kept l hmem_k)
  have htrail_sat : ∀ idx, idx < h.trail_end.toNat →
      (cnfClause [(vs.trail[idx]?.getD 0#32).toNat]).Sat α := by
    intro idx
    refine Nat.strongRecOn idx fun idx ih hidx => ?_
    let p := (vs.trail[idx]?.getD 0#32).toNat
    have hp_lt : p < 2 * h.cur_vars.toNat := hw.trail_lits_lt idx hidx
    have hp_val : vs.values[p]?.getD 0#8 = 1#8 := hw.trail_vals_true idx hidx
    by_cases hl0 : (vs.level[p / 2]?.getD 0#32).toNat = 0
    · exact (CNF.entails_clause_def.mp (hw.vals_level0_sound p hp_lt hp_val hl0)) α hα
    · by_cases hrsn : vs.reason[p / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
      · rcases hdec idx hidx (Nat.pos_of_ne_zero hl0) hrsn with hpeq | hneg_k
        · simpa only [p, hpeq] using hlit_sat
        · refine Classical.byContradiction fun hnp => ?_
          exact hnot_kept (p ^^^ 1) hneg_k ((sat_cnfClause_litNeg_iff α p).mpr hnp)
      · have hri := hw.reason_inv idx hidx hrsn
        dsimp only at hri
        split at hri
        · obtain ⟨hot_lt, hent, hcase⟩ := hri
          obtain ⟨q, hq_mem, hq_sat⟩ :=
            (clause_sat_cnfClause_iff α _).mp ((CNF.entails_clause_def.mp hent) α hα)
          have hq_sat1 : (cnfClause [q]).Sat α := (sat_cnfClause_singleton α q).mpr hq_sat
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq_mem
          rcases hq_mem with rfl | rfl
          · exact hq_sat1
          · rcases hcase with ⟨hl0_o, hff_o⟩ | ⟨k, hk, htk, _⟩
            · exact absurd hq_sat1 (hl0_false _ hot_lt hff_o hl0_o)
            · have hks := ih k hk (Nat.lt_trans hk hidx)
              rw [htk] at hks
              exact absurd hq_sat1 ((sat_cnfClause_litNeg_iff α _).mp hks)
        · obtain ⟨hr_mem, hr_ng, hall⟩ := hri
          have hent := (CNF.entails_clause_def.mp (hw.arena.entails _ hr_mem hr_ng)) α hα
          obtain ⟨q, hq_mem, hq_sat⟩ := (clause_sat_cnfClause_iff α _).mp hent
          have hq_sat1 : (cnfClause [q]).Sat α := (sat_cnfClause_singleton α q).mpr hq_sat
          rcases hall q hq_mem with rfl | ⟨hl0_q, hff_q⟩ | ⟨k, hk, htk, _⟩
          · exact hq_sat1
          · exact absurd hq_sat1
              (hl0_false q (hw.arena.lits_lt _ hr_mem hr_ng q hq_mem) hff_q hl0_q)
          · have hks := ih k hk (Nat.lt_trans hk hidx)
            rw [htk] at hks
            exact absurd hq_sat1 ((sat_cnfClause_litNeg_iff α q).mp hks)
  have hval_false : ∀ l < 2 * h.cur_vars.toNat,
      vs.values[l]?.getD 0#8 = 0xFF#8 → ¬(cnfClause [l]).Sat α := fun l hl hff => by
    by_cases hl0 : (vs.level[l / 2]?.getD 0#32).toNat = 0
    · exact hl0_false l hl hff hl0
    · have h1 := (hw.vals_neg_iff l hl).mp hff
      have hlt1 : l ^^^ 1 < 2 * h.cur_vars.toNat := xor1_lt_two_mul hl
      have hpos : 0 < (vs.level[(l ^^^ 1) / 2]?.getD 0#32).toNat := by
        rw [show (l ^^^ 1) / 2 = l / 2 from litVar_litNeg l]; omega
      obtain ⟨idx, hidx, htr⟩ := hw.vals_pos_on_trail (l ^^^ 1) hlt1 h1 hpos
      have hs := htrail_sat idx hidx
      rw [htr] at hs
      exact (sat_cnfClause_litNeg_iff α l).mp hs
  rcases hconf with ⟨_, hl0_lt, hl1_lt, hent, hv0, hv1⟩ | ⟨_, hr_mem, hr_ng, hall⟩
  · obtain ⟨q, hq_mem, hq_sat⟩ :=
      (clause_sat_cnfClause_iff α _).mp ((CNF.entails_clause_def.mp hent) α hα)
    have hq_sat1 : (cnfClause [q]).Sat α := (sat_cnfClause_singleton α q).mpr hq_sat
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq_mem
    rcases hq_mem with rfl | rfl
    · exact hval_false _ hl0_lt hv0 hq_sat1
    · exact hval_false _ hl1_lt hv1 hq_sat1
  · obtain ⟨q, hq_mem, hq_sat⟩ := (clause_sat_cnfClause_iff α _).mp
      ((CNF.entails_clause_def.mp (hw.arena.entails _ hr_mem hr_ng)) α hα)
    exact hval_false q (hw.arena.lits_lt _ hr_mem hr_ng q hq_mem) (hall q hq_mem)
      ((sat_cnfClause_singleton α q).mpr hq_sat)

/-- Lower bound `cur_level - 1 ≤ kept.length` when every decision literal `frame_dec[L]` for
`1 ≤ L < cur_level` has its negation in `kept`. -/
public theorem inst_kept_len_ge {h : FullHdr} {vs : ArrVals} {kept : List Nat}
    (hfd : VivFrameDecOk h vs)
    (hin : ∀ L, 1 ≤ L → L < h.cur_level.toNat →
      (vs.frame_dec[L]?.getD 0#32).toNat ^^^ 1 ∈ kept) :
    h.cur_level.toNat - 1 ≤ kept.length := by
  let lvls := (List.range (h.cur_level.toNat - 1)).map (· + 1)
  let negs := lvls.map fun L => (vs.frame_dec[L]?.getD 0#32).toNat ^^^ 1
  have hnd : negs.Nodup := by
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj hij heq
    have hlen : negs.length = h.cur_level.toNat - 1 := by
      simp only [negs, lvls, List.length_map, List.length_range]
    have hi' : i < h.cur_level.toNat - 1 := hlen ▸ hi
    have hj' : j < h.cur_level.toNat - 1 := hlen ▸ hj
    simp only [negs, lvls, List.getElem_map, List.getElem_range] at heq
    have h1 := (hfd (i + 1) (by omega) (by omega)).2.2.1
    have h2 := (hfd (j + 1) (by omega) (by omega)).2.2.1
    have hdiv : ((vs.frame_dec[i + 1]?.getD 0#32).toNat ^^^ 1) / 2 =
        ((vs.frame_dec[j + 1]?.getD 0#32).toNat ^^^ 1) / 2 := congrArg (· / 2) heq
    rw [show ((vs.frame_dec[i + 1]?.getD 0#32).toNat ^^^ 1) / 2 =
          (vs.frame_dec[i + 1]?.getD 0#32).toNat / 2 from litVar_litNeg _,
        show ((vs.frame_dec[j + 1]?.getD 0#32).toNat ^^^ 1) / 2 =
          (vs.frame_dec[j + 1]?.getD 0#32).toNat / 2 from litVar_litNeg _] at hdiv
    have heqij : i + 1 = j + 1 := by rw [← h1, hdiv, h2]
    omega
  have hsub : ∀ x ∈ negs, x ∈ kept := by
    intro x hx
    simp only [negs, lvls, List.mem_map, List.mem_range] at hx
    obtain ⟨L, ⟨k, hk, rfl⟩, rfl⟩ := hx
    exact hin (k + 1) (by omega) (by omega)
  have hle := inst_nodup_len_le hnd hsub
  simp only [negs, lvls, List.length_map, List.length_range] at hle
  exact hle

/-- Every positive-level decision on the trail after `propagate_ignore` was already present at
the same index before `propagate_ignore` (by `dec_earliest` + `levels_inhabited`). -/
public theorem inst_dec_before_prop {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h2 h3 : FullHdr} {vs2 vs3 : ArrVals}
    (hw2 : CoreWitnessInv F0 F_cur h2 vs2) (hw3 : CoreWitnessInv F0 F_cur h3 vs3)
    (hcl : h3.cur_level = h2.cur_level) (hte : h2.trail_end.toNat ≤ h3.trail_end.toNat)
    (htr : ∀ i < h2.trail_end.toNat, vs3.trail[i]? = vs2.trail[i]?)
    (hlv : ∀ i < h2.trail_end.toNat,
      vs3.level[(vs2.trail[i]?.getD 0#32).toNat / 2]? =
        vs2.level[(vs2.trail[i]?.getD 0#32).toNat / 2]?)
    (hrs : ∀ i < h2.trail_end.toNat,
      vs3.reason[(vs2.trail[i]?.getD 0#32).toNat / 2]? =
        vs2.reason[(vs2.trail[i]?.getD 0#32).toNat / 2]?)
    {j : Nat} (hj : j < h3.trail_end.toNat)
    (hpos : 0 < (vs3.level[(vs3.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat)
    (hrsn : vs3.reason[(vs3.trail[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) :
    j < h2.trail_end.toNat ∧
    (vs3.trail[j]?.getD 0#32).toNat = (vs2.trail[j]?.getD 0#32).toNat ∧
    (vs2.level[(vs2.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
      (vs3.level[(vs3.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ∧
    vs2.reason[(vs2.trail[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
  let L := (vs3.level[(vs3.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat
  have hL_le : L ≤ h2.cur_level.toNat := by
    rw [← hcl]
    exact hw3.vals_lvl_le _ (hw3.trail_lits_lt j hj) (hw3.trail_vals_true j hj)
  obtain ⟨i, hi2, hi_lvl⟩ := hw2.levels_inhabited L hpos hL_le
  have hi3 : i < h3.trail_end.toNat := Nat.lt_of_lt_of_le hi2 hte
  have hi_lvl3 : (vs3.level[(vs3.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = L := by
    rw [htr i hi2, hlv i hi2]; exact hi_lvl
  have hj_le_i : j ≤ i := hw3.dec_earliest i j hi3 hj hi_lvl3 ⟨hpos, hrsn⟩
  have hj2 : j < h2.trail_end.toNat := Nat.lt_of_le_of_lt hj_le_i hi2
  have htr_j := htr j hj2
  refine ⟨hj2, by rw [htr_j], ?_, ?_⟩
  · rw [htr_j, hlv j hj2]
  · rw [htr_j, hrs j hj2] at hrsn; exact hrsn

/-! ## 4. V2 Instantiation State Preservation & Compaction Helpers -/

public theorem inst_bv8_sext32_slt0_iff {v : BitVec 8}
    (hv : v = 0#8 ∨ v = 1#8 ∨ v = 0xFF#8) :
    BitVec.slt (BitVec.signExtend 32 v) 0#32 ↔ v = 0xFF#8 := by
  rcases hv with rfl | rfl | rfl <;> decide

public theorem inst_dec_neg_mem_of_hdec {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {cref : Nat}
    (hw : CoreWitnessInv F0 F_cur h vs) (hfd : VivFrameDecOk h vs)
    (hdec : ∀ i < h.trail_end.toNat,
      let p := (vs.trail[i]?.getD 0#32).toNat
      0 < (vs.level[p / 2]?.getD 0#32).toNat →
      (vs.level[p / 2]?.getD 0#32).toNat < h.cur_level.toNat →
      vs.reason[p / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 →
      p ^^^ 1 ∈ arenaClauseLits vs.arena cref) :
    ∀ L, 1 ≤ L → L < h.cur_level.toNat →
      (vs.frame_dec[L]?.getD 0#32).toNat ^^^ 1 ∈ arenaClauseLits vs.arena cref := by
  intro L h1L hL
  obtain ⟨hlt, hv1, hlvl, hrsn⟩ := hfd L h1L (Nat.le_of_lt hL)
  obtain ⟨idx, hidx, htr⟩ := hw.vals_pos_on_trail _ hlt hv1 (by omega)
  have h1 := hdec idx hidx (by rw [htr]; exact hlvl.symm ▸ h1L) (by rw [htr]; exact hlvl.symm ▸ hL)
    (by rw [htr]; exact hrsn)
  simpa only [htr] using h1

public theorem inst_assign_lvl0_pres {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {lit : BitVec 32}
    (hw : CoreWitnessInv F0 F_cur h vs) (_hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hv0 : vs.values[lit.toNat]?.getD 0#8 = 0#8) (l : Nat) (hl : l < 2 * h.cur_vars.toNat)
    (hvl : vs.values[l]?.getD 0#8 = 0xFF#8) (hlv : (vs.level[l / 2]?.getD 0#32).toNat = 0) :
    let h1 := h.set_cur_level (h.cur_level + 1#64)
    let vs1 : ArrVals :=
      { vs with
        frame_trail := vs.frame_trail.set (h.cur_level + 1#64).toNat (h.trail_end.setWidth 32)
        frame_dec := vs.frame_dec.set (h.cur_level + 1#64).toNat lit }
    let vs' := assignVals h1 vs1 lit 0xFFFFFFFF#32
    vs'.values[l]?.getD 0#8 = 0xFF#8 ∧ (vs'.level[l / 2]?.getD 0#32).toNat = 0 := by
  intro h1 vs1 vs'
  have hne1 : l ≠ lit.toNat := fun he => by subst he; rw [hvl] at hv0; cases hv0
  have hne2 : l ≠ lit.toNat ^^^ 1 := fun he => by
    have hflp := (hw.vals_neg_iff l hl).mp hvl
    rw [he, show (lit.toNat ^^^ 1) ^^^ 1 = lit.toNat from by simp [Nat.xor_assoc]] at hflp
    rw [hv0] at hflp; cases hflp
  have hnev : l / 2 ≠ lit.toNat / 2 := fun hv => by
    have h1 := litVar_litNeg lit.toNat
    have h2 := litSign_litNeg lit.toNat
    unfold litVar litNeg at h1
    unfold litSign litNeg at h2
    have h3 : (lit.toNat ^^^ 1) % 2 ≠ lit.toNat % 2 := by
      intro he; rw [he] at h2; cases decide (lit.toNat % 2 = 0) <;> simp at h2
    omega
  refine ⟨?_, ?_⟩
  · show ((vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8)[l]?.getD 0#8 = 0xFF#8
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact hvl
  · show ((vs.level.set (lit.toNat / 2)
        (BitVec.ofNat 32 h1.cur_level.toNat))[l / 2]?.getD 0#32).toNat = 0
    rw [List.getElem?_set_ne (by omega)]; exact hlv

public theorem inst_prop_lvl0_pres {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h h' : FullHdr} {e e' : List (BitVec 64)} {vs vs' : ArrVals} {pr : BitVec 64}
    (hvp : VivPropPost F0 F_cur hp h h' e e' vs vs' pr) {l : Nat} (hl : l < 2 * h.cur_vars.toNat)
    (hvl : vs.values[l]?.getD 0#8 = 0xFF#8) (hlv : (vs.level[l / 2]?.getD 0#32).toNat = 0) :
    vs'.values[l]?.getD 0#8 = 0xFF#8 ∧ (vs'.level[l / 2]?.getD 0#32).toNat = 0 := by
  have hne : vs.values[l]?.getD 0#8 ≠ 0#8 := by rw [hvl]; decide
  rw [hvp.values_pres l hl hne, hvp.level_pres_vals l hl hne]
  exact ⟨hvl, hlv⟩

@[expose] public def instKeepPred (vals : List (BitVec 8)) (lvl : List (BitVec 32))
    (lit cl : BitVec 32) : Bool :=
  decide (cl ≠ lit) &&
    !(decide (vals[cl.toNat]?.getD 0#8 = 0xFF#8) &&
      decide ((lvl[cl.toNat / 2]?.getD 0#32).toNat = 0))

@[expose] public def instKeptBv (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl : List (BitVec 32)) (lit : BitVec 32) (cref i : Nat) : List (BitVec 32) :=
  ((List.range i).map fun j => ar[cref + 3 + j]?.getD 0#32).filter (instKeepPred vals lvl lit)

public theorem instKeptBv_zero (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl : List (BitVec 32)) (lit : BitVec 32) (cref : Nat) :
    instKeptBv ar vals lvl lit cref 0 = [] := rfl

public theorem instKeptBv_succ (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl : List (BitVec 32)) (lit : BitVec 32) (cref i : Nat) :
    instKeptBv ar vals lvl lit cref (i + 1) =
      let cl := ar[cref + 3 + i]?.getD 0#32
      if instKeepPred vals lvl lit cl = true then instKeptBv ar vals lvl lit cref i ++ [cl]
      else instKeptBv ar vals lvl lit cref i := by
  unfold instKeptBv
  rw [List.range_succ, List.map_append, List.filter_append]
  simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil]
  split <;> simp

public theorem instKeptBv_length_le (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl : List (BitVec 32)) (lit : BitVec 32) (cref i : Nat) :
    (instKeptBv ar vals lvl lit cref i).length ≤ i := by
  unfold instKeptBv
  have h1 := List.length_filter_le (instKeepPred vals lvl lit)
    ((List.range i).map fun j => ar[cref + 3 + j]?.getD 0#32)
  rw [List.length_map, List.length_range] at h1
  exact h1

private theorem inst_slice_eq_range_map {ar : List (BitVec 32)} {cref sz : Nat}
    (hsz : arenaClauseSize ar cref = sz) (hbd : cref + 3 + sz ≤ ar.length) :
    arenaClauseLits ar cref =
      ((List.range sz).map fun j => ar[cref + 3 + j]?.getD 0#32).map BitVec.toNat := by
  unfold arenaClauseLits
  rw [hsz]
  refine List.ext_getElem (by simp; omega) fun j hj _ => ?_
  simp only [List.length_map, List.length_take, List.length_drop] at hj
  have hj_lt : j < sz := by omega
  simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range]
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]

public theorem instKeptBv_props {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h3 : FullHdr} {vs3 : ArrVals} {cref : Nat} {lit : BitVec 32} {tmp0 : List (BitVec 32)}
    (hw3 : CoreWitnessInv F0 F_cur h3 vs3) (hnd3 : ArenaVarsNodup h3.arena_len.toNat vs3.arena)
    (hfd3 : VivFrameDecOk h3 vs3) (hconf3 : VivConflictOk F_cur h3 vs3)
    (hal3 : h3.arena_len.toNat ≤ vs3.arena.length)
    (href3 : cref ∈ arenaClauseRefs vs3.arena h3.arena_len.toNat)
    (hgarb3 : arenaClauseGarb vs3.arena cref = false)
    (hpos_cl : 3 ≤ h3.cur_level.toNat)
    (hdec_top : vs3.frame_dec[h3.cur_level.toNat]?.getD 0#32 = lit)
    (hlit_mem : lit.toNat ∈ arenaClauseLits vs3.arena cref)
    (har_sub : ∀ l ∈ arenaClauseLits vs3.arena cref,
      l ∈ (tmp0.take h3.cur_level.toNat).map BitVec.toNat ∨
      (vs3.values[l]?.getD 0#8 = 0xFF#8 ∧ (vs3.level[l / 2]?.getD 0#32).toNat = 0))
    (htmp_last : ∀ htm : h3.cur_level.toNat ≤ tmp0.length,
      tmp0[h3.cur_level.toNat - 1]'(by omega) = lit)
    (hfdec_mem : ∀ L, 1 ≤ L → L < h3.cur_level.toNat →
      (vs3.frame_dec[L]?.getD 0#32).toNat ^^^ 1 ∈ arenaClauseLits vs3.arena cref) :
    let keptBv := instKeptBv vs3.arena vs3.values vs3.level lit cref
      (arenaClauseSize vs3.arena cref)
    let kept := keptBv.map BitVec.toNat
    (cnfOfClauses F_cur).EntailsClause (cnfClause kept) ∧
      (kept.map (· / 2)).Nodup ∧
      (∀ l ∈ kept, l < 2 * h3.cur_vars.toNat) ∧
      h3.cur_level.toNat - 1 ≤ keptBv.length ∧
      keptBv.length < arenaClauseSize vs3.arena cref ∧
      (h3.cur_level.toNat ≤ tmp0.length →
        ∀ l ∈ kept, l ∈ (tmp0.take (h3.cur_level.toNat - 1)).map BitVec.toNat) := by
  intro keptBv kept
  have hwf := hw3.arena.refs_wf cref href3
  have hbd : cref + 3 + arenaClauseSize vs3.arena cref ≤ vs3.arena.length := by
    have := Nat.le_trans hwf.2.2.1 hwf.2.2.2.1; omega
  have hslice := inst_slice_eq_range_map (ar := vs3.arena) (cref := cref) rfl hbd
  have hsub_all : ∀ x ∈ keptBv, x ∈ (List.range (arenaClauseSize vs3.arena cref)).map
      fun j => vs3.arena[cref + 3 + j]?.getD 0#32 := fun x hx =>
    (List.mem_filter.mp hx).1
  have hsub_lits : ∀ l ∈ kept, l ∈ arenaClauseLits vs3.arena cref := fun l hl => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    rw [hslice]
    exact List.mem_map.mpr ⟨x, hsub_all x hx, rfl⟩
  have hkept_iff : ∀ cl : BitVec 32, cl ∈ keptBv ↔
      (∃ j < arenaClauseSize vs3.arena cref, vs3.arena[cref + 3 + j]?.getD 0#32 = cl) ∧
      instKeepPred vs3.values vs3.level lit cl = true := fun cl => by
    dsimp only [keptBv, instKeptBv]
    simp only [List.mem_filter, List.mem_map, List.mem_range]
  have hmem_kept_iff : ∀ l ∈ arenaClauseLits vs3.arena cref,
      l = lit.toNat ∨ (vs3.values[l]?.getD 0#8 = 0xFF#8 ∧ (vs3.level[l / 2]?.getD 0#32).toNat = 0) ∨
      l ∈ kept := by
    intro l hl
    obtain ⟨j, hj, rfl⟩ := (Proofs.Dense.arenaClauseLits_mem_iff hbd).mp hl
    let cl := vs3.arena[cref + 3 + j]?.getD 0#32
    by_cases hp : instKeepPred vs3.values vs3.level lit cl = true
    · right; right; exact List.mem_map.mpr ⟨cl, (hkept_iff cl).mpr ⟨⟨j, hj, rfl⟩, hp⟩, rfl⟩
    · by_cases hcl_eq : cl = lit
      · left; exact congrArg BitVec.toNat hcl_eq
      · right; left
        refine Classical.byContradiction fun hbad => hp ?_
        simp only [instKeepPred, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
          decide_eq_false_iff_not, decide_eq_true_eq]
        exact ⟨hcl_eq, Classical.not_and_iff_not_or_not.mp hbad⟩
  have hsub_map : kept.Sublist (arenaClauseLits vs3.arena cref) := by
    dsimp only [kept, keptBv, instKeptBv]
    rw [hslice]
    induction ((List.range (arenaClauseSize vs3.arena cref)).map
        fun j => vs3.arena[cref + 3 + j]?.getD 0#32) with
    | nil => exact List.nil_sublist _
    | cons a xs ih =>
      simp only [List.filter_cons, List.map_cons]
      split
      · exact List.Sublist.cons_cons _ ih
      · exact List.Sublist.cons _ ih
  have hnd_k : (kept.map (· / 2)).Nodup :=
    (hsub_map.map (· / 2)).nodup (hnd3 cref href3 hgarb3)
  have hlt_k : ∀ l ∈ kept, l < 2 * h3.cur_vars.toNat :=
    fun l hl => hw3.arena.lits_lt cref href3 hgarb3 l (hsub_lits l hl)
  have hfdec_in_kept : ∀ L, 1 ≤ L → L < h3.cur_level.toNat →
      (vs3.frame_dec[L]?.getD 0#32).toNat ^^^ 1 ∈ kept := by
    intro L h1L hL
    have hmem := hfdec_mem L h1L hL
    obtain ⟨_, hv1, hlvl, _⟩ := hfd3 L h1L (Nat.le_of_lt hL)
    obtain ⟨hlt_top, _, hlvl_top, _⟩ := hfd3 h3.cur_level.toNat (by omega) (Nat.le_refl _)
    rw [hdec_top] at hlvl_top
    have hdiv_ne : ((vs3.frame_dec[L]?.getD 0#32).toNat ^^^ 1) / 2 ≠ lit.toNat / 2 := by
      intro hdiv
      rw [show ((vs3.frame_dec[L]?.getD 0#32).toNat ^^^ 1) / 2 =
        (vs3.frame_dec[L]?.getD 0#32).toNat / 2 from litVar_litNeg _] at hdiv
      rw [hdiv, hlvl_top] at hlvl
      omega
    rcases hmem_kept_iff _ hmem with heq | ⟨_, hl0⟩ | hmk
    · exact absurd (congrArg (· / 2) heq) hdiv_ne
    · rw [show ((vs3.frame_dec[L]?.getD 0#32).toNat ^^^ 1) / 2 =
        (vs3.frame_dec[L]?.getD 0#32).toNat / 2 from litVar_litNeg _] at hl0
      omega
    · exact hmk
  have hdec_ent : ∀ i < h3.trail_end.toNat,
      let p := (vs3.trail[i]?.getD 0#32).toNat
      0 < (vs3.level[p / 2]?.getD 0#32).toNat →
      vs3.reason[p / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 →
      p = lit.toNat ∨ p ^^^ 1 ∈ kept := by
    intro i hi p hpos_p hrsn_p
    let L := (vs3.level[p / 2]?.getD 0#32).toNat
    have hL_le : L ≤ h3.cur_level.toNat :=
      hw3.vals_lvl_le p (hw3.trail_lits_lt i hi) (hw3.trail_vals_true i hi)
    obtain ⟨dlt, hv1, hlvl, hrsn⟩ := hfd3 L hpos_p hL_le
    obtain ⟨j, hj, htr_j⟩ := hw3.vals_pos_on_trail _ dlt hv1 (by omega)
    have hi_le_j : i ≤ j := hw3.dec_earliest j i hj hi (by rw [htr_j]; exact hlvl) ⟨hpos_p, hrsn_p⟩
    have hj_le_i : j ≤ i := hw3.dec_earliest i j hi hj (by rw [htr_j]; exact hlvl.symm)
      ⟨by rw [htr_j]; exact hlvl.symm ▸ hpos_p, by rw [htr_j]; exact hrsn⟩
    have hij : i = j := Nat.le_antisymm hi_le_j hj_le_i
    have hp_eq : p = (vs3.frame_dec[L]?.getD 0#32).toNat := by simp [p, hij, htr_j]
    by_cases htop : L = h3.cur_level.toNat
    · left; rw [hp_eq, htop, hdec_top]
    · right; rw [hp_eq]; exact hfdec_in_kept L hpos_p (Nat.lt_of_le_of_ne hL_le htop)
  have hent := inst_kept_entails hw3 hconf3 href3 hgarb3 hdec_ent hmem_kept_iff
  have hlen_ge : h3.cur_level.toNat - 1 ≤ keptBv.length := by
    have h := inst_kept_len_ge hfd3 hfdec_in_kept
    simpa [kept] using h
  have hlen_lt : keptBv.length < arenaClauseSize vs3.arena cref := by
    obtain ⟨j, hj, hjeq⟩ := (Proofs.Dense.arenaClauseLits_mem_iff hbd).mp hlit_mem
    have hnot_in : (vs3.arena[cref + 3 + j]?.getD 0#32) ∉ keptBv := by
      intro hmem
      have hp := ((hkept_iff _).mp hmem).2
      simp only [instKeepPred, Bool.and_eq_true, decide_eq_true_eq] at hp
      exact hp.1 (BitVec.eq_of_toNat_eq hjeq)
    have hsub_ne : kept.length < (arenaClauseLits vs3.arena cref).length := by
      refine Classical.byContradiction fun hge => ?_
      have hlen_eq : kept.length = (arenaClauseLits vs3.arena cref).length := by
        have := hsub_map.length_le; omega
      have heq : kept = arenaClauseLits vs3.arena cref := hsub_map.eq_of_length hlen_eq
      have hm_k : lit.toNat ∈ kept := heq ▸ hlit_mem
      obtain ⟨y, hy, hye⟩ := List.mem_map.mp hm_k
      have hjv : y = vs3.arena[cref + 3 + j]?.getD 0#32 :=
        BitVec.eq_of_toNat_eq (hye.trans hjeq.symm)
      exact hnot_in (hjv ▸ hy)
    have hsz_lits : (arenaClauseLits vs3.arena cref).length = arenaClauseSize vs3.arena cref := by
      rw [arenaClauseLits, List.length_map, List.length_take, List.length_drop]; omega
    simp only [kept, List.length_map] at hsub_ne
    omega
  refine ⟨hent, hnd_k, hlt_k, hlen_ge, hlen_lt, fun htm_len l hl => ?_⟩
  rcases har_sub l (hsub_lits l hl) with hmem_tmp | ⟨hff, hl0⟩
  · rw [inst_take_snoc (by omega) htm_len, List.map_append, List.map_singleton, List.mem_append,
      List.mem_singleton, htmp_last htm_len] at hmem_tmp
    rcases hmem_tmp with hpre | heq
    · exact hpre
    · exfalso
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl
      have hp := ((hkept_iff y).mp hy).2
      simp only [instKeepPred, Bool.and_eq_true, decide_eq_true_eq] at hp
      exact hp.1 (BitVec.eq_of_toNat_eq heq)
  · exfalso
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl
    have hp := ((hkept_iff y).mp hy).2
    simp only [instKeepPred, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      Bool.and_eq_false_iff, decide_eq_false_iff_not] at hp
    rcases hp.2 with h1 | h2
    · exact h1 hff
    · exact h2 hl0

public theorem instKeptBv_len_le_two {keptBv : List (BitVec 32)} {tmp0 : List (BitVec 32)}
    (hnd : ((keptBv.map BitVec.toNat).map (· / 2)).Nodup)
    (hsub : ∀ l ∈ keptBv.map BitVec.toNat, l ∈ (tmp0.take 2).map BitVec.toNat) :
    keptBv.length ≤ 2 := by
  have hnd_nat : (keptBv.map BitVec.toNat).Nodup := by
    rw [List.Nodup, List.pairwise_iff_getElem] at hnd ⊢
    intro i j hi hj hij heq
    exact hnd i j (by simpa using hi) (by simpa using hj) hij (by simpa using congrArg (· / 2) heq)
  have hle := inst_nodup_len_le hnd_nat hsub
  simp only [List.length_map, List.length_take] at hle
  omega

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
