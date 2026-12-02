/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.Base
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs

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
    obtain ⟨i, hi, hieq⟩ := (hw.vals_false_iff l hl_lt).mp hff
    have hli : (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := by
      rw [hieq, show (l ^^^ 1) / 2 = l / 2 from litVar_litNeg l]; exact hlvl0
    have hs := hw.level0_sound i hi hli
    rwa [hieq] at hs

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
