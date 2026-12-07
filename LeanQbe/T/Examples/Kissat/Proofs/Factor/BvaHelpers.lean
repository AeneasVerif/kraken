/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Factor.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Clause.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# BVA Soundness, Fresh Variable, & Matrix Helpers (`Proofs.Factor.BvaHelpers`)

Pure SAT `bvaExtendFormula` / `ExtUnsatSound` preservation, `initFreshVariable`
`FactorWitnessInv` extension, and `FactorRowEntryOk` / `FactorBvaMatrixInv` monotonicity
and extraction lemmas (`0` `public section`, `set_option framecalc.check true`,
`0` `FullMem`, `0` `Src.*` / `Proof.*` imports).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Kissat.Proofs.Clause

/-! ## 1. Pure SAT Evaluation & `List.Perm` Helpers -/

public theorem evalLitVal_eq_litToLiteral (a : Nat → Bool) (l : Nat) :
    evalLitVal a l = true ↔ a (litToLiteral l).1 = (litToLiteral l).2 := by
  simp [evalLitVal, litToLiteral]
  cases a (litVar l) <;> cases litSign l <;> decide

public theorem evalLitVal_xor1 (a : Nat → Bool) (l : Nat) :
    evalLitVal a (l ^^^ 1) = !(evalLitVal a l) := by
  have h1 : litVar (l ^^^ 1) = litVar l := by
    simp [litVar, Proofs.Common.nat_xor1_div2]
  have hx : Nat.testBit (l ^^^ 1) 0 = !(Nat.testBit l 0) := by
    rw [Nat.testBit_xor]
    rfl
  simp only [Nat.testBit_zero] at hx
  have h2 : litSign (l ^^^ 1) = !(litSign l) := by
    simp only [litSign]
    rcases Nat.mod_two_eq_zero_or_one l with h0 | h1m
    · simp only [h0] at hx ⊢
      by_cases h1x : (l ^^^ 1) % 2 = 1
      · simp [h1x]
      · simp [h1x] at hx
    · simp only [h1m] at hx ⊢
      have : (l ^^^ 1) % 2 ≠ 1 := by
        intro h
        simp [h] at hx
      have h0 : (l ^^^ 1) % 2 = 0 := by omega
      simp [h0]
  simp only [evalLitVal, h1, h2]
  cases a (litVar l) <;> cases litSign l <;> decide

public theorem evalLitVal_congr {a a' : Nat → Bool} {l n : Nat}
    (hcongr : ∀ v, v < n → a' v = a v) (hl : l < 2 * n) :
    evalLitVal a' l = evalLitVal a l := by
  have hv : litVar l < n := by simp [litVar]; omega
  simp [evalLitVal, hcongr (litVar l) hv]

public theorem cnfClause_sat_iff (a : Nat → Bool) (xs : List Nat) :
    (cnfClause xs).Sat a ↔ ∃ l ∈ xs, evalLitVal a l = true := by
  rw [CNF.Clause.sat_iff_exists_mem_eq]
  simp only [cnfClause, ← CNF.Clause.mem_literals_iff, CNF.Clause.literals_ofLiterals]
  constructor
  · rintro ⟨lit, hmem, heval⟩
    rw [List.mem_map] at hmem
    rcases hmem with ⟨l, hl, rfl⟩
    exact ⟨l, hl, (evalLitVal_eq_litToLiteral a l).mpr heval⟩
  · rintro ⟨l, hl, heval⟩
    exact ⟨litToLiteral l, List.mem_map.mpr ⟨l, hl, rfl⟩,
      (evalLitVal_eq_litToLiteral a l).mp heval⟩

public theorem cnfOfClauses_sat_iff (a : Nat → Bool) (cs : List (List Nat)) :
    (cnfOfClauses cs).Sat a ↔ ∀ c ∈ cs, (cnfClause c).Sat a := by
  rw [CNF.sat_iff_all_mem_sat]
  simp only [cnfOfClauses, CNF.Internal.mem_iff, List.mem_toArray]
  constructor
  · intro h c hc
    exact h (cnfClause c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
  · intro h cl hcl
    rw [List.mem_map] at hcl
    rcases hcl with ⟨c, hc, rfl⟩
    exact h c hc

public theorem cnfOfClauses_entails_of_subset {cs1 cs2 : List (List Nat)}
    (hsub : ∀ c ∈ cs1, c ∈ cs2) :
    (cnfOfClauses cs2).Entails (cnfOfClauses cs1) := by
  rw [CNF.entails_def]
  intro a ha
  rw [cnfOfClauses_sat_iff] at ha ⊢
  intro c hc
  exact ha c (hsub c hc)

public theorem cnfOfClauses_entailsClause_of_mem {cs : List (List Nat)} {c : List Nat}
    (hc : c ∈ cs) : (cnfOfClauses cs).EntailsClause (cnfClause c) := by
  rw [CNF.entails_clause_def]
  intro a ha
  rw [cnfOfClauses_sat_iff] at ha
  exact ha c hc

public theorem entailsClause_of_perm {F : List (List Nat)} {c1 c2 : List Nat}
    (hp : c1.Perm c2) (he : (cnfOfClauses F).EntailsClause (cnfClause c1)) :
    (cnfOfClauses F).EntailsClause (cnfClause c2) := by
  rw [CNF.entails_clause_def] at he ⊢
  intro a ha
  have hs := he a ha
  rw [cnfClause_sat_iff] at hs ⊢
  rcases hs with ⟨l, hl, hval⟩
  exact ⟨l, hp.mem_iff.mp hl, hval⟩

private theorem exists_false_of_not_all {xs : List Nat} {p : Nat → Bool}
    (h : ¬(xs.all p = true)) : ∃ x ∈ xs, p x = false := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : p x = true
    · have : ¬(xs.all p = true) := fun hall => h (by simp [hx, hall])
      obtain ⟨y, hy, hyf⟩ := ih this
      exact ⟨y, List.mem_cons.mpr (Or.inr hy), hyf⟩
    · exact ⟨x, List.mem_cons.mpr (Or.inl rfl), Bool.eq_false_iff.mpr hx⟩

/-! ## 2. BVA Formula Extension & `ExtUnsatSound` Preservation -/

public def bvaExtendFormula (F_cur : List (List Nat)) (fvLit : Nat)
    (factors : List Nat) (quotients : List (List Nat)) : List (List Nat) :=
  F_cur ++ factors.map (fun f => [fvLit ^^^ 1, f]) ++ quotients.map (fun res => fvLit :: res)

public theorem bvaExtendFormula_entails (F_cur : List (List Nat)) (fvLit : Nat)
    (factors : List Nat) (quotients : List (List Nat)) :
    (cnfOfClauses (bvaExtendFormula F_cur fvLit factors quotients)).Entails
      (cnfOfClauses F_cur) := by
  refine cnfOfClauses_entails_of_subset fun c hc => ?_
  simp only [bvaExtendFormula, List.mem_append]
  exact Or.inl (Or.inl hc)

public theorem bvaExtendFormula_entails_bin (F_cur : List (List Nat)) (fvLit : Nat)
    (factors : List Nat) (quotients : List (List Nat)) {f : Nat} (hf : f ∈ factors) :
    (cnfOfClauses (bvaExtendFormula F_cur fvLit factors quotients)).EntailsClause
      (cnfClause [fvLit ^^^ 1, f]) := by
  refine cnfOfClauses_entailsClause_of_mem ?_
  simp only [bvaExtendFormula, List.mem_append, List.mem_map]
  exact Or.inl (Or.inr ⟨f, hf, rfl⟩)

public theorem bvaExtendFormula_entails_quot (F_cur : List (List Nat)) (fvLit : Nat)
    (factors : List Nat) (quotients : List (List Nat)) {res : List Nat} (hr : res ∈ quotients) :
    (cnfOfClauses (bvaExtendFormula F_cur fvLit factors quotients)).EntailsClause
      (cnfClause (fvLit :: res)) := by
  refine cnfOfClauses_entailsClause_of_mem ?_
  simp only [bvaExtendFormula, List.mem_append, List.mem_map]
  exact Or.inr ⟨res, hr, rfl⟩

public theorem extUnsatSound_mono_vars {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cv cv' : Nat} (hle : cv ≤ cv') (hext : ExtUnsatSound F0 cv F_cur) :
    ExtUnsatSound F0 cv' F_cur :=
  ⟨fun c hc l hl => Nat.lt_of_lt_of_le (hext.1 c hc l hl) hle, hext.2⟩

public theorem extUnsatSound_bvaExtend {F0 : CNF Nat} {F_cur : List (List Nat)}
    {fv fvLit : Nat} {factors : List Nat} {quotients : List (List Nat)}
    (hext : ExtUnsatSound F0 fv F_cur) (hfv : fvLit / 2 = fv)
    (hf_lt : ∀ f ∈ factors, f < 2 * fv)
    (hq_lt : ∀ res ∈ quotients, ∀ x ∈ res, x < 2 * fv)
    (hent : ∀ f ∈ factors, ∀ res ∈ quotients,
      (cnfOfClauses F_cur).EntailsClause (cnfClause (f :: res))) :
    ExtUnsatSound F0 (fv + 1) (bvaExtendFormula F_cur fvLit factors quotients) := by
  refine ⟨?_, ?_⟩
  · intro c hc l hl
    simp only [bvaExtendFormula, List.mem_append, List.mem_map] at hc
    rcases hc with (hc | ⟨f, hf, rfl⟩) | ⟨res, hr, rfl⟩
    · exact Nat.lt_succ_of_lt (hext.1 c hc l hl)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · simp only [litVar, Proofs.Common.nat_xor1_div2]; omega
      · simp only [litVar]; have := hf_lt l hf; omega
    · simp only [List.mem_cons] at hl
      rcases hl with rfl | hl
      · simp only [litVar]; omega
      · simp only [litVar]; have := hq_lt res hr l hl; omega
  · intro hunsat
    apply hext.2
    rw [CNF.unsat_iff_not_sat] at hunsat ⊢
    intro a ha
    let flip : Bool := factors.all fun f => evalLitVal a f
    let wantPos : Bool := if litSign fvLit then !flip else flip
    let a' : Nat → Bool := fun v => if v = fv then wantPos else a v
    have hcongr : ∀ v, v < fv → a' v = a v := fun v hv => by
      simp [a', Nat.ne_of_lt hv]
    have ha' : (cnfOfClauses F_cur).Sat a' := by
      rw [cnfOfClauses_sat_iff] at ha ⊢
      intro c hc
      obtain ⟨l, hl, hval⟩ := (cnfClause_sat_iff a c).mp (ha c hc)
      refine (cnfClause_sat_iff a' c).mpr ⟨l, hl, ?_⟩
      have hv_lt : l / 2 < fv := by simpa [litVar] using hext.1 c hc l hl
      rw [evalLitVal_congr hcongr (by omega)]
      exact hval
    have hfv_val : evalLitVal a' fvLit = flip := by
      have hv : litVar fvLit = fv := hfv
      simp only [evalLitVal, hv, a', ↓reduceIte, wantPos]
      cases flip <;> cases litSign fvLit <;> decide
    have hc_bin : ∀ f ∈ factors, (cnfClause [fvLit ^^^ 1, f]).Sat a' := by
      intro f hf
      refine (cnfClause_sat_iff a' _).mpr ?_
      have hf_v : f < 2 * fv := hf_lt f hf
      have hf_eq : evalLitVal a' f = evalLitVal a f := evalLitVal_congr hcongr hf_v
      by_cases hall : (factors.all fun g => evalLitVal a g) = true
      · have hft : evalLitVal a f = true := (List.all_eq_true.mp hall) f hf
        exact ⟨f, by simp, hf_eq.trans hft⟩
      · have hfl : flip = false := Bool.eq_false_iff.mpr hall
        refine ⟨fvLit ^^^ 1, by simp, ?_⟩
        rw [evalLitVal_xor1, hfv_val, hfl]; rfl
    have hc_quot : ∀ res ∈ quotients, (cnfClause (fvLit :: res)).Sat a' := by
      intro res hr
      refine (cnfClause_sat_iff a' _).mpr ?_
      by_cases hall : (factors.all fun g => evalLitVal a g) = true
      · refine ⟨fvLit, by simp, ?_⟩
        rw [hfv_val]; exact hall
      · obtain ⟨f, hf, hff⟩ := exists_false_of_not_all hall
        have hent_f := (CNF.entails_clause_def.mp (hent f hf res hr)) a ha
        obtain ⟨l, hl, hval⟩ := (cnfClause_sat_iff a (f :: res)).mp hent_f
        rcases List.mem_cons.mp hl with rfl | hl_res
        · rw [hff] at hval; contradiction
        · have hl_lt : l < 2 * fv := hq_lt res hr l hl_res
          refine ⟨l, List.mem_cons.mpr (Or.inr hl_res), ?_⟩
          rw [evalLitVal_congr hcongr hl_lt]
          exact hval
    apply hunsat a'
    rw [cnfOfClauses_sat_iff]
    intro c hc
    simp only [bvaExtendFormula, List.mem_append, List.mem_map] at hc
    rcases hc with (hc | ⟨f, hf, rfl⟩) | ⟨res, hr, rfl⟩
    · exact (cnfOfClauses_sat_iff a' F_cur).mp ha' c hc
    · exact hc_bin f hf
    · exact hc_quot res hr

/-! ## 3. `FactorWitnessInv` Extension (`mono_formula` & `init_fresh_variable`) -/

public theorem factorWitnessInv_mono_formula {F0 : CNF Nat} {F_cur F_cur' : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : FactorWitnessInv F0 F_cur h vs)
    (hext' : ExtUnsatSound F0 h.cur_vars.toNat F_cur')
    (hEnt : (cnfOfClauses F_cur').Entails (cnfOfClauses F_cur)) :
    FactorWitnessInv F0 F_cur' h vs :=
  { cur_level_zero := hw.cur_level_zero
    ext_sound := hext'
    inconsistent_sound := fun hinc =>
      CNF.unsat_of_entails_unsat (hw.inconsistent_sound hinc) hEnt
    arena :=
      { len_ok := hw.arena.len_ok
        refs_wf := hw.arena.refs_wf
        shrk_term := hw.arena.shrk_term
        lits_lt := hw.arena.lits_lt
        entails := fun r hr hg => CNF.entails_clause_trans hEnt (hw.arena.entails r hr hg) }
    watches := factorWatchesInv_mono hEnt hw.watches
    trail_lits_lt := hw.trail_lits_lt
    trail_vars_nodup := hw.trail_vars_nodup
    vals_domain := hw.vals_domain
    vals_neg_iff := hw.vals_neg_iff
    trail_vals_true := hw.trail_vals_true
    vals_lvl_zero := hw.vals_lvl_zero
    vals_level0_sound := fun l hl h1 => CNF.entails_clause_trans hEnt (hw.vals_level0_sound l hl h1)
    trail_pos_inv := hw.trail_pos_inv
    vals_level0_rsn_none := hw.vals_level0_rsn_none
    srch_ok := hw.srch_ok }

public theorem factorWitnessInv_init_fresh_var {F0 : CNF Nat}
    {F_cur F_cur' : List (List Nat)} {h h' : FullHdr} {vs vs' : ArrVals}
    (hw : FactorWitnessInv F0 F_cur h vs)
    (hcl' : h'.cur_level = 0#64) (hcv' : h'.cur_vars.toNat = h.cur_vars.toNat + 1)
    (hinc' : h'.inconsistent = h.inconsistent) (hal' : h'.arena_len = h.arena_len)
    (hwl' : h'.wlen = h.wlen) (hte' : h'.trail_end = h.trail_end)
    (hext' : ExtUnsatSound F0 h'.cur_vars.toNat F_cur')
    (hEnt : (cnfOfClauses F_cur').Entails (cnfOfClauses F_cur))
    (har : vs'.arena = vs.arena) (hwstk : vs'.watch_stk = vs.watch_stk)
    (htrl : vs'.trail = vs.trail) (hlvl : vs'.level = vs.level)
    (htpos : vs'.trail_pos = vs.trail_pos) (hrsn : vs'.reason = vs.reason)
    (hval0 : vs'.values[2 * h.cur_vars.toNat]?.getD 1#8 = 0#8)
    (hval1 : vs'.values[2 * h.cur_vars.toNat + 1]?.getD 1#8 = 0#8)
    (hval_old : ∀ l, l < 2 * h.cur_vars.toNat → vs'.values[l]? = vs.values[l]?)
    (hwvec_z : ∀ k, k < 4 → vs'.watch_vec[4 * h.cur_vars.toNat + k]?.getD 1#32 = 0#32)
    (hwvec_old : ∀ i, i < 4 * h.cur_vars.toNat → vs'.watch_vec[i]? = vs.watch_vec[i]?) :
    FactorWitnessInv F0 F_cur' h' vs' := by
  have htr_lt : ∀ i, i < h'.trail_end.toNat →
      (vs'.trail[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat := by
    intro i hi
    rw [htrl]
    exact hw.trail_lits_lt i (hte' ▸ hi)
  have har' : ArenaClausesInv F_cur' h'.cur_vars.toNat h'.arena_len.toNat vs'.arena := by
    rw [har, hal', hcv']
    exact
      { len_ok := hw.arena.len_ok
        refs_wf := hw.arena.refs_wf
        shrk_term := hw.arena.shrk_term
        lits_lt := fun r hr hg l hl => Nat.lt_trans (hw.arena.lits_lt r hr hg l hl) (by omega)
        entails := fun r hr hg => CNF.entails_clause_trans hEnt (hw.arena.entails r hr hg) }
  have hfw0 : FactorWatchesInv F_cur' h.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      vs'.arena vs.watch_vec vs'.watch_stk := by
    rw [har, hal', hwl', hwstk]
    exact factorWatchesInv_mono hEnt hw.watches
  have hfw : FactorWatchesInv F_cur' h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      vs'.arena vs'.watch_vec vs'.watch_stk := by
    rw [hcv']
    refine factorWatchesInv_ext_var hfw0 hwvec_old ?_ ?_ ?_ ?_
    · have h1 := hwvec_z 1 (by omega)
      simp only [watchSize, show 2 * (2 * h.cur_vars.toNat) + 1 = 4 * h.cur_vars.toNat + 1 by omega]
      cases hget : vs'.watch_vec[4 * h.cur_vars.toNat + 1]? <;> simp_all
    · have h3 := hwvec_z 3 (by omega)
      simp only [watchSize,
        show 2 * (2 * h.cur_vars.toNat + 1) + 1 = 4 * h.cur_vars.toNat + 3 by omega]
      cases hget : vs'.watch_vec[4 * h.cur_vars.toNat + 3]? <;> simp_all
    · have h0 := hwvec_z 0 (by omega)
      simp only [watchOff, show 2 * (2 * h.cur_vars.toNat) = 4 * h.cur_vars.toNat + 0 by omega]
      cases hget : vs'.watch_vec[4 * h.cur_vars.toNat + 0]? <;> simp_all
    · have h2 := hwvec_z 2 (by omega)
      simp only [watchOff,
        show 2 * (2 * h.cur_vars.toNat + 1) = 4 * h.cur_vars.toNat + 2 by omega]
      cases hget : vs'.watch_vec[4 * h.cur_vars.toNat + 2]? <;> simp_all
  refine
    { cur_level_zero := hcl'
      ext_sound := hext'
      inconsistent_sound := fun hne => CNF.unsat_of_entails_unsat
        (hw.inconsistent_sound (hinc' ▸ hne)) hEnt
      arena := har'
      watches := hfw
      trail_lits_lt := fun i hi => by have := htr_lt i hi; omega
      trail_vars_nodup := fun i j hi hj => by
        rw [htrl]; exact hw.trail_vars_nodup i j (hte' ▸ hi) (hte' ▸ hj)
      vals_domain := fun l hl => by
        by_cases hlt : l < 2 * h.cur_vars.toNat
        · rw [hval_old l hlt]; exact hw.vals_domain l hlt
        · have : l = 2 * h.cur_vars.toNat ∨ l = 2 * h.cur_vars.toNat + 1 := by omega
          rcases this with rfl | rfl
          · left; cases hget : vs'.values[2 * h.cur_vars.toNat]? <;> simp_all
          · left; cases hget : vs'.values[2 * h.cur_vars.toNat + 1]? <;> simp_all
      vals_neg_iff := fun l hl => by
        by_cases hlt : l < 2 * h.cur_vars.toNat
        · have hl1 : l ^^^ 1 < 2 * h.cur_vars.toNat := Spec.Dense.xor1_lt_two_mul hlt
          rw [hval_old l hlt, hval_old (l ^^^ 1) hl1]
          exact hw.vals_neg_iff l hlt
        · have hcases : l = 2 * h.cur_vars.toNat ∨ l = 2 * h.cur_vars.toNat + 1 := by omega
          have hdiv := Proofs.Common.nat_xor1_div2 (2 * h.cur_vars.toNat)
          have hne : (2 * h.cur_vars.toNat) ^^^ 1 ≠ 2 * h.cur_vars.toNat :=
            litNeg_ne_self (2 * h.cur_vars.toNat)
          have hx0 : (2 * h.cur_vars.toNat) ^^^ 1 = 2 * h.cur_vars.toNat + 1 := by omega
          have hx1 : (2 * h.cur_vars.toNat + 1) ^^^ 1 = 2 * h.cur_vars.toNat := by
            rw [← hx0, Proofs.Common.nat_xor1_xor1]
          rcases hcases with rfl | rfl
          · rw [hx0]
            constructor <;> intro h_eq
            · cases hget : vs'.values[2 * h.cur_vars.toNat]? <;> simp_all
            · cases hget : vs'.values[2 * h.cur_vars.toNat + 1]? <;> simp_all
          · rw [hx1]
            constructor <;> intro h_eq
            · cases hget : vs'.values[2 * h.cur_vars.toNat + 1]? <;> simp_all
            · cases hget : vs'.values[2 * h.cur_vars.toNat]? <;> simp_all
      trail_vals_true := fun i hi => by
        have hi' : i < h.trail_end.toNat := hte' ▸ hi
        have hlt := hw.trail_lits_lt i hi'
        rw [htrl, hval_old _ hlt]
        exact hw.trail_vals_true i hi'
      vals_lvl_zero := fun l hl h1 => by
        by_cases hlt : l < 2 * h.cur_vars.toNat
        · rw [hval_old l hlt] at h1
          rw [hlvl]
          exact hw.vals_lvl_zero l hlt h1
        · have hcases : l = 2 * h.cur_vars.toNat ∨ l = 2 * h.cur_vars.toNat + 1 := by omega
          rcases hcases with rfl | rfl
          · cases hget : vs'.values[2 * h.cur_vars.toNat]? <;> simp_all
          · cases hget : vs'.values[2 * h.cur_vars.toNat + 1]? <;> simp_all
      vals_level0_sound := fun l hl h1 => by
        by_cases hlt : l < 2 * h.cur_vars.toNat
        · rw [hval_old l hlt] at h1
          exact CNF.entails_clause_trans hEnt (hw.vals_level0_sound l hlt h1)
        · have hcases : l = 2 * h.cur_vars.toNat ∨ l = 2 * h.cur_vars.toNat + 1 := by omega
          rcases hcases with rfl | rfl
          · cases hget : vs'.values[2 * h.cur_vars.toNat]? <;> simp_all
          · cases hget : vs'.values[2 * h.cur_vars.toNat + 1]? <;> simp_all
      trail_pos_inv := fun i hi => by
        rw [htpos, htrl]; exact hw.trail_pos_inv i (hte' ▸ hi)
      vals_level0_rsn_none := fun l hl h1 => by
        by_cases hlt : l < 2 * h.cur_vars.toNat
        · rw [hval_old l hlt] at h1
          rw [hrsn]
          exact hw.vals_level0_rsn_none l hlt h1
        · have hcases : l = 2 * h.cur_vars.toNat ∨ l = 2 * h.cur_vars.toNat + 1 := by omega
          rcases hcases with rfl | rfl
          · cases hget : vs'.values[2 * h.cur_vars.toNat]? <;> simp_all
          · cases hget : vs'.values[2 * h.cur_vars.toNat + 1]? <;> simp_all
      srch_ok := hal' ▸ har ▸ hw.srch_ok }

/-! ## 4. BVA Matrix, Row Entry, and Extraction Helpers -/

public theorem factorRowEntryOk_mono {F F' : List (List Nat)} {cv cv' al al' : Nat}
    {ar ar' : List (BitVec 32)} {f : Nat} {e : BitVec 32} {res : List Nat}
    (hcv : cv ≤ cv')
    (hEnt : (cnfOfClauses F').Entails (cnfOfClauses F))
    (href : e &&& 0x80000000#32 = 0#32 →
      e.toNat ∈ arenaClauseRefs ar al →
        e.toNat ∈ arenaClauseRefs ar' al' ∧
          arenaClauseGarb ar' e.toNat = arenaClauseGarb ar e.toNat ∧
          arenaClauseSize ar' e.toNat = arenaClauseSize ar e.toNat ∧
          arenaClauseLits ar' e.toNat = arenaClauseLits ar e.toNat)
    (he : FactorRowEntryOk F cv al ar f e res) :
    FactorRowEntryOk F' cv' al' ar' f e res := by
  dsimp only [FactorRowEntryOk] at he ⊢
  split at he
  · rename_i hflg
    split
    · rcases he with ⟨hq, hres, hent⟩
      exact ⟨by omega, hres, CNF.entails_clause_trans hEnt hent⟩
    · contradiction
  · rename_i hflg
    split
    · contradiction
    · have hflg0 : e &&& 0x80000000#32 = 0#32 := by grind
      rcases he with ⟨hmem, hgarb, hs3, hs5, hf, hp1, hp2⟩
      obtain ⟨hm', hg', hsz', hlits'⟩ := href hflg0 hmem
      exact ⟨hm', hg' ▸ hgarb, hsz' ▸ hs3, hsz' ▸ hs5, hlits' ▸ hf, hlits' ▸ hp1, hlits' ▸ hp2⟩

public theorem factorRowEntryOk_entails {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} {f : Nat} {e : BitVec 32} {res : List Nat}
    (ha : ArenaClausesInv F_cur cv al ar)
    (he : FactorRowEntryOk F_cur cv al ar f e res) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause (f :: res)) := by
  dsimp only [FactorRowEntryOk] at he
  split at he
  · rcases he with ⟨_, hres, hent⟩
    rw [hres]
    exact hent
  · exact entailsClause_of_perm he.2.2.2.2.2.2 (ha.entails e.toNat he.1 he.2.1)

public theorem factorRowEntryOk_lits_lt {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} {f : Nat} {e : BitVec 32} {res : List Nat}
    (ha : ArenaClausesInv F_cur cv al ar)
    (he : FactorRowEntryOk F_cur cv al ar f e res) :
    ∀ x ∈ res, x < 2 * cv := by
  dsimp only [FactorRowEntryOk] at he
  split at he
  · rcases he with ⟨hq, hres, _⟩
    intro x hx
    rw [hres, List.mem_singleton] at hx
    exact hx ▸ hq
  · intro x hx
    exact ha.lits_lt e.toNat he.1 he.2.1 x
      (he.2.2.2.2.2.2.mem_iff.mpr (List.mem_cons.mpr (Or.inr hx)))

public theorem factorRowEntryOk_nodup {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} {f : Nat} {e : BitVec 32} {res : List Nat}
    (hnd : ArenaVarsNodup al ar)
    (he : FactorRowEntryOk F_cur cv al ar f e res) :
    (res.map (· / 2)).Nodup := by
  dsimp only [FactorRowEntryOk] at he
  split at he
  · rcases he with ⟨_, hres, _⟩
    rw [hres]; simp
  · have hperm : (arenaClauseLits ar e.toNat).Perm (f :: res) := he.2.2.2.2.2.2
    have hnd_full : ((f :: res).map (· / 2)).Nodup :=
      (hperm.map (· / 2)).nodup_iff.mp (hnd e.toNat he.1 he.2.1)
    rw [List.map_cons, List.nodup_cons] at hnd_full
    exact hnd_full.2

public theorem factorBvaMatrixInv_mono {F F' : List (List Nat)} {h h' : FullHdr}
    {vs vs' : ArrVals} {step bump : Nat}
    (hm : FactorBvaMatrixInv F h vs step bump)
    (hsc : h'.scratch_cap = h.scratch_cap)
    (hcv : h.cur_vars.toNat ≤ h'.cur_vars.toNat)
    (hsb : vs'.scratch_buf = vs.scratch_buf)
    (hEnt : (cnfOfClauses F').Entails (cnfOfClauses F))
    (href : ∀ r, r ∈ arenaClauseRefs vs.arena h.arena_len.toNat →
      r ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat ∧
        arenaClauseGarb vs'.arena r = arenaClauseGarb vs.arena r ∧
        arenaClauseSize vs'.arena r = arenaClauseSize vs.arena r ∧
        arenaClauseLits vs'.arena r = arenaClauseLits vs.arena r) :
    FactorBvaMatrixInv F' h' vs' step bump := by
  rcases hm with ⟨h0, h1, hst, hb4, hbc, hrows⟩
  refine ⟨hsc ▸ h0, h1, hsc ▸ hst, hsc ▸ hb4, hsc ▸ hbc, ?_⟩
  intro r hr
  have hrr := hrows r hr
  simp only [hsc, hsb] at hrr ⊢
  refine ⟨by omega, hrr.2.1, hrr.2.2.1, hrr.2.2.2.1, hrr.2.2.2.2.1, ?_⟩
  intro m hm_lt
  obtain ⟨res, hxl, hnd, hre, hent, hback⟩ := hrr.2.2.2.2.2 m hm_lt
  refine ⟨res, fun x hx => Nat.lt_of_lt_of_le (hxl x hx) (by omega), hnd, ?_, ?_, ?_⟩
  · exact factorRowEntryOk_mono hcv hEnt (fun _ hmem => href _ hmem) hre
  · exact fun t ht => CNF.entails_clause_trans hEnt (hent t ht)
  · intro hpos
    obtain ⟨hpv, hre'⟩ := hback hpos
    exact ⟨hpv, factorRowEntryOk_mono hcv hEnt (fun _ hmem => href _ hmem) hre'⟩

public noncomputable def bvaFactors (sb : List (BitVec 32)) (k : Nat) : List Nat :=
  (List.range (k + 1)).map fun q => (sb[q]?.getD 0#32).toNat

public theorem bvaFactors_mem_iff {sb : List (BitVec 32)} {k f : Nat} :
    f ∈ bvaFactors sb k ↔ ∃ q, q ≤ k ∧ (sb[q]?.getD 0#32).toNat = f := by
  simp only [bvaFactors, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨q, hq, rfl⟩; exact ⟨q, by omega, rfl⟩
  · rintro ⟨q, hq, rfl⟩; exact ⟨q, by omega, rfl⟩

public noncomputable def bvaQuotients {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {bk bump : Nat} (hm : FactorBvaMatrixInv F_cur h vs (bk + 1) bump) : List (List Nat) :=
  let sc := factorStepsCap h.scratch_cap.toNat
  let qn := (vs.scratch_buf[2 * sc + bk]?.getD 0#32).toNat
  (List.range qn).map fun m =>
    if hlt : m < qn then
      Classical.choose ((hm.2.2.2.2.2 bk (Nat.lt_succ_self bk)).2.2.2.2.2 m hlt)
    else []

public theorem bvaQuotients_length {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {bk bump : Nat} (hm : FactorBvaMatrixInv F_cur h vs (bk + 1) bump) :
    (bvaQuotients hm).length =
      (vs.scratch_buf[2 * factorStepsCap h.scratch_cap.toNat + bk]?.getD 0#32).toNat := by
  simp [bvaQuotients]

public theorem bvaQuotients_spec {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {bk bump : Nat} (hm : FactorBvaMatrixInv F_cur h vs (bk + 1) bump)
    {m : Nat}
    (hm_lt : m < (vs.scratch_buf[2 * factorStepsCap h.scratch_cap.toNat + bk]?.getD 0#32).toNat) :
    let sc := factorStepsCap h.scratch_cap.toNat
    let ro := (vs.scratch_buf[sc + bk]?.getD 0#32).toNat
    let f_bk := (vs.scratch_buf[bk]?.getD 0#32).toNat
    let res := (bvaQuotients hm)[m]'(by rw [bvaQuotients_length]; exact hm_lt)
    (∀ x ∈ res, x < 2 * h.cur_vars.toNat) ∧
      (res.map (· / 2)).Nodup ∧
        FactorRowEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena f_bk
            (vs.scratch_buf[ro + m]?.getD 0#32) res ∧
          ∀ t ≤ bk, (cnfOfClauses F_cur).EntailsClause
            (cnfClause ((vs.scratch_buf[t]?.getD 0#32).toNat :: res)) := by
  simp only [bvaQuotients, List.getElem_map, List.getElem_range, hm_lt, ↓reduceDIte]
  have hs := Classical.choose_spec
    ((hm.2.2.2.2.2 bk (Nat.lt_succ_self bk)).2.2.2.2.2 m hm_lt)
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩

public theorem bvaQuotients_mem_entails {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {bk bump : Nat} (hm : FactorBvaMatrixInv F_cur h vs (bk + 1) bump)
    {res : List Nat} (hres : res ∈ bvaQuotients hm)
    {f : Nat} (hf : f ∈ bvaFactors vs.scratch_buf bk) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause (f :: res)) := by
  obtain ⟨t, ht, rfl⟩ := bvaFactors_mem_iff.mp hf
  simp only [bvaQuotients, List.mem_map, List.mem_range] at hres
  rcases hres with ⟨m, hm_lt, rfl⟩
  simp only [hm_lt, ↓reduceDIte]
  exact (Classical.choose_spec
    ((hm.2.2.2.2.2 bk (Nat.lt_succ_self bk)).2.2.2.2.2 m hm_lt)).2.2.2.1 t ht

public theorem bvaQuotients_mem_lt {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {bk bump : Nat} (hm : FactorBvaMatrixInv F_cur h vs (bk + 1) bump)
    {res : List Nat} (hres : res ∈ bvaQuotients hm) {x : Nat} (hx : x ∈ res) :
    x < 2 * h.cur_vars.toNat := by
  simp only [bvaQuotients, List.mem_map, List.mem_range] at hres
  rcases hres with ⟨m, hm_lt, rfl⟩
  simp only [hm_lt, ↓reduceDIte] at hx
  exact (Classical.choose_spec
    ((hm.2.2.2.2.2 bk (Nat.lt_succ_self bk)).2.2.2.2.2 m hm_lt)).1 x hx

public theorem bvaQuotients_getElem_mem {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {bk bump m : Nat} (hm : FactorBvaMatrixInv F_cur h vs (bk + 1) bump)
    (hm_lt : m < (vs.scratch_buf[2 * factorStepsCap h.scratch_cap.toNat + bk]?.getD 0#32).toNat) :
    (bvaQuotients hm)[m]'(by rw [bvaQuotients_length]; exact hm_lt) ∈ bvaQuotients hm :=
  List.getElem_mem _

end LeanQbe.T.Examples.Kissat.Proofs.Factor
