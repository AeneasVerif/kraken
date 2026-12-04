/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_substitute_arena
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_substitute_literal
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_dense_substitute
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared Helpers & Callee Wrappers for Equivalent-Literal Substitution (`Proofs.Sweep.SubstHelpers`)

Small-footprint `ArrSet` helpers and callee wrappers for sweep substitution. Provides:
1. Pure `BitVec`, list, and `LitEquiv` / CNF entailment helpers.
2. `ElsState` invariant package and `SweepDenseInvW` transitions (OOM, inconsistent, `repr`,
   `markGarb`, same-length arena rewrite, in-place arena shrink, watch-pop, watch-compact).
3. Small-footprint `ArrSet` carving/merging callee wrappers for `kissat_congruence_find`,
   `kissat_push_watch`, `kissat_assign_unit`, `kissat_new_binary_clause`,
   `kissat_sweep_substitute_arena`, `kissat_sweep_substitute_literal`, and `kissat_dense_propagate`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Forward

/-! ## 1. Pure `BitVec`, List & `LitEquiv` / CNF Helpers -/

public theorem els_bv8_zext32_eq0_iff (v : BitVec 8) :
    BitVec.setWidth 32 v = 0#32 ↔ v = 0#8 := by
  revert v; decide

public theorem els_bv8_sext32_eq0_iff (v : BitVec 8) :
    BitVec.signExtend 32 v = 0#32 ↔ v = 0#8 := by
  revert v; decide

public theorem els_xor1_lt {x n : Nat} (hx : x < 2 * n) : x ^^^ 1 < 2 * n := by
  have hdiv : (x ^^^ 1) / 2 = x / 2 := nat_xor1_div2 x
  omega

public theorem els_list_take_set_succ {α : Type _} (xs : List α) {n : Nat} (hn : n < xs.length)
    (x : α) : (xs.set n x).take (n + 1) = xs.take n ++ [x] := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_set]; omega
  · intro i hi1 _
    simp only [List.length_take, List.length_set] at hi1
    rw [List.getElem_take]
    by_cases hin : i < n
    · rw [List.getElem_set_ne (by omega),
        List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]
    · have hie : i = n := by omega
      subst hie
      rw [List.getElem_set_self (by rw [List.length_set]; exact hn),
        List.getElem_append_right (by rw [List.length_take]; omega)]
      simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hn)]

public theorem els_nodup_of_map_div2 {xs : List (BitVec 32)}
    (h : (xs.map fun x => x.toNat / 2).Nodup) : (xs.map BitVec.toNat).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h ⊢
    exact ⟨fun ⟨y, hy, hyx⟩ => h.1 ⟨y, hy, by omega⟩, ih h.2⟩

public theorem els_nodup_getElem_ne {α : Type _} :
    ∀ {xs : List α}, xs.Nodup → ∀ {i j : Nat} (hi : i < xs.length) (hj : j < xs.length),
      i ≠ j → xs[i]'hi ≠ xs[j]'hj
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: xs, hnd, 0, j + 1, _, hj, _ => fun heq => by
    simp only [List.nodup_cons, List.getElem_cons_zero, List.getElem_cons_succ] at hnd heq
    exact hnd.1 (heq ▸ List.getElem_mem _)
  | _ :: xs, hnd, i + 1, 0, hi, _, _ => fun heq => by
    simp only [List.nodup_cons, List.getElem_cons_zero, List.getElem_cons_succ] at hnd heq
    exact hnd.1 (heq.symm ▸ List.getElem_mem _)
  | _ :: xs, hnd, i + 1, j + 1, hi, hj, hne => by
    simp only [List.nodup_cons] at hnd
    exact els_nodup_getElem_ne hnd.2 (by simp at hi; exact hi) (by simp at hj; exact hj) (by omega)
  | _ :: _, _, 0, 0, _, _, hne => absurd rfl hne

private theorem els_nodup_length_le_range :
    ∀ (n : Nat) (xs : List Nat), xs.Nodup → (∀ x ∈ xs, x < n) → xs.length ≤ n
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, hlt => absurd (hlt x List.mem_cons_self) (Nat.not_lt_zero _)
  | n + 1, xs, hnd, hlt => by
    have hfilt_nd : (xs.filter (· != n)).Nodup := hnd.sublist List.filter_sublist
    have hfilt_lt : ∀ x ∈ xs.filter (· != n), x < n := fun x hx => by
      obtain ⟨hm, hne⟩ := List.mem_filter.mp hx
      have hxlt := hlt x hm
      have hxn : x ≠ n := bne_iff_ne.mp hne
      omega
    have hih := els_nodup_length_le_range n (xs.filter (· != n)) hfilt_nd hfilt_lt
    have hstep : xs.length ≤ (xs.filter (· != n)).length + 1 := by
      clear hfilt_nd hfilt_lt hih hlt
      induction xs with
      | nil => simp
      | cons y ys ih =>
        rw [List.nodup_cons] at hnd
        by_cases hyn : y = n
        · subst y
          have hnot : n ∉ ys := hnd.1
          have hall : ys.filter (· != n) = ys :=
            List.filter_eq_self.mpr fun z hz => bne_iff_ne.mpr fun h => hnot (h ▸ hz)
          simp [hall]
        · have hb : (y != n) = true := bne_iff_ne.mpr hyn
          simp only [List.filter_cons, hb, ↓reduceIte, List.length_cons]
          have := ih hnd.2
          omega
    omega

public theorem els_nodup_subset_length {n : Nat} {xs : List Nat} (hnd : xs.Nodup)
    (hlt : ∀ x ∈ xs, x < n) : xs.length ≤ n :=
  els_nodup_length_le_range n xs hnd hlt

public theorem els_entails_clause_subst {f : CNF Nat} {cs cs' : List Nat}
    (hmap : ∀ l ∈ cs, ∃ l' ∈ cs', LitEquiv f l l')
    (hc : f.EntailsClause (cnfClause cs)) : f.EntailsClause (cnfClause cs') := by
  rw [CNF.entails_clause_def] at hc ⊢
  intro α hα
  have h1 := (clauseEvalVal_iff α _).mpr (hc α hα)
  rw [← clauseEvalVal_iff]; rw [clauseEvalVal, List.any_eq_true] at h1 ⊢
  obtain ⟨l, hl, hsat⟩ := h1; obtain ⟨l', hl', heq⟩ := hmap l hl
  exact ⟨l', hl', by rw [← litEquiv_iff_eval.mp heq α hα]; exact hsat⟩

public theorem els_entails_bin_subst {f : CNF Nat} {a b a' b' : Nat}
    (ha : LitEquiv f a a') (hb : LitEquiv f b b')
    (hc : f.EntailsClause (cnfClause [a, b])) : f.EntailsClause (cnfClause [a', b']) :=
  els_entails_clause_subst (fun l hl => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact ⟨a', by simp, ha⟩
    · exact ⟨b', by simp, hb⟩) hc

public theorem els_entails_unit_of_dup {f : CNF Nat} {a : Nat}
    (hc : f.EntailsClause (cnfClause [a, a])) : f.EntailsClause (cnfClause [a]) :=
  els_entails_clause_subst (fun l hl => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with hl | hl <;> exact ⟨a, by simp, hl ▸ litEquiv_refl f a⟩) hc

public theorem els_litEquiv_entails_bin {f : CNF Nat} {a b : Nat} (h : LitEquiv f a b) :
    f.EntailsClause (cnfClause [a, b ^^^ 1]) ∧ f.EntailsClause (cnfClause [a ^^^ 1, b]) := by
  constructor <;> (
    rw [CNF.entails_clause_def]; intro α hα
    have e := litEquiv_iff_eval.mp h α hα
    rw [← clauseEvalVal_iff]
    simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false,
      show a ^^^ 1 = litNeg a from rfl, show b ^^^ 1 = litNeg b from rfl, evalLitVal_litNeg]
    rw [e]; cases evalLitVal α b <;> rfl)

public theorem els_litEquiv_unsat_contra {f : CNF Nat} {a b : Nat}
    (heqv : LitEquiv f a b) (ha : f.EntailsClause (cnfClause [a]))
    (hb : f.EntailsClause (cnfClause [b ^^^ 1])) : f.Unsat := by
  have hb' : f.EntailsClause (cnfClause [b]) :=
    els_entails_clause_subst (fun l hl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      subst hl; exact ⟨b, by simp, heqv⟩) ha
  exact dense_unsat_of_lit_neg hb' hb

public theorem els_vals_contra {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hd : SweepDenseInvW F0 F_cur h vs)
    {a b : Nat} (ha : a < 2 * h.cur_vars.toNat) (hb : b < 2 * h.cur_vars.toNat)
    (heqv : LitEquiv (cnfOfClauses F_cur) a b)
    (hva_nz : vs.values[a]?.getD 0#8 ≠ 0#8) (hvb_nz : vs.values[b]?.getD 0#8 ≠ 0#8)
    (hne : vs.values[a]?.getD 0#8 ≠ vs.values[b]?.getD 0#8) :
    (cnfOfClauses F_cur).Unsat := by
  have hl0 := hd.witness.toLevel0 hd.cur_level_zero
  rcases hl0.vals_domain a ha with ha0 | ha1 | haf
  · exact absurd ha0 hva_nz
  · rcases hl0.vals_domain b hb with hb0 | hb1 | hbf
    · exact absurd hb0 hvb_nz
    · exact absurd (ha1.trans hb1.symm) hne
    · exact els_litEquiv_unsat_contra heqv
        (dense_vals_true_entails hl0 ha ha1) (dense_vals_false_entails hl0 hb hbf)
  · rcases hl0.vals_domain b hb with hb0 | hb1 | hbf
    · exact absurd hb0 hvb_nz
    · exact els_litEquiv_unsat_contra (litEquiv_symm heqv)
        (dense_vals_true_entails hl0 hb hb1) (dense_vals_false_entails hl0 ha haf)
    · exact absurd (haf.trans hbf.symm) hne

public theorem els_unit_of_val {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hd : SweepDenseInvW F0 F_cur h vs)
    {a b : Nat} (ha : a < 2 * h.cur_vars.toNat)
    (heqv : LitEquiv (cnfOfClauses F_cur) a b) (hva_nz : vs.values[a]?.getD 0#8 ≠ 0#8) :
    ((0#32).slt ((vs.values[a]?.getD 0#8).signExtend 32) = true →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [b])) ∧
    ((0#32).slt ((vs.values[a]?.getD 0#8).signExtend 32) = false →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [b ^^^ 1])) := by
  have hl0 := hd.witness.toLevel0 hd.cur_level_zero
  have hsubst : ∀ {x y}, LitEquiv (cnfOfClauses F_cur) x y →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [x]) →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [y]) := fun {x y} hx he =>
    els_entails_clause_subst (fun l hl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      subst l; exact ⟨y, by simp, hx⟩) he
  rcases hl0.vals_domain a ha with ha0 | ha1 | haf
  · exact absurd ha0 hva_nz
  · refine ⟨fun _ => hsubst heqv (dense_vals_true_entails hl0 ha ha1), fun hf => ?_⟩
    rw [ha1] at hf; exfalso; revert hf; decide
  · refine ⟨fun ht => ?_, fun _ => hsubst (litEquiv_neg heqv)
      (dense_vals_false_entails hl0 ha haf)⟩
    rw [haf] at ht; exfalso; revert ht; decide

/-! ## 2. Arena Same-Length Rewrite & Watch-Pop Pure Helpers -/

public theorem arenaClausesInv_replaceSameLen {F_cur : List (List Nat)} {cv al cref : Nat}
    {ar ar' : List (BitVec 32)}
    (hal : al ≤ ar.length) (hlen' : ar'.length = ar.length)
    (ha : ArenaClausesInv F_cur cv al ar) (hnd : ArenaVarsNodup al ar)
    (href : cref ∈ arenaClauseRefs ar al)
    (hout : ∀ i, i < cref + 3 ∨ cref + 3 + arenaClauseSize ar cref ≤ i → ar'[i]? = ar[i]?)
    (hnew_lits_lt : ∀ l ∈ arenaClauseLits ar' cref, l < 2 * cv)
    (hnew_nd : ((arenaClauseLits ar' cref).map (· / 2)).Nodup)
    (hnew_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause (arenaClauseLits ar' cref))) :
    ArenaClausesInv F_cur cv al ar' ∧
    ArenaVarsNodup al ar' ∧
    arenaClauseRefs ar' al = arenaClauseRefs ar al := by
  have hwf := ha.refs_wf cref href
  have hsz_self : arenaClauseSize ar' cref = arenaClauseSize ar cref := by
    unfold arenaClauseSize; rw [hout (cref + 2) (Or.inl (by omega))]
  have hgb_self : arenaClauseGarb ar' cref = arenaClauseGarb ar cref := by
    unfold arenaClauseGarb arenaHdr; rw [hout cref (Or.inl (by omega))]
  have hnext : ∀ r ∈ arenaClauseRefs ar al, arenaNextOff ar' al r = arenaNextOff ar al r := by
    intro r hr
    by_cases hrc : r = cref
    · subst hrc
      exact arenaNextOff_congr_block (hout r (Or.inl (by omega)))
        (hout (r + 2) (Or.inl (by omega))) fun k hk _ => hout k (Or.inr hk)
    · have hdisj := arenaRefs_disjoint hr href hrc
      have hwf_r := ha.refs_wf r hr
      exact arenaNextOff_congr_block
        (hout r (by omega)) (hout (r + 2) (by omega)) (fun k hk1 hk2 => hout k (by omega))
  have hrefs : arenaClauseRefs ar' al = arenaClauseRefs ar al := arenaClauseRefs_congr hnext
  have hoth : ∀ r ∈ arenaClauseRefs ar al, r ≠ cref →
      arenaClauseSize ar' r = arenaClauseSize ar r ∧
      arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
      arenaClauseLits ar' r = arenaClauseLits ar r := by
    intro r hr hrc
    have hdisj := arenaRefs_disjoint hr href hrc
    have hwf_r := ha.refs_wf r hr
    have hblk : ∀ i, r ≤ i → i < r + 3 + arenaClauseSize ar r → ar'[i]? = ar[i]? :=
      fun i hi1 hi2 => hout i (by omega)
    have hsz : arenaClauseSize ar' r = arenaClauseSize ar r := by
      unfold arenaClauseSize; rw [hblk (r + 2) (by omega) (by omega)]
    have hgb : arenaClauseGarb ar' r = arenaClauseGarb ar r := by
      unfold arenaClauseGarb arenaHdr; rw [hblk r (by omega) (by omega)]
    have hlits : arenaClauseLits ar' r = arenaClauseLits ar r :=
      arenaClauseLits_eq_of_hold (by omega) (by rw [hlen', hsz]; omega) hsz
        fun k hk => hblk (r + 3 + k) (by omega) (by omega)
    exact ⟨hsz, hgb, hlits⟩
  refine ⟨⟨ha.len_ok, ?_, ?_, ?_, ?_⟩, ?_, hrefs⟩
  · intro r hr; rw [hrefs] at hr; rw [hnext r hr]
    by_cases hrc : r = cref
    · subst hrc; rw [hsz_self]; exact hwf
    · rw [(hoth r hr hrc).1]; exact ha.refs_wf r hr
  · intro r hr hshr; rw [hrefs] at hr
    have hwf_r := ha.refs_wf r hr
    have hshr0 : (arenaHdr ar r &&& 0x00800000#32) ≠ 0#32 := by
      by_cases hrc : r = cref
      · subst hrc; unfold arenaHdr at hshr ⊢; rwa [hout r (Or.inl (by omega))] at hshr
      · have hdisj := arenaRefs_disjoint hr href hrc
        unfold arenaHdr at hshr ⊢; rwa [hout r (by omega)] at hshr
    obtain ⟨t, ht1, ht2, hsent⟩ := ha.shrk_term r hr hshr0
    obtain ⟨t0, ht01, ht02, hnxt0, hsent0⟩ :=
      arenaNextOff_hits_sentinel hwf_r.1 hshr0 ht1 ht2 hsent
    have ht_eq : ar'[t0]? = ar[t0]? := by
      by_cases hrc : r = cref
      · subst hrc; exact hout t0 (Or.inr ht01)
      · have hdisj := arenaRefs_disjoint hr href hrc; exact hout t0 (by omega)
    refine ⟨t0, ?_, by omega, by rw [ht_eq]; exact hsent0⟩
    by_cases hrc : r = cref
    · subst hrc; rw [hsz_self]; exact ht01
    · rw [(hoth r hr hrc).1]; exact ht01
  · intro r hr hng; rw [hrefs] at hr
    by_cases hrc : r = cref
    · subst hrc; exact hnew_lits_lt
    · obtain ⟨_, hgb, hlits⟩ := hoth r hr hrc
      rw [hgb] at hng; rw [hlits]; exact ha.lits_lt r hr hng
  · intro r hr hng; rw [hrefs] at hr
    by_cases hrc : r = cref
    · subst hrc; exact hnew_ent
    · obtain ⟨_, hgb, hlits⟩ := hoth r hr hrc
      rw [hgb] at hng; rw [hlits]; exact ha.entails r hr hng
  · intro r hr hng; rw [hrefs] at hr
    by_cases hrc : r = cref
    · subst hrc; exact hnew_nd
    · obtain ⟨_, hgb, hlits⟩ := hoth r hr hrc
      rw [hgb] at hng; rw [hlits]; exact hnd r hr hng

/-- Popping `popK` words from the front of literal `l`'s watch slice preserves `DenseWatchesInv`. -/
public theorem denseWatchesInv_pop_slice {F_cur : List (List Nat)} {cv al wlen l popK : Nat}
    {ar wvec wstk : List (BitVec 32)}
    (hw : DenseWatchesInv F_cur cv al wlen ar wvec wstk)
    (hl : l < 2 * cv) (h2l1 : 2 * l + 1 < wvec.length) (hwlen32 : wlen < 2 ^ 32)
    (hpop : popK ≤ watchSize wvec l)
    (hsl' : DenseWatchSliceOk F_cur cv al ar wstk l (watchOff wvec l + popK)
      (watchSize wvec l - popK)) :
    let wvec' := (wvec.set (2 * l) (BitVec.ofNat 32 (watchOff wvec l + popK))).set
      (2 * l + 1) (BitVec.ofNat 32 (watchSize wvec l - popK))
    DenseWatchesInv F_cur cv al wlen ar wvec' wstk := by
  intro wvec'
  have hbd_l := hw.layout.bounds l hl
  have hoff32 : watchOff wvec l + popK < 2 ^ 32 := by omega
  have hsz32 : watchSize wvec l - popK < 2 ^ 32 := by omega
  have hoff_l' : watchOff wvec' l = watchOff wvec l + popK := by
    change (wvec'[2 * l]?.getD 0#32).toNat = watchOff wvec l + popK
    dsimp only [wvec']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega), Option.getD_some,
      bv32_ofNat_toNat hoff32]
  have hsz_l' : watchSize wvec' l = watchSize wvec l - popK := by
    change (wvec'[2 * l + 1]?.getD 0#32).toNat = watchSize wvec l - popK
    dsimp only [wvec']
    rw [List.getElem?_set_self (by rw [List.length_set]; exact h2l1), Option.getD_some,
      bv32_ofNat_toNat hsz32]
  have hoth : ∀ j ≠ l, watchOff wvec' j = watchOff wvec j ∧
      watchSize wvec' j = watchSize wvec j := fun j hne => by
    unfold watchOff watchSize; dsimp only [wvec']
    exact ⟨by rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)],
           by rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]⟩
  have hlay' : WatchStackLayout cv wlen wvec' wstk := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj
      by_cases hjl : j = l
      · subst hjl; rw [hoff_l', hsz_l']; omega
      · obtain ⟨ho, hs⟩ := hoth j hjl; rw [ho, hs]; exact hw.layout.bounds j hj
    · intro j hj hpos
      by_cases hjl : j = l
      · subst hjl; rw [hoff_l']; rw [hsz_l'] at hpos
        have := hw.layout.pos_off j hj (by omega); omega
      · obtain ⟨ho, hs⟩ := hoth j hjl; rw [ho]; rw [hs] at hpos
        exact hw.layout.pos_off j hj hpos
    · intro j1 j2 hj1 hj2 hne hp1 hp2
      have hb1 : watchOff wvec j1 ≤ watchOff wvec' j1 ∧
          watchOff wvec' j1 + watchSize wvec' j1 = watchOff wvec j1 + watchSize wvec j1 ∧
          0 < watchSize wvec j1 := by
        by_cases h1 : j1 = l
        · subst h1; rw [hoff_l', hsz_l']; rw [hsz_l'] at hp1; exact ⟨by omega, by omega, by omega⟩
        · obtain ⟨ho, hs⟩ := hoth j1 h1; rw [ho, hs]; exact ⟨Nat.le_refl _, rfl, hs ▸ hp1⟩
      have hb2 : watchOff wvec j2 ≤ watchOff wvec' j2 ∧
          watchOff wvec' j2 + watchSize wvec' j2 = watchOff wvec j2 + watchSize wvec j2 ∧
          0 < watchSize wvec j2 := by
        by_cases h2 : j2 = l
        · subst h2; rw [hoff_l', hsz_l']; rw [hsz_l'] at hp2; exact ⟨by omega, by omega, by omega⟩
        · obtain ⟨ho, hs⟩ := hoth j2 h2; rw [ho, hs]; exact ⟨Nat.le_refl _, rfl, hs ▸ hp2⟩
      have hd := hw.layout.disjoint j1 j2 hj1 hj2 hne hb1.2.2 hb2.2.2
      omega
    · intro j hj idx hidx
      by_cases hjl : j = l
      · subst hjl; rw [hoff_l']; rw [hsz_l'] at hidx
        simpa [Nat.add_assoc] using hw.layout.no_sentinel j hj (popK + idx) (by omega)
      · obtain ⟨ho, hs⟩ := hoth j hjl; rw [ho]; rw [hs] at hidx
        exact hw.layout.no_sentinel j hj idx hidx
  refine ⟨hlay', fun j hj => ?_⟩
  by_cases hjl : j = l
  · subst hjl; rw [hoff_l', hsz_l']; exact hsl'
  · obtain ⟨ho, hs⟩ := hoth j hjl; rw [ho, hs]; exact hw.slices j hj

/-- Compacting literal `ot`'s watch slice in-place from `watchSize` down to `newSz` preserves
`DenseWatchesInv`. -/
public theorem denseWatchesInv_compact_slice {F_cur : List (List Nat)} {cv al wlen ot newSz : Nat}
    {ar wvec wstk wstk' : List (BitVec 32)}
    (hw : DenseWatchesInv F_cur cv al wlen ar wvec wstk)
    (hot : ot < 2 * cv) (h2o1 : 2 * ot + 1 < wvec.length) (hle_sz : newSz ≤ watchSize wvec ot)
    (hout : ∀ idx, idx < watchOff wvec ot ∨ watchOff wvec ot + watchSize wvec ot ≤ idx →
      wstk'[idx]? = wstk[idx]?)
    (hsl' : DenseWatchSliceOk F_cur cv al ar wstk' ot (watchOff wvec ot) newSz) :
    let wvec' := wvec.set (2 * ot + 1) (BitVec.ofNat 32 newSz)
    DenseWatchesInv F_cur cv al wlen ar wvec' wstk' := by
  intro wvec'
  have hnsz32 : newSz < 2 ^ 32 := by
    have : watchSize wvec ot < 2 ^ 32 := (wvec[2 * ot + 1]?.getD 0#32).isLt; omega
  have hlay' := watchStackLayout_shrink_slice hw.layout hot h2o1 hle_sz hnsz32 hout
    (fun k hk => denseWatchSliceOk_ne_sentinel hsl' k hk)
  refine ⟨hlay', fun j hj => ?_⟩
  by_cases hjo : j = ot
  · subst hjo
    have ho : watchOff wvec' j = watchOff wvec j := by
      unfold watchOff; dsimp only [wvec']; rw [List.getElem?_set_ne (by omega)]
    have hs : watchSize wvec' j = newSz := by
      unfold watchSize; dsimp only [wvec']
      rw [List.getElem?_set_self h2o1, Option.getD_some, bv32_ofNat_toNat hnsz32]
    rw [ho, hs]; exact hsl'
  · have ho : watchOff wvec' j = watchOff wvec j := by
      unfold watchOff; dsimp only [wvec']; rw [List.getElem?_set_ne (by omega)]
    have hs : watchSize wvec' j = watchSize wvec j := by
      unfold watchSize; dsimp only [wvec']; rw [List.getElem?_set_ne (by omega)]
    rw [ho, hs]
    refine denseWatchSliceOk_relocate (fun k hk => ?_) (hw.slices j hj)
    by_cases hsz0 : watchSize wvec ot = 0
    · exact hout (watchOff wvec j + k) (by omega)
    · have hdisj := hw.layout.disjoint j ot hj hot hjo (by omega) (by omega)
      exact hout (watchOff wvec j + k) (by omega)

/-! ## 3. Shared `ElsState` Package & Transitions -/

/-- Unified invariant bundle for the 3 substitution functions (`as = sweepElsArArrs` or
`sweepDenseElsArrs`). -/
public structure ElsState (as : List ArrayFieldTag) (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (h : FullHdr) (vs : ArrVals) : Prop where
  frame : SweepDenseFrame h0 h
  cur_vars : h.cur_vars = h0.cur_vars
  fuel : h.fuel = h0.fuel
  bounds : SweepHdrBounds h
  inv : SweepDenseInvW F0 F_cur h vs
  lens : ArrLensOk h as vs
  unowned : ∀ a, a ∉ as → vs a = vs0 a
  repr : CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr
  refs : arenaClauseRefs vs.arena h.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat

public theorem elsState_refl {as : List ArrayFieldTag} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 : FullHdr} {vs0 : ArrVals} (hb : SweepHdrBounds h0) (hi : SweepDenseInvW F0 F_cur h0 vs0)
    (hl : ArrLensOk h0 as vs0) (hr : CongReprInv F_cur (2 * h0.cur_vars.toNat) vs0.repr) :
    ElsState as F0 F_cur h0 vs0 h0 vs0 :=
  ⟨SweepDenseFrame.refl hi.cur_level_zero, rfl, rfl, hb, hi, hl, fun _ _ => rfl, hr, rfl⟩

public theorem elsState_set_oom {as : List ArrayFieldTag} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : ElsState as F0 F_cur h0 vs0 h vs) (v : BitVec 64) :
    ElsState as F0 F_cur h0 vs0 (h.set_oom v) vs :=
  { frame := st.frame.trans (sweepDenseFrame_set_oom st.inv.cur_level_zero v)
    cur_vars := st.cur_vars
    fuel := st.fuel
    bounds := sweepHdrBounds_set_oom st.bounds v
    inv := sweepDenseInvW_congr st.inv rfl rfl rfl rfl st.inv.cur_level_zero rfl
      st.inv.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl st.inv.lit_marks_clear
    lens := arrLensOk_congr_hdr rfl st.lens
    unowned := st.unowned
    repr := st.repr
    refs := st.refs }

public theorem elsState_set_inconsistent {as : List ArrayFieldTag} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    (st : ElsState as F0 F_cur h0 vs0 h vs) (huns : (cnfOfClauses F_cur).Unsat) :
    ElsState as F0 F_cur h0 vs0 (h.set_inconsistent 1#64) vs :=
  { frame := st.frame.trans (sweepDenseFrame_set_inconsistent st.inv.cur_level_zero 1#64)
    cur_vars := st.cur_vars
    fuel := st.fuel
    bounds := sweepHdrBounds_set_inconsistent st.bounds 1#64
    inv := sweepDenseInvW_congr st.inv rfl rfl rfl rfl st.inv.cur_level_zero rfl
      (fun _ => huns) rfl rfl rfl rfl rfl rfl rfl rfl rfl st.inv.lit_marks_clear
    lens := arrLensOk_congr_hdr rfl st.lens
    unowned := st.unowned
    repr := st.repr
    refs := st.refs }

public theorem elsState_set_repr {as : List ArrayFieldTag} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : ElsState as F0 F_cur h0 vs0 h vs)
    (hmem : .repr ∈ as) {repr' : List (BitVec 32)} (hlen : repr'.length = 2 * h.max_vars.toNat)
    (hrepr' : CongReprInv F_cur (2 * h.cur_vars.toNat) repr') :
    ElsState as F0 F_cur h0 vs0 h { vs with repr := repr' } :=
  { frame := st.frame
    cur_vars := st.cur_vars
    fuel := st.fuel
    bounds := st.bounds
    inv := sweepDenseInvW_congr st.inv rfl rfl rfl rfl st.inv.cur_level_zero rfl
      st.inv.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl st.inv.lit_marks_clear
    lens := fun a ha => by cases a <;> first | exact hlen | exact st.lens _ ha
    unowned := fun a ha => by
      cases a <;> first | exact absurd hmem ha | exact st.unowned _ ha
    repr := hrepr'
    refs := st.refs }

public theorem elsState_set_repr_lm_tmp {as : List ArrayFieldTag} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    (st : ElsState as F0 F_cur h0 vs0 h vs)
    (hr : .repr ∈ as) (hlm : .lit_mark ∈ as) (htmp : .tmp_lits ∈ as)
    {repr' : List (BitVec 32)} {lm' : List (BitVec 8)} {tmp' : List (BitVec 32)}
    (hr_len : repr'.length = 2 * h.max_vars.toNat) (hlm_len : lm'.length = 2 * h.max_vars.toNat)
    (htmp_len : tmp'.length = h.max_vars.toNat)
    (hclear : ∀ l < 2 * h.max_vars.toNat, lm'[l]?.getD 0#8 = 0#8)
    (hrepr' : CongReprInv F_cur (2 * h.cur_vars.toNat) repr') :
    ElsState as F0 F_cur h0 vs0 h { vs with repr := repr', lit_mark := lm', tmp_lits := tmp' } :=
  { frame := st.frame
    cur_vars := st.cur_vars
    fuel := st.fuel
    bounds := st.bounds
    inv := sweepDenseInvW_congr st.inv rfl rfl rfl rfl st.inv.cur_level_zero rfl
      st.inv.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl hclear
    lens := fun a ha => by
      cases a <;> first | exact hr_len | exact hlm_len | exact htmp_len | exact st.lens _ ha
    unowned := fun a ha => by
      cases a <;> first
        | exact absurd hr ha | exact absurd hlm ha | exact absurd htmp ha | exact st.unowned _ ha
    repr := hrepr'
    refs := st.refs }

public theorem elsState_set_sweep_flags_repr {as : List ArrayFieldTag} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    (st : ElsState as F0 F_cur h0 vs0 h vs)
    (hfl_m : .flags ∈ as) (hr_m : .repr ∈ as)
    {fl' repr' : List (BitVec 32)} (sc' : BitVec 64)
    (hfl_len : fl'.length = h.max_vars.toNat) (hr_len : repr'.length = 2 * h.max_vars.toNat)
    (hrepr' : CongReprInv F_cur (2 * h.cur_vars.toNat) repr') :
    ElsState as F0 F_cur h0 vs0 (h.set_sweep_cnt sc') { vs with flags := fl', repr := repr' } :=
  { frame := st.frame.trans (sweepDenseFrame_set_sweep_cnt st.inv.cur_level_zero sc')
    cur_vars := st.cur_vars
    fuel := st.fuel
    bounds := sweepHdrBounds_set_sweep_cnt st.bounds sc'
    inv := sweepDenseInvW_congr st.inv rfl rfl rfl rfl st.inv.cur_level_zero rfl
      st.inv.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl st.inv.lit_marks_clear
    lens := fun a ha => by
      cases a <;> first | exact hfl_len | exact hr_len | exact st.lens _ ha
    unowned := fun a ha => by
      cases a <;> first | exact absurd hfl_m ha | exact absurd hr_m ha | exact st.unowned _ ha
    repr := hrepr'
    refs := st.refs }

public theorem elsState_markGarb {as : List ArrayFieldTag} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    (st : ElsState as F0 F_cur h0 vs0 h vs) (har_m : .arena ∈ as)
    {cref : Nat} (href : cref ∈ arenaClauseRefs vs.arena h.arena_len.toNat) (ag' : BitVec 64) :
    let ar' := vs.arena.set cref (arenaHdr vs.arena cref ||| 0x00080000#32)
    ElsState as F0 F_cur h0 vs0 (h.set_arena_garbage ag') { vs with arena := ar' } ∧
    arenaClauseRefs ar' h.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat := by
  intro ar'
  have har_len : vs.arena.length = h.arena_cap.toNat := st.lens .arena har_m
  have hal : h.arena_len.toNat ≤ vs.arena.length := by
    have := st.bounds.dense.arena_len_le; omega
  obtain ⟨hrefs, ha', hnd', _, _⟩ := arenaClausesInv_markGarb hal st.inv.witness.arena href
  have hwat' := modeWatchesInv_with_refs st.inv.witness.watches (fun r hr => hrefs ▸ hr)
  have hw' := coreWitnessInv_update_arena_watches_lvl0 (h' := h.set_arena_garbage ag')
    (vs' := { vs with arena := ar' }) st.inv.witness st.inv.cur_level_zero rfl
    st.inv.cur_level_zero rfl st.inv.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl ha' hwat'
    (by
      change arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar'
      exact arenaLargeSrchOk_markGarb hal st.inv.witness.arena href st.inv.witness.srch_ok)
  refine ⟨?_, hrefs⟩
  exact
    { frame := st.frame.trans (sweepDenseFrame_set_arena_garbage st.inv.cur_level_zero ag')
      cur_vars := st.cur_vars
      fuel := st.fuel
      bounds := sweepHdrBounds_set_arena_garbage st.bounds ag'
      inv := ⟨hw', st.inv.cur_level_zero, st.inv.lit_marks_clear, hnd' st.inv.arena_nodup,
        st.inv.dense_nz⟩
      lens := fun a ha => by
        cases a with
        | arena => change ar'.length = h.arena_cap.toNat; simp [ar', har_len]
        | _ => exact st.lens _ ha
      unowned := fun a ha => by
        cases a <;> first | exact absurd har_m ha | exact st.unowned _ ha
      repr := st.repr
      refs := hrefs.trans st.refs }

public theorem elsState_update_arena {as : List ArrayFieldTag} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    (st : ElsState as F0 F_cur h0 vs0 h vs) (har_m : .arena ∈ as)
    {ar' : List (BitVec 32)} (har_len' : ar'.length = h.arena_cap.toNat)
    (ha' : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar')
    (hnd' : ArenaVarsNodup h.arena_len.toNat ar')
    (hrefs : arenaClauseRefs ar' h.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat)
    (hsrch' : arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar') :
    ElsState as F0 F_cur h0 vs0 h { vs with arena := ar' } := by
  have hwat' := modeWatchesInv_with_refs st.inv.witness.watches (fun r hr => hrefs ▸ hr)
  have hw' := coreWitnessInv_update_arena_watches_lvl0 (h' := h)
    (vs' := { vs with arena := ar' }) st.inv.witness st.inv.cur_level_zero rfl
    st.inv.cur_level_zero rfl st.inv.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl ha' hwat'
    hsrch'
  exact
    { frame := st.frame
      cur_vars := st.cur_vars
      fuel := st.fuel
      bounds := st.bounds
      inv := ⟨hw', st.inv.cur_level_zero, st.inv.lit_marks_clear, hnd', st.inv.dense_nz⟩
      lens := fun a ha => by
        cases a with
        | arena => exact har_len'
        | _ => exact st.lens _ ha
      unowned := fun a ha => by
        cases a <;> first | exact absurd har_m ha | exact st.unowned _ ha
      repr := st.repr
      refs := hrefs.trans st.refs }

public theorem elsState_watchPop {as : List ArrayFieldTag} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    (st : ElsState as F0 F_cur h0 vs0 h vs) (hwv_m : .watch_vec ∈ as)
    {l popK : Nat} (hl : l < 2 * h.cur_vars.toNat) (hpop : popK ≤ watchSize vs.watch_vec l)
    (wu' : BitVec 64)
    (hsl' : DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk l
      (watchOff vs.watch_vec l + popK) (watchSize vs.watch_vec l - popK)) :
    let wvec' := (vs.watch_vec.set (2 * l) (BitVec.ofNat 32 (watchOff vs.watch_vec l + popK))).set
      (2 * l + 1) (BitVec.ofNat 32 (watchSize vs.watch_vec l - popK))
    ElsState as F0 F_cur h0 vs0 (h.set_wusable wu') { vs with watch_vec := wvec' } := by
  intro wvec'
  have hwc := st.bounds.dense.wcap_lt; unfold dimacsBound at hwc
  have hwl_le := st.bounds.dense.wlen_le
  have hcv_le := st.bounds.dense.cur_vars_le
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat := st.lens .watch_vec hwv_m
  have hdm : h.dense_mode ≠ 0#64 := st.inv.dense_nz
  have hdw : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    have hmw := st.inv.witness.watches; simp only [ModeWatchesInv, hdm, ↓reduceIte] at hmw
    exact hmw
  have hdw' := denseWatchesInv_pop_slice hdw hl (by omega) (by omega) hpop hsl'
  have hmw' : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      vs.arena wvec' vs.watch_stk := by
    simp only [ModeWatchesInv, hdm, ↓reduceIte]; exact hdw'
  have hw' := coreWitnessInv_update_arena_watches_lvl0 (h' := h.set_wusable wu')
    (vs' := { vs with watch_vec := wvec' }) st.inv.witness st.inv.cur_level_zero rfl
    st.inv.cur_level_zero rfl st.inv.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl
    st.inv.witness.arena hmw' st.inv.witness.srch_ok
  exact
    { frame := st.frame.trans (sweepDenseFrame_set_wusable st.inv.cur_level_zero wu')
      cur_vars := st.cur_vars
      fuel := st.fuel
      bounds := sweepHdrBounds_set_wusable st.bounds wu'
      inv := ⟨hw', st.inv.cur_level_zero, st.inv.lit_marks_clear, st.inv.arena_nodup, hdm⟩
      lens := fun a ha => by
        cases a with
        | watch_vec => change wvec'.length = 4 * h.max_vars.toNat; simp [wvec', hwv_len]
        | _ => exact st.lens _ ha
      unowned := fun a ha => by
        cases a <;> first | exact absurd hwv_m ha | exact st.unowned _ ha
      repr := st.repr
      refs := st.refs }

public theorem elsState_watchCompact {as : List ArrayFieldTag} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    (st : ElsState as F0 F_cur h0 vs0 h vs)
    (hwv_m : .watch_vec ∈ as) (hws_m : .watch_stk ∈ as)
    {ot newSz : Nat} (hot : ot < 2 * h.cur_vars.toNat) (hle_sz : newSz ≤ watchSize vs.watch_vec ot)
    {wstk' : List (BitVec 32)} (hws_len : wstk'.length = h.wcap.toNat)
    (hout : ∀ idx, idx < watchOff vs.watch_vec ot ∨
      watchOff vs.watch_vec ot + watchSize vs.watch_vec ot ≤ idx →
      wstk'[idx]? = vs.watch_stk[idx]?)
    (hsl' : DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena wstk' ot
      (watchOff vs.watch_vec ot) newSz)
    (wu' nb' : BitVec 64) :
    let wvec' := vs.watch_vec.set (2 * ot + 1) (BitVec.ofNat 32 newSz)
    ElsState as F0 F_cur h0 vs0 ((h.set_wusable wu').set_num_binary nb')
      { vs with watch_vec := wvec', watch_stk := wstk' } := by
  intro wvec'
  have hcv_le := st.bounds.dense.cur_vars_le
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat := st.lens .watch_vec hwv_m
  have hdm : h.dense_mode ≠ 0#64 := st.inv.dense_nz
  have hdw : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    have hmw := st.inv.witness.watches; simp only [ModeWatchesInv, hdm, ↓reduceIte] at hmw
    exact hmw
  have hdw' := denseWatchesInv_compact_slice hdw hot (by omega) hle_sz hout hsl'
  have hmw' : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      vs.arena wvec' wstk' := by
    simp only [ModeWatchesInv, hdm, ↓reduceIte]; exact hdw'
  have hw' := coreWitnessInv_update_arena_watches_lvl0
    (h' := (h.set_wusable wu').set_num_binary nb')
    (vs' := { vs with watch_vec := wvec', watch_stk := wstk' }) st.inv.witness
    st.inv.cur_level_zero rfl st.inv.cur_level_zero rfl st.inv.witness.inconsistent_sound
    rfl rfl rfl rfl rfl rfl st.inv.witness.arena hmw' st.inv.witness.srch_ok
  exact
    { frame := (st.frame.trans (sweepDenseFrame_set_wusable st.inv.cur_level_zero wu')).trans
        (sweepDenseFrame_set_num_binary (h := h.set_wusable wu') st.inv.cur_level_zero nb')
      cur_vars := st.cur_vars
      fuel := st.fuel
      bounds := sweepHdrBounds_set_num_binary (sweepHdrBounds_set_wusable st.bounds wu') nb'
      inv := ⟨hw', st.inv.cur_level_zero, st.inv.lit_marks_clear, st.inv.arena_nodup, hdm⟩
      lens := fun a ha => by
        cases a with
        | watch_vec => change wvec'.length = 4 * h.max_vars.toNat; simp [wvec', hwv_len]
        | watch_stk => exact hws_len
        | _ => exact st.lens _ ha
      unowned := fun a ha => by
        cases a <;> first | exact absurd hwv_m ha | exact absurd hws_m ha | exact st.unowned _ ha
      repr := st.repr
      refs := st.refs }

/-! ## 4. Small-Footprint `ArrSet` Callee Wrappers -/

private theorem sep_carve_single {P0 P1 P2 P3 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ (P1 ⋆ P2) ⋆ P3) m ↔ (P1 ⋆ (P0 ⋆ P2 ⋆ P3)) m := by
  have heq : (P0 ⋆ (P1 ⋆ P2) ⋆ P3) = (P1 ⋆ (P0 ⋆ P2 ⋆ P3)) := by ac_rfl
  rw [heq]

private theorem sep_carve_sub {P0 P1 P2 P3 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ (P1 ⋆ P2) ⋆ P3) m ↔ (P0 ⋆ P1 ⋆ (P2 ⋆ P3)) m := by
  have heq : (P0 ⋆ (P1 ⋆ P2) ⋆ P3) = (P0 ⋆ P1 ⋆ (P2 ⋆ P3)) := by ac_rfl
  rw [heq]

private theorem sep_carve_push3 {P0 P1 P2 P3 P4 P5 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ (P1 ⋆ (P2 ⋆ (P3 ⋆ P4))) ⋆ P5) m ↔ (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ (P4 ⋆ P5)) m := by
  have heq : (P0 ⋆ (P1 ⋆ (P2 ⋆ (P3 ⋆ P4))) ⋆ P5) = (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ (P4 ⋆ P5)) := by ac_rfl
  rw [heq]

/-- Wrapper for `kissat_congruence_find(h.repr, l)` over any `ArrSet` containing `.repr`. -/
public theorem els_call_cong_find {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {as : List ArrayFieldTag} (hnd : as.Nodup) (hmem : .repr ∈ as)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {l : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (st : ElsState as F0 F_cur h0 vs0 h vs) (hl : l.toNat < 2 * h.cur_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ R) m)
    (hk : ∀ (r : BitVec 32) (repr' : List (BitVec 32)) (m' : Mem 64),
      let vs' := { vs with repr := repr' }
      ElsState as F0 F_cur h0 vs0 h vs' →
      r.toNat ≤ l.toNat → r.toNat < 2 * h.cur_vars.toNat →
      LitEquiv (cnfOfClauses F_cur) l.toNat r.toNat →
      (Eq (h.At hp) ⋆ ArrSet h as vs' ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i32]) (bs := [i32]) "kissat_congruence_find"
        (Arg.var h.repr, Arg.var l, ()) k) m := by
  have hsub : [.repr] ⊆ as := by intro a ha; simp at ha; subst ha; exact hmem
  have hcarve := ArrSet.carve (h := h) (as := as) (vs := vs) [.repr] hsub hnd (by decide)
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp] at hcarve
  rw [hcarve] at hm
  refine wp_call_of_spec _ k (hFind (h.repr, l, ()) m _ X ?_)
  refine ⟨F_cur, 2 * h.cur_vars.toNat, vs.repr,
    Eq (h.At hp) ⋆ ArrSet h (as.filter (· ∉ [.repr])) vs ⋆ R,
    st.repr, hl, sep_carve_single.mp hm, ?_⟩
  intro r repr' m' hlen' hinv' hle hlt heqv hm'
  let vs' := { vs with repr := repr' }
  have hlen_rp : repr'.length = 2 * h.max_vars.toNat := hlen'.trans (st.lens .repr hmem)
  have st' : ElsState as F0 F_cur h0 vs0 h vs' := elsState_set_repr st hmem hlen_rp hinv'
  have hcarve' := ArrSet.carve (h := h) (as := as) (vs := vs') [.repr] hsub hnd (by decide)
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp] at hcarve'
  have hrest : ArrSet h (as.filter (· ∉ [.repr])) vs' =
      ArrSet h (as.filter (· ∉ [.repr])) vs := by
    refine ArrSet.congr_vals fun a ha => ?_
    have hne : a ≠ .repr := by simpa [List.mem_filter] using (List.mem_filter.mp ha).2
    cases a <;> first | exact absurd rfl hne | rfl
  refine hk r repr' m' st' hle hlt heqv ?_
  rw [hcarve', hrest]
  exact sep_carve_single.mpr hm'

/-- Wrapper for `kissat_assign_unit(hp, u)` over any `ArrSet` containing `assignUnitArrs`. -/
public theorem els_call_assign_unit {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hUnit : Γ.Has "kissat_assign_unit" Clause.assignUnitSpec)
    {as : List ArrayFieldTag} (hnd : as.Nodup) (hsub : assignUnitArrs ⊆ as)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {u : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (st : ElsState as F0 F_cur h0 vs0 h vs) (hu_lt : u.toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [u.toNat]))
    (hm : (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ R) m)
    (hk : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElsState as F0 F_cur h0 vs0 h' vs' →
      vs'.tmp_lits = vs.tmp_lits → vs'.work_stk2 = vs.work_stk2 →
      (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
      (Eq (h'.At hp) ⋆ ArrSet h' as vs' ⋆ R) m' →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i32]) (bs := [.bool]) "kissat_assign_unit"
        (Arg.var hp, Arg.var u, ()) k) m := by
  have hnd_au : assignUnitArrs.Nodup := by decide
  have hcarve := ArrSet.carve (h := h) (as := as) (vs := vs) assignUnitArrs hsub hnd hnd_au
  rw [hcarve] at hm
  refine wp_call_of_spec _ k (hUnit (hp, u, ()) m _ X ?_)
  have hau : AssignUnitOk F0 F_cur h vs :=
    ⟨st.bounds.dense.max_vars_lt, st.bounds.dense.cur_vars_le, st.bounds.dense.trail_end_le,
     st.bounds.dense.propagated_le, h.cur_level.isLt, arrLensOk_subset hsub st.lens,
     coreWitnessInv_to_clauseTrailOk st.inv.witness⟩
  refine ⟨F0, F_cur, h, vs, ArrSet h (as.filter (· ∉ assignUnitArrs)) vs ⋆ R,
    hau, fun _ => hent, sep_carve_sub.mp hm, ?_⟩
  intro ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' vs' m'
  dsimp only
  intro hpost hm'
  let h' := assignUnitHdr h te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss'
  have hfrStep : SweepDenseFrame h h' :=
    sweepDenseFrame_of_assignUnitHdr _ _ _ _ _ _ _ _ _ _ _ hpost.cur_level_zero
  have hb' : SweepHdrBounds h' :=
    sweepHdrBounds_of_assignUnitHdr st.bounds _ _ _ _ _ _ _ _ _ _ _
      hpost.ok_post.trail_end_le hpost.ok_post.propagated_le
  have hlm_eq : vs'.lit_mark = vs.lit_mark := hpost.unowned_eq .lit_mark (by decide)
  have hrepr_eq : vs'.repr = vs.repr := hpost.unowned_eq .repr (by decide)
  have hinv' : SweepDenseInvW F0 F_cur h' vs' :=
    sweepDenseInvW_of_assignUnit st.inv ok hfrStep rfl rfl hpost
      (hpost.unowned_eq .arena (by decide)) (hpost.unowned_eq .watch_vec (by decide))
      (hpost.unowned_eq .watch_stk (by decide))
      (by rw [hlm_eq]; exact st.inv.lit_marks_clear)
  have hlen' : ArrLensOk h' as vs' :=
    arrLensOk_merge rfl st.lens hpost.ok_post.arr_lens hpost.unowned_eq
  have hun' : ∀ a, a ∉ as → vs' a = vs0 a := fun a ha =>
    (hpost.unowned_eq a fun hm => ha (hsub hm)).trans (st.unowned a ha)
  have hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr := by
    rw [hrepr_eq]; exact st.repr
  have st' : ElsState as F0 F_cur h0 vs0 h' vs' :=
    ⟨st.frame.trans hfrStep, st.cur_vars, st.fuel, hb', hinv', hlen', hun', hrepr',
     by rw [show vs'.arena = vs.arena from hpost.unowned_eq .arena (by decide)]; exact st.refs⟩
  obtain ⟨_, h2⟩ := arrSet_carve_sub_congr (h := h) (h' := h') hsub hnd hnd_au rfl hpost.unowned_eq
  have hrest_eq : ArrSet h (as.filter (· ∉ assignUnitArrs)) vs =
      ArrSet h' (as.filter (· ∉ assignUnitArrs)) vs' := by
    rw [ArrSet.congr_hdr (h' := h') rfl]
    refine ArrSet.congr_vals fun a ha => ?_
    exact (hpost.unowned_eq a (by simpa [List.mem_filter] using (List.mem_filter.mp ha).2)).symm
  refine hk ok h' vs' m' st' (hpost.unowned_eq .tmp_lits (by decide))
    (hpost.unowned_eq .work_stk2 (by decide)) (hpost.on_false_lt hu_lt) ?_
  rw [h2, ← hrest_eq]
  exact sep_carve_sub.mpr hm'

/-- Wrapper for `kissat_new_binary_clause(hp, a, b)` over any `ArrSet` containing `addBinArrs`. -/
public theorem els_call_add_bin {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hAddBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    {as : List ArrayFieldTag} (hnd : as.Nodup) (hsub : addBinArrs ⊆ as)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {a b : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (st : ElsState as F0 F_cur h0 vs0 h vs)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat]))
    (hm : (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ R) m)
    (hk : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElsState as F0 F_cur h0 vs0 h' vs' →
      vs'.work_stk2 = vs.work_stk2 →
      (r = 20#64 → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
      (Eq (h'.At hp) ⋆ ArrSet h' as vs' ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i32]) (bs := [i64]) "kissat_new_binary_clause"
        (Arg.var hp, Arg.var a, Arg.var b, ()) k) m := by
  have hnd_ab : addBinArrs.Nodup := by decide
  have hcarve := ArrSet.carve (h := h) (as := as) (vs := vs) addBinArrs hsub hnd hnd_ab
  rw [hcarve] at hm
  refine wp_call_of_spec _ k (hAddBin (hp, a, b, ()) m _ X ?_)
  dsimp only [addBinTopSpec, addBinSpec]
  have hab : AddBinOk F0 F_cur h vs :=
    ⟨st.bounds.dense.max_vars_lt, st.bounds.dense.wcap_lt, st.bounds.dense.cur_vars_le,
     st.bounds.dense.wlen_le, st.bounds.dense.trail_end_le, st.bounds.dense.propagated_le,
     st.inv.cur_level_zero, arrLensOk_subset hsub st.lens,
     coreWitnessInv_to_clauseTrailOk st.inv.witness, modeWatchesInv_layout st.inv.witness.watches⟩
  refine ⟨F0, F_cur, h, vs, ArrSet h (as.filter (· ∉ addBinArrs)) vs ⋆ R,
    hab, ⟨F_cur, h.arena_len.toNat, vs.arena, st.inv.witness.watches⟩,
    fun _ _ => hent, sep_carve_sub.mp hm, ?_⟩
  intro r te' unass' unfl' wlen' wu' nb' oom' inc' vs' m' hpost hm'
  let h' := addBinHdr h te' unass' unfl' wlen' wu' nb' oom' inc'
  have hfrStep : SweepDenseFrame h h' :=
    sweepDenseFrame_of_addBinHdr _ _ _ _ _ _ _ _ st.inv.cur_level_zero
  have hb' : SweepHdrBounds h' :=
    sweepHdrBounds_of_addBinHdr st.bounds _ _ _ _ _ _ _ _
      hpost.ok.trail_end_le hpost.ok.wlen_le hpost.ok.propagated_le
  have hlm_eq : vs'.lit_mark = vs.lit_mark := hpost.unowned_eq .lit_mark (by decide)
  have hrepr_eq : vs'.repr = vs.repr := hpost.unowned_eq .repr (by decide)
  have hinv' : SweepDenseInvW F0 F_cur h' vs' :=
    sweepDenseInvW_of_addBin st.inv r hfrStep rfl hpost
      (hpost.unowned_eq .arena (by decide))
      (by rw [hlm_eq]; exact st.inv.lit_marks_clear)
  have hlen' : ArrLensOk h' as vs' :=
    arrLensOk_merge rfl st.lens hpost.ok.arr_lens hpost.unowned_eq
  have hun' : ∀ a, a ∉ as → vs' a = vs0 a := fun a ha =>
    (hpost.unowned_eq a fun hm => ha (hsub hm)).trans (st.unowned a ha)
  have hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr := by
    rw [hrepr_eq]; exact st.repr
  have st' : ElsState as F0 F_cur h0 vs0 h' vs' :=
    ⟨st.frame.trans hfrStep, st.cur_vars, st.fuel, hb', hinv', hlen', hun', hrepr',
     by rw [show vs'.arena = vs.arena from hpost.unowned_eq .arena (by decide)]; exact st.refs⟩
  obtain ⟨_, h2⟩ := arrSet_carve_sub_congr (h := h) (h' := h') hsub hnd hnd_ab rfl hpost.unowned_eq
  have hrest_eq : ArrSet h (as.filter (· ∉ addBinArrs)) vs =
      ArrSet h' (as.filter (· ∉ addBinArrs)) vs' := by
    rw [ArrSet.congr_hdr (h' := h') rfl]
    refine ArrSet.congr_vals fun a ha => ?_
    exact (hpost.unowned_eq a (by simpa [List.mem_filter] using (List.mem_filter.mp ha).2)).symm
  refine hk r h' vs' m' st' (hpost.unowned_eq .work_stk2 (by decide)) hpost.on_20 ?_
  rw [h2, ← hrest_eq]
  exact sep_carve_sub.mpr hm'

/-- Wrapper for `kissat_push_watch(hp, rl, w0, cr, 2)` in dense mode over
`sweepElsArArrs`. -/
public theorem els_call_push_watch_occ {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {rl sz w0 cr : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (st : ElsState sweepElsArArrs F0 F_cur h0 vs0 h vs)
    (hw0 : w0 = sz &&& 0x7FFFFFFF#32)
    (hsz3 : 3 ≤ sz.toNat) (hsz_lt : sz.toNat < 2 ^ 31)
    (hcr_lt : cr.toNat < 0x80000000) (hcr_ne : cr ≠ 0xFFFFFFFF#32)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs ⋆ R) m)
    (hk : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElsState sweepElsArArrs F0 F_cur h0 vs0 h' vs' →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepElsArArrs vs' ⋆ R) m' →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch"
        (Arg.var hp, Arg.var rl, Arg.var w0, Arg.var cr, Arg.imm 2, ()) k) m := by
  subst hw0
  obtain ⟨hw0_f, hw0_ne, hw0_3⟩ := bv32_mask_7fffffff_props hsz3 hsz_lt
  have hsub : [.watch_vec, .watch_stk, .wsort] ⊆ sweepElsArArrs := by decide
  have hcarve := ArrSet.carve (h := h) (as := sweepElsArArrs) (vs := vs)
    [.watch_vec, .watch_stk, .wsort] hsub sweepElsArArrs_nodup (by decide)
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hcarve
  rw [hcarve] at hm
  have hdm : h.dense_mode ≠ 0#64 := st.inv.dense_nz
  have hdw : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    have hmw := st.inv.witness.watches; simp only [ModeWatchesInv, hdm, ↓reduceIte] at hmw
    exact hmw
  refine wp_call_of_spec _ k (hPush (hp, rl, sz &&& 0x7FFFFFFF#32, cr, 2#32, ()) m _ X ?_)
  refine ⟨h, vs.watch_vec, vs.watch_stk, vs.wsort,
    ArrSet h (sweepElsArArrs.filter (· ∉ [.watch_vec, .watch_stk, .wsort])) vs ⋆ R,
    st.bounds.dense.max_vars_lt, st.bounds.dense.wcap_lt, st.bounds.dense.cur_vars_le,
    st.bounds.dense.wlen_le, st.lens .watch_vec (by decide), st.lens .watch_stk (by decide),
    st.lens .wsort (by decide), hdw.layout, (fun h => by cases h),
    (fun _ => ⟨hw0_ne, hcr_ne⟩), sep_carve_push3.mp hm, ?_⟩
  intro ok wlen' wusable' wvec' wstk' wsort' m'
  dsimp only
  intro hpost hm'
  let h' := (h.set_wlen wlen').set_wusable wusable'
  let vs' := { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
  obtain ⟨hwl', hwv_l', hws_l', hwsrt_l', hlay', hoth, hok_t, hok_f⟩ := hpost
  have hdw' : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat
      vs.arena wvec' wstk' :=
    denseWatchesInv_of_push_occ hdw hlay' hoth
      (fun ht => by
        obtain ⟨h1, _, h2, h3, h4, h5⟩ := hok_t ht
        exact ⟨h1, h2, h3, h4, h5 rfl⟩)
      hok_f hw0_f hw0_3 hcr_lt hcr_ref
  have hmw' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    have hdm' : h'.dense_mode ≠ 0#64 := hdm
    simp only [ModeWatchesInv, hdm', ↓reduceIte]; exact hdw'
  have hw' := coreWitnessInv_update_arena_watches_lvl0 (h' := h') (vs' := vs') st.inv.witness
    st.inv.cur_level_zero rfl st.inv.cur_level_zero rfl st.inv.witness.inconsistent_sound
    rfl rfl rfl rfl rfl rfl st.inv.witness.arena hmw' st.inv.witness.srch_ok
  have st' : ElsState sweepElsArArrs F0 F_cur h0 vs0 h' vs' :=
    { frame := (st.frame.trans (sweepDenseFrame_set_wlen st.inv.cur_level_zero wlen')).trans
        (sweepDenseFrame_set_wusable (h := h.set_wlen wlen') st.inv.cur_level_zero wusable')
      cur_vars := st.cur_vars
      fuel := st.fuel
      bounds := sweepHdrBounds_set_wusable (sweepHdrBounds_set_wlen st.bounds wlen' hwl') wusable'
      inv := ⟨hw', st.inv.cur_level_zero, st.inv.lit_marks_clear, st.inv.arena_nodup, hdm⟩
      lens := fun a ha => by
        cases a <;> first | exact hwv_l' | exact hws_l' | exact hwsrt_l' | exact st.lens _ ha
      unowned := fun a ha => by
        cases a <;> first | exact absurd (by decide) ha | exact st.unowned _ ha
      repr := st.repr
      refs := st.refs }
  have hcarve' := ArrSet.carve (h := h') (as := sweepElsArArrs) (vs := vs')
    [.watch_vec, .watch_stk, .wsort] hsub sweepElsArArrs_nodup (by decide)
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hcarve'
  have hrest_eq : ArrSet h' (sweepElsArArrs.filter (· ∉ [.watch_vec, .watch_stk, .wsort])) vs' =
      ArrSet h (sweepElsArArrs.filter (· ∉ [.watch_vec, .watch_stk, .wsort])) vs := by
    rw [ArrSet.congr_hdr (h' := h) rfl]
    refine ArrSet.congr_vals fun a ha => ?_
    have hnot : a ∉ ([.watch_vec, .watch_stk, .wsort] : List ArrayFieldTag) := by
      simpa [List.mem_filter] using (List.mem_filter.mp ha).2
    cases a <;> first | exact absurd (by decide) hnot | rfl
  refine hk ok h' vs' m' st' ?_
  rw [hcarve', hrest_eq]
  exact sep_carve_push3.mpr hm'

/-- Wrapper for `kissat_sweep_substitute_arena(hp, cr, rl)` over `sweepElsArArrs`. -/
public theorem els_call_substitute_arena {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hElsAr : Γ.Has "kissat_sweep_substitute_arena" sweepElsArSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {cr rl : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (st : ElsState sweepElsArArrs F0 F_cur h0 vs0 h vs)
    (hcr : cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hrl : rl.toNat < 2 * h.cur_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs ⋆ R) m)
    (hk : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElsState sweepElsArArrs F0 F_cur h0 vs0 h' vs' →
      (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepElsArArrs vs' ⋆ R) m' →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_sweep_substitute_arena"
        (Arg.var hp, Arg.var cr, Arg.var rl, ()) k) m := by
  refine wp_call_of_spec _ k (hElsAr (hp, cr, rl, ()) m _ X ?_)
  refine ⟨h, F0, F_cur, vs, R, st.bounds, st.inv, st.lens, hcr, hrl, st.repr, hm, ?_⟩
  intro ok h' vs' m' hfr' hcv' hfl' hb' hinv' hlen' hun' hrefs' hrepr' hfail' hm'
  exact hk ok h' vs' m'
    ⟨st.frame.trans hfr', hcv'.trans st.cur_vars, hfl'.trans st.fuel, hb', hinv', hlen',
     fun a ha => (hun' a ha).trans (st.unowned a ha), hrepr', hrefs'.trans st.refs⟩ hfail' hm'

/-- Wrapper for `kissat_sweep_substitute_literal(hp, l, rl)` over `sweepDenseElsArrs`. -/
public theorem els_call_substitute_literal {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hElsLit : Γ.Has "kissat_sweep_substitute_literal" sweepElsLitSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {l rl : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (st : ElsState sweepDenseElsArrs F0 F_cur h0 vs0 h vs)
    (hl : l.toNat < 2 * h.cur_vars.toNat) (hrl : rl.toNat < 2 * h.cur_vars.toNat)
    (heqv : LitEquiv (cnfOfClauses F_cur) l.toNat rl.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepDenseElsArrs vs ⋆ R) m)
    (hk : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElsState sweepDenseElsArrs F0 F_cur h0 vs0 h' vs' →
      vs'.work_stk2 = vs.work_stk2 →
      (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepDenseElsArrs vs' ⋆ R) m' →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_sweep_substitute_literal"
        (Arg.var hp, Arg.var l, Arg.var rl, ()) k) m := by
  have hcarve := ArrSet.carve (h := h) (as := sweepDenseElsArrs) (vs := vs)
    sweepElsArArrs sweepElsArArrs_sub_sweepDenseEls sweepDenseElsArrs_nodup sweepElsArArrs_nodup
  rw [hcarve] at hm
  refine wp_call_of_spec _ k (hElsLit (hp, l, rl, ()) m _ X ?_)
  refine ⟨h, F0, F_cur, vs,
    ArrSet h (sweepDenseElsArrs.filter (· ∉ sweepElsArArrs)) vs ⋆ R,
    st.bounds, st.inv, arrLensOk_subset sweepElsArArrs_sub_sweepDenseEls st.lens,
    hl, hrl, heqv, st.repr, sep_carve_sub.mp hm, ?_⟩
  intro ok h' vs' m' hfr' hcv' hfl' hb' hinv' hlen' hun' hrefs' hrepr' hfail' hm'
  have hlen_all : ArrLensOk h' sweepDenseElsArrs vs' :=
    arrLensOk_merge hfr'.hdr.cfg st.lens hlen' hun'
  have hun_all : ∀ a, a ∉ sweepDenseElsArrs → vs' a = vs0 a := fun a ha =>
    (hun' a fun hm => ha (sweepElsArArrs_sub_sweepDenseEls hm)).trans (st.unowned a ha)
  have hws2 : vs'.work_stk2 = vs.work_stk2 := hun' .work_stk2 (by decide)
  obtain ⟨_, h2⟩ := arrSet_carve_sub_congr (h := h) (h' := h')
    sweepElsArArrs_sub_sweepDenseEls sweepDenseElsArrs_nodup sweepElsArArrs_nodup
    hfr'.hdr.cfg hun'
  have hrest_eq : ArrSet h (sweepDenseElsArrs.filter (· ∉ sweepElsArArrs)) vs =
      ArrSet h' (sweepDenseElsArrs.filter (· ∉ sweepElsArArrs)) vs' := by
    rw [ArrSet.congr_hdr hfr'.hdr.cfg]
    refine ArrSet.congr_vals fun a ha => ?_
    exact (hun' a (by simpa [List.mem_filter] using (List.mem_filter.mp ha).2)).symm
  refine hk ok h' vs' m'
    ⟨st.frame.trans hfr', hcv'.trans st.cur_vars, hfl'.trans st.fuel, hb', hinv', hlen_all,
     hun_all, hrepr', hrefs'.trans st.refs⟩ hws2 hfail' ?_
  rw [h2, ← hrest_eq]
  exact sep_carve_sub.mpr hm'

private def mergeDenseProp (vs_old vs_new : ArrVals) : ArrVals :=
  { vs_old with
    values := vs_new.values, flags := vs_new.flags, level := vs_new.level,
    reason := vs_new.reason, trail := vs_new.trail, trail_pos := vs_new.trail_pos,
    watch_vec := vs_new.watch_vec, arena := vs_new.arena, watch_stk := vs_new.watch_stk,
    phases := vs_new.phases }

/-- Wrapper for `kissat_dense_propagate(hp)` over `sweepDenseElsArrs`. -/
public theorem els_call_dense_propagate {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (st : ElsState sweepDenseElsArrs F0 F_cur h0 vs0 h vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepDenseElsArrs vs ⋆ R) m)
    (hk : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElsState sweepDenseElsArrs F0 F_cur h0 vs0 h' vs' →
      vs'.work_stk2 = vs.work_stk2 →
      (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepDenseElsArrs vs' ⋆ R) m' →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64]) (bs := [.bool]) "kissat_dense_propagate"
        (Arg.var hp, ()) k) m := by
  have hcarve := ArrSet.carve (h := h) (as := sweepDenseElsArrs) (vs := vs)
    densePropArrs densePropArrs_sub_sweepDenseEls sweepDenseElsArrs_nodup densePropArrs_nodup
  rw [hcarve] at hm
  refine wp_call_of_spec _ k (hProp (hp, ()) m _ X ?_)
  refine ⟨h, F0, F_cur, vs,
    ArrSet h (sweepDenseElsArrs.filter (· ∉ densePropArrs)) vs ⋆ R,
    st.bounds.dense, arrLensOk_subset densePropArrs_sub_sweepDenseEls st.lens,
    st.inv.witness.toLevel0 st.inv.cur_level_zero, st.inv.arena_nodup, st.inv.dense_nz,
    sep_carve_sub.mp hm, ?_⟩
  intro ok h' vs' m' hfr' hb' hlen' hl0' hnd' hte_le _ hfail' hm'
  let vsm := mergeDenseProp vs vs'
  have hout : ∀ a, a ∉ densePropArrs → vsm a = vs a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hin : ∀ a ∈ densePropArrs, vsm a = vs' a := fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)
  have hlen_sub : ArrLensOk h' densePropArrs vsm := fun a ha => by rw [hin a ha]; exact hlen' a ha
  have hlen_all : ArrLensOk h' sweepDenseElsArrs vsm :=
    arrLensOk_merge hfr'.hdr.cfg st.lens hlen_sub hout
  have hun_all : ∀ a, a ∉ sweepDenseElsArrs → vsm a = vs0 a := fun a ha =>
    (hout a fun hm => ha (densePropArrs_sub_sweepDenseEls hm)).trans (st.unowned a ha)
  have hmv' : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr'.hdr.cfg
  have hft0 : (vsm.frame_trail[0]?.getD 0#32).toNat ≤ h'.trail_end.toNat := by
    have h0' := st.inv.witness.frame_trail_lt 0 (Nat.zero_le _)
    have : vsm.frame_trail = vs.frame_trail := rfl
    rw [this]; omega
  have hl0m : Level0WitnessInv F0 F_cur h' vsm :=
    { cur_level_zero := hl0'.cur_level_zero
      ext_sound := hl0'.ext_sound
      inconsistent_sound := hl0'.inconsistent_sound
      arena := hl0'.arena
      watches := hl0'.watches
      trail_lits_lt := hl0'.trail_lits_lt
      trail_vars_nodup := hl0'.trail_vars_nodup
      vals_domain := hl0'.vals_domain
      vals_true_iff := hl0'.vals_true_iff
      vals_false_iff := hl0'.vals_false_iff
      lvl_zero := hl0'.lvl_zero
      level0_sound := hl0'.level0_sound
      trail_pos_inv := hl0'.trail_pos_inv
      level0_rsn_none := hl0'.level0_rsn_none
      srch_ok := hl0'.srch_ok }
  have hinv' : SweepDenseInvW F0 F_cur h' vsm :=
    sweepDenseInvW_of_denseProp hl0m hnd'
      (by rw [hmv']; exact st.inv.lit_marks_clear)
      (by rw [hfr'.dense_mode]; exact st.inv.dense_nz) hft0
  have hfrStep : SweepDenseFrame h h' := sweepDenseFrame_of_denseProp hfr' hl0'.cur_level_zero
  have hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vsm.repr := by
    rw [hfr'.hdr.cur_vars]; exact st.repr
  have hArr : ArrSet h' densePropArrs vsm = ArrSet h' densePropArrs vs' := ArrSet.congr_vals hin
  obtain ⟨_, h2⟩ := arrSet_carve_sub_congr (h := h) (h' := h')
    densePropArrs_sub_sweepDenseEls sweepDenseElsArrs_nodup densePropArrs_nodup
    hfr'.hdr.cfg hout
  have hrest_eq : ArrSet h (sweepDenseElsArrs.filter (· ∉ densePropArrs)) vs =
      ArrSet h' (sweepDenseElsArrs.filter (· ∉ densePropArrs)) vsm := by
    rw [ArrSet.congr_hdr hfr'.hdr.cfg]
    refine ArrSet.congr_vals fun a ha => ?_
    exact (hout a (by simpa [List.mem_filter] using (List.mem_filter.mp ha).2)).symm
  refine hk ok h' vsm m'
    ⟨st.frame.trans hfrStep, hfr'.hdr.cur_vars.trans st.cur_vars, hfr'.fuel.trans st.fuel,
     sweepHdrBounds_of_denseProp st.bounds hfr' hb', hinv', hlen_all, hun_all, hrepr',
     hfr'.arena_refs.trans st.refs⟩
    rfl hfail' ?_
  rw [h2, hArr, ← hrest_eq]
  exact sep_carve_sub.mpr hm'

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
