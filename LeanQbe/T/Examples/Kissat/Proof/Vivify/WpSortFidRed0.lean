/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Vivify.Spec
public import LeanQbe.T.Examples.Kissat.Src.Vivify
import LeanQbe.T.Examples.Kissat.Proof.Vivify.InvArena
import LeanQbe.T.Examples.Kissat.Proof.Vivify.Tactics
import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena1
import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts1
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.ControlComb
import Kraken.Mem
import Kraken.Separation

/-!
# Kissat Vivify Redundant-Tier Incremental Sort Helpers (`Proof.Vivify.WpSortFidRed0`)

Pure arena-permutation/swap/unwatch helpers and sub-block WP proofs (`red_copy_sort_wp`,
`red_best_watch_wp`, `red_rewatch_wp`) supporting `Proof.Vivify.WpSortFidRed`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Vivify

open Std Std.Sat Std.ExtHashMap Kraken.Bedrock2.Test
open LeanQbe.T LeanQbe.T.C0Step LeanQbe.T.C0HeadStep LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Src.Vivify
open scoped LeanQbe.T.Examples.Kissat.Proof.Spec.FullArenaTactics
open scoped LeanQbe.T.Examples.Kissat.Proof.Vivify.VivTactics

public section

/-! ## 1. Pure Arena Literal-Permutation & Watch Preservation Helpers -/

private theorem red_entails_of_perm {F : CNF Nat} {l1 l2 : List Nat}
    (hp : l2.Perm l1) (h : F.EntailsClause (cnfClause l1)) :
    F.EntailsClause (cnfClause l2) := by
  rw [CNF.entails_clause_def] at h ⊢
  intro α hα
  obtain ⟨x, hx, hsat⟩ := (clause_sat_cnfClause_iff α l1).mp (h α hα)
  exact (clause_sat_cnfClause_iff α l2).mpr ⟨x, hp.mem_iff.mpr hx, hsat⟩

private theorem red_sparseInvW_arena_perm_or_search {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s : FullState} (hsp : FullSparseInvW c F0 F_cur s)
    {cref : Nat} (href : cref ∈ fullArenaClauseRefs s)
    (hng : fullArenaClauseGarb s cref = false)
    {arena' : List (BitVec 32)} (hal' : arena'.length = c.arena_cap)
    (hout : ∀ k, (k < cref + 3 ∨ cref + 3 + fullArenaClauseSize s cref ≤ k) →
      k ≠ cref + 1 → arena'[k]? = s.core.arena[k]?)
    (hperm : ((arena'.drop (cref + 3)).take (fullArenaClauseSize s cref)).Perm
      ((s.core.arena.drop (cref + 3)).take (fullArenaClauseSize s cref))) :
    let s' : FullState := { s with core := { s.core with arena := arena' } }
    FullSparseInvW c F0 F_cur s' ∧ fullArenaClauseRefs s' = fullArenaClauseRefs s ∧
    fullArenaClauseGarb s' cref = false ∧
    fullArenaClauseSize s' cref = fullArenaClauseSize s cref := by
  intro s'
  have hcl := hsp.1.core_ok
  have hw := hsp.2.1
  have hcref_wf := hw.arena.refs_wf cref href
  let sz := fullArenaClauseSize s cref
  have hsz_core : fullArenaClauseSizeCore s.core cref = sz := rfl
  have hne_out : ∀ r ∈ fullArenaClauseRefsCore s.core, r ≠ cref →
      (r + 3 + fullArenaClauseSizeCore s.core r ≤ cref ∧
        fullArenaNextOff s.core.arena s.core.arena_len r ≤ cref) ∨
      (cref + 3 + sz ≤ fullArenaNextOff s.core.arena s.core.arena_len cref ∧
        fullArenaNextOff s.core.arena s.core.arena_len cref ≤ r) := fun r hr hne => by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨by have := fullArenaScanRefs_disjoint hr href hlt
                       have := (hw.arena.refs_wf r hr).2.2.1; omega,
        fullArenaScanRefs_disjoint hr href hlt⟩
    · exact Or.inr ⟨by rw [← hsz_core]; exact hcref_wf.2.2.1,
        fullArenaScanRefs_disjoint href hr hgt⟩
  have hnxt : ∀ r ∈ fullArenaClauseRefsCore s.core,
      fullArenaNextOff arena' s.core.arena_len r =
        fullArenaNextOff s.core.arena s.core.arena_len r := by
    intro r hr
    by_cases hrc : r = cref
    · subst r
      refine fullArenaNextOff_congr_block
        (hout cref (Or.inl (by omega)) (by omega))
        (hout (cref + 2) (Or.inl (by omega)) (by omega))
        (fun i hi _ => hout i (Or.inr (by
          have : (s.core.arena[cref + 2]?.getD 0#32).toNat = sz := rfl; omega)) (by omega))
    · rcases hne_out r hr hrc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hrf := hw.arena.refs_wf r hr
        refine fullArenaNextOff_congr_block
          (hout r (Or.inl (by omega)) (by omega))
          (hout (r + 2) (Or.inl (by omega)) (by omega))
          (fun i _ hi2 => hout i (Or.inl (by omega)) (by omega))
      · refine fullArenaNextOff_congr_block
          (hout r (Or.inr (by omega)) (by omega))
          (hout (r + 2) (Or.inr (by omega)) (by omega))
          (fun i hi1 _ => hout i (Or.inr (by omega)) (by omega))
  have hrefs : fullArenaClauseRefsCore s'.core = fullArenaClauseRefsCore s.core :=
    fullArenaClauseRefsCore_congr rfl hnxt
  have hsz_eq : ∀ r ∈ fullArenaClauseRefsCore s.core,
      fullArenaClauseSizeCore s'.core r = fullArenaClauseSizeCore s.core r := fun r hr => by
    unfold fullArenaClauseSizeCore; dsimp only [s']
    by_cases hrc : r = cref
    · subst r; rw [hout (cref + 2) (Or.inl (by omega)) (by omega)]
    · rcases hne_out r hr hrc with ⟨_, _⟩ | ⟨_, _⟩
      · have := (hw.arena.refs_wf r hr).2.1
        rw [hout (r + 2) (Or.inl (by omega)) (by omega)]
      · rw [hout (r + 2) (Or.inr (by omega)) (by omega)]
  have hgarb_eq : ∀ r ∈ fullArenaClauseRefsCore s.core,
      fullArenaClauseGarbCore s'.core r = fullArenaClauseGarbCore s.core r := fun r hr => by
    unfold fullArenaClauseGarbCore fullArenaHdrCore; dsimp only [s']
    by_cases hrc : r = cref
    · subst r; rw [hout cref (Or.inl (by omega)) (by omega)]
    · rcases hne_out r hr hrc with ⟨_, _⟩ | ⟨_, _⟩
      · rw [hout r (Or.inl (by omega)) (by omega)]
      · rw [hout r (Or.inr (by omega)) (by omega)]
  have hlits_perm : ∀ r ∈ fullArenaClauseRefsCore s.core,
      (fullArenaClauseLitsCore s'.core r).Perm (fullArenaClauseLitsCore s.core r) := fun r hr => by
    by_cases hrc : r = cref
    · subst r
      unfold fullArenaClauseLitsCore; dsimp only [s']
      rw [hsz_eq cref hr, hsz_core]
      exact hperm.map BitVec.toNat
    · have _ := hw.arena.refs_wf r hr
      have hk_bd : r + 3 + fullArenaClauseSizeCore s.core r ≤ s.core.arena.length := by
        have := hcl.arena_len_le; have := hcl.arena_len_arr; omega
      have hbd' : r + 3 + fullArenaClauseSizeCore s.core r ≤ arena'.length := by
        rw [hal', ← hcl.arena_len_arr]; exact hk_bd
      have heq := fullArenaClauseLitsCore_eq_of_hold hk_bd hbd' (hsz_eq r hr) fun j hj => by
        dsimp only [s']
        rcases hne_out r hr hrc with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact hout (r + 3 + j) (Or.inl (by omega)) (by omega)
        · exact hout (r + 3 + j) (Or.inr (by omega)) (by omega)
      exact List.Perm.of_eq heq
  have harena' : FullArenaClausesInv c F_cur s'.core := by
    refine ⟨hw.arena.len_ok, ?_, ?_, ?_, ?_⟩
    · intro r hr; rw [hrefs] at hr; dsimp only [s'] at hnxt ⊢
      rw [hnxt r hr, hsz_eq r hr]; exact hw.arena.refs_wf r hr
    · intro r hr hsh; rw [hrefs] at hr
      have hhdr_eq : fullArenaHdrCore s'.core r = fullArenaHdrCore s.core r := by
        unfold fullArenaHdrCore; dsimp only [s']
        by_cases hrc : r = cref
        · subst r; rw [hout cref (Or.inl (by omega)) (by omega)]
        · rcases hne_out r hr hrc with ⟨_, _⟩ | ⟨_, _⟩
          · rw [hout r (Or.inl (by omega)) (by omega)]
          · rw [hout r (Or.inr (by omega)) (by omega)]
      have hsh0 : (fullArenaHdrCore s.core r &&& 0x00800000#32) ≠ 0#32 := by
        rwa [← hhdr_eq]
      obtain ⟨t, ht1, ht2, hsent⟩ := hw.arena.shrk_term r hr hsh0
      have hget_r : s.core.arena[r]? = some (fullArenaHdrCore s.core r) := by
        have _ := (hw.arena.refs_wf r hr).1
        have : r < s.core.arena.length := by
          have := hcl.arena_len_le; have := hcl.arena_len_arr; omega
        unfold fullArenaHdrCore; rw [List.getElem?_eq_getElem this, Option.getD_some]
      obtain ⟨t0, ht0_lo, ht0_hi, _, ht0_sent⟩ :=
        fullArenaNextOff_hits_sentinel (hw.arena.refs_wf r hr).1
          (by rw [hget_r, Option.getD_some]; exact hsh0) ht1 ht2 hsent
      have hnxt_le : fullArenaNextOff s.core.arena s.core.arena_len r ≤ s.core.arena_len :=
        (hw.arena.refs_wf r hr).2.2.2.1
      refine ⟨t0, by rw [hsz_eq r hr]; exact ht0_lo, by dsimp only [s']; omega, ?_⟩
      dsimp only [s']
      have hout_t0 : arena'[t0]? = s.core.arena[t0]? := by
        by_cases hrc : r = cref
        · subst r; exact hout t0 (Or.inr ht0_lo) (by omega)
        · rcases hne_out r hr hrc with ⟨_, h2⟩ | ⟨h1, h2⟩
          · exact hout t0 (Or.inl (by omega)) (by omega)
          · exact hout t0 (Or.inr (by omega)) (by omega)
      rw [hout_t0]; exact ht0_sent
    · intro r hr hngr l hl; rw [hrefs] at hr
      rw [hgarb_eq r hr] at hngr
      exact hw.arena.lits_lt r hr hngr l ((hlits_perm r hr).mem_iff.mp hl)
    · intro r hr hngr; rw [hrefs] at hr
      rw [hgarb_eq r hr] at hngr
      exact red_entails_of_perm (hlits_perm r hr) (hw.arena.entails r hr hngr)
  have hlen' : s'.LengthsOk c :=
    ⟨{ hcl with arena_len_arr := hal' }, hsp.1.scratch_ok⟩
  have hw' : FullWitnessInv c F0 F_cur s'.core :=
    { hw with
      arena := harena'
      watches := hw.watches.with_wstk rfl rfl rfl rfl rfl (fun _ hr => hrefs ▸ hr)
      reason_inv := fun idx hidx hne => by
        have hrs := hw.reason_inv idx hidx hne
        dsimp only [s'] at hrs ⊢
        by_cases hbin : (s.core.rsns[(s.core.trl[idx]?.getD 0#32).toNat / 2]?.getD
            0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
        · rw [ite_eq_left hbin] at hrs ⊢; exact hrs
        · rw [ite_eq_right hbin] at hrs ⊢
          let r := (s.core.rsns[(s.core.trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat
          exact ⟨hrefs ▸ hrs.1, (hgarb_eq r hrs.1).trans hrs.2.1,
            fun q hq => hrs.2.2 q ((hlits_perm r hrs.1).mem_iff.mp hq)⟩
      reason_lit_mem := fun idx hidx hne hlg => by
        have hrs := hw.reason_inv idx hidx hne
        have hbf : ¬ (s.core.rsns[(s.core.trl[idx]?.getD 0#32).toNat / 2]?.getD
            0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32 := fun h => absurd hlg h
        rw [ite_eq_right hbf] at hrs
        dsimp only [s']
        exact (hlits_perm _ hrs.1).mem_iff.mpr (hw.reason_lit_mem idx hidx hne hlg) }
  have hrefs' : fullArenaClauseRefs s' = fullArenaClauseRefs s := hrefs
  have hnd' : FullArenaVarsNodup s' := fun r hr hngr => by
    rw [hrefs'] at hr
    have hgb := hgarb_eq r hr
    exact ((hlits_perm r hr).map (· / 2)).nodup_iff.mpr
      (hsp.2.2.2.1 r hr (hgb.symm.trans hngr))
  have hext' : FullExtScratchOk c s' :=
    ⟨fun i hi => (hsp.2.2.2.2.1.1 i hi).imp id (fun h => hrefs' ▸ h), hsp.2.2.2.2.1.2⟩
  exact ⟨⟨hlen', hw', hsp.2.2.1, hnd', hext', hsp.2.2.2.2.2⟩, hrefs,
    (hgarb_eq cref href).trans hng, hsz_eq cref href⟩

private theorem red_sparseInvW_set_search {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s : FullState} (hsp : FullSparseInvW c F0 F_cur s)
    {cref : Nat} (href : cref ∈ fullArenaClauseRefs s)
    (hng : fullArenaClauseGarb s cref = false) (v : BitVec 32) :
    let s' : FullState := { s with core := { s.core with arena := s.core.arena.set (cref + 1) v } }
    FullSparseInvW c F0 F_cur s' ∧ fullArenaClauseRefs s' = fullArenaClauseRefs s ∧
    fullArenaClauseGarb s' cref = false ∧
    fullArenaClauseSize s' cref = fullArenaClauseSize s cref := by
  have har_len := hsp.1.core_ok.arena_len_arr
  refine red_sparseInvW_arena_perm_or_search hsp href hng (by rw [List.length_set]; exact har_len)
    (fun k _ hne => List.getElem?_set_ne (Ne.symm hne)) (List.Perm.of_eq ?_)
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < fullArenaClauseSize s cref
  · rw [List.getElem?_take, ite_eq_left hi, List.getElem?_take, ite_eq_left hi,
      List.getElem?_drop, List.getElem?_drop, List.getElem?_set_ne (by omega)]
  · rw [List.getElem?_take, ite_eq_right hi, List.getElem?_take, ite_eq_right hi]

private theorem red_sparseInvW_swap_lits {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s : FullState} (hsp : FullSparseInvW c F0 F_cur s)
    {cref a b : Nat} (href : cref ∈ fullArenaClauseRefs s)
    (hng : fullArenaClauseGarb s cref = false)
    (ha : a < fullArenaClauseSize s cref) (hb : b < fullArenaClauseSize s cref)
    (hab : cref + 3 + a < s.core.arena.length) (hbb : cref + 3 + b < s.core.arena.length) :
    let ar := s.core.arena
    let ar' := (ar.set (cref + 3 + a) (ar[cref + 3 + b]'hbb)).set (cref + 3 + b)
      (ar[cref + 3 + a]'hab)
    let s' : FullState := { s with core := { s.core with arena := ar' } }
    FullSparseInvW c F0 F_cur s' ∧ fullArenaClauseRefs s' = fullArenaClauseRefs s ∧
    fullArenaClauseGarb s' cref = false ∧
    fullArenaClauseSize s' cref = fullArenaClauseSize s cref := by
  intro ar ar'
  have har_len := hsp.1.core_ok.arena_len_arr
  have hwf := hsp.2.1.arena.refs_wf cref href
  have hbd : cref + 3 + fullArenaClauseSize s cref ≤ ar.length := by
    have : fullArenaClauseSize s cref = fullArenaClauseSizeCore s.core cref := rfl
    have : ar.length = c.arena_cap := har_len
    have := hsp.1.core_ok.arena_len_le; omega
  let sl := (ar.drop (cref + 3)).take (fullArenaClauseSize s cref)
  have hsl_len : sl.length = fullArenaClauseSize s cref := by
    simp [sl, List.length_take, List.length_drop]; omega
  have hsw : ((sl.set a (sl[b]'(by omega))).set b (sl[a]'(by omega))).Perm sl :=
    viv_list_swap_perm sl (by omega) (by omega)
  have hslice_eq : (ar'.drop (cref + 3)).take (fullArenaClauseSize s cref) =
      (sl.set a (sl[b]'(by omega))).set b (sl[a]'(by omega)) := by
    refine List.ext_getElem? fun i => ?_
    by_cases hi : i < fullArenaClauseSize s cref
    · rw [List.getElem?_take, ite_eq_left hi, List.getElem?_drop]
      by_cases hib : i = b
      · subst hib
        rw [List.getElem?_set_self (by simp [ar, har_len]; omega),
          List.getElem?_set_self (by simp [hsl_len]; omega)]
        congr 1; simp [sl, List.getElem_take, List.getElem_drop]
      · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (Ne.symm hib)]
        by_cases hia : i = a
        · subst hia
          rw [List.getElem?_set_self hab, List.getElem?_set_self (by omega)]
          congr 1; simp [sl, List.getElem_take, List.getElem_drop]
        · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (Ne.symm hia)]
          rw [show sl[i]? = ar[cref + 3 + i]? by simp [sl, hi, List.getElem?_drop]]
    · rw [List.getElem?_take, ite_eq_right hi,
        List.getElem?_eq_none (by simp [hsl_len]; omega)]
  refine red_sparseInvW_arena_perm_or_search hsp href hng
    (by simp [ar', ar, har_len]) (fun k hk _ => by
      dsimp only [ar']
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)])
    (hslice_eq ▸ hsw)

private theorem red_sparseInvW_of_unwatch {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hsp : FullSparseInvW c F0 F_cur s)
    {wvec' wstk' : List (BitVec 32)} {wu' : BitVec 64}
    (hlen' : FullState.LengthsOk c
      { s with core := { s.core with wvec := wvec', wstk := wstk', wusable := wu' } })
    (hmw' : ModeWatchesInv F_cur
      { s.core with wvec := wvec', wstk := wstk', wusable := wu' }) :
    FullSparseInvW c F0 F_cur
      { s with core := { s.core with wvec := wvec', wstk := wstk', wusable := wu' } } :=
  let hw := hsp.2.1
  ⟨hlen',
   { hw with
     arena := ⟨hw.arena.len_ok, hw.arena.refs_wf, hw.arena.shrk_term,
       hw.arena.lits_lt, hw.arena.entails⟩
     watches := hmw' },
   hsp.2.2⟩

theorem red_lit_lt_of_sparse {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hsp : FullSparseInvW c F0 F_cur s) {cref j : Nat}
    (href : cref ∈ fullArenaClauseRefs s) (hng : fullArenaClauseGarb s cref = false)
    (hj : j < fullArenaClauseSize s cref) (hbd : cref + 3 + j < s.core.arena.length) :
    (s.core.arena[cref + 3 + j]'hbd).toNat < 2 * s.core.cur_vars := by
  have hwf := hsp.2.1.arena.refs_wf cref href
  have hsz_bd : cref + 3 + fullArenaClauseSizeCore s.core cref ≤ s.core.arena.length := by
    have := hsp.1.core_ok.arena_len_le; have := hsp.1.core_ok.arena_len_arr; omega
  have hmem : (s.core.arena[cref + 3 + j]'hbd).toNat ∈ fullArenaClauseLitsCore s.core cref := by
    refine (mem_fullArenaClauseLitsCore_iff hsz_bd).mpr ⟨j, hj, rfl⟩
  exact hsp.2.1.arena.lits_lt cref href hng _ hmem

theorem red_cref_bounds {c : FullCfg} {F0 : CNF Nat} {s : FullState} {cr : BitVec 32}
    (hsp : FullSparseInv c F0 s) (hmem : cr.toNat ∈ fullArenaClauseRefs s) :
    cr.toNat + 3 ≤ s.core.arena_len ∧ s.core.arena_len ≤ s.core.arena.length ∧
    s.core.arena_len < 2 ^ 32 ∧
    (BitVec.setWidth 64 cr + 2#64).toNat = cr.toNat + 2 ∧
    cr.toNat + 2 < s.core.arena.length ∧
    cr.toNat + 3 + (s.core.arena[cr.toNat + 2]'(by
      rcases hsp.1.witness with ⟨_, hw⟩
      have hwf := hw.arena.refs_wf cr.toNat hmem
      have har_len := hsp.1.lengths.core_ok.arena_len_arr
      have har_le := hsp.1.lengths.core_ok.arena_len_le
      omega)).toNat ≤ s.core.arena.length := by
  rcases hsp.1.witness with ⟨_, hw⟩
  have hwf := hw.arena.refs_wf cr.toNat hmem
  have har_cap := c.harena; unfold dimacsBound at har_cap
  have har_len := hsp.1.lengths.core_ok.arena_len_arr
  have har_le := hsp.1.lengths.core_ok.arena_len_le
  have hlt_sz : cr.toNat + 2 < s.core.arena.length := by omega
  have hsz_eq : fullArenaClauseSizeCore s.core cr.toNat =
      (s.core.arena[cr.toNat + 2]'hlt_sz).toNat := by
    rw [fullArenaClauseSizeCore, List.getElem?_eq_getElem hlt_sz, Option.getD_some]
  refine ⟨hwf.1, by omega, by omega, by bv_omega, hlt_sz, ?_⟩
  rw [← hsz_eq]
  have := hwf.2.1; have := hwf.2.2.1; have := hwf.2.2.2.1; omega

private theorem red_rr_set_mem {p : Nat → Prop} {rr : List (BitVec 32)} {n idx : Nat}
    {v : BitVec 32} (hn : n ≤ rr.length) (hidx : idx < n)
    (hrr : ∀ k < n, p (rr[k]?.getD 0#32).toNat) (hv : p v.toNat) :
    ∀ k < n, p ((rr.set idx v)[k]?.getD 0#32).toNat := by
  intro k hk
  have hk_len : k < (rr.set idx v).length := by rw [List.length_set]; omega
  rw [List.getElem?_eq_getElem hk_len, Option.getD_some]
  by_cases heq : k = idx
  · subst heq; rw [List.getElem_set_self (by omega)]; exact hv
  · simp only [List.getElem_set_ne (Ne.symm heq)]
    have hk_prev := hrr k hk
    rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at hk_prev

theorem red_rr_get_mem {p : Nat → Prop} {rr : List (BitVec 32)} {n idx : Nat}
    (hn : n ≤ rr.length) (hidx : idx < n) (hrr : ∀ k < n, p (rr[k]?.getD 0#32).toNat) :
    p (rr[idx]'(by omega)).toNat := by
  have h := hrr idx hidx
  rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at h

theorem red_knuth_gap_step {gap bn : BitVec 64} (hbn : bn.toNat < 2 ^ 64)
    (hgap : gap.toNat < (bn / (3 : BitVec 64)).toNat) :
    (gap * 3#64 + 1#64).toNat ≤ bn.toNat ∧ gap.toNat < (gap * 3#64 + 1#64).toNat := by
  have hdiv : (bn / (3 : BitVec 64)).toNat = bn.toNat / 3 := by rw [BitVec.toNat_udiv]; rfl
  rw [hdiv] at hgap
  have hstep : (gap * 3#64 + 1#64).toNat = gap.toNat * 3 + 1 := by
    have : gap.toNat * 3 + 1 ≤ bn.toNat := by omega
    bv_omega
  rw [hstep]
  exact ⟨by omega, by omega⟩

theorem red_knuth_gap_div3 {gap : BitVec 64} (hpos : 0 < gap.toNat) :
    (gap / 3#64).toNat < gap.toNat := by
  have hdiv : (gap / 3#64).toNat = gap.toNat / 3 := by rw [BitVec.toNat_udiv]; rfl
  rw [hdiv]; omega

theorem red_bv64_succ_le {x bn : BitVec 64} (hx : x.toNat < bn.toNat) :
    (x + 1#64).toNat ≤ bn.toNat ∧ bn.toNat - (x + 1#64).toNat < bn.toNat - x.toNat := by
  have : (x + 1#64).toNat = x.toNat + 1 := by bv_omega
  omega

theorem red_bv32_succ_le {u sz : BitVec 32} (hu : u.toNat < sz.toNat) :
    (u + 1#32).toNat ≤ sz.toNat ∧ sz.toNat - (u + 1#32).toNat < sz.toNat - u.toNat := by
  have : (u + 1#32).toNat = u.toNat + 1 := by bv_omega
  omega

theorem red_bv64_sub_dec {j gap bn : BitVec 64} (hj : j.toNat < bn.toNat)
    (hgap_pos : 0 < gap.toNat) (hjg : gap.toNat ≤ j.toNat) :
    (j - gap).toNat < bn.toNat ∧ (j - gap).toNat < j.toNat := by
  have : (j - gap).toNat = j.toNat - gap.toNat := by bv_omega
  omega

/-! ## 2. Invariant Bundles & Step Macros -/

@[expose] def RedLoop1Inv (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat))
    (s0 : FullState) (R : Mem 64 → Prop) (bn bi : BitVec 64) (si : FullState)
    (mi : Mem 64) : Prop :=
  bi.toNat ≤ bn.toNat ∧ FullSparseInvW c F0 F_cur si ∧
  si.core.cur_level = s0.core.cur_level ∧ si.core.cur_vars = s0.core.cur_vars ∧
  si.core.arena_len = s0.core.arena_len ∧ si.core.probing = s0.core.probing ∧
  si.core.fuel = s0.core.fuel ∧ fullArenaClauseRefs si = fullArenaClauseRefs s0 ∧
  si.scratch.red_refs = s0.scratch.red_refs ∧ (FullMem c si ⋆ R) mi

@[expose] def rrState (sA : FullState) (rri : List (BitVec 32)) : FullState :=
  { sA with scratch := { sA.scratch with red_refs := rri } }

@[simp] private theorem rrState_core (sA : FullState) (rri : List (BitVec 32)) :
    (rrState sA rri).core = sA.core := rfl

@[simp] private theorem rrState_tarjan_reach (sA : FullState) (rri : List (BitVec 32)) :
    (rrState sA rri).scratch.tarjan_reach = sA.scratch.tarjan_reach := rfl

@[simp] private theorem rrState_red_refs (sA : FullState) (rri : List (BitVec 32)) :
    (rrState sA rri).scratch.red_refs = rri := rfl

theorem c0_load_rr_arena {c : FullCfg} {sA : FullState} {rri : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {i : BitVec 64} (hi : i.toNat < sA.core.arena.length)
    (hm : (FullMem c (rrState sA rri) ⋆ R) m) :
    loadVal m i32 (c.pArena + i * 4) = some sA.core.arena[i.toNat] :=
  FullArenaTactics.c0_load_full_arena (s := rrState sA rri) hi hm

theorem c0_load_rr_tarjan_reach {c : FullCfg} {sA : FullState} {rri : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {i : BitVec 64} (hi : i.toNat < sA.scratch.tarjan_reach.length)
    (hm : (FullMem c (rrState sA rri) ⋆ R) m) :
    loadVal m i32 (c.pTarjanReach + i * 4) = some sA.scratch.tarjan_reach[i.toNat] :=
  FullArenaTactics.c0_load_full_tarjan_reach (s := rrState sA rri) hi hm

theorem c0_load_rr_red_refs {c : FullCfg} {sA : FullState} {rri : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {i : BitVec 64} (hi : i.toNat < rri.length)
    (hm : (FullMem c (rrState sA rri) ⋆ R) m) :
    loadVal m i32 (c.pRedRefs + i * 4) = some rri[i.toNat] :=
  FullArenaTactics.c0_load_full_red_refs (s := rrState sA rri) hi hm

attribute [local c0_load] c0_load_rr_arena c0_load_rr_tarjan_reach c0_load_rr_red_refs

@[expose] def RedShellInv (c : FullCfg) (sA : FullState) (R : Mem 64 → Prop)
    (bn n : BitVec 64) (rr : List (BitVec 32)) (m : Mem 64) : Prop :=
  n.toNat ≤ bn.toNat ∧ rr.length = c.red_cap ∧
  (∀ k < bn.toNat, (rr[k]?.getD 0#32).toNat ∈ fullArenaClauseRefs sA) ∧
  (FullMem c (rrState sA rr) ⋆ R) m

local macro "not_jnz" : tactic =>
  `(tactic| (fail_if_success (change wp _ _ _ (.jnz _ _ _) _);
             fail_if_success (change wp _ _ _ (.group _ _) _)))

local macro "rfast_line" : tactic =>
  `(tactic| repeat (first
    | (not_jnz; c0_hstep_np)
    | rw [wp_jump]; dsimp only [vals, Arg.val]
    | rw [wp_ret]; dsimp only [vals, Arg.val]))

local macro "rfast_blk" : tactic =>
  `(tactic| (try simp only [Blocks.get]; rfast_line))

local macro "rstep_lets" : tactic =>
  `(tactic| repeat (
    rw [wp_let]
    try dsimp only [Op.wp, vals, Arg.val, OpCode.wp, liftCmp, lift2, lift1,
      CmpOp.evalBits, CmpOp.evalBool, Bool.toNat]))

local macro "rstep_jnz" : tactic =>
  `(tactic| (
    try simp only [Blocks.get]
    rfast_line
    rstep_lets
    rw [wp_jnz]; try dsimp only [vals, Arg.val]
    refine ⟨fun hc => ?_, fun hc => ?_⟩))

private theorem red_copy_perm {ar0 ar1 tmp0 tmp1 : List (BitVec 32)} {cref sz : Nat}
    (har0 : cref + 3 + sz ≤ ar0.length) (har1 : ar1.length = ar0.length)
    (htmp0 : sz ≤ tmp0.length) (htmp1 : sz ≤ tmp1.length)
    (hcp0 : ∀ j < sz, tmp0[j]? = ar0[cref + 3 + j]?)
    (hperm : (tmp1.take sz).Perm (tmp0.take sz))
    (hcp1 : ∀ j < sz, ar1[cref + 3 + j]? = tmp1[j]?) :
    ((ar1.drop (cref + 3)).take sz).Perm ((ar0.drop (cref + 3)).take sz) := by
  have heq0 : tmp0.take sz = (ar0.drop (cref + 3)).take sz := by
    refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
    simp only [List.length_take] at hi
    rw [List.getElem_take, List.getElem_take, List.getElem_drop]
    have hg := hcp0 i (by omega)
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hg
    exact Option.some.inj hg
  have heq1 : (ar1.drop (cref + 3)).take sz = tmp1.take sz := by
    refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
    simp only [List.length_take, List.length_drop] at hi
    rw [List.getElem_take, List.getElem_drop, List.getElem_take]
    have hg := hcp1 i (by omega)
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hg
    exact Option.some.inj hg
  rw [heq1, ← heq0]; exact hperm

private theorem red_tarjan_lt_of_nat {c : FullCfg} {s : FullState} {v : BitVec 32}
    (hcv : s.core.cur_vars ≤ c.max_vars) (hmv : c.max_vars < 2 * dimacsBound)
    (htr : s.scratch.tarjan_reach.length = 2 * c.max_vars)
    (hlt : v.toNat < 2 * (s.core.cur_vars % 2 ^ 64) % 2 ^ 64) :
    (BitVec.setWidth 64 v).toNat < s.scratch.tarjan_reach.length := by
  unfold dimacsBound at hmv; bv_omega

private theorem red_bv32_and_7fffffff_bit31 (x : BitVec 32) :
    ((x &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 := by
  rw [BitVec.and_assoc, show (0x7FFFFFFF#32 &&& 0x80000000#32) = 0#32 from rfl, BitVec.and_zero]

private theorem red_bv32_and_7fffffff_ne_ff (x : BitVec 32) :
    (x &&& 0x7FFFFFFF#32) ≠ 0xFFFFFFFF#32 := by
  intro h
  have h31 := congrArg (fun b : BitVec 32 => b[31]) h
  simp at h31

private theorem red_cref_ne_ff {c : FullCfg} {s : FullState} {cr : BitVec 32}
    (hcl : s.core.LengthsOk c) (hlt : cr.toNat < s.core.arena_len) :
    cr.toNat < 0x80000000 ∧ cr ≠ 0xFFFFFFFF#32 := by
  have har := c.harena; have hale := hcl.arena_len_le
  unfold dimacsBound at har
  refine ⟨by omega, fun h => by rw [h] at hlt; simp at hlt; omega⟩

theorem red_rrState_self (s : FullState) :
    rrState s s.scratch.red_refs = s := by
  rcases s with ⟨core, sc⟩; cases sc; rfl

private theorem red_rrState_set_rr (s : FullState) (rri : List (BitVec 32))
    (idx : Nat) (v : BitVec 32) :
    { (rrState s rri) with
      scratch := { (rrState s rri).scratch with
        red_refs := (rrState s rri).scratch.red_refs.set idx v } } =
      rrState s (rri.set idx v) := by
  rcases s with ⟨core, sc⟩; cases sc; rfl

private theorem red_tmpState_self (s : FullState) :
    { s with core := { s.core with tmp := s.core.tmp } } = s := by
  rcases s with ⟨core, sc⟩; cases core; rfl

private theorem red_arState_self (s : FullState) :
    { s with core := { s.core with arena := s.core.arena } } = s := by
  rcases s with ⟨core, sc⟩; cases core; rfl

theorem red_tarjan_guard_wp {Γ : Env} {Q : Post []} {X : XPost}
    {c : FullCfg} {F0 : CNF Nat} {sA : FullState} {rri : List (BitVec 32)}
    {R : Mem 64 → Prop} {mi : Mem 64} (x : BitVec 32) {nlits : BitVec 64}
    (hnlits : nlits = BitVec.ofNat 64 sA.core.cur_vars <<< 1)
    (J : Cont [i32]) (hJ : ∀ v : BitVec 32, J (v, ()) mi)
    (hspA : FullSparseInv c F0 sA)
    (hm : (FullMem c (rrState sA rri) ⋆ R) mi) :
    wp Γ Q X
      (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (.var x, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool (by decide),
            args := (.var p.1, .var nlits, ()) } fun p =>
        Expr.jnz (.var p.1)
          (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (.var x, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (.var p.1, .imm 4, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (.var c.pTarjanReach, .var p.1, ()) } fun p =>
            Expr.load i32 (.var p.1) fun ld => Expr.jump J (.var ld, ()))
          (Expr.jump J (.imm 0, ()))) mi := by
  subst hnlits
  rfast_line; c0_hsplit
  · have hlt : (BitVec.setWidth 64 x).toNat < sA.scratch.tarjan_reach.length :=
      red_tarjan_lt_of_nat hspA.1.lengths.core_ok.cur_vars_le c.hmaxv
        hspA.1.lengths.scratch_ok.tarjan_reach_len hc
    rfast_line; exact hJ _
  · rfast_line; exact hJ 0#32

theorem red_rr_store_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : FullCfg} {sA : FullState} {R : Mem 64 → Prop} {rri : List (BitVec 32)}
    {off : BitVec 64} {v : Val i32} {e : Expr Val Cont rs} {mi : Mem 64} {bn : BitVec 64}
    (hoff : off.toNat < bn.toNat) (hbn : bn.toNat ≤ rri.length)
    (hmem : ∀ k < bn.toNat, (rri[k]?.getD 0#32).toNat ∈ fullArenaClauseRefs sA)
    (hv : v.toNat ∈ fullArenaClauseRefs sA)
    (hm : (FullMem c (rrState sA rri) ⋆ R) mi)
    (hcont : ∀ rri' mi', rri'.length = rri.length →
      (∀ k < bn.toNat, (rri'[k]?.getD 0#32).toNat ∈ fullArenaClauseRefs sA) →
      (FullMem c (rrState sA rri') ⋆ R) mi' →
      wp Γ Q X e mi') :
    wp Γ Q X (.store (.var v) (.var (c.pRedRefs + off * 4#64)) e) mi := by
  have hidx : off.toNat < (rrState sA rri).scratch.red_refs.length := by
    rw [rrState_red_refs]; omega
  refine wp_store_sep (FullArenaTactics.c0_store_full_red_refs v hidx hm) fun mi' hm' => ?_
  rw [red_rrState_set_rr] at hm'
  exact hcont (rri.set off.toNat v) mi' (by rw [List.length_set])
    (red_rr_set_mem hbn hoff hmem hv) hm'

theorem red_ar_getElem_eq {ar : List (BitVec 32)} {i j : Nat}
    {h1 : i < ar.length} {h2 : j < ar.length} (hij : i = j) :
    ar[i]'h1 = ar[j]'h2 := by
  subst hij; rfl

@[expose] def redRewatchExpr (c : FullCfg) (cr old0 old1 l0 l1 : Val i32) (Jskip2 : Cont []) :
    Expr Val Cont [] :=
  Expr.group (fun _ => Blocks.cons (fun (_ : Tup Val []) => Expr.jump Jskip2 ()) Blocks.nil)
    fun Js =>
  Expr.group (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
    Expr.group (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
      Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_unwatch_large"
        (Arg.var c.hdr, Arg.var old0, Arg.var cr, ()) fun _ =>
      Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_unwatch_large"
        (Arg.var c.hdr, Arg.var old1, Arg.var cr, ()) fun _ =>
      Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var cr, ()) } fun p5 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p5.fst, Arg.imm 1, ()) } fun p6 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p6.fst, Arg.imm 4, ()) } fun p7 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var c.pArena, Arg.var p7.fst, ()) } fun p8 =>
      Expr.store (Arg.imm (t := i32) 2) (Arg.var p8.fst)
        (Expr.group (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var c.hdr, Arg.imm 760, ()) } fun po =>
            Expr.store (Arg.imm (t := i64) 1) (Arg.var po.fst) (Expr.ret ())) Blocks.nil)
          fun Js3 =>
        Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                    args := (Arg.var l1, Arg.imm 2147483647, ()) } fun p9 =>
        Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [Ty.bool]) "kissat_push_watch"
          (Arg.var c.hdr, Arg.var l0, Arg.var p9.fst, Arg.var cr, Arg.imm 2, ()) fun p10 =>
        Expr.jnz (Arg.var p10.fst)
          (Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                       args := (Arg.var l0, Arg.imm 2147483647, ()) } fun p11 =>
           Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [Ty.bool]) "kissat_push_watch"
             (Arg.var c.hdr, Arg.var l1, Arg.var p11.fst, Arg.var cr, Arg.imm 2, ()) fun p12 =>
           Expr.jnz (Arg.var p12.fst) (Expr.jump Js.fst ()) (Expr.jump Js3.fst ()))
          (Expr.jump Js3.fst ()))) Blocks.nil) fun Js2 =>
    Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                args := (Arg.var l0, Arg.var old1, ()) } fun p2 =>
    Expr.jnz (Arg.var p2.fst)
      (Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                   args := (Arg.var l1, Arg.var old0, ()) } fun p =>
       Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst ()) (Expr.jump Js2.fst ()))
      (Expr.jump Js2.fst ())) Blocks.nil) fun Js1 =>
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
              args := (Arg.var l0, Arg.var old0, ()) } fun p1 =>
  Expr.jnz (Arg.var p1.fst)
    (Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                 args := (Arg.var l1, Arg.var old1, ()) } fun p =>
     Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst ()) (Expr.jump Js1.fst ()))
    (Expr.jump Js1.fst ())

theorem red_rewatch_wp {Γ : Env} {Q : Post []} {X : XPost}
    (hUnwatch : Γ.Has "kissat_unwatch_large" fullUnwatchLargeSpec)
    (hWatchPush : Γ.Has "kissat_push_watch" fullWatchPushSpec)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {s s3 : FullState}
    {R : Mem 64 → Prop} {bn bi : BitVec 64} {cr old0 old1 l0 l1 : BitVec 32}
    {m3 : Mem 64} {Jskip2 : Cont []}
    (hmem : ∀ k < bn.toNat, (s.scratch.red_refs[k]?.getD 0#32).toNat ∈ fullArenaClauseRefs s)
    (hinv3 : RedLoop1Inv c F0 F_cur s R bn bi s3 m3)
    (hcr_mem3 : cr.toNat ∈ fullArenaClauseRefs s3)
    (hng3 : fullArenaClauseGarb s3 cr.toNat = false)
    (hJskip2 : ∀ sj mj, RedLoop1Inv c F0 F_cur s R bn bi sj mj → Jskip2 () mj)
    (hQ : ∀ s' m',
      FullSparseInv c F0 s' → s'.core.cur_level = s.core.cur_level →
      s'.core.cur_vars = s.core.cur_vars → s'.core.arena_len = s.core.arena_len →
      s'.core.probing = s.core.probing → s'.core.fuel = s.core.fuel →
      fullArenaClauseRefs s' = fullArenaClauseRefs s →
      s'.scratch.red_refs.length = c.red_cap →
      (∀ k < bn.toNat, (s'.scratch.red_refs[k]?.getD 0#32).toNat ∈ fullArenaClauseRefs s') →
      (FullMem c s' ⋆ R) m' → Q () m') :
    wp Γ Q X (redRewatchExpr c cr old0 old1 l0 l1 Jskip2) m3 := by
  obtain ⟨hbi_le, hspW3, hcl3, hcv3, hal3, hprb3, hfl3, hrefs3, hrr3, hm3⟩ := hinv3
  have hcr1_64 : (BitVec.setWidth 64 cr + 1#64).toNat = cr.toNat + 1 := by
    have := cr.isLt; bv_omega
  have hcr1_bd : cr.toNat + 1 < c.arena_cap := by
    have hwf := (hspW3.2.1.arena.refs_wf _ hcr_mem3).1
    have := hspW3.1.core_ok.arena_len_le; omega
  dsimp only [redRewatchExpr]
  refine wp_join_group (fun _ mj => Jskip2 () mj)
    (fun _ _ mj h => by rfast_blk; exact h) fun Jdone hJdone => ?_
  have hdone3 : Jdone () m3 := hJdone () m3 (hJskip2 s3 m3
    ⟨hbi_le, hspW3, hcl3, hcv3, hal3, hprb3, hfl3, hrefs3, hrr3, hm3⟩)
  refine wp_join_group (fun _ mj => mj = m3) ?_ ?_
  · rintro _ _ mj hmj; subst mj; rfast_blk
    refine wp_join_group (fun _ mj => mj = m3) ?_ ?_
    · rintro _ _ mj hmj; subst mj; rfast_blk
      viv_call hUnwatch
      refine ⟨c, s3, R, rfl, hspW3.1, viv_watchLayout_of_sparse hspW3,
        hm3, fun wv4 ws4 wu4 m4 hlen4 _ hmw4 hm4 => ?_⟩
      let s4 : FullState := { s3 with core :=
        { s3.core with wvec := wv4, wstk := ws4, wusable := wu4 } }
      have hspW4 : FullSparseInvW c F0 F_cur s4 :=
        red_sparseInvW_of_unwatch hspW3 hlen4 (hmw4 F_cur hspW3.2.1.watches)
      viv_call hUnwatch
      refine ⟨c, s4, R, rfl, hspW4.1, viv_watchLayout_of_sparse hspW4,
        hm4, fun wv5 ws5 wu5 m5 hlen5 _ hmw5 hm5 => ?_⟩
      let s5 : FullState := { s4 with core :=
        { s4.core with wvec := wv5, wstk := ws5, wusable := wu5 } }
      have hspW5 : FullSparseInvW c F0 F_cur s5 :=
        red_sparseInvW_of_unwatch hspW4 hlen5 (hmw5 F_cur hspW4.2.1.watches)
      have har5_1 : (BitVec.setWidth 64 cr + 1#64).toNat < s5.core.arena.length := by
        rw [hcr1_64, hspW5.1.core_ok.arena_len_arr]; exact hcr1_bd
      rstep_lets
      refine wp_store_sep (FullArenaTactics.c0_store_full_arena 2#32 har5_1 hm5)
        fun m6 hm6' => ?_
      let s6 : FullState := { s5 with core :=
        { s5.core with arena := s5.core.arena.set (cr.toNat + 1) 2#32 } }
      have hcr_mem5 : cr.toNat ∈ fullArenaClauseRefs s5 := hcr_mem3
      obtain ⟨hspW6, hrefs6, _, _⟩ := red_sparseInvW_set_search hspW5 hcr_mem5 hng3 2#32
      have hm6 : (FullMem c s6 ⋆ R) m6 := by dsimp only [s6]; rwa [← hcr1_64]
      have hrefs6_s : fullArenaClauseRefs s6 = fullArenaClauseRefs s := hrefs6.trans hrefs3
      have hcr_mem6 : cr.toNat ∈ fullArenaClauseRefs s6 := hrefs6 ▸ hcr_mem5
      have hcr_ne : cr.toNat < 0x80000000 ∧ cr ≠ 0xFFFFFFFF#32 :=
        red_cref_ne_ff hspW6.1.core_ok (by have := (hspW6.2.1.arena.refs_wf _ hcr_mem6).1; omega)
      refine wp_join_group
        (fun _ mw => ∃ sw, RedLoop1Inv c F0 F_cur s R bn bi sw mw)
        (fun _ _ mw ⟨sw, _, hspWw, hclw, hcvw, halw, hprbw, hflw, hrefsw, hrrw, hmw⟩ => by
          rfast_blk
          have hspO : FullSparseInvW c F0 F_cur
              { sw with core := { sw.core with oom := 1#64 } } := viv_with_oomW hspWw 1#64
          exact hQ _ _ hspO.toSparse hclw hcvw halw hprbw hflw hrefsw
            hspO.1.scratch_ok.red_refs_len
            (fun k hk => by
              change (sw.scratch.red_refs[k]?.getD 0#32).toNat ∈ fullArenaClauseRefs sw
              rw [hrefsw, hrrw]; exact hmem k hk)
            (by assumption))
        fun Joom hJoom => ?_
      rfast_line; viv_call hWatchPush
      refine ⟨c, s6, R, rfl, hspW6.1, viv_watchLayout_of_sparse hspW6,
        fun h => absurd h (by decide),
        fun _ => ⟨(bv32_mask_lo31_props l1).2, hcr_ne.2⟩, hm6,
        fun ok1 wv7 ws7 wl7 wu7 wso7 m7 hlen7 hlay7 hoth7 hok1t hok1f hm7 => ?_⟩
      let sw1 : FullState :=
        ⟨{ s6.core with wvec := wv7, wstk := ws7, wlen := wl7, wusable := wu7 },
         { s6.scratch with wsort := wso7 }⟩
      have hspW7 : FullSparseInvW c F0 F_cur sw1 :=
        fullWatchPush_large_preserves_sparseInvW hspW6
          (bv32_mask_lo31_props l1).1 hcr_ne.1 hcr_mem6 hlen7 hlay7 hoth7
          (fun h => let t := hok1t h; ⟨t.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2 rfl⟩)
          (fun h => (hok1f h).1)
      rfast_line; c0_hsplit
      · rfast_line; viv_call hWatchPush
        refine ⟨c, sw1, R, rfl, hspW7.1, viv_watchLayout_of_sparse hspW7,
          fun h => absurd h (by decide),
          fun _ => ⟨(bv32_mask_lo31_props l0).2, hcr_ne.2⟩, hm7,
          fun ok2 wv8 ws8 wl8 wu8 wso8 m8 hlen8 hlay8 hoth8 hok2t hok2f hm8 => ?_⟩
        let sw2 : FullState :=
          ⟨{ sw1.core with wvec := wv8, wstk := ws8, wlen := wl8, wusable := wu8 },
           { sw1.scratch with wsort := wso8 }⟩
        have hspW8 : FullSparseInvW c F0 F_cur sw2 :=
          fullWatchPush_large_preserves_sparseInvW hspW7
            (bv32_mask_lo31_props l0).1 hcr_ne.1 hcr_mem6 hlen8 hlay8 hoth8
            (fun h => let t := hok2t h; ⟨t.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2 rfl⟩)
            (fun h => (hok2f h).1)
        rfast_line; c0_hsplit
        · rfast_line
          exact hJdone () m8 (hJskip2 sw2 m8
            ⟨hbi_le, hspW8, hcl3, hcv3, hal3, hprb3, hfl3, hrefs6_s, hrr3, hm8⟩)
        · rfast_line
          exact hJoom () m8
            ⟨sw2, hbi_le, hspW8, hcl3, hcv3, hal3, hprb3, hfl3, hrefs6_s, hrr3, hm8⟩
      · rfast_line
        exact hJoom () m7
          ⟨sw1, hbi_le, hspW7, hcl3, hcv3, hal3, hprb3, hfl3, hrefs6_s, hrr3, hm7⟩
    · intro Js2 hJs2
      rfast_line; c0_hsplit
      · rfast_line; c0_hsplit
        · rfast_line; exact hdone3
        · rfast_line; exact hJs2 () m3 rfl
      · rfast_line; exact hJs2 () m3 rfl
  · intro Js1 hJs1
    rfast_line; c0_hsplit
    · rfast_line; c0_hsplit
      · rfast_line; exact hdone3
      · rfast_line; exact hJs1 () m3 rfl
    · rfast_line; exact hJs1 () m3 rfl

@[expose] def redCopySortExpr (c : FullCfg) (cr sz : Val i32) (after : Expr Val Cont []) :
    Expr Val Cont [] :=
  Expr.group (fun Js => Blocks.cons (fun (p : Tup Val [i32]) =>
    Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                args := (Arg.var p.fst, Arg.var sz, ()) } fun p1 =>
    Expr.jnz (Arg.var p1.fst)
      (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var p2.fst, Arg.imm 4, ()) } fun p3 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var c.pTmp, Arg.var p3.fst, ()) } fun p4 =>
       Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var cr, ()) } fun p5 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p5.fst, Arg.imm 3, ()) } fun p6 =>
       Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) } fun p7 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p6.fst, Arg.var p7.fst, ()) } fun p8 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var p8.fst, Arg.imm 4, ()) } fun p9 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var c.pArena, Arg.var p9.fst, ()) } fun p10 =>
       Expr.load i32 (Arg.var p10.fst) fun ld =>
       Expr.store (Arg.var ld) (Arg.var p4.fst)
         (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                      args := (Arg.var p.fst, Arg.imm 1, ()) } fun pn =>
          Expr.jump Js.fst (Arg.var pn.fst, ())))
      (Expr.call (as := [i64, i32]) (bs := []) "kissat_vivify_sort_by_counts"
        (Arg.var c.hdr, Arg.var sz, ()) fun _ =>
       Expr.group (fun Js2 => Blocks.cons (fun (p : Tup Val [i32]) =>
         Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                     args := (Arg.var p.fst, Arg.var sz, ()) } fun p2 =>
         Expr.jnz (Arg.var p2.fst)
           (Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                        args := (Arg.var cr, ()) } fun p3 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p3.fst, Arg.imm 3, ()) } fun p4 =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                        args := (Arg.var p.fst, ()) } fun p5 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p4.fst, Arg.var p5.fst, ()) } fun p6 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p6.fst, Arg.imm 4, ()) } fun p7 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var c.pArena, Arg.var p7.fst, ()) } fun p8 =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                        args := (Arg.var p.fst, ()) } fun p9 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p9.fst, Arg.imm 4, ()) } fun p10 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var c.pTmp, Arg.var p10.fst, ()) } fun p11 =>
            Expr.load i32 (Arg.var p11.fst) fun ld =>
            Expr.store (Arg.var ld) (Arg.var p8.fst)
              (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                           args := (Arg.var p.fst, Arg.imm 1, ()) } fun pn =>
               Expr.jump Js2.fst (Arg.var pn.fst, ())))
           after) Blocks.nil) fun Js2 => Expr.jump Js2.fst (Arg.imm 0, ()))) Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, ())

theorem red_copy_sort_wp {Γ : Env} {Q : Post []} {X : XPost}
    (hSortCounts : Γ.Has "kissat_vivify_sort_by_counts" Spec.fullVivSortCountsM6Spec)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {s si : FullState}
    {R : Mem 64 → Prop} {bn bi : BitVec 64} {cr sz : BitVec 32} {mi : Mem 64}
    {after : Expr Val Cont []}
    (hinv : RedLoop1Inv c F0 F_cur s R bn bi si mi)
    (hcr_mem : cr.toNat ∈ fullArenaClauseRefs si)
    (hng : fullArenaClauseGarb si cr.toNat = false)
    (hsz_eq : fullArenaClauseSize si cr.toNat = sz.toNat)
    (hsz_le_mx : sz.toNat ≤ c.max_vars)
    (hcr_end : cr.toNat + 3 + sz.toNat ≤ si.core.arena.length)
    (hafter : ∀ s2 m2,
      RedLoop1Inv c F0 F_cur s R bn bi s2 m2 →
      fullArenaClauseGarb s2 cr.toNat = false →
      fullArenaClauseSize s2 cr.toNat = sz.toNat →
      wp Γ Q X after m2) :
    wp Γ Q X (redCopySortExpr c cr sz after) mi := by
  obtain ⟨hbi_le, hspW, hcl, hcv, hal, hprb, hfl, hrefs, hrr_eq, hm_i⟩ := hinv
  dsimp only [redCopySortExpr]
  refine wp_while_state1 (α := BitVec 32 × List (BitVec 32))
    (fun st => st.1) (fun st => sz.toNat - st.1.toNat)
    (fun (k, tmp_k) mk => k.toNat ≤ sz.toNat ∧ tmp_k.length = c.max_vars ∧
      (∀ j < k.toNat, tmp_k[j]? = si.core.arena[cr.toNat + 3 + j]?) ∧
      (FullMem c { si with core := { si.core with tmp := tmp_k } } ⋆ R) mk)
    ?_ ?_
  · intro Jcp hJcp; rfast_line
    exact hJcp (0#32, si.core.tmp) mi
      ⟨Nat.zero_le _, hspW.1.core_ok.tmp_len_arr, (fun _ h => by cases h),
       by rwa [red_tmpState_self]⟩
  · rintro Jcp ⟨k, tmp_k⟩ mk ⟨hk_le, htmp_len, hcp_k, hmk⟩ ihcp
    rfast_blk; c0_hsplit
    · have hk_lt : k.toNat < sz.toNat := hc
      have har_idx : (BitVec.setWidth 64 cr + 3#64 + BitVec.setWidth 64 k).toNat =
          cr.toNat + 3 + k.toNat := by have := cr.isLt; bv_omega
      have hk64 : (BitVec.setWidth 64 k).toNat = k.toNat := by bv_omega
      have hk_ar : (BitVec.setWidth 64 cr + 3#64 + BitVec.setWidth 64 k).toNat <
          si.core.arena.length := by rw [har_idx]; omega
      have hk_tmp : (BitVec.setWidth 64 k).toNat < tmp_k.length := by rw [hk64, htmp_len]; omega
      rfast_line
      have hst := red_bv32_succ_le hk_lt
      refine ihcp (k + 1#32, tmp_k.set (BitVec.setWidth 64 k).toNat
        (si.core.arena[(BitVec.setWidth 64 cr + 3#64 + BitVec.setWidth 64 k).toNat]'hk_ar)) _
        hst.2 ⟨hst.1, by rw [List.length_set]; exact htmp_len, fun j hj => ?_, by assumption⟩
      rw [hk64]
      by_cases hjk : j = k.toNat
      · subst hjk
        rw [List.getElem?_set_self (by omega), List.getElem?_eq_getElem (by omega)]
        simp only [har_idx]
      · rw [List.getElem?_set_ne (Ne.symm hjk)]; exact hcp_k j (by bv_omega)
    · have hk_eq : k.toNat = sz.toNat := by omega
      rw [hk_eq] at hcp_k
      let si_t : FullState := { si with core := { si.core with tmp := tmp_k } }
      have hspW_t : FullSparseInvW c F0 F_cur si_t := viv_with_tmp hspW htmp_len
      have htmp_lt : ∀ j < sz.toNat, (tmp_k[j]?.getD 0#32).toNat < 2 * c.max_vars := by
        intro j hj; rw [hcp_k j hj]
        have hj_bd : cr.toNat + 3 + j < si.core.arena.length := by omega
        rw [List.getElem?_eq_getElem hj_bd, Option.getD_some]
        exact Nat.lt_of_lt_of_le
          (red_lit_lt_of_sparse hspW hcr_mem hng (by rw [hsz_eq]; exact hj) hj_bd)
          (Nat.mul_le_mul_left 2 hspW.1.core_ok.cur_vars_le)
      viv_call hSortCounts
      refine ⟨c, si_t, R, rfl, hspW_t.1, hsz_le_mx, htmp_lt, hmk,
        fun tmp1 m1 htmp1_len hperm1 _ hm1 => ?_⟩
      let si1 : FullState := { si with core := { si.core with tmp := tmp1 } }
      have hspW_1 : FullSparseInvW c F0 F_cur si1 := viv_with_tmp hspW htmp1_len
      rfast_line
      refine wp_while_state1 (α := BitVec 32 × List (BitVec 32))
        (fun st => st.1) (fun st => sz.toNat - st.1.toNat)
        (fun (k2, ar_k) mk2 => k2.toNat ≤ sz.toNat ∧ ar_k.length = c.arena_cap ∧
          (∀ p, (p < cr.toNat + 3 ∨ cr.toNat + 3 + k2.toNat ≤ p) →
            ar_k[p]? = si.core.arena[p]?) ∧
          (∀ j < k2.toNat, ar_k[cr.toNat + 3 + j]? = tmp1[j]?) ∧
          (FullMem c { si1 with core := { si1.core with arena := ar_k } } ⋆ R) mk2)
        ?_ ?_
      · intro Jwb hJwb; rfast_line
        exact hJwb (0#32, si.core.arena) m1
          ⟨Nat.zero_le _, hspW.1.core_ok.arena_len_arr, fun _ _ => rfl,
           (fun _ h => by cases h), by rwa [red_arState_self]⟩
      · rintro Jwb ⟨k2, ar_k⟩ mk2 ⟨hk2_le, hark_len, hout_k, hwb_k, hmk2⟩ ihwb
        rfast_blk; c0_hsplit
        · have hk2_lt : k2.toNat < sz.toNat := hc
          have hk2_64 : (BitVec.setWidth 64 k2).toNat = k2.toNat := by bv_omega
          have har_idx : (BitVec.setWidth 64 cr + 3#64 + BitVec.setWidth 64 k2).toNat =
              cr.toNat + 3 + k2.toNat := by have := cr.isLt; bv_omega
          have hk2_tmp : (BitVec.setWidth 64 k2).toNat < tmp1.length := by
            rw [hk2_64, htmp1_len]; omega
          have hk2_ar : (BitVec.setWidth 64 cr + 3#64 + BitVec.setWidth 64 k2).toNat <
              ar_k.length := by
            rw [har_idx, hark_len, ← hspW.1.core_ok.arena_len_arr]; omega
          rfast_line
          have hst := red_bv32_succ_le hk2_lt
          refine ihwb (k2 + 1#32, ar_k.set
            (BitVec.setWidth 64 cr + 3#64 + BitVec.setWidth 64 k2).toNat
            (tmp1[(BitVec.setWidth 64 k2).toNat]'hk2_tmp)) _ hst.2
            ⟨hst.1, by rw [List.length_set]; exact hark_len,
             fun p hp => by
               rw [har_idx, List.getElem?_set_ne (by bv_omega)]
               exact hout_k p (by bv_omega),
             fun j hj => by
               rw [har_idx]
               by_cases hjk : j = k2.toNat
               · subst hjk
                 rw [List.getElem?_set_self (by rw [← har_idx]; exact hk2_ar),
                   List.getElem?_eq_getElem (by rw [htmp1_len]; omega)]
                 simp only [hk2_64]
               · rw [List.getElem?_set_ne (by omega)]; exact hwb_k j (by bv_omega),
             by assumption⟩
        · have hk2_eq : k2.toNat = sz.toNat := by omega
          rw [hk2_eq] at hout_k hwb_k
          have hperm_ar := red_copy_perm hcr_end
            (hark_len.trans hspW.1.core_ok.arena_len_arr.symm)
            (by rw [htmp_len]; exact hsz_le_mx) (by rw [htmp1_len]; exact hsz_le_mx)
            hcp_k hperm1 hwb_k
          have hsz1_eq : fullArenaClauseSize si1 cr.toNat = sz.toNat := hsz_eq
          obtain ⟨hspW2, hrefs2, hng2, hsz2⟩ :=
            red_sparseInvW_arena_perm_or_search hspW_1 hcr_mem hng hark_len
              (fun p hp _ => hout_k p (by rwa [hsz1_eq] at hp))
              (by rw [hsz1_eq]; exact hperm_ar)
          let s2 : FullState := { si1 with core := { si1.core with arena := ar_k } }
          exact hafter s2 mk2
            ⟨hbi_le, hspW2, hcl, hcv, hal, hprb, hfl, hrefs2.trans hrefs, hrr_eq, hmk2⟩
            hng2 (hsz2.trans hsz_eq)

@[expose] def redBestWatchExpr (c : FullCfg) (cr sz l0 l1 : Val i32) (Jbw : Cont [i32, i32]) :
    Expr Val Cont [] :=
  Expr.group (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
    Expr.group (fun Jp => Blocks.cons (fun (p : Tup Val [i32]) =>
      Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                  args := (Arg.var p.fst, Arg.imm 2, ()) } fun p1 =>
      Expr.jnz (Arg.var p1.fst)
        (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var cr, ()) } fun p2 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var p2.fst, Arg.imm 3, ()) } fun p3 =>
         Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                     args := (Arg.var p.fst, ()) } fun p4 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var p3.fst, Arg.var p4.fst, ()) } fun p5 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var p5.fst, Arg.imm 4, ()) } fun p6 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var c.pArena, Arg.var p6.fst, ()) } fun p7 =>
         Expr.load i32 (Arg.var p7.fst) fun ld =>
         Expr.call (as := [i64, i32]) (bs := [i64]) "kissat_vivify_watch_rank"
           (Arg.var c.hdr, Arg.var ld, ()) fun p8 =>
         Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                     args := (Arg.var p.fst, Arg.imm 1, ()) } fun p9 =>
         Expr.group (fun Jj => Blocks.cons (fun (pj : Tup Val [i32, i64, i32]) =>
           Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                       args := (Arg.var pj.snd.snd.fst, Arg.var sz, ()) } fun q1 =>
           Expr.jnz (Arg.var q1.fst)
             (Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                          args := (Arg.var cr, ()) } fun q2 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var q2.fst, Arg.imm 3, ()) } fun q3 =>
              Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                          args := (Arg.var pj.snd.snd.fst, ()) } fun q4 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var q3.fst, Arg.var q4.fst, ()) } fun q5 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var q5.fst, Arg.imm 4, ()) } fun q6 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var c.pArena, Arg.var q6.fst, ()) } fun q7 =>
              Expr.load i32 (Arg.var q7.fst) fun ldj =>
              Expr.call (as := [i64, i32]) (bs := [i64]) "kissat_vivify_watch_rank"
                (Arg.var c.hdr, Arg.var ldj, ()) fun q8 =>
              Expr.group (fun _ => Blocks.cons (fun (pb : Tup Val [i32, i64]) =>
                Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                            args := (Arg.var pj.snd.snd.fst, Arg.imm 1, ()) } fun q10 =>
                Expr.jump Jj.fst (Arg.var pb.fst, Arg.var pb.snd.fst, Arg.var q10.fst, ()))
                Blocks.nil) fun Jb =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide),
                          args := (Arg.var q8.fst, Arg.var pj.snd.fst, ()) } fun q9 =>
              Expr.jnz (Arg.var q9.fst)
                (Expr.jump Jb.fst (Arg.var pj.snd.snd.fst, Arg.var q8.fst, ()))
                (Expr.jump Jb.fst (Arg.var pj.fst, Arg.var pj.snd.fst, ())))
             (Expr.group (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
                Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                            args := (Arg.var p.fst, Arg.imm 1, ()) } fun r0 =>
                Expr.jump Jp.fst (Arg.var r0.fst, ())) Blocks.nil) fun Jsw =>
              Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide),
                          args := (Arg.var pj.fst, Arg.var p.fst, ()) } fun r1 =>
              Expr.jnz (Arg.var r1.fst)
                (Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                             args := (Arg.var cr, ()) } fun r2 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var r2.fst, Arg.imm 3, ()) } fun r3 =>
                 Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                             args := (Arg.var p.fst, ()) } fun r4 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var r3.fst, Arg.var r4.fst, ()) } fun r5 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                             args := (Arg.var r5.fst, Arg.imm 4, ()) } fun r6 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var c.pArena, Arg.var r6.fst, ()) } fun r7 =>
                 Expr.load i32 (Arg.var r7.fst) fun ld_sw =>
                 Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                             args := (Arg.var cr, ()) } fun s2 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var s2.fst, Arg.imm 3, ()) } fun s3 =>
                 Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                             args := (Arg.var p.fst, ()) } fun s4 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var s3.fst, Arg.var s4.fst, ()) } fun s5 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                             args := (Arg.var s5.fst, Arg.imm 4, ()) } fun s6 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var c.pArena, Arg.var s6.fst, ()) } fun s7 =>
                 Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                             args := (Arg.var cr, ()) } fun t2 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var t2.fst, Arg.imm 3, ()) } fun t3 =>
                 Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                             args := (Arg.var pj.fst, ()) } fun t4 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var t3.fst, Arg.var t4.fst, ()) } fun t5 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                             args := (Arg.var t5.fst, Arg.imm 4, ()) } fun t6 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var c.pArena, Arg.var t6.fst, ()) } fun t7 =>
                 Expr.load i32 (Arg.var t7.fst) fun ld_b =>
                 Expr.store (Arg.var ld_b) (Arg.var s7.fst)
                   (Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                args := (Arg.var cr, ()) } fun u2 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var u2.fst, Arg.imm 3, ()) } fun u3 =>
                    Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                args := (Arg.var pj.fst, ()) } fun u4 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var u3.fst, Arg.var u4.fst, ()) } fun u5 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.var u5.fst, Arg.imm 4, ()) } fun u6 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var c.pArena, Arg.var u6.fst, ()) } fun u7 =>
                    Expr.store (Arg.var ld_sw) (Arg.var u7.fst) (Expr.jump Jsw.fst ())))
                (Expr.jump Jsw.fst ()))) Blocks.nil) fun Jj =>
         Expr.jump Jj.fst (Arg.var p.fst, Arg.var p8.fst, Arg.var p9.fst, ()))
        (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var cr, ()) } fun v1 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var v1.fst, Arg.imm 3, ()) } fun v2 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var v2.fst, Arg.imm 4, ()) } fun v3 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var c.pArena, Arg.var v3.fst, ()) } fun v4 =>
         Expr.load i32 (Arg.var v4.fst) fun ld0 =>
         Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var cr, ()) } fun w1 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var w1.fst, Arg.imm 4, ()) } fun w2 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var w2.fst, Arg.imm 4, ()) } fun w3 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var c.pArena, Arg.var w3.fst, ()) } fun w4 =>
         Expr.load i32 (Arg.var w4.fst) fun ld1 =>
         Expr.jump Jbw (Arg.var ld0, Arg.var ld1, ()))) Blocks.nil)
      fun Jp => Expr.jump Jp.fst (Arg.imm 0, ())) Blocks.nil) fun Js1 =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var l0, ()) } fun z1 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var c.pVals, Arg.var z1.fst, ()) } fun z2 =>
  Expr.load i8 (Arg.var z2.fst) fun lv0 =>
  Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun z3 =>
  Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var lv0, ()) } fun z4 =>
  Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var z3.fst, ()) } fun z5 =>
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.slt i32 Ty.bool (by decide),
              args := (Arg.var z4.fst, Arg.var z5.fst, ()) } fun z6 =>
  Expr.jnz (Arg.var z6.fst) (Expr.jump Js1.fst ())
    (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var l1, ()) } fun y1 =>
     Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var c.pVals, Arg.var y1.fst, ()) } fun y2 =>
     Expr.load i8 (Arg.var y2.fst) fun lv1 =>
     Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun y3 =>
     Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var lv1, ()) } fun y4 =>
     Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var y3.fst, ()) } fun y5 =>
     Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.slt i32 Ty.bool (by decide),
                 args := (Arg.var y4.fst, Arg.var y5.fst, ()) } fun y6 =>
     Expr.jnz (Arg.var y6.fst) (Expr.jump Js1.fst ())
       (Expr.jump Jbw (Arg.var l0, Arg.var l1, ())))

theorem red_best_watch_wp {Γ : Env} {Q : Post []} {X : XPost}
    (hWatchRank : Γ.Has "kissat_vivify_watch_rank" Spec.fullVivWatchRankM6Spec)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {s s2 : FullState}
    {R : Mem 64 → Prop} {bn bi : BitVec 64} {cr sz l0 l1 : BitVec 32} {m2 : Mem 64}
    {Jbw : Cont [i32, i32]}
    (hinv2 : RedLoop1Inv c F0 F_cur s R bn bi s2 m2)
    (hcr_mem2 : cr.toNat ∈ fullArenaClauseRefs s2)
    (hng2 : fullArenaClauseGarb s2 cr.toNat = false)
    (hsz2_eq : fullArenaClauseSize s2 cr.toNat = sz.toNat)
    (hsz_ge3 : 3 ≤ sz.toNat)
    (hcr_end : cr.toNat + 3 + sz.toNat ≤ c.arena_cap)
    (hl0_lt : l0.toNat < 2 * s2.core.cur_vars)
    (hl1_lt : l1.toNat < 2 * s2.core.cur_vars)
    (hJbw : ∀ la lb s3 m3,
      RedLoop1Inv c F0 F_cur s R bn bi s3 m3 →
      fullArenaClauseGarb s3 cr.toNat = false →
      fullArenaClauseSize s3 cr.toNat = sz.toNat →
      la.toNat < 2 * s3.core.cur_vars → lb.toNat < 2 * s3.core.cur_vars →
      Jbw (la, lb, ()) m3) :
    wp Γ Q X (redBestWatchExpr c cr sz l0 l1 Jbw) m2 := by
  obtain ⟨hbi_le, hspW2, hcl2, hcv2, hal2, hprb2, hfl2, hrefs2, hrr2, hm2⟩ := hinv2
  have hcr3_64 : (BitVec.setWidth 64 cr + 3#64).toNat = cr.toNat + 3 := by
    have := cr.isLt; bv_omega
  have hcr4_64 : (BitVec.setWidth 64 cr + 4#64).toNat = cr.toNat + 4 := by
    have := cr.isLt; bv_omega
  dsimp only [redBestWatchExpr]
  refine wp_join_group (fun _ mj => mj = m2) ?_ ?_
  · rintro _ _ mj hmj; subst mj; rfast_blk
    refine wp_while_state1 (t := i32) (α := BitVec 32 × FullState)
      (fun st => st.1) (fun st => 2 - st.1.toNat)
      (fun (pos, sp) mp => pos.toNat ≤ 2 ∧ RedLoop1Inv c F0 F_cur s R bn bi sp mp ∧
        fullArenaClauseGarb sp cr.toNat = false ∧ fullArenaClauseSize sp cr.toNat = sz.toNat)
      ?_ ?_
    · intro Jp hJp; rfast_line
      exact hJp (0#32, s2) m2
        ⟨Nat.zero_le _, ⟨hbi_le, hspW2, hcl2, hcv2, hal2, hprb2, hfl2, hrefs2, hrr2, hm2⟩,
         hng2, hsz2_eq⟩
    · rintro Jp ⟨pos, sp⟩ mp ⟨hpos_le, hinv_p, hng_p, hsz_p⟩ ihp
      obtain ⟨_, hspWp, hclp, hcvp, halp, hprbp, hflp, hrefsp, hrrp, hmp⟩ := hinv_p
      have hcr_memp : cr.toNat ∈ fullArenaClauseRefs sp := by rw [hrefsp, ← hrefs2]; exact hcr_mem2
      rfast_blk; c0_hsplit
      · have hpos_lt : pos.toNat < 2 := hc
        have hpos_idx : (BitVec.setWidth 64 cr + 3#64 + BitVec.setWidth 64 pos).toNat =
            cr.toNat + 3 + pos.toNat := by have := cr.isLt; bv_omega
        have har_pos : (BitVec.setWidth 64 cr + 3#64 + BitVec.setWidth 64 pos).toNat <
            sp.core.arena.length := by
          rw [hpos_idx, hspWp.1.core_ok.arena_len_arr]; omega
        have hlit_pos : (sp.core.arena[(BitVec.setWidth 64 cr + 3#64 +
            BitVec.setWidth 64 pos).toNat]'har_pos).toNat < 2 * sp.core.cur_vars := by
          have hbd : cr.toNat + 3 + pos.toNat < sp.core.arena.length := hpos_idx ▸ har_pos
          rw [red_ar_getElem_eq (h2 := hbd) hpos_idx]
          exact red_lit_lt_of_sparse hspWp hcr_memp hng_p (by rw [hsz_p]; omega) hbd
        rfast_line; viv_call hWatchRank
        refine ⟨c, sp, R, rfl, hspWp.1, hlit_pos, hmp, fun brank => ?_⟩
        rfast_line
        refine wp_while_state (ts := [i32, i64, i32])
          (α := BitVec 32 × BitVec 64 × BitVec 32)
          (fun st => (st.1, st.2.1, st.2.2, ()))
          (fun st => sz.toNat - st.2.2.toNat)
          (fun (best, _, j) mj => mj = mp ∧ best.toNat < sz.toNat ∧ j.toNat ≤ sz.toNat)
          ?_ ?_
        · intro Jj hJj; rfast_line
          exact hJj (pos, brank, pos + 1#32) mp ⟨rfl, by omega, by bv_omega⟩
        · rintro Jj ⟨best, br, j⟩ mj ⟨hmj, hbest_lt, hj_le⟩ ihj
          subst mj; rfast_blk; c0_hsplit
          · have hj_lt : j.toNat < sz.toNat := hc
            have hj_idx : (BitVec.setWidth 64 cr + 3#64 + BitVec.setWidth 64 j).toNat =
                cr.toNat + 3 + j.toNat := by have := cr.isLt; bv_omega
            have har_j : (BitVec.setWidth 64 cr + 3#64 + BitVec.setWidth 64 j).toNat <
                sp.core.arena.length := by
              rw [hj_idx, hspWp.1.core_ok.arena_len_arr]; omega
            have hlit_j : (sp.core.arena[(BitVec.setWidth 64 cr + 3#64 +
                BitVec.setWidth 64 j).toNat]'har_j).toNat < 2 * sp.core.cur_vars := by
              have hbd : cr.toNat + 3 + j.toNat < sp.core.arena.length := hj_idx ▸ har_j
              rw [red_ar_getElem_eq (h2 := hbd) hj_idx]
              exact red_lit_lt_of_sparse hspWp hcr_memp hng_p (by rw [hsz_p]; omega) hbd
            rfast_line; viv_call hWatchRank
            refine ⟨c, sp, R, rfl, hspWp.1, hlit_j, hmp, fun rk => ?_⟩
            rfast_line
            refine wp_join_state (ts := [i32, i64]) (α := BitVec 32 × BitVec 64)
              (fun st => (st.1, st.2, ())) (fun (b', _) m' => m' = mp ∧ b'.toNat < sz.toNat)
              ?_ ?_
            · rintro _ ⟨b', r'⟩ m' ⟨hm', hb'⟩; subst m'; rfast_blk
              have hst := red_bv32_succ_le hj_lt
              exact ihj (b', r', j + 1#32) mp hst.2 ⟨rfl, hb', hst.1⟩
            · intro Jb hJb; rfast_line; c0_hsplit
              · rfast_line; exact hJb (j, rk) mp ⟨rfl, hj_lt⟩
              · rfast_line; exact hJb (best, br) mp ⟨rfl, hbest_lt⟩
          · refine wp_join_group
              (fun _ msw => ∃ sp', RedLoop1Inv c F0 F_cur s R bn bi sp' msw ∧
                fullArenaClauseGarb sp' cr.toNat = false ∧
                fullArenaClauseSize sp' cr.toNat = sz.toNat)
              (fun _ _ msw ⟨sp', hinv', hng', hsz'⟩ => by
                rfast_blk
                have hst := red_bv32_succ_le (sz := 2#32) (by simpa using hpos_lt)
                exact ihp (pos + 1#32, sp') msw hst.2 ⟨hst.1, hinv', hng', hsz'⟩)
              fun Jsw hJsw => ?_
            rfast_line; c0_hsplit
            · have hbest_idx : (BitVec.setWidth 64 cr + 3#64 + BitVec.setWidth 64 best).toNat =
                  cr.toNat + 3 + best.toNat := by have := cr.isLt; bv_omega
              have har_best : (BitVec.setWidth 64 cr + 3#64 + BitVec.setWidth 64 best).toNat <
                  sp.core.arena.length := by
                rw [hbest_idx, hspWp.1.core_ok.arena_len_arr]; omega
              have har_pos_bd : cr.toNat + 3 + pos.toNat < sp.core.arena.length :=
                hpos_idx ▸ har_pos
              have har_best_bd : cr.toNat + 3 + best.toNat < sp.core.arena.length :=
                hbest_idx ▸ har_best
              have har_best2 : (BitVec.setWidth 64 cr + 3#64 + BitVec.setWidth 64 best).toNat <
                  (sp.core.arena.set (BitVec.setWidth 64 cr + 3#64 + BitVec.setWidth 64 pos).toNat
                    (sp.core.arena[(BitVec.setWidth 64 cr + 3#64 +
                      BitVec.setWidth 64 best).toNat]'har_best)).length := by
                rw [List.length_set]; exact har_best
              rfast_line
              obtain ⟨hspWsw, hrefssw, hngsw, hszsw⟩ :=
                red_sparseInvW_swap_lits hspWp hcr_memp hng_p
                  (by rw [hsz_p]; omega) (by rw [hsz_p]; omega) har_pos_bd har_best_bd
              let sp' : FullState := { sp with core := { sp.core with
                arena := (sp.core.arena.set (cr.toNat + 3 + pos.toNat)
                  (sp.core.arena[cr.toNat + 3 + best.toNat]'har_best_bd)).set
                  (cr.toNat + 3 + best.toNat)
                  (sp.core.arena[cr.toNat + 3 + pos.toNat]'har_pos_bd) } }
              refine hJsw () _
                ⟨sp', ⟨hbi_le, hspWsw, hclp, hcvp, halp, hprbp, hflp,
                  hrefssw.trans hrefsp, hrrp, ?_⟩, hngsw, hszsw.trans hsz_p⟩
              have h1 := red_ar_getElem_eq (h1 := har_best) (h2 := har_best_bd) hbest_idx
              have h2 := red_ar_getElem_eq (h1 := har_pos) (h2 := har_pos_bd) hpos_idx
              dsimp only [sp']; rw [← h1, ← h2, ← hpos_idx, ← hbest_idx]; assumption
            · rfast_line
              exact hJsw () mp
                ⟨sp, ⟨hbi_le, hspWp, hclp, hcvp, halp, hprbp, hflp, hrefsp, hrrp, hmp⟩,
                 hng_p, hsz_p⟩
      · have har_p3 : (BitVec.setWidth 64 cr + 3#64).toNat < sp.core.arena.length := by
          rw [hcr3_64, hspWp.1.core_ok.arena_len_arr]; omega
        have har_p4 : (BitVec.setWidth 64 cr + 4#64).toNat < sp.core.arena.length := by
          rw [hcr4_64, hspWp.1.core_ok.arena_len_arr]; omega
        have hp3_bd : cr.toNat + 3 < sp.core.arena.length := hcr3_64 ▸ har_p3
        have hp4_bd : cr.toNat + 4 < sp.core.arena.length := hcr4_64 ▸ har_p4
        rfast_line
        exact hJbw _ _ sp mp
          ⟨hbi_le, hspWp, hclp, hcvp, halp, hprbp, hflp, hrefsp, hrrp, hmp⟩ hng_p hsz_p
          (by rw [red_ar_getElem_eq (h2 := hp3_bd)
                  (show (BitVec.setWidth 64 cr + (3 : BitVec 64)).toNat = cr.toNat + 3
                    from hcr3_64)]
              exact red_lit_lt_of_sparse hspWp hcr_memp hng_p (j := 0)
                (by rw [hsz_p]; omega) hp3_bd)
          (by rw [red_ar_getElem_eq (h2 := hp4_bd)
                  (show (BitVec.setWidth 64 cr + (4 : BitVec 64)).toNat = cr.toNat + 4
                    from hcr4_64)]
              exact red_lit_lt_of_sparse hspWp hcr_memp hng_p (j := 1)
                (by rw [hsz_p]; omega) hp4_bd)
  · intro Jrun hJrun
    have hvl0 : (BitVec.setWidth 64 l0).toNat < s2.core.vals.length := by
      have hlt := Nat.lt_of_lt_of_le hl0_lt (Nat.mul_le_mul_left 2 hspW2.1.core_ok.cur_vars_le)
      rw [hspW2.1.core_ok.vals_len]; bv_omega
    have hvl1 : (BitVec.setWidth 64 l1).toNat < s2.core.vals.length := by
      have hlt := Nat.lt_of_lt_of_le hl1_lt (Nat.mul_le_mul_left 2 hspW2.1.core_ok.cur_vars_le)
      rw [hspW2.1.core_ok.vals_len]; bv_omega
    rfast_line; c0_hsplit
    · rfast_line; exact hJrun () m2 rfl
    · rfast_line; c0_hsplit
      · rfast_line; exact hJrun () m2 rfl
      · rfast_line
        exact hJbw l0 l1 s2 m2
          ⟨hbi_le, hspW2, hcl2, hcv2, hal2, hprb2, hfl2, hrefs2, hrr2, hm2⟩
          hng2 hsz2_eq hl0_lt hl1_lt

end

end LeanQbe.T.Examples.Kissat.Proof.Vivify
