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

private theorem red_mid_arena_perm {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} {cref : Nat} (hlen : s.LengthsOk c)
    (hwm : FullWitnessMid c F0 F_cur s.core cref) (hnd : FullArenaVarsNodup s)
    (hmc : FullLitMarksClear c s) (hext : FullExtScratchOk c s) (hdm : s.core.dense_mode = 0#64)
    (href : cref ∈ fullArenaClauseRefs s) (hng : fullArenaClauseGarb s cref = false)
    {arena' : List (BitVec 32)} (hal' : arena'.length = c.arena_cap)
    (hout : ∀ k, (k < cref + 3 ∨ cref + 3 + fullArenaClauseSize s cref ≤ k) →
      k ≠ cref + 1 → arena'[k]? = s.core.arena[k]?)
    (hperm : ((arena'.drop (cref + 3)).take (fullArenaClauseSize s cref)).Perm
      ((s.core.arena.drop (cref + 3)).take (fullArenaClauseSize s cref))) :
    let s' : FullState := { s with core := { s.core with arena := arena' } }
    s'.LengthsOk c ∧ FullWitnessMid c F0 F_cur s'.core cref ∧ FullLitMarksClear c s' ∧
    FullArenaVarsNodup s' ∧ FullExtScratchOk c s' ∧ s'.core.dense_mode = 0#64 ∧
    fullArenaClauseRefs s' = fullArenaClauseRefs s ∧
    fullArenaClauseGarb s' cref = false ∧
    fullArenaClauseSize s' cref = fullArenaClauseSize s cref := by
  intro s'
  obtain ⟨hcl', hwm', hdm', hrefs, hng', hsz', hpr⟩ :=
    hwm.arena_perm hlen.core_ok hdm href hng hal' hout hperm
  have hnd' : FullArenaVarsNodup s' := fun r hr hngr => by
    change r ∈ fullArenaClauseRefsCore s'.core at hr; rw [hrefs] at hr
    exact (((hpr r hr).2.map (· / 2)).nodup_iff).mpr (hnd r hr ((hpr r hr).1.symm.trans hngr))
  have hext' : FullExtScratchOk c s' :=
    ⟨fun i hi => (hext.1 i hi).imp id (fun h => by
        change _ ∈ fullArenaClauseRefsCore s'.core; rw [hrefs]; exact h), hext.2⟩
  exact ⟨⟨hcl', hlen.scratch_ok⟩, hwm', hmc, hnd', hext', hdm', hrefs, hng', hsz'⟩

private theorem red_set_search2_sparseInvW {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} {cref : Nat} (hlen : s.LengthsOk c)
    (hwm : FullWitnessMid c F0 F_cur s.core cref) (hnd : FullArenaVarsNodup s)
    (hmc : FullLitMarksClear c s) (hext : FullExtScratchOk c s) (hdm : s.core.dense_mode = 0#64)
    (href : cref ∈ fullArenaClauseRefs s) (hng : fullArenaClauseGarb s cref = false)
    (hsz3 : 3 ≤ fullArenaClauseSize s cref)
    (hunwat : ∀ l < 2 * s.core.cur_vars,
      ∀ pr ∈ watchLargePairs s.core.wstk (fullWatchOff s l) (fullWatchSize s l),
        pr.2.toNat ≠ cref) :
    let s' : FullState :=
      { s with core := { s.core with arena := s.core.arena.set (cref + 1) 2#32 } }
    FullSparseInvW c F0 F_cur s' ∧ fullArenaClauseRefs s' = fullArenaClauseRefs s ∧
    fullArenaClauseGarb s' cref = false ∧
    fullArenaClauseSize s' cref = fullArenaClauseSize s cref := by
  intro s'
  have har_len := hlen.core_ok.arena_len_arr
  have h1_lt : cref + 1 < s.core.arena.length := by
    have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, har0, _, _, _, _⟩ := hwm
    have := (har0.refs_wf cref href).1; have := hlen.core_ok.arena_len_le; omega
  have hperm : ((s'.core.arena.drop (cref + 3)).take (fullArenaClauseSize s cref)).Perm
      ((s.core.arena.drop (cref + 3)).take (fullArenaClauseSize s cref)) :=
    List.Perm.of_eq (List.ext_getElem? fun i => by
      by_cases hi : i < fullArenaClauseSize s cref
      · rw [List.getElem?_take, ite_eq_left hi, List.getElem?_take, ite_eq_left hi,
          List.getElem?_drop, List.getElem?_drop]; exact List.getElem?_set_ne (by omega)
      · rw [List.getElem?_take, ite_eq_right hi, List.getElem?_take, ite_eq_right hi])
  obtain ⟨hlen', hwm', hmc', hnd', hext', hdm', hrefs', hng', hsz'⟩ :=
    red_mid_arena_perm hlen hwm hnd hmc hext hdm href hng (by rw [List.length_set]; exact har_len)
      (fun _ _ hne => List.getElem?_set_ne (Ne.symm hne)) hperm
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbcp'⟩ := hwm'
  refine ⟨⟨hlen', FullWitnessMid.toFullWitnessInv hwm' (hbcp'.toFullBcpInv (fun _ _ =>
    have h1_2 : (s'.core.arena[cref + 1]?.getD 0#32).toNat = 2 := by
      dsimp only [s']; rw [List.getElem?_set_self h1_lt, Option.getD_some]; rfl
    ⟨by rw [h1_2]; decide, by rw [h1_2]; change 2 < fullArenaClauseSize s' cref; rw [hsz']; omega⟩)
    (fun _ _ _ l hl pr hmem heq => absurd heq (hunwat l hl pr hmem))),
    hmc', hnd', hext', hdm'⟩, hrefs', hng', hsz'⟩

private theorem red_mid_swap_lits {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} {cref a b : Nat} (hlen : s.LengthsOk c)
    (hwm : FullWitnessMid c F0 F_cur s.core cref) (hnd : FullArenaVarsNodup s)
    (hmc : FullLitMarksClear c s) (hext : FullExtScratchOk c s) (hdm : s.core.dense_mode = 0#64)
    (href : cref ∈ fullArenaClauseRefs s) (hng : fullArenaClauseGarb s cref = false)
    (ha : a < fullArenaClauseSize s cref) (hb : b < fullArenaClauseSize s cref)
    (hab : cref + 3 + a < s.core.arena.length) (hbb : cref + 3 + b < s.core.arena.length) :
    let ar := s.core.arena
    let ar' := (ar.set (cref + 3 + a) (ar[cref + 3 + b]'hbb)).set (cref + 3 + b)
      (ar[cref + 3 + a]'hab)
    let s' : FullState := { s with core := { s.core with arena := ar' } }
    s'.LengthsOk c ∧ FullWitnessMid c F0 F_cur s'.core cref ∧ FullLitMarksClear c s' ∧
    FullArenaVarsNodup s' ∧ FullExtScratchOk c s' ∧ s'.core.dense_mode = 0#64 ∧
    fullArenaClauseRefs s' = fullArenaClauseRefs s ∧
    fullArenaClauseGarb s' cref = false ∧
    fullArenaClauseSize s' cref = fullArenaClauseSize s cref := by
  intro ar ar'
  have har_len := hlen.core_ok.arena_len_arr
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, har0, _, _, _, _⟩ := hwm
  have hwf := har0.refs_wf cref href
  have hbd : cref + 3 + fullArenaClauseSize s cref ≤ ar.length := by
    have : fullArenaClauseSize s cref = fullArenaClauseSizeCore s.core cref := rfl
    have : ar.length = c.arena_cap := har_len; have := hlen.core_ok.arena_len_le; omega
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
  exact red_mid_arena_perm hlen hwm hnd hmc hext hdm href hng
    (by simp [ar', ar, har_len]) (fun k hk _ => by
      dsimp only [ar']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)])
    (hslice_eq ▸ hsw)

theorem red_lit_lt_of_arena {c : FullCfg} {F_cur : List (List Nat)}
    {k : FullCoreState} (hcl : k.LengthsOk c) (har : FullArenaClausesInv c F_cur k)
    {cref j : Nat} (href : cref ∈ fullArenaClauseRefsCore k)
    (hng : fullArenaClauseGarbCore k cref = false)
    (hj : j < fullArenaClauseSizeCore k cref) (hbd : cref + 3 + j < k.arena.length) :
    (k.arena[cref + 3 + j]'hbd).toNat < 2 * k.cur_vars := by
  have hwf := har.refs_wf cref href
  have hsz_bd : cref + 3 + fullArenaClauseSizeCore k cref ≤ k.arena.length := by
    have := hcl.arena_len_le; have := hcl.arena_len_arr; omega
  have hmem : (k.arena[cref + 3 + j]'hbd).toNat ∈ fullArenaClauseLitsCore k cref :=
    (mem_fullArenaClauseLitsCore_iff hsz_bd).mpr ⟨j, hj, rfl⟩
  exact har.lits_lt cref href hng _ hmem

theorem red_lit_lt_of_sparse {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hsp : FullSparseInvW c F0 F_cur s) {cref j : Nat}
    (href : cref ∈ fullArenaClauseRefs s) (hng : fullArenaClauseGarb s cref = false)
    (hj : j < fullArenaClauseSize s cref) (hbd : cref + 3 + j < s.core.arena.length) :
    (s.core.arena[cref + 3 + j]'hbd).toNat < 2 * s.core.cur_vars :=
  red_lit_lt_of_arena hsp.1.core_ok hsp.2.1.arena href hng hj hbd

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
  si.scratch.red_refs = s0.scratch.red_refs ∧ si.core.oom = 0#64 ∧ (FullMem c si ⋆ R) mi

@[expose] def RedMidInv (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat))
    (s0 : FullState) (R : Mem 64 → Prop) (bn bi : BitVec 64) (cr old0 old1 : BitVec 32)
    (si : FullState) (mi : Mem 64) : Prop :=
  bi.toNat ≤ bn.toNat ∧ si.LengthsOk c ∧ FullWitnessMid c F0 F_cur si.core cr.toNat ∧
  FullLitMarksClear c si ∧ FullArenaVarsNodup si ∧ FullExtScratchOk c si ∧
  si.core.dense_mode = 0#64 ∧
  (2 ≤ (si.core.arena[cr.toNat + 1]?.getD 0#32).toNat ∧
    (si.core.arena[cr.toNat + 1]?.getD 0#32).toNat < fullArenaClauseSize si cr.toNat) ∧
  (∀ l < 2 * si.core.cur_vars,
    ∀ pr ∈ watchLargePairs si.core.wstk (fullWatchOff si l) (fullWatchSize si l),
      pr.2.toNat = cr.toNat → l = old0.toNat ∨ l = old1.toNat) ∧
  si.core.cur_level = s0.core.cur_level ∧ si.core.cur_vars = s0.core.cur_vars ∧
  si.core.arena_len = s0.core.arena_len ∧ si.core.probing = s0.core.probing ∧
  si.core.fuel = s0.core.fuel ∧ fullArenaClauseRefs si = fullArenaClauseRefs s0 ∧
  si.scratch.red_refs = s0.scratch.red_refs ∧ si.core.oom = 0#64 ∧ (FullMem c si ⋆ R) mi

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
    (hinv3 : RedMidInv c F0 F_cur s R bn bi cr old0 old1 s3 m3)
    (hcr_mem3 : cr.toNat ∈ fullArenaClauseRefs s3)
    (hng3 : fullArenaClauseGarb s3 cr.toNat = false)
    (hsz_ge3 : 3 ≤ fullArenaClauseSize s3 cr.toNat)
    (hold0_lt : old0.toNat < 2 * s3.core.cur_vars)
    (hold1_lt : old1.toNat < 2 * s3.core.cur_vars)
    (hl0_eq : s3.core.arena[cr.toNat + 3]? = some l0)
    (hl1_eq : s3.core.arena[cr.toNat + 4]? = some l1)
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
  obtain ⟨hbi_le, hlen3, hwm3, hmc3, hnd3, hext3, hdm3, hsrch3, hwat_cr3, hcl3, hcv3, hal3,
    hprb3, hfl3, hrefs3, hrr3, hoom3, hm3⟩ := hinv3
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, har3, hwat3, _, _, hbcp3⟩ := hwm3
  have hlay3 : WatchStackLayout s3.core := by
    have h := hwat3; unfold ModeWatchesInv at h; simp only [hdm3, ↓reduceIte] at h; exact h.layout
  have hwat_s3 : WatchesInv F_cur s3.core := by
    have h := hwat3; unfold ModeWatchesInv at h; simp only [hdm3, ↓reduceIte] at h; exact h
  have hcr1_64 : (BitVec.setWidth 64 cr + 1#64).toNat = cr.toNat + 1 := by
    have := cr.isLt; bv_omega
  have hcr1_bd : cr.toNat + 1 < c.arena_cap := by
    have hwf := (har3.refs_wf _ hcr_mem3).1; have := hlen3.core_ok.arena_len_le; omega
  have hcr_lo30 : (cr &&& 0xC0000000#32) = 0#32 := by
    have ha := c.harena; unfold dimacsBound at ha
    have hlt30 : cr.toNat < 2 ^ 30 := by omega
    ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_zero]
    by_cases h30 : i < 30
    · have : (0xC0000000#32 : BitVec 32)[i] = false := by
        rw [BitVec.getElem_eq_testBit_toNat]; revert i h30; decide
      simp [this]
    · rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_lt_two_pow (by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 30 ≤ i by omega); omega)]; simp
  have hdone_of : (l0.toNat = old0.toNat ∧ l1.toNat = old1.toNat) ∨
      (l0.toNat = old1.toNat ∧ l1.toNat = old0.toNat) →
      FullSparseInvW c F0 F_cur s3 := fun heq =>
    ⟨hlen3, hwm3.toFullWitnessInv
        (hbcp3.toFullBcpInv (fun _ _ => hsrch3) fun _ _ _ l hl pr hm hr => by
      have h34 : (s3.core.arena[cr.toNat + 3]?.getD 0#32).toNat = l0.toNat ∧
          (s3.core.arena[cr.toNat + 4]?.getD 0#32).toNat = l1.toNat := by simp [hl0_eq, hl1_eq]
      rw [h34.1, h34.2]
      rcases hwat_cr3 l hl pr hm hr with h | h <;> rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega),
     hmc3, hnd3, hext3, hdm3⟩
  dsimp only [redRewatchExpr]
  refine wp_join_group (fun _ mj => Jskip2 () mj)
    (fun _ _ mj h => by rfast_blk; exact h) fun Jdone hJdone => ?_
  refine wp_join_group (fun _ mj => mj = m3) ?_ ?_
  · rintro _ _ mj hmj; subst mj; rfast_blk
    refine wp_join_group (fun _ mj => mj = m3) ?_ ?_
    · rintro _ _ mj hmj; subst mj; rfast_blk
      viv_call hUnwatch
      refine ⟨c, s3, R, rfl, hlen3, hlay3, hm3,
        fun wv4 ws4 wu4 m4 hlen4 hlay4 hmw4 hsub4 hunw4 hm4 => ?_⟩
      let s4 : FullState := { s3 with core :=
        { s3.core with wvec := wv4, wstk := ws4, wusable := wu4 } }
      have hwat4 := hmw4 F_cur hwat3
      have hsub4' := hsub4 hdm3 F_cur hwat_s3
      have hunw4' := hunw4 hold0_lt hcr_lo30 hdm3 F_cur hwat_s3 (hbcp3.2 hdm3 old0.toNat hold0_lt).1
      have hwm4 := hwm3.unwatch hsub4' hwat4
      have hwat_s4 : WatchesInv F_cur s4.core := by
        simpa only [ModeWatchesInv, s4, hdm3, ↓reduceIte] using hwat4
      have hwat_cr4 : ∀ l < 2 * s4.core.cur_vars,
          ∀ pr ∈ watchLargePairs ws4 (fullWatchOff s4 l) (fullWatchSize s4 l),
            pr.2.toNat = cr.toNat → l = old1.toNat := fun l hl pr hm hr => by
        rcases hwat_cr3 l hl pr ((hsub4' l hl).subset hm) hr with rfl | rfl
        · exact absurd (BitVec.eq_of_toNat_eq hr) (hunw4' pr hm)
        · rfl
      viv_call hUnwatch
      refine ⟨c, s4, R, rfl, hlen4, hlay4, hm4,
        fun wv5 ws5 wu5 m5 hlen5 _ hmw5 hsub5 hunw5 hm5 => ?_⟩
      let s5 : FullState := { s4 with core :=
        { s4.core with wvec := wv5, wstk := ws5, wusable := wu5 } }
      have hsub5' := hsub5 hdm3 F_cur hwat_s4
      have hwm5 := hwm4.unwatch hsub5' (hmw5 F_cur hwat4)
      have hunw5_cr : ∀ l < 2 * s5.core.cur_vars,
          ∀ pr ∈ watchLargePairs ws5 (fullWatchOff s5 l) (fullWatchSize s5 l),
            pr.2.toNat ≠ cr.toNat := fun l hl pr hm hr => by
        have h1 : l = old1.toNat := hwat_cr4 l hl pr ((hsub5' l hl).subset hm) hr
        subst l
        have hb5 : ((watchLargePairs s4.core.wstk (fullWatchOff s4 old1.toNat)
            (fullWatchSize s4 old1.toNat)).map (·.2.toNat)).Nodup := by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbcp4⟩ := hwm4
          exact (hbcp4.2 hdm3 old1.toNat hold1_lt).1
        exact hunw5 hold1_lt hcr_lo30 hdm3 F_cur hwat_s4 hb5 pr hm (BitVec.eq_of_toNat_eq hr)
      have har5_1 : (BitVec.setWidth 64 cr + 1#64).toNat < s5.core.arena.length := by
        rw [hcr1_64, hlen5.core_ok.arena_len_arr]; exact hcr1_bd
      rstep_lets
      refine wp_store_sep (FullArenaTactics.c0_store_full_arena 2#32 har5_1 hm5)
        fun m6 hm6' => ?_
      let s6 : FullState := { s5 with core :=
        { s5.core with arena := s5.core.arena.set (cr.toNat + 1) 2#32 } }
      have hcr_mem5 : cr.toNat ∈ fullArenaClauseRefs s5 := hcr_mem3
      obtain ⟨hspW6, hrefs6, _, _⟩ :=
        red_set_search2_sparseInvW hlen5 hwm5 hnd3 hmc3 hext3 hdm3 hcr_mem5 hng3 hsz_ge3 hunw5_cr
      have hm6 : (FullMem c s6 ⋆ R) m6 := by dsimp only [s6]; rwa [← hcr1_64]
      have hrefs6_s : fullArenaClauseRefs s6 = fullArenaClauseRefs s := hrefs6.trans hrefs3
      have hcr_mem6 : cr.toNat ∈ fullArenaClauseRefs s6 := hrefs6 ▸ hcr_mem5
      have hcr_ne : cr.toNat < 0x80000000 ∧ cr ≠ 0xFFFFFFFF#32 :=
        red_cref_ne_ff hspW6.1.core_ok (by have := (hspW6.2.1.arena.refs_wf _ hcr_mem6).1; omega)
      refine wp_join_group
        (fun _ mw => ∃ sw, RedLoop1Inv c F0 F_cur s R bn bi sw mw)
        (fun _ _ mw ⟨sw, _, hspWw, hclw, hcvw, halw, hprbw, hflw, hrefsw, hrrw, _, hmw⟩ => by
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
      have hcr_not6 : ∀ l < 2 * s6.core.cur_vars,
          cr.toNat ∉ (watchLargePairs s6.core.wstk (fullWatchOff s6 l)
            (fullWatchSize s6 l)).map (·.2.toNat) := fun l hl => by
        simp only [List.mem_map]; rintro ⟨pr, hm, hpr⟩; exact hunw5_cr l hl pr hm hpr
      have hcr3_end : cr.toNat + 3 + fullArenaClauseSizeCore s3.core cr.toNat ≤
        s3.core.arena.length := by
        have := (har3.refs_wf _ hcr_mem3).2.2.1; have := (har3.refs_wf _ hcr_mem3).2.2.2.1
        have := hlen3.core_ok.arena_len_le; have := hlen3.core_ok.arena_len_arr; omega
      have hcr3_sz : 3 ≤ fullArenaClauseSizeCore s3.core cr.toNat := (har3.refs_wf _ hcr_mem3).2.1
      have hl0_6_lt : l0.toNat < 2 * s6.core.cur_vars := by
        have hbd : cr.toNat + 3 < s3.core.arena.length := by omega
        have heq := Option.some.inj ((List.getElem?_eq_getElem hbd).symm.trans hl0_eq)
        rw [← heq]; exact red_lit_lt_of_arena hlen3.core_ok har3 hcr_mem3 hng3 (j := 0) (by
            omega) hbd
      have hl1_6_lt : l1.toNat < 2 * s6.core.cur_vars := by
        have hbd : cr.toNat + 4 < s3.core.arena.length := by omega
        have heq := Option.some.inj ((List.getElem?_eq_getElem hbd).symm.trans hl1_eq)
        rw [← heq]; exact red_lit_lt_of_arena hlen3.core_ok har3 hcr_mem3 hng3 (j := 1) (by
            omega) hbd
      have har6_l0 : (s6.core.arena[cr.toNat + 3]?.getD 0#32).toNat = l0.toNat := by
        dsimp only [s6]; rw [List.getElem?_set_ne (by
            omega)]; change (s3.core.arena[cr.toNat + 3]?.getD 0#32).toNat = _; simp [hl0_eq]
      have har6_l1 : (s6.core.arena[cr.toNat + 4]?.getD 0#32).toNat = l1.toNat := by
        dsimp only [s6]; rw [List.getElem?_set_ne (by
            omega)]; change (s3.core.arena[cr.toNat + 4]?.getD 0#32).toNat = _; simp [hl1_eq]
      have hl1_and_le : (l1 &&& 2147483647#32).toNat < 2 * s6.core.cur_vars :=
        Nat.lt_of_le_of_lt (by rw [BitVec.toNat_and]; exact Nat.and_le_left) hl1_6_lt
      have hspW7 : FullSparseInvW c F0 F_cur sw1 :=
        fullWatchPush_large_preserves_sparseInvW hspW6
          (bv32_mask_lo31_props l1).1 hcr_ne.1 hcr_mem6 hl1_and_le (hcr_not6 _ hl0_6_lt)
          (fun _ => Or.inl har6_l0) hlen7 hlay7 hoth7
          (fun h => let t := hok1t h; ⟨t.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2 rfl⟩)
          (fun h => (hok1f h).1)
      rfast_line; c0_hsplit
      · rfast_line; viv_call hWatchPush
        have hcr_not7 : cr.toNat ∉ (watchLargePairs sw1.core.wstk (fullWatchOff sw1 l1.toNat)
            (fullWatchSize sw1 l1.toNat)).map (·.2.toNat) := by
          by_cases hne : l1.toNat = l0.toNat
          · exfalso
            have hnod := List.pairwise_iff_getElem.mp (hnd3 _ hcr_mem3 hng3)
            have hsz3_bd : cr.toNat + 3 + fullArenaClauseSizeCore s3.core cr.toNat ≤
              s3.core.arena.length := hcr3_end
            have hl_len : ((fullArenaClauseLitsCore s3.core cr.toNat).map (· / 2)).length =
                fullArenaClauseSizeCore s3.core cr.toNat := by
              simp [fullArenaClauseLitsCore, List.length_take, List.length_drop]; omega
            have hne' := hnod 0 1 (by rw [hl_len]; omega) (by rw [hl_len]; omega) (by decide)
            simp only [fullArenaClauseLitsCore, List.getElem_map, List.getElem_take,
              List.getElem_drop,
              Nat.add_zero] at hne'
            have hg3 : s3.core.arena[cr.toNat + 3]'(by omega) = l0 :=
              Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega)]; exact hl0_eq)
            have hg4 : s3.core.arena[cr.toNat + 3 + 1]'(by omega) = l1 :=
              Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega)]; exact hl1_eq)
            rw [hg3, hg4] at hne'; exact hne' (by rw [hne])
          · obtain ⟨hsz7, hpre7⟩ := hoth7 l1.toNat hl1_6_lt hne
            rw [show fullWatchSize sw1 l1.toNat = fullWatchSize s6 l1.toNat from hsz7,
              watchLargePairs_congr hpre7]; exact hcr_not6 _ hl1_6_lt
        have hl0_and_le : (l0 &&& 2147483647#32).toNat < 2 * sw1.core.cur_vars :=
          Nat.lt_of_le_of_lt (by rw [BitVec.toNat_and]; exact Nat.and_le_left) hl0_6_lt
        refine ⟨c, sw1, R, rfl, hspW7.1, viv_watchLayout_of_sparse hspW7, fun h => absurd h (by
            decide),
          fun _ => ⟨(bv32_mask_lo31_props l0).2, hcr_ne.2⟩, hm7,
          fun ok2 wv8 ws8 wl8 wu8 wso8 m8 hlen8 hlay8 hoth8 hok2t hok2f hm8 => ?_⟩
        let sw2 : FullState :=
          ⟨{ sw1.core with wvec := wv8, wstk := ws8, wlen := wl8, wusable := wu8 },
           { sw1.scratch with wsort := wso8 }⟩
        have hspW8 : FullSparseInvW c F0 F_cur sw2 := fullWatchPush_large_preserves_sparseInvW hspW7
          (bv32_mask_lo31_props l0).1 hcr_ne.1 hcr_mem6 hl0_and_le
          hcr_not7 (fun _ => Or.inr har6_l1) hlen8 hlay8 hoth8
          (fun h => let t := hok2t h; ⟨t.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2 rfl⟩)
          (fun h => (hok2f h).1)
        rfast_line; c0_hsplit
        · rfast_line; exact hJdone () m8 (hJskip2 sw2 m8
            ⟨hbi_le, hspW8, hcl3, hcv3, hal3, hprb3, hfl3, hrefs6_s, hrr3, hoom3, hm8⟩)
        · rfast_line; exact hJoom () m8
            ⟨sw2, hbi_le, hspW8, hcl3, hcv3, hal3, hprb3, hfl3, hrefs6_s, hrr3, hoom3, hm8⟩
      · rfast_line; exact hJoom () m7
          ⟨sw1, hbi_le, hspW7, hcl3, hcv3, hal3, hprb3, hfl3, hrefs6_s, hrr3, hoom3, hm7⟩
    · intro Js2 hJs2; rfast_line; c0_hsplit
      · rfast_line; c0_hsplit
        · rfast_line; exact hJdone () m3 (hJskip2 s3 m3
            ⟨hbi_le, hdone_of (Or.inr ⟨by c0_bound, by c0_bound⟩),
              hcl3, hcv3, hal3, hprb3, hfl3, hrefs3, hrr3, hoom3, hm3⟩)
        · rfast_line; exact hJs2 () m3 rfl
      · rfast_line; exact hJs2 () m3 rfl
  · intro Js1 hJs1; rfast_line; c0_hsplit
    · rfast_line; c0_hsplit
      · rfast_line; exact hJdone () m3 (hJskip2 s3 m3
          ⟨hbi_le, hdone_of (Or.inl ⟨by c0_bound, by c0_bound⟩),
            hcl3, hcv3, hal3, hprb3, hfl3, hrefs3, hrr3, hoom3, hm3⟩)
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
      RedMidInv c F0 F_cur s R bn bi cr
        (si.core.arena[cr.toNat + 3]?.getD 0#32)
        (si.core.arena[cr.toNat + 4]?.getD 0#32) s2 m2 →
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
       by rw [red_tmpState_self]; exact hm_i.2⟩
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
          obtain ⟨hlen2, hwm2, hmc2, hnd2, hext2, hdm2, hrefs2, hng2, hsz2⟩ :=
            red_mid_arena_perm hspW_1.1 (hspW_1.2.1.toMid cr.toNat) hspW_1.2.2.2.1 hspW_1.2.2.1
              hspW_1.2.2.2.2.1 hspW_1.2.2.2.2.2 hcr_mem hng hark_len
              (fun p hp _ => hout_k p (by rwa [hsz1_eq] at hp))
              (by rw [hsz1_eq]; exact hperm_ar)
          let s2 : FullState := { si1 with core := { si1.core with arena := ar_k } }
          have hsrch2 : 2 ≤ (s2.core.arena[cr.toNat + 1]?.getD 0#32).toNat ∧
              (s2.core.arena[cr.toNat + 1]?.getD 0#32).toNat < fullArenaClauseSize s2 cr.toNat := by
            have h0 := hspW.2.1.bcp_ok.srch_ok cr.toNat hcr_mem hng
            have h1 := hout_k (cr.toNat + 1) (Or.inl (by omega))
            dsimp only [s2]; rw [hsz2.trans hsz1_eq, ← hsz_eq, h1]; exact h0
          have hwat_cr2 : ∀ l < 2 * s2.core.cur_vars,
              ∀ pr ∈ watchLargePairs s2.core.wstk (fullWatchOff s2 l) (fullWatchSize s2 l),
                pr.2.toNat = cr.toNat →
                l = (si.core.arena[cr.toNat + 3]?.getD 0#32).toNat ∨
                l = (si.core.arena[cr.toNat + 4]?.getD 0#32).toNat := fun l hl pr hm hpr => by
            have h34 := ((hspW.2.1.bcp_ok.watch_ok hspW.2.2.2.2.2 l hl).2 pr hm).2.2 hm_i.1
              (by rwa [hpr])
            rw [hpr] at h34; exact h34.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
          exact hafter s2 mk2
            ⟨hbi_le, hlen2, hwm2, hmc2, hnd2, hext2, hdm2, hsrch2, hwat_cr2,
              hcl, hcv, hal, hprb, hfl, hrefs2.trans hrefs, hrr_eq, hm_i.1, hmk2⟩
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
    {R : Mem 64 → Prop} {bn bi : BitVec 64} {cr old0 old1 sz l0 l1 : BitVec 32}
    {m2 : Mem 64} {Jbw : Cont [i32, i32]}
    (hinv2 : RedMidInv c F0 F_cur s R bn bi cr old0 old1 s2 m2)
    (hcr_mem2 : cr.toNat ∈ fullArenaClauseRefs s2)
    (hng2 : fullArenaClauseGarb s2 cr.toNat = false)
    (hsz2_eq : fullArenaClauseSize s2 cr.toNat = sz.toNat)
    (hsz_ge3 : 3 ≤ sz.toNat)
    (hcr_end : cr.toNat + 3 + sz.toNat ≤ c.arena_cap)
    (hl0_eq2 : s2.core.arena[cr.toNat + 3]? = some l0)
    (hl1_eq2 : s2.core.arena[cr.toNat + 4]? = some l1)
    (hl0_lt : l0.toNat < 2 * s2.core.cur_vars)
    (hl1_lt : l1.toNat < 2 * s2.core.cur_vars)
    (hJbw : ∀ la lb s3 m3,
      RedMidInv c F0 F_cur s R bn bi cr old0 old1 s3 m3 →
      fullArenaClauseGarb s3 cr.toNat = false →
      fullArenaClauseSize s3 cr.toNat = sz.toNat →
      s3.core.arena[cr.toNat + 3]? = some la → s3.core.arena[cr.toNat + 4]? = some lb →
      la.toNat < 2 * s3.core.cur_vars → lb.toNat < 2 * s3.core.cur_vars →
      Jbw (la, lb, ()) m3) :
    wp Γ Q X (redBestWatchExpr c cr sz l0 l1 Jbw) m2 := by
  obtain ⟨hbi_le, hlen2, hwm2, hmc2, hnd2, hext2, hdm2, hsrch2, hwat_cr2, hcl2, hcv2, hal2,
    hprb2, hfl2, hrefs2, hrr2, hm2⟩ := hinv2
  have hcr3_64 : (BitVec.setWidth 64 cr + 3#64).toNat = cr.toNat + 3 := by
    have := cr.isLt; bv_omega
  have hcr4_64 : (BitVec.setWidth 64 cr + 4#64).toNat = cr.toNat + 4 := by
    have := cr.isLt; bv_omega
  dsimp only [redBestWatchExpr]
  refine wp_join_group (fun _ mj => mj = m2) ?_ ?_
  · rintro _ _ mj hmj; subst mj; rfast_blk
    refine wp_while_state1 (t := i32) (α := BitVec 32 × FullState)
      (fun st => st.1) (fun st => 2 - st.1.toNat)
      (fun (pos, sp) mp => pos.toNat ≤ 2 ∧
        RedMidInv c F0 F_cur s R bn bi cr old0 old1 sp mp ∧
        fullArenaClauseGarb sp cr.toNat = false ∧ fullArenaClauseSize sp cr.toNat = sz.toNat)
      ?_ ?_
    · intro Jp hJp; rfast_line
      exact hJp (0#32, s2) m2
        ⟨Nat.zero_le _, ⟨hbi_le, hlen2, hwm2, hmc2, hnd2, hext2, hdm2, hsrch2, hwat_cr2, hcl2,
          hcv2, hal2, hprb2, hfl2, hrefs2, hrr2, hm2⟩, hng2, hsz2_eq⟩
    · rintro Jp ⟨pos, sp⟩ mp ⟨hpos_le, hinv_p, hng_p, hsz_p⟩ ihp
      obtain ⟨_, hlenp, hwmp, hmcp, hndp, hextp, hdmp, hsrchp, hwat_crp, hclp, hcvp, halp, hprbp,
        hflp, hrefsp, hrrp, hoomp, hmp⟩ := hinv_p
      have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, har_p, _, _, _, _⟩ := hwmp
      have hcr_memp : cr.toNat ∈ fullArenaClauseRefs sp := by rw [hrefsp, ← hrefs2]; exact hcr_mem2
      rfast_blk; c0_hsplit
      · have hpos_lt : pos.toNat < 2 := hc
        have hpos_idx : (BitVec.setWidth 64 cr + 3#64 + BitVec.setWidth 64 pos).toNat =
            cr.toNat + 3 + pos.toNat := by have := cr.isLt; bv_omega
        have har_pos : (BitVec.setWidth 64 cr + 3#64 + BitVec.setWidth 64 pos).toNat <
            sp.core.arena.length := by rw [hpos_idx, hlenp.core_ok.arena_len_arr]; omega
        have hlit_pos : (sp.core.arena[(BitVec.setWidth 64 cr + 3#64 +
            BitVec.setWidth 64 pos).toNat]'har_pos).toNat < 2 * sp.core.cur_vars := by
          have hbd : cr.toNat + 3 + pos.toNat < sp.core.arena.length := hpos_idx ▸ har_pos
          rw [red_ar_getElem_eq (h2 := hbd) hpos_idx]
          exact red_lit_lt_of_arena hlenp.core_ok har_p hcr_memp hng_p
            (by unfold fullArenaClauseSize at hsz_p; rw [hsz_p]; omega) hbd
        rfast_line; viv_call hWatchRank
        refine ⟨c, sp, R, rfl, hlenp, hlit_pos, hmp, fun brank => ?_⟩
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
                sp.core.arena.length := by rw [hj_idx, hlenp.core_ok.arena_len_arr]; omega
            have hlit_j : (sp.core.arena[(BitVec.setWidth 64 cr + 3#64 +
                BitVec.setWidth 64 j).toNat]'har_j).toNat < 2 * sp.core.cur_vars := by
              have hbd : cr.toNat + 3 + j.toNat < sp.core.arena.length := hj_idx ▸ har_j
              rw [red_ar_getElem_eq (h2 := hbd) hj_idx]
              exact red_lit_lt_of_arena hlenp.core_ok har_p hcr_memp hng_p
                (by unfold fullArenaClauseSize at hsz_p; rw [hsz_p]; omega) hbd
            rfast_line; viv_call hWatchRank
            refine ⟨c, sp, R, rfl, hlenp, hlit_j, hmp, fun rk => ?_⟩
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
              (fun _ msw => ∃ sp', RedMidInv c F0 F_cur s R bn bi cr old0 old1 sp' msw ∧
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
                  sp.core.arena.length := by rw [hbest_idx, hlenp.core_ok.arena_len_arr]; omega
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
              obtain ⟨hlensw, hwmsw, hmcsw, hndsw, hextsw, hdmsw, hrefssw, hngsw, hszsw⟩ :=
                red_mid_swap_lits hlenp hwmp hndp hmcp hextp hdmp hcr_memp hng_p
                  (by rw [hsz_p]; omega) (by rw [hsz_p]; omega) har_pos_bd har_best_bd
              let sp' : FullState := { sp with core := { sp.core with
                arena := (sp.core.arena.set (cr.toNat + 3 + pos.toNat)
                  (sp.core.arena[cr.toNat + 3 + best.toNat]'har_best_bd)).set
                  (cr.toNat + 3 + best.toNat)
                  (sp.core.arena[cr.toNat + 3 + pos.toNat]'har_pos_bd) } }
              have hsrchsw : 2 ≤ (sp'.core.arena[cr.toNat + 1]?.getD 0#32).toNat ∧
                  (sp'.core.arena[cr.toNat + 1]?.getD 0#32).toNat <
                    fullArenaClauseSize sp' cr.toNat := by
                have h1 : sp'.core.arena[cr.toNat + 1]? = sp.core.arena[cr.toNat + 1]? := by
                  dsimp only [sp']; rw [List.getElem?_set_ne (by
                      omega), List.getElem?_set_ne (by omega)]
                have hsz_sp' : fullArenaClauseSize sp' cr.toNat = fullArenaClauseSize sp
                  cr.toNat := by
                  simpa only [sp'] using hszsw
                simpa only [hsz_sp', h1] using hsrchp
              refine hJsw () _
                ⟨sp', ⟨hbi_le, hlensw, hwmsw, hmcsw, hndsw, hextsw, hdmsw, hsrchsw, hwat_crp,
                  hclp, hcvp, halp, hprbp, hflp, hrefssw.trans hrefsp, hrrp, hoomp, ?_⟩,
                  hngsw, hszsw.trans hsz_p⟩
              have h1 := red_ar_getElem_eq (h1 := har_best) (h2 := har_best_bd) hbest_idx
              have h2 := red_ar_getElem_eq (h1 := har_pos) (h2 := har_pos_bd) hpos_idx
              dsimp only [sp']; rw [← h1, ← h2, ← hpos_idx, ← hbest_idx]; assumption
            · rfast_line
              exact hJsw () mp
                ⟨sp, ⟨hbi_le, hlenp, hwmp, hmcp, hndp, hextp, hdmp, hsrchp, hwat_crp, hclp, hcvp,
                  halp, hprbp, hflp, hrefsp, hrrp, hoomp, hmp⟩, hng_p, hsz_p⟩
      · have har_p3 : (BitVec.setWidth 64 cr + 3#64).toNat < sp.core.arena.length := by
          rw [hcr3_64, hlenp.core_ok.arena_len_arr]; omega
        have har_p4 : (BitVec.setWidth 64 cr + 4#64).toNat < sp.core.arena.length := by
          rw [hcr4_64, hlenp.core_ok.arena_len_arr]; omega
        have hp3_bd : cr.toNat + 3 < sp.core.arena.length := hcr3_64 ▸ har_p3
        have hp4_bd : cr.toNat + 4 < sp.core.arena.length := hcr4_64 ▸ har_p4
        have h3_eq : (BitVec.setWidth 64 cr + (3 : BitVec 64)).toNat = cr.toNat + 3 := hcr3_64
        have h4_eq : (BitVec.setWidth 64 cr + (4 : BitVec 64)).toNat = cr.toNat + 4 := hcr4_64
        have hsz_p' : fullArenaClauseSizeCore sp.core cr.toNat = sz.toNat := hsz_p
        rfast_line
        have har_p3' : (BitVec.setWidth 64 cr + (3 : BitVec 64)).toNat < sp.core.arena.length :=
          har_p3
        have har_p4' : (BitVec.setWidth 64 cr + (4 : BitVec 64)).toNat < sp.core.arena.length :=
          har_p4
        let la := sp.core.arena[(BitVec.setWidth 64 cr + (3 : BitVec 64)).toNat]'har_p3'
        let lb := sp.core.arena[(BitVec.setWidth 64 cr + (4 : BitVec 64)).toNat]'har_p4'
        exact hJbw la lb sp mp
          ⟨hbi_le, hlenp, hwmp, hmcp, hndp, hextp, hdmp, hsrchp, hwat_crp, hclp, hcvp, halp, hprbp,
            hflp, hrefsp, hrrp, hoomp, hmp⟩
          hng_p hsz_p
          (by rw [List.getElem?_eq_getElem hp3_bd]
              exact congrArg some (red_ar_getElem_eq (h1 := har_p3') (h2 := hp3_bd) h3_eq).symm)
          (by rw [List.getElem?_eq_getElem hp4_bd]
              exact congrArg some (red_ar_getElem_eq (h1 := har_p4') (h2 := hp4_bd) h4_eq).symm)
          (by dsimp only [la]; rw [red_ar_getElem_eq (h1 := har_p3') (h2 := hp3_bd) h3_eq]
              exact red_lit_lt_of_arena hlenp.core_ok har_p hcr_memp hng_p (j := 0)
                (by rw [hsz_p']; omega) hp3_bd)
          (by dsimp only [lb]; rw [red_ar_getElem_eq (h1 := har_p4') (h2 := hp4_bd) h4_eq]
              exact red_lit_lt_of_arena hlenp.core_ok har_p hcr_memp hng_p (j := 1)
                (by rw [hsz_p']; omega) hp4_bd)
  · intro Jrun hJrun
    have hvl0 : (BitVec.setWidth 64 l0).toNat < s2.core.vals.length := by
      have hlt := Nat.lt_of_lt_of_le hl0_lt (Nat.mul_le_mul_left 2 hlen2.core_ok.cur_vars_le)
      rw [hlen2.core_ok.vals_len]; bv_omega
    have hvl1 : (BitVec.setWidth 64 l1).toNat < s2.core.vals.length := by
      have hlt := Nat.lt_of_lt_of_le hl1_lt (Nat.mul_le_mul_left 2 hlen2.core_ok.cur_vars_le)
      rw [hlen2.core_ok.vals_len]; bv_omega
    obtain ⟨hoom2, hm2'⟩ := hm2
    rfast_line; c0_hsplit
    · rfast_line; exact hJrun () m2 rfl
    · rfast_line; c0_hsplit
      · rfast_line; exact hJrun () m2 rfl
      · rfast_line
        exact hJbw l0 l1 s2 m2
          ⟨hbi_le, hlen2, hwm2, hmc2, hnd2, hext2, hdm2, hsrch2, hwat_cr2, hcl2, hcv2, hal2, hprb2,
            hfl2, hrefs2, hrr2, hoom2, hm2'⟩
          hng2 hsz2_eq hl0_eq2 hl1_eq2 hl0_lt hl1_lt

end

end LeanQbe.T.Examples.Kissat.Proof.Vivify
