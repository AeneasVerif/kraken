/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_collect_impl
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_binary_watches_range
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_move_redundant_clauses_to_end
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_rewatch_clauses_range
public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.SweepClauseHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.FlushBinHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Phase Invariants & Bridges for `kissat_sparse_collect_impl`
(`Proofs.Collect.SparseCollectPhases`)

Pure small-footprint (`FullHdr`, `ArrVals`, `sparseCollectArrs`) phase invariants and transition
lemmas for `kissat_sparse_collect_impl`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Classical
open Std.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Watch

/-! ## 1. Header Bounds, Array Lengths, & Bitmask Helpers -/

public theorem denseHdrBounds_to_arenaOk {h : FullHdr} {ar : List (BitVec 32)}
    (hb : DenseHdrBounds h) (har : ar.length = h.arena_cap.toNat) :
    ArenaOk h ar := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  exact ⟨hb.arena_len_le, har, by have := hb.arena_cap_lt; omega⟩

public theorem denseHdrBounds_to_watchArenaBounds {h : FullHdr} (hb : DenseHdrBounds h) :
    WatchArenaBounds h :=
  ⟨denseHdrBounds_to_watch hb, hb.arena_cap_lt, hb.arena_len_le⟩

public theorem denseHdrBounds_with_wlen {h : FullHdr} (hb : DenseHdrBounds h)
    {wlen' wu' nb' : BitVec 64} (hw : WatchHdrBounds (collectFlushHdr h wlen' wu' nb')) :
    DenseHdrBounds (collectFlushHdr h wlen' wu' nb') :=
  { hb with
    max_vars_lt := hw.max_vars_lt
    wcap_lt := hw.wcap_lt
    cur_vars_le := hw.cur_vars_le
    wlen_le := hw.wlen_le }

public theorem denseHdrBounds_of_frame {h h' : FullHdr}
    (hb : DenseHdrBounds h) (hcfg : h.CfgEq h') (hcv : h'.cur_vars = h.cur_vars)
    (hal : h'.arena_len.toNat ≤ h'.arena_cap.toNat)
    (hwl : h'.wlen.toNat ≤ h'.wcap.toNat) (hte : h'.trail_end.toNat ≤ h'.cur_vars.toNat)
    (hprop : h'.propagated.toNat ≤ h'.trail_end.toNat) :
    DenseHdrBounds h' := by
  have hc_mv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hc_ac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hcfg
  have hc_wc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hcfg
  exact ⟨hc_mv ▸ hb.max_vars_lt, hc_ac ▸ hb.arena_cap_lt, hc_wc ▸ hb.wcap_lt,
    by rw [hcv, hc_mv]; exact hb.cur_vars_le, hal, hwl, hte, hprop⟩

public theorem arrLensOk_sparse_set_arena {h : FullHdr} {vs : ArrVals}
    {ar' : List (BitVec 32)} (hlen : ArrLensOk h sparseCollectArrs vs)
    (har' : ar'.length = h.arena_cap.toNat) :
    ArrLensOk h sparseCollectArrs (vs.set .arena ar') :=
  col_arrLensOk_set hlen (a := .arena) har'

public theorem arrLensOk_sparse_set_rsns {h : FullHdr} {vs : ArrVals}
    {rsns' : List (BitVec 32)} (hlen : ArrLensOk h sparseCollectArrs vs)
    (hr' : rsns'.length = h.max_vars.toNat) :
    ArrLensOk h sparseCollectArrs (vs.set .reason rsns') :=
  col_arrLensOk_set hlen (a := .reason) hr'

public theorem arrLensOk_sparse_set_ll {h : FullHdr} {vs : ArrVals}
    {ll' : List (BitVec 32)} (hlen : ArrLensOk h sparseCollectArrs vs)
    (hll' : ll'.length = 16) :
    ArrLensOk h sparseCollectArrs (vs.set .last_learned ll') :=
  col_arrLensOk_set hlen (a := .last_learned) hll'

public theorem arrLensOk_sparse_to_rewatch {h : FullHdr} {vs : ArrVals}
    (hlen : ArrLensOk h sparseCollectArrs vs) :
    ArrLensOk h collectRewatchArrs vs :=
  col_arrLensOk_mono collectRewatchArrs_sub_sparse hlen

/-! ## 4. `CompactRangeOk`, `WatchSliceLtOk`, & Pre-Sweep `PreIrredChain` -/

/-- Compacted arena range invariant at length `dst`: valid clauses on `[0 ..< dst)` and
no shrunk/garbage blocks on `[start ..< dst)`. -/
public structure CompactRangeOk (F_cur : List (List Nat)) (cv start dst : Nat)
    (ar : List (BitVec 32)) : Prop where
  arena : ArenaClausesInv F_cur cv dst ar
  no_shrk_garb : ∀ r ∈ arenaClauseRefs ar dst, start ≤ r →
    (arenaHdr ar r &&& 0x00800000#32) = 0#32 ∧ arenaClauseGarb ar r = false
  nodup : ArenaVarsNodup dst ar
  srch_ok : Arena.arenaLargeSrchOk (arenaClauseRefs ar dst) ar

public theorem compactRange_zero {F_cur : List (List Nat)} {cv : Nat}
    {ar : List (BitVec 32)} : CompactRangeOk F_cur cv 0 0 ar :=
  have hrefs : arenaClauseRefs ar 0 = [] := by simp [arenaClauseRefs, arenaScanRefs]
  ⟨arenaClausesInv_zero, fun _ hr _ => by simp [hrefs] at hr,
    fun _ hr => by simp [hrefs] at hr, fun _ hr => by simp [hrefs] at hr⟩

public theorem compactRange_of_prefix_agree {F_cur : List (List Nat)} {cv start dst : Nat}
    {ar ar' : List (BitVec 32)} (hcmp : CompactRangeOk F_cur cv start dst ar)
    (har : dst ≤ ar.length) (har' : dst ≤ ar'.length) (hpre : ∀ i < dst, ar'[i]? = ar[i]?) :
    CompactRangeOk F_cur cv start dst ar' ∧
    arenaClauseRefs ar' dst = arenaClauseRefs ar dst ∧
    ∀ r ∈ arenaClauseRefs ar dst,
      arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
      arenaClauseLits ar' r = arenaClauseLits ar r := by
  have hnxt : ∀ r ∈ arenaClauseRefs ar dst, arenaNextOff ar' dst r = arenaNextOff ar dst r :=
    fun r hr => by
      have hwf := hcmp.arena.refs_wf r hr
      exact arenaNextOff_congr_block (hpre r (by omega)) (hpre (r + 2) (by omega))
        fun k hk1 hk2 => hpre k (Nat.lt_of_lt_of_le hk2 hwf.2.2.2.1)
  have hrefs : arenaClauseRefs ar' dst = arenaClauseRefs ar dst := arenaClauseRefs_congr hnxt
  have ha' := arenaClausesInv_of_prefix_agree hcmp.arena har har' hpre
  have hcl : ∀ r ∈ arenaClauseRefs ar dst,
      arenaHdr ar' r = arenaHdr ar r ∧ arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
      arenaClauseLits ar' r = arenaClauseLits ar r := fun r hr => by
    have hwf := hcmp.arena.refs_wf r hr
    have h0 := hpre r (by omega)
    have h2 := hpre (r + 2) (by omega)
    have hsz : arenaClauseSize ar' r = arenaClauseSize ar r := by unfold arenaClauseSize; rw [h2]
    refine ⟨by unfold arenaHdr; rw [h0], by unfold arenaClauseGarb arenaHdr; rw [h0],
      arenaClauseLits_eq_of_hold (by unfold arenaClauseSize at hwf ⊢; omega)
        (by unfold arenaClauseSize at hwf hsz ⊢; rw [hsz]; omega) hsz
        fun j hj => hpre (r + 3 + j) (by omega)⟩
  refine ⟨⟨ha', fun r hr hrs => ?_, fun r hr hng => ?_, fun r hr hng => ?_⟩, hrefs,
    fun r hr => (hcl r hr).2⟩
  · rw [hrefs] at hr; rw [(hcl r hr).1, (hcl r hr).2.1]; exact hcmp.no_shrk_garb r hr hrs
  · rw [hrefs] at hr; rw [(hcl r hr).2.1] at hng; rw [(hcl r hr).2.2]; exact hcmp.nodup r hr hng
  · rw [hrefs] at hr
    have hwf := hcmp.arena.refs_wf r hr
    have hgb_eq : arenaClauseGarb ar' r = arenaClauseGarb ar r := (hcl r hr).2.1
    have hgb0 : arenaClauseGarb ar r = false := by
      rw [← hgb_eq]; unfold arenaClauseGarb arenaHdr; exact hng
    have hs := hcmp.srch_ok r hr (by simpa [arenaClauseGarb, arenaHdr] using hgb0)
    simpa [hpre r (by omega), hpre (r + 1) (by omega), hpre (r + 2) (by omega)] using hs

public theorem compactRange_refs_lt {F_cur : List (List Nat)} {cv start p alen : Nat}
    {ar : List (BitVec 32)} (hcmp : CompactRangeOk F_cur cv start p ar) (hle : p ≤ alen) :
    ∀ r ∈ arenaClauseRefs ar alen, r < p → r ∈ arenaClauseRefs ar p := by
  intro r hr hrlt
  have hp_pos : 0 < p := by omega
  have hnext := arenaNextOff_extend hcmp.arena hle (fun _ _ => rfl)
  have go : ∀ fuel pos, p - pos ≤ fuel → pos ≤ p →
      (pos = p ∨ (pos + 3 ≤ p ∧ pos ∈ arenaClauseRefs ar p)) →
      arenaScanRefs ar alen pos (fuel + (alen - p)) =
        arenaScanRefs ar p pos fuel ++ arenaScanRefs ar alen p (alen - p) := by
    intro fuel; induction fuel with
    | zero =>
      intro pos _ _ hpos; rcases hpos with rfl | ⟨_, _⟩
      · simp [arenaScanRefs]
      · omega
    | succ f ih =>
      intro pos hf hle_p hpos; rcases hpos with rfl | ⟨hp3_p, hmem⟩
      · have h0 : arenaScanRefs ar pos pos (f + 1) = [] := by
          unfold arenaScanRefs; simp [show ¬ (pos + 3 ≤ pos) by omega]
        rw [h0, List.nil_append]
        exact (arenaScanRefs_fuel_ge (ar := ar) (alen := alen) (pos := pos)
          (f1 := alen - pos) (f2 := f + 1 + (alen - pos)) (Nat.le_refl _) (by omega)).symm
      · have hp_al : pos + 3 ≤ alen := by omega
        have hloc := hnext pos hmem
        have hwf := hcmp.arena.refs_wf pos hmem
        have hL : arenaScanRefs ar alen pos (f + 1 + (alen - p)) =
            pos :: arenaScanRefs ar alen (arenaNextOff ar p pos) (f + (alen - p)) := by
          rw [show f + 1 + (alen - p) = (f + (alen - p)) + 1 by omega, arenaScanRefs.eq_2]
          simp only [hp_al, ↓reduceIte, hloc]
        have hR : arenaScanRefs ar p pos (f + 1) =
            pos :: arenaScanRefs ar p (arenaNextOff ar p pos) f := by
          rw [arenaScanRefs.eq_2]; simp only [hp3_p, ↓reduceIte]
        rw [hL, hR, List.cons_append]; congr 1
        have hgt := (arenaNextOff_bounds (ar := ar) hp3_p).1
        refine ih (arenaNextOff ar p pos) (by omega) hwf.2.2.2.1 ?_
        rcases arenaClauseRefs_next_mem hcmp.arena hmem with he | hm
        · exact Or.inl he
        · exact Or.inr ⟨(hcmp.arena.refs_wf _ hm).1, hm⟩
  have h0_mem : 0 ∈ arenaClauseRefs ar p := arenaClauseRefs_zero_mem hcmp.arena (by omega)
  have hp3 : 3 ≤ p := hcmp.arena.len_ok.elim (fun h0 => by omega) id
  have hsp := go p 0 (Nat.le_refl _) (Nat.zero_le _) (Or.inr ⟨by omega, h0_mem⟩)
  unfold arenaClauseRefs at hr ⊢
  rw [arenaScanRefs_fuel_ge (ar := ar) (alen := alen) (pos := 0) (f1 := alen)
    (f2 := p + (alen - p)) (Nat.le_refl _) (by omega), hsp, List.mem_append] at hr
  exact hr.elim id fun hr_tail => False.elim (by
    have := (arenaScanRefs_mem_bounds hr_tail).1; omega)

public theorem compactRange_append_block {F_cur : List (List Nat)} {cv start dst new_sz : Nat}
    {ar ar' : List (BitVec 32)} (hcmp : CompactRangeOk F_cur cv start dst ar) (hst_d : start ≤ dst)
    (hge3 : 3 ≤ new_sz) (hlen : dst ≤ ar.length) (hlen' : dst + 3 + new_sz ≤ ar'.length)
    (hhold : ∀ i < dst, ar'[i]? = ar[i]?)
    (hnoshrk : (ar'[dst]?.getD 0#32 &&& 0x00800000#32) = 0#32)
    (hnogarb : (ar'[dst]?.getD 0#32 &&& 0x00080000#32) = 0#32)
    (hsz : (ar'[dst + 2]?.getD 0#32).toNat = new_sz)
    (hlits_lt : ∀ j < new_sz, (ar'[dst + 3 + j]?.getD 0#32).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (((ar'.drop (dst + 3)).take new_sz).map BitVec.toNat)))
    (hnodup_new : ((((ar'.drop (dst + 3)).take new_sz).map BitVec.toNat).map (· / 2)).Nodup)
    (hsrch_new : 2 ≤ (ar'[dst + 1]?.getD 0#32).toNat ∧
      (ar'[dst + 1]?.getD 0#32).toNat < new_sz) :
    arenaClauseRefs ar' (dst + 3 + new_sz) = arenaClauseRefs ar dst ++ [dst] ∧
    CompactRangeOk F_cur cv start (dst + 3 + new_sz) ar' ∧
    (∀ r ∈ arenaClauseRefs ar dst,
      arenaClauseSize ar' r = arenaClauseSize ar r ∧
      arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
      arenaClauseLits ar' r = arenaClauseLits ar r) := by
  have hnxt_hold := arenaNextOff_extend hcmp.arena (alen2 := dst + 3 + new_sz) (by omega) hhold
  have hrefs := arenaClauseRefs_append hcmp.arena hge3 hhold hnoshrk hsz
  have hold_cl : ∀ r ∈ arenaClauseRefs ar dst,
      arenaClauseSize ar' r = arenaClauseSize ar r ∧
      arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
      arenaClauseLits ar' r = arenaClauseLits ar r := fun r hr => by
    have hwf := hcmp.arena.refs_wf r hr
    have hszr : arenaClauseSize ar' r = arenaClauseSize ar r := by
      unfold arenaClauseSize; rw [hhold (r + 2) (by omega)]
    refine ⟨hszr, by unfold arenaClauseGarb arenaHdr; rw [hhold r (by omega)],
      arenaClauseLits_eq_of_hold (by unfold arenaClauseSize at hwf ⊢; omega)
        (by unfold arenaClauseSize at hwf hszr ⊢; rw [hszr]; omega) hszr
        fun j hj => hhold (r + 3 + j) (by omega)⟩
  have hno_new : ∀ r ∈ arenaClauseRefs ar' (dst + 3 + new_sz), start ≤ r →
      (arenaHdr ar' r &&& 0x00800000#32) = 0#32 ∧ arenaClauseGarb ar' r = false := by
    intro r hr hrs; rw [hrefs, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · have h0 := hhold r (by have := (hcmp.arena.refs_wf r hr).1; omega)
      have ho := hcmp.no_shrk_garb r hr hrs
      exact ⟨by unfold arenaHdr; rw [h0]; exact ho.1,
        by unfold arenaClauseGarb arenaHdr; rw [h0]; exact ho.2⟩
    · exact ⟨hnoshrk, by unfold arenaClauseGarb arenaHdr; simp [hnogarb]⟩
  have hnew_lits_eq : arenaClauseLits ar' dst =
      ((ar'.drop (dst + 3)).take new_sz).map BitVec.toNat := by
    unfold arenaClauseLits; rw [show arenaClauseSize ar' dst = new_sz from hsz]
  have ha' : ArenaClausesInv F_cur cv (dst + 3 + new_sz) ar' := by
    refine ⟨Or.inr (by omega), ?_, ?_, ?_, ?_⟩
    · intro r hr; rw [hrefs, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | h_eq
      · have hwf := hcmp.arena.refs_wf r hr
        rw [hnxt_hold r hr, (hold_cl r hr).1]
        exact ⟨by omega, hwf.2.1, hwf.2.2.1, by omega,
          Or.inr (by rcases hwf.2.2.2.2 with he | h3 <;> omega)⟩
      · subst r
        have hnxt_d : arenaNextOff ar' (dst + 3 + new_sz) dst = dst + 3 + new_sz := by
          unfold arenaNextOff
          simp [show ¬ (dst + 3 > dst + 3 + new_sz) by omega, hsz, hnoshrk]
        rw [hnxt_d, show arenaClauseSize ar' dst = new_sz from hsz]
        exact ⟨by omega, hge3, by omega, by omega, Or.inl rfl⟩
    · intro r hr hsh; rw [hrefs, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · have hwf := hcmp.arena.refs_wf r hr
        have hsh0 : (arenaHdr ar r &&& 0x00800000#32) ≠ 0#32 := by
          unfold arenaHdr at hsh ⊢; rwa [← hhold r (by omega)]
        obtain ⟨t, ht1, ht2, hst⟩ := hcmp.arena.shrk_term r hr hsh0
        exact ⟨t, by rw [(hold_cl r hr).1]; exact ht1, by omega, by rwa [hhold t ht2]⟩
      · exact absurd hnoshrk hsh
    · intro r hr hng l hl; rw [hrefs, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | h_eq
      · rw [(hold_cl r hr).2.1] at hng; rw [(hold_cl r hr).2.2] at hl
        exact hcmp.arena.lits_lt r hr hng l hl
      · subst r; rw [hnew_lits_eq] at hl
        have hbd : dst + 3 + arenaClauseSize ar' dst ≤ ar'.length := by
          rw [show arenaClauseSize ar' dst = new_sz from hsz]; exact hlen'
        rw [← hnew_lits_eq, arenaClauseLits_mem_iff hbd] at hl
        obtain ⟨j, hj, rfl⟩ := hl
        rw [show arenaClauseSize ar' dst = new_sz from hsz] at hj; exact hlits_lt j hj
    · intro r hr hng; rw [hrefs, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | h_eq
      · rw [(hold_cl r hr).2.1] at hng; rw [(hold_cl r hr).2.2]; exact hcmp.arena.entails r hr hng
      · subst r; rw [hnew_lits_eq]; exact hent
  refine ⟨hrefs, ⟨ha', hno_new, fun r hr hng => ?_, fun r hr hng => ?_⟩, hold_cl⟩
  · rw [hrefs, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · rw [(hold_cl r hr).2.1] at hng; rw [(hold_cl r hr).2.2]; exact hcmp.nodup r hr hng
    · rw [hnew_lits_eq]; exact hnodup_new
  · rw [hrefs, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · have hwf := hcmp.arena.refs_wf r hr
      have hng0 : ((ar[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
        change arenaClauseGarb ar r = false
        rw [← (hold_cl r hr).2.1]; exact hng
      have hs := hcmp.srch_ok r hr hng0
      simpa [hhold r (by omega), hhold (r + 1) (by omega), hhold (r + 2) (by omega)] using hs
    · exact ⟨hsrch_new.1, by simpa [hsz] using hsrch_new.2⟩

public theorem compactRange_set_hdr_at_ref {F_cur : List (List Nat)} {cv start cp dst : Nat}
    {ar : List (BitVec 32)} {newHdr : BitVec 32} (hcmp : CompactRangeOk F_cur cv start dst ar)
    (hst_cp : start ≤ cp) (hdst_le : dst ≤ ar.length) (hcp_mem : cp ∈ arenaClauseRefs ar dst)
    (hsh : (newHdr &&& 0x00800000#32) = 0#32)
    (hgb : (newHdr &&& 0x00080000#32) = 0#32) :
    let ar' := ar.set cp newHdr
    CompactRangeOk F_cur cv start dst ar' ∧
    arenaClauseRefs ar' dst = arenaClauseRefs ar dst ∧
    (∀ r ∈ arenaClauseRefs ar dst,
      arenaClauseSize ar' r = arenaClauseSize ar r ∧
      arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
      arenaClauseLits ar' r = arenaClauseLits ar r) := by
  intro ar'
  have hwf_cp := hcmp.arena.refs_wf cp hcp_mem
  have hcp_lt : cp < ar.length := by omega
  have hsh0_cp : (ar[cp]?.getD 0#32 &&& 0x00800000#32) = 0#32 :=
    (hcmp.no_shrk_garb cp hcp_mem hst_cp).1
  have hnxt : ∀ r ∈ arenaClauseRefs ar dst, arenaNextOff ar' dst r = arenaNextOff ar dst r :=
    fun r hr => by
      by_cases hrc : r = cp
      · subst r
        have h0 : (ar'[cp]?.getD 0#32 &&& 0x00800000#32) = 0#32 := by
          simp [ar', List.getElem?_set_self hcp_lt, hsh]
        have h2 : ar'[cp + 2]? = ar[cp + 2]? := List.getElem?_set_ne (by omega)
        unfold arenaNextOff
        simp [show ¬ (cp + 3 > dst) by omega, h2,
          show ¬ (cp + 3 + (ar[cp + 2]?.getD 0#32).toNat > dst) by
            unfold arenaClauseSize at hwf_cp; omega, h0, hsh0_cp]
      · have hwf := hcmp.arena.refs_wf r hr
        rcases Nat.lt_or_gt_of_ne hrc with hlt | hgt
        · have := arenaScanRefs_disjoint hr hcp_mem hlt
          exact arenaNextOff_congr_block (List.getElem?_set_ne (by omega))
            (List.getElem?_set_ne (by omega)) (fun i _ hi2 => List.getElem?_set_ne (by omega))
        · have := arenaScanRefs_disjoint hcp_mem hr hgt
          have hnx_cp : arenaNextOff ar dst cp = cp + 3 + (ar[cp + 2]?.getD 0#32).toNat := by
            unfold arenaNextOff
            simp [show ¬ (cp + 3 > dst) by omega,
              show ¬ (cp + 3 + (ar[cp + 2]?.getD 0#32).toNat > dst) by
                unfold arenaClauseSize at hwf_cp; omega, hsh0_cp]
          rw [hnx_cp] at this
          exact arenaNextOff_congr_block (List.getElem?_set_ne (by omega))
            (List.getElem?_set_ne (by omega)) (fun i _ hi2 => List.getElem?_set_ne (by omega))
  have hrefs : arenaClauseRefs ar' dst = arenaClauseRefs ar dst := arenaClauseRefs_congr hnxt
  have hcl : ∀ r ∈ arenaClauseRefs ar dst,
      arenaClauseSize ar' r = arenaClauseSize ar r ∧
      arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
      arenaClauseLits ar' r = arenaClauseLits ar r := fun r hr => by
    have hwf := hcmp.arena.refs_wf r hr
    have hdisj_off : ∀ off, (off = r + 2 ∨ ∃ j < arenaClauseSize ar r, off = r + 3 + j) →
        off ≠ cp := by
      intro off hoff heq
      by_cases hrc : r = cp
      · subst r; rcases hoff with rfl | ⟨j, _, rfl⟩ <;> omega
      · rcases Nat.lt_or_gt_of_ne hrc with hlt | hgt
        · have := arenaScanRefs_disjoint hr hcp_mem hlt
          unfold arenaClauseSize at hwf hoff; rcases hoff with rfl | ⟨j, _, rfl⟩ <;> omega
        · have := arenaScanRefs_disjoint hcp_mem hr hgt
          have h3_cp := (arenaNextOff_bounds (ar := ar) (alen := dst) (cref := cp) hwf_cp.1).1
          rcases hoff with rfl | ⟨j, _, rfl⟩ <;> omega
    have hsz : arenaClauseSize ar' r = arenaClauseSize ar r := by
      unfold arenaClauseSize; rw [List.getElem?_set_ne (Ne.symm (hdisj_off (r + 2) (Or.inl rfl)))]
    have hlits : arenaClauseLits ar' r = arenaClauseLits ar r :=
      arenaClauseLits_eq_of_hold (by unfold arenaClauseSize at hwf ⊢; omega)
        (by unfold arenaClauseSize at hwf hsz ⊢; simp [ar', hsz]; omega) hsz
        fun j hj => List.getElem?_set_ne (Ne.symm (hdisj_off (r + 3 + j) (Or.inr ⟨j, hj, rfl⟩)))
    by_cases hrc : r = cp
    · subst r
      have hgb0 := (hcmp.no_shrk_garb cp hcp_mem hst_cp).2
      have hgb0' : (ar[cp]?.getD 0#32 &&& 0x00080000#32) = 0#32 := by
        unfold arenaClauseGarb arenaHdr at hgb0; simpa [bne_iff_ne] using hgb0
      exact ⟨hsz, by unfold arenaClauseGarb arenaHdr; simp [ar', List.getElem?_set_self hcp_lt,
        hgb, hgb0'], hlits⟩
    · have h0 : arenaHdr ar' r = arenaHdr ar r := by
        unfold arenaHdr; rw [List.getElem?_set_ne (Ne.symm hrc)]
      exact ⟨hsz, by unfold arenaClauseGarb; rw [h0], hlits⟩
  refine ⟨⟨⟨hcmp.arena.len_ok, ?_, ?_, ?_, ?_⟩, ?_, ?_, fun r hr hng => ?_⟩, hrefs, hcl⟩
  · intro r hr; rw [hrefs] at hr; have hwf := hcmp.arena.refs_wf r hr
    rw [hnxt r hr, (hcl r hr).1]; exact hwf
  · intro r hr hsh'; rw [hrefs] at hr
    by_cases hrc : r = cp
    · subst r; unfold arenaHdr at hsh'
      rw [List.getElem?_set_self hcp_lt, Option.getD_some] at hsh'; exact absurd hsh hsh'
    · have h0 : arenaHdr ar r = arenaHdr ar' r := by
        unfold arenaHdr; rw [List.getElem?_set_ne (Ne.symm hrc)]
      obtain ⟨t, ht1, ht2, hst⟩ := hcmp.arena.shrk_term r hr (h0 ▸ hsh')
      have hne_t : cp ≠ t := fun heq => by
        subst heq; rw [hst] at hsh0_cp; simp at hsh0_cp
      exact ⟨t, by rw [(hcl r hr).1]; exact ht1, ht2, by rwa [List.getElem?_set_ne hne_t]⟩
  · intro r hr hng l hl; rw [hrefs] at hr
    rw [(hcl r hr).2.1] at hng; rw [(hcl r hr).2.2] at hl
    exact hcmp.arena.lits_lt r hr hng l hl
  · intro r hr hng; rw [hrefs] at hr
    rw [(hcl r hr).2.1] at hng; rw [(hcl r hr).2.2]; exact hcmp.arena.entails r hr hng
  · intro r hr hrs; rw [hrefs] at hr
    by_cases hrc : r = cp
    · subst r; exact ⟨by unfold arenaHdr; simp [ar', List.getElem?_set_self hcp_lt, hsh],
        by unfold arenaClauseGarb arenaHdr; simp [ar', List.getElem?_set_self hcp_lt, hgb]⟩
    · have h0 : arenaHdr ar' r = arenaHdr ar r := by
        unfold arenaHdr; rw [List.getElem?_set_ne (Ne.symm hrc)]
      have ho := hcmp.no_shrk_garb r hr hrs
      exact ⟨by rw [h0]; exact ho.1, by unfold arenaClauseGarb; rw [h0]; exact ho.2⟩
  · intro r hr hng; rw [hrefs] at hr; rw [(hcl r hr).2.1] at hng; rw [(hcl r hr).2.2]
    exact hcmp.nodup r hr hng
  · rw [hrefs] at hr
    have hwf := hcmp.arena.refs_wf r hr
    have hng0 : ((ar[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
      change arenaClauseGarb ar r = false
      rw [← (hcl r hr).2.1]; exact hng
    have hs := hcmp.srch_ok r hr hng0
    have h1 : ar'[r + 1]? = ar[r + 1]? := List.getElem?_set_ne (by
      intro heq
      by_cases hrc : r = cp
      · omega
      · rcases Nat.lt_or_gt_of_ne hrc with hlt | hgt
        · have := arenaScanRefs_disjoint hr hcp_mem hlt; omega
        · have := arenaScanRefs_disjoint hcp_mem hr hgt
          have h3_cp := (arenaNextOff_bounds (ar := ar) (alen := dst) (cref := cp) hwf_cp.1).1
          omega)
    have h2 : (ar'[r + 2]?.getD 0#32).toNat = (ar[r + 2]?.getD 0#32).toNat := by
      simpa [arenaClauseSize] using (hcl r hr).1
    simpa [h1, h2] using hs
public theorem compactRange_extend_move_chain {F_cur : List (List Nat)}
    {cv start fr dst rw : Nat} {arE arM : List (BitVec 32)}
    (hcmpE : CompactRangeOk F_cur cv start dst arE)
    (hcmpM_fr : CompactRangeOk F_cur cv start fr arM)
    (hst_fr : start ≤ fr) (harE_len : dst ≤ arE.length) (harM_len : dst ≤ arM.length)
    (hmv : MoveRangeChain arM fr dst rw)
    (hmap : ∀ r, RefInChain arM fr dst r →
      ∃ src ∈ arenaClauseRefs arE dst, arenaClauseGarb arE src = false ∧
        (arM[r + 1]? = some 2#32 ∨ arM[r + 1]? = arE[src + 1]?) ∧
        (arM[r + 2]?.getD 0#32).toNat = (arE[src + 2]?.getD 0#32).toNat ∧
        ∀ j < (arE[src + 2]?.getD 0#32).toNat, arM[r + 3 + j]? = arE[src + 3 + j]?) :
    CompactRangeOk F_cur cv start dst arM ∧
    (∀ r, RefInChain arM fr dst r →
      r ∈ arenaClauseRefs arM dst ∧ arenaClauseGarb arM r = false ∧
      ∃ src ∈ arenaClauseRefs arE dst, arenaClauseLits arM r = arenaClauseLits arE src) := by
  induction hmv with
  | empty =>
    exact ⟨hcmpM_fr, fun _ hr => by exfalso; have := refInChain_bounds hr; omega⟩
  | @step p hi rw h3 hfl hsz hfit htl ih =>
    have hfl_bits := bv32_mask_00880000_props _ hfl
    obtain ⟨src, hsrc_mem, hsrc_ng, hsrch_p1, hsz_src, hlits_src⟩ :=
      hmap p (.head h3 hfl hsz hfit)
    have hbdE := hcmpE.arena.refs_wf src hsrc_mem
    have hlits_eq : arenaClauseLits arM p = arenaClauseLits arE src := by
      unfold arenaClauseLits
      rw [show arenaClauseSize arM p = (arM[p + 2]?.getD 0#32).toNat from rfl,
        show arenaClauseSize arE src = (arE[src + 2]?.getD 0#32).toNat from rfl, hsz_src]
      congr 1; apply List.ext_getElem
      · simp only [List.length_take, List.length_drop]
        rw [Nat.min_eq_left (by omega),
          Nat.min_eq_left (by unfold arenaClauseSize at hbdE; omega)]
      · intro j hj1 _; have hj : j < (arE[src + 2]?.getD 0#32).toNat := by
          simp only [List.length_take, List.length_drop] at hj1
          exact Nat.lt_of_lt_of_le hj1 (Nat.min_le_left _ _)
        simp only [List.getElem_take, List.getElem_drop]
        have h1 := hlits_src j hj
        rw [List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by unfold arenaClauseSize at hbdE; omega)] at h1
        exact Option.some.inj h1
    have hdrop_eq : ((arM.drop (p + 3)).take (arM[p + 2]?.getD 0#32).toNat).map BitVec.toNat =
        arenaClauseLits arE src := by rw [← hlits_eq]; rfl
    have hsrch_new : 2 ≤ (arM[p + 1]?.getD 0#32).toNat ∧
        (arM[p + 1]?.getD 0#32).toNat < (arM[p + 2]?.getD 0#32).toNat := by
      rcases hsrch_p1 with h2 | heq
      · simp only [h2, Option.getD_some]
        rw [show (2#32 : BitVec 32).toNat = 2 from rfl]; exact ⟨Nat.le_refl 2, by omega⟩
      · have hsE := hcmpE.srch_ok src hsrc_mem
          (by simpa [arenaClauseGarb, arenaHdr] using hsrc_ng)
        rw [heq]; exact ⟨hsE.1, by simpa [hsz_src] using hsE.2⟩
    have hcmpM_nxt := compactRange_append_block hcmpM_fr hst_fr hsz (by omega) (by omega)
      (fun _ _ => rfl) hfl_bits.1 hfl_bits.2 rfl
      (fun j hj => by
        rw [hlits_src j (by omega)]
        apply hcmpE.arena.lits_lt src hsrc_mem hsrc_ng
        unfold arenaClauseLits
        have hleE : src + 3 + (arE[src + 2]?.getD 0#32).toNat ≤ arE.length := by
          unfold arenaClauseSize at hbdE; omega
        have hltE : src + 3 + j < arE.length := by omega
        rw [List.mem_map]
        refine ⟨arE[src + 3 + j]'hltE, ?_, by rw [List.getElem?_eq_getElem hltE, Option.getD_some]⟩
        unfold arenaClauseSize
        rw [List.mem_take_iff_getElem]
        exact ⟨j, by simp only [List.length_drop]; omega, by simp⟩)
      (by rw [hdrop_eq]; exact hcmpE.arena.entails src hsrc_mem hsrc_ng)
      (by rw [hdrop_eq]; exact hcmpE.nodup src hsrc_mem hsrc_ng) hsrch_new
    obtain ⟨hcmp_hi, hch_hi⟩ := ih hcmpE hcmpM_nxt.2.1 (by omega) harE_len harM_len
      (fun r hr => hmap r (.tail h3 hfl hsz hfit hr))
    refine ⟨hcmp_hi, fun r hr => ?_⟩
    cases hr with
    | head =>
      have hp_mem : p ∈ arenaClauseRefs arM hi :=
        (arenaClauseRefs_mono_prefix hfit hcmpM_nxt.2.1.arena p
          (by rw [hcmpM_nxt.1, List.mem_append, List.mem_singleton]; exact Or.inr rfl)).1
      exact ⟨hp_mem, by unfold arenaClauseGarb arenaHdr; simp [hfl_bits.2],
        src, hsrc_mem, hlits_eq⟩
    | tail _ _ _ _ hr' => exact hch_hi r hr'

public theorem watchSliceLtOk_of_wlp_lt {keep dst : Nat} {F_cur : List (List Nat)}
    {cv al : Nat} {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : WatchSliceLtOk dst F_cur cv al ar wstk lit p rem)
    (hwlp : ∀ pr ∈ Arena.arenaWatchLargePairs wstk p rem, pr.2.toNat < keep) :
    WatchSliceLtOk keep F_cur cv al ar wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | @bin p rem w0 hp hf hne hlt hent _ ih =>
    rw [fb_wlp_step] at hwlp
    simp only [hp, Option.getD_some, ite_eq_right hf] at hwlp
    exact .bin hp hf hne hlt hent (ih hwlp)
  | @large p rem w0 cref hp hp1 hnb hlt8 _ href _ ih =>
    rw [show rem + 2 = (rem + 1) + 1 by omega, fb_wlp_step] at hwlp
    simp only [hp, hp1, Option.getD_some, hnb, ↓reduceIte] at hwlp
    exact .large hp hp1 hnb hlt8 (hwlp _ (List.mem_cons_self ..)) href
      (ih fun pr hpr => hwlp pr (List.mem_cons_of_mem _ hpr))

public theorem watchSliceLtOk_mono_keep {k1 k2 : Nat} {F_cur : List (List Nat)}
    {cv al : Nat} {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (hk : k1 ≤ k2) (h : WatchSliceLtOk k1 F_cur cv al ar wstk lit p rem) :
    WatchSliceLtOk k2 F_cur cv al ar wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin hp hf hne hlt hent _ ih => exact .bin hp hf hne hlt hent ih
  | large hp hp1 hnb hlt8 hlt1 href _ ih =>
    exact .large hp hp1 hnb hlt8 (Nat.lt_of_lt_of_le hlt1 hk) href ih

/-- Valid irredundant prefix chain `[lo, hi)` inside `ar[0 ..< alen)` tracking total
garbage words `gw` (`0x00400000 = PH_RED`, `0x00080000 = PH_GARB`). -/
public inductive PreIrredChain (ar : List (BitVec 32)) (alen : Nat) :
    Nat → Nat → Nat → Prop where
  | empty {p} : PreIrredChain ar alen p p 0
  | step {p hi gw} :
      p + 3 ≤ hi → (ar[p]?.getD 0#32 &&& 0x00400000#32) = 0#32 →
      3 ≤ (ar[p + 2]?.getD 0#32).toNat →
      p < arenaNextOff ar alen p → arenaNextOff ar alen p ≤ hi →
      PreIrredChain ar alen (arenaNextOff ar alen p) hi gw →
      PreIrredChain ar alen p hi
        ((if (ar[p]?.getD 0#32 &&& 0x00080000#32) ≠ 0#32 then
          3 + (ar[p + 2]?.getD 0#32).toNat else 0) + gw)

public theorem PreIrredChain.le {ar : List (BitVec 32)} {alen lo hi gw : Nat}
    (h : PreIrredChain ar alen lo hi gw) : lo ≤ hi := by
  induction h with
  | empty => exact Nat.le_refl _
  | step _ _ _ _ _ _ ih => omega

public theorem PreIrredChain.three_le {ar : List (BitVec 32)} {alen lo hi gw : Nat}
    (h : PreIrredChain ar alen lo hi gw) (hlt : lo < hi) : lo + 3 ≤ hi := by
  cases h with | empty => omega | step h3 => exact h3

private theorem pre_arenaSkipShrk_ge (ar : List (BitVec 32)) (alen p fuel : Nat)
    (hp : p ≤ alen) : p ≤ arenaSkipShrk ar alen p fuel := by
  induction fuel generalizing p with
  | zero => simp [arenaSkipShrk, Nat.min_eq_left hp]
  | succ f ih =>
    unfold arenaSkipShrk; split
    · rename_i hlt; split
      · exact Nat.le_trans (Nat.le_succ p) (ih (p + 1) (by omega))
      · omega
    · exact hp

private theorem pre_arenaSkipShrk_lt_witness (ar : List (BitVec 32)) (alen p fuel : Nat)
    (hp : p ≤ alen) (hf : alen - p ≤ fuel) (hlt : arenaSkipShrk ar alen p fuel < alen) :
    ∃ t, p ≤ t ∧ t + 1 = arenaSkipShrk ar alen p fuel ∧
      ar[t]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
  induction fuel generalizing p with
  | zero =>
    have hpe : p = alen := by omega
    subst hpe; simp [arenaSkipShrk] at hlt
  | succ f ih =>
    unfold arenaSkipShrk at hlt ⊢
    by_cases hp_lt : p < alen
    · rw [ite_eq_left hp_lt] at hlt ⊢
      by_cases hne : ar[p]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32
      · rw [ite_eq_left hne] at hlt ⊢
        obtain ⟨t, ht1, ht2, hst⟩ := ih (p + 1) (by omega) (by omega) hlt
        exact ⟨t, by omega, ht2, hst⟩
      · rw [ite_eq_right hne]
        exact ⟨p, Nat.le_refl _, rfl, Classical.byContradiction fun h => hne h⟩
    · rw [ite_eq_right hp_lt] at hlt; omega

private theorem pre_arenaSkipShrk_prefix_eq (ar : List (BitVec 32)) (alen1 alen2 p fuel1 fuel2 :
    Nat)
    (hle : alen1 ≤ alen2) (hres : arenaSkipShrk ar alen2 p fuel2 ≤ alen1)
    (hf1 : alen1 - p ≤ fuel1) (hf2 : alen2 - p ≤ fuel2)
    (hp : p ≤ alen1) (h2 : arenaSkipShrk ar alen2 p fuel2 < alen2) :
    arenaSkipShrk ar alen1 p fuel1 = arenaSkipShrk ar alen2 p fuel2 := by
  induction fuel2 generalizing p fuel1 with
  | zero =>
    have hpe : p = alen2 := by omega
    subst hpe; simp [arenaSkipShrk] at h2
  | succ f2 ih =>
    have hp2 : p < alen2 := Classical.byContradiction fun hge => by
      unfold arenaSkipShrk at h2; rw [ite_eq_right hge] at h2; omega
    cases fuel1 with
    | zero =>
      have hp1 : p = alen1 := by omega
      subst hp1
      unfold arenaSkipShrk at hres
      rw [ite_eq_left hp2] at hres
      by_cases hne : ar[p]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32
      · rw [ite_eq_left hne] at hres
        have hg := pre_arenaSkipShrk_ge ar alen2 (p + 1) f2 (by omega)
        omega
      · rw [ite_eq_right hne] at hres; omega
    | succ f1 =>
      by_cases hp1 : p < alen1
      · unfold arenaSkipShrk at h2 hres ⊢
        rw [ite_eq_left hp1]
        rw [ite_eq_left hp2] at h2 hres ⊢
        by_cases hne : ar[p]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32
        · rw [ite_eq_left hne]; rw [ite_eq_left hne] at h2 hres ⊢
          exact ih (p + 1) f1 hres (by omega) (by omega) (by omega) h2
        · rw [ite_eq_right hne]; rw [ite_eq_right hne] at ⊢
      · have hp_eq : p = alen1 := by omega
        subst hp_eq
        unfold arenaSkipShrk at hres
        rw [ite_eq_left hp2] at hres
        by_cases hne : ar[p]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32
        · rw [ite_eq_left hne] at hres
          have hg := pre_arenaSkipShrk_ge ar alen2 (p + 1) f2 (by omega)
          omega
        · rw [ite_eq_right hne] at hres; omega

public theorem pre_arenaNextOff_lt_props {ar : List (BitVec 32)} {p hi alen : Nat}
    (hp3 : p + 3 ≤ hi) (hle : hi ≤ alen) (hlt : arenaNextOff ar alen p < alen) :
    p + 3 + (ar[p + 2]?.getD 0#32).toNat ≤ arenaNextOff ar alen p ∧
    ((ar[p]?.getD 0#32 &&& 0x00800000#32) ≠ 0#32 →
      ∃ t, p + 3 + (ar[p + 2]?.getD 0#32).toNat ≤ t ∧
        t + 1 = arenaNextOff ar alen p ∧ ar[t]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) ∧
    (arenaNextOff ar alen p ≤ hi → arenaNextOff ar hi p = arenaNextOff ar alen p) := by
  have hp3a : ¬ (p + 3 > alen) := by omega
  unfold arenaNextOff at hlt ⊢
  rw [ite_eq_right hp3a] at hlt ⊢
  by_cases hgt : p + 3 + (ar[p + 2]?.getD 0#32).toNat > alen
  · rw [ite_eq_left hgt] at hlt; omega
  · rw [ite_eq_right hgt] at hlt ⊢
    by_cases hsh : (ar[p]?.getD 0#32 &&& 0x00800000#32) ≠ 0#32
    · rw [ite_eq_left hsh] at hlt ⊢
      have hge := pre_arenaSkipShrk_ge ar alen (p + 3 + (ar[p + 2]?.getD 0#32).toNat)
        (alen - (p + 3 + (ar[p + 2]?.getD 0#32).toNat)) (by omega)
      refine ⟨hge, fun _ => pre_arenaSkipShrk_lt_witness _ _ _ _ (by omega) (Nat.le_refl _) hlt,
        fun hres => ?_⟩
      have hfit : ¬ (p + 3 + (ar[p + 2]?.getD 0#32).toNat > hi) := by omega
      rw [ite_eq_right (show ¬ (p + 3 > hi) by omega), ite_eq_right hfit, ite_eq_left hsh]
      exact pre_arenaSkipShrk_prefix_eq ar hi alen (p + 3 + (ar[p + 2]?.getD 0#32).toNat)
        (hi - (p + 3 + (ar[p + 2]?.getD 0#32).toNat))
        (alen - (p + 3 + (ar[p + 2]?.getD 0#32).toNat)) hle hres (Nat.le_refl _) (Nat.le_refl _)
        (by omega) hlt
    · rw [ite_eq_right hsh] at hlt ⊢
      refine ⟨Nat.le_refl _, fun hc => absurd hc hsh, fun hres => ?_⟩
      have hfit : ¬ (p + 3 + (ar[p + 2]?.getD 0#32).toNat > hi) := by omega
      rw [ite_eq_right (show ¬ (p + 3 > hi) by omega), ite_eq_right hfit, ite_eq_right hsh]

public theorem PreIrredChain.gw_le {ar : List (BitVec 32)} {alen lo hi gw : Nat}
    (h : PreIrredChain ar alen lo hi gw) (hhi : hi < alen) : gw ≤ hi - lo := by
  induction h with
  | empty => exact Nat.zero_le _
  | @step p hi gw hp3 hfl hsz hp_np hnp_hi htl ih =>
    have hprops := pre_arenaNextOff_lt_props (ar := ar) hp3 (Nat.le_of_lt hhi) (by omega)
    have hih := ih hhi
    split <;> omega

public theorem PreIrredChain.snoc_gw {ar : List (BitVec 32)} {alen lo p np gw gw' : Nat}
    (h : PreIrredChain ar alen lo p gw) (hp3 : p + 3 ≤ np)
    (hfl : (ar[p]?.getD 0#32 &&& 0x00400000#32) = 0#32)
    (hsz : 3 ≤ (ar[p + 2]?.getD 0#32).toNat)
    (hp_np : p < np) (hnp_eq : arenaNextOff ar alen p = np)
    (hgw : gw + (if (ar[p]?.getD 0#32 &&& 0x00080000#32) ≠ 0#32 then
      3 + (ar[p + 2]?.getD 0#32).toNat else 0) = gw') :
    PreIrredChain ar alen lo np gw' := by
  subst hgw
  induction h with
  | empty =>
    rw [Nat.zero_add]
    exact .step hp3 hfl hsz (by rwa [hnp_eq]) (by rw [hnp_eq]; exact Nat.le_refl _)
      (by rw [hnp_eq]; exact .empty)
  | @step a hi gwa ha3 hafl hasz ha_np hafit _ ih =>
    have hhi : hi ≤ np := by omega
    rw [Nat.add_assoc]
    exact .step (Nat.le_trans ha3 hhi) hafl hasz ha_np (Nat.le_trans hafit hhi)
      (ih hp3 hfl hsz hp_np hnp_eq)

public theorem preIrredChain_mem_next {F_cur : List (List Nat)} {cv alen p fp gw : Nat}
    {ar : List (BitVec 32)} (ha : ArenaClausesInv F_cur cv alen ar)
    (hc : PreIrredChain ar alen p fp gw) (hfp : fp < alen) (hp : p ∈ arenaClauseRefs ar alen) :
    fp ∈ arenaClauseRefs ar alen ∧
    (∀ fuel, fp - p ≤ fuel → ∀ r ∈ arenaScanRefs ar fp p fuel,
      r ∈ arenaClauseRefs ar alen ∧ r < fp ∧
      (ar[r]?.getD 0#32 &&& 0x00400000#32) = 0#32 ∧
      3 ≤ (ar[r + 2]?.getD 0#32).toNat ∧
      arenaNextOff ar alen r = arenaNextOff ar fp r ∧
      r < arenaNextOff ar alen r ∧ arenaNextOff ar alen r ≤ fp) ∧
    (∀ r ∈ arenaClauseRefs ar alen, p ≤ r → r < fp → r ∈ arenaScanRefs ar fp p (fp - p)) := by
  induction hc with
  | @empty p =>
    refine ⟨hp, fun fuel _ r hr => ?_, fun _ _ _ _ => by omega⟩
    cases fuel with
    | zero => simp [arenaScanRefs] at hr
    | succ f => unfold arenaScanRefs at hr; simp [show ¬ (p + 3 ≤ p) by omega] at hr
  | @step p fp gw hp3 hfl hsz hp_np hnp_hi htl ih =>
    let nxt := arenaNextOff ar alen p
    have hprops := pre_arenaNextOff_lt_props (ar := ar) hp3 (Nat.le_of_lt hfp) (by omega)
    have hnxt_fp : arenaNextOff ar fp p = nxt := hprops.2.2 hnp_hi
    have hnxt_mem : nxt ∈ arenaClauseRefs ar alen := by
      have hor := arenaClauseRefs_next_mem ha hp
      exact hor.resolve_left (by have := htl.le; omega)
    obtain ⟨hfp_mem, ih_fwd, ih_bwd⟩ := ih hfp hnxt_mem
    refine ⟨hfp_mem, fun fuel hf r hr => ?_, fun r hr hpr hrlt => ?_⟩
    · cases fuel with
      | zero => omega
      | succ f =>
        unfold arenaScanRefs at hr
        simp only [hp3, ↓reduceIte, hnxt_fp, List.mem_cons] at hr
        rcases hr with rfl | hrest
        · exact ⟨hp, by omega, hfl, hsz, hnxt_fp.symm, hp_np, hnp_hi⟩
        · exact ih_fwd f (by omega) r hrest
    · rcases Nat.eq_or_lt_of_le hpr with rfl | hlt
      · have hsub : fp - p = (fp - p - 1) + 1 := by omega
        rw [hsub]; unfold arenaScanRefs; simp [hp3]
      · have hdisj := arenaScanRefs_disjoint hp hr hlt
        have hsub : fp - p = (fp - p - 1) + 1 := by omega
        rw [hsub]; unfold arenaScanRefs
        simp only [hp3, ↓reduceIte, hnxt_fp, List.mem_cons]
        right
        rw [← arenaScanRefs_fuel_ge (ar := ar) (alen := fp) (pos := nxt)
          (f1 := fp - nxt) (f2 := fp - p - 1) (Nat.le_refl _) (by omega)]
        exact ih_bwd r hr hdisj hrlt

public theorem preIrredChain_mem_refs {ar : List (BitVec 32)} {alen fp : Nat}
    (hfp : fp < alen) :
    ∀ {p mid gw1 gw2 : Nat}, PreIrredChain ar alen p mid gw1 →
      PreIrredChain ar alen mid fp gw2 → mid < fp →
      ∀ f, fp - p ≤ f → mid ∈ arenaScanRefs ar fp p f
  | p, _, _, _, .empty, hc2, hlt, f, hf => by
    cases hc2 with
    | empty => omega
    | @step _ _ _ hp3 _ _ _ _ _ =>
      have hf1 : f = (f - 1) + 1 := by omega
      rw [hf1, arenaScanRefs.eq_2]; simp [hp3]
  | p, mid, _, _, .step hp3 hfl hsz hp_np hnp_hi htl, hc2, hlt, f, hf => by
    have hf1 : f = (f - 1) + 1 := by omega
    have hmf := hc2.le
    have htl_le := htl.le
    have hprops := pre_arenaNextOff_lt_props (ar := ar) (p := p) (hi := fp) (alen := alen)
      (by omega) (Nat.le_of_lt hfp) (by omega)
    have hnx := hprops.2.2 (by omega)
    rw [hf1, arenaScanRefs.eq_2, ite_eq_left (by omega : p + 3 ≤ fp), List.mem_cons]
    right; rw [hnx]
    exact preIrredChain_mem_refs hfp htl hc2 hlt (f - 1) (by omega)

private theorem scanRefs_split_at {ar : List (BitVec 32)} {alen fp : Nat} (hfp : fp ≤ alen) :
    ∀ fuel pos, fp - pos ≤ fuel →
      (pos = fp ∨ (pos + 3 ≤ fp ∧
        (∀ r ∈ arenaScanRefs ar fp pos fuel,
          arenaNextOff ar alen r = arenaNextOff ar fp r ∧
          (arenaNextOff ar fp r = fp ∨ arenaNextOff ar fp r + 3 ≤ fp)))) →
      arenaScanRefs ar alen pos (fuel + (alen - fp)) =
        arenaScanRefs ar fp pos fuel ++ arenaScanRefs ar alen fp (alen - fp) := by
  intro fuel
  induction fuel with
  | zero =>
    intro pos _ hpos
    rcases hpos with rfl | ⟨_, _⟩
    · simp [arenaScanRefs]
    · omega
  | succ f ih =>
    intro pos hf hpos
    rcases hpos with rfl | ⟨hle, hstep⟩
    · have h0 : arenaScanRefs ar pos pos (f + 1) = [] := by
        unfold arenaScanRefs; simp [show ¬ (pos + 3 ≤ pos) by omega]
      rw [h0, List.nil_append]
      have h1 := arenaScanRefs_fuel_ge (ar := ar) (alen := alen) (pos := pos)
        (f1 := alen - pos) (f2 := f + 1 + (alen - pos)) (Nat.le_refl _) (by omega)
      have h2 := arenaScanRefs_fuel_ge (ar := ar) (alen := alen) (pos := pos)
        (f1 := alen - pos) (f2 := alen - pos) (Nat.le_refl _) (Nat.le_refl _)
      exact h1.symm.trans h2
    · have hp_al : pos + 3 ≤ alen := by omega
      have hloc := hstep pos (by simp [arenaScanRefs, hle])
      have hb := arenaNextOff_bounds (ar := ar) (alen := fp) (cref := pos) hle
      have hplus : f + 1 + (alen - fp) = (f + (alen - fp)) + 1 := by omega
      have hL : arenaScanRefs ar alen pos (f + 1 + (alen - fp)) =
          pos :: arenaScanRefs ar alen (arenaNextOff ar fp pos) (f + (alen - fp)) := by
        rw [hplus, arenaScanRefs.eq_2]; simp [hp_al, hloc.1]
      have hR : arenaScanRefs ar fp pos (f + 1) =
          pos :: arenaScanRefs ar fp (arenaNextOff ar fp pos) f := by
        rw [arenaScanRefs.eq_2]; simp [hle]
      rw [hL, hR, List.cons_append]; congr 1
      refine ih (arenaNextOff ar fp pos) (by omega) ?_
      rcases hloc.2 with heq | h3
      · exact Or.inl heq
      · exact Or.inr ⟨h3, fun r hr => hstep r (by rw [hR, List.mem_cons]; exact Or.inr hr)⟩

/-! ## 5. `SweepReasonMapInv` & Pre-Sweep Helpers -/

/-- Non-root reason-remapping invariant across arena compaction and binary-reason folding. -/
public structure SweepReasonMapInv (F_cur : List (List Nat)) (cv te0 src dst : Nat)
    (trl0 rsns0 ar0 rsnsL arL lvl0 : List (BitVec 32)) (vals0 : List (BitVec 8)) : Prop where
  map : ∀ idx < te0,
    let p := (trl0[idx]?.getD 0#32).toNat
    let v := p / 2
    let r0 := rsns0[v]?.getD 0xFFFFFFFF#32
    let rL := rsnsL[v]?.getD 0xFFFFFFFF#32
    if r0 = 0xFFFFFFFF#32 ∨ (r0 &&& 0x80000000#32) ≠ 0#32 then rL = r0
    else if r0.toNat < src then
      if (rL &&& 0x80000000#32) ≠ 0#32 then
        let ot := (rL &&& 0x7FFFFFFF#32).toNat
        rL ≠ 0xFFFFFFFF#32 ∧ ot < 2 * cv ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [p, ot]) ∧
        (((lvl0[ot / 2]?.getD 0#32).toNat = 0 ∧ vals0[ot]?.getD 0#8 = 0xFF#8) ∨
          ∃ k < idx, (trl0[k]?.getD 0#32).toNat = ot ^^^ 1 ∧
            (lvl0[ot / 2]?.getD 0#32).toNat ≤ (lvl0[p / 2]?.getD 0#32).toNat)
      else
        rL.toNat < dst ∧ rL.toNat < 0x80000000 ∧ rL ≠ 0xFFFFFFFF#32 ∧
        (rL &&& 0x80000000#32) = 0#32 ∧
        rL.toNat ∈ arenaClauseRefs arL dst ∧
        arenaClauseGarb arL rL.toNat = false ∧
        (∀ q ∈ arenaClauseLits arL rL.toNat, q ∈ arenaClauseLits ar0 r0.toNat) ∧
        p ∈ arenaClauseLits arL rL.toNat
    else rL = r0
  ff_pres : ∀ v < cv,
    rsns0[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 →
    rsnsL[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32

public theorem SweepReasonMapInv.init {F_cur : List (List Nat)} {cv te0 : Nat}
    {trl0 rsns0 ar0 lvl0 : List (BitVec 32)} {vals0 : List (BitVec 8)} :
    SweepReasonMapInv F_cur cv te0 0 0 trl0 rsns0 ar0 rsns0 ar0 lvl0 vals0 :=
  ⟨fun idx _ => by
    dsimp only; split
    · rfl
    · rw [ite_eq_right (Nat.not_lt_zero _)],
   fun _ _ h => h⟩

public theorem SweepReasonMapInv.congr_rsns_arena {F_cur : List (List Nat)} {cv te0 src dst : Nat}
    {trl0 rsns0 ar0 rsns1 ar1 rsns2 ar2 lvl0 : List (BitVec 32)} {vals0 : List (BitVec 8)}
    (har : ar2 = ar1) (hrs : rsns2 = rsns1)
    (h : SweepReasonMapInv F_cur cv te0 src dst trl0 rsns0 ar0 rsns1 ar1 lvl0 vals0) :
    SweepReasonMapInv F_cur cv te0 src dst trl0 rsns0 ar0 rsns2 ar2 lvl0 vals0 := by
  subst har; subst hrs; exact h

public theorem SweepReasonMapInv.congr_prefix {F_cur : List (List Nat)} {cv te0 src dst : Nat}
    {trl0 rsns0 ar0 rsns1 ar1 ar2 lvl0 : List (BitVec 32)} {vals0 : List (BitVec 8)}
    (hrefs : arenaClauseRefs ar2 dst = arenaClauseRefs ar1 dst)
    (hcl : ∀ r ∈ arenaClauseRefs ar1 dst,
      arenaClauseGarb ar2 r = arenaClauseGarb ar1 r ∧
      arenaClauseLits ar2 r = arenaClauseLits ar1 r)
    (h : SweepReasonMapInv F_cur cv te0 src dst trl0 rsns0 ar0 rsns1 ar1 lvl0 vals0) :
    SweepReasonMapInv F_cur cv te0 src dst trl0 rsns0 ar0 rsns1 ar2 lvl0 vals0 := by
  refine ⟨fun idx hidx => ?_, h.ff_pres⟩
  have h1 := h.map idx hidx; dsimp only at h1 ⊢
  by_cases hc1 : rsns0[(trl0[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
      (rsns0[(trl0[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
  · rw [ite_eq_left hc1] at h1 ⊢; exact h1
  · rw [ite_eq_right hc1] at h1 ⊢
    by_cases hlt : (rsns0[(trl0[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat < src
    · rw [ite_eq_left hlt] at h1 ⊢
      by_cases hbin :
          (rsns1[(trl0[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
      · rw [ite_eq_left hbin] at h1 ⊢; exact h1
      · rw [ite_eq_right hbin] at h1 ⊢
        obtain ⟨ha, hb, hc, hd, he, hf, hg, hh⟩ := h1
        exact ⟨ha, hb, hc, hd, hrefs ▸ he, (hcl _ he).1.trans hf,
          fun q hq => hg q ((hcl _ he).2 ▸ hq), (hcl _ he).2 ▸ hh⟩
    · rw [ite_eq_right hlt] at h1 ⊢; exact h1

private theorem sc_denseSlice_to_watch {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {l p rem : Nat}
    (h : DenseWatchSliceOk F_cur cv al ar wstk l p rem) :
    WatchSliceOk F_cur cv al ar wstk l p rem := by
  induction h with
  | empty => exact .empty
  | bin hp hb hn hl he _ ih => exact .bin hp hb hn hl he ih
  | occ hp hp1 hf _ hl hr _ ih => exact .large hp hp1 hf hl hr ih

public theorem sc_modeWatches_of_dm {F_cur : List (List Nat)} {cv al wl : Nat}
    {dm0 : BitVec 64} {ar wvec wstk : List (BitVec 32)}
    (hw : ModeWatchesInv F_cur cv al wl dm0 ar wvec wstk) :
    ModeWatchesInv F_cur cv al wl 0#64 ar wvec wstk := by
  by_cases hdm0 : dm0 = 0#64
  · rwa [hdm0] at hw
  · unfold ModeWatchesInv at hw ⊢
    rw [ite_eq_right hdm0] at hw
    rw [ite_eq_left rfl]
    exact ⟨hw.layout, fun l hl => sc_denseSlice_to_watch (hw.slices l hl)⟩

public theorem sc_coreWitnessInv_of_dm_oom {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {dm0 oom0 : BitVec 64}
    (hdm : h.dense_mode = 0#64)
    (hw : CoreWitnessInv F0 F_cur ((h.set_dense_mode dm0).set_oom oom0) vs) :
    CoreWitnessInv F0 F_cur h vs := by
  cases h
  dsimp [FullHdr.set_dense_mode, FullHdr.set_oom] at hdm hw
  exact
    { ext_sound := hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      arena := hw.arena
      srch_ok := hw.srch_ok
      watches := by rw [hdm]; exact sc_modeWatches_of_dm hw.watches
      cur_level_le := hw.cur_level_le
      trail_lits_lt := hw.trail_lits_lt
      trail_vars_nodup := hw.trail_vars_nodup
      vals_domain := hw.vals_domain
      vals_neg_iff := hw.vals_neg_iff
      trail_vals_true := hw.trail_vals_true
      vals_pos_on_trail := hw.vals_pos_on_trail
      vals_lvl_le := hw.vals_lvl_le
      dec_earliest := hw.dec_earliest
      levels_inhabited := hw.levels_inhabited
      vals_level0_sound := hw.vals_level0_sound
      trail_pos_inv := hw.trail_pos_inv
      vals_level0_rsn_none := hw.vals_level0_rsn_none
      frame_trail_lt := hw.frame_trail_lt
      frame_trail_mono := hw.frame_trail_mono
      frame_trail_before_lt := hw.frame_trail_before_lt
      reason_inv := hw.reason_inv
      reason_lit_mem := hw.reason_lit_mem }

public theorem sc_wlp_lt_of_watchSliceLtOk {keep : Nat} {F_cur : List (List Nat)}
    {cv al : Nat} {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : WatchSliceLtOk keep F_cur cv al ar wstk lit p rem) :
    ∀ pr ∈ Arena.arenaWatchLargePairs wstk p rem, pr.2.toNat < keep := by
  induction h with
  | empty => intro _ hm; simp [Arena.arenaWatchLargePairs] at hm
  | @bin p rem w0 hp hb _ _ _ _ ih =>
    rw [fb_wlp_step]; simp only [hp, Option.getD_some, hb, ↓reduceIte]
    exact ih
  | @large p rem w0 cr hp hp1 hnb _ hk _ _ ih =>
    rw [show rem + 2 = (rem + 1) + 1 by omega, fb_wlp_step]
    simp only [hp, hp1, Option.getD_some, hnb, ↓reduceIte]
    intro pr hpr
    rcases List.mem_cons.mp hpr with rfl | hmem
    · exact hk
    · exact ih pr hmem

public theorem sc_watchLargePairsOk_mono {refs refs' : List Nat}
    {ar ar' wvec wstk : List (BitVec 32)} {oom oom' : BitVec 64} {cv : Nat}
    (hwok : ∀ l < 2 * cv, Arena.arenaWatchLargePairsOk refs ar oom cv l
      (Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l)))
    (hrefs : ∀ l < 2 * cv, ∀ pr ∈ Arena.arenaWatchLargePairs wstk (watchOff wvec l)
        (watchSize wvec l),
      pr.2.toNat ∈ refs' ∧
      (oom' = 0#64 →
        (ar'[pr.2.toNat]?.getD 0#32 &&& 0x00080000#32) =
          (ar[pr.2.toNat]?.getD 0#32 &&& 0x00080000#32) ∧
        oom = 0#64 ∧
        (((ar[pr.2.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false →
          ar'[pr.2.toNat + 3]? = ar[pr.2.toNat + 3]? ∧
          ar'[pr.2.toNat + 4]? = ar[pr.2.toNat + 4]?))) :
    ∀ l < 2 * cv, Arena.arenaWatchLargePairsOk refs' ar' oom' cv l
      (Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l)) := by
  intro l hl
  refine ⟨(hwok l hl).1, fun pr hp => ?_⟩
  obtain ⟨h1, _, hmatch⟩ := (hwok l hl).2 pr hp
  obtain ⟨hr', ho⟩ := hrefs l hl pr hp
  refine ⟨h1, hr', fun ho' hng' => ?_⟩
  obtain ⟨hg, ho0, h34⟩ := ho ho'
  have hng : ((ar[pr.2.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
    simpa [hg] using hng'
  obtain ⟨h3, h4⟩ := h34 hng
  simpa [h3, h4] using hmatch ho0 hng

public theorem sc_watchLargePairsOk_of_prefix {F_cur : List (List Nat)}
    {cv start p p' : Nat} {oom : BitVec 64} {ar ar' wvec wstk : List (BitVec 32)}
    (hcmp : CompactRangeOk F_cur cv start p ar)
    (hp : p ≤ p') (har : p ≤ ar.length) (har' : p ≤ ar'.length)
    (hpre : ∀ i < p, ar'[i]? = ar[i]?)
    (hwok : ∀ l < 2 * cv, Arena.arenaWatchLargePairsOk (arenaClauseRefs ar p) ar oom cv l
      (Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l))) :
    ∀ l < 2 * cv, Arena.arenaWatchLargePairsOk (arenaClauseRefs ar' p') ar' oom cv l
      (Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l)) := by
  obtain ⟨hcmp_eq, hrefs_eq, _⟩ := compactRange_of_prefix_agree hcmp har har' hpre
  refine sc_watchLargePairsOk_mono hwok fun l hl pr hpr => ?_
  have hr_p := ((hwok l hl).2 pr hpr).2.1
  have hwf0 := (hcmp.arena.refs_wf pr.2.toNat hr_p).1
  have hr_sz := (hcmp.arena.refs_wf pr.2.toNat hr_p).2.1
  have hwf1 := (hcmp.arena.refs_wf pr.2.toNat hr_p).2.2.1
  have hwf2 := (hcmp.arena.refs_wf pr.2.toNat hr_p).2.2.2.1
  unfold arenaClauseSize at hwf1 hr_sz
  have hr_p' : pr.2.toNat ∈ arenaClauseRefs ar' p' :=
    (arenaClauseRefs_mono_prefix hp hcmp_eq.arena pr.2.toNat (hrefs_eq ▸ hr_p)).1
  refine ⟨hr_p', fun ho => ⟨by rw [hpre _ (by omega)], ho, fun hng => ?_⟩⟩
  have hs := hcmp.srch_ok pr.2.toNat hr_p hng
  exact ⟨hpre _ (by omega), hpre _ (by omega)⟩

public theorem sc_watchLargePairsOk_nil_of_lt0 {F_cur : List (List Nat)}
    {cv al : Nat} {refs : List Nat} {oom : BitVec 64} {ar ar' wvec wstk : List (BitVec 32)}
    (hlt : ∀ l < 2 * cv, WatchSliceLtOk 0 F_cur cv al ar wstk l
      (watchOff wvec l) (watchSize wvec l)) :
    ∀ l < 2 * cv, Arena.arenaWatchLargePairsOk refs ar' oom cv l
      (Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l)) := fun l hl => by
  rw [fb_wlp_nil_of_zero (hlt l hl)]
  exact ⟨List.nodup_nil, fun _ hm => by cases hm⟩

public theorem sc_watchLargePairsOk_mono_refs {F_cur : List (List Nat)}
    {cv start p p' : Nat} {oom : BitVec 64} {ar wvec wstk : List (BitVec 32)}
    (hcmp : CompactRangeOk F_cur cv start p ar) (hp : p ≤ p')
    (hwok : ∀ l < 2 * cv, Arena.arenaWatchLargePairsOk (arenaClauseRefs ar p) ar oom cv l
      (Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l))) :
    ∀ l < 2 * cv, Arena.arenaWatchLargePairsOk (arenaClauseRefs ar p') ar oom cv l
      (Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l)) :=
  sc_watchLargePairsOk_mono hwok fun l hl pr hpr =>
    ⟨(arenaClauseRefs_mono_prefix hp hcmp.arena pr.2.toNat ((hwok l hl).2 pr hpr).2.1).1,
      fun ho => ⟨rfl, ho, fun _ => ⟨rfl, rfl⟩⟩⟩

private theorem pre_skipShrk_congr_sent {ar' ar : List (BitVec 32)} {alen q fuel : Nat}
    (hal_len : alen ≤ ar.length) (hq : q ≤ alen)
    (hsent : ∀ t < alen, ar[t]? = some 0xFFFFFFFF#32 → ar'[t]? = some 0xFFFFFFFF#32)
    (hnsent : ∀ k, q ≤ k → k < arenaSkipShrk ar alen q fuel →
      ar[k]? ≠ some 0xFFFFFFFF#32 → ar'[k]? = ar[k]?) :
    arenaSkipShrk ar' alen q fuel = arenaSkipShrk ar alen q fuel := by
  induction fuel generalizing q with
  | zero => rfl
  | succ f ih =>
    unfold arenaSkipShrk
    by_cases hlt : q < alen
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      have hge := pre_arenaSkipShrk_ge ar alen (q + 1) f (by omega)
      by_cases hff : ar[q]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32
      · have hne_s : ar[q]? ≠ some 0xFFFFFFFF#32 := fun hs => hff (by simp [hs])
        have hlt_sk : q < arenaSkipShrk ar alen q (f + 1) := by
          unfold arenaSkipShrk; rw [ite_eq_left hlt, ite_eq_left hff]; omega
        have heq_q := hnsent q (Nat.le_refl _) hlt_sk hne_s
        have hff' : ar'[q]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by rwa [heq_q]
        rw [ite_eq_left hff, ite_eq_left hff']
        refine ih (by omega) fun k hk1 hk2 hns => hnsent k (by omega) ?_ hns
        unfold arenaSkipShrk; rw [ite_eq_left hlt, ite_eq_left hff]; exact hk2
      · have hff' : ¬ ar[q]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := hff
        have heq_q : ar[q]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 :=
          Classical.byContradiction hff'
        have hq_len : q < ar.length := Nat.lt_of_lt_of_le hlt hal_len
        have hsome : ar[q]? = some 0xFFFFFFFF#32 := by
          rw [List.getElem?_eq_getElem hq_len, Option.getD_some] at heq_q
          rw [List.getElem?_eq_getElem hq_len, heq_q]
        have h1 : ar'[q]? = some 0xFFFFFFFF#32 := hsent q hlt hsome
        have hff1 : ¬ ar'[q]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by simp [h1]
        rw [ite_eq_right hff1, ite_eq_right hff']
    · rw [ite_eq_right hlt, ite_eq_right hlt]

public theorem pre_irred_prefix_ok {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {ar' : List (BitVec 32)} {fp gw : Nat}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h sparseCollectArrs vs)
    (hw : CoreWitnessInv F0 F_cur h vs) (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hfp_pos : 0 < fp) (hfp_lt : fp < h.arena_len.toNat)
    (hc0 : PreIrredChain vs.arena h.arena_len.toNat 0 fp gw) (har' : ar'.length = h.arena_cap.toNat)
    (htail : ∀ i, fp ≤ i → i < h.arena_len.toNat → ar'[i]? = vs.arena[i]?)
    (hmatch : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat, r < fp →
      ar'[r]? = some (vs.arena[r]?.getD 0#32 &&& ~~~0x00200000#32) ∧
      ∀ j, r < j → j < arenaNextOff vs.arena h.arena_len.toNat r → ar'[j]? = vs.arena[j]?)
    (hsent : ∀ t < h.arena_len.toNat, vs.arena[t]? = some 0xFFFFFFFF#32 →
      ar'[t]? = some 0xFFFFFFFF#32) :
    let vs' := vs.set .arena ar'
    fp ∈ arenaClauseRefs ar' h.arena_len.toNat ∧
    gw ≤ fp ∧
    CompactRangeOk F_cur h.cur_vars.toNat fp fp ar' ∧
    SweepReasonMapInv F_cur h.cur_vars.toNat h.trail_end.toNat fp fp
      vs.trail vs.reason ar' vs.reason ar' vs.level vs.values ∧
    CoreWitnessInv F0 F_cur h vs' ∧
    ArenaVarsNodup h.arena_len.toNat ar' ∧
    (0 < h.cur_level.toNat → CollectReasonsMarked h vs →
      ∀ idx < h.trail_end.toNat,
        let v := (vs.trail[idx]?.getD 0#32).toNat / 2
        let rsn := vs.reason[v]?.getD 0xFFFFFFFF#32
        0 < (vs.level[v]?.getD 0#32).toNat → (rsn &&& 0x80000000#32) = 0#32 →
        fp ≤ rsn.toNat → (arenaHdr ar' rsn.toNat &&& 0x00200000#32) ≠ 0#32) ∧
    (DenseWatchLargeOk h vs → DenseWatchLargeOk h vs') := by
  have har_len : vs.arena.length = h.arena_cap.toNat :=
    col_arrLensOk_get hlen (by decide : ArrayFieldTag.arena ∈ sparseCollectArrs)
  have h0_mem : 0 ∈ arenaClauseRefs vs.arena h.arena_len.toNat :=
    arenaClauseRefs_zero_mem hw.arena (by omega)
  obtain ⟨hfp_mem, hfwd0, hbwd0⟩ := preIrredChain_mem_next hw.arena hc0 hfp_lt h0_mem
  have hlen_fp : 0 + 3 ≤ fp := by
    cases hc0 with | empty => omega | step hp3 => exact hp3
  have hstep_fp : ∀ r ∈ arenaScanRefs vs.arena fp 0 fp,
      arenaNextOff vs.arena h.arena_len.toNat r = arenaNextOff vs.arena fp r ∧
      (arenaNextOff vs.arena fp r = fp ∨ arenaNextOff vs.arena fp r + 3 ≤ fp) := by
    intro r hr; obtain ⟨hr_mem, _, _, _, hna, _, hnp_fp⟩ := hfwd0 fp (Nat.le_refl fp) r hr
    refine ⟨hna, ?_⟩
    rw [← hna]
    by_cases he : arenaNextOff vs.arena h.arena_len.toNat r = fp
    · exact Or.inl he
    · right
      have hnxt_mem : arenaNextOff vs.arena h.arena_len.toNat r ∈
          arenaClauseRefs vs.arena h.arena_len.toNat :=
        (arenaClauseRefs_next_mem hw.arena hr_mem).resolve_left (by omega)
      have hnxt_in := hbwd0 _ hnxt_mem (Nat.zero_le _) (by omega)
      have hnxt_f := hfwd0 fp (Nat.le_refl fp) _ hnxt_in
      have hwf_nxt := hw.arena.refs_wf _ hnxt_mem
      have hsz_nxt := hwf_nxt.2.1; have hfit_nxt := hwf_nxt.2.2.1
      omega
  have hnx_fp_eq : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat, r < fp →
      arenaNextOff ar' h.arena_len.toNat r = arenaNextOff vs.arena h.arena_len.toNat r := by
    intro r hr hrlt
    have hwf := hw.arena.refs_wf r hr
    have hrf := hbwd0 r hr (Nat.zero_le _) hrlt
    obtain ⟨_, _, _, _, hna, hp_np, hnp_fp⟩ := hfwd0 fp (Nat.le_refl fp) r hrf
    have hr3_fp : r + 3 ≤ fp := by
      have hfit := hwf.2.2.1; unfold arenaClauseSize at hfit; have hsz := hwf.2.1; omega
    have hprops := pre_arenaNextOff_lt_props (ar := vs.arena) (hi := fp)
      (alen := h.arena_len.toNat) hr3_fp (Nat.le_of_lt hfp_lt) (by omega)
    obtain ⟨hm_r, hm_j⟩ := hmatch r hr hrlt
    have hr0_lt : r < vs.arena.length := by rw [har_len]; have := hb.arena_len_le; omega
    have hr0_sh : (ar'[r]?.getD 0#32 &&& 0x00800000#32) =
        (vs.arena[r]?.getD 0#32 &&& 0x00800000#32) := by
      rw [hm_r, Option.getD_some, (bv32_bit21_clear_pres _).2.1]
    have hr2_eq : ar'[r + 2]? = vs.arena[r + 2]? :=
      hm_j (r + 2) (by omega) (by have := hprops.1; unfold arenaClauseSize at hwf; omega)
    have hsz_e : (ar'[r + 2]?.getD 0#32).toNat = (vs.arena[r + 2]?.getD 0#32).toNat := by
      rw [hr2_eq]
    have hp3_al : ¬ (r + 3 > h.arena_len.toNat) := by have := hwf.1; omega
    have hgt_al : ¬ (r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat > h.arena_len.toNat) := by
      have := hwf.2.2.1; have := hwf.2.2.2.1; unfold arenaClauseSize at *; omega
    have hgt_e : ¬ (r + 3 + (ar'[r + 2]?.getD 0#32).toNat > h.arena_len.toNat) := by
      rwa [hsz_e]
    unfold arenaNextOff
    rw [ite_eq_right hp3_al, ite_eq_right hp3_al, ite_eq_right hgt_e, ite_eq_right hgt_al,
      hr0_sh, hsz_e]
    by_cases hsh : (vs.arena[r]?.getD 0#32 &&& 0x00800000#32) ≠ 0#32
    · rw [ite_eq_left hsh, ite_eq_left hsh]
      have hnp_e : arenaNextOff vs.arena h.arena_len.toNat r =
          arenaSkipShrk vs.arena h.arena_len.toNat
            (r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat)
            (h.arena_len.toNat - (r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat)) := by
        unfold arenaNextOff
        rw [ite_eq_right hp3_al, ite_eq_right hgt_al, ite_eq_left hsh]
      exact pre_skipShrk_congr_sent (by rw [har_len]; exact hb.arena_len_le) (by
        unfold arenaClauseSize at hwf; omega) hsent fun k hk1 hk2 _ =>
        hm_j k (by omega) (by rw [hnp_e]; exact hk2)
    · rw [ite_eq_right hsh, ite_eq_right hsh]
  have hrefs_fp_eq : arenaClauseRefs ar' fp = arenaClauseRefs vs.arena fp := by
    refine arenaClauseRefs_congr fun r hr => ?_
    obtain ⟨hr_k, _, _, _, hna, _, hnp_fp⟩ := hfwd0 fp (Nat.le_refl fp) r hr
    have hrlt : r < fp := (hfwd0 fp (Nat.le_refl fp) r hr).2.1
    have hnx' := hnx_fp_eq r hr_k hrlt
    have hwf := hw.arena.refs_wf r hr_k
    have hm_j := (hmatch r hr_k hrlt).2
    have hr3_fp : r + 3 ≤ fp := by
      have hfit := hwf.2.2.1; unfold arenaClauseSize at hfit; have hsz := hwf.2.1; omega
    have hprops0 := pre_arenaNextOff_lt_props (ar := vs.arena) (hi := fp)
      (alen := h.arena_len.toNat) hr3_fp (Nat.le_of_lt hfp_lt) (by omega)
    have hsz_eq : (ar'[r + 2]?.getD 0#32).toNat = (vs.arena[r + 2]?.getD 0#32).toNat := by
      rw [hm_j (r + 2) (by omega) (by have := hprops0.1; unfold arenaClauseSize at hwf; omega)]
    have hlt_fp' : arenaNextOff ar' h.arena_len.toNat r < h.arena_len.toNat := by
      rw [hnx']; omega
    have hprops' := pre_arenaNextOff_lt_props (ar := ar') (hi := fp)
      (alen := h.arena_len.toNat) hr3_fp (Nat.le_of_lt hfp_lt) hlt_fp'
    rw [hprops'.2.2 (by rw [hnx']; exact hnp_fp), hnx', hna]
  have hmeta_fp : ∀ r ∈ arenaClauseRefs ar' fp,
      r ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧ r < fp ∧
      arenaClauseSize ar' r = arenaClauseSize vs.arena r ∧
      arenaClauseGarb ar' r = arenaClauseGarb vs.arena r ∧
      arenaClauseLits ar' r = arenaClauseLits vs.arena r := by
    intro r hr; rw [hrefs_fp_eq] at hr
    obtain ⟨hr_k, hr_lt, _, _, _, _, hnp_fp⟩ := hfwd0 fp (Nat.le_refl fp) r hr
    obtain ⟨hm_r, hm_j⟩ := hmatch r hr_k hr_lt
    have hwf := hw.arena.refs_wf r hr_k
    have hr3_fp : r + 3 ≤ fp := by
      have hfit := hwf.2.2.1; unfold arenaClauseSize at hfit; have hsz := hwf.2.1; omega
    have hprops := pre_arenaNextOff_lt_props (ar := vs.arena) (hi := fp)
      (alen := h.arena_len.toNat) hr3_fp (Nat.le_of_lt hfp_lt) (by omega)
    have hsz_eq : arenaClauseSize ar' r = arenaClauseSize vs.arena r := by
      unfold arenaClauseSize
      rw [hm_j (r + 2) (by omega) (by have := hprops.1; unfold arenaClauseSize at hwf; omega)]
    have hgarb' : arenaClauseGarb ar' r = arenaClauseGarb vs.arena r := by
      unfold arenaClauseGarb arenaHdr
      rw [hm_r, Option.getD_some, (bv32_bit21_clear_pres _).1]
    have hbd_k : r + 3 + arenaClauseSize vs.arena r ≤ vs.arena.length := by
      unfold arenaClauseSize at hwf ⊢; have := hb.arena_len_le; rw [har_len]; omega
    have hbd_k' : r + 3 + arenaClauseSize ar' r ≤ ar'.length := by
      rw [hsz_eq, har', ← har_len]; exact hbd_k
    refine ⟨hr_k, hr_lt, hsz_eq, hgarb',
      arenaClauseLits_eq_of_hold hbd_k hbd_k' hsz_eq fun j hj => hm_j (r + 3 + j) (by omega) ?_⟩
    have := hprops.1; unfold arenaClauseSize at hwf hj; omega
  have hstep_fp' : ∀ r ∈ arenaScanRefs ar' fp 0 fp,
      arenaNextOff ar' h.arena_len.toNat r = arenaNextOff ar' fp r ∧
      (arenaNextOff ar' fp r = fp ∨ arenaNextOff ar' fp r + 3 ≤ fp) := by
    intro r hr
    have hr_v : r ∈ arenaClauseRefs vs.arena fp := by rw [← hrefs_fp_eq]; exact hr
    obtain ⟨hr_k, _, _, _, hna, _, hnp_fp⟩ := hfwd0 fp (Nat.le_refl fp) r hr_v
    have hnx' := hnx_fp_eq r hr_k (hfwd0 fp (Nat.le_refl fp) r hr_v).2.1
    have hwf := hw.arena.refs_wf r hr_k
    have hr3_fp : r + 3 ≤ fp := by
      have hfit := hwf.2.2.1; unfold arenaClauseSize at hfit; have hsz := hwf.2.1; omega
    have hprops' := pre_arenaNextOff_lt_props (ar := ar') (hi := fp)
      (alen := h.arena_len.toNat) hr3_fp (Nat.le_of_lt hfp_lt) (by rw [hnx']; omega)
    have heq_f := hprops'.2.2 (by rw [hnx']; exact hnp_fp)
    refine ⟨heq_f.symm, ?_⟩
    rw [heq_f, hnx', hna]; exact (hstep_fp r hr_v).2
  have hsplit_k : arenaClauseRefs vs.arena h.arena_len.toNat =
      arenaClauseRefs vs.arena fp ++
        arenaScanRefs vs.arena h.arena_len.toNat fp (h.arena_len.toNat - fp) := by
    unfold arenaClauseRefs
    rw [arenaScanRefs_fuel_ge (ar := vs.arena) (alen := h.arena_len.toNat) (pos := 0)
      (f1 := h.arena_len.toNat) (f2 := fp + (h.arena_len.toNat - fp)) (Nat.le_refl _) (by omega)]
    exact scanRefs_split_at (Nat.le_of_lt hfp_lt) fp 0 (Nat.le_refl fp) (Or.inr ⟨hlen_fp, hstep_fp⟩)
  have hsplit_k' : arenaClauseRefs ar' h.arena_len.toNat =
      arenaClauseRefs ar' fp ++
        arenaScanRefs ar' h.arena_len.toNat fp (h.arena_len.toNat - fp) := by
    unfold arenaClauseRefs
    rw [arenaScanRefs_fuel_ge (ar := ar') (alen := h.arena_len.toNat) (pos := 0)
      (f1 := h.arena_len.toNat) (f2 := fp + (h.arena_len.toNat - fp)) (Nat.le_refl _) (by omega)]
    exact scanRefs_split_at (Nat.le_of_lt hfp_lt) fp 0 (Nat.le_refl fp)
      (Or.inr ⟨hlen_fp, hstep_fp'⟩)
  have htail_scan : arenaScanRefs ar' h.arena_len.toNat fp (h.arena_len.toNat - fp) =
      arenaScanRefs vs.arena h.arena_len.toNat fp (h.arena_len.toNat - fp) :=
    arenaScanRefs_congr fun r hr => by
      have hbd := arenaScanRefs_mem_bounds hr
      have hnb := arenaNextOff_bounds (ar := vs.arena) (alen := h.arena_len.toNat) hbd.2
      exact arenaNextOff_congr_block (htail r hbd.1 (by omega))
        (htail (r + 2) (by omega) (by omega)) (fun i hi1 hi2 => htail i (by omega) (by omega))
  have hrefs_k_eq : arenaClauseRefs ar' h.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat := by
    rw [hsplit_k', hsplit_k, hrefs_fp_eq, htail_scan]
  have hfp_k' : fp ∈ arenaClauseRefs ar' h.arena_len.toNat := hrefs_k_eq ▸ hfp_mem
  have hcl_k : ∀ r ∈ arenaClauseRefs ar' h.arena_len.toNat,
      (¬ r < fp → ar'[r]? = vs.arena[r]?) ∧
      arenaClauseSize ar' r = arenaClauseSize vs.arena r ∧
      arenaClauseGarb ar' r = arenaClauseGarb vs.arena r ∧
      arenaClauseLits ar' r = arenaClauseLits vs.arena r := fun r hr => by
    have hrk : r ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by rw [← hrefs_k_eq]; exact hr
    by_cases hlt : r < fp
    · have hrf : r ∈ arenaClauseRefs ar' fp := by
        rw [hrefs_fp_eq]; exact hbwd0 r hrk (Nat.zero_le _) hlt
      have hm := hmeta_fp r hrf
      exact ⟨fun h => absurd hlt h, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩
    · obtain ⟨_, _, hwf1, hwf2, _⟩ := hw.arena.refs_wf r hrk
      have hsz_e : arenaClauseSize ar' r = arenaClauseSize vs.arena r := by
        unfold arenaClauseSize; rw [htail (r + 2) (by omega) (by omega)]
      have hgb_e : arenaClauseGarb ar' r = arenaClauseGarb vs.arena r := by
        unfold arenaClauseGarb arenaHdr; rw [htail r (by omega) (by omega)]
      have hbd1 : r + 3 + arenaClauseSize ar' r ≤ ar'.length := by
        rw [hsz_e, har']; unfold arenaClauseSize at hwf1 ⊢; have := hb.arena_len_le; omega
      have hbd2 : r + 3 + arenaClauseSize vs.arena r ≤ vs.arena.length := by
        rw [har_len]; unfold arenaClauseSize at hwf1 ⊢; have := hb.arena_len_le; omega
      have hlt_r : r < h.arena_len.toNat := by omega
      exact ⟨fun _ => htail r (by omega) hlt_r, hsz_e, hgb_e,
        arenaClauseLits_eq_of_hold hbd2 hbd1 hsz_e fun j hj => by
          unfold arenaClauseSize at hwf1 hj; exact htail (r + 3 + j) (by omega) (by omega)⟩
  have hcmp' : CompactRangeOk F_cur h.cur_vars.toNat fp fp ar' := by
    refine ⟨⟨Or.inr hlen_fp, ?_, ?_, ?_, ?_⟩, fun _ hr hrs => ?_, fun r hr hng => ?_,
        fun r hr hng => ?_⟩
    · intro r hr; have hm := hmeta_fp r hr; have hwf := hw.arena.refs_wf r hm.1
      have hr0 : r ∈ arenaClauseRefs vs.arena fp := by rw [← hrefs_fp_eq]; exact hr
      have hnx' := hnx_fp_eq r hm.1 hm.2.1
      have hnp_fp := (hfwd0 fp (Nat.le_refl fp) r hr0).2.2.2.2.2.2
      have hr3_fp : r + 3 ≤ fp := by
        have hfit := hwf.2.2.1; unfold arenaClauseSize at hfit; have hsz := hwf.2.1; omega
      have hprops' := pre_arenaNextOff_lt_props (ar := ar') (hi := fp)
        (alen := h.arena_len.toNat) hr3_fp (Nat.le_of_lt hfp_lt) (by rw [hnx']; omega)
      rw [hprops'.2.2 (by rw [hnx']; exact hnp_fp), hnx']
      have hn_s := (hstep_fp r hr0).2
      rw [← (hfwd0 fp (Nat.le_refl fp) r hr0).2.2.2.2.1] at hn_s
      have hfit0 := (pre_arenaNextOff_lt_props (ar := vs.arena) (hi := fp)
        (alen := h.arena_len.toNat) hr3_fp (Nat.le_of_lt hfp_lt) (by omega)).1
      have hfit1 : r + 3 + arenaClauseSize ar' r ≤ arenaNextOff vs.arena h.arena_len.toNat r := by
        rw [hm.2.2.1]; unfold arenaClauseSize at hfit0 ⊢; exact hfit0
      exact ⟨hr3_fp, by rw [hm.2.2.1]; exact hwf.2.1, hfit1, hnp_fp, hn_s⟩
    · intro r hr hsh; have hm := hmeta_fp r hr
      have hwf := hw.arena.refs_wf r hm.1
      have hm_r := (hmatch r hm.1 hm.2.1).1
      have hsh0 : (arenaHdr vs.arena r &&& 0x00800000#32) ≠ 0#32 := by
        unfold arenaHdr at hsh ⊢; rwa [hm_r, Option.getD_some, (bv32_bit21_clear_pres _).2.1] at hsh
      have hnp_fp := (hfwd0 fp (Nat.le_refl fp) r (by
        change r ∈ arenaClauseRefs vs.arena fp; rw [← hrefs_fp_eq]; exact hr)).2.2.2.2.2.2
      have hfit_r := hwf.2.2.1; unfold arenaClauseSize at hfit_r
      have hsz_r := hwf.2.1
      have hprops0 := pre_arenaNextOff_lt_props (ar := vs.arena) (p := r) (hi := fp)
        (alen := h.arena_len.toNat) (by omega) (Nat.le_of_lt hfp_lt) (by omega)
      obtain ⟨t, ht1, ht2, hst⟩ := hprops0.2.1 hsh0
      have hlt_a : t < h.arena_len.toNat := by omega
      have hvs_len_t : t < vs.arena.length := by rw [har_len]; have := hb.arena_len_le; omega
      have hsome : vs.arena[t]? = some 0xFFFFFFFF#32 := by
        rw [List.getElem?_eq_getElem hvs_len_t, Option.getD_some] at hst
        rw [List.getElem?_eq_getElem hvs_len_t, hst]
      exact ⟨t, by rw [hm.2.2.1]; exact ht1, by omega, hsent t hlt_a hsome⟩
    · intro r hr hng l hl; have hm := hmeta_fp r hr
      rw [hm.2.2.2.1] at hng; rw [hm.2.2.2.2] at hl; exact hw.arena.lits_lt r hm.1 hng l hl
    · intro r hr hng; have hm := hmeta_fp r hr
      rw [hm.2.2.2.1] at hng; rw [hm.2.2.2.2]; exact hw.arena.entails r hm.1 hng
    · have := hmeta_fp _ hr; omega
    · have hm := hmeta_fp r hr; rw [hm.2.2.2.1] at hng; rw [hm.2.2.2.2]; exact hnd r hm.1 hng
    · have hm := hmeta_fp r hr
      have hm_j := (hmatch r hm.1 hm.2.1).2
      have hwf := hw.arena.refs_wf r hm.1
      have hnp_fp := (hfwd0 fp (Nat.le_refl fp) r (by
        change r ∈ arenaClauseRefs vs.arena fp; rw [← hrefs_fp_eq]; exact hr)).2.2.2.2.2.2
      have hfit_r := hwf.2.2.1; unfold arenaClauseSize at hfit_r
      have hsz_r := hwf.2.1
      have hprops := pre_arenaNextOff_lt_props (ar := vs.arena) (p := r) (hi := fp)
        (alen := h.arena_len.toNat) (by omega) (Nat.le_of_lt hfp_lt) (by omega)
      have hgb0 : ((vs.arena[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
        change arenaClauseGarb vs.arena r = false; rw [← hm.2.2.2.1]; exact hng
      have h1' := hm_j (r + 1) (by omega) (by
          have := hprops.1; unfold arenaClauseSize at hwf; omega)
      have h2' := hm_j (r + 2) (by omega) (by
          have := hprops.1; unfold arenaClauseSize at hwf; omega)
      simpa [h1', h2'] using hw.srch_ok r hm.1 hgb0
  have hrm' : SweepReasonMapInv F_cur h.cur_vars.toNat h.trail_end.toNat fp fp
      vs.trail vs.reason ar' vs.reason ar' vs.level vs.values := by
    refine ⟨fun idx hidx => ?_, fun _ _ h => h⟩
    dsimp only; split
    · rfl
    · rename_i hc1; split
      · rename_i hlt
        have hne : vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠
            0xFFFFFFFF#32 := fun h => hc1 (Or.inl h)
        have hlg : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
            0x80000000#32) = 0#32 := Classical.byContradiction fun h => hc1 (Or.inr h)
        have hri := hw.reason_inv idx hidx hne; rw [ite_eq_right (fun h => h hlg)] at hri
        have hrf : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat ∈
            arenaClauseRefs ar' fp := by
          rw [hrefs_fp_eq]; exact hbwd0 _ hri.1 (Nat.zero_le _) hlt
        have hm := hmeta_fp _ hrf
        have hlt8 := (bv32_lt_highbit_iff _).mpr hlg
        rw [ite_eq_right (fun h => h hlg)]
        exact ⟨hm.2.1, hlt8, hne, hlg, hrf, hm.2.2.2.1.trans hri.2.1, fun _ h => h,
          by simpa [hm.2.2.2.2] using hw.reason_lit_mem idx hidx hne hlg⟩
      · rfl
  have ha' : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' := by
    refine ⟨hw.arena.len_ok, ?_, ?_, ?_, ?_⟩
    · intro r hr
      have hrk : r ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by rw [← hrefs_k_eq]; exact hr
      have hwf := hw.arena.refs_wf r hrk
      have hnx_e : arenaNextOff ar' h.arena_len.toNat r =
          arenaNextOff vs.arena h.arena_len.toNat r := by
        by_cases hlt : r < fp
        · exact hnx_fp_eq r hrk hlt
        · exact arenaNextOff_congr_block (htail r (by omega) (by omega))
            (htail (r + 2) (by omega) (by omega)) (fun i hi1 hi2 => htail i (by omega) (by omega))
      rw [hnx_e, (hcl_k r hr).2.1]; exact hwf
    · intro r hr hsh
      have hrk : r ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by rw [← hrefs_k_eq]; exact hr
      by_cases hlt : r < fp
      · have hrf : r ∈ arenaClauseRefs ar' fp := by
          rw [hrefs_fp_eq]; exact hbwd0 r hrk (Nat.zero_le _) hlt
        have hm := hmeta_fp r hrf
        have hwf := hw.arena.refs_wf r hrk
        have hm_r := (hmatch r hm.1 hm.2.1).1
        have hsh0 : (arenaHdr vs.arena r &&& 0x00800000#32) ≠ 0#32 := by
          unfold arenaHdr at hsh ⊢; rwa [hm_r, Option.getD_some,
              (bv32_bit21_clear_pres _).2.1] at hsh
        have hnp_fp := (hfwd0 fp (Nat.le_refl fp) r (by
          change r ∈ arenaClauseRefs vs.arena fp; rw [← hrefs_fp_eq]; exact hrf)).2.2.2.2.2.2
        have hfit_r := hwf.2.2.1; unfold arenaClauseSize at hfit_r
        have hsz_r := hwf.2.1
        have hprops0 := pre_arenaNextOff_lt_props (ar := vs.arena) (p := r) (hi := fp)
          (alen := h.arena_len.toNat) (by omega) (Nat.le_of_lt hfp_lt) (by omega)
        obtain ⟨t, ht1, ht2, hst⟩ := hprops0.2.1 hsh0
        have hlt_a : t < h.arena_len.toNat := by omega
        have hvs_len_t : t < vs.arena.length := by rw [har_len]; have := hb.arena_len_le; omega
        have hsome : vs.arena[t]? = some 0xFFFFFFFF#32 := by
          rw [List.getElem?_eq_getElem hvs_len_t, Option.getD_some] at hst
          rw [List.getElem?_eq_getElem hvs_len_t, hst]
        exact ⟨t, by rw [hm.2.2.1]; exact ht1, hlt_a, hsent t hlt_a hsome⟩
      · have hh0 := (hcl_k r hr).1 hlt
        have hsh0 : (arenaHdr vs.arena r &&& 0x00800000#32) ≠ 0#32 := by
          unfold arenaHdr at hsh ⊢; rwa [← hh0]
        obtain ⟨t, ht1, ht2, hst⟩ := hw.arena.shrk_term r hrk hsh0
        exact ⟨t, by rw [(hcl_k r hr).2.1]; exact ht1, ht2, by rw [htail t (by omega) ht2, hst]⟩
    · intro r hr hng l hl
      have hrk : r ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by rw [← hrefs_k_eq]; exact hr
      rw [(hcl_k r hr).2.2.1] at hng; rw [(hcl_k r hr).2.2.2] at hl
      exact hw.arena.lits_lt r hrk hng l hl
    · intro r hr hng
      have hrk : r ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by rw [← hrefs_k_eq]; exact hr
      rw [(hcl_k r hr).2.2.1] at hng; rw [(hcl_k r hr).2.2.2]
      exact hw.arena.entails r hrk hng
  have hwat' : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      h.dense_mode ar' vs.watch_vec vs.watch_stk :=
    modeWatchesInv_with_refs hw.watches (fun r hr => hrefs_k_eq ▸ hr)
  have hvs'_ar : (vs.set .arena ar').arena = ar' := rfl
  have hvs'_rsn : (vs.set .arena ar').reason = vs.reason := rfl
  have hvs'_trl : (vs.set .arena ar').trail = vs.trail := rfl
  have hvs'_wv : (vs.set .arena ar').watch_vec = vs.watch_vec := rfl
  have hvs'_ws : (vs.set .arena ar').watch_stk = vs.watch_stk := rfl
  have hw' : CoreWitnessInv F0 F_cur h (vs.set .arena ar') :=
    { hw with
      arena := by rw [hvs'_ar]; exact ha'
      srch_ok := fun r hr hng => by
        rw [hvs'_ar] at hr hng ⊢
        have hrk : r ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by rw [← hrefs_k_eq]; exact hr
        have hwf := hw.arena.refs_wf r hrk
        have hgb0 : ((vs.arena[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
          change arenaClauseGarb vs.arena r = false; rw [← (hcl_k r hr).2.2.1]; exact hng
        have hs0 := hw.srch_ok r hrk hgb0
        by_cases hlt : r < fp
        · have hm_j := (hmatch r hrk hlt).2
          have hnp_fp := (hfwd0 fp (Nat.le_refl fp) r (hbwd0 r hrk (Nat.zero_le _) hlt)).2.2.2.2.2.2
          have hfit_r := hwf.2.2.1; unfold arenaClauseSize at hfit_r
          have hsz_r := hwf.2.1
          have hprops := pre_arenaNextOff_lt_props (ar := vs.arena) (p := r) (hi := fp)
            (alen := h.arena_len.toNat) (by omega) (Nat.le_of_lt hfp_lt) (by omega)
          have h1' := hm_j (r + 1) (by omega) (by
              have := hprops.1; unfold arenaClauseSize at hwf; omega)
          have h2' := hm_j (r + 2) (by omega) (by
              have := hprops.1; unfold arenaClauseSize at hwf; omega)
          simpa [h1', h2'] using hs0
        · simpa [htail (r + 1) (by omega) (by omega), htail (r + 2) (by omega) (by omega)] using hs0
      watches := by rw [hvs'_ar, hvs'_wv, hvs'_ws]; exact hwat'
      reason_inv := fun idx hidx hne => by
        rw [hvs'_trl, hvs'_rsn] at hne ⊢
        have hri := hw.reason_inv idx hidx hne
        by_cases hb0 : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD
            0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
        · rw [ite_eq_left hb0] at hri ⊢; exact hri
        · rw [ite_eq_right hb0] at hri ⊢
          have hr1' : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat ∈
              arenaClauseRefs ar' h.arena_len.toNat := by rw [hrefs_k_eq]; exact hri.1
          rw [hvs'_ar]
          refine ⟨hr1', ?_, ?_⟩
          · rw [(hcl_k _ hr1').2.2.1]; exact hri.2.1
          · intro q hq; rw [(hcl_k _ hr1').2.2.2] at hq; exact hri.2.2 q hq
      reason_lit_mem := fun idx hidx hne hlg => by
        change ((vs.trail[idx]?.getD 0#32).toNat) ∈ arenaClauseLits ar'
          ((vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat)
        have hri := hw.reason_inv idx hidx hne; rw [ite_eq_right (fun h0 => h0 hlg)] at hri
        have hr1' : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat ∈
            arenaClauseRefs ar' h.arena_len.toNat := by rw [hrefs_k_eq]; exact hri.1
        rw [(hcl_k _ hr1').2.2.2]; exact hw.reason_lit_mem idx hidx hne hlg }
  have hnd' : ArenaVarsNodup h.arena_len.toNat ar' := fun r hr hng => by
    have hrk : r ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by rw [← hrefs_k_eq]; exact hr
    rw [(hcl_k r hr).2.2.1] at hng; rw [(hcl_k r hr).2.2.2]; exact hnd r hrk hng
  refine ⟨hfp_k', hc0.gw_le hfp_lt, hcmp', hrm', hw', hnd',
      fun _ hrmk idx hidx hlv hlg hge => ?_, ?_⟩
  · have hmk := hrmk idx hidx hlv hlg
    have hne : vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠
        0xFFFFFFFF#32 :=
      fun hff => by rw [hff] at hlg; simp at hlg
    have hri := hw.reason_inv idx hidx hne; rw [ite_eq_right (fun h0 => h0 hlg)] at hri
    have hlt : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat <
        h.arena_len.toNat := by have := (hw.arena.refs_wf _ hri.1).1; omega
    have hr_eq := htail _ hge hlt
    change (arenaHdr ar' _ &&& 0x00200000#32) ≠ 0#32
    unfold arenaHdr at hmk ⊢; rwa [hr_eq]
  · intro hdwl0 hdm0
    rw [hvs'_ar, hvs'_wv, hvs'_ws]
    refine sc_watchLargePairsOk_mono (hdwl0 hdm0) fun l hl pr hpr => ?_
    have hrk := ((hdwl0 hdm0 l hl).2 pr hpr).2.1
    have hwf := hw.arena.refs_wf _ hrk
    unfold arenaClauseSize at hwf
    have hrk' : pr.2.toNat ∈ arenaClauseRefs ar' h.arena_len.toNat := hrefs_k_eq ▸ hrk
    refine ⟨hrk', fun ho => ⟨?_, ho, fun hng => ?_⟩⟩
    · by_cases hlt : pr.2.toNat < fp
      · have hm_r := (hmatch _ hrk hlt).1
        rw [hm_r, Option.getD_some, (bv32_bit21_clear_pres _).1]
      · rw [htail _ (by omega) (by omega)]
    · by_cases hlt : pr.2.toNat < fp
      · have hm_j := (hmatch _ hrk hlt).2
        have hnp_fp := (hfwd0 fp (Nat.le_refl fp) _ (hbwd0 _ hrk (Nat.zero_le _) hlt)).2.2.2.2.2.2
        have hfit_r := hwf.2.2.1; have hsz_r := hwf.2.1
        have hprops := pre_arenaNextOff_lt_props (ar := vs.arena) (p := pr.2.toNat) (hi := fp)
          (alen := h.arena_len.toNat) (by omega) (Nat.le_of_lt hfp_lt) (by omega)
        exact ⟨hm_j _ (by omega) (by have := hprops.1; omega),
          hm_j _ (by omega) (by have := hprops.1; omega)⟩
      · exact ⟨htail _ (by omega) (by omega), htail _ (by omega) (by omega)⟩

/-- Loop invariant for clearing `PH_RSN` across `[0, fp)` in pre-sweep. -/
@[expose] public def PreSweepClrInv (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (fp : Nat) (cp : BitVec 64) (mL : Mem 64) : Prop :=
  cp.toNat ≤ fp ∧
  (∃ gw1, PreIrredChain vs.arena h.arena_len.toNat 0 cp.toNat gw1) ∧
  (∃ gw2, PreIrredChain vs.arena h.arena_len.toNat cp.toNat fp gw2) ∧
  (cp.toNat < fp → cp.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat) ∧
  ∃ arL : List (BitVec 32), arL.length = h.arena_cap.toNat ∧
    (∀ i, cp.toNat ≤ i → i < h.arena_len.toNat → arL[i]? = vs.arena[i]?) ∧
    (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat, r < cp.toNat →
      arL[r]? = some (vs.arena[r]?.getD 0#32 &&& ~~~0x00200000#32) ∧
      ∀ j, r < j → j < arenaNextOff vs.arena h.arena_len.toNat r → arL[j]? = vs.arena[j]?) ∧
    (∀ t < h.arena_len.toNat, vs.arena[t]? = some 0xFFFFFFFF#32 →
      arL[t]? = some 0xFFFFFFFF#32) ∧
    (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs (vs.set .arena arL) ⋆ R) mL

public theorem preSweep_clr_step {hp : BitVec 64} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {fp : Nat} {cp np0 : BitVec 64} {arL : List (BitVec 32)} {m' : Mem 64}
    (hb : DenseHdrBounds h) (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hfp_lt : fp < h.arena_len.toNat) (hcp_lt : cp.toNat < fp)
    {gw1 gw2 : Nat}
    (hc_done : PreIrredChain vs.arena h.arena_len.toNat 0 cp.toNat gw1)
    (hc_rem : PreIrredChain vs.arena h.arena_len.toNat cp.toNat fp gw2)
    (hcp_in : cp.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (harL_l : arL.length = h.arena_cap.toNat)
    (htailL : ∀ i, cp.toNat ≤ i → i < h.arena_len.toNat → arL[i]? = vs.arena[i]?)
    (hmatchL : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat, r < cp.toNat →
      arL[r]? = some (vs.arena[r]?.getD 0#32 &&& ~~~0x00200000#32) ∧
      ∀ j, r < j → j < arenaNextOff vs.arena h.arena_len.toNat r → arL[j]? = vs.arena[j]?)
    (hsentL : ∀ t < h.arena_len.toNat, vs.arena[t]? = some 0xFFFFFFFF#32 →
      arL[t]? = some 0xFFFFFFFF#32)
    {hdr : BitVec 32} (hhdr : hdr = arL[cp.toNat]'(by have := hb.arena_len_le; omega))
    (hnp0 : np0.toNat = arenaNextOff arL h.arena_len.toNat cp.toNat)
    (ar' : List (BitVec 32))
    (har' : ar' = if (hdr &&& 0x00200000#32) ≠ 0#32 then arL.set cp.toNat (hdr &&& ~~~0x00200000#32)
      else arL)
    (hm' : (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs (vs.set .arena ar') ⋆ R) m') :
    PreSweepClrInv hp h vs R fp np0 m' := by
  cases hc_rem with
  | empty => omega
  | @step _ _ _ hcp3 hfl hsz hp_np hfit htl =>
    have hcp_lt_al : cp.toNat < h.arena_len.toNat := by omega
    have hhdr_v : vs.arena[cp.toNat]? = some hdr := by
      rw [← htailL _ (Nat.le_refl _) hcp_lt_al, hhdr, List.getElem?_eq_getElem]
    have hprops := pre_arenaNextOff_lt_props (ar := vs.arena) (p := cp.toNat) (hi := fp)
      (alen := h.arena_len.toNat) hcp3 (Nat.le_of_lt hfp_lt) (by omega)
    have hnx_e : arenaNextOff arL h.arena_len.toNat cp.toNat =
        arenaNextOff vs.arena h.arena_len.toNat cp.toNat := by
      have h0' := htailL cp.toNat (Nat.le_refl _) hcp_lt_al
      have h2' := htailL (cp.toNat + 2) (by omega) (by omega)
      exact arenaNextOff_congr_block h0' h2' (fun i hi1 hi2 => htailL i (by omega) (by omega))
    have hnp_eq : np0.toNat = arenaNextOff vs.arena h.arena_len.toNat cp.toNat := hnp0.trans hnx_e
    have hc_done' : PreIrredChain vs.arena h.arena_len.toNat 0 np0.toNat
        (gw1 + if (vs.arena[cp.toNat]?.getD 0#32 &&& 0x00080000#32) ≠ 0#32 then
          3 + (vs.arena[cp.toNat + 2]?.getD 0#32).toNat else 0) :=
      hc_done.snoc_gw (by have := hprops.1; omega) hfl hsz (by omega) hnp_eq.symm rfl
    have har'_len : ar'.length = h.arena_cap.toNat := by
      rw [har']; split <;> simp [harL_l]
    have htail' : ∀ i, np0.toNat ≤ i → i < h.arena_len.toNat → ar'[i]? = vs.arena[i]? :=
      fun i hi1 hi2 => by
        rw [har']; split
        · rw [List.getElem?_set_ne (by omega)]; exact htailL i (by omega) hi2
        · exact htailL i (by omega) hi2
    have hsent' : ∀ t < h.arena_len.toNat, vs.arena[t]? = some 0xFFFFFFFF#32 →
        ar'[t]? = some 0xFFFFFFFF#32 := fun t ht hsome => by
      rw [har']; split
      · have hne : cp.toNat ≠ t := fun heq => by
          subst heq; rw [hsome, Option.getD_some] at hfl; simp at hfl
        rw [List.getElem?_set_ne hne]; exact hsentL t ht hsome
      · exact hsentL t ht hsome
    have hmatch' : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat, r < np0.toNat →
        ar'[r]? = some (vs.arena[r]?.getD 0#32 &&& ~~~0x00200000#32) ∧
        ∀ j, r < j → j < arenaNextOff vs.arena h.arena_len.toNat r → ar'[j]? = vs.arena[j]? := by
      intro r hr hr_lt
      rcases Nat.lt_trichotomy r cp.toNat with hlt | rfl | hgt
      · have hd := arenaScanRefs_disjoint hr hcp_in hlt
        obtain ⟨hm_r, hm_j⟩ := hmatchL r hr hlt
        refine ⟨?_, fun j hj1 hj2 => ?_⟩
        · rw [har']; split
          · rw [List.getElem?_set_ne (by omega)]; exact hm_r
          · exact hm_r
        · rw [har']; split
          · rw [List.getElem?_set_ne (by omega)]; exact hm_j j hj1 hj2
          · exact hm_j j hj1 hj2
      · refine ⟨?_, fun j hj1 hj2 => ?_⟩
        · rw [har']; split
          · rw [List.getElem?_set_self (by rw [harL_l]; have := hb.arena_len_le; omega)]
            rw [hhdr_v, Option.getD_some]
          · rename_i h0
            have h0' : (hdr &&& 0x00200000#32) = 0#32 := Classical.byContradiction h0
            have hid : hdr &&& ~~~0x00200000#32 = hdr := by
              calc hdr &&& ~~~0x00200000#32
                  = (hdr &&& ~~~0x00200000#32) ||| (hdr &&& 0x00200000#32) := by
                      rw [h0', BitVec.or_zero]
                _ = hdr &&& (~~~0x00200000#32 ||| 0x00200000#32) :=
                      (BitVec.and_or_distrib_left ..).symm
                _ = hdr := by
                      rw [show (~~~0x00200000#32 ||| 0x00200000#32 : BitVec 32) = 0xFFFFFFFF#32 by
                        decide]
                      exact BitVec.and_allOnes
            rw [htailL _ (Nat.le_refl _) hcp_lt_al, hhdr_v, Option.getD_some, hid]
        · rw [har']; split
          · rw [List.getElem?_set_ne (by omega)]; exact htailL j (by omega) (by omega)
          · exact htailL j (by omega) (by omega)
      · have hd := arenaScanRefs_disjoint hcp_in hr hgt; omega
    refine ⟨by omega, ⟨_, hc_done'⟩, ⟨_, by rw [hnp_eq]; exact htl⟩, fun hlt' => ?_,
      ar', har'_len, htail', hmatch', hsent', hm'⟩
    rw [hnp_eq] at hlt' ⊢
    have hor := arenaClauseRefs_next_mem ha hcp_in
    exact hor.resolve_left (by omega)

/-! ## 6. Sweep Loop & Watch-Slice Bridges -/

private theorem entailsClause_swap2 {F : List (List Nat)} {a b : Nat}
    (h : (cnfOfClauses F).EntailsClause (cnfClause [a, b])) :
    (cnfOfClauses F).EntailsClause (cnfClause [b, a]) := by
  rw [CNF.entails_clause_def] at h ⊢
  intro α hsat
  rw [clause_sat_cnfClause_iff]
  obtain ⟨l, hl, hls⟩ := (clause_sat_cnfClause_iff α [a, b]).mp (h α hsat)
  refine ⟨l, ?_, hls⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
  exact hl.symm

public theorem SweepReasonMapInv.skip {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr}
    {vs0 : ArrVals} {rsnsL arL : List (BitVec 32)} {src nsrc dst : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0)
    (hsrc_ref : src ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hnsrc : nsrc = arenaNextOff vs0.arena h0.arena_len.toNat src)
    (hskip : arenaClauseGarb vs0.arena src = true ∨ arenaClauseSize vs0.arena src < 3 ∨
      h0.arena_len.toNat < src + 3 + arenaClauseSize vs0.arena src)
    (hrm : SweepReasonMapInv F_cur h0.cur_vars.toNat h0.trail_end.toNat src dst
      vs0.trail vs0.reason vs0.arena rsnsL arL vs0.level vs0.values) :
    SweepReasonMapInv F_cur h0.cur_vars.toNat h0.trail_end.toNat nsrc dst
      vs0.trail vs0.reason vs0.arena rsnsL arL vs0.level vs0.values := by
  refine ⟨fun idx hidx => ?_, hrm.ff_pres⟩
  have h := hrm.map idx hidx; dsimp only at h ⊢
  let v := (vs0.trail[idx]?.getD 0#32).toNat / 2
  let r0 := vs0.reason[v]?.getD 0xFFFFFFFF#32
  change (if r0 = 0xFFFFFFFF#32 ∨ (r0 &&& 0x80000000#32) ≠ 0#32 then _ else _) at h ⊢
  split at h
  · rename_i hc1; simp only [hc1, ↓reduceIte]; exact h
  · rename_i hc1; simp only [hc1, ↓reduceIte]
    have hne : r0 ≠ 0xFFFFFFFF#32 := fun he => hc1 (Or.inl he)
    have hlg : (r0 &&& 0x80000000#32) = 0#32 :=
      Classical.byContradiction fun h0 => hc1 (Or.inr h0)
    have hri := hw0.reason_inv idx hidx hne; rw [ite_eq_right (fun h0 => h0 hlg)] at hri
    have hwf := hw0.arena.refs_wf r0.toNat hri.1
    split at h
    · have hb := arenaNextOff_bounds (ar := vs0.arena) (hw0.arena.refs_wf src hsrc_ref).1
      split; · exact h
      · dsimp only [r0, v] at *; omega
    · rename_i hge
      have hne_src : r0.toNat ≠ src := fun heq => by
        rw [heq] at hri hwf; rcases hskip with hg | h3 | hgt
        · rw [hri.2.1] at hg; cases hg
        · have := hwf.2.1; omega
        · have := hwf.2.2.1; have := hwf.2.2.2.1; omega
      have hdisj := arenaScanRefs_disjoint hsrc_ref hri.1
        (by change ¬ r0.toNat < src at hge; dsimp only [r0, v] at *; omega)
      split; · dsimp only [r0, v] at *; omega
      · exact h

private theorem rsn_ne_src_of_sat {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr}
    {vs0 : ArrVals} {start src old_sz : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0)
    (hrmk : ∀ idx < h0.trail_end.toNat,
      let v := (vs0.trail[idx]?.getD 0#32).toNat / 2
      let rsn := vs0.reason[v]?.getD 0xFFFFFFFF#32
      0 < (vs0.level[v]?.getD 0#32).toNat → (rsn &&& 0x80000000#32) = 0#32 →
      start ≤ rsn.toNat → (arenaHdr vs0.arena rsn.toNat &&& 0x00200000#32) ≠ 0#32)
    (hstart_src : start ≤ src) (hsrc_sz : arenaClauseSize vs0.arena src = old_sz)
    (hsrc_fit : src + 3 + old_sz ≤ h0.arena_len.toNat)
    (har_len : h0.arena_len.toNat ≤ vs0.arena.length)
    (hsat : (vs0.arena[src]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∨
      ∃ j < old_sz,
        let lit := vs0.arena[src + 3 + j]?.getD 0#32
        lit.toNat / 2 < h0.cur_vars.toNat ∧
        (vs0.level[lit.toNat / 2]?.getD 0#32).toNat = 0 ∧
        vs0.values[lit.toNat]?.getD 0#8 = 1#8)
    {idx : Nat} (hidx : idx < h0.trail_end.toNat)
    (hne : vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hlg : (vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
      0x80000000#32) = 0#32) :
    (vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat ≠ src := by
  intro heq
  have hlv : 0 < (vs0.level[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat :=
    Classical.byContradiction fun h0_not => by
      have hz : (vs0.level[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := by omega
      exact hne (hw0.level0_rsn_none idx hidx hz)
  have hmk := hrmk idx hidx hlv hlg (by omega)
  rw [heq] at hmk
  rcases hsat with hm0 | ⟨j, hj, hl_cv, hl_lvl, hl_val⟩
  · exact hmk hm0
  · let lit := vs0.arena[src + 3 + j]?.getD 0#32
    have hmem : lit.toNat ∈ arenaClauseLits vs0.arena src := by
      unfold arenaClauseLits; rw [hsrc_sz, List.mem_map]
      refine ⟨lit, List.mem_take_iff_getElem.mpr ⟨j, by rw [List.length_drop]; omega, ?_⟩, rfl⟩
      simp only [List.getElem_drop, lit]
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hri := hw0.reason_inv idx hidx hne; rw [ite_eq_right (fun h => h hlg), heq] at hri
    dsimp only [lit] at *
    rcases hri.2.2 _ hmem with hp_eq | ⟨_, hff⟩ | ⟨k, hk, hkeq, _⟩
    · have hveq := congrArg (· / 2) hp_eq; rw [hveq] at hl_lvl; omega
    · rw [hl_val] at hff; cases hff
    · have htr_neg : vs0.values[(vs0.arena[src + 3 + j]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8 :=
        (hw0.vals_neg_iff (vs0.arena[src + 3 + j]?.getD 0#32).toNat (by omega)).mpr
          (hkeq ▸ hw0.trail_vals_true k (by omega))
      rw [hl_val] at htr_neg; cases htr_neg

public theorem SweepReasonMapInv.skip_sat {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr}
    {vs0 : ArrVals} {rsnsL arL : List (BitVec 32)} {start src nsrc dst old_sz : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0)
    (hsrc_ref : src ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hnsrc : nsrc = arenaNextOff vs0.arena h0.arena_len.toNat src)
    (hrmk : ∀ idx < h0.trail_end.toNat,
      let v := (vs0.trail[idx]?.getD 0#32).toNat / 2
      let rsn := vs0.reason[v]?.getD 0xFFFFFFFF#32
      0 < (vs0.level[v]?.getD 0#32).toNat → (rsn &&& 0x80000000#32) = 0#32 →
      start ≤ rsn.toNat → (arenaHdr vs0.arena rsn.toNat &&& 0x00200000#32) ≠ 0#32)
    (hstart_src : start ≤ src) (hsrc_sz : arenaClauseSize vs0.arena src = old_sz)
    (hsrc_fit : src + 3 + old_sz ≤ h0.arena_len.toNat)
    (har_len : h0.arena_len.toNat ≤ vs0.arena.length)
    (hsat : (vs0.arena[src]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∨
      ∃ j < old_sz,
        let lit := vs0.arena[src + 3 + j]?.getD 0#32
        lit.toNat / 2 < h0.cur_vars.toNat ∧
        (vs0.level[lit.toNat / 2]?.getD 0#32).toNat = 0 ∧
        vs0.values[lit.toNat]?.getD 0#8 = 1#8)
    (hrm : SweepReasonMapInv F_cur h0.cur_vars.toNat h0.trail_end.toNat src dst
      vs0.trail vs0.reason vs0.arena rsnsL arL vs0.level vs0.values) :
    SweepReasonMapInv F_cur h0.cur_vars.toNat h0.trail_end.toNat nsrc dst
      vs0.trail vs0.reason vs0.arena rsnsL arL vs0.level vs0.values := by
  refine ⟨fun idx hidx => ?_, hrm.ff_pres⟩
  have h := hrm.map idx hidx; dsimp only at h ⊢
  let v := (vs0.trail[idx]?.getD 0#32).toNat / 2
  let r0 := vs0.reason[v]?.getD 0xFFFFFFFF#32
  change (if r0 = 0xFFFFFFFF#32 ∨ (r0 &&& 0x80000000#32) ≠ 0#32 then _ else _) at h ⊢
  split at h
  · rename_i hc1; simp only [hc1, ↓reduceIte]; exact h
  · rename_i hc1; simp only [hc1, ↓reduceIte]
    have hne : r0 ≠ 0xFFFFFFFF#32 := fun he => hc1 (Or.inl he)
    have hlg : (r0 &&& 0x80000000#32) = 0#32 :=
      Classical.byContradiction fun h0 => hc1 (Or.inr h0)
    have hri := hw0.reason_inv idx hidx hne; rw [ite_eq_right (fun h0 => h0 hlg)] at hri
    split at h
    · have hb := arenaNextOff_bounds (ar := vs0.arena) (hw0.arena.refs_wf src hsrc_ref).1
      split; · exact h
      · dsimp only [r0, v] at *; omega
    · rename_i hge
      have hne_src :=
          rsn_ne_src_of_sat hw0 hrmk hstart_src hsrc_sz hsrc_fit har_len hsat hidx hne hlg
      have hdisj := arenaScanRefs_disjoint hsrc_ref hri.1
        (by change ¬ r0.toNat < src at hge; dsimp only [r0, v] at *; omega)
      split; · dsimp only [r0, v] at *; omega
      · exact h

public theorem SweepReasonMapInv.bin_fold {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr}
    {vs0 : ArrVals} {rsnsL arL rsns' : List (BitVec 32)} {start src nsrc dst : Nat}
    {l0 l1 : BitVec 32}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0)
    (hnd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hsrc_ref : src ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hng_src : arenaClauseGarb vs0.arena src = false)
    (hnsrc : nsrc = arenaNextOff vs0.arena h0.arena_len.toNat src)
    (hsrc_lt8 : src < 0x80000000) (hstart_src : start ≤ src) (hdst_src : dst ≤ src)
    (hrmk : ∀ idx < h0.trail_end.toNat,
      let v := (vs0.trail[idx]?.getD 0#32).toNat / 2
      let rsn := vs0.reason[v]?.getD 0xFFFFFFFF#32
      0 < (vs0.level[v]?.getD 0#32).toNat → (rsn &&& 0x80000000#32) = 0#32 →
      start ≤ rsn.toNat → (arenaHdr vs0.arena rsn.toNat &&& 0x00200000#32) ≠ 0#32)
    (hl0_lt : l0.toNat < 2 * h0.cur_vars.toNat) (hl1_lt : l1.toNat < 2 * h0.cur_vars.toNat)
    (hcv_lt : h0.cur_vars.toNat < 2 ^ 30) (hrsL_len : h0.cur_vars.toNat ≤ rsnsL.length)
    (hsub01 : List.Sublist [l0.toNat, l1.toNat] (arenaClauseLits vs0.arena src))
    (hdrop : ∀ l ∈ arenaClauseLits vs0.arena src, l = l0.toNat ∨ l = l1.toNat ∨
      (l < 2 * h0.cur_vars.toNat ∧ (vs0.level[l / 2]?.getD 0#32).toNat = 0 ∧
        vs0.values[l]?.getD 0#8 = 0xFF#8))
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [l0.toNat, l1.toNat]))
    (hrsns_eq : rsns' =
      (if (vs0.arena[src]?.getD 0#32 &&& 0x00200000#32) = 0#32 then rsnsL
       else if l0.toNat / 2 < h0.cur_vars.toNat ∧
           (rsnsL[l0.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src then
         rsnsL.set (l0.toNat / 2) ((l1 &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
       else if l1.toNat / 2 < h0.cur_vars.toNat ∧
           (rsnsL[l1.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src then
         rsnsL.set (l1.toNat / 2) ((l0 &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
       else rsnsL))
    (hrm : SweepReasonMapInv F_cur h0.cur_vars.toNat h0.trail_end.toNat src dst
      vs0.trail vs0.reason vs0.arena rsnsL arL vs0.level vs0.values) :
    SweepReasonMapInv F_cur h0.cur_vars.toNat h0.trail_end.toNat nsrc dst
      vs0.trail vs0.reason vs0.arena rsns' arL vs0.level vs0.values := by
  have hvar_ne : l0.toNat / 2 ≠ l1.toNat / 2 := by
    have hnd_sub := (hsub01.map (· / 2)).nodup (hnd0 src hsrc_ref hng_src)
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
      List.nodup_nil] at hnd_sub
    exact hnd_sub.1
  have hb_src := (arenaNextOff_bounds (ar := vs0.arena) (hw0.arena.refs_wf src hsrc_ref).1).1
  have hff_notsrc : ∀ v < h0.cur_vars.toNat,
      vs0.reason[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 →
      (rsnsL[v]?.getD 0xFFFFFFFF#32).toNat ≠ src := fun v hv hff => by
    rw [hrm.ff_pres v hv hff]
    have hff_tn : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := rfl; omega
  have hrs_ff : ∀ v < h0.cur_vars.toNat, vs0.reason[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 →
      rsns'[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
    intro v hv hff
    have hns := hff_notsrc v hv hff
    rw [hrsns_eq]
    split
    · exact hrm.ff_pres v hv hff
    · split
      · rename_i hc; rw [List.getElem?_set_ne (fun he => hns (by rw [← he]; exact hc.2))]
        exact hrm.ff_pres v hv hff
      · split
        · rename_i hc; rw [List.getElem?_set_ne (fun he => hns (by rw [← he]; exact hc.2))]
          exact hrm.ff_pres v hv hff
        · exact hrm.ff_pres v hv hff
  refine ⟨fun idx hidx => ?_, hrs_ff⟩
  have h := hrm.map idx hidx; dsimp only at h ⊢
  let p := (vs0.trail[idx]?.getD 0#32).toNat
  let v := p / 2
  let r0 := vs0.reason[v]?.getD 0xFFFFFFFF#32
  have hv_lt : v < h0.cur_vars.toNat := by have := hw0.trail_lits_lt idx hidx; omega
  have hrs_same : (rsnsL[v]?.getD 0xFFFFFFFF#32).toNat ≠ src →
      rsns'[v]?.getD 0xFFFFFFFF#32 = rsnsL[v]?.getD 0xFFFFFFFF#32 := fun hne => by
    rw [hrsns_eq]
    split
    · rfl
    · split
      · rename_i hc; rw [List.getElem?_set_ne (fun he => hne (by rw [← he]; exact hc.2))]
      · split
        · rename_i hc; rw [List.getElem?_set_ne (fun he => hne (by rw [← he]; exact hc.2))]
        · rfl
  change (if r0 = 0xFFFFFFFF#32 ∨ (r0 &&& 0x80000000#32) ≠ 0#32 then _ else _) at h ⊢
  split at h
  · rename_i hc1; simp only [hc1, ↓reduceIte]
    have hns : (rsnsL[v]?.getD 0xFFFFFFFF#32).toNat ≠ src := by
      dsimp only [r0, v, p] at h hc1 ⊢; rw [h]; rcases hc1 with hff | hhi
      · rw [hff]; have hff_tn : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := rfl; omega
      · intro he; apply hhi; exact (bv32_lt_highbit_iff _).mp (by omega)
    rw [hrs_same hns]; exact h
  · rename_i hc1; simp only [hc1, ↓reduceIte]
    have hne : r0 ≠ 0xFFFFFFFF#32 := fun he => hc1 (Or.inl he)
    have hlg : (r0 &&& 0x80000000#32) = 0#32 :=
      Classical.byContradiction fun h0 => hc1 (Or.inr h0)
    have hri := hw0.reason_inv idx hidx hne; rw [ite_eq_right (fun h0 => h0 hlg)] at hri
    dsimp only [r0, v, p] at hc1 hne hlg h ⊢
    by_cases hlt : (vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD
        0xFFFFFFFF#32).toNat < src
    · rw [ite_eq_left hlt] at h
      have hlt_n : (vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD
          0xFFFFFFFF#32).toNat < nsrc := by
        rw [hnsrc]; omega
      rw [ite_eq_left hlt_n]
      have hns : (rsnsL[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat ≠
          src := by
        by_cases hbin : (rsnsL[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
            0x80000000#32) ≠ 0#32
        · intro he; apply hbin; exact (bv32_lt_highbit_iff _).mp (by omega)
        · rw [ite_eq_right hbin] at h; omega
      rw [hrs_same hns]; exact h
    · rw [ite_eq_right hlt] at h
      by_cases hreq : (vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD
          0xFFFFFFFF#32).toNat = src
      · have hlt_n : (vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD
          0xFFFFFFFF#32).toNat < nsrc := by
          rw [hnsrc, hreq]; omega
        rw [ite_eq_left hlt_n]
        have hlv : 0 < (vs0.level[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat :=
          Classical.byContradiction fun h0_n => by
            have hz : (vs0.level[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 :=
                by omega
            exact hne (hw0.level0_rsn_none idx hidx hz)
        have hmk := hrmk idx hidx hlv hlg (by omega)
        have hm_ar : (vs0.arena[src]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 := by
          change (arenaHdr vs0.arena src &&& 0x00200000#32) ≠ 0#32
          rw [← hreq]; exact hmk
        have hmem_p : (vs0.trail[idx]?.getD 0#32).toNat ∈ arenaClauseLits vs0.arena src := by
          rw [← hreq]; exact hw0.reason_lit_mem idx hidx hne hlg
        have hp_01 : (vs0.trail[idx]?.getD 0#32).toNat = l0.toNat ∨
            (vs0.trail[idx]?.getD 0#32).toNat = l1.toNat := by
          rcases hdrop _ hmem_p with h0p | h1p | ⟨_, hlv0, _⟩
          · exact Or.inl h0p
          · exact Or.inr h1p
          · exact absurd hlv0 (by omega)
        have hL_src : (rsnsL[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat =
            src := by
          rw [h, hreq]
        have hfold_props : ∀ (b : BitVec 32), b.toNat < 2 * h0.cur_vars.toNat →
            b.toNat ∈ arenaClauseLits vs0.arena src →
            b.toNat / 2 ≠ (vs0.trail[idx]?.getD 0#32).toNat / 2 →
            let rv := (b &&& 0x7FFFFFFF#32) ||| 0x80000000#32
            (rv &&& 0x80000000#32) ≠ 0#32 ∧ rv ≠ 0xFFFFFFFF#32 ∧
            (rv &&& 0x7FFFFFFF#32).toNat = b.toNat ∧
            (((vs0.level[b.toNat / 2]?.getD 0#32).toNat = 0 ∧
                vs0.values[b.toNat]?.getD 0#8 = 0xFF#8) ∨
              ∃ k < idx, (vs0.trail[k]?.getD 0#32).toNat = b.toNat ^^^ 1 ∧
                (vs0.level[b.toNat / 2]?.getD 0#32).toNat ≤
                  (vs0.level[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat) := by
          intro b hb_lt hb_mem hbv
          have hb_31 : b.toNat < 2 ^ 31 := by omega
          have h1 : (((b &&& 0x7FFFFFFF#32) ||| 0x80000000#32) &&& 0x80000000#32) ≠ 0#32 := by
            intro hf
            have hb31 := congrArg (·.getLsbD 31) hf
            have hrb : (((b &&& 0x7FFFFFFF#32) ||| 0x80000000#32) &&& 0x80000000#32).getLsbD 31 =
                true := by
              simp
            rw [hrb] at hb31
            exact absurd hb31 (by decide)
          have h3_bv : ((b &&& 0x7FFFFFFF#32) ||| 0x80000000#32) &&& 0x7FFFFFFF#32 = b := by
            rw [BitVec.and_or_distrib_right,
              show (0x80000000#32 &&& 0x7FFFFFFF#32 : BitVec 32) = 0#32 by decide,
              BitVec.or_zero, BitVec.and_assoc,
              show (0x7FFFFFFF#32 &&& 0x7FFFFFFF#32 : BitVec 32) = 0x7FFFFFFF#32 by decide]
            refine BitVec.eq_of_toNat_eq ?_
            rw [BitVec.toNat_and, show (0x7FFFFFFF#32 : BitVec 32).toNat = 2 ^ 31 - 1 by decide,
              Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb_31]
          have h3 : (((b &&& 0x7FFFFFFF#32) ||| 0x80000000#32) &&& 0x7FFFFFFF#32).toNat =
              b.toNat := congrArg BitVec.toNat h3_bv
          have h2 : ((b &&& 0x7FFFFFFF#32) ||| 0x80000000#32) ≠ 0xFFFFFFFF#32 := fun hf => by
            have := congrArg (fun x => (x &&& 0x7FFFFFFF#32).toNat) hf
            rw [h3] at this
            have hm_eq : (0xFFFFFFFF#32 &&& 0x7FFFFFFF#32).toNat = 2 ^ 31 - 1 := by decide
            omega
          have hri' := hri; rw [hreq] at hri'
          rcases hri'.2.2 b.toNat hb_mem with hbp | h4a | h4b
          · exact absurd (by rw [hbp]) hbv
          · exact ⟨h1, h2, h3, Or.inl ⟨h4a.1, h4a.2⟩⟩
          · exact ⟨h1, h2, h3, Or.inr h4b⟩
        rcases hp_01 with hp0 | hp1
        · have hv0 : (vs0.trail[idx]?.getD 0#32).toNat / 2 = l0.toNat / 2 := by rw [← hp0]
          have hrs'_v : rsns'[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
              ((l1 &&& 0x7FFFFFFF#32) ||| 0x80000000#32) := by
            rw [hrsns_eq, ite_eq_right hm_ar, ite_eq_left ⟨by omega, by rw [← hv0]; exact hL_src⟩]
            rw [hv0, List.getElem?_set_self (by omega), Option.getD_some]
          rw [hrs'_v]
          have hfp := hfold_props l1 hl1_lt (hsub01.mem (by simp)) (by rw [hv0]; exact hvar_ne.symm)
          rw [ite_eq_left hfp.1]
          exact ⟨hfp.2.1, by rw [hfp.2.2.1]; exact hl1_lt,
            by rw [hfp.2.2.1, hp0]; exact hent,
            by rw [hfp.2.2.1]; exact hfp.2.2.2⟩
        · have hv1 : (vs0.trail[idx]?.getD 0#32).toNat / 2 = l1.toNat / 2 := by rw [← hp1]
          have hl0_not_src : (rsnsL[l0.toNat / 2]?.getD 0xFFFFFFFF#32).toNat ≠ src := by
            intro hl0_src
            have hri' := hri; rw [hreq] at hri'
            rcases hri'.2.2 l0.toNat (hsub01.mem (by simp)) with h0p | ⟨hl0_z, hl0_f⟩ |
                ⟨k, hk, hkeq, _⟩
            · exact hvar_ne (by rw [h0p, ← hp1])
            · have hl0_t : vs0.values[l0.toNat ^^^ 1]?.getD 0#8 = 1#8 :=
                (hw0.vals_neg_iff l0.toNat hl0_lt).mp hl0_f
              have hxd := nat_xor1_div2 l0.toNat
              have hl0_ff := hw0.vals_level0_rsn_none (l0.toNat ^^^ 1) (by omega) hl0_t
                (by rw [hxd]; exact hl0_z)
              rw [hxd] at hl0_ff
              exact hff_notsrc (l0.toNat / 2) (by omega) hl0_ff hl0_src
            · have hk_lt : k < h0.trail_end.toNat := by omega
              have hvk : (vs0.trail[k]?.getD 0#32).toNat / 2 = l0.toNat / 2 := by
                rw [hkeq, nat_xor1_div2]
              have hm_k := hrm.map k hk_lt; dsimp only at hm_k; rw [hvk] at hm_k
              let rk := vs0.reason[l0.toNat / 2]?.getD 0xFFFFFFFF#32
              by_cases hck : rk = 0xFFFFFFFF#32 ∨ (rk &&& 0x80000000#32) ≠ 0#32
              · rw [ite_eq_left hck] at hm_k
                dsimp only [rk] at hck hm_k
                rw [hm_k] at hl0_src
                rcases hck with hff | hhi
                · rw [hff] at hl0_src
                  have hff_tn : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := rfl; omega
                · exact hhi ((bv32_lt_highbit_iff _).mp (by omega))
              · rw [ite_eq_right hck] at hm_k
                dsimp only [rk] at hck hm_k
                by_cases hltk : (vs0.reason[l0.toNat / 2]?.getD 0xFFFFFFFF#32).toNat < src
                · rw [ite_eq_left hltk] at hm_k
                  by_cases hbin : (rsnsL[l0.toNat / 2]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
                  · exact hbin ((bv32_lt_highbit_iff _).mp (by omega))
                  · rw [ite_eq_right hbin] at hm_k; omega
                · rw [ite_eq_right hltk] at hm_k
                  have hrk_s : vs0.reason[l0.toNat / 2]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 src :=
                    BitVec.eq_of_toNat_eq (by rw [← hm_k, hl0_src, bv32_ofNat_toNat (by omega)])
                  have hr0_s : vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD
                      0xFFFFFFFF#32 = BitVec.ofNat 32 src := BitVec.eq_of_toNat_eq (by
                    rw [hreq, bv32_ofNat_toNat (by omega)])
                  have heq_ki := coreWitnessInv_reason_unique hw0 hk_lt hidx hsrc_lt8
                    (by rw [hvk]; exact hrk_s) hr0_s
                  omega
          have hrs'_v : rsns'[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
              ((l0 &&& 0x7FFFFFFF#32) ||| 0x80000000#32) := by
            rw [hrsns_eq, ite_eq_right hm_ar, ite_eq_right (fun h0 => hl0_not_src h0.2),
              ite_eq_left ⟨by omega, by rw [← hv1]; exact hL_src⟩]
            rw [hv1, List.getElem?_set_self (by omega), Option.getD_some]
          rw [hrs'_v]
          have hfp := hfold_props l0 hl0_lt (hsub01.mem (by simp)) (by rw [hv1]; exact hvar_ne)
          rw [ite_eq_left hfp.1]
          exact ⟨hfp.2.1, by rw [hfp.2.2.1]; exact hl0_lt,
            by rw [hfp.2.2.1, hp1]; exact entailsClause_swap2 hent,
            by rw [hfp.2.2.1]; exact hfp.2.2.2⟩
      · have hdisj := arenaScanRefs_disjoint hsrc_ref hri.1 (by omega)
        have hb_r0 := (arenaNextOff_bounds (ar := vs0.arena) (hw0.arena.refs_wf _ hri.1).1).1
        have hge_n : ¬ (vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD
            0xFFFFFFFF#32).toNat <
            nsrc := by omega
        rw [ite_eq_right hge_n]
        have hns : (rsnsL[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat ≠
            src := by
          rw [h]; exact hreq
        rw [hrs_same hns]; exact h

public theorem SweepReasonMapInv.keep_step {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 : FullHdr} {vs0 : ArrVals} {rsnsL arL ar' rsns' : List (BitVec 32)}
    {src nsrc dst new_sz : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0)
    (hsrc_ref : src ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hnsrc : nsrc = arenaNextOff vs0.arena h0.arena_len.toNat src)
    (hdst_le_src : dst ≤ src) (hsrc_lt8 : src < 0x80000000)
    (hrm : SweepReasonMapInv F_cur h0.cur_vars.toNat h0.trail_end.toNat src dst
      vs0.trail vs0.reason vs0.arena rsnsL arL vs0.level vs0.values)
    (hdrop : ∀ l ∈ arenaClauseLits vs0.arena src,
      l ∈ arenaClauseLits ar' dst ∨
      (l < 2 * h0.cur_vars.toNat ∧ (vs0.level[l / 2]?.getD 0#32).toNat = 0 ∧
        vs0.values[l]?.getD 0#8 = 0xFF#8))
    (happend :
      arenaClauseRefs ar' (dst + 3 + new_sz) = arenaClauseRefs arL dst ++ [dst] ∧
      (∀ r ∈ arenaClauseRefs arL dst,
        arenaClauseGarb ar' r = arenaClauseGarb arL r ∧
        arenaClauseLits ar' r = arenaClauseLits arL r) ∧
      arenaClauseGarb ar' dst = false ∧
      List.Sublist (arenaClauseLits ar' dst) (arenaClauseLits vs0.arena src))
    (hrsns_other : ∀ idx < h0.trail_end.toNat,
      vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠ BitVec.ofNat 32 src →
      rsns'[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
        rsnsL[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32)
    (hrsns_ff : ∀ v < h0.cur_vars.toNat,
      rsnsL[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 →
      rsns'[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hrsns_src : ∀ idx < h0.trail_end.toNat,
      vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 src →
      rsns'[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 dst) :
    SweepReasonMapInv F_cur h0.cur_vars.toNat h0.trail_end.toNat nsrc (dst + 3 + new_sz)
      vs0.trail vs0.reason vs0.arena rsns' ar' vs0.level vs0.values := by
  refine ⟨fun idx hidx => ?_, fun v hv hff => hrsns_ff v hv (hrm.ff_pres v hv hff)⟩
  have h := hrm.map idx hidx; dsimp only at h ⊢
  have ho := hrsns_other idx hidx
  have hs := hrsns_src idx hidx
  generalize hr0_def : vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = r0
    at h ho hs ⊢
  by_cases hc1 : r0 = 0xFFFFFFFF#32 ∨ (r0 &&& 0x80000000#32) ≠ 0#32
  · rw [ite_eq_left hc1] at h ⊢
    have hne_s : r0 ≠ BitVec.ofNat 32 src := fun heq => by
      rcases hc1 with hff | hhi
      · rw [hff] at heq; have := congrArg BitVec.toNat heq
        rw [bv32_ofNat_toNat (by omega)] at this; simp at this; omega
      · rw [heq] at hhi
        exact hhi ((bv32_lt_highbit_iff _).mp (by rw [bv32_ofNat_toNat (by omega)]; exact hsrc_lt8))
    rw [ho hne_s]; exact h
  · rw [ite_eq_right hc1] at h ⊢
    have hne : r0 ≠ 0xFFFFFFFF#32 := fun he => hc1 (Or.inl he)
    have hlg : (r0 &&& 0x80000000#32) = 0#32 :=
      Classical.byContradiction fun h0 => hc1 (Or.inr h0)
    have hri := hw0.reason_inv idx hidx (by rwa [hr0_def])
    rw [ite_eq_right (fun h0 => h0 (by rwa [hr0_def])), hr0_def] at hri
    have hb := arenaNextOff_bounds (ar := vs0.arena) (hw0.arena.refs_wf src hsrc_ref).1
    by_cases hlt_src : r0.toNat < src
    · rw [ite_eq_left hlt_src] at h
      have hlt_nsrc : r0.toNat < nsrc := by rw [hnsrc]; omega
      rw [ite_eq_left hlt_nsrc]
      have hne_s : r0 ≠ BitVec.ofNat 32 src := fun heq => by
        have := congrArg BitVec.toNat heq; rw [bv32_ofNat_toNat (by omega)] at this; omega
      rw [ho hne_s]
      by_cases hbin : (rsnsL[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
          0x80000000#32) ≠ 0#32
      · rw [ite_eq_left hbin] at h ⊢; exact h
      · rw [ite_eq_right hbin] at h ⊢
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
        obtain ⟨hrefs', hhold', _, _⟩ := happend
        exact ⟨by omega, h2, h3, h4, by rw [hrefs', List.mem_append]; exact Or.inl h5,
          (hhold' _ h5).1.trans h6, fun q hq => h7 q ((hhold' _ h5).2 ▸ hq),
          (hhold' _ h5).2 ▸ h8⟩
    · by_cases hreq : r0.toNat = src
      · have hr_bv : r0 = BitVec.ofNat 32 src :=
          BitVec.eq_of_toNat_eq (by rw [hreq, bv32_ofNat_toNat (by omega)])
        have hlt_nsrc : r0.toNat < nsrc := by rw [hnsrc, hreq]; omega
        rw [ite_eq_left hlt_nsrc, hs hr_bv]
        have hdst_bv : (BitVec.ofNat 32 dst).toNat = dst := bv32_ofNat_toNat (by omega)
        have hdst_lt8 : (BitVec.ofNat 32 dst &&& 0x80000000#32) = 0#32 :=
          (bv32_lt_highbit_iff _).mp (by rw [hdst_bv]; omega)
        rw [ite_eq_right (fun h0 => h0 hdst_lt8)]
        have hdst_ne : BitVec.ofNat 32 dst ≠ 0xFFFFFFFF#32 := fun he => by
          have := congrArg BitVec.toNat he; rw [hdst_bv] at this; simp at this; omega
        obtain ⟨hrefs', _, hng_d, hsub_d⟩ := happend
        have hmem_p : (vs0.trail[idx]?.getD 0#32).toNat ∈ arenaClauseLits vs0.arena src := by
          have hm := hw0.reason_lit_mem idx hidx (by rwa [hr0_def]) (by rwa [hr0_def])
          rwa [hr0_def, hreq] at hm
        have hmem_dst : (vs0.trail[idx]?.getD 0#32).toNat ∈ arenaClauseLits ar' dst := by
          rcases hdrop _ hmem_p with hkeep | ⟨_, _, hff⟩
          · exact hkeep
          · have htr := hw0.trail_vals_true idx hidx; rw [htr] at hff; cases hff
        exact ⟨by omega, by omega, hdst_ne, hdst_lt8,
          by rw [hdst_bv, hrefs', List.mem_append, List.mem_singleton]; exact Or.inr rfl,
          by rw [hdst_bv]; exact hng_d,
          fun q hq => by rw [hdst_bv] at hq; rw [hreq]; exact hsub_d.mem hq,
          by rw [hdst_bv]; exact hmem_dst⟩
      · have hdisj := arenaScanRefs_disjoint hsrc_ref hri.1 (by omega)
        have hge_nsrc : ¬ (r0.toNat < nsrc) := by rw [hnsrc]; omega
        rw [ite_eq_right hlt_src] at h; rw [ite_eq_right hge_nsrc]
        have hne_s : r0 ≠ BitVec.ofNat 32 src := fun heq => hreq (by
          have := congrArg BitVec.toNat heq; rwa [bv32_ofNat_toNat (by omega)] at this)
        rw [ho hne_s]; exact h

public theorem watchSliceLtOk_to_watch {keep : Nat} {F_cur : List (List Nat)}
    {cv al : Nat} {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : WatchSliceLtOk keep F_cur cv al ar wstk lit p rem) :
    WatchSliceOk F_cur cv al ar wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin hp hf hne hlt' hent _ ih => exact .bin hp hf hne hlt' hent ih
  | large hp hp1 hf hlt8 _ href _ ih => exact .large hp hp1 hf hlt8 href ih

public theorem watchSliceLtOk_to_dense {F_cur : List (List Nat)}
    {cv al : Nat} {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : WatchSliceLtOk 0 F_cur cv al ar wstk lit p rem) :
    DenseWatchSliceOk F_cur cv al ar wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin hp hf hne hlt' hent _ ih => exact .bin hp hf hne hlt' hent ih
  | large _ _ _ _ hlt' => exact absurd hlt' (Nat.not_lt_zero _)

public theorem watchSliceLtOk_relocate {keep : Nat} {F_cur : List (List Nat)}
    {cv al al' : Nat} {ar ar' wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat}
    (hkeep : ∀ r ∈ arenaClauseRefs ar al, r < keep → r ∈ arenaClauseRefs ar' al')
    (hw : ∀ j < rem, wstk'[p' + j]? = wstk[p + j]?)
    (h : WatchSliceLtOk keep F_cur cv al ar wstk lit p rem) :
    WatchSliceLtOk keep F_cur cv al' ar' wstk' lit p' rem := by
  induction h generalizing p' with
  | empty => exact .empty
  | @bin p rem w0 hp hf hne hlt hent _ ih =>
    exact .bin (by simpa using (hw 0 (by omega)).trans hp) hf hne hlt hent
      (ih (p' := p' + 1) fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 1) (by omega))
  | @large p rem w0 cref hp hp1 hf hlt8 hlt' href _ ih =>
    exact .large (by simpa using (hw 0 (by omega)).trans hp)
      (by simpa [Nat.add_assoc] using (hw 1 (by omega)).trans hp1)
      hf hlt8 hlt' (hkeep _ href hlt')
      (ih (p' := p' + 2) fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 2) (by omega))

public theorem watchSliceLtOk_of_binOnly {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : BinOnlyWatchSliceOk F_cur cv wstk lit p rem) :
    WatchSliceLtOk 0 F_cur cv al ar wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin hp hf hne hlt hent _ ih => exact .bin hp hf hne hlt hent ih

public theorem modeWatchesInv_of_watchSliceLtOk {keep dst : Nat} {F_cur : List (List Nat)}
    {cv al wl : Nat} {dm : BitVec 64} {ar wvec wstk : List (BitVec 32)}
    (hdk : 0 < keep → dm = 0#64)
    (hlt : ∀ l < 2 * cv, WatchSliceLtOk keep F_cur cv al ar wstk l (watchOff wvec l)
      (watchSize wvec l))
    (hlay : WatchStackLayout cv wl wvec wstk)
    (hkeep : ∀ r ∈ arenaClauseRefs ar al, r < keep → r ∈ arenaClauseRefs ar dst) :
    ModeWatchesInv F_cur cv dst wl dm ar wvec wstk := by
  unfold ModeWatchesInv; split
  · exact ⟨hlay, fun l hl =>
      watchSliceLtOk_to_watch (watchSliceLtOk_relocate hkeep (fun _ _ => rfl) (hlt l hl))⟩
  · rename_i hne
    have hkz : keep = 0 := Classical.byContradiction fun hp => hne (hdk (Nat.pos_of_ne_zero hp))
    subst hkz
    exact ⟨hlay, fun l hl =>
      watchSliceLtOk_to_dense (watchSliceLtOk_relocate hkeep (fun _ _ => rfl) (hlt l hl))⟩

public theorem SweepReasonMapInv.toCoreWitnessInvLt {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {keep dst : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0)
    (ha' : ArenaClausesInv F_cur hL.cur_vars.toNat dst vsL.arena)
    (hsrch : Arena.arenaLargeSrchOk (arenaClauseRefs vsL.arena dst) vsL.arena)
    (hdk : 0 < keep → hL.dense_mode = 0#64)
    (hlay : WatchStackLayout hL.cur_vars.toNat hL.wlen.toNat vsL.watch_vec vsL.watch_stk)
    (hlt : ∀ l < 2 * hL.cur_vars.toNat,
      WatchSliceLtOk keep F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk l
        (watchOff vsL.watch_vec l) (watchSize vsL.watch_vec l))
    (hkeep : ∀ r ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat, r < keep →
      r ∈ arenaClauseRefs vsL.arena dst)
    (hvals : vsL.values = vs0.values) (hlvl : vsL.level = vs0.level)
    (htrl : vsL.trail = vs0.trail) (htp : vsL.trail_pos = vs0.trail_pos)
    (hte : hL.trail_end = h0.trail_end) (hcl : hL.cur_level = h0.cur_level)
    (hcv : hL.cur_vars = h0.cur_vars) (hft : vsL.frame_trail = vs0.frame_trail)
    (hinc : hL.inconsistent = h0.inconsistent)
    (hrm : SweepReasonMapInv F_cur h0.cur_vars.toNat h0.trail_end.toNat h0.arena_len.toNat dst
      vs0.trail vs0.reason vs0.arena vsL.reason vsL.arena vs0.level vs0.values)
    (hdst_lt : dst < 2 ^ 64) :
    CoreWitnessInv F0 F_cur (hL.set_arena_len (BitVec.ofNat 64 dst)) vsL := by
  have hdst_eq : (BitVec.ofNat 64 dst).toNat = dst := Nat.mod_eq_of_lt hdst_lt
  have hwat : ModeWatchesInv F_cur hL.cur_vars.toNat dst hL.wlen.toNat hL.dense_mode
      vsL.arena vsL.watch_vec vsL.watch_stk :=
    modeWatchesInv_of_watchSliceLtOk hdk hlt hlay hkeep
  refine {
    ext_sound := by
      change ExtUnsatSound F0 hL.cur_vars.toNat F_cur; rw [hcv]; exact hw0.ext_sound
    inconsistent_sound := fun hi => hw0.inconsistent_sound (by
      change hL.inconsistent ≠ 0#64 at hi; rw [hinc] at hi; exact hi)
    arena := by
      change ArenaClausesInv F_cur hL.cur_vars.toNat (BitVec.ofNat 64 dst).toNat vsL.arena
      rw [hdst_eq]; exact ha'
    srch_ok := by
      change Arena.arenaLargeSrchOk
        (arenaClauseRefs vsL.arena (BitVec.ofNat 64 dst).toNat) vsL.arena
      rw [hdst_eq]; exact hsrch
    watches := by
      change ModeWatchesInv F_cur hL.cur_vars.toNat (BitVec.ofNat 64 dst).toNat
        hL.wlen.toNat hL.dense_mode vsL.arena vsL.watch_vec vsL.watch_stk
      rw [hdst_eq]; exact hwat
    cur_level_le := by
      change hL.cur_level.toNat ≤ hL.trail_end.toNat; rw [hcl, hte]; exact hw0.cur_level_le
    trail_lits_lt := fun i hi => by
      simp only [FullHdr.set_arena_len, hte, htrl, hcv] at hi ⊢; exact hw0.trail_lits_lt i hi
    trail_vars_nodup := fun i j hi hj hveq => by
      simp only [FullHdr.set_arena_len, hte, htrl] at hi hj hveq ⊢
      exact hw0.trail_vars_nodup i j hi hj hveq
    vals_domain := fun l hl => by
      simp only [FullHdr.set_arena_len, hcv, hvals] at hl ⊢; exact hw0.vals_domain l hl
    vals_neg_iff := fun l hl => by
      simp only [FullHdr.set_arena_len, hcv, hvals] at hl ⊢; exact hw0.vals_neg_iff l hl
    trail_vals_true := fun i hi => by
      simp only [FullHdr.set_arena_len, hte, htrl, hvals] at hi ⊢; exact hw0.trail_vals_true i hi
    vals_pos_on_trail := fun l hl hv hlv => by
      simp only [FullHdr.set_arena_len, hcv, hvals, hlvl, hte, htrl] at hl hv hlv ⊢
      exact hw0.vals_pos_on_trail l hl hv hlv
    vals_lvl_le := fun l hl hv => by
      simp only [FullHdr.set_arena_len, hcv, hvals, hlvl, hcl] at hl hv ⊢
      exact hw0.vals_lvl_le l hl hv
    dec_earliest := fun i j hi hj hlv hdec => by
      simp only [FullHdr.set_arena_len, hte, hlvl, htrl] at hi hj hlv hdec ⊢
      have h_map := hrm.map j hj; dsimp only at h_map
      have hr0_ff : vs0.reason[(vs0.trail[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
          0xFFFFFFFF#32 := by
        by_cases hc1 : vs0.reason[(vs0.trail[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
            0xFFFFFFFF#32 ∨ (vs0.reason[(vs0.trail[j]?.getD 0#32).toNat / 2]?.getD
              0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
        · rw [ite_eq_left hc1] at h_map; exact h_map.symm.trans hdec.2
        · have hne : vs0.reason[(vs0.trail[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠
              0xFFFFFFFF#32 := fun h => hc1 (Or.inl h)
          have hlg := Classical.byContradiction fun h => hc1 (Or.inr h)
          have hri := hw0.reason_inv j hj hne; rw [ite_eq_right (fun h => h hlg)] at hri
          have hlt' : (vs0.reason[(vs0.trail[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat <
              h0.arena_len.toNat := by have := (hw0.arena.refs_wf _ hri.1).1; omega
          rw [ite_eq_right hc1, ite_eq_left hlt'] at h_map
          by_cases hbin : (vsL.reason[(vs0.trail[j]?.getD 0#32).toNat / 2]?.getD
              0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
          · rw [ite_eq_left hbin] at h_map; exact absurd hdec.2 h_map.1
          · rw [ite_eq_right hbin] at h_map; exact absurd hdec.2 h_map.2.2.1
      exact hw0.dec_earliest i j hi hj hlv ⟨hdec.1, hr0_ff⟩
    levels_inhabited := fun L h1 h2 => by
      simp only [FullHdr.set_arena_len, hcl, hte, hlvl, htrl] at h2 ⊢
      exact hw0.levels_inhabited L h1 h2
    vals_level0_sound := fun l hl hv hz => by
      simp only [FullHdr.set_arena_len, hcv, hvals, hlvl] at hl hv hz ⊢
      exact hw0.vals_level0_sound l hl hv hz
    trail_pos_inv := fun i hi => by
      simp only [FullHdr.set_arena_len, hte, htp, htrl] at hi ⊢; exact hw0.trail_pos_inv i hi
    vals_level0_rsn_none := fun l hl hv hz => by
      simp only [FullHdr.set_arena_len, hcv, hvals, hlvl] at hl hv hz ⊢
      exact hrm.ff_pres (l / 2) (by omega) (hw0.vals_level0_rsn_none l hl hv hz)
    frame_trail_lt := fun L hL => by
      simp only [FullHdr.set_arena_len, hcl, hft, hte] at hL ⊢; exact hw0.frame_trail_lt L hL
    frame_trail_mono := fun L1 L2 h1 h2 => by
      simp only [FullHdr.set_arena_len, hcl, hft] at h2 ⊢; exact hw0.frame_trail_mono L1 L2 h1 h2
    frame_trail_before_lt := fun L h1 h2 i hi => by
      simp only [FullHdr.set_arena_len, hcl, hft, hlvl, htrl] at h2 hi ⊢
      exact hw0.frame_trail_before_lt L h1 h2 i hi
    reason_inv := fun idx hidx hne => by
      simp only [FullHdr.set_arena_len, hte, htrl, hlvl, hcv, hdst_eq, hvals] at hidx hne ⊢
      have h_map := hrm.map idx hidx; dsimp only at h_map
      by_cases hc1 : vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
          0xFFFFFFFF#32 ∨ (vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD
            0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
      · rw [ite_eq_left hc1] at h_map
        rw [h_map] at hne ⊢
        have hri := hw0.reason_inv idx hidx hne
        rcases hc1 with hff | hhi
        · exact absurd hff hne
        · simpa [hhi] using hri
      · rw [ite_eq_right hc1] at h_map
        have hne0 : vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠
            0xFFFFFFFF#32 := fun h => hc1 (Or.inl h)
        have hlg0 := Classical.byContradiction fun h => hc1 (Or.inr h)
        have hri := hw0.reason_inv idx hidx hne0; rw [ite_eq_right (fun h => h hlg0)] at hri
        have hlt' : (vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat <
            h0.arena_len.toNat := by have := (hw0.arena.refs_wf _ hri.1).1; omega
        rw [ite_eq_left hlt'] at h_map
        by_cases hbin : (vsL.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD
            0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
        · rw [ite_eq_left hbin] at h_map ⊢
          exact ⟨h_map.2.1, h_map.2.2.1, h_map.2.2.2⟩
        · rw [ite_eq_right hbin] at h_map ⊢
          obtain ⟨_, _, _, _, hrefL, hngL, hsubL, _⟩ := h_map
          exact ⟨hrefL, hngL, fun q hq => hri.2.2 q (hsubL q hq)⟩
    reason_lit_mem := fun idx hidx hne hlg => by
      simp only [FullHdr.set_arena_len, hte, htrl] at hidx hne hlg ⊢
      have h_map := hrm.map idx hidx; dsimp only at h_map
      by_cases hc1 : vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
          0xFFFFFFFF#32 ∨ (vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD
            0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
      · rw [ite_eq_left hc1] at h_map; rw [h_map] at hne hlg
        rcases hc1 with hff | hhi; exact absurd hff hne; exact absurd hlg hhi
      · rw [ite_eq_right hc1] at h_map
        have hne0 : vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠
            0xFFFFFFFF#32 := fun h => hc1 (Or.inl h)
        have hlg0 := Classical.byContradiction fun h => hc1 (Or.inr h)
        have hri := hw0.reason_inv idx hidx hne0; rw [ite_eq_right (fun h => h hlg0)] at hri
        have hlt' : (vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat <
            h0.arena_len.toNat := by have := (hw0.arena.refs_wf _ hri.1).1; omega
        rw [ite_eq_left hlt', ite_eq_right (fun h => h hlg)] at h_map
        exact h_map.2.2.2.2.2.2.2 }

/-- Header & untouched-array framing shared by sweep loop states. -/
public structure SweepHdrRel (h0 hL : FullHdr) (vs0 vsL : ArrVals) : Prop where
  cf : CollectSweepHdrFrame h0 hL
  cl_le : hL.cur_level.toNat ≤ h0.cur_level.toNat
  ft_pos : 0 < hL.cur_level.toNat → vsL.frame_trail = vs0.frame_trail
  ll : vsL.last_learned = vs0.last_learned
  unw : ∀ a, a ∉ sparseCollectArrs → vsL a = vs0 a
  te_le : h0.cur_level = 0#64 → h0.trail_end.toNat ≤ hL.trail_end.toNat
  vals_mono0 : h0.cur_level = 0#64 → ∀ l < 2 * h0.cur_vars.toNat,
    vs0.values[l]?.getD 0#8 ≠ 0#8 → vsL.values[l]? = vs0.values[l]?
  oom_eq : hL.oom = h0.oom

public theorem sweepHdrRel_of_flush {h0 hL : FullHdr} {vs0 vsL : ArrVals}
    {wlen' wu' nb' : BitVec 64} (hL_eq : hL = collectFlushHdr h0 wlen' wu' nb')
    (hvs : ∀ a, a ∉ ([.watch_vec, .watch_stk, .wsort] : List ArrayFieldTag) → vsL a = vs0 a) :
    SweepHdrRel h0 hL vs0 vsL := by
  subst hL_eq
  have hval_eq : vsL.values = vs0.values := hvs .values (by decide)
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    Nat.le_refl _, fun _ => hvs .frame_trail (by decide), hvs .last_learned (by decide),
    fun a ha => hvs a (fun hm => by
      simp at hm; rcases hm with rfl | rfl | rfl <;> exact ha (by decide)),
    fun _ => Nat.le_refl _, fun _ _ _ _ => by rw [hval_eq], rfl⟩

public theorem sweepHdrRel_of_sweep {h0 hL hC : FullHdr} {vs0 vsL vsC : ArrVals}
    (hrel : SweepHdrRel h0 hL vs0 vsL) (hcfC : CollectSweepHdrFrame hL hC)
    (hunwC : ∀ a, a ∉ sparseCollectArrs → vsC a = vsL a)
    (hftC : 0 < hC.cur_level.toNat → vsC.frame_trail = vsL.frame_trail)
    (hllC : vsC.last_learned = vsL.last_learned)
    (hclC : hC.cur_level.toNat ≤ hL.cur_level.toNat)
    (hteC : hL.cur_level = 0#64 → hL.trail_end.toNat ≤ hC.trail_end.toNat)
    (hvalC : hL.cur_level = 0#64 → ∀ l < 2 * hL.cur_vars.toNat,
      vsL.values[l]?.getD 0#8 ≠ 0#8 → vsC.values[l]? = vsL.values[l]?)
    (hoomC : hC.oom = hL.oom) :
    SweepHdrRel h0 hC vs0 vsC := by
  refine ⟨collectSweepHdrFrame_trans hrel.cf hcfC, Nat.le_trans hclC hrel.cl_le,
    fun hpos => (hftC hpos).trans (hrel.ft_pos (Nat.lt_of_lt_of_le hpos hclC)),
    hllC.trans hrel.ll, fun a ha => (hunwC a ha).trans (hrel.unw a ha),
    fun h0c => ?_, fun h0c l hl hne => ?_, hoomC.trans hrel.oom_eq⟩
  · have hLc : hL.cur_level = 0#64 := BitVec.eq_of_toNat_eq (by
      have hle := hrel.cl_le; rw [h0c] at hle; simp at hle; exact hle)
    exact Nat.le_trans (hrel.te_le h0c) (hteC hLc)
  · have hLc : hL.cur_level = 0#64 := BitVec.eq_of_toNat_eq (by
      have hle := hrel.cl_le; rw [h0c] at hle; simp at hle; exact hle)
    have h1 := hrel.vals_mono0 h0c l hl hne
    have hneL : vsL.values[l]?.getD 0#8 ≠ 0#8 := by rwa [h1]
    have hlL : l < 2 * hL.cur_vars.toNat := by rw [hrel.cf.cur_vars]; exact hl
    exact (hvalC hLc l hlL hneL).trans h1

/-- Reason-clause marking over `MoveRangeChain` `[first_red, dst)`. -/
@[expose] public def ReasonMarkRange (te0 : Nat) (trl0 : List (BitVec 32))
    (ar rsns : List (BitVec 32)) (vals : List (BitVec 8)) (first_red dst : Nat) : Prop :=
  ∀ r, RefInChain ar first_red dst r →
    ∀ idx < te0,
      (rsns[(trl0[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat = r →
      (ar[r]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 ∧
      ∃ j < (ar[r + 2]?.getD 0#32).toNat,
        let lit := (ar[r + 3 + j]?.getD 0#32).toNat
        lit / 2 = (trl0[idx]?.getD 0#32).toNat / 2 ∧ vals[lit]?.getD 0#8 = 1#8

/-- First-reducible & redundant-chain tracking during sweep compaction. -/
public inductive SweepFirstRedOk (F_cur : List (List Nat)) (cv start dst rwL : Nat)
    (tePre : Nat) (trlPre rsnsL arL : List (BitVec 32)) (valsL : List (BitVec 8))
    (cur_level : Nat) : BitVec 64 → Prop where
  | none (fr : BitVec 64) (heq : fr = 0xFFFFFFFF#64) :
      SweepFirstRedOk F_cur cv start dst rwL tePre trlPre rsnsL arL valsL cur_level fr
  | some (fr : BitVec 64)
      (h : start ≤ fr.toNat ∧ fr.toNat < dst ∧
        CompactRangeOk F_cur cv start fr.toNat arL ∧
        0 < rwL ∧ MoveRangeChain arL fr.toNat dst rwL ∧
        fr.toNat ∈ arenaClauseRefs arL dst ∧
        (0 < cur_level → ReasonMarkRange tePre trlPre arL rsnsL valsL fr.toNat dst)) :
      SweepFirstRedOk F_cur cv start dst rwL tePre trlPre rsnsL arL valsL cur_level fr

/-- Main `while (src < alen)` sweep loop invariant. -/
@[expose] public def SweepLoopInv (hp : BitVec 64) (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 hPre : FullHdr) (vs0 vsPre : ArrVals) (R : Mem 64 → Prop) (start : Nat)
    (src dst first_red : BitVec 64) (has_iar unsat new_unit : Bool) (mL : Mem 64) : Prop :=
  start ≤ dst.toNat ∧ dst.toNat ≤ src.toNat ∧ src.toNat ≤ h0.arena_len.toNat ∧
  (has_iar = true → first_red ≠ 0xFFFFFFFF#64) ∧
  (unsat = true → F0.Unsat) ∧
  (unsat = false →
    src.toNat = h0.arena_len.toNat ∨ src.toNat ∈ arenaClauseRefs vsPre.arena h0.arena_len.toNat) ∧
  ∃ (hL : FullHdr) (vsL : ArrVals) (rwL : Nat),
    DenseHdrBounds hL ∧ ArrLensOk hL sparseCollectArrs vsL ∧
    SweepHdrRel h0 hL vs0 vsL ∧
    CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat vsL.arena ∧
    CompactRangeOk F_cur h0.cur_vars.toNat start start vsL.arena ∧
    WatchStackLayout hL.cur_vars.toNat hL.wlen.toNat vsL.watch_vec vsL.watch_stk ∧
    (∀ l < 2 * hL.cur_vars.toNat,
      WatchSliceLtOk start F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk l
        (watchOff vsL.watch_vec l) (watchSize vsL.watch_vec l)) ∧
    (∀ l < 2 * h0.cur_vars.toNat, Arena.arenaWatchLargePairsOk
      (arenaClauseRefs vsL.arena start) vsL.arena h0.oom h0.cur_vars.toNat l
      (Arena.arenaWatchLargePairs vsL.watch_stk (watchOff vsL.watch_vec l)
        (watchSize vsL.watch_vec l))) ∧
    (start < dst.toNat → start ∈ arenaClauseRefs vsL.arena dst.toNat) ∧
    (∀ i, src.toNat ≤ i → i < h0.arena_len.toNat → vsL.arena[i]? = vsPre.arena[i]?) ∧
    SweepFirstRedOk F_cur h0.cur_vars.toNat start dst.toNat rwL hPre.trail_end.toNat
      vsPre.trail vsL.reason vsL.arena vsL.values hL.cur_level.toNat first_red ∧
    (unsat = true → hL.cur_level = 0#64) ∧
    (hL.cur_level = 0#64 →
      CoreWitnessInv F0 F_cur (hL.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsL ∧
      (new_unit = true → (h0.cur_level = 0#64 → h0.trail_end.toNat < hL.trail_end.toNat) ∧
        ∃ l < 2 * hL.cur_vars.toNat, vsL.values[l]?.getD 0#8 = 1#8 ∧
          (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8))) ∧
    (new_unit = true → hL.cur_level = 0#64) ∧
    (0 < hL.cur_level.toNat → new_unit = false ∧ hL.cur_level = h0.cur_level ∧
      vsL.values = vs0.values ∧ vsL.level = vs0.level ∧ vsL.trail = vs0.trail ∧
      vsL.trail_pos = vs0.trail_pos ∧ hL.trail_end = h0.trail_end ∧
      hL.unflushed = h0.unflushed ∧
      SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat src.toNat dst.toNat
        vsPre.trail vsPre.reason vsPre.arena vsL.reason vsL.arena vsPre.level vsPre.values) ∧
    (Eq (hL.At hp) ⋆ ArrSet hL sparseCollectArrs vsL ⋆ R) mL

/-- Post-sweep witness assembly before moving redundant clauses or rewinding. -/
public theorem sweep_end_witness {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hPre hL : FullHdr} {vs0 vsPre vsL : ArrVals} {start dst : Nat}
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre)
    (hrel : SweepHdrRel h0 hL vs0 vsL) (hpre_cl : hPre.cur_level = h0.cur_level)
    (hpre_cv : hPre.cur_vars = h0.cur_vars) (_hpre_al : hPre.arena_len = h0.arena_len)
    (hpre_ft : vsPre.frame_trail = vs0.frame_trail) (hpre_inc : hPre.inconsistent = h0.inconsistent)
    (hdk : 0 < start → hL.dense_mode = 0#64)
    (hcmp : CompactRangeOk F_cur h0.cur_vars.toNat start dst vsL.arena)
    (hcmp_st : CompactRangeOk F_cur h0.cur_vars.toNat start start vsL.arena)
    (hlay : WatchStackLayout hL.cur_vars.toNat hL.wlen.toNat vsL.watch_vec vsL.watch_stk)
    (hlt : ∀ l < 2 * hL.cur_vars.toNat,
      WatchSliceLtOk start F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk l
        (watchOff vsL.watch_vec l) (watchSize vsL.watch_vec l))
    (hst_dst : start ≤ dst) (hst_al : start ≤ h0.arena_len.toNat) (hdst_lt : dst < 2 ^ 64)
    (hroot : hL.cur_level = 0#64 →
      CoreWitnessInv F0 F_cur (hL.set_arena_len (BitVec.ofNat 64 dst)) vsL)
    (hpos : 0 < hL.cur_level.toNat → hL.cur_level = h0.cur_level ∧
      vsL.values = vsPre.values ∧ vsL.level = vsPre.level ∧ vsL.trail = vsPre.trail ∧
      vsL.trail_pos = vsPre.trail_pos ∧ hL.trail_end = hPre.trail_end ∧
      SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat hPre.arena_len.toNat dst
        vsPre.trail vsPre.reason vsPre.arena vsL.reason vsL.arena vsPre.level vsPre.values) :
    CoreWitnessInv F0 F_cur (hL.set_arena_len (BitVec.ofNat 64 dst)) vsL := by
  by_cases hcl0 : hL.cur_level = 0#64
  · exact hroot hcl0
  · have hp : 0 < hL.cur_level.toNat := by
      have := hL.cur_level.isLt; exact Nat.pos_of_ne_zero fun hz => hcl0 (BitVec.eq_of_toNat_eq hz)
    obtain ⟨hclL, hv, hl, ht, htp, hte, hrm⟩ := hpos hp
    have ha' : ArenaClausesInv F_cur hL.cur_vars.toNat dst vsL.arena :=
      hrel.cf.cur_vars.symm ▸ hcmp.arena
    have hkeep : ∀ r ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat, r < start →
        r ∈ arenaClauseRefs vsL.arena dst := fun r hr hrlt =>
      (arenaClauseRefs_mono_prefix hst_dst hcmp_st.arena r
        (compactRange_refs_lt hcmp_st (by rw [hrel.cf.arena_len]; exact hst_al) r hr hrlt)).1
    exact SweepReasonMapInv.toCoreWitnessInvLt hwPre ha' hcmp.srch_ok hdk hlay hlt hkeep
      hv hl ht htp hte (hclL.trans hpre_cl.symm) (hrel.cf.cur_vars.trans hpre_cv.symm)
      ((hrel.ft_pos hp).trans hpre_ft.symm) (hrel.cf.inconsistent.trans hpre_inc.symm)
      (hpre_cv.symm ▸ hrm) hdst_lt

end LeanQbe.T.Examples.Kissat.Proofs.Collect
