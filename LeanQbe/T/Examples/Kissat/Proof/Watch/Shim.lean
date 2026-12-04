/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Proof.Watch.Spec
public import LeanQbe.T.Examples.Kissat.Src.Watch
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_vector_sift
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_vector_radix_sort
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_pop_watch
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_unwatch_large
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_has_binary
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_prioritize_binaries
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_sort_binary_watches
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_has_ternary
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Logic.MemLemmas

/-!
# Legacy Bridge Shim for `Watch` Safe Leaves (`Proof.Watch.Shim`)

Bridges the `8` leaf `Proof.Watch.Spec` contracts (`Wp0`, `Wp1`, `Wp5`, `Wp7`, `Wp7a`)
to their FrameCalc specs in `Proofs.Watch.*`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Watch.Shim

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Watch.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

private theorem arenaSkipShrk_eq_legacy (ar : List (BitVec 32)) (alen : Nat) :
    ∀ p fuel, Spec.Arena.arenaSkipShrk ar alen p fuel = fullArenaSkipShrk ar alen p fuel
  | _, 0 => rfl
  | p, fuel + 1 => by
    unfold Spec.Arena.arenaSkipShrk fullArenaSkipShrk
    split
    · split
      · exact arenaSkipShrk_eq_legacy ar alen (p + 1) fuel
      · rfl
    · rfl

private theorem arenaNextOff_eq_legacy (ar : List (BitVec 32)) (alen cref : Nat) :
    Spec.Arena.arenaNextOff ar alen cref = fullArenaNextOff ar alen cref := by
  unfold Spec.Arena.arenaNextOff fullArenaNextOff
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · exact arenaSkipShrk_eq_legacy ar alen _ _
      · rfl

private theorem arenaScanRefs_eq_legacy (ar : List (BitVec 32)) (alen : Nat) :
    ∀ pos fuel, arenaScanRefs ar alen pos fuel = fullArenaScanRefs ar alen pos fuel
  | _, 0 => rfl
  | pos, fuel + 1 => by
    unfold arenaScanRefs fullArenaScanRefs
    split
    · rw [arenaNextOff_eq_legacy, arenaScanRefs_eq_legacy]
    · rfl

private theorem arenaClauseRefs_eq_legacy (k : FullCoreState) :
    arenaClauseRefs k.arena k.arena_len = fullArenaClauseRefsCore k :=
  arenaScanRefs_eq_legacy k.arena k.arena_len 0 k.arena_len

private theorem arenaWatchLargePairs_eq_legacy (wstk : List (BitVec 32)) :
    ∀ p rem : Nat,
      Spec.Arena.arenaWatchLargePairs wstk p rem = Proof.Spec.watchLargePairs wstk p rem
  | _, 0 => rfl
  | p, r + 1 => by
    unfold Spec.Arena.arenaWatchLargePairs Proof.Spec.watchLargePairs
    by_cases hfl : (wstk[p]?.getD 0#32 &&& 0x80000000#32) = 0#32
    · simp only [hfl, ↓reduceIte]
      cases r with
      | zero => rfl
      | succ r' => exact congrArg _ (arenaWatchLargePairs_eq_legacy wstk (p + 2) r')
    · simp only [hfl, ↓reduceIte]
      exact arenaWatchLargePairs_eq_legacy wstk (p + 1) r

private theorem ofNat64_toNat_of_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem hdr_toNat_eqs (c : FullCfg) (s : FullState) (hlen : s.LengthsOk c) :
    let h := toFullHdr c s
    h.max_vars.toNat = c.max_vars ∧ h.arena_cap.toNat = c.arena_cap ∧
    h.wcap.toNat = c.wcap ∧ h.red_cap.toNat = c.red_cap ∧
    h.scratch_cap.toNat = c.scratch_cap ∧ h.cur_vars.toNat = s.core.cur_vars ∧
    h.arena_len.toNat = s.core.arena_len ∧ h.wlen.toNat = s.core.wlen ∧
    h.trail_end.toNat = s.core.trail_end ∧ h.propagated.toNat = s.core.propagated := by
  have hm := c.hmaxv; have ha := c.harena; have hw := c.hwcap
  have hr := c.hred; have hs := c.hscr; unfold dimacsBound at hm ha hw hr hs
  have hcv := hlen.core_ok.cur_vars_le; have hal := hlen.core_ok.arena_len_le
  have hwl := hlen.core_ok.wlen_le; have hte := hlen.core_ok.trail_end_le
  have hpr := hlen.core_ok.propagated_le; dsimp only [toFullHdr]
  refine ⟨ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega)⟩

private theorem watchHdrBounds_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) : WatchHdrBounds (toFullHdr c s) := by
  obtain ⟨hmv, _, hwc, _, _, hcv, _, hwl, _, _⟩ := hdr_toNat_eqs c s hlen
  exact
    { max_vars_lt := hmv ▸ c.hmaxv
      wcap_lt := hwc ▸ c.hwcap
      cur_vars_le := by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le
      wlen_le := by rw [hwl, hwc]; exact hlen.core_ok.wlen_le }

private theorem watchPrioBounds_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) : WatchPrioBounds (toFullHdr c s) := by
  obtain ⟨_, _, _, _, hsc, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  exact ⟨watchHdrBounds_of_legacy hlen, hsc ▸ c.hscr⟩

private theorem watchArenaBounds_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) : WatchArenaBounds (toFullHdr c s) := by
  obtain ⟨_, hac, _, _, _, _, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  exact
    { hdr := watchHdrBounds_of_legacy hlen
      arena_cap_lt := hac ▸ c.harena
      arena_len_le := by rw [hal, hac]; exact hlen.core_ok.arena_len_le }

private theorem arrLensOk_of_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c)
    (as : List ArrayFieldTag) : ArrLensOk (toFullHdr c s) as (toArrVals s) := by
  obtain ⟨hmv, hac, hwc, hrc, hsc, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hmd : (toFullHdr c s).min_depth.toNat = c.minDepth := by
    have hle : c.minDepth ≤ 1000 := fullMinDepthOf_le c.max_vars
    dsimp only [toFullHdr]; exact ofNat64_toNat_of_lt (by omega)
  have hdc : (toFullHdr c s).delayed_cap.toNat = c.delayed_cap := by
    have := c.hdel; unfold dimacsBound at this
    dsimp only [toFullHdr]; exact ofNat64_toNat_of_lt (by omega)
  have hec : (toFullHdr c s).extend_cap.toNat = c.extend_cap := by
    have := c.hext; unfold dimacsBound at this
    dsimp only [toFullHdr]; exact ofNat64_toNat_of_lt (by omega)
  intro a _
  cases a <;> dsimp only [toArrVals, ArrVals.get, expectedArrLen] <;>
    (try rw [hmv]) <;> (try rw [hac]) <;> (try rw [hwc]) <;> (try rw [hrc]) <;>
    (try rw [hsc]) <;> (try rw [hmd]) <;> (try rw [hdc]) <;> (try rw [hec]) <;> first
      | exact hlen.core_ok.vals_len | exact hlen.core_ok.lit_mark_len
      | exact hlen.core_ok.mrk_len | exact hlen.core_ok.flags_len
      | exact hlen.core_ok.lvl_len | exact hlen.core_ok.rsns_len
      | exact hlen.core_ok.trl_len | exact hlen.core_ok.trail_pos_len
      | exact hlen.core_ok.tmp_len_arr | exact hlen.core_ok.min_clr_len_arr
      | exact hlen.core_ok.frame_trail_len | exact hlen.core_ok.frame_dec_len
      | exact hlen.core_ok.wvec_len | exact hlen.core_ok.repr_len
      | exact hlen.core_ok.min_stk_len | exact hlen.core_ok.arena_len_arr
      | exact hlen.core_ok.wstk_len_arr | exact hlen.scratch_ok.walk_vals_len
      | exact hlen.scratch_ok.phases_len | exact hlen.scratch_ok.phases_target_len
      | exact hlen.scratch_ok.phases_best_len | exact hlen.scratch_ok.walk_best_len
      | exact hlen.scratch_ok.heap_len_arr | exact hlen.scratch_ok.pos_len
      | exact hlen.scratch_ok.shrink_stk_len | exact hlen.scratch_ok.q_prev_len
      | exact hlen.scratch_ok.q_next_len | exact hlen.scratch_ok.q_stamp_len
      | exact hlen.scratch_ok.wsort_len | exact hlen.scratch_ok.work_stk1_len
      | exact hlen.scratch_ok.work_stk2_len | exact hlen.scratch_ok.tarjan_mark_len
      | exact hlen.scratch_ok.tarjan_reach_len | exact hlen.scratch_ok.score_len
      | exact hlen.scratch_ok.sim_sig_len | exact hlen.scratch_ok.glue_used_len
      | exact hlen.scratch_ok.last_learned_len | exact hlen.scratch_ok.delayed_len_arr
      | exact hlen.scratch_ok.red_refs_len | exact hlen.scratch_ok.extend_stk_len
      | exact hlen.scratch_ok.scratch_buf_len

private theorem arenaClausesInv_of_legacy {c : FullCfg} {F_cur : List (List Nat)}
    {k : FullCoreState} (h : FullArenaClausesInv c F_cur k) :
    ArenaClausesInv F_cur k.cur_vars k.arena_len k.arena := by
  refine ⟨h.len_ok, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rw [arenaClauseRefs_eq_legacy] at hr; have hwf := h.refs_wf r hr
    simpa only [arenaNextOff_eq_legacy, arenaClauseSize, fullArenaClauseSizeCore] using hwf
  · rw [arenaClauseRefs_eq_legacy] at hr; exact h.shrk_term r hr
  · rw [arenaClauseRefs_eq_legacy] at hr; exact h.lits_lt r hr
  · rw [arenaClauseRefs_eq_legacy] at hr; exact h.entails r hr

private theorem arenaVarsNodup_of_legacy {s : FullState} (h : FullArenaVarsNodup s) :
    ArenaVarsNodup s.core.arena_len s.core.arena := by
  intro r hr hng; rw [arenaClauseRefs_eq_legacy] at hr; exact h r hr hng

private theorem watchStackLayout_of_legacy {k : FullCoreState}
    (h : Proof.Spec.WatchStackLayout k) :
    Spec.Dense.WatchStackLayout k.cur_vars k.wlen k.wvec k.wstk :=
  ⟨h.bounds, h.pos_off, h.disjoint, h.no_sentinel⟩

private theorem watchStackLayout_to_legacy {k : FullCoreState}
    (h : Spec.Dense.WatchStackLayout k.cur_vars k.wlen k.wvec k.wstk) :
    Proof.Spec.WatchStackLayout k :=
  ⟨h.bounds, h.pos_off, h.disjoint, h.no_sentinel⟩

private theorem watchSliceOk_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat} (h : Proof.Spec.WatchSliceOk F_cur k lit p rem) :
    Spec.Dense.WatchSliceOk F_cur k.cur_vars k.arena_len k.arena k.wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | large h1 h2 h3 h4 h5 _ ih =>
    exact .large h1 h2 h3 h4 ((arenaClauseRefs_eq_legacy k).symm ▸ h5) ih

private theorem watchSliceOk_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat}
    (h : Spec.Dense.WatchSliceOk F_cur k.cur_vars k.arena_len k.arena k.wstk lit p rem) :
    Proof.Spec.WatchSliceOk F_cur k lit p rem := by
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | large h1 h2 h3 h4 h5 _ ih =>
    exact .large h1 h2 h3 h4 ((arenaClauseRefs_eq_legacy k) ▸ h5) ih

private theorem denseWatchSliceOk_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat} (h : Proof.Spec.DenseWatchSliceOk F_cur k lit p rem) :
    Spec.Dense.DenseWatchSliceOk F_cur k.cur_vars k.arena_len k.arena k.wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | occ h1 h2 h3 h4 h5 h6 _ ih =>
    exact .occ h1 h2 h3 h4 h5 ((arenaClauseRefs_eq_legacy k).symm ▸ h6) ih

private theorem denseWatchSliceOk_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat}
    (h : Spec.Dense.DenseWatchSliceOk F_cur k.cur_vars k.arena_len k.arena k.wstk lit p rem) :
    Proof.Spec.DenseWatchSliceOk F_cur k lit p rem := by
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | occ h1 h2 h3 h4 h5 h6 _ ih =>
    exact .occ h1 h2 h3 h4 h5 ((arenaClauseRefs_eq_legacy k) ▸ h6) ih

private theorem watchesInv_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Proof.Spec.WatchesInv F_cur k) :
    Spec.Dense.WatchesInv F_cur k.cur_vars k.arena_len k.wlen k.arena k.wvec k.wstk :=
  ⟨watchStackLayout_of_legacy h.layout, fun l hl => watchSliceOk_of_legacy (h.slices l hl)⟩

private theorem watchesInv_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Spec.Dense.WatchesInv F_cur k.cur_vars k.arena_len k.wlen k.arena k.wvec k.wstk) :
    Proof.Spec.WatchesInv F_cur k :=
  ⟨watchStackLayout_to_legacy h.layout, fun l hl => watchSliceOk_to_legacy (h.slices l hl)⟩

private theorem modeWatchesInv_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Proof.Spec.ModeWatchesInv F_cur k) :
    Spec.Dense.ModeWatchesInv F_cur k.cur_vars k.arena_len k.wlen k.dense_mode
      k.arena k.wvec k.wstk := by
  by_cases hc : k.dense_mode = 0#64
  · simp only [Proof.Spec.ModeWatchesInv, Spec.Dense.ModeWatchesInv, hc, ↓reduceIte] at h ⊢
    exact watchesInv_of_legacy h
  · simp only [Proof.Spec.ModeWatchesInv, Spec.Dense.ModeWatchesInv, hc, ↓reduceIte] at h ⊢
    exact ⟨watchStackLayout_of_legacy h.layout,
      fun l hl => denseWatchSliceOk_of_legacy (h.slices l hl)⟩

private theorem modeWatchesInv_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Spec.Dense.ModeWatchesInv F_cur k.cur_vars k.arena_len k.wlen k.dense_mode
      k.arena k.wvec k.wstk) :
    Proof.Spec.ModeWatchesInv F_cur k := by
  by_cases hc : k.dense_mode = 0#64
  · simp only [Proof.Spec.ModeWatchesInv, Spec.Dense.ModeWatchesInv, hc, ↓reduceIte] at h ⊢
    exact watchesInv_to_legacy h
  · simp only [Proof.Spec.ModeWatchesInv, Spec.Dense.ModeWatchesInv, hc, ↓reduceIte] at h ⊢
    exact ⟨watchStackLayout_to_legacy h.layout,
      fun l hl => denseWatchSliceOk_to_legacy (h.slices l hl)⟩

private theorem watchLevel0ValsSound_of_legacy {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {k : FullCoreState}
    (hw : FullWitnessInv c F0 F_cur k) (hcl : k.cur_level = 0) :
    WatchLevel0ValsSound F_cur k.cur_vars k.vals := by
  refine ⟨fun l hl => hw.vals_domain l hl, fun l hl hval => ?_⟩
  obtain ⟨i, hi, htrl⟩ := (hw.vals_false_iff l hl).mp hval
  have hlv : (k.lvl[(k.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := by
    have := hw.lvl_le i hi
    omega
  simpa only [htrl] using hw.level0_sound i hi hlv

private theorem close_fullMem_arrSet {c : FullCfg} {s s' : FullState} {h' : FullHdr}
    {as : List ArrayFieldTag} {vs' : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64}
    (hnd : as.Nodup) (hhdr : toFullHdr c s' = h') (hcfg : (toFullHdr c s).CfgEq h')
    (hin : ∀ a ∈ as, (toArrVals s') a = vs' a)
    (hout : ∀ a ∉ as, (toArrVals s') a = (toArrVals s) a)
    (hm' : (Eq (h'.At c.hdr) ⋆ ArrSet h' as vs' ⋆
      (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s) ⋆
        c.pad ⋆ R)) m') :
    (FullMem c s' ⋆ R) m' := by
  rw [fullMem_carve_arrSet c s' as hnd, hhdr]
  have h1 : ArrSet h' as (toArrVals s') = ArrSet h' as vs' := ArrSet.congr_vals hin
  have h2 : ArrSet h' (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s') =
      ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s) := by
    rw [← ArrSet.congr_hdr hcfg]
    exact ArrSet.congr_vals fun a ha => hout a (by
      simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
  rw [h1, h2]
  simpa only [sep_assoc] using hm'

private theorem watchBaseArrs_nodup : watchBaseArrs.Nodup := by decide
private theorem prioBinArrs_nodup : prioBinArrs.Nodup := by decide
private theorem hasTernaryArrs_nodup : hasTernaryArrs.Nodup := by decide

private theorem lengthsOk_of_watchArrSet {c : FullCfg} {s s' : FullState} {h' : FullHdr}
    {as : List ArrayFieldTag} {vs' : ArrVals}
    (hlen : s.LengthsOk c) (hcfg : (toFullHdr c s).CfgEq h') (hb' : WatchHdrBounds h')
    (hlens' : ArrLensOk h' as vs')
    (hcur : s'.core.cur_vars = s.core.cur_vars)
    (hal : s'.core.arena_len = s.core.arena_len)
    (hwl : s'.core.wlen = h'.wlen.toNat)
    (hte : s'.core.trail_end = s.core.trail_end)
    (hpr : s'.core.propagated = s.core.propagated)
    (htl : s'.core.tmp_len = s.core.tmp_len)
    (hmc : s'.core.min_clr_len = s.core.min_clr_len)
    (hin : ∀ a ∈ as, (toArrVals s') a = vs' a)
    (hout : ∀ a ∉ as, (toArrVals s') a = (toArrVals s) a) :
    s'.LengthsOk c := by
  obtain ⟨_, hac, hwc, _, _, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hwc_eq : h'.wcap = (toFullHdr c s).wcap := congrArg FullHdrCfg.wcap hcfg
  have hwc_nat : h'.wcap.toNat = c.wcap := by rw [hwc_eq, hwc]
  have hlens_orig := arrLensOk_of_legacy hlen as
  have harr : ∀ a : ArrayField, (a.get s').length = (a.get s).length := by
    intro a
    have hget : ∀ st : FullState, (a.get st).length = ((toArrVals st) a.toTag).length := by
      intro st; cases a <;> rfl
    rw [hget s', hget s]
    by_cases hm : a.toTag ∈ as
    · rw [hin a.toTag hm, hlens' a.toTag hm, expectedArrLen_congr_hdr hcfg a.toTag,
        ← hlens_orig a.toTag hm]
    · rw [hout a.toTag hm]
  exact lengthsOk_of_arrays hlen harr
    (by rw [hcur]; exact Nat.le_refl _)
    (by rw [hcur]; exact hlen.core_ok.cur_vars_le)
    (by rw [hal]; exact hlen.core_ok.arena_len_le)
    (by rw [hwl, ← hwc_nat]; exact hb'.wlen_le)
    (by rw [hte, hcur]; exact hlen.core_ok.trail_end_le)
    (by rw [hpr, hte]; exact hlen.core_ok.propagated_le)
    (by rw [htl]; exact hlen.core_ok.tmp_len_le)
    (by rw [hmc]; exact hlen.core_ok.min_clr_len_le)

/-- `0`: `kissat_vector_sift` legacy entailment. -/
public theorem vectorSift_legacy_le :
    fullWsortSiftSpec.Le vectorSiftSpec := by
  rintro ⟨wvec_ptr, ws_ptr, start, n, ⟨⟩⟩ m Q X
    ⟨nlits, wvec, ws, R, h2n, hsn, hn62, hnle, hlt, hheap, hm, hQ⟩
  exact ⟨nlits, wvec, ws, R, h2n, hsn, hn62, hnle, hlt, hheap, hm, hQ⟩

/-- `1`: `kissat_vector_radix_sort` legacy entailment. -/
public theorem vectorRadixSort_legacy_le :
    fullWstackRadixSortSpec.Le vectorRadixSortSpec := by
  rintro ⟨wvec_ptr, ws_ptr, tmp_ptr, cnt_ptr, n, max_off, ⟨⟩⟩ m Q X
    ⟨wvec, ws, tmp, cnt, R, hws, htmp, hcnt, hn31, hm32, hbd, hm, hQ⟩
  exact ⟨wvec, ws, tmp, cnt, R, hws, htmp, hcnt, hn31, hm32, hbd, hm, hQ⟩

/-- `7`: `kissat_pop_watch` legacy entailment. -/
public theorem popWatch_legacy_le :
    fullWatchPopC0Spec.Le popWatchSpec := by
  rintro ⟨hp, lit, cnt, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hlay, hlit, hcnt0, hcnt_le, hm, hQ⟩
  obtain ⟨_, _, _, _, _, hcv, _, hwl, _, _⟩ := hdr_toNat_eqs c s hlen
  have hb := watchHdrBounds_of_legacy hlen
  rw [fullMem_carve_arrSet c s watchBaseArrs watchBaseArrs_nodup] at hm
  refine ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ watchBaseArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hb, arrLensOk_of_legacy hlen watchBaseArrs,
    hcv.symm ▸ hwl.symm ▸ watchStackLayout_of_legacy hlay,
    hcv.symm ▸ hlit, hcnt0, hcnt_le, by simpa only [sep_assoc] using hm, ?_⟩
  intro wvec' wstk' wu' m' _ _ hlens' hlay' hoth hoff hsize hk hm'
  let s0 : FullState :=
    { s with core := { s.core with wvec := wvec', wstk := wstk' } }
  let s' : FullState :=
    { s with core := { s.core with wvec := wvec', wstk := wstk', wusable := wu' } }
  have hin : ∀ a ∈ watchBaseArrs, (toArrVals s') a =
      ((toArrVals s).set .watch_vec wvec').set .watch_stk wstk' a := by
    intro a ha; cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ watchBaseArrs, (toArrVals s') a = (toArrVals s) a := by
    intro a ha; cases a <;> first | rfl | exact absurd (by decide) ha
  have hhdr : toFullHdr c s' = (toFullHdr c s).set_wusable wu' := by
    have h1 := toFullHdr_setWord .wusable rfl c s0 wu'
    rw [show toFullHdr c s0 = toFullHdr c s from rfl] at h1
    simpa only [FullHdr.setWord, HdrWordField.set, s', s0] using h1.symm
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_watchArrSet (h' := (toFullHdr c s).set_wusable wu') hlen rfl
      ⟨hb.max_vars_lt, hb.wcap_lt, hb.cur_vars_le, hb.wlen_le⟩ hlens'
      rfl rfl hwl.symm rfl rfl rfl rfl hin hout
  have hlay_leg : Proof.Spec.WatchStackLayout s'.core :=
    watchStackLayout_to_legacy (hcv ▸ hwl ▸ hlay')
  exact hQ wvec' wstk' wu' m' hlen' hlay_leg (fun l hl hne => hoth l (hcv ▸ hl) hne)
    hoff hsize hk (close_fullMem_arrSet watchBaseArrs_nodup hhdr rfl hin hout hm')

/-- `8`: `kissat_unwatch_large` legacy entailment. -/
public theorem unwatchLarge_legacy_le :
    fullUnwatchLargeSpec.Le unwatchLargeSpec := by
  rintro ⟨hp, lit, cref, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hlay, hm, hQ⟩
  obtain ⟨_, _, _, _, _, hcv, _, hwl, _, _⟩ := hdr_toNat_eqs c s hlen
  have hb := watchHdrBounds_of_legacy hlen
  rw [fullMem_carve_arrSet c s watchBaseArrs watchBaseArrs_nodup] at hm
  refine ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ watchBaseArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hb, arrLensOk_of_legacy hlen watchBaseArrs,
    hcv.symm ▸ hwl.symm ▸ watchStackLayout_of_legacy hlay,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro wvec' wstk' wu' m' _ _ hlens' hlay' hmode hsub_p hno_cr hm'
  let s0 : FullState :=
    { s with core := { s.core with wvec := wvec', wstk := wstk' } }
  let s' : FullState :=
    { s with core := { s.core with wvec := wvec', wstk := wstk', wusable := wu' } }
  have hin : ∀ a ∈ watchBaseArrs, (toArrVals s') a =
      ((toArrVals s).set .watch_vec wvec').set .watch_stk wstk' a := by
    intro a ha; cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ watchBaseArrs, (toArrVals s') a = (toArrVals s) a := by
    intro a ha; cases a <;> first | rfl | exact absurd (by decide) ha
  have hhdr : toFullHdr c s' = (toFullHdr c s).set_wusable wu' := by
    have h1 := toFullHdr_setWord .wusable rfl c s0 wu'
    rw [show toFullHdr c s0 = toFullHdr c s from rfl] at h1
    simpa only [FullHdr.setWord, HdrWordField.set, s', s0] using h1.symm
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_watchArrSet (h' := (toFullHdr c s).set_wusable wu') hlen rfl
      ⟨hb.max_vars_lt, hb.wcap_lt, hb.cur_vars_le, hb.wlen_le⟩ hlens'
      rfl rfl hwl.symm rfl rfl rfl rfl hin hout
  have hlay_leg : Proof.Spec.WatchStackLayout s'.core :=
    watchStackLayout_to_legacy (hcv ▸ hwl ▸ hlay')
  have hal_lt30 : s.core.arena_len < 2 ^ 30 := by
    have := c.harena; unfold dimacsBound at this; have := hlen.core_ok.arena_len_le; omega
  refine hQ wvec' wstk' wu' m' hlen' hlay_leg (fun F_cur hwF => ?_)
    (fun hdm F_cur hwF l hl => ?_) (fun hlit hcr hdm F_cur hwF hnd => ?_)
    (close_fullMem_arrSet watchBaseArrs_nodup hhdr rfl hin hout hm')
  · exact modeWatchesInv_to_legacy (hcv ▸ hwl ▸ hmode F_cur s.core.arena_len s.core.arena
      (hcv.symm ▸ hwl.symm ▸ modeWatchesInv_of_legacy hwF))
  · have hs_res := hsub_p hdm F_cur s.core.arena_len s.core.arena hal_lt30
      (hcv.symm ▸ hwl.symm ▸ watchesInv_of_legacy hwF) l (hcv ▸ hl)
    simpa only [toArrVals, Spec.Dense.watchOff, Spec.Dense.watchSize, fullWatchOff, fullWatchSize,
      fullWatchOffCore, fullWatchSizeCore, arenaWatchLargePairs_eq_legacy] using hs_res
  · have hs_cr := hno_cr (hcv ▸ hlit) hcr hdm F_cur s.core.arena_len s.core.arena hal_lt30
      (hcv.symm ▸ hwl.symm ▸ watchesInv_of_legacy hwF) (by
        simpa only [toArrVals, Spec.Dense.watchOff, Spec.Dense.watchSize, fullWatchOff,
          fullWatchSize, fullWatchOffCore, fullWatchSizeCore, arenaWatchLargePairs_eq_legacy]
          using hnd)
    simpa only [toArrVals, Spec.Dense.watchOff, Spec.Dense.watchSize, fullWatchOff, fullWatchSize,
      fullWatchOffCore, fullWatchSizeCore, arenaWatchLargePairs_eq_legacy] using hs_cr

/-- `9`: `kissat_has_binary` legacy entailment. -/
public theorem hasBinary_legacy_le :
    fullHasBinSpec.Le hasBinarySpec := by
  rintro ⟨hp, a, b, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hlen, ⟨oom0, hw⟩, hm, hQ⟩
  obtain ⟨_, _, _, _, _, hcv, _, hwl, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s watchBaseArrs watchBaseArrs_nodup] at hm
  refine ⟨toFullHdr c s, F_cur, s.core.arena_len, s.core.arena, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ watchBaseArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    watchHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen watchBaseArrs,
    hcv.symm ▸ hwl.symm ▸ modeWatchesInv_of_legacy (k := { s.core with oom := oom0 }) hw.watches,
    by simpa only [sep_assoc] using hm, fun ok hok => hQ ok ?_⟩
  intro ht
  obtain ⟨ha, hb, hne, hopp, hent⟩ := hok ht
  exact ⟨hcv ▸ ha, hcv ▸ hb, hne, hopp, hent⟩

/-- `12`: `kissat_prioritize_binaries` legacy entailment. -/
public theorem prioritizeBinaries_legacy_le :
    fullPrioritizeBinariesM6Spec.Le prioritizeBinariesSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hinv, hm, hQ⟩
  obtain ⟨hlen, hw, hlm, hnd, hext, hdm⟩ := hinv
  obtain ⟨_, _, hwc, _, _, hcv, _, hwl, _, _⟩ := hdr_toNat_eqs c s hlen
  have hwat0 : Proof.Spec.WatchesInv F_cur s.core := by
    have h := hw.watches
    simp only [Proof.Spec.ModeWatchesInv, hdm, ↓reduceIte] at h
    exact h
  have hb := watchPrioBounds_of_legacy hlen
  rw [fullMem_carve_arrSet c s prioBinArrs prioBinArrs_nodup] at hm
  refine ⟨toFullHdr c s, F_cur, s.core.arena_len, s.core.arena, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ prioBinArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hb, arrLensOk_of_legacy hlen prioBinArrs, hdm,
    hcv.symm ▸ hwl.symm ▸ watchesInv_of_legacy hwat0,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro ok wstk' scr' m' _ hlens' hwat' hlg' hm'
  let s' : FullState :=
    { core := { s.core with wstk := wstk' }
      scratch := { s.scratch with scratch_buf := scr' } }
  have hin : ∀ a ∈ prioBinArrs, (toArrVals s') a =
      ((toArrVals s).set .watch_stk wstk').set .scratch_buf scr' a := by
    intro a ha; cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ prioBinArrs, (toArrVals s') a = (toArrVals s) a := by
    intro a ha; cases a <;> first | rfl | exact absurd (by decide) ha
  have hhdr : toFullHdr c s' = toFullHdr c s := rfl
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_watchArrSet (h' := toFullHdr c s) hlen rfl hb.hdr hlens'
      rfl rfl hwl.symm rfl rfl rfl rfl hin hout
  have hwat_leg : Proof.Spec.ModeWatchesInv F_cur s'.core := by
    simp only [Proof.Spec.ModeWatchesInv, s', hdm, ↓reduceIte]
    exact watchesInv_to_legacy (hcv ▸ hwl ▸ hwat')
  have hbcp' : FullBcpInv s'.core :=
    hw.bcp_ok.with_wstk rfl rfl rfl rfl fun _ l hl => by
      have h_eq := hlg' l (hcv ▸ hl)
      simp only [s', fullWatchOffCore, fullWatchSizeCore, arenaWatchLargePairs_eq_legacy] at h_eq ⊢
      exact ⟨fun _ hm => h_eq ▸ hm, h_eq ▸ (hw.bcp_ok.watch_ok hdm l hl).1⟩
  have hw' : FullWitnessInv c F0 F_cur s'.core :=
    { hw with
      arena := ⟨hw.arena.len_ok, hw.arena.refs_wf, hw.arena.shrk_term,
        hw.arena.lits_lt, hw.arena.entails⟩
      watches := hwat_leg
      bcp_ok := hbcp' }
  have hinv' : FullSparseInvW c F0 F_cur s' := ⟨hlen', hw', hlm, hnd, hext, hdm⟩
  exact hQ ok wstk' scr' m' hinv'
    (close_fullMem_arrSet prioBinArrs_nodup hhdr rfl hin hout hm')

/-- `13`: `kissat_sort_binary_watches` legacy entailment. -/
public theorem sortBinaryWatches_legacy_le :
    fullSortBinWatchesSpec.Le sortBinaryWatchesSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hinv, hm, hQ⟩
  obtain ⟨hlen, hw, hlm, hnd, hext, hdm⟩ := hinv
  have hwat0 : Proof.Spec.WatchesInv F_cur s.core := by
    have h := hw.watches
    simp only [Proof.Spec.ModeWatchesInv, hdm, ↓reduceIte] at h
    exact h
  have hs_eq :
      ({ core := { s.core with wstk := s.core.wstk }, scratch := s.scratch } : FullState) = s := by
    rcases s with ⟨c0, sc0⟩; cases c0; cases sc0; rfl
  rw [fullMem_carve_arrSet c s watchBaseArrs watchBaseArrs_nodup] at hm
  refine ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ watchBaseArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    watchHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen watchBaseArrs,
    by simpa only [sep_assoc] using hm, ?_⟩
  exact hQ s.core.wstk m hlen.core_ok.wstk_len_arr
    (hs_eq ▸ ⟨hlen, hw, hlm, hnd, hext, hdm⟩) (hs_eq ▸ hwat0)
    (by
      rw [hs_eq, fullMem_carve_arrSet c s watchBaseArrs watchBaseArrs_nodup]
      simpa only [sep_assoc] using hm)

/-- `14`: `kissat_has_ternary` legacy entailment. -/
public theorem hasTernary_legacy_le :
    fullHasTernarySpec.Le hasTernarySpec := by
  rintro ⟨hp, a, b, cl, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hlen, hw, hnd, hcl0, ha_lt, hm, hQ⟩
  obtain ⟨_, _, _, _, _, hcv, hal, hwl, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s hasTernaryArrs hasTernaryArrs_nodup] at hm
  refine ⟨toFullHdr c s, F_cur, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ hasTernaryArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    watchArenaBounds_of_legacy hlen, arrLensOk_of_legacy hlen hasTernaryArrs,
    hcv.symm ▸ hal.symm ▸ arenaClausesInv_of_legacy hw.arena,
    hal.symm ▸ arenaVarsNodup_of_legacy hnd,
    hcv.symm ▸ hal.symm ▸ hwl.symm ▸ modeWatchesInv_of_legacy hw.watches,
    hcv.symm ▸ watchLevel0ValsSound_of_legacy hw hcl0,
    hcv.symm ▸ ha_lt, by simpa only [sep_assoc] using hm, hQ⟩

/-- Adapter discharging `fullWsortSiftSpec` via `Proofs.Watch.kissat_vector_sift_wp`. -/
public theorem vectorSift_of_proofs (Γ : Env) :
    ∀ xs m Q X, fullWsortSiftSpec xs m Q X →
      Func.wp Γ Src.Watch.kissat_vector_sift_body xs m Q X := fun xs m Q X h =>
  Proofs.Watch.kissat_vector_sift_wp Γ xs m Q X (vectorSift_legacy_le xs m Q X h)

/-- Adapter discharging `fullWstackRadixSortSpec` via `Proofs.Watch`. -/
public theorem vectorRadixSort_of_proofs (Γ : Env) :
    ∀ xs m Q X, fullWstackRadixSortSpec xs m Q X →
      Func.wp Γ Src.Watch.kissat_vector_radix_sort_body xs m Q X := fun xs m Q X h =>
  Proofs.Watch.kissat_vector_radix_sort_wp Γ xs m Q X (vectorRadixSort_legacy_le xs m Q X h)

/-- Adapter discharging `fullWatchPopC0Spec` via `Proofs.Watch.kissat_pop_watch_wp`. -/
public theorem popWatch_of_proofs (Γ : Env) :
    ∀ xs m Q X, fullWatchPopC0Spec xs m Q X →
      Func.wp Γ Src.Watch.kissat_pop_watch_body xs m Q X := fun xs m Q X h =>
  Proofs.Watch.kissat_pop_watch_wp Γ xs m Q X (popWatch_legacy_le xs m Q X h)

/-- Adapter discharging `fullUnwatchLargeSpec` via `Proofs.Watch.kissat_unwatch_large_wp`. -/
public theorem unwatchLarge_of_proofs (Γ : Env) :
    ∀ xs m Q X, fullUnwatchLargeSpec xs m Q X →
      Func.wp Γ Src.Watch.kissat_unwatch_large_body xs m Q X := fun xs m Q X h =>
  Proofs.Watch.kissat_unwatch_large_wp Γ xs m Q X (unwatchLarge_legacy_le xs m Q X h)

/-- Adapter discharging `fullHasBinSpec` via `Proofs.Watch.kissat_has_binary_wp`. -/
public theorem hasBinary_of_proofs (Γ : Env) :
    ∀ xs m Q X, fullHasBinSpec xs m Q X →
      Func.wp Γ Src.Watch.kissat_has_binary_body xs m Q X := fun xs m Q X h =>
  Proofs.Watch.kissat_has_binary_wp Γ xs m Q X (hasBinary_legacy_le xs m Q X h)

/-- Adapter discharging `fullPrioritizeBinariesM6Spec` via `Proofs.Watch`. -/
public theorem prioritizeBinaries_of_proofs (Γ : Env) :
    ∀ xs m Q X, fullPrioritizeBinariesM6Spec xs m Q X →
      Func.wp Γ Src.Watch.kissat_prioritize_binaries_body xs m Q X := fun xs m Q X h =>
  Proofs.Watch.kissat_prioritize_binaries_wp Γ xs m Q X
    (prioritizeBinaries_legacy_le xs m Q X h)

/-- Adapter discharging `fullSortBinWatchesSpec` via `Proofs.Watch`. -/
public theorem sortBinaryWatches_of_proofs (Γ : Env) :
    ∀ xs m Q X, fullSortBinWatchesSpec xs m Q X →
      Func.wp Γ Src.Watch.kissat_sort_binary_watches_body xs m Q X := fun xs m Q X h =>
  Proofs.Watch.kissat_sort_binary_watches_wp Γ xs m Q X
    (sortBinaryWatches_legacy_le xs m Q X h)

/-- Adapter discharging `fullHasTernarySpec` via `Proofs.Watch.kissat_has_ternary_wp`. -/
public theorem hasTernary_of_proofs (Γ : Env) :
    ∀ xs m Q X, fullHasTernarySpec xs m Q X →
      Func.wp Γ Src.Watch.kissat_has_ternary_body xs m Q X := fun xs m Q X h =>
  Proofs.Watch.kissat_has_ternary_wp Γ xs m Q X (hasTernary_legacy_le xs m Q X h)

end LeanQbe.T.Examples.Kissat.Proof.Watch.Shim
