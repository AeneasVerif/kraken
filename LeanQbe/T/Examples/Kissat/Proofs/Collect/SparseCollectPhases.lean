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

public theorem sparseCollectHdr_bounds {h : FullHdr}
    {unass' unfl' te' alen' wlen' wu' fred' ni' nr' nb' oom' : BitVec 64}
    (hb : DenseHdrBounds h) (hal : alen'.toNat ≤ h.arena_cap.toNat)
    (hwl : wlen'.toNat ≤ h.wcap.toNat) (hte : te'.toNat ≤ h.cur_vars.toNat)
    (hprop : h.propagated.toNat ≤ te'.toNat) :
    DenseHdrBounds (sparseCollectHdr h unass' unfl' te' alen' wlen' wu' fred' ni' nr' nb' oom') :=
  ⟨hb.max_vars_lt, hb.arena_cap_lt, hb.wcap_lt, hb.cur_vars_le, hal, hwl, hte, hprop⟩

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

/-! ## 4. Pre-Sweep `CleanIrredChain` & `PH_RSN` Clearing -/

/-- Valid irredundant non-garb, non-shrk prefix chain `[lo, hi)`.
`0x00C80000 = PH_SHRK | PH_RED | PH_GARB`. -/
public inductive CleanIrredChain (ar : List (BitVec 32)) : Nat → Nat → Prop where
  | empty {p} : CleanIrredChain ar p p
  | step {p hi} :
      p + 3 ≤ hi → (ar[p]?.getD 0#32 &&& 0x00C80000#32) = 0#32 →
      3 ≤ (ar[p + 2]?.getD 0#32).toNat →
      p + 3 + (ar[p + 2]?.getD 0#32).toNat ≤ hi →
      CleanIrredChain ar (p + 3 + (ar[p + 2]?.getD 0#32).toNat) hi →
      CleanIrredChain ar p hi

public theorem CleanIrredChain.le {ar : List (BitVec 32)} {lo hi : Nat}
    (h : CleanIrredChain ar lo hi) : lo ≤ hi := by
  induction h with
  | empty => exact Nat.le_refl _
  | step _ _ _ _ _ ih => omega

public theorem CleanIrredChain.snoc {ar : List (BitVec 32)} {lo p p' : Nat}
    (h : CleanIrredChain ar lo p) (hp3 : p + 3 ≤ p')
    (hfl : (ar[p]?.getD 0#32 &&& 0x00C80000#32) = 0#32)
    (hsz : 3 ≤ (ar[p + 2]?.getD 0#32).toNat)
    (hp_eq : p + 3 + (ar[p + 2]?.getD 0#32).toNat = p') :
    CleanIrredChain ar lo p' := by
  induction h with
  | empty => exact .step hp3 hfl hsz (Nat.le_of_eq hp_eq) (by rw [hp_eq]; exact .empty)
  | @step a hi ha3 hafl hasz hafit _ ih =>
    have hhi : hi ≤ p' := by omega
    exact .step (Nat.le_trans ha3 hhi) hafl hasz (Nat.le_trans hafit hhi) (ih hp3 hfl hsz hp_eq)

private theorem clean_nextOff_eq {ar : List (BitVec 32)} {p hi alen : Nat}
    (_hp3 : p + 3 ≤ hi) (hfl : (ar[p]?.getD 0#32 &&& 0x00C80000#32) = 0#32)
    (hfit : p + 3 + (ar[p + 2]?.getD 0#32).toNat ≤ hi) (hle : hi ≤ alen) :
    arenaNextOff ar alen p = p + 3 + (ar[p + 2]?.getD 0#32).toNat := by
  have hsh := (bv32_mask_00C80000_props _ hfl).1
  unfold arenaNextOff
  have h1 : ¬ (p + 3 > alen) := by omega
  have h2 : ¬ (p + 3 + (ar[p + 2]?.getD 0#32).toNat > alen) := by omega
  simp [h1, h2, hsh]

public theorem cleanIrredChain_mem_next {F_cur : List (List Nat)} {cv alen p fp : Nat}
    {ar : List (BitVec 32)} (ha : ArenaClausesInv F_cur cv alen ar)
    (hc : CleanIrredChain ar p fp) (hfp : fp < alen) (hp : p ∈ arenaClauseRefs ar alen) :
    fp ∈ arenaClauseRefs ar alen ∧
    (∀ fuel, fp - p ≤ fuel → ∀ r ∈ arenaScanRefs ar fp p fuel,
      r ∈ arenaClauseRefs ar alen ∧ r < fp ∧
      (ar[r]?.getD 0#32 &&& 0x00C80000#32) = 0#32 ∧
      3 ≤ (ar[r + 2]?.getD 0#32).toNat ∧ r + 3 + (ar[r + 2]?.getD 0#32).toNat ≤ fp) ∧
    (∀ r ∈ arenaClauseRefs ar alen, p ≤ r → r < fp → r ∈ arenaScanRefs ar fp p (fp - p)) := by
  induction hc with
  | @empty p =>
    refine ⟨hp, fun fuel _ r hr => ?_, fun _ _ _ _ => by omega⟩
    cases fuel with
    | zero => simp [arenaScanRefs] at hr
    | succ f => unfold arenaScanRefs at hr; simp [show ¬ (p + 3 ≤ p) by omega] at hr
  | @step p fp hp3 hfl hsz hfit htl ih =>
    let nxt := p + 3 + (ar[p + 2]?.getD 0#32).toNat
    have hnxt_al : arenaNextOff ar alen p = nxt := clean_nextOff_eq hp3 hfl hfit (by omega)
    have hnxt_fp : arenaNextOff ar fp p = nxt := clean_nextOff_eq hp3 hfl hfit (Nat.le_refl fp)
    have hnxt_mem : nxt ∈ arenaClauseRefs ar alen := by
      have hor := arenaClauseRefs_next_mem ha hp
      rw [hnxt_al] at hor
      exact hor.resolve_left (by have := htl.le; omega)
    obtain ⟨hfp_mem, ih_fwd, ih_bwd⟩ := ih hfp hnxt_mem
    refine ⟨hfp_mem, fun fuel hf r hr => ?_, fun r hr hpr hrlt => ?_⟩
    · cases fuel with
      | zero => omega
      | succ f =>
        unfold arenaScanRefs at hr
        simp only [hp3, ↓reduceIte, hnxt_fp, List.mem_cons] at hr
        rcases hr with rfl | hrest
        · exact ⟨hp, by omega, hfl, hsz, hfit⟩
        · exact ih_fwd f (by omega) r hrest
    · rcases Nat.eq_or_lt_of_le hpr with rfl | hlt
      · have hsub : fp - p = (fp - p - 1) + 1 := by omega
        rw [hsub]; unfold arenaScanRefs; simp [hp3]
      · have hdisj := arenaScanRefs_disjoint hp hr hlt
        rw [hnxt_al] at hdisj
        have hsub : fp - p = (fp - p - 1) + 1 := by omega
        rw [hsub]; unfold arenaScanRefs
        simp only [hp3, ↓reduceIte, hnxt_fp, List.mem_cons]
        right
        rw [← arenaScanRefs_fuel_ge (ar := ar) (alen := fp) (pos := nxt)
          (f1 := fp - nxt) (f2 := fp - p - 1) (Nat.le_refl _) (by omega)]
        exact ih_bwd r hr hdisj hrlt

public theorem cleanIrredChain_disjoint_lt {ar : List (BitVec 32)} {lo cp fp : Nat}
    (hc1 : CleanIrredChain ar lo cp) (hc2 : CleanIrredChain ar cp fp) :
    ∀ r ∈ arenaScanRefs ar fp lo fp, r < cp →
      r + 3 + (ar[r + 2]?.getD 0#32).toNat ≤ cp := by
  have hle2 := hc2.le
  suffices h : ∀ p hi, hi ≤ fp → CleanIrredChain ar p hi →
      ∀ r ∈ arenaScanRefs ar fp p (fp - p), r < hi →
        r + 3 + (ar[r + 2]?.getD 0#32).toNat ≤ hi by
    intro r hr hrcp
    have hf : r ∈ arenaScanRefs ar fp lo (fp - lo) := by
      rwa [arenaScanRefs_fuel_ge (ar := ar) (alen := fp) (pos := lo)
        (f1 := fp - lo) (f2 := fp) (Nat.le_refl _) (by omega)]
    exact h lo cp hle2 hc1 r hf hrcp
  intro p hi hhi hc1'
  induction hc1' with
  | empty => intro r hr _; have hbd := arenaScanRefs_mem_bounds hr; omega
  | @step p hi hp3 hfl hsz hfit _ ih =>
    intro r hr hrcp
    have hp3f : p + 3 ≤ fp := by omega
    have hsub : fp - p = (fp - p - 1) + 1 := by omega
    have hnxt_fp : arenaNextOff ar fp p = p + 3 + (ar[p + 2]?.getD 0#32).toNat :=
      clean_nextOff_eq hp3 hfl hfit hhi
    rw [hsub, arenaScanRefs.eq_2] at hr
    simp only [hp3f, ↓reduceIte, hnxt_fp, List.mem_cons] at hr
    rcases hr with rfl | hrest
    · exact hfit
    · rw [← arenaScanRefs_fuel_ge (ar := ar) (alen := fp)
          (pos := p + 3 + (ar[p + 2]?.getD 0#32).toNat)
          (f1 := fp - (p + 3 + (ar[p + 2]?.getD 0#32).toNat)) (f2 := fp - p - 1)
          (Nat.le_refl _) (by omega)] at hrest
      exact ih hhi r hrest hrcp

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

/-! ## 5. `SweepReasonMapInv`, `WatchSliceLtOk`, & Pre-Sweep Phase -/

/-- Non-root reason-remapping invariant across arena compaction (from `start = fp` or `0`). -/
@[expose] public def SweepReasonMapInv (te0 _alen0 src dst : Nat)
    (trl0 rsns0 ar0 rsnsL arL : List (BitVec 32)) : Prop :=
  ∀ idx < te0,
    let v := (trl0[idx]?.getD 0#32).toNat / 2
    let r0 := rsns0[v]?.getD 0xFFFFFFFF#32
    let rL := rsnsL[v]?.getD 0xFFFFFFFF#32
    if r0 = 0xFFFFFFFF#32 ∨ (r0 &&& 0x80000000#32) ≠ 0#32 then rL = r0
    else if r0.toNat < src then
      rL.toNat < dst ∧ rL.toNat < 0x80000000 ∧ rL ≠ 0xFFFFFFFF#32 ∧
      (rL &&& 0x80000000#32) = 0#32 ∧
      rL.toNat ∈ arenaClauseRefs arL dst ∧
      arenaClauseGarb arL rL.toNat = false ∧
      arenaClauseLits arL rL.toNat = arenaClauseLits ar0 r0.toNat
    else rL = r0

public theorem SweepReasonMapInv.init {te0 alen0 : Nat} {trl0 rsns0 ar0 : List (BitVec 32)} :
    SweepReasonMapInv te0 alen0 0 0 trl0 rsns0 ar0 rsns0 ar0 := by
  intro idx _; dsimp only; split; · rfl
  · split; · omega
    · rfl

public theorem SweepReasonMapInv.congr_rsns_arena {te0 alen0 src dst : Nat}
    {trl0 rsns0 ar0 rsns1 ar1 rsns2 ar2 : List (BitVec 32)}
    (har : ar2 = ar1) (hrs : rsns2 = rsns1)
    (h : SweepReasonMapInv te0 alen0 src dst trl0 rsns0 ar0 rsns1 ar1) :
    SweepReasonMapInv te0 alen0 src dst trl0 rsns0 ar0 rsns2 ar2 := by
  subst har; subst hrs; exact h

public theorem SweepReasonMapInv.congr_prefix {te0 alen0 src dst : Nat}
    {trl0 rsns0 ar0 rsns1 ar1 ar2 : List (BitVec 32)}
    (hrefs : arenaClauseRefs ar2 dst = arenaClauseRefs ar1 dst)
    (hcl : ∀ r ∈ arenaClauseRefs ar1 dst,
      arenaClauseGarb ar2 r = arenaClauseGarb ar1 r ∧
      arenaClauseLits ar2 r = arenaClauseLits ar1 r)
    (h : SweepReasonMapInv te0 alen0 src dst trl0 rsns0 ar0 rsns1 ar1) :
    SweepReasonMapInv te0 alen0 src dst trl0 rsns0 ar0 rsns1 ar2 := by
  intro idx hidx; have h1 := h idx hidx; dsimp only at h1 ⊢
  by_cases hc1 : rsns0[(trl0[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
      (rsns0[(trl0[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
  · rw [ite_eq_left hc1] at h1 ⊢; exact h1
  · rw [ite_eq_right hc1] at h1 ⊢
    by_cases hlt : (rsns0[(trl0[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat < src
    · rw [ite_eq_left hlt] at h1 ⊢
      obtain ⟨ha, hb, hc, hd, he, hf, hg⟩ := h1
      exact ⟨ha, hb, hc, hd, hrefs ▸ he, (hcl _ he).1.trans hf, (hcl _ he).2.trans hg⟩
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
      vals_true_iff := hw.vals_true_iff
      vals_false_iff := hw.vals_false_iff
      lvl_le := hw.lvl_le
      dec_earliest := hw.dec_earliest
      levels_inhabited := hw.levels_inhabited
      level0_sound := hw.level0_sound
      trail_pos_inv := hw.trail_pos_inv
      level0_rsn_none := hw.level0_rsn_none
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
    {cv p p' : Nat} {oom : BitVec 64} {ar ar' wvec wstk : List (BitVec 32)}
    (hcmp : CompactPrefixOk F_cur cv p ar)
    (hp : p ≤ p') (har : p ≤ ar.length) (har' : p ≤ ar'.length)
    (hpre : ∀ i < p, ar'[i]? = ar[i]?)
    (hwok : ∀ l < 2 * cv, Arena.arenaWatchLargePairsOk (arenaClauseRefs ar p) ar oom cv l
      (Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l))) :
    ∀ l < 2 * cv, Arena.arenaWatchLargePairsOk (arenaClauseRefs ar' p') ar' oom cv l
      (Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l)) := by
  obtain ⟨hcmp_eq, hrefs_eq, _⟩ := compactPrefix_of_prefix_agree hcmp har har' hpre
  refine sc_watchLargePairsOk_mono hwok fun l hl pr hpr => ?_
  have hr_p := ((hwok l hl).2 pr hpr).2.1
  have hwf1 := (hcmp.arena.refs_wf pr.2.toNat hr_p).2.2.1
  have hwf2 := (hcmp.arena.refs_wf pr.2.toNat hr_p).2.2.2.1
  unfold arenaClauseSize at hwf1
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
    {cv p p' : Nat} {oom : BitVec 64} {ar wvec wstk : List (BitVec 32)}
    (hcmp : CompactPrefixOk F_cur cv p ar) (hp : p ≤ p')
    (hwok : ∀ l < 2 * cv, Arena.arenaWatchLargePairsOk (arenaClauseRefs ar p) ar oom cv l
      (Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l))) :
    ∀ l < 2 * cv, Arena.arenaWatchLargePairsOk (arenaClauseRefs ar p') ar oom cv l
      (Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l)) :=
  sc_watchLargePairsOk_mono hwok fun l hl pr hpr =>
    ⟨(arenaClauseRefs_mono_prefix hp hcmp.arena pr.2.toNat ((hwok l hl).2 pr hpr).2.1).1,
      fun ho => ⟨rfl, ho, fun _ => ⟨rfl, rfl⟩⟩⟩

public theorem prefix_cleared_ok {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {ar' : List (BitVec 32)} {fp : Nat}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h sparseCollectArrs vs)
    (hw : CoreWitnessInv F0 F_cur h vs) (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hfp_pos : 0 < fp) (hfp_lt : fp < h.arena_len.toNat)
    (hc0 : CleanIrredChain vs.arena 0 fp) (har' : ar'.length = h.arena_cap.toNat)
    (htail : ∀ i, fp ≤ i → i < h.arena_len.toNat → ar'[i]? = vs.arena[i]?)
    (hmatch : ∀ r ∈ arenaClauseRefs vs.arena fp,
      (ar'[r]?.getD 0#32 &&& 0x00C80000#32) = 0#32 ∧ ar'[r + 1]? = vs.arena[r + 1]? ∧
      ar'[r + 2]? = vs.arena[r + 2]? ∧
      ∀ j < (vs.arena[r + 2]?.getD 0#32).toNat, ar'[r + 3 + j]? = vs.arena[r + 3 + j]?) :
    let vs' := vs.set .arena ar'
    fp ∈ arenaClauseRefs ar' h.arena_len.toNat ∧
    CompactPrefixOk F_cur h.cur_vars.toNat fp ar' ∧
    SweepReasonMapInv h.trail_end.toNat h.arena_len.toNat fp fp
      vs.trail vs.reason ar' vs.reason ar' ∧
    CoreWitnessInv F0 F_cur h vs' ∧
    ArenaVarsNodup h.arena_len.toNat ar' ∧
    (0 < h.cur_level.toNat → CollectReasonsMarked h vs →
      ∀ idx < h.trail_end.toNat,
        let v := (vs.trail[idx]?.getD 0#32).toNat / 2
        let rsn := vs.reason[v]?.getD 0xFFFFFFFF#32
        0 < (vs.level[v]?.getD 0#32).toNat → (rsn &&& 0x80000000#32) = 0#32 →
        fp ≤ rsn.toNat → (arenaHdr ar' rsn.toNat &&& 0x00200000#32) ≠ 0#32) ∧
    (DenseWatchLargeOk h vs → DenseWatchLargeOk h vs') := by
  have har_len : vs.arena.length = h.arena_cap.toNat := by
    have h1 := col_arrLensOk_get hlen (by decide : ArrayFieldTag.arena ∈ sparseCollectArrs)
    exact h1
  have h0_mem : 0 ∈ arenaClauseRefs vs.arena h.arena_len.toNat :=
    arenaClauseRefs_zero_mem hw.arena (by omega)
  obtain ⟨hfp_mem, hfwd0, hbwd0⟩ := cleanIrredChain_mem_next hw.arena hc0 hfp_lt h0_mem
  have hlen_fp : 0 + 3 ≤ fp := by
    cases hc0 with | empty => omega | step hp3 _ _ _ _ => exact hp3
  have hstep_fp : ∀ r ∈ arenaScanRefs vs.arena fp 0 fp,
      arenaNextOff vs.arena h.arena_len.toNat r = arenaNextOff vs.arena fp r ∧
      (arenaNextOff vs.arena fp r = fp ∨ arenaNextOff vs.arena fp r + 3 ≤ fp) := by
    intro r hr; obtain ⟨hr_mem, _, hfl, _, hfit⟩ := hfwd0 fp (Nat.le_refl fp) r hr
    have hna := clean_nextOff_eq (by omega) hfl hfit (Nat.le_of_lt hfp_lt)
    have hnf := clean_nextOff_eq (by omega) hfl hfit (Nat.le_refl fp)
    refine ⟨hna.trans hnf.symm, ?_⟩
    rw [hnf]
    by_cases he : r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat = fp
    · exact Or.inl he
    · right
      have hnxt_mem : r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat ∈
          arenaClauseRefs vs.arena h.arena_len.toNat := by
        have hor := arenaClauseRefs_next_mem hw.arena hr_mem
        rw [hna] at hor; exact hor.resolve_left (by omega)
      have hnxt_in := hbwd0 _ hnxt_mem (Nat.zero_le _) (by omega)
      have hnxt_f := hfwd0 fp (Nat.le_refl fp) _ hnxt_in
      omega
  have hrefs_fp_eq : arenaClauseRefs ar' fp = arenaClauseRefs vs.arena fp := by
    refine arenaClauseRefs_congr fun r hr => ?_
    obtain ⟨hfl', _, hr2', _⟩ := hmatch r hr
    obtain ⟨_, _, hfl, _, hfit⟩ := hfwd0 fp (Nat.le_refl fp) r hr
    have h1 := clean_nextOff_eq (by omega) hfl' (by rw [hr2']; exact hfit) (Nat.le_refl fp)
    have h2 := clean_nextOff_eq (by omega) hfl hfit (Nat.le_refl fp)
    rw [h1, h2, hr2']
  have hmeta_fp : ∀ r ∈ arenaClauseRefs ar' fp,
      r ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧ r < fp ∧
      (ar'[r]?.getD 0#32 &&& 0x00800000#32) = 0#32 ∧
      (ar'[r]?.getD 0#32 &&& 0x00080000#32) = 0#32 ∧
      arenaClauseSize ar' r = arenaClauseSize vs.arena r ∧
      arenaClauseGarb ar' r = false ∧
      arenaClauseLits ar' r = arenaClauseLits vs.arena r := by
    intro r hr; rw [hrefs_fp_eq] at hr
    obtain ⟨hr_k, hr_lt, _, _, _⟩ := hfwd0 fp (Nat.le_refl fp) r hr
    obtain ⟨hfl', _, hr2', hlits'⟩ := hmatch r hr
    have hbits := bv32_mask_00C80000_props _ hfl'
    have hsz_eq : arenaClauseSize ar' r = arenaClauseSize vs.arena r := by
      unfold arenaClauseSize; rw [hr2']
    have hgarb' : arenaClauseGarb ar' r = false := by
      unfold arenaClauseGarb arenaHdr; simp [hbits.2.1]
    have hbd_k : r + 3 + arenaClauseSize vs.arena r ≤ vs.arena.length := by
      obtain ⟨_, _, hwf1, hwf2, _⟩ := hw.arena.refs_wf r hr_k
      unfold arenaClauseSize at hwf1 ⊢
      have := hb.arena_len_le; rw [har_len]; omega
    have hbd_k' : r + 3 + arenaClauseSize ar' r ≤ ar'.length := by
      rw [hsz_eq, har', ← har_len]; exact hbd_k
    exact ⟨hr_k, hr_lt, hbits.1, hbits.2.1, hsz_eq, hgarb',
      arenaClauseLits_eq_of_hold hbd_k hbd_k' hsz_eq
        fun j hj => hlits' j hj⟩
  have hstep_fp' : ∀ r ∈ arenaScanRefs ar' fp 0 fp,
      arenaNextOff ar' h.arena_len.toNat r = arenaNextOff ar' fp r ∧
      (arenaNextOff ar' fp r = fp ∨ arenaNextOff ar' fp r + 3 ≤ fp) := by
    intro r hr; obtain ⟨hr_k, _, hsh', _, _⟩ := hmeta_fp r hr
    have hr_v : r ∈ arenaClauseRefs vs.arena fp := by rw [← hrefs_fp_eq]; exact hr
    obtain ⟨hfl', _, hr2', _⟩ := hmatch r hr_v
    obtain ⟨_, _, _, _, hfit⟩ := hfwd0 fp (Nat.le_refl fp) r hr_v
    have hna := clean_nextOff_eq (by omega) hfl' (by rw [hr2']; exact hfit) (Nat.le_of_lt hfp_lt)
    have hnf := clean_nextOff_eq (by omega) hfl' (by rw [hr2']; exact hfit) (Nat.le_refl fp)
    refine ⟨hna.trans hnf.symm, ?_⟩
    rw [hnf, hr2']
    rcases (hstep_fp r hr_v).2 with heq | hlt3
    · rw [clean_nextOff_eq (by omega) (hfwd0 fp (Nat.le_refl fp) r hr_v).2.2.1
        hfit (Nat.le_refl fp)] at heq; exact Or.inl heq
    · rw [clean_nextOff_eq (by omega) (hfwd0 fp (Nat.le_refl fp) r hr_v).2.2.1
        hfit (Nat.le_refl fp)] at hlt3; exact Or.inr hlt3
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
      (if r < fp then ar'[r]? = ar'[r]? else ar'[r]? = vs.arena[r]?) ∧
      arenaClauseSize ar' r = arenaClauseSize vs.arena r ∧
      arenaClauseGarb ar' r = arenaClauseGarb vs.arena r ∧
      arenaClauseLits ar' r = arenaClauseLits vs.arena r := fun r hr => by
    have hrk : r ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by rw [← hrefs_k_eq]; exact hr
    by_cases hlt : r < fp
    · have hrf : r ∈ arenaClauseRefs ar' fp := by
        rw [hrefs_fp_eq]; exact hbwd0 r hrk (Nat.zero_le _) hlt
      have hm := hmeta_fp r hrf
      have hrf0 : r ∈ arenaClauseRefs vs.arena fp := by rw [← hrefs_fp_eq]; exact hrf
      have hgb0 : arenaClauseGarb vs.arena r = false := by
        have hfl0 := (hfwd0 fp (Nat.le_refl fp) r hrf0).2.2.1
        unfold arenaClauseGarb arenaHdr; simp [(bv32_mask_00C80000_props _ hfl0).2.1]
      exact ⟨by simp [hlt], hm.2.2.2.2.1, hm.2.2.2.2.2.1.trans hgb0.symm, hm.2.2.2.2.2.2⟩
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
      exact ⟨by simp only [hlt, ↓reduceIte]; exact htail r (by omega) hlt_r, hsz_e, hgb_e,
        arenaClauseLits_eq_of_hold hbd2 hbd1 hsz_e fun j hj => by
          unfold arenaClauseSize at hwf1 hj
          exact htail (r + 3 + j) (by omega) (by omega)⟩
  have hcmp' : CompactPrefixOk F_cur h.cur_vars.toNat fp ar' := by
    refine ⟨⟨Or.inr hlen_fp, ?_, ?_, ?_, ?_⟩, ?_, ?_, fun r hr _ => ?_⟩
    · intro r hr; have hm := hmeta_fp r hr; have hwf := hw.arena.refs_wf r hm.1
      have hr0 : r ∈ arenaClauseRefs vs.arena fp := by rw [← hrefs_fp_eq]; exact hr
      obtain ⟨hfl', _, hr2', _⟩ := hmatch r hr0
      obtain ⟨_, _, _, _, hfit⟩ := hfwd0 fp (Nat.le_refl fp) r hr0
      have hnf := clean_nextOff_eq (by omega) hfl' (by rw [hr2']; exact hfit) (Nat.le_refl fp)
      have hn_s := (hstep_fp r hr0).2
      have hnf0 := clean_nextOff_eq (by omega)
        (hfwd0 fp (Nat.le_refl fp) r hr0).2.2.1 hfit (Nat.le_refl fp)
      have hnf_e : arenaNextOff ar' fp r = r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat := by
        rw [hnf, hr2']
      have hnf0_e : arenaNextOff vs.arena fp r = r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat := hnf0
      rw [hnf_e]; rw [hnf0_e] at hn_s
      exact ⟨by omega, by rw [hm.2.2.2.2.1]; exact hwf.2.1,
        by unfold arenaClauseSize; rw [hr2']; omega, hfit, hn_s⟩
    · intro r hr hsh; exact absurd (hmeta_fp r hr).2.2.1 hsh
    · intro r hr hng l hl; have hm := hmeta_fp r hr
      have hr0 : r ∈ arenaClauseRefs vs.arena fp := by rw [← hrefs_fp_eq]; exact hr
      have hgb0 : arenaClauseGarb vs.arena r = false := by
        have hfl0 := (hfwd0 fp (Nat.le_refl fp) r hr0).2.2.1
        unfold arenaClauseGarb arenaHdr; simp [(bv32_mask_00C80000_props _ hfl0).2.1]
      rw [hm.2.2.2.2.2.2] at hl; exact hw.arena.lits_lt r hm.1 hgb0 l hl
    · intro r hr hng; have hm := hmeta_fp r hr
      have hr0 : r ∈ arenaClauseRefs vs.arena fp := by rw [← hrefs_fp_eq]; exact hr
      have hgb0 : arenaClauseGarb vs.arena r = false := by
        have hfl0 := (hfwd0 fp (Nat.le_refl fp) r hr0).2.2.1
        unfold arenaClauseGarb arenaHdr; simp [(bv32_mask_00C80000_props _ hfl0).2.1]
      rw [hm.2.2.2.2.2.2]; exact hw.arena.entails r hm.1 hgb0
    · intro r hr; have hm := hmeta_fp r hr; exact ⟨hm.2.2.1, hm.2.2.2.2.2.1⟩
    · intro r hr hng; have hm := hmeta_fp r hr
      have hr0 : r ∈ arenaClauseRefs vs.arena fp := by rw [← hrefs_fp_eq]; exact hr
      have hgb0 : arenaClauseGarb vs.arena r = false := by
        have hfl0 := (hfwd0 fp (Nat.le_refl fp) r hr0).2.2.1
        unfold arenaClauseGarb arenaHdr; simp [(bv32_mask_00C80000_props _ hfl0).2.1]
      rw [hm.2.2.2.2.2.2]; exact hnd r hm.1 hgb0
    · have hm := hmeta_fp r hr
      have hr0 : r ∈ arenaClauseRefs vs.arena fp := by rw [← hrefs_fp_eq]; exact hr
      obtain ⟨_, hr1', hr2', _⟩ := hmatch r hr0
      have hgb0 : ((vs.arena[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
        have hfl0 := (hfwd0 fp (Nat.le_refl fp) r hr0).2.2.1
        simp [(bv32_mask_00C80000_props _ hfl0).2.1]
      simpa [hr1', hr2'] using hw.srch_ok r hm.1 hgb0
  have hrm' : SweepReasonMapInv h.trail_end.toNat h.arena_len.toNat fp fp
      vs.trail vs.reason ar' vs.reason ar' := by
    intro idx hidx; dsimp only; split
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
        exact ⟨hm.2.1, hlt8, hne, hlg, hrf, hm.2.2.2.2.2.1, rfl⟩
      · rfl
  have ha' : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' := by
    refine ⟨hw.arena.len_ok, ?_, ?_, ?_, ?_⟩
    · intro r hr
      have hrk : r ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by rw [← hrefs_k_eq]; exact hr
      have hwf := hw.arena.refs_wf r hrk
      have hnx_e : arenaNextOff ar' h.arena_len.toNat r =
          arenaNextOff vs.arena h.arena_len.toNat r := by
        by_cases hlt : r < fp
        · have hrf : r ∈ arenaClauseRefs ar' fp := by
            rw [hrefs_fp_eq]; exact hbwd0 r hrk (Nat.zero_le _) hlt
          have hr0 : r ∈ arenaClauseRefs vs.arena fp := by rw [← hrefs_fp_eq]; exact hrf
          obtain ⟨h1, _⟩ := hstep_fp' r hrf; obtain ⟨h2, _⟩ := hstep_fp r hr0
          have hfl0 := (hfwd0 fp (Nat.le_refl fp) r hr0).2.2.1
          have hfit0 := (hfwd0 fp (Nat.le_refl fp) r hr0).2.2.2.2
          obtain ⟨hfl', _, hr2', _⟩ := hmatch r hr0
          rw [h1, h2, clean_nextOff_eq (by omega) hfl' (by rw [hr2']; exact hfit0) (Nat.le_refl fp),
            clean_nextOff_eq (by omega) hfl0 hfit0 (Nat.le_refl fp), hr2']
        · exact arenaNextOff_congr_block (htail r (by omega) (by omega))
            (htail (r + 2) (by omega) (by omega)) (fun i hi1 hi2 => htail i (by omega) (by omega))
      rw [hnx_e, (hcl_k r hr).2.1]; exact hwf
    · intro r hr hsh
      have hrk : r ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by rw [← hrefs_k_eq]; exact hr
      by_cases hlt : r < fp
      · have hrf : r ∈ arenaClauseRefs ar' fp := by
          rw [hrefs_fp_eq]; exact hbwd0 r hrk (Nat.zero_le _) hlt
        exact absurd (hmeta_fp r hrf).2.2.1 hsh
      · have hh0 := (hcl_k r hr).1; simp only [hlt, ↓reduceIte] at hh0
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
        have hrk : r ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by
          rw [← hrefs_k_eq]; exact hr
        have hwf := hw.arena.refs_wf r hrk
        have hgb0 : ((vs.arena[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
          have hg := (hcl_k r hr).2.2.1
          change arenaClauseGarb vs.arena r = false
          rw [← hg]; exact hng
        have hs0 := hw.srch_ok r hrk hgb0
        by_cases hlt : r < fp
        · have hrf : r ∈ arenaClauseRefs ar' fp := by
            rw [hrefs_fp_eq]; exact hbwd0 r hrk (Nat.zero_le _) hlt
          have hr0 : r ∈ arenaClauseRefs vs.arena fp := by rw [← hrefs_fp_eq]; exact hrf
          obtain ⟨_, hr1', hr2', _⟩ := hmatch r hr0
          simpa [hr1', hr2'] using hs0
        · simpa [htail (r + 1) (by omega) (by omega),
            htail (r + 2) (by omega) (by omega)] using hs0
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
        have hne0 : vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠
            0xFFFFFFFF#32 := hne
        have hlg0 : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD
            0xFFFFFFFF#32 &&& 0x80000000#32) = 0#32 := hlg
        have hri := hw.reason_inv idx hidx hne0
        rw [ite_eq_right (fun h0 => h0 hlg0)] at hri
        have hr1' : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat ∈
            arenaClauseRefs ar' h.arena_len.toNat := by rw [hrefs_k_eq]; exact hri.1
        rw [(hcl_k _ hr1').2.2.2]
        exact hw.reason_lit_mem idx hidx hne0 hlg0 }
  have hnd' : ArenaVarsNodup h.arena_len.toNat ar' := fun r hr hng => by
    have hrk : r ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by rw [← hrefs_k_eq]; exact hr
    rw [(hcl_k r hr).2.2.1] at hng; rw [(hcl_k r hr).2.2.2]
    exact hnd r hrk hng
  refine ⟨hfp_k', hcmp', hrm', hw', hnd', fun _ hrmk idx hidx hlv hlg hge => ?_, ?_⟩
  · have hmk := hrmk idx hidx hlv hlg
    have hne :
        vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 :=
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
    have hwf1 := (hw.arena.refs_wf _ hrk).2.2.1
    have hwf2 := (hw.arena.refs_wf _ hrk).2.2.2.1
    unfold arenaClauseSize at hwf1
    have hrk' : pr.2.toNat ∈ arenaClauseRefs ar' h.arena_len.toNat := hrefs_k_eq ▸ hrk
    refine ⟨hrk', fun ho => ⟨?_, ho, fun hng => ?_⟩⟩
    · by_cases hlt : pr.2.toNat < fp
      · have hr0 := hbwd0 _ hrk (Nat.zero_le _) hlt
        have hfl0 := (hfwd0 fp (Nat.le_refl fp) _ hr0).2.2.1
        have hfl' := (hmatch _ hr0).1
        rw [(bv32_mask_00C80000_props _ hfl').2.1, (bv32_mask_00C80000_props _ hfl0).2.1]
      · rw [htail _ (by omega) (by omega)]
    · have hs0 := hw.srch_ok _ hrk hng
      by_cases hlt : pr.2.toNat < fp
      · have hr0 := hbwd0 _ hrk (Nat.zero_le _) hlt
        have hlits := (hmatch _ hr0).2.2.2
        exact ⟨by simpa using hlits 0 (by omega),
          by simpa [show pr.2.toNat + 3 + 1 = pr.2.toNat + 4 by omega] using hlits 1 (by omega)⟩
      · exact ⟨htail _ (by omega) (by omega), htail _ (by omega) (by omega)⟩

private theorem cleanIrredChain_mem_refs {ar : List (BitVec 32)} {fp : Nat} :
    ∀ {p mid : Nat}, CleanIrredChain ar p mid → CleanIrredChain ar mid fp → mid < fp →
      ∀ f, fp - p ≤ f → mid ∈ arenaScanRefs ar fp p f
  | p, _, .empty, hc2, hlt, f, hf => by
    cases hc2 with
    | empty => omega
    | @step _ _ hp3 _ _ _ _ =>
      have hf1 : f = (f - 1) + 1 := by omega
      rw [hf1, arenaScanRefs.eq_2]; simp [hp3]
  | p, mid, .step hp3 hfl hsz hfit htl, hc2, hlt, f, hf => by
    have hf1 : f = (f - 1) + 1 := by omega
    have hmf := hc2.le
    have htl_le := htl.le
    have hnx := clean_nextOff_eq (by omega) hfl (by omega) (Nat.le_refl fp)
    rw [hf1, arenaScanRefs.eq_2]
    simp only [show p + 3 ≤ fp by omega, ↓reduceIte, hnx, List.mem_cons]
    right; exact cleanIrredChain_mem_refs htl hc2 hlt (f - 1) (by omega)

/-- Loop invariant for clearing `PH_RSN` across `[0, fp)` in pre-sweep. -/
@[expose] public def PreSweepClrInv (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (fp : Nat) (cp : BitVec 64) (mL : Mem 64) : Prop :=
  cp.toNat ≤ fp ∧ CleanIrredChain vs.arena 0 cp.toNat ∧ CleanIrredChain vs.arena cp.toNat fp ∧
  (cp.toNat < fp → cp.toNat ∈ arenaClauseRefs vs.arena fp) ∧
  ∃ arL : List (BitVec 32), arL.length = h.arena_cap.toNat ∧
    (∀ i, cp.toNat ≤ i → i < h.arena_len.toNat → arL[i]? = vs.arena[i]?) ∧
    (∀ r ∈ arenaClauseRefs vs.arena fp, r < cp.toNat →
      (arL[r]?.getD 0#32 &&& 0x00C80000#32) = 0#32 ∧ arL[r + 1]? = vs.arena[r + 1]? ∧
      arL[r + 2]? = vs.arena[r + 2]? ∧
      ∀ j < (vs.arena[r + 2]?.getD 0#32).toNat, arL[r + 3 + j]? = vs.arena[r + 3 + j]?) ∧
    (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs (vs.set .arena arL) ⋆ R) mL

public theorem preSweep_clr_step {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {fp : Nat} {cp : BitVec 64} {arL : List (BitVec 32)} {m' : Mem 64}
    (hb : DenseHdrBounds h) (hfp_lt : fp < h.arena_len.toNat) (hcp_lt : cp.toNat < fp)
    (hc_done : CleanIrredChain vs.arena 0 cp.toNat) (hc_rem : CleanIrredChain vs.arena cp.toNat fp)
    (hcp_in : cp.toNat ∈ arenaClauseRefs vs.arena fp) (harL_l : arL.length = h.arena_cap.toNat)
    (htailL : ∀ i, cp.toNat ≤ i → i < h.arena_len.toNat → arL[i]? = vs.arena[i]?)
    (hmatchL : ∀ r ∈ arenaClauseRefs vs.arena fp, r < cp.toNat →
      (arL[r]?.getD 0#32 &&& 0x00C80000#32) = 0#32 ∧ arL[r + 1]? = vs.arena[r + 1]? ∧
      arL[r + 2]? = vs.arena[r + 2]? ∧
      ∀ j < (vs.arena[r + 2]?.getD 0#32).toNat, arL[r + 3 + j]? = vs.arena[r + 3 + j]?)
    {hdr sz : BitVec 32} (hhdr : hdr = arL[cp.toNat]'(by have := hb.arena_len_le; omega))
    (hsz : sz = arL[cp.toNat + 2]'(by
      cases hc_rem with | empty => omega | step _ _ _ _ _ => have := hb.arena_len_le; omega))
    (ar' : List (BitVec 32))
    (har' : ar' = if (hdr &&& 0x00200000#32) ≠ 0#32 then arL.set cp.toNat (hdr &&& ~~~0x00200000#32)
      else arL)
    (hm' : (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs (vs.set .arena ar') ⋆ R) m') :
    let cp' := cp + 3#64 + sz.setWidth 64
    PreSweepClrInv hp h vs R fp cp' m' := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  cases hc_rem with
  | empty => omega
  | @step _ _ hcp3 hfl hsz3 hfit htl =>
    have hcp_lt_al : cp.toNat < h.arena_len.toNat := by omega
    have hcp2_lt_al : cp.toNat + 2 < h.arena_len.toNat := by omega
    have hhdr_v : vs.arena[cp.toNat]? = some hdr := by
      rw [← htailL _ (Nat.le_refl _) hcp_lt_al, hhdr, List.getElem?_eq_getElem]
    have hsz_v : vs.arena[cp.toNat + 2]? = some sz := by
      rw [← htailL _ (by omega) hcp2_lt_al, hsz, List.getElem?_eq_getElem]
    have hsz_eq : (vs.arena[cp.toNat + 2]?.getD 0#32).toNat = sz.toNat := by rw [hsz_v]; rfl
    have hcp'_eq : (cp + 3#64 + sz.setWidth 64).toNat = cp.toNat + 3 + sz.toNat := by
      have hcap := hb.arena_cap_lt; have hlen := hb.arena_len_le
      have hdb : dimacsBound = 2 ^ 28 := rfl
      have h1 : cp.toNat + 3 + sz.toNat < 2 ^ 64 := by rw [← hsz_eq]; omega
      rw [BitVec.toNat_add, BitVec.toNat_add, bv32_setWidth64_toNat]
      simp only [show (3#64).toNat = 3 from rfl]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hc_done' : CleanIrredChain vs.arena 0 (cp.toNat + 3 + sz.toNat) :=
      hc_done.snoc (p' := cp.toNat + 3 + sz.toNat) (by omega) hfl hsz3 (by rw [hsz_eq])
    have hfl_hdr : (hdr &&& 0x00C80000#32) = 0#32 := by rwa [hhdr_v, Option.getD_some] at hfl
    have har'_len : ar'.length = h.arena_cap.toNat := by
      rw [har']; split <;> simp [harL_l]
    have htail' : ∀ i, cp.toNat + 3 + sz.toNat ≤ i → i < h.arena_len.toNat →
        ar'[i]? = vs.arena[i]? := fun i hi1 hi2 => by
      rw [har']; split
      · rw [List.getElem?_set_ne (by omega)]; exact htailL i (by omega) hi2
      · exact htailL i (by omega) hi2
    have hmatch' : ∀ r ∈ arenaClauseRefs vs.arena fp, r < cp.toNat + 3 + sz.toNat →
        (ar'[r]?.getD 0#32 &&& 0x00C80000#32) = 0#32 ∧ ar'[r + 1]? = vs.arena[r + 1]? ∧
        ar'[r + 2]? = vs.arena[r + 2]? ∧
        ∀ j < (vs.arena[r + 2]?.getD 0#32).toNat, ar'[r + 3 + j]? = vs.arena[r + 3 + j]? := by
      intro r hr hr_lt
      by_cases hrc : r = cp.toNat
      · subst r
        have hfl_ar' : (ar'[cp.toNat]?.getD 0#32 &&& 0x00C80000#32) = 0#32 := by
          rw [har']; split
          · rw [List.getElem?_set_self (by rw [harL_l]; have := hb.arena_len_le; omega),
              Option.getD_some, (bv32_bit21_clear_pres hdr).2.2]; exact hfl_hdr
          · rw [List.getElem?_eq_getElem (by rw [harL_l]; have := hb.arena_len_le; omega),
              ← hhdr, Option.getD_some]; exact hfl_hdr
        have hr1' : ar'[cp.toNat + 1]? = vs.arena[cp.toNat + 1]? := by
          rw [har']; split
          · rw [List.getElem?_set_ne (by omega)]; exact htailL _ (by omega) (by omega)
          · exact htailL _ (by omega) (by omega)
        have hr2' : ar'[cp.toNat + 2]? = vs.arena[cp.toNat + 2]? := by
          rw [har']; split
          · rw [List.getElem?_set_ne (by omega)]; exact htailL _ (by omega) (by omega)
          · exact htailL _ (by omega) (by omega)
        refine ⟨hfl_ar', hr1', hr2', fun j hj => ?_⟩
        have hlt_j : cp.toNat + 3 + j < h.arena_len.toNat := by rw [hsz_eq] at hj; omega
        rw [har']; split
        · rw [List.getElem?_set_ne (by omega)]; exact htailL _ (by omega) hlt_j
        · exact htailL _ (by omega) hlt_j
      · have hr_sc : r ∈ arenaScanRefs vs.arena fp 0 fp := hr
        have hrcp : r < cp.toNat := by
          rcases Nat.lt_trichotomy r cp.toNat with hlt | heq | hgt
          · exact hlt
          · exact absurd heq hrc
          · have hd := arenaScanRefs_disjoint hcp_in hr hgt
            have hn := clean_nextOff_eq hcp3 hfl hfit (Nat.le_refl fp)
            rw [hn, hsz_eq] at hd; omega
        have hbd_r :=
          cleanIrredChain_disjoint_lt hc_done (.step hcp3 hfl hsz3 hfit htl) r hr_sc hrcp
        have hm0 := hmatchL r hr hrcp
        refine ⟨?_, ?_, ?_, fun j hj => ?_⟩
        · rw [har']; split
          · rw [List.getElem?_set_ne (by omega)]; exact hm0.1
          · exact hm0.1
        · rw [har']; split
          · rw [List.getElem?_set_ne (by omega)]; exact hm0.2.1
          · exact hm0.2.1
        · rw [har']; split
          · rw [List.getElem?_set_ne (by omega)]; exact hm0.2.2.1
          · exact hm0.2.2.1
        · rw [har']; split
          · rw [List.getElem?_set_ne (by omega)]; exact hm0.2.2.2 j hj
          · exact hm0.2.2.2 j hj
    have hfit' : cp.toNat + 3 + sz.toNat ≤ fp := by rw [← hsz_eq]; exact hfit
    have htl' : CleanIrredChain vs.arena (cp.toNat + 3 + sz.toNat) fp := by
      rw [← hsz_eq]; exact htl
    refine ⟨by rw [hcp'_eq]; exact hfit', by rw [hcp'_eq]; exact hc_done',
      by rw [hcp'_eq]; exact htl', fun hlt' => ?_,
      ar', har'_len, by rw [hcp'_eq]; exact htail', by rw [hcp'_eq]; exact hmatch', hm'⟩
    rw [hcp'_eq] at hlt' ⊢
    exact cleanIrredChain_mem_refs hc_done' htl' hlt' fp (Nat.le_refl _)

/-! ## 6. Sweep Loop & Watch-Slice Bridges -/

public theorem SweepReasonMapInv.skip {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr}
    {vs0 : ArrVals} {rsnsL arL : List (BitVec 32)} {src nsrc dst : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0)
    (hsrc_ref : src ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hnsrc : nsrc = arenaNextOff vs0.arena h0.arena_len.toNat src)
    (hskip : arenaClauseGarb vs0.arena src = true ∨ arenaClauseSize vs0.arena src < 3 ∨
      h0.arena_len.toNat < src + 3 + arenaClauseSize vs0.arena src)
    (hrm : SweepReasonMapInv h0.trail_end.toNat h0.arena_len.toNat src dst
      vs0.trail vs0.reason vs0.arena rsnsL arL) :
    SweepReasonMapInv h0.trail_end.toNat h0.arena_len.toNat nsrc dst
      vs0.trail vs0.reason vs0.arena rsnsL arL := by
  intro idx hidx; have h := hrm idx hidx; dsimp only at h ⊢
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

public theorem SweepReasonMapInv.keep_step {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 : FullHdr} {vs0 : ArrVals} {rsnsL arL ar' rsns' : List (BitVec 32)}
    {src nsrc dst new_sz : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0)
    (hsrc_ref : src ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hnsrc : nsrc = arenaNextOff vs0.arena h0.arena_len.toNat src)
    (hdst_le_src : dst ≤ src) (hsrc_lt8 : src < 0x80000000)
    (hrm : SweepReasonMapInv h0.trail_end.toNat h0.arena_len.toNat src dst
      vs0.trail vs0.reason vs0.arena rsnsL arL)
    (happend :
      arenaClauseRefs ar' (dst + 3 + new_sz) = arenaClauseRefs arL dst ++ [dst] ∧
      (∀ r ∈ arenaClauseRefs arL dst,
        arenaClauseGarb ar' r = arenaClauseGarb arL r ∧
        arenaClauseLits ar' r = arenaClauseLits arL r) ∧
      arenaClauseGarb ar' dst = false ∧ arenaClauseLits ar' dst = arenaClauseLits vs0.arena src)
    (hrsns_other : ∀ idx < h0.trail_end.toNat,
      vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠ BitVec.ofNat 32 src →
      rsns'[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
        rsnsL[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32)
    (hrsns_src : ∀ idx < h0.trail_end.toNat,
      vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 src →
      rsns'[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 dst) :
    SweepReasonMapInv h0.trail_end.toNat h0.arena_len.toNat nsrc (dst + 3 + new_sz)
      vs0.trail vs0.reason vs0.arena rsns' ar' := by
  intro idx hidx; have h := hrm idx hidx; dsimp only at h ⊢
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
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      obtain ⟨hrefs', hhold', _, _⟩ := happend
      exact ⟨by omega, h2, h3, h4, by rw [hrefs', List.mem_append]; exact Or.inl h5,
        (hhold' _ h5).1.trans h6, (hhold' _ h5).2.trans h7⟩
    · by_cases hreq : r0.toNat = src
      · have hr_bv : r0 = BitVec.ofNat 32 src :=
          BitVec.eq_of_toNat_eq (by rw [hreq, bv32_ofNat_toNat (by omega)])
        have hlt_nsrc : r0.toNat < nsrc := by rw [hnsrc, hreq]; omega
        rw [ite_eq_left hlt_nsrc]
        rw [hs hr_bv]
        have hdst_bv : (BitVec.ofNat 32 dst).toNat = dst := bv32_ofNat_toNat (by omega)
        have hdst_ne : BitVec.ofNat 32 dst ≠ 0xFFFFFFFF#32 := fun he => by
          have := congrArg BitVec.toNat he; rw [hdst_bv] at this; simp at this; omega
        obtain ⟨hrefs', _, hng_d, hlits_d⟩ := happend
        exact ⟨by omega, by omega, hdst_ne, (bv32_lt_highbit_iff _).mp (by rw [hdst_bv]; omega),
          by rw [hdst_bv, hrefs', List.mem_append, List.mem_singleton]; exact Or.inr rfl,
          by rw [hdst_bv]; exact hng_d, by rw [hdst_bv, hreq]; exact hlits_d⟩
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
    (hrm : SweepReasonMapInv h0.trail_end.toNat h0.arena_len.toNat h0.arena_len.toNat dst
      vs0.trail vs0.reason vs0.arena vsL.reason vsL.arena) (hdst_lt : dst < 2 ^ 64) :
    CoreWitnessInv F0 F_cur (hL.set_arena_len (BitVec.ofNat 64 dst)) vsL := by
  have hdst_eq : (BitVec.ofNat 64 dst).toNat = dst := Nat.mod_eq_of_lt hdst_lt
  have hwat : ModeWatchesInv F_cur hL.cur_vars.toNat dst hL.wlen.toNat hL.dense_mode
      vsL.arena vsL.watch_vec vsL.watch_stk :=
    modeWatchesInv_of_watchSliceLtOk hdk hlt hlay hkeep
  have hrm_get : ∀ idx < h0.trail_end.toNat,
      let v := (vs0.trail[idx]?.getD 0#32).toNat / 2
      let r0 := vs0.reason[v]?.getD 0xFFFFFFFF#32
      let rL := vsL.reason[v]?.getD 0xFFFFFFFF#32
      (r0 = 0xFFFFFFFF#32 ∨ (r0 &&& 0x80000000#32) ≠ 0#32 → rL = r0) ∧
      (r0 ≠ 0xFFFFFFFF#32 → (r0 &&& 0x80000000#32) = 0#32 →
        rL.toNat < dst ∧ rL.toNat < 0x80000000 ∧ rL ≠ 0xFFFFFFFF#32 ∧
        (rL &&& 0x80000000#32) = 0#32 ∧ rL.toNat ∈ arenaClauseRefs vsL.arena dst ∧
        arenaClauseGarb vsL.arena rL.toNat = false ∧
        arenaClauseLits vsL.arena rL.toNat = arenaClauseLits vs0.arena r0.toNat) := by
    intro idx hidx; have h := hrm idx hidx; dsimp only at h ⊢; constructor
    · intro hc1; split at h; exact h; exact absurd hc1 ‹_›
    · intro hne hlg
      have hc1 : ¬ (vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
          0xFFFFFFFF#32 ∨ (vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
            0x80000000#32) ≠ 0#32) := fun hc => hc.elim hne (fun h0 => h0 hlg)
      split at h; exact absurd ‹_› hc1
      have hri := hw0.reason_inv idx hidx hne; rw [ite_eq_right (fun h0 => h0 hlg)] at hri
      have hlt' : (vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat <
          h0.arena_len.toNat := by have := (hw0.arena.refs_wf _ hri.1).1; omega
      split at h; exact h; exact absurd hlt' ‹_›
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
    vals_true_iff := fun l hl => by
      simp only [FullHdr.set_arena_len, hcv, hvals, htrl, hte] at hl ⊢; exact hw0.vals_true_iff l hl
    vals_false_iff := fun l hl => by
      simp only [FullHdr.set_arena_len, hcv, hvals, htrl, hte] at hl ⊢
      exact hw0.vals_false_iff l hl
    lvl_le := fun i hi => by
      simp only [FullHdr.set_arena_len, hte, hlvl, htrl, hcl] at hi ⊢; exact hw0.lvl_le i hi
    dec_earliest := fun i j hi hj hlv hdec => by
      simp only [FullHdr.set_arena_len, hte, hlvl, htrl] at hi hj hlv hdec ⊢
      have hr0_ff : vs0.reason[(vs0.trail[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
          0xFFFFFFFF#32 := by
        obtain ⟨h1, h2⟩ := hrm_get j hj
        by_cases hc1 : vs0.reason[(vs0.trail[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
            0xFFFFFFFF#32 ∨ (vs0.reason[(vs0.trail[j]?.getD 0#32).toNat / 2]?.getD
              0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
        · exact (h1 hc1).symm.trans hdec.2
        · have hne : vs0.reason[(vs0.trail[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠
              0xFFFFFFFF#32 := fun h => hc1 (Or.inl h)
          have hlg := Classical.byContradiction fun h => hc1 (Or.inr h)
          exact absurd hdec.2 (h2 hne hlg).2.2.1
      exact hw0.dec_earliest i j hi hj hlv ⟨hdec.1, hr0_ff⟩
    levels_inhabited := fun L h1 h2 => by
      simp only [FullHdr.set_arena_len, hcl, hte, hlvl, htrl] at h2 ⊢
      exact hw0.levels_inhabited L h1 h2
    level0_sound := fun i hi h0' => by
      simp only [FullHdr.set_arena_len, hte, htrl, hlvl] at hi h0' ⊢
      exact hw0.level0_sound i hi h0'
    trail_pos_inv := fun i hi => by
      simp only [FullHdr.set_arena_len, hte, htp, htrl] at hi ⊢; exact hw0.trail_pos_inv i hi
    level0_rsn_none := fun idx hidx h0' => by
      simp only [FullHdr.set_arena_len, hte, htrl, hlvl] at hidx h0' ⊢
      rw [(hrm_get idx hidx).1 (Or.inl (hw0.level0_rsn_none idx hidx h0'))]
      exact hw0.level0_rsn_none idx hidx h0'
    frame_trail_lt := fun L hL => by
      simp only [FullHdr.set_arena_len, hcl, hft, hte] at hL ⊢; exact hw0.frame_trail_lt L hL
    frame_trail_mono := fun L1 L2 h1 h2 => by
      simp only [FullHdr.set_arena_len, hcl, hft] at h2 ⊢; exact hw0.frame_trail_mono L1 L2 h1 h2
    frame_trail_before_lt := fun L h1 h2 i hi => by
      simp only [FullHdr.set_arena_len, hcl, hft, hlvl, htrl] at h2 hi ⊢
      exact hw0.frame_trail_before_lt L h1 h2 i hi
    reason_inv := fun idx hidx hne => by
      simp only [FullHdr.set_arena_len, hte, htrl, hlvl, hcv, hdst_eq] at hidx hne ⊢
      obtain ⟨h1, h2⟩ := hrm_get idx hidx
      by_cases hc1 : vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
          0xFFFFFFFF#32 ∨ (vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD
            0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
      · rw [h1 hc1] at hne ⊢
        have hri := hw0.reason_inv idx hidx hne
        rcases hc1 with hff | hhi
        · exact absurd hff hne
        · simpa [hhi] using hri
      · have hne0 : vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠
            0xFFFFFFFF#32 := fun h => hc1 (Or.inl h)
        have hlg0 := Classical.byContradiction fun h => hc1 (Or.inr h)
        obtain ⟨_, _, _, hlgL, hrefL, hngL, hlitsL⟩ := h2 hne0 hlg0
        have hri := hw0.reason_inv idx hidx hne0; rw [ite_eq_right (fun h => h hlg0)] at hri
        rw [ite_eq_right (fun h => h hlgL)]
        exact ⟨hrefL, hngL, fun q hq => by rw [hlitsL] at hq; exact hri.2.2 q hq⟩
    reason_lit_mem := fun idx hidx hne hlg => by
      simp only [FullHdr.set_arena_len, hte, htrl] at hidx hne hlg ⊢
      obtain ⟨h1, h2⟩ := hrm_get idx hidx
      by_cases hc1 : vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
          0xFFFFFFFF#32 ∨ (vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD
            0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
      · rw [h1 hc1] at hne hlg
        rcases hc1 with hff | hhi; exact absurd hff hne; exact absurd hlg hhi
      · have hne0 : vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠
            0xFFFFFFFF#32 := fun h => hc1 (Or.inl h)
        have hlg0 := Classical.byContradiction fun h => hc1 (Or.inr h)
        rw [(h2 hne0 hlg0).2.2.2.2.2.2]
        exact hw0.reason_lit_mem idx hidx hne0 hlg0 }

public theorem level0WitnessInv_to_core {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (hl0 : Level0WitnessInv F0 F_cur hL vsL)
    (hft : vsL.frame_trail = vs0.frame_trail) (hte : h0.trail_end.toNat ≤ hL.trail_end.toNat) :
    CoreWitnessInv F0 F_cur hL vsL :=
  { ext_sound := hl0.ext_sound
    inconsistent_sound := hl0.inconsistent_sound
    arena := hl0.arena
    srch_ok := hl0.srch_ok
    watches := hl0.watches
    cur_level_le := by simp [hl0.cur_level_zero]
    trail_lits_lt := hl0.trail_lits_lt
    trail_vars_nodup := hl0.trail_vars_nodup
    vals_domain := hl0.vals_domain
    vals_true_iff := hl0.vals_true_iff
    vals_false_iff := hl0.vals_false_iff
    lvl_le := fun i hi => by rw [hl0.cur_level_zero]; simp [hl0.lvl_zero i hi]
    dec_earliest := fun _ j _ hj _ hdec => by
      have h0j := hl0.lvl_zero j hj; omega
    levels_inhabited := fun _ hL1 hLle => by rw [hl0.cur_level_zero] at hLle; simp at hLle; omega
    level0_sound := fun i hi _ => hl0.level0_sound i hi
    trail_pos_inv := hl0.trail_pos_inv
    level0_rsn_none := fun i hi _ => hl0.level0_rsn_none i hi
    frame_trail_lt := fun L hL_le => by
      rw [hl0.cur_level_zero] at hL_le
      have hLz : L = 0 := by simpa using hL_le
      subst hLz; rw [hft]; exact Nat.le_trans (hw0.frame_trail_lt 0 (Nat.zero_le _)) hte
    frame_trail_mono := fun L1 L2 h12 h2 => by
      rw [hl0.cur_level_zero] at h2
      have h2z : L2 = 0 := by simpa using h2
      have h1z : L1 = 0 := by omega
      subst h1z; subst h2z; exact Nat.le_refl _
    frame_trail_before_lt := fun _ h1 h2 => by
      rw [hl0.cur_level_zero] at h2; simp at h2; omega
    reason_inv := fun i hi hne => absurd (hl0.level0_rsn_none i hi) hne
    reason_lit_mem := fun i hi hne => absurd (hl0.level0_rsn_none i hi) hne }

/-- Header & untouched-array framing shared by sweep loop states. -/
public structure SweepHdrRel (h0 hL : FullHdr) (vs0 vsL : ArrVals) : Prop where
  cfg : h0.CfgEq hL
  cv : hL.cur_vars = h0.cur_vars
  al : hL.arena_len = h0.arena_len
  cl : hL.cur_level = h0.cur_level
  dm : hL.dense_mode = h0.dense_mode
  inc : hL.inconsistent = h0.inconsistent
  prop : hL.propagated = h0.propagated
  ft : vsL.frame_trail = vs0.frame_trail
  ll : vsL.last_learned = vs0.last_learned
  unw : ∀ a, a ∉ sparseCollectArrs → vsL a = vs0 a
  te_le : h0.trail_end.toNat ≤ hL.trail_end.toNat
  oom_eq : hL.oom = h0.oom

public theorem sweepHdrRel_of_flush {h0 hL : FullHdr} {vs0 vsL : ArrVals}
    {wlen' wu' nb' : BitVec 64} (hL_eq : hL = collectFlushHdr h0 wlen' wu' nb')
    (hvs : ∀ a, a ∉ ([.watch_vec, .watch_stk, .wsort] : List ArrayFieldTag) → vsL a = vs0 a) :
    SweepHdrRel h0 hL vs0 vsL := by
  subst hL_eq
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hvs .frame_trail (by decide), hvs .last_learned (by decide),
    fun a ha => hvs a (fun hm => by
      simp at hm; rcases hm with rfl | rfl | rfl <;> exact ha (by decide)),
    Nat.le_refl _, rfl⟩

public theorem sweepHdrRel_of_sweep {h0 hL hC : FullHdr} {vs0 vsL vsC : ArrVals}
    (hrel : SweepHdrRel h0 hL vs0 vsL) {unass' unfl' te' wlen' wu' nb' oom' : BitVec 64}
    (hC_eq : hC = collectSweepClauseHdr hL unass' unfl' te' wlen' wu' nb' oom')
    (hunwC : ∀ a, a ∉ sparseCollectArrs → vsC a = vsL a)
    (hllC : vsC.last_learned = vsL.last_learned)
    (hteC : hL.trail_end.toNat ≤ te'.toNat) (hoomC : oom' = hL.oom) :
    SweepHdrRel h0 hC vs0 vsC := by
  subst hC_eq
  exact ⟨hrel.cfg, hrel.cv, hrel.al, hrel.cl, hrel.dm, hrel.inc, hrel.prop,
    (hunwC .frame_trail (by decide)).trans hrel.ft, hllC.trans hrel.ll,
    fun a ha => (hunwC a ha).trans (hrel.unw a ha),
    Nat.le_trans hrel.te_le hteC, hoomC.trans hrel.oom_eq⟩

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
        CompactPrefixOk F_cur cv fr.toNat arL ∧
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
  (unsat = true → h0.cur_level = 0#64 ∧ F0.Unsat) ∧
  (unsat = false →
    src.toNat = h0.arena_len.toNat ∨ src.toNat ∈ arenaClauseRefs vsPre.arena h0.arena_len.toNat) ∧
  ∃ (hL : FullHdr) (vsL : ArrVals) (rwL : Nat),
    DenseHdrBounds hL ∧ ArrLensOk hL sparseCollectArrs vsL ∧
    hL = collectSweepClauseHdr h0 hL.unassigned hL.unflushed hL.trail_end hL.wlen hL.wusable
      hL.num_binary hL.oom ∧
    SweepHdrRel h0 hL vs0 vsL ∧
    CompactPrefixOk F_cur h0.cur_vars.toNat dst.toNat vsL.arena ∧
    CompactPrefixOk F_cur h0.cur_vars.toNat start vsL.arena ∧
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
      vsPre.trail vsL.reason vsL.arena vsL.values h0.cur_level.toNat first_red ∧
    (h0.cur_level = 0#64 → start = 0 ∧
      CoreWitnessInv F0 F_cur (hL.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsL ∧
      (new_unit = true → h0.trail_end.toNat < hL.trail_end.toNat)) ∧
    (0 < h0.cur_level.toNat → new_unit = false ∧
      vsL.values = vs0.values ∧ vsL.level = vs0.level ∧ vsL.trail = vs0.trail ∧
      vsL.trail_pos = vs0.trail_pos ∧ hL.trail_end = h0.trail_end ∧
      hL.unflushed = h0.unflushed ∧
      SweepReasonMapInv hPre.trail_end.toNat hPre.arena_len.toNat src.toNat dst.toNat
        vsPre.trail vsPre.reason vsPre.arena vsL.reason vsL.arena) ∧
    (Eq (hL.At hp) ⋆ ArrSet hL sparseCollectArrs vsL ⋆ R) mL

/-- Post-sweep witness assembly before moving redundant clauses or rewinding. -/
public theorem sweep_end_witness {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hPre hL : FullHdr} {vs0 vsPre vsL : ArrVals} {start dst : Nat}
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre)
    (hrel : SweepHdrRel h0 hL vs0 vsL) (hpre_cl : hPre.cur_level = h0.cur_level)
    (hpre_cv : hPre.cur_vars = h0.cur_vars) (_hpre_al : hPre.arena_len = h0.arena_len)
    (hpre_ft : vsPre.frame_trail = vs0.frame_trail) (hpre_inc : hPre.inconsistent = h0.inconsistent)
    (hdk : 0 < start → hL.dense_mode = 0#64)
    (hcmp : CompactPrefixOk F_cur h0.cur_vars.toNat dst vsL.arena)
    (hcmp_st : CompactPrefixOk F_cur h0.cur_vars.toNat start vsL.arena)
    (hlay : WatchStackLayout hL.cur_vars.toNat hL.wlen.toNat vsL.watch_vec vsL.watch_stk)
    (hlt : ∀ l < 2 * hL.cur_vars.toNat,
      WatchSliceLtOk start F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk l
        (watchOff vsL.watch_vec l) (watchSize vsL.watch_vec l))
    (hst_dst : start ≤ dst) (_hpre_al : hPre.arena_len = h0.arena_len)
    (hst_al : start ≤ h0.arena_len.toNat) (hdst_lt : dst < 2 ^ 64)
    (hroot : h0.cur_level = 0#64 →
      CoreWitnessInv F0 F_cur (hL.set_arena_len (BitVec.ofNat 64 dst)) vsL)
    (hpos : 0 < h0.cur_level.toNat →
      vsL.values = vsPre.values ∧ vsL.level = vsPre.level ∧ vsL.trail = vsPre.trail ∧
      vsL.trail_pos = vsPre.trail_pos ∧ hL.trail_end = hPre.trail_end ∧
      SweepReasonMapInv hPre.trail_end.toNat hPre.arena_len.toNat hPre.arena_len.toNat dst
        vsPre.trail vsPre.reason vsPre.arena vsL.reason vsL.arena) :
    CoreWitnessInv F0 F_cur (hL.set_arena_len (BitVec.ofNat 64 dst)) vsL := by
  by_cases hcl0 : h0.cur_level = 0#64
  · exact hroot hcl0
  · have hp : 0 < h0.cur_level.toNat := by
      have := h0.cur_level.isLt; exact Nat.pos_of_ne_zero fun hz => hcl0 (BitVec.eq_of_toNat_eq hz)
    obtain ⟨hv, hl, ht, htp, hte, hrm⟩ := hpos hp
    have ha' : ArenaClausesInv F_cur hL.cur_vars.toNat dst vsL.arena := hrel.cv.symm ▸ hcmp.arena
    have hkeep : ∀ r ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat, r < start →
        r ∈ arenaClauseRefs vsL.arena dst := fun r hr hrlt =>
      (arenaClauseRefs_mono_prefix hst_dst hcmp_st.arena r
        (compactPrefix_refs_lt hcmp_st (by rw [hrel.al]; exact hst_al) r hr hrlt)).1
    exact SweepReasonMapInv.toCoreWitnessInvLt hwPre ha' hcmp.srch_ok hdk hlay hlt hkeep
      hv hl ht htp hte (hrel.cl.trans hpre_cl.symm) (hrel.cv.trans hpre_cv.symm)
      (hrel.ft.trans hpre_ft.symm) (hrel.inc.trans hpre_inc.symm) hrm hdst_lt

/-! ## 7. Sweep Loop Transitions & Keep-Step Helpers -/

public theorem cleanIrredChain_three_le {ar : List (BitVec 32)} {lo hi : Nat}
    (h : CleanIrredChain ar lo hi) (hlt : lo < hi) : lo + 3 ≤ hi := by
  cases h with | empty => omega | step h3 => exact h3

public theorem sweep_copy_new_props {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hL hC : FullHdr} {vs0 vsL vsC : ArrVals} {start : Nat} {src dst st : BitVec 64}
    {old_sz : BitVec 32} {at_root : Bool}
    (hbC : DenseHdrBounds hC) (_hlenC : ArrLensOk hC sparseCollectArrs vsC)
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (hrelL : SweepHdrRel h0 hL vs0 vsL)
    (hstart0 : h0.cur_level = 0#64 → start = 0)
    (hltL : ∀ l < 2 * hL.cur_vars.toNat,
      WatchSliceLtOk start F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk l
        (watchOff vsL.watch_vec l) (watchSize vsL.watch_vec l))
    (hlayL : WatchStackLayout hL.cur_vars.toNat hL.wlen.toNat vsL.watch_vec vsL.watch_stk)
    (hkeep_lt : 0 < h0.cur_level.toNat →
      ∀ r ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat, r < start →
        r ∈ arenaClauseRefs vsC.arena hC.arena_len.toNat)
    (hdec : at_root = decide (hL.cur_level = 0#64))
    (hsz3 : 3 ≤ old_sz.toNat) (harL_len : vsL.arena.length = hL.arena_cap.toNat)
    (harC_len : vsC.arena.length = hC.arena_cap.toNat)
    (hsrc_fit : src.toNat + 3 + old_sz.toNat ≤ hL.arena_len.toNat)
    (hdst_src : dst.toNat ≤ src.toNat)
    (hsrc_ref : src.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hng_src : arenaClauseGarb vs0.arena src.toNat = false)
    (hsrc_lits : ((vsL.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat =
      arenaClauseLits vs0.arena src.toNat)
    (hlits_lt : ∀ j < old_sz.toNat,
      (vsL.arena[src.toNat + 3 + j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hnf : at_root = false →
      st = old_sz.setWidth 64 ∧ hC = hL ∧ (∀ a, a ≠ .arena → vsC a = vsL a) ∧
      ∀ j < old_sz.toNat, vsC.arena[dst.toNat + 3 + j]? = vsL.arena[src.toNat + 3 + j]?)
    (htr : at_root = true →
      Level0WitnessInv F0 F_cur (hC.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsC ∧
      BinOnlyWatchesInv F_cur hC.cur_vars.toNat hC.wlen.toNat vsC.watch_vec vsC.watch_stk ∧
      hL.trail_end.toNat ≤ hC.trail_end.toNat ∧
      (st = 0xFFFFFFFE#64 ∨ st = 0xFFFFFFFD#64 ∨ st = 1#64 ∨ st = 0xFFFFFFFF#64 ∨
        (3 ≤ st.toNat ∧ st.toNat ≤ old_sz.toNat)) ∧
      (st = 0xFFFFFFFE#64 → F0.Unsat) ∧ (st = 0xFFFFFFFD#64 → hC.oom = 1#64) ∧
      (st ≠ 0xFFFFFFFD#64 → hC.oom = hL.oom) ∧
      (st = 1#64 → hL.trail_end.toNat < hC.trail_end.toNat) ∧
      (3 ≤ st.toNat ∧ st.toNat ≤ old_sz.toNat →
        (∀ j < st.toNat, (vsC.arena[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * hL.cur_vars.toNat) ∧
        List.Sublist (((vsC.arena.drop (dst.toNat + 3)).take st.toNat).map BitVec.toNat)
          (((vsL.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat) ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause (((vsC.arena.drop (dst.toNat + 3)).take st.toNat).map BitVec.toNat))))
    (hcvC : hC.cur_vars = hL.cur_vars) (halC : hC.arena_len = hL.arena_len)
    (hne_e : st ≠ 0xFFFFFFFE#64) (hne_d : st ≠ 0xFFFFFFFD#64)
    (hne_1 : st ≠ 1#64) (hne_f : st ≠ 0xFFFFFFFF#64) :
    3 ≤ st.toNat ∧ st.toNat ≤ old_sz.toNat ∧
    (∀ j < st.toNat, (vsC.arena[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat) ∧
    List.Sublist (((vsC.arena.drop (dst.toNat + 3)).take st.toNat).map BitVec.toNat)
      (arenaClauseLits vs0.arena src.toNat) ∧
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause (((vsC.arena.drop (dst.toNat + 3)).take st.toNat).map BitVec.toNat)) ∧
    WatchStackLayout hC.cur_vars.toNat hC.wlen.toNat vsC.watch_vec vsC.watch_stk ∧
    ∀ l < 2 * hC.cur_vars.toNat,
      WatchSliceLtOk start F_cur hC.cur_vars.toNat hC.arena_len.toNat vsC.arena vsC.watch_stk l
        (watchOff vsC.watch_vec l) (watchSize vsC.watch_vec l) := by
  by_cases hcl0 : h0.cur_level = 0#64
  · have hat : at_root = true := by rw [hdec, hrelL.cl, hcl0]; rfl
    obtain ⟨_, hbinC, _, hcases, _, _, _, _, hge3⟩ := htr hat
    have hrange : 3 ≤ st.toNat ∧ st.toNat ≤ old_sz.toNat := by
      rcases hcases with h | h | h | h | h
      · exact absurd h hne_e
      · exact absurd h hne_d
      · exact absurd h hne_1
      · exact absurd h hne_f
      · exact h
    obtain ⟨hl, hs, he⟩ := hge3 hrange
    exact ⟨hrange.1, hrange.2, fun j hj => (hrelL.cv ▸ hcvC ▸ hl j hj),
      by rwa [hsrc_lits] at hs, he, hbinC.layout,
      fun l hl_lt => by rw [hstart0 hcl0]; exact watchSliceLtOk_of_binOnly (hbinC.slices l hl_lt)⟩
  · have hat : at_root = false := by
      rw [hdec, decide_eq_false_iff_not, hrelL.cl]; exact hcl0
    obtain ⟨hst_eq, hCL, hna, hcp⟩ := hnf hat
    have hst_nat : st.toNat = old_sz.toNat := by
      rw [hst_eq, bv32_setWidth64_toNat]
    have hcopy_eq : ((vsC.arena.drop (dst.toNat + 3)).take st.toNat).map BitVec.toNat =
        arenaClauseLits vs0.arena src.toNat := by
      rw [← hsrc_lits, hst_nat]; congr 1
      have hcapC : hC.arena_cap = hL.arena_cap := by rw [hCL]
      have hleC := hbC.arena_len_le; rw [hCL] at hleC
      apply List.ext_getElem
      · simp only [List.length_take, List.length_drop, harC_len, harL_len, hcapC]
        rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
      intro j hj1 _; have hj : j < old_sz.toNat := by
        simp only [List.length_take, List.length_drop, harC_len] at hj1
        exact Nat.lt_of_lt_of_le hj1 (Nat.min_le_left _ _)
      simp only [List.getElem_take, List.getElem_drop]
      have h1 := hcp j hj
      have hlenL_b : src.toNat + 3 + j < vsL.arena.length := by rw [harL_len]; omega
      have hlenC_b : dst.toNat + 3 + j < vsC.arena.length := by rw [harC_len, hcapC]; omega
      rw [List.getElem?_eq_getElem hlenC_b, List.getElem?_eq_getElem hlenL_b] at h1
      exact Option.some.inj h1
    have hpos : 0 < h0.cur_level.toNat := by
      have := h0.cur_level.isLt; exact Nat.pos_of_ne_zero fun hz => hcl0 (BitVec.eq_of_toNat_eq hz)
    have hwv_e : vsC.watch_vec = vsL.watch_vec := hna .watch_vec (by decide)
    have hws_e : vsC.watch_stk = vsL.watch_stk := hna .watch_stk (by decide)
    have hlayC : WatchStackLayout hC.cur_vars.toNat hC.wlen.toNat vsC.watch_vec vsC.watch_stk := by
      rw [hCL, hwv_e, hws_e]; exact hlayL
    have hrefl : (cnfOfClauses F_cur).Entails (cnfOfClauses F_cur) := by
      rw [CNF.entails_def]; exact fun _ h => h
    refine ⟨by omega, by omega,
      fun j hj => by rw [hcp j (by omega)]; exact hlits_lt j (by omega),
      by rw [hcopy_eq]; exact List.Sublist.refl _,
      by rw [hcopy_eq]; exact hw0.arena.entails src.toNat hsrc_ref hng_src, hlayC, fun l hl => ?_⟩
    have _ := halC
    rw [hCL] at hl ⊢
    rw [hwv_e, hws_e]
    exact watchSliceLtOk_relocate
      (fun r hr hlt => by have h1 := hkeep_lt hpos r hr hlt; rwa [hCL] at h1)
      (fun _ _ => rfl) (hltL l hl)

public theorem sweep_write_hdr_wrap {F_cur : List (List Nat)}
    {h0 hC : FullHdr} {vs0 vsL vsC : ArrVals} {hp dst : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} {src st : Nat} {hdr0 : BitVec 32}
    (_hbC : DenseHdrBounds hC) (_hcv0 : hC.cur_vars = h0.cur_vars)
    (hcmpC : CompactPrefixOk F_cur h0.cur_vars.toNat dst.toNat vsC.arena)
    (hcongrC : ∀ r ∈ arenaClauseRefs vsL.arena dst.toNat,
      arenaClauseGarb vsC.arena r = arenaClauseGarb vsL.arena r ∧
      arenaClauseLits vsC.arena r = arenaClauseLits vsL.arena r)
    (hrefsC : arenaClauseRefs vsC.arena dst.toNat = arenaClauseRefs vsL.arena dst.toNat)
    (hnew3 : 3 ≤ st) (harC_len : vsC.arena.length = hC.arena_cap.toNat)
    (hfit : dst.toNat + 3 + st ≤ hC.arena_cap.toNat)
    (hd1_eq : (dst + 1#64).toNat = dst.toNat + 1) (hd2_eq : (dst + 2#64).toNat = dst.toNat + 2)
    (hnsz32_eq : (BitVec.ofNat 32 st).toNat = st)
    (hsrc_ref : src ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hng_src : arenaClauseGarb vs0.arena src = false) (hhdr_orig : hdr0 = arenaHdr vs0.arena src)
    (hnd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hnew_lt : ∀ j < st, (vsC.arena[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hnew_sub : List.Sublist (((vsC.arena.drop (dst.toNat + 3)).take st).map BitVec.toNat)
      (arenaClauseLits vs0.arena src))
    (hnew_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (((vsC.arena.drop (dst.toNat + 3)).take st).map BitVec.toNat)))
    (hm_raw : (Eq (hC.At hp) ⋆ ArrSet hC sparseCollectArrs
      (vsC.set .arena (((vsC.arena.set dst.toNat
        (hdr0 &&& ~~~(0x00800000#32 ||| 0x00200000#32))).set
        (dst + 1#64).toNat 2#32).set (dst + 2#64).toNat (BitVec.ofNat 32 st))) ⋆ R) m) :
    ∃ arH : List (BitVec 32), arH.length = hC.arena_cap.toNat ∧
      (∀ i < dst.toNat, arH[i]? = vsC.arena[i]?) ∧
      (∀ j, dst.toNat + 3 ≤ j → arH[j]? = vsC.arena[j]?) ∧
      arH[dst.toNat]? = some (hdr0 &&& ~~~(0x00800000#32 ||| 0x00200000#32)) ∧
      (arH[dst.toNat + 2]?.getD 0#32).toNat = st ∧
      ((arH.drop (dst.toNat + 3)).take st).map BitVec.toNat =
        ((vsC.arena.drop (dst.toNat + 3)).take st).map BitVec.toNat ∧
      CompactPrefixOk F_cur h0.cur_vars.toNat (dst.toNat + 3 + st) arH ∧
      dst.toNat ∈ arenaClauseRefs arH (dst.toNat + 3 + st) ∧
      (arenaClauseRefs arH (dst.toNat + 3 + st) =
          arenaClauseRefs vsL.arena dst.toNat ++ [dst.toNat] ∧
        (∀ r ∈ arenaClauseRefs vsL.arena dst.toNat,
          arenaClauseGarb arH r = arenaClauseGarb vsL.arena r ∧
          arenaClauseLits arH r = arenaClauseLits vsL.arena r) ∧
        arenaClauseGarb arH dst.toNat = false) ∧
      (Eq (hC.At hp) ⋆ ArrSet hC sparseCollectArrs (vsC.set .arena arH) ⋆ R) m := by
  let nhdr := hdr0 &&& ~~~(0x00800000#32 ||| 0x00200000#32)
  let arH := ((vsC.arena.set dst.toNat nhdr).set (dst + 1#64).toNat 2#32).set
    (dst + 2#64).toNat (BitVec.ofNat 32 st)
  have harH_len : arH.length = hC.arena_cap.toNat := by simp [arH, harC_len]
  have hpreH : ∀ i < dst.toNat, arH[i]? = vsC.arena[i]? := fun idx hidx => by
    dsimp only [arH]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega)]
  have hbodyH : ∀ j, dst.toNat + 3 ≤ j → arH[j]? = vsC.arena[j]? := fun j hj => by
    dsimp only [arH]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega)]
  have harH_0 : arH[dst.toNat]? = some nhdr := by
    dsimp only [arH]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by omega)]
  have hcl_bits := bv32_clear_shrk_rsn hdr0 (by
    have hng0 : (arenaHdr vs0.arena src &&& 0x00080000#32) = 0#32 := by
      unfold arenaClauseGarb at hng_src; simpa [bne_iff_ne] using hng_src
    rwa [hhdr_orig])
  have hnoshrkH : (arH[dst.toNat]?.getD 0#32 &&& 0x00800000#32) = 0#32 := by
    rw [harH_0, Option.getD_some]; exact hcl_bits.1
  have hnogarbH : (arH[dst.toNat]?.getD 0#32 &&& 0x00080000#32) = 0#32 := by
    rw [harH_0, Option.getD_some]; exact hcl_bits.2.1
  have hszH : (arH[dst.toNat + 2]?.getD 0#32).toNat = st := by
    dsimp only [arH]; rw [← hd2_eq, List.getElem?_set_self (by simp; omega), Option.getD_some,
      hnsz32_eq]
  have hdropH : ((arH.drop (dst.toNat + 3)).take st).map BitVec.toNat =
      ((vsC.arena.drop (dst.toNat + 3)).take st).map BitVec.toNat := by
    congr 1; refine List.ext_getElem (by simp [harH_len, harC_len]) fun j hj1 _ => ?_
    have hj : j < st := by
      simp only [List.length_take, List.length_drop, harH_len] at hj1
      exact Nat.lt_of_lt_of_le hj1 (Nat.min_le_left _ _)
    simp only [List.getElem_take, List.getElem_drop]
    have h1 := hbodyH (dst.toNat + 3 + j) (by omega)
    rw [List.getElem?_eq_getElem (by omega : dst.toNat + 3 + j < arH.length),
      List.getElem?_eq_getElem (by omega : dst.toNat + 3 + j < vsC.arena.length)] at h1
    exact Option.some.inj h1
  obtain ⟨hrefsN, hcmpN, holdN⟩ := compactPrefix_append_block hcmpC hnew3
    (by omega) (by rw [harH_len]; exact hfit) hpreH hnoshrkH hnogarbH hszH
    (fun j hj => by rw [hbodyH (dst.toNat + 3 + j) (by omega)]; exact hnew_lt j hj)
    (by rw [hdropH]; exact hnew_ent)
    (by rw [hdropH]; exact (hnew_sub.map (· / 2)).nodup (hnd0 src hsrc_ref hng_src))
    (by
      have harH_1 : arH[dst.toNat + 1]? = some 2#32 := by
        dsimp only [arH]
        rw [List.getElem?_set_ne (by omega), ← hd1_eq,
          List.getElem?_set_self (by simp [harC_len]; omega)]
      simp only [harH_1, Option.getD_some]
      rw [show (2#32 : BitVec 32).toNat = 2 from rfl]
      exact ⟨Nat.le_refl 2, by omega⟩)
  have hgarb_dst : arenaClauseGarb arH dst.toNat = false := by
    unfold arenaClauseGarb arenaHdr; simp [hnogarbH]
  refine ⟨arH, harH_len, hpreH, hbodyH, harH_0, hszH, hdropH, hcmpN,
    by rw [hrefsN, List.mem_append, List.mem_singleton]; exact Or.inr rfl,
    ⟨by rw [hrefsN, hrefsC], fun r hr => ?_, hgarb_dst⟩, hm_raw⟩
  have hrC := hrefsC ▸ hr
  exact ⟨(holdN r hrC).2.1.trans (hcongrC r hr).1, (holdN r hrC).2.2.trans (hcongrC r hr).2⟩

public theorem sweep_rsn_hit_false_at_root {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hC : FullHdr} {vsC : ArrVals} {litI : BitVec 32} {src dst : Nat}
    (hwC : CoreWitnessInv F0 F_cur (hC.set_arena_len (BitVec.ofNat 64 dst)) vsC)
    (hcl0 : hC.cur_level = 0#64) (hsrc_lt : src < 0xFFFFFFFF)
    (hlitI_lt : litI.toNat < 2 * hC.cur_vars.toNat) (hlitI_v : litI.toNat < vsC.values.length)
    (hval_gt0 : (0#32).slt ((vsC.values[litI.toNat]'hlitI_v).signExtend 32) = true)
    (hrsn_eq : (vsC.reason[litI.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src) : False := by
  have hv1 : vsC.values[litI.toNat]?.getD 0#8 = 1#8 := by
    have hdom := hwC.vals_domain litI.toNat hlitI_lt
    have hg : vsC.values[litI.toNat]?.getD 0#8 = vsC.values[litI.toNat]'hlitI_v := by
      rw [List.getElem?_eq_getElem hlitI_v, Option.getD_some]
    rw [hg] at hdom ⊢; exact (sc_bv8_dom_gt0 hdom).mp hval_gt0
  obtain ⟨idx, hidx, hieq⟩ := (hwC.vals_true_iff litI.toNat hlitI_lt).mp hv1
  have hlv := hwC.lvl_le idx hidx; change _ ≤ hC.cur_level.toNat at hlv; rw [hcl0] at hlv
  have hr_ff := hwC.level0_rsn_none idx hidx (by simp at hlv; omega)
  rw [hieq] at hr_ff; rw [hr_ff] at hrsn_eq; simp at hrsn_eq; omega

end LeanQbe.T.Examples.Kissat.Proofs.Collect
