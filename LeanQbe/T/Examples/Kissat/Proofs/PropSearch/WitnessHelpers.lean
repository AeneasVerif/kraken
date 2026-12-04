/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.Base
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.WatchFlushHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# Witness, Trail, Conflict, Arena & Large-Watch Helpers (`Proofs.PropSearch.WitnessHelpers`)

Provides:
1. `PropTrailExt` and `PropTrailRsnsPres` reflexivity and transitivity helpers.
2. `CoreWitnessInv` helpers: unassigned characterization, level-0 soundness, header/watch
   congruence, and backtrack-to-0 lifting via `Proofs.Vivify.Basic.coreWitnessInv_of_backtrack`.
3. `coreWitnessInv_assign` for binary (including hyper-binary `bigbig`) and large unit assignment
   at arbitrary decision levels (`0` or `> 0`), plus `bin_assign_reason_ok` and
   `large_assign_reason_ok`.
4. `bin_conflict_ok`, `large_conflict_ok`, and `propConflictOkW_root_unsat`.
5. `arena_set_srch_preserves`, `arena_swap_watched_preserves`, and `SplitLargePairsOk`
   preservation across inner-loop compaction, replacement, flushing, and overflow.

Zero `Proof.*` imports (`R3`), zero hub imports (`R9`), zero `public section` (`R2`),
`framecalc.check = true` (`R7`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.PropSearch

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Watch

/-! ## 1. `PropTrailExt` & `PropTrailRsnsPres` Combinators -/

public theorem propTrailExt_refl (h : FullHdr) (vs : ArrVals) :
    PropTrailExt h h vs vs where
  trail_end_ge := Nat.le_refl _
  trail_pres _ _ := rfl
  values_pres _ _ _ := rfl
  level_pres _ _ := rfl
  trail_pos_pres _ _ := rfl

public theorem propTrailExt_trans {h0 h1 h2 : FullHdr} {vs0 vs1 vs2 : ArrVals}
    (hcv : h1.cur_vars = h0.cur_vars)
    (e01 : PropTrailExt h0 h1 vs0 vs1) (e12 : PropTrailExt h1 h2 vs1 vs2) :
    PropTrailExt h0 h2 vs0 vs2 where
  trail_end_ge := Nat.le_trans e01.trail_end_ge e12.trail_end_ge
  trail_pres i hi :=
    (e12.trail_pres i (Nat.lt_of_lt_of_le hi e01.trail_end_ge)).trans (e01.trail_pres i hi)
  values_pres l hl hnz := by
    have hv1 := e01.values_pres l hl hnz
    have hl1 : l < 2 * h1.cur_vars.toNat := by rwa [hcv]
    have hnz1 : vs1.values[l]?.getD 0#8 ≠ 0#8 := by rwa [hv1]
    exact (e12.values_pres l hl1 hnz1).trans hv1
  level_pres i hi := by
    have h1 := e12.level_pres i (Nat.lt_of_lt_of_le hi e01.trail_end_ge)
    rw [e01.trail_pres i hi] at h1
    exact h1.trans (e01.level_pres i hi)
  trail_pos_pres i hi := by
    have h1 := e12.trail_pos_pres i (Nat.lt_of_lt_of_le hi e01.trail_end_ge)
    rw [e01.trail_pres i hi] at h1
    exact h1.trans (e01.trail_pos_pres i hi)

public theorem propTrailRsnsPres_refl (h : FullHdr) (vs : ArrVals) :
    PropTrailRsnsPres h vs vs := fun _ _ => rfl

public theorem propTrailRsnsPres_trans {h0 h1 : FullHdr} {vs0 vs1 vs2 : ArrVals}
    (e01 : PropTrailExt h0 h1 vs0 vs1)
    (r01 : PropTrailRsnsPres h0 vs0 vs1) (r12 : PropTrailRsnsPres h1 vs1 vs2) :
    PropTrailRsnsPres h0 vs0 vs2 := fun i hi => by
  have h2 := r12 i (Nat.lt_of_lt_of_le hi e01.trail_end_ge)
  rw [e01.trail_pres i hi] at h2
  exact h2.trans (r01 i hi)

/-! ## 2. General `CoreWitnessInv` Helpers & Backtrack Bridge -/

public theorem coreWitnessInv_vals_zero_iff {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    {l : Nat} (hl : l < 2 * h.cur_vars.toNat) :
    vs.values[l]?.getD 0#8 = 0#8 ↔
      ∀ i < h.trail_end.toNat, (vs.trail[i]?.getD 0#32).toNat / 2 ≠ l / 2 := by
  constructor
  · intro hz i hi hdv
    rcases (litVar_eq_iff _ l).mp hdv with h1 | h2
    · have := (hw.vals_true_iff l hl).mpr ⟨i, hi, h1⟩; rw [hz] at this; cases this
    · have := (hw.vals_false_iff l hl).mpr ⟨i, hi, h2⟩; rw [hz] at this; cases this
  · intro hnot
    rcases hw.vals_domain l hl with h0 | h1 | hff
    · exact h0
    · obtain ⟨i, hi, heq⟩ := (hw.vals_true_iff l hl).mp h1
      exact absurd (congrArg (· / 2) heq) (hnot i hi)
    · obtain ⟨i, hi, heq⟩ := (hw.vals_false_iff l hl).mp hff
      exact absurd ((congrArg (· / 2) heq).trans (nat_xor1_div2 l)) (hnot i hi)

public theorem coreWitnessInv_trail_end_lt_of_unassigned {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    {l : Nat} (hl : l < 2 * h.cur_vars.toNat) (hun : vs.values[l]?.getD 0#8 = 0#8) :
    h.trail_end.toNat < h.cur_vars.toNat :=
  inj_lt_of_missing (fun i => (vs.trail[i]?.getD 0#32).toNat / 2)
    (fun i j hi hj heq => hw.trail_vars_nodup i j hi hj heq)
    (fun i hi => by have := hw.trail_lits_lt i hi; omega) (by omega)
    ((coreWitnessInv_vals_zero_iff hw hl).mp hun)

public theorem coreWitnessInv_vals_true_lvl0_entails {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    {l : Nat} (hl : l < 2 * h.cur_vars.toNat) (htrue : vs.values[l]?.getD 0#8 = 1#8)
    (hlvl : (vs.level[l / 2]?.getD 0#32).toNat = 0) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l]) := by
  obtain ⟨i, hi, heq⟩ := (hw.vals_true_iff l hl).mp htrue
  have h0 := hw.level0_sound i hi (by rwa [heq])
  rwa [heq] at h0

public theorem coreWitnessInv_vals_false_lvl0_entails {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    {l : Nat} (hl : l < 2 * h.cur_vars.toNat) (hfalse : vs.values[l]?.getD 0#8 = 0xFF#8)
    (hlvl : (vs.level[l / 2]?.getD 0#32).toNat = 0) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]) := by
  obtain ⟨i, hi, heq⟩ := (hw.vals_false_iff l hl).mp hfalse
  have heq_div : (vs.trail[i]?.getD 0#32).toNat / 2 = l / 2 := by
    rw [heq]; exact nat_xor1_div2 l
  have h0 := hw.level0_sound i hi (by rwa [heq_div])
  rwa [heq] at h0

public theorem coreWitnessInv_toWatchesInv {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (hdm : h.dense_mode = 0#64) :
    WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
  simpa [ModeWatchesInv, hdm] using hw.watches

public theorem coreWitnessInv_hdr_congr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hdm : h'.dense_mode = h.dense_mode)
    (hte : h'.trail_end = h.trail_end) (hcl : h'.cur_level = h.cur_level)
    (hinc : h'.inconsistent ≠ 0#64 → h.inconsistent ≠ 0#64) :
    CoreWitnessInv F0 F_cur h' vs := by
  refine
    { ext_sound := hcv ▸ hw.ext_sound
      inconsistent_sound := fun hi => hw.inconsistent_sound (hinc hi)
      arena := hcv ▸ hal ▸ hw.arena
      watches := hcv ▸ hal ▸ hwl ▸ hdm ▸ hw.watches
      cur_level_le := hcl ▸ hte ▸ hw.cur_level_le
      trail_lits_lt := fun i hi => hcv ▸ hw.trail_lits_lt i (hte ▸ hi)
      trail_vars_nodup := fun i j hi hj => hw.trail_vars_nodup i j (hte ▸ hi) (hte ▸ hj)
      vals_domain := fun l hl => hw.vals_domain l (hcv ▸ hl)
      vals_true_iff := fun l hl => hte ▸ hw.vals_true_iff l (hcv ▸ hl)
      vals_false_iff := fun l hl => hte ▸ hw.vals_false_iff l (hcv ▸ hl)
      lvl_le := fun i hi => hcl ▸ hw.lvl_le i (hte ▸ hi)
      dec_earliest := fun i j hi hj => hw.dec_earliest i j (hte ▸ hi) (hte ▸ hj)
      levels_inhabited := fun L h1 hL =>
        hte ▸ hw.levels_inhabited L h1 (by rwa [← hcl])
      level0_sound := fun i hi => hw.level0_sound i (hte ▸ hi)
      trail_pos_inv := fun i hi => hw.trail_pos_inv i (hte ▸ hi)
      level0_rsn_none := fun i hi => hw.level0_rsn_none i (hte ▸ hi)
      frame_trail_lt := fun L hL => hte ▸ hw.frame_trail_lt L (by rwa [← hcl])
      frame_trail_mono := fun L1 L2 h12 hL2 => hw.frame_trail_mono L1 L2 h12 (by rwa [← hcl])
      frame_trail_before_lt := fun L h1 hL =>
        hw.frame_trail_before_lt L h1 (by rwa [← hcl])
      reason_inv := fun i hi => hcv ▸ hal ▸ hw.reason_inv i (hte ▸ hi)
      reason_lit_mem := fun i hi => hw.reason_lit_mem i (hte ▸ hi)
      srch_ok := hal ▸ hw.srch_ok }

public theorem coreWitnessInv_watches_congr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    {wvec' wstk' : List (BitVec 32)}
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hdm : h'.dense_mode = 0#64) (hte : h'.trail_end = h.trail_end)
    (hcl : h'.cur_level = h.cur_level)
    (hinc : h'.inconsistent ≠ 0#64 → h.inconsistent ≠ 0#64)
    (hwat : WatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      vs.arena wvec' wstk') :
    CoreWitnessInv F0 F_cur h' ((vs.set .watch_vec wvec').set .watch_stk wstk') :=
  { ext_sound := hcv ▸ hw.ext_sound
    inconsistent_sound := fun hi => hw.inconsistent_sound (hinc hi)
    arena := hcv ▸ hal ▸ hw.arena
    watches := by simp only [ModeWatchesInv, hdm, ↓reduceIte]; exact hwat
    cur_level_le := hcl ▸ hte ▸ hw.cur_level_le
    trail_lits_lt := fun i hi => hcv ▸ hw.trail_lits_lt i (hte ▸ hi)
    trail_vars_nodup := fun i j hi hj => hw.trail_vars_nodup i j (hte ▸ hi) (hte ▸ hj)
    vals_domain := fun l hl => hw.vals_domain l (hcv ▸ hl)
    vals_true_iff := fun l hl => hte ▸ hw.vals_true_iff l (hcv ▸ hl)
    vals_false_iff := fun l hl => hte ▸ hw.vals_false_iff l (hcv ▸ hl)
    lvl_le := fun i hi => hcl ▸ hw.lvl_le i (hte ▸ hi)
    dec_earliest := fun i j hi hj => hw.dec_earliest i j (hte ▸ hi) (hte ▸ hj)
    levels_inhabited := fun L h1 hL => hte ▸ hw.levels_inhabited L h1 (by rwa [← hcl])
    level0_sound := fun i hi => hw.level0_sound i (hte ▸ hi)
    trail_pos_inv := fun i hi => hw.trail_pos_inv i (hte ▸ hi)
    level0_rsn_none := fun i hi => hw.level0_rsn_none i (hte ▸ hi)
    frame_trail_lt := fun L hL => hte ▸ hw.frame_trail_lt L (by rwa [← hcl])
    frame_trail_mono := fun L1 L2 h12 hL2 => hw.frame_trail_mono L1 L2 h12 (by rwa [← hcl])
    frame_trail_before_lt := fun L h1 hL =>
      hw.frame_trail_before_lt L h1 (by rwa [← hcl])
    reason_inv := fun i hi => hcv ▸ hal ▸ hw.reason_inv i (hte ▸ hi)
    reason_lit_mem := fun i hi => hw.reason_lit_mem i (hte ▸ hi)
    srch_ok := hal ▸ hw.srch_ok }

/-- Ghost header with empty watch table (`wlen = 0`), matching `emptyWatchArrs`. -/
@[expose] public noncomputable def emptyWatchHdr (h : FullHdr) : FullHdr :=
  h.set_wlen 0#64

/-- Ghost array tuple with zeroed empty watch slices (`watch_vec`, `watch_stk`). -/
@[expose] public noncomputable def emptyWatchArrs (h : FullHdr) (vs : ArrVals) : ArrVals :=
  (vs.set .watch_vec (List.replicate (4 * h.max_vars.toNat) 0#32)).set
    .watch_stk (List.replicate h.wcap.toNat 0#32)

public theorem propSearchHdrBounds_emptyWatchHdr {h : FullHdr} (hb : PropSearchHdrBounds h) :
    PropSearchHdrBounds (emptyWatchHdr h) where
  dense := { hb.dense with
    wlen_le := by dsimp only [emptyWatchHdr, FullHdr.set_wlen]; simp }
  delayed_cap_lt := hb.delayed_cap_lt

public theorem arrLensOk_emptyWatchArrs {h : FullHdr} {vs : ArrVals}
    (hl : ArrLensOk h propSearchArrs vs) :
    ArrLensOk (emptyWatchHdr h) propSearchArrs (emptyWatchArrs h vs) := by
  refine arrLensOk_congr_hdr (h := h) rfl ?_
  exact propArrLensOk_set (propArrLensOk_set hl (List.length_replicate))
    (List.length_replicate)

public theorem watchesInv_empty (F_cur : List (List Nat)) (cv al mv wcap : Nat)
    (ar : List (BitVec 32)) :
    WatchesInv F_cur cv al 0 ar (List.replicate (4 * mv) 0#32) (List.replicate wcap 0#32) := by
  have hwo : ∀ l, watchOff (List.replicate (4 * mv) 0#32) l = 0 := fun l => by
    dsimp only [watchOff]
    by_cases hk : 2 * l < 4 * mv <;> simp [hk]
  have hws : ∀ l, watchSize (List.replicate (4 * mv) 0#32) l = 0 := fun l => by
    dsimp only [watchSize]
    by_cases hk : 2 * l + 1 < 4 * mv <;> simp [hk]
  refine ⟨⟨fun l _ => by simp [hwo l, hws l], fun l _ hsz => by simp [hws l] at hsz,
    fun l1 _ _ _ _ hsz => by simp [hws l1] at hsz,
    fun l _ _ hidx => by simp [hws l] at hidx⟩, fun l _ => ?_⟩
  simp only [hwo l, hws l]
  exact WatchSliceOk.empty

public theorem coreWitnessInv_to_emptyWatches {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs) (hdm : h.dense_mode = 0#64) :
    CoreWitnessInv F0 F_cur (emptyWatchHdr h) (emptyWatchArrs h vs) :=
  coreWitnessInv_watches_congr hw rfl rfl
    (by dsimp only [emptyWatchHdr, FullHdr.set_wlen]; exact hdm)
    rfl rfl (fun hc => hc) (watchesInv_empty F_cur h.cur_vars.toNat h.arena_len.toNat
      h.max_vars.toNat h.wcap.toNat vs.arena)

public theorem coreWitnessInv_restore_watches {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    (hw : CoreWitnessInv F0 F_cur (emptyWatchHdr h) (emptyWatchArrs h vs))
    (hdm : h.dense_mode = 0#64)
    (hwat : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk) :
    CoreWitnessInv F0 F_cur h vs := by
  have hres := coreWitnessInv_watches_congr hw (h' := h)
    (wvec' := vs.watch_vec) (wstk' := vs.watch_stk)
    rfl rfl hdm rfl rfl (fun hc => hc) hwat
  have heq : ((emptyWatchArrs h vs).set .watch_vec vs.watch_vec).set
      .watch_stk vs.watch_stk = vs := by
    cases vs; rfl
  rwa [heq] at hres

public theorem coreWitnessInv_arena_congr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    {ar' : List (BitVec 32)}
    (har : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar')
    (hwat : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      h.dense_mode ar' vs.watch_vec vs.watch_stk)
    (hsrch : arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar')
    (hrsn : ∀ i < h.trail_end.toNat,
      let p := (vs.trail[i]?.getD 0#32).toNat
      let rsn := vs.reason[p / 2]?.getD 0xFFFFFFFF#32
      rsn ≠ 0xFFFFFFFF#32 → (rsn &&& 0x80000000#32) = 0#32 →
        rsn.toNat ∈ arenaClauseRefs ar' h.arena_len.toNat ∧
        arenaClauseGarb ar' rsn.toNat = false ∧
        (arenaClauseLits ar' rsn.toNat).Perm (arenaClauseLits vs.arena rsn.toNat)) :
    CoreWitnessInv F0 F_cur h (vs.set .arena ar') := by
  change CoreWitnessInv F0 F_cur h { vs with arena := ar' }
  exact
    { hw with
      arena := har
      watches := hwat
      reason_inv := fun idx hidx => by
        dsimp only
        intro hrsn_ne
        have h0 := hw.reason_inv idx hidx hrsn_ne
        dsimp only at h0 ⊢
        split at h0
        · rename_i hbin
          split
          · exact h0
          · contradiction
        · rename_i hnb
          have hzero : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
              0x80000000#32) = 0#32 :=
            Decidable.byContradiction fun hne => hnb hne
          split
          · contradiction
          · obtain ⟨href', hng', hperm⟩ := hrsn idx hidx hrsn_ne hzero
            exact ⟨href', hng', fun q hq => h0.2.2 q (hperm.mem_iff.mp hq)⟩
      reason_lit_mem := fun idx hidx hrsn_ne hb => by
        have h0 := hw.reason_lit_mem idx hidx hrsn_ne hb
        obtain ⟨_, _, hperm⟩ := hrsn idx hidx hrsn_ne hb
        exact hperm.mem_iff.mpr h0
      srch_ok := hsrch }

public theorem coreWitnessInv_of_backtrack_zero {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals}
    (hb : PropSearchHdrBounds h) (hl : ArrLensOk h flushTrailArrs vs)
    (hw : CoreWitnessInv F0 F_cur h vs) (hwat : DenseWatchLargeOk h vs)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hinc : h.inconsistent = 0#64) (hcl_nz : h.cur_level ≠ 0#64)
    (har : vs'.arena = vs.arena) (hwv : vs'.watch_vec = vs.watch_vec)
    (hws : vs'.watch_stk = vs.watch_stk) (hftr : vs'.frame_trail = vs.frame_trail)
    (hbt : BacktrackPost h vs.values vs.phases_target vs.phases_best vs.level vs.reason
      vs.trail vs.trail_pos vs.frame_trail vs.heap vs.pos 0#64
      h'.heap_len h'.unassigned h'.q_search_idx h'.q_search_stamp h'.trail_end h'.propagated
      vs'.values vs'.phases_target vs'.phases_best vs'.level vs'.reason
      vs'.trail vs'.trail_pos vs'.heap vs'.pos)
    (hhdr : h' = backtrackHdrSet h h'.target_assigned h'.best_assigned h'.heap_len
      h'.unassigned h'.q_search_idx h'.q_search_stamp h'.trail_end h'.propagated 0#64) :
    PropSearchHdrBounds h' ∧ CoreWitnessInv F0 F_cur h' vs' ∧
    DenseWatchLargeOk h' vs' ∧ ArenaVarsNodup h'.arena_len.toNat vs'.arena := by
  let _ := hinc
  have hte_len : h.trail_end.toNat ≤ vs.trail.length := by
    have htrl : vs.trail.length = h.max_vars.toNat := hl .trail (by decide)
    have := hb.dense.trail_end_le; have := hb.dense.cur_vars_le; omega
  have hcv : h'.cur_vars = h.cur_vars := by rw [hhdr]; rfl
  have hal : h'.arena_len = h.arena_len := by rw [hhdr]; rfl
  have hwl : h'.wlen = h.wlen := by rw [hhdr]; rfl
  have hdm' : h'.dense_mode = h.dense_mode := by rw [hhdr]; rfl
  have hinc' : h'.inconsistent = h.inconsistent := by rw [hhdr]; rfl
  have hcl' : h'.cur_level = 0#64 := by rw [hhdr]; rfl
  have hoom' : h'.oom = h.oom := by rw [hhdr]; rfl
  obtain ⟨_, _, _, _, _, htrl_len_eq, _, _, _, hte_le, hpr_le, _, _, _, _, hrrs, hinv⟩ := hbt
  have hb' : PropSearchHdrBounds h' :=
    { dense :=
        { max_vars_lt := by rw [hhdr]; exact hb.dense.max_vars_lt
          arena_cap_lt := by rw [hhdr]; exact hb.dense.arena_cap_lt
          wcap_lt := by rw [hhdr]; exact hb.dense.wcap_lt
          cur_vars_le := by rw [hhdr]; exact hb.dense.cur_vars_le
          arena_len_le := by rw [hhdr]; exact hb.dense.arena_len_le
          wlen_le := by rw [hhdr]; exact hb.dense.wlen_le
          trail_end_le := by rw [hcv]; exact Nat.le_trans hte_le hb.dense.trail_end_le
          propagated_le := hpr_le }
      delayed_cap_lt := by rw [hhdr]; exact hb.delayed_cap_lt }
  have hbt_inv : BacktrackTrailInv h vs.values vs.level vs.trail vs.trail_pos vs.frame_trail := by
    have hnd_t : ((vs.trail.take h.trail_end.toNat).map (fun l => l.toNat / 2)).Nodup := by
      rw [List.Nodup, List.pairwise_iff_getElem]
      intro i j hi hj _ hbad
      have hlen : (List.map (fun l => l.toNat / 2)
          (vs.trail.take h.trail_end.toNat)).length = h.trail_end.toNat := by
        rw [List.length_map, List.length_take, Nat.min_eq_left hte_len]
      simp only [List.getElem_map, List.getElem_take] at hbad
      have hit : i < h.trail_end.toNat := hlen ▸ hi
      have hjt : j < h.trail_end.toNat := hlen ▸ hj
      have heq : (vs.trail[i]?.getD 0#32).toNat / 2 = (vs.trail[j]?.getD 0#32).toNat / 2 := by
        simp only [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hit hte_len),
          List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hjt hte_len), Option.getD_some]
        exact hbad
      exact absurd (hw.trail_vars_nodup i j hit hjt heq) (by omega)
    exact ⟨hw.trail_lits_lt, hnd_t, hw.vals_domain, hw.vals_true_iff, hw.vals_false_iff,
      hw.lvl_le, hw.trail_pos_inv, hw.frame_trail_lt, hw.frame_trail_mono,
      hw.frame_trail_before_lt⟩
  obtain ⟨hw_inv, _, _, hw_vals, _, _⟩ := hinv hbt_inv
  have hte_eq : (backtrackRawHdrSet h h'.heap_len h'.unassigned h'.q_search_idx
      h'.q_search_stamp h'.trail_end h'.propagated 0#64).trail_end = h'.trail_end := rfl
  have hcv_eq : (backtrackRawHdrSet h h'.heap_len h'.unassigned h'.q_search_idx
      h'.q_search_stamp h'.trail_end h'.propagated 0#64).cur_vars = h'.cur_vars := by
    rw [hcv]; rfl
  have hcl_eq : (backtrackRawHdrSet h h'.heap_len h'.unassigned h'.q_search_idx
      h'.q_search_stamp h'.trail_end h'.propagated 0#64).cur_level = 0#64 := rfl
  have htrl_len' : h'.trail_end.toNat ≤ vs'.trail.length := by rw [htrl_len_eq]; omega
  have hl0_sound : ∀ i < h'.trail_end.toNat,
      (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs'.trail[i]?.getD 0#32).toNat]) ∧
      vs'.reason[(vs'.trail[i]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
    intro i hi
    have hlt_l : (vs'.trail[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat := by
      simpa [hcv_eq, hte_eq, hcv] using hw_inv.trail_lits_lt i (by simpa [hte_eq] using hi)
    have ht' : vs'.values[(vs'.trail[i]?.getD 0#32).toNat]?.getD 0#8 = 1#8 :=
      (hw_inv.vals_true_iff _ (by simpa [hcv_eq, hcv] using hlt_l)).mpr
        ⟨i, by simpa [hte_eq] using hi, rfl⟩
    have hv_old := hw_vals _ hlt_l
    have hle0 : (vs.level[(vs'.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := by
      by_cases hcond : (vs.level[(vs'.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ 0
      · exact Nat.le_zero.mp hcond
      · simp [hcond] at hv_old; rw [hv_old] at ht'; cases ht'
    have hval1 : vs.values[(vs'.trail[i]?.getD 0#32).toNat]?.getD 0#8 = 1#8 := by
      simpa [hle0] using hv_old.symm.trans ht'
    refine ⟨coreWitnessInv_vals_true_lvl0_entails hw hlt_l hval1 hle0, ?_⟩
    obtain ⟨idx0, hidx0, heq0⟩ := (hw.vals_true_iff _ hlt_l).mp hval1
    have hdiv0 : (vs.trail[idx0]?.getD 0#32).toNat / 2 =
        (vs'.trail[i]?.getD 0#32).toNat / 2 := by rw [heq0]
    have hrs0 := hw.level0_rsn_none idx0 hidx0 (by rwa [hdiv0])
    have hrs_eq := hrrs ((vs'.trail[i]?.getD 0#32).toNat / 2) (by omega) (by simp [hle0])
    rw [hdiv0] at hrs0
    rwa [hrs0] at hrs_eq
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    { ext_sound := hcv ▸ hw.ext_sound
      inconsistent_sound := fun hi => hw.inconsistent_sound (hinc' ▸ hi)
      arena := hcv ▸ hal ▸ har ▸ hw.arena
      watches := hcv ▸ hal ▸ hwl ▸ hdm' ▸ har ▸ hwv ▸ hws ▸ hw.watches
      cur_level_le := by rw [hcl']; simp
      trail_lits_lt := fun i hi => by
        simpa [hcv_eq, hte_eq, hcv] using hw_inv.trail_lits_lt i (by simpa [hte_eq] using hi)
      trail_vars_nodup := fun i j hi hj heq => by
        have hnd_m := hw_inv.trail_vars_nodup
        rw [hte_eq] at hnd_m
        rw [List.Nodup, List.pairwise_iff_getElem] at hnd_m
        have hlen_m : (List.map (fun l => l.toNat / 2)
            (vs'.trail.take h'.trail_end.toNat)).length = h'.trail_end.toNat := by
          rw [List.length_map, List.length_take, Nat.min_eq_left htrl_len']
        by_cases hij : i = j
        · exact hij
        · rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
          · have hbad := hnd_m i j (by rw [hlen_m]; exact hi) (by rw [hlen_m]; exact hj) hlt
            simp only [List.getElem_map, List.getElem_take] at hbad
            rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at heq
            exact absurd heq hbad
          · have hbad := hnd_m j i (by rw [hlen_m]; exact hj) (by rw [hlen_m]; exact hi) hgt
            simp only [List.getElem_map, List.getElem_take] at hbad
            rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at heq
            exact absurd heq.symm hbad
      vals_domain := fun l hl => by
        rw [hcv] at hl; simpa [hcv_eq, hcv] using hw_inv.vals_domain l (by rwa [hcv_eq, hcv])
      vals_true_iff := fun l hl => by
        rw [hcv] at hl
        simpa [hcv_eq, hte_eq, hcv] using hw_inv.vals_true_iff l (by rwa [hcv_eq, hcv])
      vals_false_iff := fun l hl => by
        rw [hcv] at hl
        simpa [hcv_eq, hte_eq, hcv] using hw_inv.vals_false_iff l (by rwa [hcv_eq, hcv])
      lvl_le := fun i hi => by
        simpa [hcl_eq, hcl', hte_eq] using hw_inv.lvl_le i (by simpa [hte_eq] using hi)
      dec_earliest := fun i j hi hj _ hdec => by
        have := hw_inv.lvl_le j (by simpa [hte_eq] using hj)
        rw [hcl_eq] at this; simp at this; omega
      levels_inhabited := fun L h1 hL => by rw [hcl'] at hL; simp at hL; omega
      level0_sound := fun i hi _ => (hl0_sound i hi).1
      trail_pos_inv := fun i hi => by
        simpa [hte_eq] using hw_inv.trail_pos_inv i (by simpa [hte_eq] using hi)
      level0_rsn_none := fun i hi _ => (hl0_sound i hi).2
      frame_trail_lt := fun L hL => by
        rw [hcl'] at hL; have hLz : L ≤ (0#64).toNat := by simpa using hL
        simpa [hftr, hte_eq] using hw_inv.frame_trail_lt L (by rwa [hcl_eq])
      frame_trail_mono := fun L1 L2 h12 hL2 => by
        rw [hcl'] at hL2; simp at hL2; have : L1 = 0 := by omega
        subst this; simp [hL2]
      frame_trail_before_lt := fun L h1 hL => by rw [hcl'] at hL; simp at hL; omega
      reason_inv := fun idx hidx => by
        dsimp only; intro hrsn; exact absurd (hl0_sound idx hidx).2 hrsn
      reason_lit_mem := fun idx hidx hrsn _ => absurd (hl0_sound idx hidx).2 hrsn
      srch_ok := hal ▸ har ▸ hw.srch_ok }
  have hwat' := denseWatchLargeOk_congr hwat hdm' hcv hal hoom' har hwv hws
  have hnd' : ArenaVarsNodup h'.arena_len.toNat vs'.arena := by
    rw [hal, har]; exact hnd
  let _ := hcl_nz
  exact ⟨hb', hw', hwat', hnd'⟩

/-! ## 3. Unit Assignment Witness & Trail Preservation -/

public theorem coreWitnessInv_assign {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    (hb : PropSearchHdrBounds h) (hl : ArrLensOk h propSearchArrs vs)
    (hw : CoreWitnessInv F0 F_cur h vs)
    {lit : BitVec 32} (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hun : vs.values[lit.toNat]?.getD 0#8 = 0#8)
    {assign_lvl rsn : BitVec 32} (ha_le : assign_lvl.toNat ≤ h.cur_level.toNat)
    (hrsn_lvl0 : assign_lvl = 0#32 →
      rsn = 0xFFFFFFFF#32 ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
    (hrsn_nz : assign_lvl ≠ 0#32 →
      rsn ≠ 0xFFFFFFFF#32 ∧
      if (rsn &&& pwBinFlag) ≠ 0#32 then
        let ot := (rsn &&& pwLitMask).toNat
        ot < 2 * h.cur_vars.toNat ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat, ot]) ∧
        ∃ k < h.trail_end.toNat,
          (vs.trail[k]?.getD 0#32).toNat = ot ^^^ 1 ∧
          (vs.level[ot / 2]?.getD 0#32).toNat ≤ assign_lvl.toNat
      else
        rsn.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
        arenaClauseGarb vs.arena rsn.toNat = false ∧
        lit.toNat ∈ arenaClauseLits vs.arena rsn.toNat ∧
        ∀ q ∈ arenaClauseLits vs.arena rsn.toNat,
          q = lit.toNat ∨
          ∃ k < h.trail_end.toNat,
            (vs.trail[k]?.getD 0#32).toNat = q ^^^ 1 ∧
            (vs.level[q / 2]?.getD 0#32).toNat ≤ assign_lvl.toNat)
    {flags' : List (BitVec 32)} {phases' : List (BitVec 8)}
    (hfl_len : flags'.length = h.max_vars.toNat)
    (hph_len : phases'.length = h.max_vars.toNat) :
    let v := lit.toNat / 2
    let h' := h.set_trail_end (h.trail_end + 1#64)
    let vs' : ArrVals :=
      { vs with
        values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
        flags := flags'
        level := vs.level.set v assign_lvl
        reason := vs.reason.set v rsn
        trail := vs.trail.set h.trail_end.toNat lit
        trail_pos := vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat)
        phases := phases' }
    h.trail_end.toNat < h.cur_vars.toNat ∧
    PropSearchHdrBounds h' ∧ ArrLensOk h' propSearchArrs vs' ∧
    CoreWitnessInv F0 F_cur h' vs' ∧
    PropTrailExt h h' vs vs' ∧ PropTrailRsnsPres h vs vs' := by
  intro v h' vs'
  have hte_lt : h.trail_end.toNat < h.cur_vars.toNat :=
    coreWitnessInv_trail_end_lt_of_unassigned hw hlit hun
  have hnot_var : ∀ i < h.trail_end.toNat, (vs.trail[i]?.getD 0#32).toNat / 2 ≠ v :=
    (coreWitnessInv_vals_zero_iff hw hlit).mp hun
  have hne_lit : lit.toNat ^^^ 1 ≠ lit.toNat := litNeg_ne_self lit.toNat
  have hcv_le := hb.dense.cur_vars_le
  have hmv32 : 2 * h.max_vars.toNat < 2 ^ 32 := propSearchHdrBounds_max_vars_lt32 hb
  have hv_lt : v < h.max_vars.toNat := by omega
  have hte_max : h.trail_end.toNat < h.max_vars.toNat := by omega
  have hte_add : (h.trail_end + 1#64).toNat = h.trail_end.toNat + 1 := by
    have : h.trail_end.toNat < 2 ^ 32 := by omega
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hl .values (by decide)
  have hlvl_len : vs.level.length = h.max_vars.toNat := hl .level (by decide)
  have hrsn_len : vs.reason.length = h.max_vars.toNat := hl .reason (by decide)
  have htrl_len : vs.trail.length = h.max_vars.toNat := hl .trail (by decide)
  have htp_len : vs.trail_pos.length = h.max_vars.toNat := hl .trail_pos (by decide)
  have hb' : PropSearchHdrBounds h' :=
    { dense :=
        { hb.dense with
          trail_end_le := by
            change (h.trail_end + 1#64).toNat ≤ h.cur_vars.toNat
            rw [hte_add]; omega
          propagated_le := by
            change h.propagated.toNat ≤ (h.trail_end + 1#64).toNat
            rw [hte_add]; have := hb.dense.propagated_le; omega }
      delayed_cap_lt := hb.delayed_cap_lt }
  have hl' : ArrLensOk h' propSearchArrs vs' := fun a ha => by
    have ha0 := hl a ha
    cases a with
    | values =>
      change ((vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8).length =
        2 * h.max_vars.toNat
      simp [hvals_len]
    | flags => exact hfl_len
    | level => change (vs.level.set v assign_lvl).length = h.max_vars.toNat; simp [hlvl_len]
    | reason => change (vs.reason.set v rsn).length = h.max_vars.toNat; simp [hrsn_len]
    | trail =>
      change (vs.trail.set h.trail_end.toNat lit).length = h.max_vars.toNat; simp [htrl_len]
    | trail_pos =>
      change (vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat)).length = h.max_vars.toNat
      simp [htp_len]
    | phases => exact hph_len
    | watch_vec | arena | watch_stk | frame_trail | delayed | wsort => exact ha0
    | _ => exact absurd ha (by decide)
  have htrl_get : ∀ i < h.trail_end.toNat + 1,
      (vs'.trail[i]?.getD 0#32).toNat =
        if i = h.trail_end.toNat then lit.toNat else (vs.trail[i]?.getD 0#32).toNat := fun i _ => by
    by_cases he : i = h.trail_end.toNat
    · subst he; simp [vs', List.getElem?_set_self (by rw [htrl_len]; exact hte_max)]
    · simp [vs', he, List.getElem?_set_ne (Ne.symm he)]
  have hvals_get : ∀ l < 2 * h.cur_vars.toNat,
      vs'.values[l]?.getD 0#8 =
        if l = lit.toNat ^^^ 1 then 0xFF#8 else if l = lit.toNat then 1#8
        else vs.values[l]?.getD 0#8 := fun l hl => by
    by_cases hn : l = lit.toNat ^^^ 1
    · subst hn; simp only [↓reduceIte]; dsimp only [vs']
      rw [List.getElem?_set_self (by rw [List.length_set, hvals_len]; omega)]; rfl
    · simp only [hn, ↓reduceIte]
      by_cases hp : l = lit.toNat
      · subst hp; simp only [↓reduceIte]; dsimp only [vs']
        rw [List.getElem?_set_ne (Ne.symm hn), List.getElem?_set_self (by rw [hvals_len]; omega)]
        rfl
      · simp only [hp, ↓reduceIte]; dsimp only [vs']
        rw [List.getElem?_set_ne (Ne.symm hn), List.getElem?_set_ne (Ne.symm hp)]
  have hlvl_new : (vs'.level[v]?.getD 0#32).toNat = assign_lvl.toNat := by
    dsimp only [vs']; rw [List.getElem?_set_self (by rw [hlvl_len]; exact hv_lt)]; rfl
  have hrsn_new : vs'.reason[v]?.getD 0xFFFFFFFF#32 = rsn := by
    dsimp only [vs']; rw [List.getElem?_set_self (by rw [hrsn_len]; exact hv_lt)]; rfl
  have htrl_old : ∀ i < h.trail_end.toNat, vs'.trail[i]? = vs.trail[i]? := fun i hi => by
    dsimp only [vs']; exact List.getElem?_set_ne (by omega)
  have hlvl_old : ∀ i < h.trail_end.toNat,
      vs'.level[(vs.trail[i]?.getD 0#32).toNat / 2]? =
        vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]? := fun i hi => by
    dsimp only [vs']; exact List.getElem?_set_ne (Ne.symm (hnot_var i hi))
  have hrsn_old : ∀ i < h.trail_end.toNat,
      vs'.reason[(vs.trail[i]?.getD 0#32).toNat / 2]? =
        vs.reason[(vs.trail[i]?.getD 0#32).toNat / 2]? := fun i hi => by
    dsimp only [vs']; exact List.getElem?_set_ne (Ne.symm (hnot_var i hi))
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    { ext_sound := hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      arena := hw.arena
      watches := hw.watches
      cur_level_le := by
        change h.cur_level.toNat ≤ (h.trail_end + 1#64).toNat
        rw [hte_add]; have := hw.cur_level_le; omega
      trail_lits_lt := fun i hi => by
        change i < (h.trail_end + 1#64).toNat at hi; rw [hte_add] at hi
        rw [htrl_get i hi]; split
        · exact hlit
        · exact hw.trail_lits_lt i (by omega)
      trail_vars_nodup := fun i j hi hj hdv => by
        change i < (h.trail_end + 1#64).toNat at hi
        change j < (h.trail_end + 1#64).toNat at hj
        rw [hte_add] at hi hj; rw [htrl_get i hi, htrl_get j hj] at hdv
        by_cases hie : i = h.trail_end.toNat
        · by_cases hje : j = h.trail_end.toNat
          · exact hie.trans hje.symm
          · simp [hie, hje] at hdv; exact absurd hdv.symm (hnot_var j (by omega))
        · by_cases hje : j = h.trail_end.toNat
          · simp [hie, hje] at hdv; exact absurd hdv (hnot_var i (by omega))
          · simp [hie, hje] at hdv; exact hw.trail_vars_nodup i j (by omega) (by omega) hdv
      vals_domain := fun l hl => by
        rw [hvals_get l hl]
        by_cases hn : l = lit.toNat ^^^ 1
        · simp [hn]
        · simp only [hn, ↓reduceIte]
          by_cases hp : l = lit.toNat
          · simp [hp]
          · simp only [hp, ↓reduceIte]; exact hw.vals_domain l hl
      vals_true_iff := fun l hl => by
        rw [hvals_get l hl]; change _ ↔ ∃ i < (h.trail_end + 1#64).toNat, _; rw [hte_add]
        constructor
        · intro h1; by_cases hn : l = lit.toNat ^^^ 1
          · simp [hn] at h1
          · simp only [hn, ↓reduceIte] at h1; by_cases hp : l = lit.toNat
            · exact ⟨h.trail_end.toNat, by omega, by rw [htrl_get _ (by omega)]; simp [hp]⟩
            · simp only [hp, ↓reduceIte] at h1
              obtain ⟨i, hi, heq⟩ := (hw.vals_true_iff l hl).mp h1
              exact ⟨i, by omega,
                by rw [htrl_get i (by omega)]; simp [show i ≠ h.trail_end.toNat by omega, heq]⟩
        · rintro ⟨i, hi, heq⟩; rw [htrl_get i hi] at heq
          by_cases hie : i = h.trail_end.toNat
          · simp only [hie, ↓reduceIte] at heq; subst heq; simp [Ne.symm hne_lit]
          · simp only [hie, ↓reduceIte] at heq
            have hlv : l / 2 ≠ v := by rw [← heq]; exact hnot_var i (by omega)
            have h1 : l ≠ lit.toNat ^^^ 1 := fun h => hlv (by rw [h, nat_xor1_div2])
            have h2 : l ≠ lit.toNat := fun h => hlv (by rw [h])
            simp only [h1, h2, ↓reduceIte]; exact (hw.vals_true_iff l hl).mpr ⟨i, by omega, heq⟩
      vals_false_iff := fun l hl => by
        rw [hvals_get l hl]; change _ ↔ ∃ i < (h.trail_end + 1#64).toNat, _; rw [hte_add]
        constructor
        · intro h1; by_cases hn : l = lit.toNat ^^^ 1
          · exact ⟨h.trail_end.toNat, by omega, by
              rw [htrl_get _ (by omega)]; simp only [↓reduceIte, hn]; exact (litNeg_litNeg _).symm⟩
          · simp only [hn, ↓reduceIte] at h1; by_cases hp : l = lit.toNat
            · simp [hp] at h1
            · simp only [hp, ↓reduceIte] at h1
              obtain ⟨i, hi, heq⟩ := (hw.vals_false_iff l hl).mp h1
              exact ⟨i, by omega,
                by rw [htrl_get i (by omega)]; simp [show i ≠ h.trail_end.toNat by omega, heq]⟩
        · rintro ⟨i, hi, heq⟩; rw [htrl_get i hi] at heq
          by_cases hie : i = h.trail_end.toNat
          · simp only [hie, ↓reduceIte] at heq
            have hl_eq : l = lit.toNat ^^^ 1 := by
              have h := congrArg litNeg heq
              have h1 : litNeg (l ^^^ 1) = l := litNeg_litNeg l
              rw [h1] at h; exact h.symm
            simp [hl_eq]
          · simp only [hie, ↓reduceIte] at heq
            have hlv : l / 2 ≠ v := by
              have h := hnot_var i (by omega); rw [heq] at h; rwa [nat_xor1_div2] at h
            have h1 : l ≠ lit.toNat ^^^ 1 := fun h => hlv (by rw [h, nat_xor1_div2])
            have h2 : l ≠ lit.toNat := fun h => hlv (by rw [h])
            simp only [h1, h2, ↓reduceIte]; exact (hw.vals_false_iff l hl).mpr ⟨i, by omega, heq⟩
      lvl_le := fun i hi => by
        change i < (h.trail_end + 1#64).toNat at hi; rw [hte_add] at hi
        rw [htrl_get i hi]; by_cases hie : i = h.trail_end.toNat
        · subst hie; simp only [↓reduceIte]; rw [show lit.toNat / 2 = v from rfl, hlvl_new]
          exact ha_le
        · simp only [hie, ↓reduceIte]; rw [hlvl_old i (by omega)]; exact hw.lvl_le i (by omega)
      dec_earliest := fun i j hi hj hlv hdec => by
        change i < (h.trail_end + 1#64).toNat at hi
        change j < (h.trail_end + 1#64).toNat at hj
        rw [hte_add] at hi hj
        by_cases hje : j = h.trail_end.toNat
        · subst hje
          rw [htrl_get _ hj] at hdec
          simp only [↓reduceIte] at hdec
          rw [show lit.toNat / 2 = v from rfl, hlvl_new, hrsn_new] at hdec
          have hanz : assign_lvl ≠ 0#32 := by
            intro hc; subst hc; simp at hdec
          exact absurd hdec.2 (hrsn_nz hanz).1
        · by_cases hie : i = h.trail_end.toNat
          · omega
          · rw [htrl_get i hi] at hlv
            rw [htrl_get j hj] at hlv hdec
            simp only [hie, hje, ↓reduceIte] at hlv hdec
            rw [hlvl_old i (by omega), hlvl_old j (by omega)] at hlv
            rw [hlvl_old j (by omega), hrsn_old j (by omega)] at hdec
            exact hw.dec_earliest i j (by omega) (by omega) hlv hdec
      levels_inhabited := fun L h1 hL => by
        obtain ⟨i, hi, heq⟩ := hw.levels_inhabited L h1 hL
        refine ⟨i, by change i < (h.trail_end + 1#64).toNat; rw [hte_add]; omega, ?_⟩
        rw [htrl_get i (by omega)]; simp only [show i ≠ h.trail_end.toNat by omega, ↓reduceIte]
        rw [hlvl_old i hi]; exact heq
      level0_sound := fun i hi hl0 => by
        change i < (h.trail_end + 1#64).toNat at hi; rw [hte_add] at hi
        rw [htrl_get i hi] at hl0 ⊢; by_cases hie : i = h.trail_end.toNat
        · subst hie; simp only [↓reduceIte] at hl0 ⊢
          rw [show lit.toNat / 2 = v from rfl, hlvl_new] at hl0
          have hal0 : assign_lvl = 0#32 := BitVec.eq_of_toNat_eq hl0
          exact (hrsn_lvl0 hal0).2
        · simp only [hie, ↓reduceIte] at hl0 ⊢; rw [hlvl_old i (by omega)] at hl0
          exact hw.level0_sound i (by omega) hl0
      trail_pos_inv := fun i hi => by
        change i < (h.trail_end + 1#64).toNat at hi; rw [hte_add] at hi
        rw [htrl_get i hi]; by_cases hie : i = h.trail_end.toNat
        · subst hie; simp only [↓reduceIte]; dsimp only [vs', v]
          rw [List.getElem?_set_self (by rw [htp_len]; exact hv_lt), Option.getD_some,
            bv32_ofNat_toNat (by omega)]
        · simp only [hie, ↓reduceIte]; dsimp only [vs']
          rw [List.getElem?_set_ne (Ne.symm (hnot_var i (by omega)))]
          exact hw.trail_pos_inv i (by omega)
      level0_rsn_none := fun i hi hl0 => by
        change i < (h.trail_end + 1#64).toNat at hi; rw [hte_add] at hi
        rw [htrl_get i hi] at hl0 ⊢; by_cases hie : i = h.trail_end.toNat
        · subst hie; simp only [↓reduceIte] at hl0 ⊢
          rw [show lit.toNat / 2 = v from rfl, hlvl_new] at hl0
          have hal0 : assign_lvl = 0#32 := BitVec.eq_of_toNat_eq hl0
          rw [show lit.toNat / 2 = v from rfl, hrsn_new]
          exact (hrsn_lvl0 hal0).1
        · simp only [hie, ↓reduceIte] at hl0 ⊢
          rw [hlvl_old i (by omega)] at hl0; rw [hrsn_old i (by omega)]
          exact hw.level0_rsn_none i (by omega) hl0
      frame_trail_lt := fun L hL => by
        change (vs.frame_trail[L]?.getD 0#32).toNat ≤ (h.trail_end + 1#64).toNat
        rw [hte_add]; have := hw.frame_trail_lt L hL; omega
      frame_trail_mono := hw.frame_trail_mono
      frame_trail_before_lt := fun L h1 hL i hi => by
        have hlt_te : i < h.trail_end.toNat := Nat.lt_of_lt_of_le hi (hw.frame_trail_lt L hL)
        rw [htrl_get i (by omega)]
        simp only [show i ≠ h.trail_end.toNat by omega, ↓reduceIte]
        rw [hlvl_old i hlt_te]
        exact hw.frame_trail_before_lt L h1 hL i hi
      reason_inv := fun idx hidx => by
        change idx < (h.trail_end + 1#64).toNat at hidx; rw [hte_add] at hidx
        by_cases hidx_e : idx = h.trail_end.toNat
        · subst hidx_e
          intro p rsn0 hrsn0
          have hp_eq : p = lit.toNat := by simp [p, htrl_get _ (Nat.lt_succ_self _)]
          have hrsn_eq : rsn0 = rsn := by dsimp only [rsn0]; rw [hp_eq]; exact hrsn_new
          rw [hrsn_eq] at hrsn0 ⊢
          have hanz : assign_lvl ≠ 0#32 := fun hz => absurd (hrsn_lvl0 hz).1 hrsn0
          have hspec := (hrsn_nz hanz).2
          split at hspec
          · rename_i hbin
            have hbin' : (rsn &&& 0x80000000#32) ≠ 0#32 := hbin
            split
            · obtain ⟨hot, hent, k, hk, htk, hklvl⟩ := hspec
              have hk_ne : k ≠ h.trail_end.toNat := by omega
              have htk' :
                  (vs'.trail[k]?.getD 0#32).toNat = (rsn &&& 0x7FFFFFFF#32).toNat ^^^ 1 := by
                rw [htrl_get k (by omega)]; simp [hk_ne, htk, pwLitMask]
              have hklvl_old : (vs'.level[(rsn &&& 0x7FFFFFFF#32).toNat / 2]?.getD 0#32).toNat =
                  (vs.level[(rsn &&& 0x7FFFFFFF#32).toNat / 2]?.getD 0#32).toNat := by
                have hvar : (rsn &&& 0x7FFFFFFF#32).toNat / 2 ≠ v := by
                  have := hnot_var k hk; rw [htk, nat_xor1_div2] at this; exact this
                dsimp only [vs']; rw [List.getElem?_set_ne (Ne.symm hvar)]
              have hplvl : (vs'.level[p / 2]?.getD 0#32).toNat = assign_lvl.toNat := by
                rw [hp_eq]; exact hlvl_new
              exact ⟨hot, by rwa [hp_eq], k, hk, htk', by rw [hklvl_old, hplvl]; exact hklvl⟩
            · contradiction
          · rename_i hnb
            split
            · contradiction
            · obtain ⟨href, hng, _, hall⟩ := hspec
              dsimp only [vs']
              refine ⟨href, hng, fun q hq => ?_⟩
              rcases hall q hq with rfl | ⟨k, hk, htk, hklvl⟩
              · exact Or.inl hp_eq.symm
              · refine Or.inr ⟨k, hk, by
                  rw [htrl_get k (by omega)]; simp [show k ≠ h.trail_end.toNat by omega, htk], ?_⟩
                have hvar : q / 2 ≠ v := by
                  have := hnot_var k hk; rw [htk, nat_xor1_div2] at this; exact this
                have hqlvl : (vs'.level[q / 2]?.getD 0#32).toNat =
                    (vs.level[q / 2]?.getD 0#32).toNat := by
                  dsimp only [vs']; rw [List.getElem?_set_ne (Ne.symm hvar)]
                have hplvl : (vs'.level[p / 2]?.getD 0#32).toNat = assign_lvl.toNat := by
                  rw [hp_eq]; exact hlvl_new
                rw [hqlvl, hplvl]; exact hklvl
        · have hidx_lt : idx < h.trail_end.toNat := by omega
          intro p rsn0 hrsn0
          have hp_eq : p = (vs.trail[idx]?.getD 0#32).toNat := by
            simp [p, htrl_get idx (by omega), hidx_e]
          have hrsn_eq :
              rsn0 = vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 := by
            dsimp only [rsn0]; rw [hp_eq, hrsn_old idx hidx_lt]
          have h0 := hw.reason_inv idx hidx_lt (by rwa [← hrsn_eq])
          rw [hrsn_eq] at hrsn0 ⊢
          have hplvl : (vs'.level[p / 2]?.getD 0#32).toNat =
              (vs.level[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat := by
            rw [hp_eq, hlvl_old idx hidx_lt]
          by_cases hbin : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
              0x80000000#32) = 0#32
          · simp only [hbin, ne_eq, not_true_eq_false, ↓reduceIte] at h0 ⊢
            obtain ⟨href, hng, hall⟩ := h0
            dsimp only [vs']
            refine ⟨href, hng, fun q hq => ?_⟩
            rcases hall q hq with hqp | ⟨k, hk, htk, hklvl⟩
            · exact Or.inl (hp_eq ▸ hqp)
            · refine Or.inr ⟨k, hk,
                by rw [htrl_get k (by omega)]; simp [show k ≠ h.trail_end.toNat by omega, htk], ?_⟩
              have hvar : q / 2 ≠ v := by
                have := hnot_var k (Nat.lt_trans hk hidx_lt)
                rw [htk, nat_xor1_div2] at this; exact this
              have hqlvl : (vs'.level[q / 2]?.getD 0#32).toNat =
                  (vs.level[q / 2]?.getD 0#32).toNat := by
                dsimp only [vs']; rw [List.getElem?_set_ne (Ne.symm hvar)]
              rw [hqlvl, hplvl]; exact hklvl
          · simp only [hbin, ne_eq, not_false_eq_true, ↓reduceIte] at h0 ⊢
            obtain ⟨hot, hent, k, hk, htk, hklvl⟩ := h0
            have hvar : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
                0x7FFFFFFF#32).toNat / 2 ≠ v := by
              have := hnot_var k (Nat.lt_trans hk hidx_lt)
              rw [htk, nat_xor1_div2] at this; exact this
            have hotlvl :
                (vs'.level[(vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD
                  0xFFFFFFFF#32 &&& 0x7FFFFFFF#32).toNat / 2]?.getD 0#32).toNat =
                (vs.level[(vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD
                  0xFFFFFFFF#32 &&& 0x7FFFFFFF#32).toNat / 2]?.getD 0#32).toNat := by
              dsimp only [vs']; rw [List.getElem?_set_ne (Ne.symm hvar)]
            exact ⟨hot, hp_eq ▸ hent, k, hk,
              by rw [htrl_get k (by omega)]; simp [show k ≠ h.trail_end.toNat by omega, htk],
              by rw [hotlvl, hplvl]; exact hklvl⟩
      reason_lit_mem := fun idx hidx hrsn0 hb0 => by
        change idx < (h.trail_end + 1#64).toNat at hidx; rw [hte_add] at hidx
        by_cases hidx_e : idx = h.trail_end.toNat
        · subst hidx_e
          have hp_eq : (vs'.trail[h.trail_end.toNat]?.getD 0#32).toNat = lit.toNat := by
            rw [htrl_get _ (Nat.lt_succ_self _)]; simp
          have hrsn_eq : vs'.reason[(vs'.trail[h.trail_end.toNat]?.getD 0#32).toNat / 2]?.getD
              0xFFFFFFFF#32 = rsn := by
            rw [hp_eq]; exact hrsn_new
          rw [hrsn_eq] at hrsn0 hb0
          have hanz : assign_lvl ≠ 0#32 := fun hz => absurd (hrsn_lvl0 hz).1 hrsn0
          have hspec := (hrsn_nz hanz).2
          have hbin : ¬ ((rsn &&& pwBinFlag) ≠ 0#32) := by simp [pwBinFlag, hb0]
          simp only [hbin, ↓reduceIte] at hspec
          rw [hp_eq, hrsn_new]; dsimp only [vs']; exact hspec.2.2.1
        · have hp_eq : (vs'.trail[idx]?.getD 0#32).toNat = (vs.trail[idx]?.getD 0#32).toNat := by
            rw [htrl_get idx (by omega)]; simp [hidx_e]
          have hrsn_eq : vs'.reason[(vs'.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
              vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 := by
            rw [hp_eq, hrsn_old idx (by omega)]
          rw [hp_eq, hrsn_old idx (by omega)]
          rw [hrsn_eq] at hrsn0 hb0
          dsimp only [vs']
          exact hw.reason_lit_mem idx (by omega) hrsn0 hb0
      srch_ok := hw.srch_ok }
  have hte_ext : PropTrailExt h h' vs vs' :=
    { trail_end_ge := by change h.trail_end.toNat ≤ (h.trail_end + 1#64).toNat; rw [hte_add]; omega
      trail_pres := htrl_old
      values_pres l hl_lt hnz := by
        have hv0 := hvals_get l hl_lt
        have hnl_zero : l ≠ lit.toNat := fun he => absurd (he ▸ hun) hnz
        have hnl_neg : l ≠ lit.toNat ^^^ 1 := by
          intro he
          have hzero : vs.values[l]?.getD 0#8 = 0#8 :=
            (coreWitnessInv_vals_zero_iff hw hl_lt).mpr fun i hi => by
              rw [he, nat_xor1_div2]; exact hnot_var i hi
          exact absurd hzero hnz
        simp only [hnl_neg, hnl_zero, ↓reduceIte] at hv0
        have hl_len : l < vs.values.length := by rw [hvals_len]; omega
        have hl_len' : l < vs'.values.length := by
          dsimp only [vs']; simp [hvals_len]; omega
        rw [List.getElem?_eq_getElem hl_len, List.getElem?_eq_getElem hl_len'] at hv0 ⊢
        simp only [Option.getD_some] at hv0; rw [hv0]
      level_pres := hlvl_old
      trail_pos_pres i hi := by
        dsimp only [vs']; exact List.getElem?_set_ne (Ne.symm (hnot_var i hi)) }
  have hrsns_ext : PropTrailRsnsPres h vs vs' := hrsn_old
  exact ⟨hte_lt, hb', hl', hw', hte_ext, hrsns_ext⟩

/-! ## 4. Binary & Large Reason Resolution and Conflict Clauses -/

private theorem entails_swap_pair {F : CNF Nat} {a b : Nat}
    (h : F.EntailsClause (cnfClause [a, b])) :
    F.EntailsClause (cnfClause [b, a]) := by
  rw [CNF.entails_clause_def] at h ⊢
  intro α hα
  have hs := h α hα
  rw [clause_sat_cnfClause_iff] at hs ⊢
  rcases hs with ⟨l, hl, hls⟩
  refine ⟨l, ?_, hls⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl ⊢
  exact hl.symm

public theorem bin_assign_reason_ok {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hb : PropSearchHdrBounds h) (hw : CoreWitnessInv F0 F_cur h vs)
    {not_lit blk : BitVec 32} (hnot_lt : not_lit.toNat < 2 * h.cur_vars.toNat)
    (hblk_lt : blk.toNat < 2 * h.cur_vars.toNat)
    (hnot_false : vs.values[not_lit.toNat]?.getD 0#8 = 0xFF#8)
    (hbin : (cnfOfClauses F_cur).EntailsClause (cnfClause [not_lit.toNat, blk.toNat]))
    {bigbig : Bool} {jr : BitVec 32}
    (hjr_eq : jr =
      let nr := vs.reason[not_lit.toNat / 2]?.getD 0xFFFFFFFF#32
      if bigbig ∧ nr ≠ 0xFFFFFFFF#32 ∧ (nr &&& pwBinFlag) ≠ 0#32 then nr
      else not_lit ||| pwBinFlag)
    (nl_lvl : BitVec 32) (hnl_eq : nl_lvl = vs.level[not_lit.toNat / 2]?.getD 0#32) :
    nl_lvl.toNat ≤ h.cur_level.toNat ∧
    (nl_lvl = 0#32 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [blk.toNat])) ∧
    (jr ≠ 0xFFFFFFFF#32 ∧
      if (jr &&& pwBinFlag) ≠ 0#32 then
        let ot := (jr &&& pwLitMask).toNat
        ot < 2 * h.cur_vars.toNat ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [blk.toNat, ot]) ∧
        ∃ k < h.trail_end.toNat,
          (vs.trail[k]?.getD 0#32).toNat = ot ^^^ 1 ∧
          (vs.level[ot / 2]?.getD 0#32).toNat ≤ nl_lvl.toNat
      else False) := by
  let _ := hblk_lt
  obtain ⟨k0, hk0, htk0⟩ := (hw.vals_false_iff not_lit.toNat hnot_lt).mp hnot_false
  have hk0_div : (vs.trail[k0]?.getD 0#32).toNat / 2 = not_lit.toNat / 2 := by
    rw [htk0]; exact nat_xor1_div2 _
  have hle_lvl : nl_lvl.toNat ≤ h.cur_level.toNat := by
    rw [hnl_eq, ← hk0_div]; exact hw.lvl_le k0 hk0
  have hbin_sw : (cnfOfClauses F_cur).EntailsClause (cnfClause [blk.toNat, not_lit.toNat]) :=
    entails_swap_pair hbin
  refine ⟨hle_lvl, fun hl0 => ?_, ?_⟩
  · have hneg : (cnfOfClauses F_cur).EntailsClause (cnfClause [not_lit.toNat ^^^ 1]) :=
      coreWitnessInv_vals_false_lvl0_entails hw hnot_lt hnot_false (by rw [← hnl_eq, hl0]; rfl)
    have hres := dense_resolve_bin_unit hbin_sw (Or.inr rfl) hneg
    by_cases he : blk.toNat = not_lit.toNat
    · simp only [he, ↓reduceIte] at hres; rw [he]; exact hres
    · simp only [he, ↓reduceIte] at hres; exact hres
  · by_cases hbb : bigbig = true ∧
        vs.reason[not_lit.toNat / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧
        (vs.reason[not_lit.toNat / 2]?.getD 0xFFFFFFFF#32 &&& pwBinFlag) ≠ 0#32
    · let nr := vs.reason[not_lit.toNat / 2]?.getD 0xFFFFFFFF#32
      have hjr : jr = nr := by
        rw [hjr_eq]; dsimp only
        split
        · rfl
        · rename_i hnc; exact absurd hbb hnc
      rw [hjr]
      have hrsn_inv := hw.reason_inv k0 hk0 (by rw [hk0_div]; exact hbb.2.1)
      simp only [htk0, nat_xor1_div2] at hrsn_inv
      split at hrsn_inv
      · obtain ⟨hot, hent_ot, k1, hk1, htk1, hklvl⟩ := hrsn_inv
        have hbin_flag : (nr &&& pwBinFlag) ≠ 0#32 := hbb.2.2
        refine ⟨hbb.2.1, ?_⟩
        simp only [hbin_flag, ne_eq, not_false_eq_true, ↓reduceIte]
        have hres : (cnfOfClauses F_cur).EntailsClause
            (cnfClause [blk.toNat, (nr &&& pwLitMask).toNat]) := by
          rw [CNF.entails_clause_def]; intro α hα
          have s1 := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hbin_sw α hα)
          have s2 := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hent_ot α hα)
          rw [← clauseEvalVal_iff]
          simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false] at s1 s2 ⊢
          have hnl : evalLitVal α (not_lit.toNat ^^^ 1) = !(evalLitVal α not_lit.toNat) := by
            simpa [litNeg] using evalLitVal_litNeg α not_lit.toNat
          rw [hnl, Bool.or_eq_true] at s2
          rw [Bool.or_eq_true] at s1 ⊢
          rcases s1 with hb1 | hn1 <;> rcases s2 with hn2 | ho2
          · exact Or.inl hb1
          · exact Or.inl hb1
          · simp [hn1] at hn2
          · exact Or.inr (by simpa [pwLitMask] using ho2)
        refine ⟨hot, hres, k1, Nat.lt_trans hk1 hk0, htk1, ?_⟩
        rwa [← hnl_eq] at hklvl
      · exact absurd hbb.2.2 ‹_›
    · have hjr : jr = not_lit ||| pwBinFlag := by
        rw [hjr_eq]; dsimp only
        simp only [hbb, ↓reduceIte]
      rw [hjr]
      have hmv32 : 2 * h.max_vars.toNat < 2 ^ 32 := propSearchHdrBounds_max_vars_lt32 hb
      have hcv_le := hb.dense.cur_vars_le
      have hnot_31 : not_lit.toNat < 2 ^ 31 - 1 := by
        have := hb.dense.max_vars_lt
        have : dimacsBound = 2 ^ 28 := rfl
        omega
      have hm : not_lit &&& pwLitMask = not_lit :=
        BitVec.eq_of_toNat_eq (bv32_mask7f_toNat_lt (by omega))
      obtain ⟨hne, hfl, hval⟩ := bv32_bin_rsn_props hnot_31
      rw [hm] at hne hfl hval
      refine ⟨hne, ?_⟩
      simp only [hfl, ne_eq, not_false_eq_true, ↓reduceIte, hval]
      refine ⟨hnot_lt, hbin_sw, k0, hk0, htk0, ?_⟩
      rw [← hnl_eq]
      exact Nat.le_refl _

public theorem large_assign_reason_ok {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    {cref : BitVec 32} (hcr_lt : cref.toNat < 0x80000000)
    (href : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena cref.toNat = false)
    {other : BitVec 32} (hmem : other.toNat ∈ arenaClauseLits vs.arena cref.toNat)
    (alvl : BitVec 32) (hale : alvl.toNat ≤ h.cur_level.toNat)
    (hall : ∀ q ∈ arenaClauseLits vs.arena cref.toNat, q ≠ other.toNat →
      q < 2 * h.cur_vars.toNat ∧
      vs.values[q]?.getD 0#8 = 0xFF#8 ∧
      (vs.level[q / 2]?.getD 0#32).toNat ≤ alvl.toNat) :
    alvl.toNat ≤ h.cur_level.toNat ∧
    (alvl = 0#32 →
      cref = 0xFFFFFFFF#32 ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [other.toNat]) ∨
      (cnfOfClauses F_cur).EntailsClause (cnfClause [other.toNat])) ∧
    (alvl ≠ 0#32 →
      cref ≠ 0xFFFFFFFF#32 ∧
      if (cref &&& pwBinFlag) ≠ 0#32 then False
      else
        cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
        arenaClauseGarb vs.arena cref.toNat = false ∧
        other.toNat ∈ arenaClauseLits vs.arena cref.toNat ∧
        ∀ q ∈ arenaClauseLits vs.arena cref.toNat,
          q = other.toNat ∨
          ∃ k < h.trail_end.toNat,
            (vs.trail[k]?.getD 0#32).toNat = q ^^^ 1 ∧
            (vs.level[q / 2]?.getD 0#32).toNat ≤ alvl.toNat) := by
  refine ⟨hale, fun hl0 => Or.inr ?_, fun _ => ?_⟩
  · have hent := hw.arena.entails cref.toNat href hng
    have hlts := hw.arena.lits_lt cref.toNat href hng
    exact entails_of_mem_or_false hent fun q hq => by
      by_cases hqe : q = other.toNat
      · subst hqe; exact Or.inl List.mem_cons_self
      · obtain ⟨hqlt, hqf, hqlvl⟩ := hall q hq hqe
        have hql0 : (vs.level[q / 2]?.getD 0#32).toNat = 0 := by
          have : alvl.toNat = 0 := by rw [hl0]; rfl
          omega
        exact Or.inr (coreWitnessInv_vals_false_lvl0_entails hw hqlt hqf hql0)
  · have hcr_ne : cref ≠ 0xFFFFFFFF#32 := fun hc => by subst hc; revert hcr_lt; decide
    have hcr_f0 : ¬ ((cref &&& pwBinFlag) ≠ 0#32) := by
      have hmask : cref &&& pwLitMask = cref :=
        BitVec.eq_of_toNat_eq (bv32_mask7f_toNat_lt hcr_lt)
      have hz : cref &&& pwBinFlag = 0#32 := by rw [← hmask]; exact bv32_mask7f_flag0 cref
      simp [hz]
    refine ⟨hcr_ne, ?_⟩
    simp only [hcr_f0, ↓reduceIte]
    refine ⟨href, hng, hmem, fun q hq => ?_⟩
    by_cases hqe : q = other.toNat
    · exact Or.inl hqe
    · obtain ⟨hqlt, hqf, hqlvl⟩ := hall q hq hqe
      obtain ⟨k, hk, htk⟩ := (hw.vals_false_iff q hqlt).mp hqf
      exact Or.inr ⟨k, hk, htk, hqlvl⟩

public theorem bin_conflict_ok {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (_hw : CoreWitnessInv F0 F_cur h vs)
    {l0 l1 : BitVec 32} (h0 : l0.toNat < 2 * h.cur_vars.toNat)
    (h1 : l1.toNat < 2 * h.cur_vars.toNat)
    (hv0 : vs.values[l0.toNat]?.getD 0#8 = 0xFF#8)
    (hv1 : vs.values[l1.toNat]?.getD 0#8 = 0xFF#8)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [l0.toNat, l1.toNat])) :
    PropConflictOkW F_cur
      (((h.set_confl_type 1#64).set_confl_lit0 (l0.setWidth 64)).set_confl_lit1 (l1.setWidth 64))
      vs :=
  { type_ok := Or.inl rfl
    bin := fun _ => by
      dsimp only [FullHdr.set_confl_type, FullHdr.set_confl_lit0, FullHdr.set_confl_lit1]
      rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]
      exact ⟨h0, h1, hv0, hv1, hent⟩
    large := fun hc => by cases hc }

public theorem large_conflict_ok {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    {cref : BitVec 32} (hcr_lt : cref.toNat < 0x80000000)
    (href : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena cref.toNat = false)
    (hall : ∀ l ∈ arenaClauseLits vs.arena cref.toNat, vs.values[l]?.getD 0#8 = 0xFF#8) :
    PropConflictOkW F_cur ((h.set_confl_type 2#64).set_confl_ref (cref.setWidth 64)) vs :=
  let hwf := hw.arena.refs_wf cref.toNat href
  { type_ok := Or.inr rfl
    bin := fun hc => by cases hc
    large := fun _ => by
      dsimp only [FullHdr.set_confl_type, FullHdr.set_confl_ref]
      rw [bv32_setWidth64_toNat]
      exact ⟨hcr_lt, href, hng, Nat.le_trans (by decide : 2 ≤ 3) hwf.2.1, hall⟩ }

public theorem propConflictOkW_root_unsat {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (hc : PropConflictOkW F_cur h vs) (hl0 : h.cur_level = 0#64) :
    (cnfOfClauses F_cur).Unsat := by
  rcases hc.type_ok with h1 | h2
  · obtain ⟨hl0_lt, hl1_lt, hv0, hv1, hent⟩ := hc.bin h1
    have ht0 : (vs.level[h.confl_lit0.toNat / 2]?.getD 0#32).toNat = 0 := by
      obtain ⟨i, hi, heq⟩ := (hw.vals_false_iff _ hl0_lt).mp hv0
      have hdiv : (vs.trail[i]?.getD 0#32).toNat / 2 = h.confl_lit0.toNat / 2 := by
        rw [heq]; exact nat_xor1_div2 _
      have := hw.lvl_le i hi; rw [hl0, hdiv] at this; exact Nat.le_zero.mp this
    have ht1 : (vs.level[h.confl_lit1.toNat / 2]?.getD 0#32).toNat = 0 := by
      obtain ⟨i, hi, heq⟩ := (hw.vals_false_iff _ hl1_lt).mp hv1
      have hdiv : (vs.trail[i]?.getD 0#32).toNat / 2 = h.confl_lit1.toNat / 2 := by
        rw [heq]; exact nat_xor1_div2 _
      have := hw.lvl_le i hi; rw [hl0, hdiv] at this; exact Nat.le_zero.mp this
    have hn0 := coreWitnessInv_vals_false_lvl0_entails hw hl0_lt hv0 ht0
    have hn1 := coreWitnessInv_vals_false_lvl0_entails hw hl1_lt hv1 ht1
    exact unsat_of_entails_nil (entails_of_mem_or_false hent fun q hq => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl
      · exact Or.inr hn0
      · exact Or.inr hn1)
  · obtain ⟨_, href, hng, _, hall⟩ := hc.large h2
    have hent := hw.arena.entails h.confl_ref.toNat href hng
    have hlts := hw.arena.lits_lt h.confl_ref.toNat href hng
    exact unsat_of_entails_nil (entails_of_mem_or_false hent fun q hq => by
      have hql := hlts q hq
      have hqf := hall q hq
      obtain ⟨i, hi, heq⟩ := (hw.vals_false_iff q hql).mp hqf
      have hdiv : (vs.trail[i]?.getD 0#32).toNat / 2 = q / 2 := by
        rw [heq]; exact nat_xor1_div2 _
      have hzl : (vs.level[q / 2]?.getD 0#32).toNat = 0 := by
        have := hw.lvl_le i hi; rw [hl0, hdiv] at this; exact Nat.le_zero.mp this
      exact Or.inr (coreWitnessInv_vals_false_lvl0_entails hw hql hqf hzl))

end LeanQbe.T.Examples.Kissat.Proofs.PropSearch
