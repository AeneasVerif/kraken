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
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.SweepClauseHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.SparseCollectPhases
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic

/-!
# Post-Flush, Reason-Scan, & Keep-Step Helpers (`Proofs.Collect.SparseCollectHelpers`)

Pure witness-preservation, reason-map, move-redundant, and post-sweep exit lemmas extracted
from `kissat_sparse_collect_impl` to keep every module `<= 1,500` lines.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Classical
open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Pre-Sweep & Post-Flush Helpers -/

private theorem ne_of_not_mem_sparse {a : ArrayFieldTag} (b : ArrayFieldTag)
    (ha : a ∉ sparseCollectArrs) (hb : b ∈ sparseCollectArrs := by decide) : a ≠ b :=
  fun h => ha (h ▸ hb)

public theorem coreWitnessInv_zero_upd {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {dst : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0)
    (hcl0 : h0.cur_level = 0#64) (hclL : hL.cur_level = h0.cur_level)
    (hcvL : hL.cur_vars = h0.cur_vars) (hteL : hL.trail_end = h0.trail_end)
    (hincL : hL.inconsistent = h0.inconsistent) (hdst_lt : dst < 2 ^ 64)
    (hvL : vsL.values = vs0.values) (hlvL : vsL.level = vs0.level)
    (htrL : vsL.trail = vs0.trail) (htpL : vsL.trail_pos = vs0.trail_pos)
    (hftL : vsL.frame_trail = vs0.frame_trail)
    (hrsn0 : ∀ idx < h0.trail_end.toNat,
      vsL.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (ha' : ArenaClausesInv F_cur hL.cur_vars.toNat dst vsL.arena)
    (hsrch' : arenaLargeSrchOk (arenaClauseRefs vsL.arena dst) vsL.arena)
    (hwat' : ModeWatchesInv F_cur hL.cur_vars.toNat dst hL.wlen.toNat hL.dense_mode
      vsL.arena vsL.watch_vec vsL.watch_stk) :
    CoreWitnessInv F0 F_cur (hL.set_arena_len (BitVec.ofNat 64 dst)) vsL := by
  have hdst_tn : (BitVec.ofNat 64 dst).toNat = dst := Nat.mod_eq_of_lt hdst_lt
  refine
    { ext_sound := by simpa [FullHdr.set_arena_len, hcvL] using hw0.ext_sound
      inconsistent_sound := by simpa [FullHdr.set_arena_len, hincL] using hw0.inconsistent_sound
      arena := by simpa [FullHdr.set_arena_len, hdst_tn] using ha'
      srch_ok := by simpa [FullHdr.set_arena_len, hdst_tn] using hsrch'
      watches := by simpa [FullHdr.set_arena_len, hdst_tn] using hwat'
      cur_level_le := by simpa [FullHdr.set_arena_len, hclL, hteL] using hw0.cur_level_le
      trail_lits_lt := fun i hi => by
        simpa [FullHdr.set_arena_len, htrL, hcvL] using
          hw0.trail_lits_lt i (by simpa [FullHdr.set_arena_len, hteL] using hi)
      trail_vars_nodup := fun i j hi hj h => by
        rw [htrL] at h
        exact hw0.trail_vars_nodup i j (by simpa [FullHdr.set_arena_len, hteL] using hi)
          (by simpa [FullHdr.set_arena_len, hteL] using hj) h
      vals_domain := fun l hl => by
        simpa [hvL] using hw0.vals_domain l (by simpa [FullHdr.set_arena_len, hcvL] using hl)
      vals_true_iff := fun l hl => by
        simpa [FullHdr.set_arena_len, hvL, hteL, htrL] using
          hw0.vals_true_iff l (by simpa [FullHdr.set_arena_len, hcvL] using hl)
      vals_false_iff := fun l hl => by
        simpa [FullHdr.set_arena_len, hvL, hteL, htrL] using
          hw0.vals_false_iff l (by simpa [FullHdr.set_arena_len, hcvL] using hl)
      lvl_le := fun i hi => by
        simpa [FullHdr.set_arena_len, hlvL, htrL, hclL] using
          hw0.lvl_le i (by simpa [FullHdr.set_arena_len, hteL] using hi)
      dec_earliest := fun i j hi hj hlt hdec => by
        rw [hlvL, htrL] at hlt hdec
        have hj0 : j < h0.trail_end.toNat := by simpa [FullHdr.set_arena_len, hteL] using hj
        have hlv_le := hw0.lvl_le j hj0; rw [hcl0] at hlv_le
        have h0j : (vs0.level[(vs0.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := by
          simpa using hlv_le
        exact hw0.dec_earliest i j (by simpa [FullHdr.set_arena_len, hteL] using hi) hj0 hlt
          ⟨hdec.1, hw0.level0_rsn_none j hj0 h0j⟩
      levels_inhabited := fun L h1 h2 => by
        simpa [FullHdr.set_arena_len, hteL, hlvL, htrL] using
          hw0.levels_inhabited L h1 (by simpa [FullHdr.set_arena_len, hclL] using h2)
      level0_sound := fun i hi h0 => by
        rw [hlvL, htrL] at h0; rw [htrL]
        exact hw0.level0_sound i (by simpa [FullHdr.set_arena_len, hteL] using hi) h0
      trail_pos_inv := fun i hi => by
        simpa [FullHdr.set_arena_len, htpL, htrL] using
          hw0.trail_pos_inv i (by simpa [FullHdr.set_arena_len, hteL] using hi)
      level0_rsn_none := fun idx hidx _ => by
        rw [htrL]; exact hrsn0 idx (by simpa [FullHdr.set_arena_len, hteL] using hidx)
      frame_trail_lt := fun L hL' => by
        simpa [FullHdr.set_arena_len, hftL, hteL] using
          hw0.frame_trail_lt L (by simpa [FullHdr.set_arena_len, hclL] using hL')
      frame_trail_mono := fun L1 L2 h1 h2 => by
        simpa [hftL] using
          hw0.frame_trail_mono L1 L2 h1 (by simpa [FullHdr.set_arena_len, hclL] using h2)
      frame_trail_before_lt := fun L h1 h2 i hi => by
        rw [hftL] at hi; rw [hlvL, htrL]; exact hw0.frame_trail_before_lt L h1
          (by simpa [FullHdr.set_arena_len, hclL] using h2) i hi
      reason_inv := fun idx hidx hne => by
        rw [htrL] at hne
        exact absurd (hrsn0 idx (by simpa [FullHdr.set_arena_len, hteL] using hidx)) hne
      reason_lit_mem := fun idx hidx hne => by
        rw [htrL] at hne
        exact absurd (hrsn0 idx (by simpa [FullHdr.set_arena_len, hteL] using hidx)) hne }

public theorem flush_post_ok {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {st : Nat} {arPre : List (BitVec 32)}
    {wvec' wstk' wsort' : List (BitVec 32)} {wlen' wu' nb' : BitVec 64} {m' : Mem 64}
    (hb : DenseHdrBounds h) (_hlen : ArrLensOk h sparseCollectArrs vs) (hdm0 : h.dense_mode = 0#64)
    (hst_le : st ≤ h.arena_len.toNat)
    (hst_pos : 0 < st → 0 < h.cur_level.toNat ∧ st < h.arena_len.toNat)
    (_harPre : arPre.length = h.arena_cap.toNat)
    (hst_mem : st < h.arena_len.toNat → st ∈ arenaClauseRefs arPre h.arena_len.toNat)
    (hcmpP : CompactPrefixOk F_cur h.cur_vars.toNat st arPre)
    (hrmP : SweepReasonMapInv h.trail_end.toNat h.arena_len.toNat st st
      vs.trail vs.reason arPre vs.reason arPre)
    (hwP : CoreWitnessInv F0 F_cur h (vs.set .arena arPre))
    (hbF : WatchHdrBounds (collectFlushHdr h wlen' wu' nb'))
    (hlenF : ArrLensOk (collectFlushHdr h wlen' wu' nb') sparseCollectArrs
      ((((vs.set .arena arPre).set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'))
    (hlayF : WatchStackLayout h.cur_vars.toNat wlen'.toNat wvec' wstk')
    (hltF : ∀ l < 2 * h.cur_vars.toNat,
      WatchSliceLtOk (BitVec.ofNat 64 st).toNat F_cur h.cur_vars.toNat h.arena_len.toNat
        arPre wstk' l (watchOff wvec' l) (watchSize wvec' l))
    (hwokF : (collectFlushHdr h wlen' wu' nb').dense_mode = 0#64 →
      ∀ l < 2 * h.cur_vars.toNat,
        Arena.arenaWatchLargePairsOk (arenaClauseRefs arPre h.arena_len.toNat) arPre
          h.oom h.cur_vars.toNat l
          (Arena.arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l)))
    (hmF : (Eq ((collectFlushHdr h wlen' wu' nb').At hp) ⋆
      ArrSet (collectFlushHdr h wlen' wu' nb') sparseCollectArrs
        ((((vs.set .arena arPre).set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') ⋆
      R) m') :
    SweepLoopInv hp F0 F_cur h h vs (vs.set .arena arPre) R st
      (BitVec.ofNat 64 st) (BitVec.ofNat 64 st) 0xFFFFFFFF#64 false false false m' := by
  let hF := collectFlushHdr h wlen' wu' nb'
  let vsPre := vs.set .arena arPre
  let vsF := ((vsPre.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hst_lt_264 : st < 2 ^ 64 := by
    have := hb.arena_cap_lt; have := hb.arena_len_le; omega
  have hst_tn : (BitVec.ofNat 64 st).toNat = st := Nat.mod_eq_of_lt hst_lt_264
  have hrel0 : SweepHdrRel h hF vs vsF :=
    { cfg := rfl, cv := rfl, al := rfl, cl := rfl, dm := rfl, inc := rfl, prop := rfl,
      ft := rfl, ll := rfl, te_le := Nat.le_refl _, oom_eq := rfl,
      unw := fun a ha => by
        change vsF a = vs a; dsimp only [vsF, vsPre]
        rw [ArrVals.get_set_ne _ (ne_of_not_mem_sparse .wsort ha) wsort',
          ArrVals.get_set_ne _ (ne_of_not_mem_sparse .watch_stk ha) wstk',
          ArrVals.get_set_ne _ (ne_of_not_mem_sparse .watch_vec ha) wvec',
          ArrVals.get_set_ne _ (ne_of_not_mem_sparse .arena ha) arPre] }
  have hvsF_ar : vsF.arena = arPre := rfl
  have hvsF_wv : vsF.watch_vec = wvec' := rfl
  have hvsF_ws : vsF.watch_stk = wstk' := rfl
  have hvsF_rsn : vsF.reason = vs.reason := rfl
  have hF_cv : hF.cur_vars = h.cur_vars := rfl
  have hF_al : hF.arena_len = h.arena_len := rfl
  have hF_wl : hF.wlen = wlen' := rfl
  have hltF' : ∀ l < 2 * hF.cur_vars.toNat,
      WatchSliceLtOk st F_cur hF.cur_vars.toNat hF.arena_len.toNat vsF.arena vsF.watch_stk l
        (watchOff vsF.watch_vec l) (watchSize vsF.watch_vec l) := fun l hl => by
    rw [hF_cv, hF_al, hvsF_ar, hvsF_wv, hvsF_ws, ← hst_tn]
    exact hltF l (by rwa [← hF_cv])
  have hlayF' : WatchStackLayout hF.cur_vars.toNat hF.wlen.toNat vsF.watch_vec vsF.watch_stk := by
    rwa [hF_cv, hF_wl, hvsF_wv, hvsF_ws]
  have hdmF : hF.dense_mode = 0#64 := by cases h; exact hdm0
  have hwokF' : ∀ l < 2 * h.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsF.arena st) vsF.arena h.oom
        h.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsF.watch_stk (watchOff vsF.watch_vec l)
          (watchSize vsF.watch_vec l)) := by
    rw [hvsF_ar, hvsF_wv, hvsF_ws]
    exact sc_watchLargePairsOk_mono (hwokF hdmF) fun l hl pr hpr =>
      ⟨compactPrefix_refs_lt hcmpP hst_le pr.2.toNat ((hwokF hdmF l hl).2 pr hpr).2.1
        (hst_tn ▸ sc_wlp_lt_of_watchSliceLtOk (hltF l hl) pr hpr),
        fun ho => ⟨rfl, ho, fun _ => ⟨rfl, rfl⟩⟩⟩
  refine ⟨by rw [hst_tn]; exact Nat.le_refl _, by rw [hst_tn]; exact Nat.le_refl _,
    by rw [hst_tn]; exact hst_le,
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ?_,
    hF, vsF, 0, denseHdrBounds_with_wlen hb hbF, hlenF, (by cases h; rfl), hrel0,
    by rw [hst_tn, hvsF_ar]; exact hcmpP, by rw [hvsF_ar]; exact hcmpP,
    hlayF', hltF', hwokF', fun hlt => absurd hlt (by rw [hst_tn]; exact Nat.lt_irrefl _),
    fun i _ _ => rfl, .none 0xFFFFFFFF#64 rfl, fun hcl0 => ?_, fun hpos => ?_, hmF⟩
  · rw [hst_tn]
    by_cases heq : st = h.arena_len.toNat
    · exact Or.inl heq
    · exact Or.inr (hst_mem (by omega))
  · have hst0 : st = 0 := Classical.byContradiction fun hne => by
      have h0 := (hst_pos (Nat.pos_of_ne_zero hne)).1
      rw [hcl0] at h0; exact absurd h0 (by decide)
    refine ⟨hst0, ?_, fun h => absurd h (by decide)⟩
    have hlt0 : ∀ l < 2 * hF.cur_vars.toNat,
        WatchSliceLtOk 0 F_cur hF.cur_vars.toNat hF.arena_len.toNat vsF.arena vsF.watch_stk l
          (watchOff vsF.watch_vec l) (watchSize vsF.watch_vec l) := by
      rw [← hst0]; exact hltF'
    have hwat0 : ModeWatchesInv F_cur hF.cur_vars.toNat 0 hF.wlen.toNat hF.dense_mode
        vsF.arena vsF.watch_vec vsF.watch_stk :=
      modeWatchesInv_of_watchSliceLtOk (keep := 0) (fun h => absurd h (Nat.not_lt_zero _))
        hlt0 hlayF' (fun _ _ hr => absurd hr (Nat.not_lt_zero _))
    exact coreWitnessInv_zero_upd hwP hcl0 rfl rfl rfl rfl (by omega) rfl rfl rfl rfl rfl
      (fun idx hidx => hwP.level0_rsn_none idx hidx (by
        have hlv := hwP.lvl_le idx hidx; rw [hcl0] at hlv; simpa using hlv))
      (by rw [hvsF_ar, hst_tn, hst0]; exact arenaClausesInv_zero)
      (fun _ hr => by rw [hst_tn, hst0] at hr; cases hr)
      (by rw [hst0]; exact hwat0)
  · rw [hst_tn]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    rw [hvsF_ar, hvsF_rsn]; exact hrmP

/-! ## 2. Sweep Loop Transitions & Reason-Map Helpers -/

private theorem arenaSkipShrk_eq_of_ge {ar₁ ar₂ : List (BitVec 32)} {alen lo q fuel : Nat}
    (hlo : lo ≤ q) (heq : ∀ i, lo ≤ i → i < alen → ar₁[i]? = ar₂[i]?) :
    arenaSkipShrk ar₁ alen q fuel = arenaSkipShrk ar₂ alen q fuel := by
  induction fuel generalizing q with
  | zero => rfl
  | succ fuel ih =>
    unfold arenaSkipShrk
    split
    · rename_i hlt; rw [heq q hlo hlt]; split
      · exact ih (by omega)
      · rfl
    · rfl

public theorem sweep_skip_step {hp : BitVec 64} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hPre hL : FullHdr} {vs0 vsPre vsL : ArrVals} {R : Mem 64 → Prop} {start rwL : Nat}
    {src dst first_red nsrc : BitVec 64} {has_iar new_unit : Bool} {mL : Mem 64}
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre) (hpre_al : hPre.arena_len = h0.arena_len)
    (hst_dst : start ≤ dst.toNat) (hdst_src : dst.toNat ≤ src.toNat)
    (hsrc_lt : src.toNat < h0.arena_len.toNat) (hsrc3 : src.toNat + 3 ≤ h0.arena_len.toNat)
    (hhas_iar : has_iar = true → first_red ≠ 0xFFFFFFFF#64)
    (hsrc_mem : src.toNat ∈ arenaClauseRefs vsPre.arena h0.arena_len.toNat)
    (hbL : DenseHdrBounds hL) (hlenL : ArrLensOk hL sparseCollectArrs vsL)
    (hshL : hL = collectSweepClauseHdr h0 hL.unassigned hL.unflushed hL.trail_end hL.wlen
      hL.wusable hL.num_binary hL.oom)
    (hrelL : SweepHdrRel h0 hL vs0 vsL)
    (hcmpD : CompactPrefixOk F_cur h0.cur_vars.toNat dst.toNat vsL.arena)
    (hcmpS : CompactPrefixOk F_cur h0.cur_vars.toNat start vsL.arena)
    (hlayL : WatchStackLayout hL.cur_vars.toNat hL.wlen.toNat vsL.watch_vec vsL.watch_stk)
    (hltL : ∀ l < 2 * hL.cur_vars.toNat,
      WatchSliceLtOk start F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk l
        (watchOff vsL.watch_vec l) (watchSize vsL.watch_vec l))
    (hwokL : ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsL.arena start) vsL.arena h0.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsL.watch_stk (watchOff vsL.watch_vec l)
          (watchSize vsL.watch_vec l)))
    (hst_in : start < dst.toNat → start ∈ arenaClauseRefs vsL.arena dst.toNat)
    (htail : ∀ i, src.toNat ≤ i → i < h0.arena_len.toNat → vsL.arena[i]? = vsPre.arena[i]?)
    (hfr : SweepFirstRedOk F_cur h0.cur_vars.toNat start dst.toNat rwL hPre.trail_end.toNat
      vsPre.trail vsL.reason vsL.arena vsL.values h0.cur_level.toNat first_red)
    (hroot : h0.cur_level = 0#64 → start = 0 ∧
      CoreWitnessInv F0 F_cur (hL.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsL ∧
      (new_unit = true → h0.trail_end.toNat < hL.trail_end.toNat))
    (hpos : 0 < h0.cur_level.toNat → new_unit = false ∧
      vsL.values = vs0.values ∧ vsL.level = vs0.level ∧ vsL.trail = vs0.trail ∧
      vsL.trail_pos = vs0.trail_pos ∧ hL.trail_end = h0.trail_end ∧ hL.unflushed = h0.unflushed ∧
      SweepReasonMapInv hPre.trail_end.toNat hPre.arena_len.toNat src.toNat dst.toNat
        vsPre.trail vsPre.reason vsPre.arena vsL.reason vsL.arena)
    (hmL : (Eq (hL.At hp) ⋆ ArrSet hL sparseCollectArrs vsL ⋆ R) mL)
    (hnsrc_eq : nsrc.toNat = arenaNextOff vsL.arena hL.arena_len.toNat src.toNat)
    (hskip : arenaClauseGarb vsPre.arena src.toNat = true ∨
      arenaClauseSize vsPre.arena src.toNat < 3 ∨
      h0.arena_len.toNat < src.toNat + 3 + arenaClauseSize vsPre.arena src.toNat) :
    SweepLoopInv hp F0 F_cur h0 hPre vs0 vsPre R start nsrc dst first_red has_iar false
      new_unit mL := by
  have hnx_eq : arenaNextOff vsL.arena hL.arena_len.toNat src.toNat =
      arenaNextOff vsPre.arena h0.arena_len.toNat src.toNat := by
    rw [hrelL.al]
    have h0' := htail src.toNat (Nat.le_refl _) hsrc_lt
    have h2' := htail (src.toNat + 2) (by omega) (by omega)
    unfold arenaNextOff
    split
    · rfl
    · simp only [h0', h2']
      split
      · rfl
      · split
        · exact arenaSkipShrk_eq_of_ge (by omega) htail
        · rfl
  have hnb := arenaNextOff_bounds (ar := vsPre.arena) (alen := h0.arena_len.toNat)
    (cref := src.toNat) hsrc3
  have hnsrc_nat : nsrc.toNat = arenaNextOff vsPre.arena h0.arena_len.toNat src.toNat :=
    hnsrc_eq.trans hnx_eq
  refine ⟨hst_dst, by omega, by omega, hhas_iar, fun h => absurd h (by decide), fun _ => ?_,
    hL, vsL, rwL, hbL, hlenL, hshL, hrelL, hcmpD, hcmpS, hlayL, hltL, hwokL, hst_in,
    fun i hi1 hi2 => htail i (by omega) hi2, hfr, hroot, fun hp0 => ?_, hmL⟩
  · have hor := arenaClauseRefs_next_mem hwPre.arena (hpre_al ▸ hsrc_mem)
    rw [hpre_al, ← hnsrc_nat] at hor; exact hor
  · obtain ⟨hnu, hv, hl, ht, htp, hte, hu, hrm⟩ := hpos hp0
    refine ⟨hnu, hv, hl, ht, htp, hte, hu, ?_⟩
    exact SweepReasonMapInv.skip hwPre (hpre_al ▸ hsrc_mem)
      (by rw [hpre_al]; exact hnsrc_nat) (by rw [hpre_al]; exact hskip) hrm

public theorem sweep_rsn_unmarked_pos {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hPre : FullHdr} {vsPre : ArrVals} {rsnsL : List (BitVec 32)} {src dst start : Nat}
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre) (hstart : start ≤ src) (hdst_src : dst ≤ src)
    (hrmk : ∀ idx < hPre.trail_end.toNat,
      let v := (vsPre.trail[idx]?.getD 0#32).toNat / 2
      let rsn := vsPre.reason[v]?.getD 0xFFFFFFFF#32
      0 < (vsPre.level[v]?.getD 0#32).toNat → (rsn &&& 0x80000000#32) = 0#32 →
      start ≤ rsn.toNat → (arenaHdr vsPre.arena rsn.toNat &&& 0x00200000#32) ≠ 0#32)
    (hsrc_lt8 : src < 0x80000000)
    (hrm : SweepReasonMapInv hPre.trail_end.toNat hPre.arena_len.toNat src dst
      vsPre.trail vsPre.reason vsPre.arena rsnsL vsPre.arena)
    (hunm : (arenaHdr vsPre.arena src &&& 0x00200000#32) = 0#32)
    (idx : Nat) (hidx : idx < hPre.trail_end.toNat) :
    rsnsL[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠ BitVec.ofNat 32 src := by
  intro heq
  have h := hrm idx hidx; dsimp only at h
  generalize hr0_def : vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
    r0 at h
  have hsrc_tn : (BitVec.ofNat 32 src).toNat = src := bv32_ofNat_toNat (by omega)
  by_cases hc1 : r0 = 0xFFFFFFFF#32 ∨ (r0 &&& 0x80000000#32) ≠ 0#32
  · rw [ite_eq_left hc1] at h; rw [h] at heq
    rcases hc1 with hff | hhi
    · rw [hff] at heq; have h1 := congrArg BitVec.toNat heq; rw [hsrc_tn] at h1
      have hff_tn : (0xFFFFFFFF#32).toNat = 4294967295 := rfl; omega
    · rw [heq] at hhi
      exact hhi ((bv32_lt_highbit_iff _).mp (by rw [hsrc_tn]; exact hsrc_lt8))
  · rw [ite_eq_right hc1] at h
    by_cases hlt : r0.toNat < src
    · rw [ite_eq_left hlt] at h; rw [heq, hsrc_tn] at h; exact absurd h.1 (by omega)
    · rw [ite_eq_right hlt] at h; rw [h] at heq
      have hne : r0 ≠ 0xFFFFFFFF#32 := fun hf => hc1 (Or.inl hf)
      have hlg : (r0 &&& 0x80000000#32) = 0#32 :=
        Classical.byContradiction fun h0 => hc1 (Or.inr h0)
      have hr0_src : r0.toNat = src := by
        have h1 := congrArg BitVec.toNat heq; rwa [hsrc_tn] at h1
      have hlv : 0 < (vsPre.level[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat :=
        Classical.byContradiction fun h0 => by
          have hz : (vsPre.level[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD
            0#32).toNat = 0 := by omega
          exact hne (hr0_def ▸ hwPre.level0_rsn_none idx hidx hz)
      have hmk := hrmk idx hidx (by simpa [hr0_def] using hlv) (by rwa [hr0_def])
        (by rw [hr0_def, hr0_src]; exact hstart)
      rw [hr0_def, hr0_src] at hmk; exact hmk hunm

public theorem sweep_rsn_not_src_of_miss {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hPre : FullHdr} {vsPre : ArrVals} {rsnsL arH : List (BitVec 32)}
    {valsC : List (BitVec 8)} {src dst st : Nat}
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre)
    (hrm : SweepReasonMapInv hPre.trail_end.toNat hPre.arena_len.toNat src dst
      vsPre.trail vsPre.reason vsPre.arena rsnsL arH)
    (hvC : valsC = vsPre.values)
    (hszH : (arH[dst + 2]?.getD 0#32).toNat = st)
    (harH_bd : dst + 3 + st ≤ arH.length) (hsrc_lt8 : src < 0x80000000)
    (hlits : arenaClauseLits arH dst = arenaClauseLits vsPre.arena src)
    (hmiss : ∀ j < st,
      let lit := arH[dst + 3 + j]?.getD 0#32
      ¬ (lit.toNat / 2 < hPre.cur_vars.toNat ∧
        (0#32).slt ((valsC[lit.toNat]?.getD 0#8).signExtend 32) = true ∧
        rsnsL[lit.toNat / 2]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 src))
    {idx : Nat} (hidx : idx < hPre.trail_end.toNat) :
    vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠
      BitVec.ofNat 32 src := by
  intro hrs0
  have hsrc_tn : (BitVec.ofNat 32 src).toNat = src := bv32_ofNat_toNat (by omega)
  have hne : vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠
      0xFFFFFFFF#32 := by
    rw [hrs0]; intro hf; have h1 := congrArg BitVec.toNat hf; rw [hsrc_tn] at h1
    have hff_tn : (0xFFFFFFFF#32).toNat = 4294967295 := rfl; omega
  have hlg : (vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
      0x80000000#32) = 0#32 := by
    rw [hrs0]; exact (bv32_lt_highbit_iff _).mp (by rw [hsrc_tn]; exact hsrc_lt8)
  have hmem := hwPre.reason_lit_mem idx hidx hne hlg
  rw [hrs0, hsrc_tn, ← hlits] at hmem
  unfold arenaClauseLits at hmem
  rw [show arenaClauseSize arH dst = st from hszH, List.mem_map] at hmem
  rcases hmem with ⟨lit, hlit_in, hlit_eq⟩
  rw [List.mem_take_iff_getElem] at hlit_in
  rcases hlit_in with ⟨j, hj1, hj2⟩
  have hj : j < st := by simp only [List.length_drop] at hj1; omega
  have hget : arH[dst + 3 + j]?.getD 0#32 = lit := by
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    simpa [List.getElem_drop] using hj2
  have hrm_i := hrm idx hidx; dsimp only at hrm_i
  rw [ite_eq_right (fun hc => by rcases hc with h | h; exact hne h; exact h hlg),
    ite_eq_right (by rw [hrs0, hsrc_tn]; exact Nat.lt_irrefl _)] at hrm_i
  have hlt_cv : lit.toNat / 2 < hPre.cur_vars.toNat := by
    rw [hlit_eq]; have := hwPre.trail_lits_lt idx hidx; omega
  have hvt : valsC[lit.toNat]?.getD 0#8 = 1#8 := by
    rw [hvC, hlit_eq]; exact (hwPre.vals_true_iff _ (hwPre.trail_lits_lt idx hidx)).mpr
      ⟨idx, hidx, rfl⟩
  have hslt : (0#32).slt ((valsC[lit.toNat]?.getD 0#8).signExtend 32) = true := by
    rw [hvt]; decide
  have hrs_eq : rsnsL[lit.toNat / 2]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 src := by
    rw [hlit_eq, hrm_i, hrs0]
  have hm := hmiss j hj; dsimp only at hm; rw [hget] at hm
  exact hm ⟨hlt_cv, hslt, hrs_eq⟩

public theorem sweep_rsn_eq_lit_of_hit {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hPre : FullHdr} {vsPre : ArrVals} {rsnsL arH : List (BitVec 32)}
    {valsC : List (BitVec 8)} {src dst : Nat}
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre) (_hdst_le_src : dst ≤ src)
    (hsrc_lt8 : src < 0x80000000)
    (hrm : SweepReasonMapInv hPre.trail_end.toNat hPre.arena_len.toNat src dst
      vsPre.trail vsPre.reason vsPre.arena rsnsL arH)
    (hvC : valsC = vsPre.values) (hr_len : rsnsL.length = hPre.max_vars.toNat)
    (hcv_le : hPre.cur_vars.toNat ≤ hPre.max_vars.toNat)
    {lit : BitVec 32} (hcv : lit.toNat / 2 < hPre.cur_vars.toNat)
    (hlt_vals : lit.toNat < valsC.length)
    (hvg : (0#32).slt ((valsC[lit.toNat]'hlt_vals).signExtend 32) = true)
    (hrsn : (rsnsL[lit.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src)
    {idx : Nat} (hidx : idx < hPre.trail_end.toNat) :
    let v := (vsPre.trail[idx]?.getD 0#32).toNat / 2
    let rsnsR := rsnsL.set (lit.toNat / 2) (BitVec.ofNat 32 dst)
    (vsPre.reason[v]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 src →
      v = lit.toNat / 2 ∧
      rsnsR[v]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 dst) ∧
    (vsPre.reason[v]?.getD 0xFFFFFFFF#32 ≠ BitVec.ofNat 32 src →
      rsnsR[v]?.getD 0xFFFFFFFF#32 = rsnsL[v]?.getD 0xFFFFFFFF#32) := by
  have hsrc_tn : (BitVec.ofNat 32 src).toNat = src := bv32_ofNat_toNat (by omega)
  have hval_1 : valsC[lit.toNat]'hlt_vals = 1#8 := by
    have hdom := hwPre.vals_domain lit.toNat (by omega)
    rw [← hvC, List.getElem?_eq_getElem hlt_vals, Option.getD_some] at hdom
    rcases hdom with h0 | h1 | hff
    · rw [h0] at hvg; simp at hvg
    · exact h1
    · rw [hff] at hvg; simp at hvg
  obtain ⟨k, hk, htrl_k⟩ := (hwPre.vals_true_iff lit.toNat (by omega)).mp (by
    rw [← hvC, List.getElem?_eq_getElem hlt_vals, Option.getD_some, hval_1])
  have hvk : (vsPre.trail[k]?.getD 0#32).toNat / 2 = lit.toNat / 2 := by rw [htrl_k]
  have hrm_k := hrm k hk; dsimp only at hrm_k; rw [hvk] at hrm_k
  have hr0_k : vsPre.reason[lit.toNat / 2]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 src := by
    by_cases hc1 : vsPre.reason[lit.toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
        (vsPre.reason[lit.toNat / 2]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
    · rw [ite_eq_left hc1] at hrm_k
      have h1 := congrArg BitVec.toNat hrm_k; rw [hrsn] at h1
      rcases hc1 with hff | hhi
      · rw [hff] at h1; have hff_tn : (0xFFFFFFFF#32).toNat = 4294967295 := rfl; omega
      · exfalso; apply hhi; exact (bv32_lt_highbit_iff _).mp (by omega)
    · rw [ite_eq_right hc1] at hrm_k
      by_cases hlt_s : (vsPre.reason[lit.toNat / 2]?.getD 0xFFFFFFFF#32).toNat < src
      · rw [ite_eq_left hlt_s] at hrm_k; omega
      · rw [ite_eq_right hlt_s] at hrm_k
        exact BitVec.eq_of_toNat_eq (by rw [← hrm_k, hrsn, hsrc_tn])
  have hk_idx : (vsPre.trail[idx]?.getD 0#32).toNat / 2 = lit.toNat / 2 →
      vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
        BitVec.ofNat 32 src := fun hv => by rw [hv, hr0_k]
  refine ⟨fun hrs => ?_, fun hne => ?_⟩
  · have heq_ik :=
      coreWitnessInv_reason_unique hwPre hidx hk hsrc_lt8 hrs (by rw [hvk]; exact hr0_k)
    subst heq_ik
    refine ⟨hvk, ?_⟩
    rw [hvk, List.getElem?_set_self (by omega), Option.getD_some]
  · by_cases hve : (vsPre.trail[idx]?.getD 0#32).toNat / 2 = lit.toNat / 2
    · exact absurd (hk_idx hve) hne
    · rw [List.getElem?_set_ne (Ne.symm hve)]

public theorem sweep_rsn_ne_dst_of_not_src {hPre : FullHdr} {vsPre : ArrVals}
    {rsnsL arL : List (BitVec 32)} {src dst idx : Nat}
    (hdst_src : dst ≤ src) (hsrc_lt8 : src < 0x80000000)
    (hrm : SweepReasonMapInv hPre.trail_end.toNat hPre.arena_len.toNat src dst
      vsPre.trail vsPre.reason vsPre.arena rsnsL arL)
    (hnot : vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠
      BitVec.ofNat 32 src)
    (hidx : idx < hPre.trail_end.toNat) :
    (rsnsL[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat ≠ dst := by
  intro heq
  have h := hrm idx hidx; dsimp only at h
  generalize hr0_def : vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
    r0 at h
  by_cases hc1 : r0 = 0xFFFFFFFF#32 ∨ (r0 &&& 0x80000000#32) ≠ 0#32
  · rw [ite_eq_left hc1] at h; rw [h] at heq
    rcases hc1 with hff | hhi
    · rw [hff] at heq; have hff_tn : (0xFFFFFFFF#32).toNat = 4294967295 := rfl; omega
    · exact hhi ((bv32_lt_highbit_iff _).mp (by omega))
  · rw [ite_eq_right hc1] at h
    by_cases hlt : r0.toNat < src
    · rw [ite_eq_left hlt] at h; omega
    · rw [ite_eq_right hlt] at h; rw [h] at heq
      apply hnot; rw [hr0_def]; apply BitVec.eq_of_toNat_eq
      rw [bv32_ofNat_toNat (by omega)]; omega

/-! ## 3. Move-Redundant & Non-Root `PH_RSN` Clear Helpers -/

public theorem refInChain_in_refs {F_cur : List (List Nat)} {cv dst : Nat}
    {ar : List (BitVec 32)} (ha : ArenaClausesInv F_cur cv dst ar) :
    ∀ {p}, p ∈ arenaClauseRefs ar dst → ∀ {r}, RefInChain ar p dst r →
      r ∈ arenaClauseRefs ar dst := by
  intro p hp r hr
  revert ha hp
  induction hr with
  | head => exact fun _ hp => hp
  | tail h3 hfl hsz hfit hr' ih =>
    intro ha hp
    rename_i p0 hi0 _
    have hsh : (ar[p0]?.getD 0#32 &&& 0x00800000#32) = 0#32 :=
      (bv32_mask_00880000_props _ hfl).1
    have hnx : arenaNextOff ar hi0 p0 = p0 + 3 + (ar[p0 + 2]?.getD 0#32).toNat := by
      unfold arenaNextOff
      simp [show ¬ (p0 + 3 > hi0) by omega,
        show ¬ (p0 + 3 + (ar[p0 + 2]?.getD 0#32).toNat > hi0) by omega, hsh]
    have hor := arenaClauseRefs_next_mem ha hp
    rw [hnx] at hor
    exact ih ha (hor.resolve_left (by have := refInChain_bounds hr'; omega))

public theorem move_red_end_compact_and_rsn {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hPre hE : FullHdr} {_vs0 vsPre vsE : ArrVals} {arM rsnsM : List (BitVec 32)}
    {first_red dst rwE rwM : Nat}
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre)
    (hcmpE : CompactPrefixOk F_cur h0.cur_vars.toNat dst vsE.arena)
    (hcmpE_fr : CompactPrefixOk F_cur h0.cur_vars.toNat first_red vsE.arena)
    (hcap_lt : h0.arena_cap.toNat < 2 ^ 29)
    (harE_len : vsE.arena.length = h0.arena_cap.toNat) (harM_len : arM.length = h0.arena_cap.toNat)
    (hfr_dst : first_red < dst) (hdst_cap : dst ≤ h0.arena_cap.toNat)
    (hfr_inE : first_red ∈ arenaClauseRefs vsE.arena dst)
    (hmvE : MoveRangeChain vsE.arena first_red dst rwE)
    (hmvM : MoveRangeChain arM first_red dst rwM)
    (hpreM : ∀ i < first_red, arM[i]? = vsE.arena[i]?)
    (hblkM : ∀ r, RefInChain arM first_red dst r →
      (arM[r]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∧
      ∃ src, RefInChain vsE.arena first_red dst src ∧
        (arM[r + 1]? = some 2#32 ∨ arM[r + 1]? = vsE.arena[src + 1]?) ∧
        (arM[r + 2]?.getD 0#32).toNat = (vsE.arena[src + 2]?.getD 0#32).toNat ∧
        ∀ j < (vsE.arena[src + 2]?.getD 0#32).toNat, arM[r + 3 + j]? = vsE.arena[src + 3 + j]?)
    (hrmE : 0 < h0.cur_level.toNat →
      SweepReasonMapInv hPre.trail_end.toNat hPre.arena_len.toNat hPre.arena_len.toNat dst
        vsPre.trail vsPre.reason vsPre.arena vsE.reason vsE.arena)
    (hrs_mk : 0 < h0.cur_level.toNat →
      ReasonMarkRange hPre.trail_end.toNat vsPre.trail vsE.arena vsE.reason vsE.values
        first_red dst)
    (hcv_eq : hE.cur_vars = hPre.cur_vars)
    (hrsnsM : ∀ v < hE.cur_vars.toNat,
      let r0 := vsE.reason[v]?.getD 0xFFFFFFFF#32
      if MoveLiveRsn vsE.arena vsE.values vsE.reason first_red dst v then
        let r' := (rsnsM[v]?.getD 0xFFFFFFFF#32).toNat
        first_red ≤ r' ∧ r' < dst ∧ r' < 0x80000000 ∧ RefInChain arM first_red dst r' ∧
        (arM[r' + 2]?.getD 0#32).toNat = (vsE.arena[r0.toNat + 2]?.getD 0#32).toNat ∧
        ∀ j < (vsE.arena[r0.toNat + 2]?.getD 0#32).toNat,
          arM[r' + 3 + j]? = vsE.arena[r0.toNat + 3 + j]?
      else rsnsM[v]?.getD 0xFFFFFFFF#32 = r0) :
    CompactPrefixOk F_cur h0.cur_vars.toNat dst arM ∧
    first_red ∈ arenaClauseRefs arM dst ∧
    (0 < h0.cur_level.toNat →
      SweepReasonMapInv hPre.trail_end.toNat hPre.arena_len.toNat hPre.arena_len.toNat dst
        vsPre.trail vsPre.reason vsPre.arena rsnsM arM) := by
  have ⟨hcmpM_fr, hcongr_fr⟩ := compactPrefix_of_prefix_agree hcmpE_fr
    (by rw [harE_len]; omega) (by rw [harM_len]; omega) hpreM
  have hmap : ∀ r, RefInChain arM first_red dst r →
      ∃ src ∈ arenaClauseRefs vsE.arena dst, arenaClauseGarb vsE.arena src = false ∧
        (arM[r + 1]? = some 2#32 ∨ arM[r + 1]? = vsE.arena[src + 1]?) ∧
        (arM[r + 2]?.getD 0#32).toNat = (vsE.arena[src + 2]?.getD 0#32).toNat ∧
        ∀ j < (vsE.arena[src + 2]?.getD 0#32).toNat, arM[r + 3 + j]? = vsE.arena[src + 3 + j]? := by
    intro r hr; obtain ⟨_, src, hsrc_ch, hsrch_p1, hsz_e, hlits_e⟩ := hblkM r hr
    have hsrc_mem := refInChain_in_refs hcmpE.arena hfr_inE hsrc_ch
    exact ⟨src, hsrc_mem, (hcmpE.no_shrk_garb src hsrc_mem).2, hsrch_p1, hsz_e, hlits_e⟩
  obtain ⟨hcmpM_dst, hchain_mem⟩ := compactPrefix_extend_move_chain hcmpE hcmpM_fr
    (by rw [harE_len]; exact hdst_cap) (by rw [harM_len]; exact hdst_cap) hmvM hmap
  have hfr_inM : first_red ∈ arenaClauseRefs arM dst :=
    (hchain_mem first_red (match hmvM with
      | .empty => False.elim (by omega)
      | .step h3 hfl hsz hfit _ => .head h3 hfl hsz hfit)).1
  refine ⟨hcmpM_dst, hfr_inM, fun hpos => ?_⟩
  have hrmE' := hrmE hpos; have hmk' := hrs_mk hpos
  have hpart := moveRangeChain_partition_refs hcmpE_fr.arena hmvE
  intro idx hidx; have h := hrmE' idx hidx; dsimp only at h ⊢
  let v := (vsPre.trail[idx]?.getD 0#32).toNat / 2
  have hv_lt : v < hE.cur_vars.toNat := by
    have := hwPre.trail_lits_lt idx hidx; rw [hcv_eq]; omega
  have hspec := hrsnsM v hv_lt
  generalize hrs0_def : vsPre.reason[v]?.getD 0xFFFFFFFF#32 = rs0 at h
  by_cases hc1 : rs0 = 0xFFFFFFFF#32 ∨ (rs0 &&& 0x80000000#32) ≠ 0#32
  · rw [ite_eq_left hc1] at h ⊢
    have hrsE_val : vsE.reason[v]?.getD 0xFFFFFFFF#32 = rs0 := by rw [← h]
    have hlive_f : ¬ MoveLiveRsn vsE.arena vsE.values vsE.reason first_red dst v := by
      intro hlv; have h1 := hlv.1; have h2 := hlv.2.1; rw [hrsE_val] at h1 h2
      rcases hc1 with hff | hhi
      · rw [hff] at h2; have hff_tn : (0xFFFFFFFF#32).toNat = 4294967295 := rfl
        rw [hff_tn] at h2; omega
      · exact hhi ((bv32_lt_highbit_iff _).mp (by omega))
    rw [ite_eq_right hlive_f] at hspec; exact hspec.trans h
  · rw [ite_eq_right hc1] at h ⊢
    by_cases hlt : rs0.toNat < hPre.arena_len.toNat
    · rw [ite_eq_left hlt] at h ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      rcases hpart _ h5 with ⟨hr_lt, hr_in⟩ | ⟨_, hr_ch⟩
      · have hlive_f : ¬ MoveLiveRsn vsE.arena vsE.values vsE.reason first_red dst v := by
          intro hlv
          exact absurd hlv.1 (Nat.not_le_of_lt hr_lt)
        rw [ite_eq_right hlive_f] at hspec; rw [hspec]
        have hr_inM : (vsE.reason[v]?.getD 0xFFFFFFFF#32).toNat ∈
            arenaClauseRefs arM first_red := by
          rw [hcongr_fr.1]; exact hr_in
        have href_m := (arenaClauseRefs_mono_prefix (Nat.le_of_lt hfr_dst) hcmpM_fr.arena _
          hr_inM).1
        have hcon := hcongr_fr.2 _ hr_in
        exact ⟨h1, h2, h3, h4, href_m, (hcon.1.symm ▸ h6), (hcon.2.symm ▸ h7)⟩
      · obtain ⟨hmk_fl, j, hj, hlit_v, hval_1⟩ :=
          hmk' (vsE.reason[v]?.getD 0xFFFFFFFF#32).toNat hr_ch idx hidx rfl
        have hch_bd := refInChain_bounds hr_ch
        have hlive_t : MoveLiveRsn vsE.arena vsE.values vsE.reason first_red dst v :=
          ⟨hch_bd.1, by omega, hr_ch, hmk_fl, j, hj, hlit_v, hval_1⟩
        rw [ite_eq_left hlive_t] at hspec
        obtain ⟨hr'1, hr'2, hr'3, hr'_ch, hsz_e, hlits_e⟩ := hspec
        obtain ⟨href_m, hng_m, _, _, _⟩ := hchain_mem _ hr'_ch
        have hne_ff : rsnsM[v]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := fun hf => by
          have := congrArg BitVec.toNat hf; have hff_tn : (0xFFFFFFFF#32).toNat = 4294967295 := rfl
          rw [hff_tn] at this; omega
        have hlg_m : (rsnsM[v]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) = 0#32 :=
          (bv32_lt_highbit_iff _).mp hr'3
        have hbdE := hcmpE.arena.refs_wf (vsE.reason[v]?.getD 0xFFFFFFFF#32).toNat h5
        have hbdM := hcmpM_dst.arena.refs_wf (rsnsM[v]?.getD 0xFFFFFFFF#32).toNat href_m
        have hlits_eq : arenaClauseLits arM (rsnsM[v]?.getD 0xFFFFFFFF#32).toNat =
            arenaClauseLits vsE.arena (vsE.reason[v]?.getD 0xFFFFFFFF#32).toNat := by
          unfold arenaClauseLits arenaClauseSize
          have hsz_e2 : (arM[(rsnsM[v]?.getD 0xFFFFFFFF#32).toNat + 2]?.getD 0#32).toNat =
              (vsE.arena[(vsE.reason[v]?.getD 0xFFFFFFFF#32).toNat + 2]?.getD 0#32).toNat := hsz_e
          rw [hsz_e2]
          congr 1; apply List.ext_getElem
          · simp only [List.length_take, List.length_drop, harM_len, harE_len]
            unfold arenaClauseSize at hbdE hbdM
            have hrbE : (vsE.reason[v]?.getD 0xFFFFFFFF#32).toNat + 3 +
                (vsE.arena[(vsE.reason[v]?.getD 0xFFFFFFFF#32).toNat + 2]?.getD 0#32).toNat ≤
                dst := by have := hbdE.2.2.1; have := hbdE.2.2.2.1; omega
            have hrbM : (rsnsM[v]?.getD 0xFFFFFFFF#32).toNat + 3 +
                (vsE.arena[(vsE.reason[v]?.getD 0xFFFFFFFF#32).toNat + 2]?.getD 0#32).toNat ≤
                dst := by
              rw [← hsz_e2]; have := hbdM.2.2.1; have := hbdM.2.2.2.1; omega
            rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
          · intro k hk1 _
            have hk : k < (vsE.arena[(vsE.reason[v]?.getD 0xFFFFFFFF#32).toNat + 2]?.getD
                0#32).toNat := by
              simp only [List.length_take, List.length_drop, harM_len] at hk1
              exact Nat.lt_of_lt_of_le hk1 (Nat.min_le_left _ _)
            simp only [List.getElem_take, List.getElem_drop]
            have h1' := hlits_e k hk
            unfold arenaClauseSize at hbdE hbdM
            have hrbE : (vsE.reason[v]?.getD 0xFFFFFFFF#32).toNat + 3 +
                (vsE.arena[(vsE.reason[v]?.getD 0xFFFFFFFF#32).toNat + 2]?.getD 0#32).toNat ≤
                dst := by have := hbdE.2.2.1; have := hbdE.2.2.2.1; omega
            have hrbM : (rsnsM[v]?.getD 0xFFFFFFFF#32).toNat + 3 +
                (arM[(rsnsM[v]?.getD 0xFFFFFFFF#32).toNat + 2]?.getD 0#32).toNat ≤ dst := by
              have := hbdM.2.2.1; have := hbdM.2.2.2.1; omega
            have hl_m : (rsnsM[v]?.getD 0xFFFFFFFF#32).toNat + 3 + k < arM.length := by
              rw [← hsz_e2] at hk; omega
            have hl_e : (vsE.reason[v]?.getD 0xFFFFFFFF#32).toNat + 3 + k < vsE.arena.length := by
              omega
            rw [List.getElem?_eq_getElem hl_m, List.getElem?_eq_getElem hl_e] at h1'
            exact Option.some.inj h1'
        exact ⟨hr'2, hr'3, hne_ff, hlg_m, href_m, hng_m, hlits_eq.trans h7⟩
    · rw [ite_eq_right hlt] at h ⊢
      have hlive_f : ¬ MoveLiveRsn vsE.arena vsE.values vsE.reason first_red dst v := by
        intro hlv; have h1 := hlv.1; have h2 := hlv.2.1; rw [h] at h1 h2
        have hb := hwPre.arena.refs_wf rs0.toNat
          (by have hri := hwPre.reason_inv idx hidx (fun hf => hc1 (Or.inl (hrs0_def ▸ hf)))
              rw [ite_eq_right (fun h0 => hc1 (Or.inr (hrs0_def ▸ h0))), hrs0_def] at hri
              exact hri.1)
        omega
      rw [ite_eq_right hlive_f] at hspec; exact hspec.trans h

public theorem nonroot_clear_rsn_step {F_cur : List (List Nat)} {h0 hPre : FullHdr}
    {vsPre vsE : ArrVals} {arL ar' : List (BitVec 32)} {first_red dst cp rwRem : Nat}
    (hfr_cp : first_red ≤ cp) (hcp_lt : cp < dst) (hdst_cap : dst ≤ h0.arena_cap.toNat)
    (harL_l : arL.length = h0.arena_cap.toNat) (_harE_l : vsE.arena.length = h0.arena_cap.toNat)
    (hpreL : ∀ i < first_red, arL[i]? = vsE.arena[i]?)
    (htailL : ∀ i, cp ≤ i → i < dst → arL[i]? = vsE.arena[i]?)
    (hmvRem : MoveRangeChain vsE.arena cp dst rwRem)
    (hcmpL : CompactPrefixOk F_cur h0.cur_vars.toNat dst arL)
    (hrmL : 0 < h0.cur_level.toNat →
      SweepReasonMapInv hPre.trail_end.toNat hPre.arena_len.toNat hPre.arena_len.toNat dst
        vsPre.trail vsPre.reason vsPre.arena vsE.reason arL)
    (hrefsL : arenaClauseRefs arL dst = arenaClauseRefs vsE.arena dst)
    (hcp_in : cp ∈ arenaClauseRefs arL dst)
    (har' : ar' = arL.set cp (arL[cp]'(by omega) &&& ~~~0x00200000#32)) :
    let sz := (arL[cp + 2]'(by
      have := moveRangeChain_three_le hmvRem hcp_lt; omega)).toNat
    let cp' := cp + 3 + sz
    first_red ≤ cp' ∧ cp' ≤ dst ∧ ar'.length = h0.arena_cap.toNat ∧
    (∀ i < first_red, ar'[i]? = vsE.arena[i]?) ∧
    (∀ i, cp' ≤ i → i < dst → ar'[i]? = vsE.arena[i]?) ∧
    (∃ rwRem', MoveRangeChain vsE.arena cp' dst rwRem') ∧
    CompactPrefixOk F_cur h0.cur_vars.toNat dst ar' ∧
    (0 < h0.cur_level.toNat →
      SweepReasonMapInv hPre.trail_end.toNat hPre.arena_len.toNat hPre.arena_len.toNat dst
        vsPre.trail vsPre.reason vsPre.arena vsE.reason ar') ∧
    arenaClauseRefs ar' dst = arenaClauseRefs vsE.arena dst ∧
    (cp' < dst → cp' ∈ arenaClauseRefs ar' dst) := by
  cases hmvRem with
  | empty => omega
  | @step _ _ _ h3 hfl hsz hfit htl =>
    have hcp_lt_al : cp < arL.length := by omega
    have hsz_eq : (arL[cp + 2]'(by omega)).toNat = (vsE.arena[cp + 2]?.getD 0#32).toNat := by
      have h1 := htailL (cp + 2) (by omega) (by omega)
      have hg : arL[cp + 2]?.getD 0#32 = arL[cp + 2]'(by omega) := by
        rw [List.getElem?_eq_getElem (by omega : cp + 2 < arL.length), Option.getD_some]
      rw [← hg, h1]
    have hfl_l : (arL[cp]?.getD 0#32 &&& 0x00880000#32) = 0#32 := by
      have h1 := htailL cp (Nat.le_refl _) hcp_lt
      rw [h1]; exact hfl
    have hbits := bv32_bit21_clear_pres (arL[cp]'hcp_lt_al)
    have hsh0 : ((arL[cp]'hcp_lt_al &&& ~~~0x00200000#32) &&& 0x00800000#32) = 0#32 := by
      rw [hbits.2.1]; exact (bv32_mask_00880000_props _ (by
        rw [List.getElem?_eq_getElem hcp_lt_al, Option.getD_some] at hfl_l; exact hfl_l)).1
    have hgb0 : ((arL[cp]'hcp_lt_al &&& ~~~0x00200000#32) &&& 0x00080000#32) = 0#32 := by
      rw [hbits.1]; exact (bv32_mask_00880000_props _ (by
        rw [List.getElem?_eq_getElem hcp_lt_al, Option.getD_some] at hfl_l; exact hfl_l)).2
    obtain ⟨hcmp', hrefs', hcl'⟩ :=
      compactPrefix_set_hdr_at_ref hcmpL (by omega) hcp_in hsh0 hgb0
    have hrefs_eq' : arenaClauseRefs ar' dst = arenaClauseRefs vsE.arena dst := by
      rw [har', hrefs', hrefsL]
    have hrm' : 0 < h0.cur_level.toNat →
        SweepReasonMapInv hPre.trail_end.toNat hPre.arena_len.toNat hPre.arena_len.toNat dst
          vsPre.trail vsPre.reason vsPre.arena vsE.reason ar' := fun hp0 =>
      (hrmL hp0).congr_prefix (har'.symm ▸ hrefs') (fun r hr => by
        rw [har']; exact ⟨(hcl' r hr).2.1.trans (hcmpL.no_shrk_garb r hr).2.symm, (hcl' r hr).2.2⟩)
    have hcmp'' : CompactPrefixOk F_cur h0.cur_vars.toNat dst ar' := har'.symm ▸ hcmp'
    refine ⟨by omega, by rw [hsz_eq]; exact hfit, by simp [har', harL_l],
      fun i hi => by rw [har', List.getElem?_set_ne (by omega)]; exact hpreL i hi,
      fun i hi1 hi2 => by
        rw [har', List.getElem?_set_ne (by omega)]; exact htailL i (by omega) hi2,
      ⟨_, by rw [hsz_eq]; exact htl⟩, hcmp'', hrm', hrefs_eq', fun hlt => ?_⟩
    have hcp_in' : cp ∈ arenaClauseRefs ar' dst := by rw [hrefs_eq']; exact hrefsL ▸ hcp_in
    have hor := arenaClauseRefs_next_mem hcmp''.arena hcp_in'
    have hnx_e : arenaNextOff ar' dst cp = cp + 3 + (arL[cp + 2]'(by omega)).toNat := by
      have hsz' : (ar'[cp + 2]?.getD 0#32).toNat = (arL[cp + 2]'(by omega)).toNat := by
        rw [har', List.getElem?_set_ne (by omega), List.getElem?_eq_getElem (by omega),
          Option.getD_some]
      have hsh' : (ar'[cp]?.getD 0#32 &&& 0x00800000#32) = 0#32 := by
        rw [har', List.getElem?_set_self hcp_lt_al, Option.getD_some]; exact hsh0
      unfold arenaNextOff
      simp [show ¬ (cp + 3 > dst) by omega, hsz',
        show ¬ (cp + 3 + (arL[cp + 2]'(by omega)).toNat > dst) by omega, hsh']
    rw [hnx_e] at hor; exact hor.resolve_left (by omega)

/-! ## 4. Sweep Keep Step & Post-Sweep Exits -/

public theorem sweep_keep_step {hp : BitVec 64} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hPre _hL hC : FullHdr} {vs0 vsPre vsL vsC : ArrVals} {R : Mem 64 → Prop}
    {start rwL : Nat} {src dst first_red nsrc first_red' : BitVec 64}
    {has_iar has_iar' new_unit : Bool} {arR rsnsR : List (BitVec 32)} {hdr0 : BitVec 32}
    {st : Nat} {mR : Mem 64}
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre)
    (hpre_al : hPre.arena_len = h0.arena_len)
    (hst_dst : start ≤ dst.toNat) (hdst_src : dst.toNat ≤ src.toNat)
    (hsrc3 : src.toNat + 3 ≤ h0.arena_len.toNat)
    (hsrc_mem : src.toNat ∈ arenaClauseRefs vsPre.arena h0.arena_len.toNat)
    (hnsrc_eq : nsrc.toNat = arenaNextOff vsPre.arena h0.arena_len.toNat src.toNat)
    (hhas_iar_old : has_iar = true → first_red ≠ 0xFFFFFFFF#64)
    (hbC : DenseHdrBounds hC) (hlenC : ArrLensOk hC sparseCollectArrs vsC)
    (hshC : hC = collectSweepClauseHdr h0 hC.unassigned hC.unflushed hC.trail_end hC.wlen
      hC.wusable hC.num_binary hC.oom)
    (hrelC : SweepHdrRel h0 hC vs0 vsC)
    (hlayC : WatchStackLayout hC.cur_vars.toNat hC.wlen.toNat vsC.watch_vec vsC.watch_stk)
    (hltC : ∀ l < 2 * hC.cur_vars.toNat,
      WatchSliceLtOk start F_cur hC.cur_vars.toNat hC.arena_len.toNat vsC.arena vsC.watch_stk l
        (watchOff vsC.watch_vec l) (watchSize vsC.watch_vec l))
    (hwokL : ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsL.arena start) vsL.arena h0.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsL.watch_stk (watchOff vsL.watch_vec l)
          (watchSize vsL.watch_vec l)))
    (hst_inL : start < dst.toNat → start ∈ arenaClauseRefs vsL.arena dst.toNat)
    (hcmpD : CompactPrefixOk F_cur h0.cur_vars.toNat dst.toNat vsL.arena)
    (hcmpS : CompactPrefixOk F_cur h0.cur_vars.toNat start vsL.arena)
    (htailL : ∀ i, src.toNat ≤ i → i < h0.arena_len.toNat → vsL.arena[i]? = vsPre.arena[i]?)
    (hfrL : SweepFirstRedOk F_cur h0.cur_vars.toNat start dst.toNat rwL hPre.trail_end.toNat
      vsPre.trail vsL.reason vsL.arena vsL.values h0.cur_level.toNat first_red)
    (hrootC : h0.cur_level = 0#64 → start = 0 ∧
      CoreWitnessInv F0 F_cur (hC.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsC ∧
      BinOnlyWatchesInv F_cur hC.cur_vars.toNat hC.wlen.toNat vsC.watch_vec vsC.watch_stk ∧
      (new_unit = true → h0.trail_end.toNat < hC.trail_end.toNat))
    (hposL : 0 < h0.cur_level.toNat → new_unit = false ∧
      vsC.values = vs0.values ∧ vsC.level = vs0.level ∧ vsC.trail = vs0.trail ∧
      vsC.trail_pos = vs0.trail_pos ∧ hC.trail_end = h0.trail_end ∧ hC.unflushed = h0.unflushed ∧
      vsPre.values = vs0.values ∧
      SweepReasonMapInv hPre.trail_end.toNat hPre.arena_len.toNat src.toNat dst.toNat
        vsPre.trail vsPre.reason vsPre.arena vsC.reason vsL.arena)
    (hC_rsn : 0 < h0.cur_level.toNat → vsC.reason = vsL.reason)
    (hC_ws : 0 < h0.cur_level.toNat → vsC.watch_vec = vsL.watch_vec ∧ vsC.watch_stk = vsL.watch_stk)
    (hL_vals : 0 < h0.cur_level.toNat → vsL.values = vs0.values)
    (hnew3 : 3 ≤ st) (hfit : dst.toNat + 3 + st ≤ h0.arena_cap.toNat)
    (hdst_nxt_src : dst.toNat + 3 + st ≤ nsrc.toNat)
    (harL_len : vsL.arena.length = h0.arena_cap.toNat)
    (harC_len : vsC.arena.length = h0.arena_cap.toNat)
    (harR_len : arR.length = h0.arena_cap.toNat) (hrsR_len : rsnsR.length = h0.max_vars.toNat)
    (hpreR : ∀ i < dst.toNat, arR[i]? = vsC.arena[i]?)
    (hpreC : ∀ i < dst.toNat, vsC.arena[i]? = vsL.arena[i]?)
    (hbodyR : ∀ j, dst.toNat + 3 + st ≤ j → arR[j]? = vsC.arena[j]?)
    (htailC : ∀ j, nsrc.toNat ≤ j → j < h0.arena_len.toNat → vsC.arena[j]? = vsL.arena[j]?)
    (hcmpR : CompactPrefixOk F_cur h0.cur_vars.toNat (dst.toNat + 3 + st) arR)
    (hdst_inR : dst.toNat ∈ arenaClauseRefs arR (dst.toNat + 3 + st))
    (hrefs_app : arenaClauseRefs arR (dst.toNat + 3 + st) =
      arenaClauseRefs vsL.arena dst.toNat ++ [dst.toNat] ∧
      (∀ r ∈ arenaClauseRefs vsL.arena dst.toNat,
        arenaClauseGarb arR r = arenaClauseGarb vsL.arena r ∧
        arenaClauseLits arR r = arenaClauseLits vsL.arena r) ∧
      arenaClauseGarb arR dst.toNat = false ∧
      (0 < h0.cur_level.toNat →
        arenaClauseLits arR dst.toNat = arenaClauseLits vsPre.arena src.toNat))
    (hflR : (arR[dst.toNat]?.getD 0#32 &&& 0x00880000#32) = 0#32)
    (hredR : (arR[dst.toNat]?.getD 0#32 &&& 0x00400000#32) = (hdr0 &&& 0x00400000#32))
    (hszR : (arR[dst.toNat + 2]?.getD 0#32).toNat = st)
    (hfr_upd : first_red' = if (hdr0 &&& 0x00400000#32) ≠ 0#32 then
      (if first_red = 0xFFFFFFFF#64 then dst else first_red) else first_red)
    (hiar_upd : has_iar' = if (hdr0 &&& 0x00400000#32) ≠ 0#32 then has_iar else
      (if first_red ≠ 0xFFFFFFFF#64 then true else has_iar))
    (hrsns_lt_dst : 0 < h0.cur_level.toNat → ∀ idx < hPre.trail_end.toNat,
      vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠
        BitVec.ofNat 32 src.toNat →
      rsnsR[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
        vsC.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32)
    (hrsns_src : 0 < h0.cur_level.toNat → ∀ idx < hPre.trail_end.toNat,
      vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
        BitVec.ofNat 32 src.toNat →
      rsnsR[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
        BitVec.ofNat 32 dst.toNat)
    (hrsns_r0 : h0.cur_level = 0#64 → rsnsR = vsC.reason)
    (hmkR : 0 < h0.cur_level.toNat →
      (first_red ≠ 0xFFFFFFFF#64 ∨ (hdr0 &&& 0x00400000#32) ≠ 0#32) →
      ∀ idx < hPre.trail_end.toNat,
        (rsnsR[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat = dst.toNat →
        (arR[dst.toNat]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 ∧
        ∃ j < (arR[dst.toNat + 2]?.getD 0#32).toNat,
          let lit := (arR[dst.toNat + 3 + j]?.getD 0#32).toNat
          lit / 2 = (vsPre.trail[idx]?.getD 0#32).toNat / 2 ∧ vsC.values[lit]?.getD 0#8 = 1#8)
    (hmR : (Eq (hC.At hp) ⋆ ArrSet hC sparseCollectArrs ((vsC.set .arena arR).set .reason rsnsR) ⋆
      R) mR) :
    let dst' := BitVec.ofNat 64 (dst.toNat + 3 + st)
    SweepLoopInv hp F0 F_cur h0 hPre vs0 vsPre R start nsrc dst' first_red' has_iar' false
      new_unit mR := by
  let vsR := (vsC.set .arena arR).set .reason rsnsR
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hdst'_lt_264 : dst.toNat + 3 + st < 2 ^ 64 := by have := hbC.arena_cap_lt; omega
  have hdst'_tn : (BitVec.ofNat 64 (dst.toNat + 3 + st)).toNat = dst.toNat + 3 + st :=
    Nat.mod_eq_of_lt hdst'_lt_264
  have hnb := arenaNextOff_bounds (ar := vsPre.arena) (alen := h0.arena_len.toNat)
    (cref := src.toNat) hsrc3
  have hrelC_ac : hC.arena_cap = h0.arena_cap := congrArg FullHdrCfg.arena_cap hrelC.cfg
  have hrelC_mv : hC.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hrelC.cfg
  have hal_le0 : h0.arena_len.toNat ≤ h0.arena_cap.toNat := by
    rw [← hrelC.al, ← hrelC_ac]; exact hbC.arena_len_le
  have hcap_lt0 : h0.arena_cap.toNat < 2 ^ 29 := by rw [← hrelC_ac]; exact hbC.arena_cap_lt
  have hlenR : ArrLensOk hC sparseCollectArrs vsR :=
    arrLensOk_sparse_set_rsns
      (arrLensOk_sparse_set_arena hlenC (by rw [hrelC_ac]; exact harR_len))
      (by rw [hrelC_mv]; exact hrsR_len)
  have hrelR : SweepHdrRel h0 hC vs0 vsR :=
    { hrelC with
      ft := by change vsR.frame_trail = vs0.frame_trail; exact hrelC.ft
      ll := by change vsR.last_learned = vs0.last_learned; exact hrelC.ll
      unw := fun a ha => by
        dsimp only [vsR]
        cases a <;> first | exact hrelC.unw _ ha | exact absurd (by decide) ha }
  have hcmpS_C : CompactPrefixOk F_cur h0.cur_vars.toNat start vsC.arena :=
    (compactPrefix_of_prefix_agree hcmpS (by rw [harL_len]; omega)
      (by rw [harC_len]; omega) (fun i hi => hpreC i (by omega))).1
  have ⟨hcmpS_R, hcongrS_R⟩ := compactPrefix_of_prefix_agree hcmpS
    (by rw [harL_len]; omega) (by rw [harR_len]; omega)
    (fun i hi => (hpreR i (by omega)).trans (hpreC i (by omega)))
  have hltR : ∀ l < 2 * hC.cur_vars.toNat,
      WatchSliceLtOk start F_cur hC.cur_vars.toNat hC.arena_len.toNat vsR.arena vsR.watch_stk l
        (watchOff vsR.watch_vec l) (watchSize vsR.watch_vec l) := fun l hl => by
    have hst_alC : start ≤ hC.arena_len.toNat := by rw [hrelC.al]; omega
    exact watchSliceLtOk_relocate (fun r hr hlt => by
      have h1 := compactPrefix_refs_lt hcmpS_C hst_alC r hr hlt
      have h2 : r ∈ arenaClauseRefs arR start := by
        rw [hcongrS_R.1, ← (compactPrefix_of_prefix_agree hcmpS
          (by rw [harL_len]; omega) (by rw [harC_len]; omega)
          (fun i hi => hpreC i (by omega))).2.1]; exact h1
      exact (arenaClauseRefs_mono_prefix hst_alC hcmpS_R.arena r h2).1)
      (fun _ _ => rfl) (hltC l hl)
  have hwokR : ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsR.arena start) vsR.arena h0.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsR.watch_stk (watchOff vsR.watch_vec l)
          (watchSize vsR.watch_vec l)) := by
    by_cases hcl0 : h0.cur_level = 0#64
    · obtain ⟨hs0, _⟩ := hrootC hcl0
      have hlt0 : ∀ l < 2 * h0.cur_vars.toNat,
          WatchSliceLtOk 0 F_cur h0.cur_vars.toNat hC.arena_len.toNat vsR.arena vsR.watch_stk l
            (watchOff vsR.watch_vec l) (watchSize vsR.watch_vec l) := fun l hl => by
        rw [← hrelC.cv, ← hs0]; exact hltR l (by rw [hrelC.cv]; exact hl)
      exact sc_watchLargePairsOk_nil_of_lt0 hlt0
    · have hp0 : 0 < h0.cur_level.toNat :=
        Nat.pos_of_ne_zero fun hz => hcl0 (BitVec.eq_of_toNat_eq hz)
      obtain ⟨hwv_eq, hws_eq⟩ := hC_ws hp0
      have hvsR_ar : vsR.arena = arR := rfl
      have hvsR_wv : vsR.watch_vec = vsL.watch_vec := hwv_eq
      have hvsR_ws : vsR.watch_stk = vsL.watch_stk := hws_eq
      rw [hvsR_ar, hvsR_wv, hvsR_ws]
      exact sc_watchLargePairsOk_of_prefix hcmpS (Nat.le_refl _)
        (by rw [harL_len]; omega) (by rw [harR_len]; omega)
        (fun i hi => (hpreR i (by omega)).trans (hpreC i (by omega))) hwokL
  have hst_inR : start < dst.toNat + 3 + st →
      start ∈ arenaClauseRefs arR (dst.toNat + 3 + st) := fun _ => by
    by_cases hsd : start = dst.toNat
    · rw [hsd]; exact hdst_inR
    · have h1 := hst_inL (by omega)
      rw [hrefs_app.1, List.mem_append]; exact Or.inl h1
  have htailR : ∀ i, nsrc.toNat ≤ i → i < h0.arena_len.toNat → vsR.arena[i]? = vsPre.arena[i]? :=
    fun i hi1 hi2 => by
      change arR[i]? = vsPre.arena[i]?
      rw [hbodyR i (by omega), htailC i hi1 hi2, htailL i (by omega) hi2]
  have ⟨hcmpD_R, _⟩ := compactPrefix_of_prefix_agree hcmpD
    (by rw [harL_len]; omega) (by rw [harR_len]; omega)
    (fun i hi => (hpreR i hi).trans (hpreC i hi))
  have hmv_dst : ∀ {fr0 rw0 : Nat}, MoveRangeChain vsL.arena fr0 dst.toNat rw0 →
      MoveRangeChain arR fr0 (dst.toNat + 3 + st)
        (rw0 + if (hdr0 &&& 0x00400000#32) ≠ 0#32 then 3 + st else 0) := by
    intro fr0 rw0 hmv
    have hcon := moveRangeChain_congr hmv fun i hi1 hi2 =>
      (hpreR i hi2).trans (hpreC i hi2)
    have hst_R := moveRangeChain_snoc (p' := dst.toNat + 3 + st) hcon (by omega) hflR
      (by rw [hszR]; exact hnew3) (by rw [hszR])
    simpa only [hszR, hredR] using hst_R
  let rwR := if (hdr0 &&& 0x00400000#32) ≠ 0#32 then
    (if first_red = 0xFFFFFFFF#64 then 3 + st else rwL + (3 + st)) else rwL
  have hv_rc : vsR.values = vsC.values := rfl
  have hvsR_ar : vsR.arena = arR := rfl
  have hrm_old_case : ∀ (fr0 rw0 : Nat) (hmv0 : MoveRangeChain vsL.arena fr0 dst.toNat rw0)
      (hrm0 : 0 < h0.cur_level.toNat → ReasonMarkRange hPre.trail_end.toNat vsPre.trail
        vsL.arena vsL.reason vsL.values fr0 dst.toNat)
      (hp0 : 0 < h0.cur_level.toNat) (r : Nat) (hr : RefInChain arR fr0 (dst.toNat + 3 + st) r)
      (idx : Nat) (hidx : idx < hPre.trail_end.toNat)
      (heq : (rsnsR[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat = r),
      r < dst.toNat → (arR[r]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 ∧
      ∃ j < (arR[r + 2]?.getD 0#32).toNat,
        let lit := (arR[r + 3 + j]?.getD 0#32).toNat
        lit / 2 = (vsPre.trail[idx]?.getD 0#32).toNat / 2 ∧ vsR.values[lit]?.getD 0#8 = 1#8 := by
    intro fr0 rw0 hmv0 hrm0 hp0 r hr idx hidx heq hr_lt
    rcases refInChain_split (moveRangeChain_congr hmv0 fun i hi1 hi2 =>
        (hpreR i hi2).trans (hpreC i hi2)) hr with hr1 | hr2
    · have hr1_L := refInChain_congr hr1 fun i hi1 hi2 => ((hpreR i hi2).trans (hpreC i hi2)).symm
      have hfit_r := (refInChain_bounds hr1_L).2
      have hnot_src : vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD
          0xFFFFFFFF#32 ≠ BitVec.ofNat 32 src.toNat := by
        intro hs; have h1 := hrsns_src hp0 idx hidx hs
        rw [h1, bv32_ofNat_toNat (by omega)] at heq; omega
      have hrs_c := hrsns_lt_dst hp0 idx hidx hnot_src
      have heq_L : (vsL.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD
          0xFFFFFFFF#32).toNat = r := by
        rw [← hC_rsn hp0, ← hrs_c, heq]
      obtain ⟨hmk_hdr, j, hj, hlit_v, hval_1⟩ := hrm0 hp0 r hr1_L idx hidx heq_L
      have hpre_rl : ∀ i < dst.toNat, arR[i]? = vsL.arena[i]? := fun i hi =>
        (hpreR i hi).trans (hpreC i hi)
      refine ⟨by rwa [hpre_rl r (by omega)], j, by rwa [hpre_rl (r + 2) (by omega)], ?_⟩
      rw [hpre_rl (r + 3 + j) (by omega)]
      refine ⟨hlit_v, ?_⟩
      rw [hv_rc, (hposL hp0).2.1, ← hL_vals hp0]; exact hval_1
    · exfalso; cases hr2 with | head => omega | tail _ _ _ _ hr' =>
        have := refInChain_bounds hr'; rw [hszR] at *; omega
  have hfrR : SweepFirstRedOk F_cur h0.cur_vars.toNat start (dst.toNat + 3 + st) rwR
      hPre.trail_end.toNat vsPre.trail vsR.reason vsR.arena vsR.values h0.cur_level.toNat
      first_red' := by
    by_cases hred : (hdr0 &&& 0x00400000#32) ≠ 0#32
    · have hrwR_eq : rwR = if first_red = 0xFFFFFFFF#64 then 3 + st else rwL + (3 + st) :=
        ite_eq_left hred
      rw [hrwR_eq, hfr_upd, ite_eq_left hred]
      by_cases hnil : first_red = 0xFFFFFFFF#64
      · rw [ite_eq_left hnil, ite_eq_left hnil]
        refine .some dst ⟨hst_dst, by omega, hcmpD_R, by omega, ?_, ?_,
          fun hp0 r hr idx hidx heq => ?_⟩
        · have hm0 := hmv_dst (fr0 := dst.toNat) (rw0 := 0) .empty
          rwa [ite_eq_left hred, Nat.zero_add] at hm0
        · change dst.toNat ∈ arenaClauseRefs arR (dst.toNat + 3 + st)
          rw [hrefs_app.1, List.mem_append, List.mem_singleton]; exact Or.inr rfl
        · have hr_eq : r = dst.toNat := by
            cases hr with
            | head => rfl
            | tail _ _ _ _ hr' =>
              exfalso; have hbd := refInChain_bounds hr'; rw [hvsR_ar, hszR] at hbd; omega
          rw [hr_eq] at heq
          obtain ⟨h1, j, hj, hl, hv⟩ := hmkR hp0 (Or.inr hred) idx hidx heq
          rw [hvsR_ar, hr_eq]
          exact ⟨h1, j, hj, hl, by rwa [hv_rc]⟩
      · rw [ite_eq_right hnil, ite_eq_right hnil]
        cases hfrL with
        | none heq => exact absurd heq hnil
        | some hfr =>
          have ⟨hcmp_fr, _⟩ := compactPrefix_of_prefix_agree hfr.2.2.1
            (by rw [harL_len]; omega) (by rw [harR_len]; omega)
            (fun i hi => (hpreR i (by omega)).trans (hpreC i (by omega)))
          have hm0 := hmv_dst hfr.2.2.2.2.1
          rw [ite_eq_left hred] at hm0
          have hfr_in' : first_red.toNat ∈ arenaClauseRefs arR (dst.toNat + 3 + st) := by
            rw [hrefs_app.1, List.mem_append]; exact Or.inl hfr.2.2.2.2.2.1
          refine .some first_red ⟨hfr.1, by omega, hcmp_fr, by omega, hm0, hfr_in',
            fun hp0 r hr idx hidx heq => ?_⟩
          by_cases hr_lt : r < dst.toNat
          · exact hrm_old_case first_red.toNat rwL hfr.2.2.2.2.1 hfr.2.2.2.2.2.2 hp0 r hr idx hidx
              heq hr_lt
          · have hr_eq : r = dst.toNat := by
              rcases refInChain_split (moveRangeChain_congr hfr.2.2.2.2.1 fun i hi1 hi2 =>
                  (hpreR i hi2).trans (hpreC i hi2)) hr with hr1 | hr2
              · exfalso; have := refInChain_bounds hr1; omega
              · cases hr2 with | head => rfl | tail _ _ _ _ hr' =>
                  exfalso; have hbd := refInChain_bounds hr'; rw [hszR] at hbd; omega
            rw [hr_eq] at heq
            obtain ⟨h1, j, hj, hl, hv⟩ := hmkR hp0 (Or.inr hred) idx hidx heq
            rw [hvsR_ar, hr_eq]
            exact ⟨h1, j, hj, hl, by rwa [hv_rc]⟩
    · have hrwR_eq : rwR = rwL := ite_eq_right hred
      rw [hrwR_eq, hfr_upd, ite_eq_right hred]
      cases hfrL with
      | none heq => exact .none _ heq
      | some hfr =>
        have hnil : first_red ≠ 0xFFFFFFFF#64 := fun he => by
          have he1 := congrArg BitVec.toNat he; have hfr2 := hfr.2.1
          have hff : (0xFFFFFFFF#64).toNat = 4294967295 := rfl; rw [hff] at he1; omega
        have ⟨hcmp_fr, _⟩ := compactPrefix_of_prefix_agree hfr.2.2.1
          (by rw [harL_len]; omega) (by rw [harR_len]; omega)
          (fun i hi => (hpreR i (by omega)).trans (hpreC i (by omega)))
        have hm0 := hmv_dst hfr.2.2.2.2.1
        rw [ite_eq_right hred, Nat.add_zero] at hm0
        have hfr_in' : first_red.toNat ∈ arenaClauseRefs arR (dst.toNat + 3 + st) := by
          rw [hrefs_app.1, List.mem_append]; exact Or.inl hfr.2.2.2.2.2.1
        refine .some first_red ⟨hfr.1, by omega, hcmp_fr, hfr.2.2.2.1, hm0, hfr_in',
          fun hp0 r hr idx hidx heq => ?_⟩
        by_cases hr_lt : r < dst.toNat
        · exact hrm_old_case first_red.toNat rwL hfr.2.2.2.2.1 hfr.2.2.2.2.2.2 hp0 r hr idx hidx
            heq hr_lt
        · have hr_eq : r = dst.toNat := by
            rcases refInChain_split (moveRangeChain_congr hfr.2.2.2.2.1 fun i hi1 hi2 =>
                (hpreR i hi2).trans (hpreC i hi2)) hr with hr1 | hr2
            · exfalso; have := refInChain_bounds hr1; omega
            · cases hr2 with | head => rfl | tail _ _ _ _ hr' =>
                exfalso; have hbd := refInChain_bounds hr'; rw [hszR] at hbd; omega
          rw [hr_eq] at heq
          obtain ⟨h1, j, hj, hl, hv⟩ := hmkR hp0 (Or.inl hnil) idx hidx heq
          rw [hvsR_ar, hr_eq]
          exact ⟨h1, j, hj, hl, by rwa [hv_rc]⟩
  refine ⟨by rw [hdst'_tn]; omega, by rw [hdst'_tn]; exact hdst_nxt_src,
    by rw [hnsrc_eq]; exact hnb.2, fun h => ?_, fun h => absurd h (by decide), fun _ => ?_,
    hC, vsR, rwR, hbC, hlenR, hshC, hrelR, by rw [hdst'_tn]; exact hcmpR, hcmpS_R, hlayC, hltR,
    hwokR, by rw [hdst'_tn]; exact hst_inR, htailR, by rw [hdst'_tn]; exact hfrR,
    fun hcl0 => ?_, fun hp0 => ?_, hmR⟩
  · by_cases hred : (hdr0 &&& 0x00400000#32) ≠ 0#32
    · rw [hfr_upd, ite_eq_left hred]
      by_cases hnil : first_red = 0xFFFFFFFF#64
      · rw [ite_eq_left hnil]; intro heq; have := congrArg BitVec.toNat heq
        have hff : (0xFFFFFFFF#64).toNat = 4294967295 := rfl; rw [hff] at this; omega
      · rw [ite_eq_right hnil]; exact hnil
    · rw [hiar_upd, ite_eq_right hred] at h
      by_cases hnil : first_red = 0xFFFFFFFF#64
      · simp [hnil] at h; exact absurd hnil (hhas_iar_old h)
      · rw [hfr_upd, ite_eq_right hred]; exact hnil
  · have hor := arenaClauseRefs_next_mem hwPre.arena (hpre_al ▸ hsrc_mem)
    rw [hpre_al, ← hnsrc_eq] at hor; exact hor
  · obtain ⟨hs0, hwC0, hbinC0, hnu0⟩ := hrootC hcl0
    refine ⟨hs0, ?_, hnu0⟩
    rw [hdst'_tn]
    have haR : ArenaClausesInv F_cur hC.cur_vars.toNat (dst.toNat + 3 + st) vsR.arena := by
      rw [hrelC.cv]; exact hcmpR.arena
    have hwatR : ModeWatchesInv F_cur hC.cur_vars.toNat (dst.toNat + 3 + st) hC.wlen.toNat
        hC.dense_mode vsR.arena vsR.watch_vec vsR.watch_stk :=
      binOnlyWatchesInv_to_mode (dm := hC.dense_mode) (ar := vsR.arena)
        (al := dst.toNat + 3 + st) hbinC0
    exact coreWitnessInv_zero_upd hwC0 (by change hC.cur_level = 0#64; rw [hrelC.cl, hcl0]) rfl
      rfl rfl rfl hdst'_lt_264 rfl rfl rfl rfl rfl (fun idx hidx => by
        have hrs := hrsns_r0 hcl0
        change (vsR.reason[(vsC.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32) = _
        rw [show vsR.reason = rsnsR from rfl, hrs]
        exact hwC0.level0_rsn_none idx hidx (by
          have hlv := hwC0.lvl_le idx hidx
          change _ ≤ hC.cur_level.toNat at hlv; rw [hrelC.cl, hcl0] at hlv; simpa using hlv))
      haR hcmpR.srch_ok hwatR
  · obtain ⟨hnu, hv, hl, ht, htp, hte, hu, _, hrmL⟩ := hposL hp0
    refine ⟨hnu, by change vsR.values = vs0.values; rw [hv_rc]; exact hv,
      by change vsR.level = vs0.level; exact hl,
      by change vsR.trail = vs0.trail; exact ht,
      by change vsR.trail_pos = vs0.trail_pos; exact htp, hte, hu, ?_⟩
    rw [hdst'_tn]
    exact SweepReasonMapInv.keep_step hwPre (hpre_al ▸ hsrc_mem)
      (by rw [hpre_al]; exact hnsrc_eq) hdst_src (by omega)
      hrmL ⟨hrefs_app.1, hrefs_app.2.1, hrefs_app.2.2.1, hrefs_app.2.2.2 hp0⟩
      (fun idx hidx hne => hrsns_lt_dst hp0 idx hidx hne)
      (fun idx hidx heq => hrsns_src hp0 idx hidx heq)

private theorem sparseCollectHdr_eqs (h : FullHdr)
    (unass' unfl' te' alen' wlen' wu' fred' ni' nr' nb' oom' : BitVec 64) :
    let h' := sparseCollectHdr h unass' unfl' te' alen' wlen' wu' fred' ni' nr' nb' oom'
    h'.cur_vars = h.cur_vars ∧ h'.arena_len = alen' ∧ h'.trail_end = te' ∧
    h'.cur_level = h.cur_level ∧ h'.dense_mode = h.dense_mode ∧
    h'.inconsistent = h.inconsistent ∧ h'.wlen = wlen' :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem coreWitnessInv_sparse_upd {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hM h' : FullHdr} {vsBase vs' : ArrVals} {dst : BitVec 64}
    (hwEnd : CoreWitnessInv F0 F_cur (hM.set_arena_len dst) vsBase)
    (hcv : h'.cur_vars = hM.cur_vars) (hal : h'.arena_len = dst) (hte : h'.trail_end = hM.trail_end)
    (hcl : h'.cur_level = hM.cur_level) (hinc : h'.inconsistent = hM.inconsistent)
    (hv : vs'.values = vsBase.values) (hlv : vs'.level = vsBase.level)
    (htr : vs'.trail = vsBase.trail) (htp : vs'.trail_pos = vsBase.trail_pos)
    (hft : vs'.frame_trail = vsBase.frame_trail)
    (ha' : ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena)
    (hsrch' : arenaLargeSrchOk (arenaClauseRefs vs'.arena dst.toNat) vs'.arena)
    (hwat' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
      vs'.arena vs'.watch_vec vs'.watch_stk)
    (hrs' : vs'.reason = vsBase.reason)
    (hrinv : ∀ idx < hM.trail_end.toNat,
      let p := (vsBase.trail[idx]?.getD 0#32).toNat
      let rsn := vsBase.reason[p / 2]?.getD 0xFFFFFFFF#32
      rsn ≠ 0xFFFFFFFF#32 →
      if (rsn &&& 0x80000000#32) ≠ 0#32 then
        let ot := (rsn &&& 0x7FFFFFFF#32).toNat
        ot < 2 * hM.cur_vars.toNat ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [p, ot]) ∧
        ∃ k < idx, (vsBase.trail[k]?.getD 0#32).toNat = ot ^^^ 1 ∧
          (vsBase.level[ot / 2]?.getD 0#32).toNat ≤ (vsBase.level[p / 2]?.getD 0#32).toNat
      else
        rsn.toNat ∈ arenaClauseRefs vs'.arena dst.toNat ∧
        arenaClauseGarb vs'.arena rsn.toNat = false ∧
        ∀ q ∈ arenaClauseLits vs'.arena rsn.toNat,
          q = p ∨ ∃ k < idx, (vsBase.trail[k]?.getD 0#32).toNat = q ^^^ 1 ∧
            (vsBase.level[q / 2]?.getD 0#32).toNat ≤ (vsBase.level[p / 2]?.getD 0#32).toNat)
    (hrmem : ∀ idx < hM.trail_end.toNat,
      let p := (vsBase.trail[idx]?.getD 0#32).toNat
      let rsn := vsBase.reason[p / 2]?.getD 0xFFFFFFFF#32
      rsn ≠ 0xFFFFFFFF#32 → (rsn &&& 0x80000000#32) = 0#32 →
      p ∈ arenaClauseLits vs'.arena rsn.toNat) : CoreWitnessInv F0 F_cur h' vs' :=
  { ext_sound := by
      change ExtUnsatSound F0 h'.cur_vars.toNat F_cur; rw [hcv]; exact hwEnd.ext_sound
    inconsistent_sound := fun hi => hwEnd.inconsistent_sound (by
      change h'.inconsistent ≠ 0#64 at hi; rw [hinc] at hi; exact hi)
    arena := ha'
    srch_ok := by
      change arenaLargeSrchOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena
      rw [hal]; exact hsrch'
    watches := hwat'
    cur_level_le := by
      change h'.cur_level.toNat ≤ h'.trail_end.toNat; rw [hcl, hte]; exact hwEnd.cur_level_le
    trail_lits_lt := fun i hi => by
      change (vs'.trail[i]?.getD 0#32).toNat < 2 * h'.cur_vars.toNat; rw [htr, hcv]
      exact hwEnd.trail_lits_lt i (by change i < h'.trail_end.toNat at hi; rwa [hte] at hi)
    trail_vars_nodup := fun i j hi hj => by
      change (vs'.trail[i]?.getD 0#32).toNat / 2 = (vs'.trail[j]?.getD 0#32).toNat / 2 → i = j
      rw [htr]; exact hwEnd.trail_vars_nodup i j
        (by change i < h'.trail_end.toNat at hi; rwa [hte] at hi)
        (by change j < h'.trail_end.toNat at hj; rwa [hte] at hj)
    vals_domain := fun l hl => by
      change vs'.values[l]?.getD 0#8 = _ ∨ _ ∨ _; rw [hv]
      exact hwEnd.vals_domain l (by change l < 2 * h'.cur_vars.toNat at hl; rwa [hcv] at hl)
    vals_true_iff := fun l hl => by
      change vs'.values[l]?.getD 0#8 = 1#8 ↔
        ∃ i < h'.trail_end.toNat, (vs'.trail[i]?.getD 0#32).toNat = l
      rw [hv, hte, htr]
      exact hwEnd.vals_true_iff l (by change l < 2 * h'.cur_vars.toNat at hl; rwa [hcv] at hl)
    vals_false_iff := fun l hl => by
      change vs'.values[l]?.getD 0#8 = 0xFF#8 ↔ ∃ i < h'.trail_end.toNat, _
      rw [hv, hte, htr]
      exact hwEnd.vals_false_iff l (by change l < 2 * h'.cur_vars.toNat at hl; rwa [hcv] at hl)
    lvl_le := fun i hi => by
      change _ ≤ h'.cur_level.toNat; rw [hlv, htr, hcl]
      exact hwEnd.lvl_le i (by change i < h'.trail_end.toNat at hi; rwa [hte] at hi)
    dec_earliest := fun i j hi hj hlv_eq hdec => by
      have hi' : i < hM.trail_end.toNat := by change i < h'.trail_end.toNat at hi; rwa [hte] at hi
      have hj' : j < hM.trail_end.toNat := by change j < h'.trail_end.toNat at hj; rwa [hte] at hj
      rw [hlv, htr] at hlv_eq; rw [hlv, htr, hrs'] at hdec
      exact hwEnd.dec_earliest i j hi' hj' hlv_eq hdec
    levels_inhabited := fun L h1 h2 => by
      change ∃ i < h'.trail_end.toNat, _; rw [hte, hlv, htr]
      exact hwEnd.levels_inhabited L h1 (by change L ≤ h'.cur_level.toNat at h2; rwa [hcl] at h2)
    level0_sound := fun i hi => by
      change _ → _; rw [hlv, htr]
      exact hwEnd.level0_sound i (by change i < h'.trail_end.toNat at hi; rwa [hte] at hi)
    trail_pos_inv := fun i hi => by
      change _ = i; rw [htp, htr]
      exact hwEnd.trail_pos_inv i (by change i < h'.trail_end.toNat at hi; rwa [hte] at hi)
    level0_rsn_none := fun i hi => by
      change _ → _; rw [hlv, htr, hrs']
      exact hwEnd.level0_rsn_none i (by change i < h'.trail_end.toNat at hi; rwa [hte] at hi)
    frame_trail_lt := fun L hL => by
      change _ ≤ h'.trail_end.toNat; rw [hft, hte]
      exact hwEnd.frame_trail_lt L (by change L ≤ h'.cur_level.toNat at hL; rwa [hcl] at hL)
    frame_trail_mono := fun L1 L2 h1 h2 => by
      change _ ≤ _; rw [hft]; exact hwEnd.frame_trail_mono L1 L2 h1
        (by change L2 ≤ h'.cur_level.toNat at h2; rwa [hcl] at h2)
    frame_trail_before_lt := fun L h1 h2 => by
      change ∀ i < _, _; rw [hft, hlv, htr]; exact hwEnd.frame_trail_before_lt L h1
        (by change L ≤ h'.cur_level.toNat at h2; rwa [hcl] at h2)
    reason_inv := fun idx hidx hne => by
      have hidx' : idx < hM.trail_end.toNat := by
        change idx < h'.trail_end.toNat at hidx; rwa [hte] at hidx
      have hne' : vsBase.reason[(vsBase.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠
          0xFFFFFFFF#32 := by change _ ≠ _ at hne; rwa [htr, hrs'] at hne
      have hri := hrinv idx hidx' hne'
      change if (vs'.reason[(vs'.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
          0x80000000#32) ≠ 0#32 then _ else _
      rw [htr, hrs', hcv, hlv, hal]; exact hri
    reason_lit_mem := fun idx hidx hne hlg => by
      have hidx' : idx < hM.trail_end.toNat := by
        change idx < h'.trail_end.toNat at hidx; rwa [hte] at hidx
      rw [htr, hrs'] at hne hlg; have hm := hrmem idx hidx' hne hlg
      change _ ∈ arenaClauseLits vs'.arena _; rw [htr, hrs']; exact hm }

public theorem post_unsat_oom_exit {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hM : FullHdr} {vs0 vsM : ArrVals} {llL : List (BitVec 32)}
    {dst fred' ni nr r : BitVec 64}
    (hb0 : DenseHdrBounds h0) (hbM : DenseHdrBounds hM) (hlenM : ArrLensOk hM sparseCollectArrs vsM)
    (hrelM : SweepHdrRel h0 (hM.set_oom h0.oom) vs0 vsM)
    (hdst_cap : dst.toNat ≤ h0.arena_cap.toNat) (hll_len : llL.length = 16)
    (hll_all : ∀ j < 16, llL[j]? = some 0xFFFFFFFF#32)
    (hwEnd : CoreWitnessInv F0 F_cur (hM.set_arena_len dst) vsM)
    (hwokM : ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsM.arena dst.toNat) vsM.arena hM.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsM.watch_stk (watchOff vsM.watch_vec l)
          (watchSize vsM.watch_vec l)))
    (hndM : ArenaVarsNodup dst.toNat vsM.arena)
    (hposM : 0 < h0.cur_level.toNat → vsM.values = vs0.values ∧ vsM.level = vs0.level ∧
      vsM.trail = vs0.trail ∧ vsM.trail_pos = vs0.trail_pos ∧ hM.trail_end = h0.trail_end ∧
      hM.unflushed = h0.unflushed)
    (hr_cases : r = 2#64 ∨ r = 3#64)
    (hr2 : r = 2#64 → h0.cur_level = 0#64 ∧ F0.Unsat) (hr3 : r = 3#64 → hM.oom ≠ 0#64) :
    let h' := sparseCollectHdr h0 hM.unassigned hM.unflushed hM.trail_end dst hM.wlen hM.wusable
      fred' ni nr hM.num_binary hM.oom
    let vs' := vsM.set .last_learned llL
    DenseHdrBounds h' ∧ ArrLensOk h' sparseCollectArrs vs' ∧
    (∀ a, a ∉ sparseCollectArrs → vs' a = vs0 a) ∧
    (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 3#64) ∧
    LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned ∧
    CoreWitnessInv F0 F_cur h' vs' ∧ DenseWatchLargeOk h' vs' ∧
    ArenaVarsNodup h'.arena_len.toNat vs'.arena ∧
    h0.trail_end.toNat ≤ hM.trail_end.toNat ∧
    (r = 0#64 ∨ r = 1#64 → hM.oom = 0#64) ∧
    (0 < h0.cur_level.toNat → r ≠ 1#64 ∧ r ≠ 2#64 ∧ vs'.values = vs0.values ∧
      vs'.level = vs0.level ∧ vs'.trail = vs0.trail ∧ vs'.trail_pos = vs0.trail_pos ∧
      hM.trail_end = h0.trail_end ∧ hM.unflushed = h0.unflushed) ∧
    (r = 1#64 → h0.cur_level = 0#64 ∧ h0.trail_end.toNat < hM.trail_end.toNat) ∧
    (r = 2#64 → h0.cur_level = 0#64 ∧ F0.Unsat) ∧ (r = 3#64 → hM.oom ≠ 0#64) := by
  let h' := sparseCollectHdr h0 hM.unassigned hM.unflushed hM.trail_end dst hM.wlen hM.wusable
    fred' ni nr hM.num_binary hM.oom
  let vs' := vsM.set .last_learned llL
  obtain ⟨h'_cv, h'_al, h'_te, h'_cl, h'_dm, h'_inc, h'_wl⟩ :=
    sparseCollectHdr_eqs h0 hM.unassigned hM.unflushed hM.trail_end dst hM.wlen hM.wusable
      fred' ni nr hM.num_binary hM.oom
  have hcfgM : (hM.set_oom h0.oom).CfgEq hM := rfl
  have hwc_eq : hM.wcap = h0.wcap := congrArg FullHdrCfg.wcap hrelM.cfg
  have hb' := sparseCollectHdr_bounds (h := h0) (unass' := hM.unassigned)
    (unfl' := hM.unflushed) (te' := hM.trail_end) (alen' := dst) (wlen' := hM.wlen)
    (wu' := hM.wusable) (fred' := fred') (ni' := ni) (nr' := nr) (nb' := hM.num_binary)
    (oom' := hM.oom) hb0 hdst_cap
    (hwc_eq ▸ hbM.wlen_le) (hrelM.cv ▸ hbM.trail_end_le) (hrelM.prop ▸ hbM.propagated_le)
  have hcfg0 : h'.CfgEq h0 := rfl
  have hlen' : ArrLensOk h' sparseCollectArrs vs' :=
    col_arrLensOk_congr_hdr hcfg0.symm
      (arrLensOk_sparse_set_ll (col_arrLensOk_congr_hdr hrelM.cfg.symm
        (col_arrLensOk_congr_hdr hcfgM.symm hlenM)) hll_len)
  have hll_wf : LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned := by
    rw [h'_al, show vs'.arena = vsM.arena from rfl, show vs'.last_learned = llL from rfl]
    exact lastLearnedWf_of_all_sentinel hll_all
  have hvs'_ar : vs'.arena = vsM.arena := rfl
  have hvs'_rsn : vs'.reason = vsM.reason := rfl
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    coreWitnessInv_sparse_upd hwEnd (h'_cv.trans hrelM.cv.symm) h'_al h'_te
      (h'_cl.trans hrelM.cl.symm) (h'_inc.trans hrelM.inc.symm) rfl rfl rfl rfl rfl
      (by change ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena
          rw [h'_cv, h'_al, ← hrelM.cv, hvs'_ar]; exact hwEnd.arena)
      (by have hs := hwEnd.srch_ok
          have halM : (hM.set_arena_len dst).arena_len = dst := by cases hM; rfl
          rw [hvs'_ar]; rwa [halM] at hs)
      (by change ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
            h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk
          rw [h'_cv, h'_al, h'_wl, h'_dm, ← hrelM.cv, ← hrelM.dm]; exact hwEnd.watches)
      rfl
      (fun idx hidx hne => by rw [hvs'_ar]; exact hwEnd.reason_inv idx hidx hne)
      (fun idx hidx hne hlg => by rw [hvs'_ar]; exact hwEnd.reason_lit_mem idx hidx hne hlg)
  have hdwl' : DenseWatchLargeOk h' vs' := fun _ => by
    change ∀ l < 2 * h'.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena h'.oom
        h'.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l)
          (watchSize vs'.watch_vec l))
    rw [h'_cv, h'_al, show h'.oom = hM.oom from rfl, hvs'_ar,
      show vs'.watch_stk = vsM.watch_stk from rfl, show vs'.watch_vec = vsM.watch_vec from rfl]
    exact hwokM
  refine ⟨hb', hlen', fun a ha => ?_, by rcases hr_cases with rfl | rfl <;> decide,
    hll_wf, hw', hdwl', by rw [h'_al, hvs'_ar]; exact hndM, hrelM.te_le,
    fun h => by rcases hr_cases with rfl | rfl <;> simp at h,
    fun hp0 => ?_, fun h => by rcases hr_cases with rfl | rfl <;> simp at h, hr2, hr3⟩
  · change vs' a = vs0 a; dsimp only [vs']
    exact (ArrVals.get_set_ne vsM (ne_of_not_mem_sparse .last_learned ha) llL).trans
      (hrelM.unw _ ha)
  · obtain ⟨hv, hl, ht, htp, hte, hu⟩ := hposM hp0
    have hr2_ne : r ≠ 2#64 := fun he => by
      have he0 := (hr2 he).1; rw [he0] at hp0; exact absurd hp0 (by decide)
    exact ⟨fun h => by rcases hr_cases with rfl | rfl <;> simp at h,
      hr2_ne, hv, hl, ht, htp, hte, hu⟩

private theorem arrVals_rewatch_get (vsM : ArrVals) (llL arW wvecW wstkW wsortW : List (BitVec 32))
    (a : ArrayFieldTag) (h1 : a ≠ .wsort := by decide) (h2 : a ≠ .watch_stk := by decide)
    (h3 : a ≠ .watch_vec := by decide) (h4 : a ≠ .arena := by decide) :
    (((((vsM.set .last_learned llL).set .arena arW).set .watch_vec wvecW).set
      .watch_stk wstkW).set .wsort wsortW) a = (vsM.set .last_learned llL) a := by
  rw [ArrVals.get_set_ne _ h1 wsortW, ArrVals.get_set_ne _ h2 wstkW,
    ArrVals.get_set_ne _ h3 wvecW, ArrVals.get_set_ne _ h4 arW]

public theorem post_rewatch_exit {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hM : FullHdr} {vs0 vsM : ArrVals} {arW wvecW wstkW wsortW llL : List (BitVec 32)}
    {dst fred' ni nr wlenW wuW oomW : BitVec 64} {ok new_unit : Bool}
    (hb0 : DenseHdrBounds h0) (hbM : DenseHdrBounds hM)
    (_hlenM : ArrLensOk hM sparseCollectArrs vsM) (hrelM : SweepHdrRel h0 hM vs0 vsM)
    (hdm0 : h0.dense_mode = 0#64) (hdst_cap : dst.toNat ≤ h0.arena_cap.toNat)
    (_hll_len : llL.length = 16) (hll_all : ∀ j < 16, llL[j]? = some 0xFFFFFFFF#32)
    (hwEnd : CoreWitnessInv F0 F_cur (hM.set_arena_len dst) (vsM.set .last_learned llL))
    (hndM : ArenaVarsNodup dst.toNat vsM.arena)
    (hunitM : new_unit = true → h0.cur_level = 0#64 ∧ h0.trail_end.toNat < hM.trail_end.toNat)
    (hposM : 0 < h0.cur_level.toNat → new_unit = false ∧ vsM.values = vs0.values ∧
      vsM.level = vs0.level ∧ vsM.trail = vs0.trail ∧ vsM.trail_pos = vs0.trail_pos ∧
      hM.trail_end = h0.trail_end ∧ hM.unflushed = h0.unflushed) (_hoomM : hM.oom = 0#64)
    (hbW : WatchArenaBounds (collectRewatchHdr (((((hM.set_arena_len dst).set_arena_garbage
      0#64).set_first_reducible fred').set_num_irred ni).set_num_redundant nr) wlenW wuW oomW))
    (hlenW : ArrLensOk (collectRewatchHdr (((((hM.set_arena_len dst).set_arena_garbage
      0#64).set_first_reducible fred').set_num_irred ni).set_num_redundant nr) wlenW wuW oomW)
      sparseCollectArrs
      (((((vsM.set .last_learned llL).set .arena arW).set .watch_vec wvecW).set
        .watch_stk wstkW).set .wsort wsortW))
    (haW : ArenaClausesInv F_cur hM.cur_vars.toNat dst.toNat arW)
    (hwatW : WatchesInv F_cur hM.cur_vars.toNat dst.toNat wlenW.toNat arW wvecW wstkW)
    (hpermW : ArenaPermEq dst.toNat vsM.arena arW)
    (hsrchW : arenaLargeSrchOk (arenaClauseRefs arW dst.toNat) arW)
    (hwokW : ∀ l < 2 * hM.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs arW dst.toNat) arW oomW hM.cur_vars.toNat l
        (Arena.arenaWatchLargePairs wstkW (watchOff wvecW l) (watchSize wvecW l)))
    (hok_f : ok = false → oomW = 1#64) (hok_t : ok = true → oomW = 0#64) :
    let r := if ok then (if new_unit then 1#64 else 0#64) else 3#64
    let h' := sparseCollectHdr h0 hM.unassigned hM.unflushed hM.trail_end dst wlenW wuW fred'
      ni nr hM.num_binary oomW
    let vs' := ((((vsM.set .last_learned llL).set .arena arW).set .watch_vec wvecW).set
      .watch_stk wstkW).set .wsort wsortW
    DenseHdrBounds h' ∧ ArrLensOk h' sparseCollectArrs vs' ∧
    (∀ a, a ∉ sparseCollectArrs → vs' a = vs0 a) ∧
    (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 3#64) ∧
    LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned ∧
    CoreWitnessInv F0 F_cur h' vs' ∧ DenseWatchLargeOk h' vs' ∧
    ArenaVarsNodup h'.arena_len.toNat vs'.arena ∧
    h0.trail_end.toNat ≤ hM.trail_end.toNat ∧ (r = 0#64 ∨ r = 1#64 → oomW = 0#64) ∧
    (0 < h0.cur_level.toNat → r ≠ 1#64 ∧ r ≠ 2#64 ∧ vs'.values = vs0.values ∧
      vs'.level = vs0.level ∧ vs'.trail = vs0.trail ∧ vs'.trail_pos = vs0.trail_pos ∧
      hM.trail_end = h0.trail_end ∧ hM.unflushed = h0.unflushed) ∧
    (r = 1#64 → h0.cur_level = 0#64 ∧ h0.trail_end.toNat < hM.trail_end.toNat) ∧
    (r = 2#64 → h0.cur_level = 0#64 ∧ F0.Unsat) ∧ (r = 3#64 → oomW ≠ 0#64) := by
  let h' := sparseCollectHdr h0 hM.unassigned hM.unflushed hM.trail_end dst wlenW wuW fred'
    ni nr hM.num_binary oomW
  let vs' := ((((vsM.set .last_learned llL).set .arena arW).set .watch_vec wvecW).set
    .watch_stk wstkW).set .wsort wsortW
  obtain ⟨h'_cv, h'_al, h'_te, h'_cl, h'_dm, h'_inc, h'_wl⟩ :=
    sparseCollectHdr_eqs h0 hM.unassigned hM.unflushed hM.trail_end dst wlenW wuW fred'
      ni nr hM.num_binary oomW
  have hwc_eq : hM.wcap = h0.wcap := congrArg FullHdrCfg.wcap hrelM.cfg
  have hb' := sparseCollectHdr_bounds (h := h0) (unass' := hM.unassigned)
    (unfl' := hM.unflushed) (te' := hM.trail_end) (alen' := dst) (wlen' := wlenW) (wu' := wuW)
    (fred' := fred') (ni' := ni) (nr' := nr) (nb' := hM.num_binary) (oom' := oomW)
    hb0 hdst_cap
    (hwc_eq ▸ hbW.hdr.wlen_le) (hrelM.cv ▸ hbM.trail_end_le) (hrelM.prop ▸ hbM.propagated_le)
  have hcfg0 : h'.CfgEq h0 := rfl
  have hcfgW : (collectRewatchHdr (((((hM.set_arena_len dst).set_arena_garbage
      0#64).set_first_reducible fred').set_num_irred ni).set_num_redundant nr)
      wlenW wuW oomW).CfgEq hM := rfl
  have hlen' : ArrLensOk h' sparseCollectArrs vs' :=
    col_arrLensOk_congr_hdr hcfg0.symm
      (col_arrLensOk_congr_hdr hrelM.cfg.symm (col_arrLensOk_congr_hdr hcfgW.symm hlenW))
  have hll_wf : LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned := by
    rw [h'_al, show vs'.last_learned = llL from rfl]
    exact lastLearnedWf_of_all_sentinel hll_all
  have hvs'_ar : vs'.arena = arW := rfl
  have hvs'_wv : vs'.watch_vec = wvecW := rfl
  have hvs'_ws : vs'.watch_stk = wstkW := rfl
  have hwat_m : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    have hdm : h'.dense_mode = 0#64 := h'_dm.trans hdm0
    unfold ModeWatchesInv; rw [ite_eq_left hdm, h'_cv, h'_al, h'_wl, ← hrelM.cv, hvs'_ar,
      hvs'_wv, hvs'_ws]
    exact hwatW
  have hvs'_vals : vs'.values = (vsM.set .last_learned llL).values :=
    arrVals_rewatch_get vsM llL arW wvecW wstkW wsortW .values
  have hvs'_lvl : vs'.level = (vsM.set .last_learned llL).level :=
    arrVals_rewatch_get vsM llL arW wvecW wstkW wsortW .level
  have hvs'_tr : vs'.trail = (vsM.set .last_learned llL).trail :=
    arrVals_rewatch_get vsM llL arW wvecW wstkW wsortW .trail
  have hvs'_tp : vs'.trail_pos = (vsM.set .last_learned llL).trail_pos :=
    arrVals_rewatch_get vsM llL arW wvecW wstkW wsortW .trail_pos
  have hvs'_ft : vs'.frame_trail = (vsM.set .last_learned llL).frame_trail :=
    arrVals_rewatch_get vsM llL arW wvecW wstkW wsortW .frame_trail
  have hvs'_rsn : vs'.reason = (vsM.set .last_learned llL).reason :=
    arrVals_rewatch_get vsM llL arW wvecW wstkW wsortW .reason
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    coreWitnessInv_sparse_upd hwEnd (h'_cv.trans hrelM.cv.symm) h'_al h'_te
      (h'_cl.trans hrelM.cl.symm) (h'_inc.trans hrelM.inc.symm)
      hvs'_vals hvs'_lvl hvs'_tr hvs'_tp hvs'_ft
      (by change ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena
          rw [h'_cv, h'_al, ← hrelM.cv, hvs'_ar]; exact haW)
      (by rw [hvs'_ar]; exact hsrchW)
      hwat_m hvs'_rsn
      (fun idx hidx hne => by
        have hri := hwEnd.reason_inv idx hidx hne
        by_cases hlg :
            ((vsM.set .last_learned llL).reason[((vsM.set .last_learned llL).trail[idx]?.getD
              0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) = 0#32
        · rw [ite_eq_right (not_not.mpr hlg)] at hri ⊢
          rcases hri with ⟨href, hng, hmem⟩
          have hbase_ar : (vsM.set .last_learned llL).arena = vsM.arena := rfl
          rw [hbase_ar] at href hng hmem
          have href' : _ ∈ arenaClauseRefs arW dst.toNat := hpermW.1 ▸ href
          obtain ⟨_, hgb, hp⟩ := hpermW.2 _ href; rw [hvs'_ar]
          exact ⟨href', by rw [hgb]; exact hng, fun l hl => hmem l (hp.mem_iff.mp hl)⟩
        · rw [ite_eq_left hlg] at hri ⊢; exact hri)
      (fun idx hidx hne hlg => by
        have hm0 := hwEnd.reason_lit_mem idx hidx hne hlg; have hri := hwEnd.reason_inv idx hidx hne
        rw [ite_eq_right (not_not.mpr hlg)] at hri
        have hbase_ar : (vsM.set .last_learned llL).arena = vsM.arena := rfl
        rw [hbase_ar] at hm0 hri; obtain ⟨_, _, hp⟩ := hpermW.2 _ hri.1; rw [hvs'_ar]
        exact hp.mem_iff.mpr hm0)
  have hbase_v := ArrVals.get_set_ne vsM (a := .last_learned) (b := .values) (by decide) llL
  have hbase_l := ArrVals.get_set_ne vsM (a := .last_learned) (b := .level) (by decide) llL
  have hbase_t := ArrVals.get_set_ne vsM (a := .last_learned) (b := .trail) (by decide) llL
  have hbase_tp := ArrVals.get_set_ne vsM (a := .last_learned) (b := .trail_pos) (by decide) llL
  have hdwl' : DenseWatchLargeOk h' vs' := fun _ => by
    change ∀ l < 2 * h'.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena h'.oom
        h'.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l)
          (watchSize vs'.watch_vec l))
    rw [h'_cv, h'_al, show h'.oom = oomW from rfl, ← hrelM.cv, hvs'_ar, hvs'_ws, hvs'_wv]
    exact hwokW
  refine ⟨hb', hlen', fun a ha => ?_,
    by cases ok <;> cases new_unit <;> decide, hll_wf, hw', hdwl',
    by rw [h'_al, hvs'_ar]; exact arenaVarsNodup_of_perm_hdr hpermW hndM, hrelM.te_le, fun hr => by
      cases hok : ok
      · rw [hok] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
        rcases hr with h | h <;> exact absurd h (by decide)
      · exact hok_t hok,
    fun hp0 => by
      obtain ⟨hnu, hv, hl, ht, htp, hte, hu⟩ := hposM hp0
      have hv' : vs'.values = vs0.values := (hvs'_vals.trans hbase_v).trans hv
      have hl' : vs'.level = vs0.level := (hvs'_lvl.trans hbase_l).trans hl
      have ht' : vs'.trail = vs0.trail := (hvs'_tr.trans hbase_t).trans ht
      have htp' : vs'.trail_pos = vs0.trail_pos := (hvs'_tp.trans hbase_tp).trans htp
      refine ⟨?_, ?_, hv', hl', ht', htp', hte, hu⟩
      · cases ok <;> simp only [hnu, Bool.false_eq_true, ↓reduceIte] <;> decide
      · cases ok <;> cases new_unit <;> decide,
    fun hr1 => by
      cases hok : ok <;> cases hnu : new_unit <;>
        simp only [hok, hnu, Bool.false_eq_true, ↓reduceIte] at hr1
      · exact absurd hr1 (by decide)
      · exact absurd hr1 (by decide)
      · exact absurd hr1 (by decide)
      · exact hunitM hnu,
    fun hr2 => by
      cases hok : ok <;> cases hnu : new_unit <;>
        simp only [hok, hnu, Bool.false_eq_true, ↓reduceIte] at hr2 <;>
          exact absurd hr2 (by decide),
    fun hr3 => by
      cases hok : ok
      · rw [hok_f hok]; decide
      · cases hnu : new_unit <;>
          simp only [hok, hnu, Bool.false_eq_true, ↓reduceIte] at hr3 <;>
            exact absurd hr3 (by decide)⟩
  · change vs' a = vs0 a; dsimp only [vs']
    rw [ArrVals.get_set_ne _ (ne_of_not_mem_sparse .wsort ha) wsortW,
      ArrVals.get_set_ne _ (ne_of_not_mem_sparse .watch_stk ha) wstkW,
      ArrVals.get_set_ne _ (ne_of_not_mem_sparse .watch_vec ha) wvecW,
      ArrVals.get_set_ne _ (ne_of_not_mem_sparse .arena ha) arW,
      ArrVals.get_set_ne _ (ne_of_not_mem_sparse .last_learned ha) llL]
    exact hrelM.unw _ ha

public theorem moveRedRsnUnique_of_core {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hM : FullHdr} {vsM : ArrVals} {dst : BitVec 64} {fr dstN : Nat}
    (hw : CoreWitnessInv F0 F_cur (hM.set_arena_len dst) vsM) (hdst_lt : dstN < 0x80000000) :
    MoveRedRsnUnique vsM.arena vsM.values vsM.reason hM.cur_vars.toNat fr dstN := by
  intro r _ hr v1 v2 hv1 hv2 ha1 ha2 hr1 hr2
  have htr1 : ∃ l1, (l1 = 2 * v1 ∨ l1 = 2 * v1 + 1) ∧ vsM.values[l1]?.getD 0#8 = 1#8 := by
    rcases ha1 with h0 | h1
    · exact ⟨2 * v1, Or.inl rfl, h0⟩
    · exact ⟨2 * v1 + 1, Or.inr rfl, h1⟩
  have htr2 : ∃ l2, (l2 = 2 * v2 ∨ l2 = 2 * v2 + 1) ∧ vsM.values[l2]?.getD 0#8 = 1#8 := by
    rcases ha2 with h0 | h1
    · exact ⟨2 * v2, Or.inl rfl, h0⟩
    · exact ⟨2 * v2 + 1, Or.inr rfl, h1⟩
  rcases htr1 with ⟨l1, hl1, hv1_t⟩; rcases htr2 with ⟨l2, hl2, hv2_t⟩
  have hl1_lt : l1 < 2 * (hM.set_arena_len dst).cur_vars.toNat := by
    change l1 < 2 * hM.cur_vars.toNat; rcases hl1 with rfl | rfl <;> omega
  have hl2_lt : l2 < 2 * (hM.set_arena_len dst).cur_vars.toNat := by
    change l2 < 2 * hM.cur_vars.toNat; rcases hl2 with rfl | rfl <;> omega
  obtain ⟨i1, hi1, hti1⟩ := (hw.vals_true_iff l1 hl1_lt).mp hv1_t
  obtain ⟨i2, hi2, hti2⟩ := (hw.vals_true_iff l2 hl2_lt).mp hv2_t
  have hvi1 : (vsM.trail[i1]?.getD 0#32).toNat / 2 = v1 := by
    rw [hti1]; rcases hl1 with rfl | rfl <;> omega
  have hvi2 : (vsM.trail[i2]?.getD 0#32).toNat / 2 = v2 := by
    rw [hti2]; rcases hl2 with rfl | rfl <;> omega
  have hb_r : BitVec.ofNat 32 r = vsM.reason[v1]?.getD 0xFFFFFFFF#32 :=
    BitVec.eq_of_toNat_eq (by rw [bv32_ofNat_toNat (by omega), hr1])
  have hb_r2 : BitVec.ofNat 32 r = vsM.reason[v2]?.getD 0xFFFFFFFF#32 :=
    BitVec.eq_of_toNat_eq (by rw [bv32_ofNat_toNat (by omega), hr2])
  have heq := coreWitnessInv_reason_unique hw hi1 hi2 (src := r) (by omega)
    (by rw [hvi1, ← hb_r]) (by rw [hvi2, ← hb_r2])
  rw [← hvi1, ← hvi2, heq]

public theorem sweep_rsn_unmarked_pos' {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hPre : FullHdr} {vsPre : ArrVals} {rsnsL arL : List (BitVec 32)} {src dst start : Nat}
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre) (hstart : start ≤ src) (_hdst_src : dst ≤ src)
    (hrmk : ∀ idx < hPre.trail_end.toNat,
      let v := (vsPre.trail[idx]?.getD 0#32).toNat / 2
      let rsn := vsPre.reason[v]?.getD 0xFFFFFFFF#32
      0 < (vsPre.level[v]?.getD 0#32).toNat → (rsn &&& 0x80000000#32) = 0#32 →
      start ≤ rsn.toNat → (arenaHdr vsPre.arena rsn.toNat &&& 0x00200000#32) ≠ 0#32)
    (hsrc_lt8 : src < 0x80000000)
    (hrm : SweepReasonMapInv hPre.trail_end.toNat hPre.arena_len.toNat src dst
      vsPre.trail vsPre.reason vsPre.arena rsnsL arL)
    (hunm : (arenaHdr vsPre.arena src &&& 0x00200000#32) = 0#32) (idx : Nat)
    (hidx : idx < hPre.trail_end.toNat) :
    rsnsL[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠ BitVec.ofNat 32 src := by
  intro heq; have h := hrm idx hidx; dsimp only at h
  generalize hr0_def : vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
    r0 at h
  have hsrc_tn : (BitVec.ofNat 32 src).toNat = src := bv32_ofNat_toNat (by omega)
  by_cases hc1 : r0 = 0xFFFFFFFF#32 ∨ (r0 &&& 0x80000000#32) ≠ 0#32
  · rw [ite_eq_left hc1, heq] at h
    rcases hc1 with hff | hhi
    · have h1 := congrArg BitVec.toNat h; rw [hff, hsrc_tn] at h1
      have : (0xFFFFFFFF#32).toNat = 4294967295 := rfl; omega
    · rw [← h] at hhi; exact hhi ((bv32_lt_highbit_iff _).mp (by rw [hsrc_tn]; exact hsrc_lt8))
  · rw [ite_eq_right hc1] at h
    by_cases hlt : r0.toNat < src
    · rw [ite_eq_left hlt] at h; rw [heq, hsrc_tn] at h; exact absurd h.1 (by omega)
    · rw [ite_eq_right hlt] at h; rw [h] at heq
      have hne : r0 ≠ 0xFFFFFFFF#32 := fun hf => hc1 (Or.inl hf)
      have hlg : (r0 &&& 0x80000000#32) = 0#32 :=
        Classical.byContradiction fun h0 => hc1 (Or.inr h0)
      have hr0_src : r0.toNat = src := by have h1 := congrArg BitVec.toNat heq; rwa [hsrc_tn] at h1
      have hlv : 0 < (vsPre.level[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat :=
        Classical.byContradiction fun h0 => by
          have hz : (vsPre.level[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
              0 := by omega
          exact hne (hr0_def ▸ hwPre.level0_rsn_none idx hidx hz)
      have hmk := hrmk idx hidx (by simpa [hr0_def] using hlv) (by rwa [hr0_def])
        (by rw [hr0_def, hr0_src]; exact hstart)
      rw [hr0_def, hr0_src] at hmk; exact hmk hunm

@[expose] public def PreSweepJoinInv (hp : BitVec 64) (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop) (st : Nat × Nat) (mP : Mem 64) : Prop :=
  st.1 ≤ h.arena_len.toNat ∧
  (0 < st.1 → 0 < h.cur_level.toNat ∧ st.1 < h.arena_len.toNat) ∧
  ∃ arPre : List (BitVec 32),
    arPre.length = h.arena_cap.toNat ∧
    (st.1 < h.arena_len.toNat → st.1 ∈ arenaClauseRefs arPre h.arena_len.toNat) ∧
    CompactPrefixOk F_cur h.cur_vars.toNat st.1 arPre ∧
    SweepReasonMapInv h.trail_end.toNat h.arena_len.toNat st.1 st.1
      vs.trail vs.reason arPre vs.reason arPre ∧
    CoreWitnessInv F0 F_cur h (vs.set .arena arPre) ∧
    ArenaVarsNodup h.arena_len.toNat arPre ∧
    (0 < h.cur_level.toNat → DenseWatchLargeOk h (vs.set .arena arPre)) ∧
    (0 < h.cur_level.toNat → CollectReasonsMarked h vs →
      ∀ idx < h.trail_end.toNat,
        let v := (vs.trail[idx]?.getD 0#32).toNat / 2
        let rsn := vs.reason[v]?.getD 0xFFFFFFFF#32
        0 < (vs.level[v]?.getD 0#32).toNat → (rsn &&& 0x80000000#32) = 0#32 →
        st.1 ≤ rsn.toNat → (arenaHdr arPre rsn.toNat &&& 0x00200000#32) ≠ 0#32) ∧
    (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs (vs.set .arena arPre) ⋆ R) mP

public theorem preSweep_zero_ok {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (_hb : DenseHdrBounds h) (hlen : ArrLensOk h sparseCollectArrs vs)
    (hw : CoreWitnessInv F0 F_cur h vs) (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hdwl0 : 0 < h.cur_level.toNat → DenseWatchLargeOk h vs)
    (_hrmk0 : 0 < h.cur_level.toNat → CollectReasonsMarked h vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs vs ⋆ R) m) :
    PreSweepJoinInv hp F0 F_cur h vs R (0, 0) m := by
  have hvs_ar : vs.set .arena vs.arena = vs := by
    apply ArrVals.ext; intro a; by_cases ha : a = .arena
    · subst ha; rfl
    · exact ArrVals.get_set_ne vs ha vs.arena
  exact ⟨Nat.zero_le _, fun h0 => absurd h0 (Nat.lt_irrefl _), vs.arena, hlen .arena (by decide),
    fun h0 => arenaClauseRefs_zero_mem hw.arena h0, compactPrefix_zero,
    (fun idx _ => by
      dsimp only; split <;> first | rfl | (split <;> first | (exfalso; omega) | rfl)),
    by rwa [hvs_ar], hnd, fun hp0 => by rw [hvs_ar]; exact hdwl0 hp0,
    fun _ hmk idx hidx hlv hlg _ => hmk idx hidx hlv hlg, by rwa [hvs_ar]⟩

end LeanQbe.T.Examples.Kissat.Proofs.Collect
