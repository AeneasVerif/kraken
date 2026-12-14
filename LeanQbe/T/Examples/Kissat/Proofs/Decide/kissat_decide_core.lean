/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Decide
public import LeanQbe.T.Examples.Kissat.Spec.Decide.kissat_decide_core
public import LeanQbe.T.Examples.Kissat.Spec.Decide.kissat_next_random_decision
public import LeanQbe.T.Examples.Kissat.Spec.Decide.kissat_next_decision_variable
public import LeanQbe.T.Examples.Kissat.Proofs.Decide.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Decide.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# FrameCalc WP Proof of `kissat_decide_core` (`Proofs.Decide.kissat_decide_core`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Decide

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Src.Decide
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Decide
open LeanQbe.T.Examples.Kissat.Proofs.Common

private theorem denseHdrBounds_congr_scratch {h h' : FullHdr} (hb : DenseHdrBounds h)
    (hc : h.CfgEq h') (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hte : h'.trail_end = h.trail_end)
    (hp : h'.propagated = h.propagated) : DenseHdrBounds h' := by
  have hm : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hc
  have ha : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hc
  have hw : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hc
  exact
    { max_vars_lt := hm ▸ hb.max_vars_lt
      arena_cap_lt := ha ▸ hb.arena_cap_lt
      wcap_lt := hw ▸ hb.wcap_lt
      cur_vars_le := hcv ▸ hm ▸ hb.cur_vars_le
      arena_len_le := hal ▸ ha ▸ hb.arena_len_le
      wlen_le := hwl ▸ hw ▸ hb.wlen_le
      trail_end_le := hcv ▸ hte ▸ hb.trail_end_le
      propagated_le := hp ▸ hte ▸ hb.propagated_le }

private theorem coreWitness_congr_scratch {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hdm : h'.dense_mode = h.dense_mode)
    (hcl : h'.cur_level = h.cur_level) (hte : h'.trail_end = h.trail_end)
    (hinc : h'.inconsistent = h.inconsistent) (hvals : vs'.values = vs.values)
    (hlvl : vs'.level = vs.level) (hrsn : vs'.reason = vs.reason)
    (htrl : vs'.trail = vs.trail) (htp : vs'.trail_pos = vs.trail_pos)
    (hft : vs'.frame_trail = vs.frame_trail) (har : vs'.arena = vs.arena)
    (hwv : vs'.watch_vec = vs.watch_vec) (hws : vs'.watch_stk = vs.watch_stk) :
    CoreWitnessInv F0 F_cur h' vs' :=
  { ext_sound := hcv ▸ hw.ext_sound
    inconsistent_sound := hinc ▸ hw.inconsistent_sound
    arena := by
      change ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena
      rw [hcv, hal, har]; exact hw.arena
    watches := by
      change ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
        h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk
      rw [hcv, hal, hwl, hdm, har, hwv, hws]; exact hw.watches
    srch_ok := by
      change Spec.Arena.arenaLargeSrchOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena
      rw [hal, har]; exact hw.srch_ok
    cur_level_le := by rw [hcl, hte]; exact hw.cur_level_le
    trail_lits_lt := fun i hi => by rw [hte] at hi; rw [hcv, htrl]; exact hw.trail_lits_lt i hi
    trail_vars_nodup := fun i j hi hj => by
      rw [hte] at hi hj; rw [htrl]; exact hw.trail_vars_nodup i j hi hj
    vals_domain := fun l hl => by rw [hcv] at hl; rw [hvals]; exact hw.vals_domain l hl
    vals_neg_iff := fun l hl => by rw [hcv] at hl; rw [hvals]; exact hw.vals_neg_iff l hl
    trail_vals_true := fun i hi => by
      rw [hte] at hi; rw [hvals, htrl]; exact hw.trail_vals_true i hi
    vals_pos_on_trail := fun l hl hpos hpos_lvl => by
      rw [hcv] at hl; rw [hvals] at hpos; rw [hlvl] at hpos_lvl
      rw [hte, htrl]; exact hw.vals_pos_on_trail l hl hpos hpos_lvl
    vals_lvl_le := fun l hl hv => by
      rw [hcv] at hl; rw [hvals] at hv; rw [hcl, hlvl]; exact hw.vals_lvl_le l hl hv
    dec_earliest := fun i j hi hj => by
      rw [hte] at hi hj; rw [htrl, hlvl, hrsn]; exact hw.dec_earliest i j hi hj
    levels_inhabited := fun L h1 h2 => by
      rw [hcl] at h2; rw [hte, htrl, hlvl]; exact hw.levels_inhabited L h1 h2
    vals_level0_sound := fun l hl h0 hlvl0 => by
      rw [hcv] at hl; rw [hvals] at h0; rw [hlvl] at hlvl0
      exact hw.vals_level0_sound l hl h0 hlvl0
    trail_pos_inv := fun i hi => by
      rw [hte] at hi; rw [htrl, htp]; exact hw.trail_pos_inv i hi
    vals_level0_rsn_none := fun l hl h0 hlvl0 => by
      rw [hcv] at hl; rw [hvals] at h0; rw [hlvl] at hlvl0; rw [hrsn]
      exact hw.vals_level0_rsn_none l hl h0 hlvl0
    frame_trail_lt := fun L hL => by
      rw [hcl] at hL; rw [hte, hft]; exact hw.frame_trail_lt L hL
    frame_trail_mono := fun L1 L2 h12 h2 => by
      rw [hcl] at h2; rw [hft]; exact hw.frame_trail_mono L1 L2 h12 h2
    frame_trail_before_lt := fun L h1 h2 i hi => by
      rw [hcl] at h2; rw [hft] at hi; rw [htrl, hlvl]
      exact hw.frame_trail_before_lt L h1 h2 i hi
    reason_inv := fun idx hidx => by
      rw [hte] at hidx; rw [hcv, hal, har, hvals, htrl, hlvl, hrsn]; exact hw.reason_inv idx hidx
    reason_lit_mem := fun idx hidx => by
      rw [hte] at hidx; rw [htrl, hrsn, har]; exact hw.reason_lit_mem idx hidx }

private theorem arrLensOk_upd_gu {h : FullHdr} {vs : ArrVals} (hlen : ArrLensOk h decideArrs vs)
    {gu' : List (BitVec 32)} (hgu : gu'.length = 64) :
    ArrLensOk (h.set_rng_state h.rng_state) decideArrs { vs with glue_used := gu' } :=
  fun a ha => by
    rw [expectedArrLen_congr_cfg (FullHdr.CfgEq.refl _) a]
    cases a <;> first
      | exact absurd ha (by decide)
      | (simp only [arrset_simp]; exact hgu)
      | exact hlen _ ha

private theorem guPres_trans {a b c : List (BitVec 32)}
    (hab : GuPrefixPres a b) (hbc : GuPrefixPres b c) : GuPrefixPres a c :=
  fun j hj => (hbc j hj).trans (hab j hj)

private theorem nextDecVarHdr_self (h : FullHdr) :
    nextDecVarHdr h h.heap_len h.q_search_idx h.q_search_stamp = h := by
  cases h; rfl

private theorem decideHdr_nextDecVar (h : FullHdr) (te cl un rng hl qsi qss : BitVec 64) :
    decideHdr (nextDecVarHdr (h.set_rng_state rng) hl qsi qss) te cl un rng hl qsi qss =
      decideHdr h te cl un rng hl qsi qss := by
  cases h; rfl

private theorem h2_decideHdr_eq (h : FullHdr) (rng1 hl2 qsi2 qss2 : BitVec 64) :
    let h2 := nextDecVarHdr (h.set_rng_state rng1) hl2 qsi2 qss2
    h2 = decideHdr h h2.trail_end h2.cur_level h2.unassigned h2.rng_state
      h2.heap_len h2.q_search_idx h2.q_search_stamp := by
  cases h; rfl

private theorem h4_decideHdr_eq (h : FullHdr) (rng1 hl2 qsi2 qss2 unass' : BitVec 64) :
    let h2 := nextDecVarHdr (h.set_rng_state rng1) hl2 qsi2 qss2
    let h4 := decideHdr h2 (h2.trail_end + 1#64) (h2.cur_level + 1#64) unass' h2.rng_state
      h2.heap_len h2.q_search_idx h2.q_search_stamp
    h4 = decideHdr h h4.trail_end h4.cur_level h4.unassigned h4.rng_state
      h4.heap_len h4.q_search_idx h4.q_search_stamp := by
  intro h2 h4
  have hte : h4.trail_end = h.trail_end + 1#64 := by cases h; rfl
  have hcl : h4.cur_level = h.cur_level + 1#64 := by cases h; rfl
  have hun : h4.unassigned = unass' := by cases h; rfl
  have hrn : h4.rng_state = rng1 := by cases h; rfl
  have hhl : h4.heap_len = hl2 := by cases h; rfl
  have hqi : h4.q_search_idx = qsi2 := by cases h; rfl
  have hqs : h4.q_search_stamp = qss2 := by cases h; rfl
  rw [hte, hcl, hun, hrn, hhl, hqi, hqs]
  dsimp only [h4, h2]
  have hte2 : (nextDecVarHdr (h.set_rng_state rng1) hl2 qsi2 qss2).trail_end = h.trail_end := by
    cases h; rfl
  have hcl2 : (nextDecVarHdr (h.set_rng_state rng1) hl2 qsi2 qss2).cur_level = h.cur_level := by
    cases h; rfl
  have hr2 : (nextDecVarHdr (h.set_rng_state rng1) hl2 qsi2 qss2).rng_state = rng1 := by
    cases h; rfl
  have hhl2 : (nextDecVarHdr (h.set_rng_state rng1) hl2 qsi2 qss2).heap_len = hl2 := by
    cases h; rfl
  have hqi2 : (nextDecVarHdr (h.set_rng_state rng1) hl2 qsi2 qss2).q_search_idx = qsi2 := by
    cases h; rfl
  have hqs2 : (nextDecVarHdr (h.set_rng_state rng1) hl2 qsi2 qss2).q_search_stamp = qss2 := by
    cases h; rfl
  rw [hte2, hcl2, hr2, hhl2, hqi2, hqs2]
  exact decideHdr_nextDecVar h (h.trail_end + 1#64) (h.cur_level + 1#64) unass' rng1 hl2 qsi2 qss2

private theorem decide_core_after_assign
    {POut : FullHdr → ArrVals → FullHdr → ArrVals → Prop}
    {HInv : FullHdr → ArrVals → (Mem 64 → Prop) → Prop}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h2 : FullHdr} {vs vs2 : ArrVals} {hp : BitVec 64} {F2 R : Mem 64 → Prop}
    {chosen : BitVec 64} {lit : BitVec 32}
    {flags' : List (BitVec 32)} {unass' : BitVec 64} {phases' : List (BitVec 8)}
    {m4 : Mem 64}
    {Q : BitVec 64 × PUnit → Mem 64 → Prop}
    (hb2 : DenseHdrBounds h2) (hlen2 : ArrLensOk h2 decideArrs vs2)
    (hw2 : CoreWitnessInv F0 F_cur h2 vs2) (hfd2 : DecideFrameDecOk h2 vs2.frame_dec)
    (h2_core : CoreHdrEq h h2)
    (hch_lt : chosen.toNat < h2.cur_vars.toNat)
    (hch_val : vs2.values[2 * chosen.toNat]?.getD 0#8 = 0#8)
    (hlit_eq : lit.toNat = 2 * chosen.toNat ∨ lit.toNat = 2 * chosen.toNat + 1)
    (hfll : flags'.length = h2.max_vars.toNat)
    (hphl : phases'.length = h2.max_vars.toNat)
    (hOut1 :
      let nlvl := h2.cur_level + 1#64
      let ftrl' := vs2.frame_trail.set nlvl.toNat (BitVec.ofNat 32 h2.trail_end.toNat)
      let fdec' := vs2.frame_dec.set nlvl.toNat lit
      let h4 := decideHdr h2 (h2.trail_end + 1#64) nlvl unass' h2.rng_state
        h2.heap_len h2.q_search_idx h2.q_search_stamp
      let vs4 : ArrVals :=
        { vs2 with
          values := (vs2.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
          flags := flags'
          level := vs2.level.set (lit.toNat / 2) (BitVec.ofNat 32 nlvl.toNat)
          reason := vs2.reason.set (lit.toNat / 2) 0xFFFFFFFF#32
          trail := vs2.trail.set h2.trail_end.toNat lit
          trail_pos := vs2.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 h2.trail_end.toNat)
          frame_trail := ftrl', frame_dec := fdec', phases := phases' }
      POut h vs h4 vs4)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (F' : Mem 64 → Prop) (m' : Mem 64),
      DecidePostFlex F0 F_cur h h' vs vs' r → POut h vs h' vs' → HInv h' vs' F' →
      (Eq (h'.At hp) ⋆ ArrSet h' decideArrs vs' ⋆ F' ⋆ R) m' →
      Q (r, ()) m')
    (hInv4 :
      let nlvl := h2.cur_level + 1#64
      let ftrl' := vs2.frame_trail.set nlvl.toNat (BitVec.ofNat 32 h2.trail_end.toNat)
      let fdec' := vs2.frame_dec.set nlvl.toNat lit
      let h3 := h2.set_cur_level nlvl
      let vs3 : ArrVals := { vs2 with frame_trail := ftrl', frame_dec := fdec' }
      let v := lit.toNat / 2
      let h4_raw := (h3.set_trail_end (h3.trail_end + 1#64)).set_unassigned unass'
      let vs4_raw : ArrVals :=
        { vs3 with
          values := (vs3.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 255#8
          flags := flags'
          level := vs3.level.set v (BitVec.ofNat 32 h3.cur_level.toNat)
          reason := vs3.reason.set v 4294967295#32
          trail := vs3.trail.set h3.trail_end.toNat lit
          trail_pos := vs3.trail_pos.set v (BitVec.ofNat 32 h3.trail_end.toNat)
          phases := phases' }
      HInv h4_raw vs4_raw F2)
    (hm4 :
      let nlvl := h2.cur_level + 1#64
      let ftrl' := vs2.frame_trail.set nlvl.toNat (BitVec.ofNat 32 h2.trail_end.toNat)
      let fdec' := vs2.frame_dec.set nlvl.toNat lit
      let h3 := h2.set_cur_level nlvl
      let vs3 : ArrVals := { vs2 with frame_trail := ftrl', frame_dec := fdec' }
      let v := lit.toNat / 2
      let h4_raw := (h3.set_trail_end (h3.trail_end + 1#64)).set_unassigned unass'
      let vs4_raw : ArrVals :=
        { vs3 with
          values := (vs3.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 255#8
          flags := flags'
          level := vs3.level.set v (BitVec.ofNat 32 h3.cur_level.toNat)
          reason := vs3.reason.set v 4294967295#32
          trail := vs3.trail.set h3.trail_end.toNat lit
          trail_pos := vs3.trail_pos.set v (BitVec.ofNat 32 h3.trail_end.toNat)
          phases := phases' }
      (Eq (h4_raw.At hp) ⋆ ArrSet h4_raw decideArrs vs4_raw ⋆ F2 ⋆ R) m4) :
    Q (1#64, ()) m4 := by
  have h4_all := decide_preserves_coreWitness hb2 hlen2 hw2 hfd2
    (v := chosen.toNat) (lit := lit) (flags' := flags') (phases' := phases')
    (unass' := unass') (rng' := h2.rng_state) (hl' := h2.heap_len) (qsi' := h2.q_search_idx)
    (qss' := h2.q_search_stamp) hfll hphl hch_lt hch_val hlit_eq
  have hte_lt : h2.trail_end.toNat < h2.cur_vars.toNat := h4_all.2.2.2.2.2.1
  have hcl_le : h2.cur_level.toNat ≤ h2.trail_end.toNat := hw2.cur_level_le
  have hcv_le : h2.cur_vars.toNat ≤ h2.max_vars.toNat := hb2.cur_vars_le
  have hmax_lt := hb2.max_vars_lt
  have hnl_toNat : (h2.cur_level + 1#64).toNat = h2.cur_level.toNat + 1 :=
    bv64_add1_toNat (by omega)
  have hte_toNat : (h2.trail_end + 1#64).toNat = h2.trail_end.toNat + 1 :=
    bv64_add1_toNat (by omega)
  let nlvl := h2.cur_level + 1#64
  let ftrl' := vs2.frame_trail.set nlvl.toNat (BitVec.ofNat 32 h2.trail_end.toNat)
  let fdec' := vs2.frame_dec.set nlvl.toNat lit
  let h3 := h2.set_cur_level nlvl
  let vs3 : ArrVals := { vs2 with frame_trail := ftrl', frame_dec := fdec' }
  let h4 := decideHdr h2 (h2.trail_end + 1#64) nlvl unass' h2.rng_state
    h2.heap_len h2.q_search_idx h2.q_search_stamp
  let vs4 : ArrVals :=
    { vs2 with
      values := (vs2.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
      flags := flags'
      level := vs2.level.set (lit.toNat / 2) (BitVec.ofNat 32 nlvl.toNat)
      reason := vs2.reason.set (lit.toNat / 2) 0xFFFFFFFF#32
      trail := vs2.trail.set h2.trail_end.toNat lit
      trail_pos := vs2.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 h2.trail_end.toNat)
      frame_trail := ftrl', frame_dec := fdec', phases := phases' }
  have h24_cfg : h2.CfgEq h4 := by dsimp only [h4]; rfl
  have hdp1 : DecidePostFlex F0 F_cur h h4 vs vs4 1#64 :=
    ⟨h4_all.1, h4_all.2.1, h4_all.2.2.1, h4_all.2.2.2.1, Or.inr rfl, fun h0 => by simp at h0,
      fun _ => by
        refine ⟨FullHdr.CfgEq.trans h2_core.cfg h24_cfg,
          h2_core.cur_vars, h2_core.arena_len, h2_core.wlen, h2_core.dense_mode,
          h2_core.propagated, h2_core.inconsistent, ?_, ?_⟩
        · exact hnl_toNat.trans (congrArg (· + 1) (congrArg BitVec.toNat h2_core.cur_level))
        · exact hte_toNat.trans (congrArg (· + 1) (congrArg BitVec.toNat h2_core.trail_end))⟩
  have h4_raw : (h3.set_trail_end (h3.trail_end + 1#64)).set_unassigned unass' = h4 := by
    dsimp only [h3, h4, nlvl]; cases h2; rfl
  have hvs4_raw :
      { vs3 with
        values := (vs3.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 255#8
        flags := flags'
        level := vs3.level.set (lit.toNat / 2) (BitVec.ofNat 32 h3.cur_level.toNat)
        reason := vs3.reason.set (lit.toNat / 2) 4294967295#32
        trail := vs3.trail.set h3.trail_end.toNat lit
        trail_pos := vs3.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 h3.trail_end.toNat)
        phases := phases' } = vs4 := by
    dsimp only [vs3, vs4]; congr 1
  dsimp only at hInv4 hm4
  rw [h4_raw, hvs4_raw] at hInv4 hm4
  exact hQ 1#64 h4 vs4 F2 m4 hdp1 hOut1 hInv4 hm4

/-- Framed soundness proof of `kissat_decide_core` against `decideCoreSpecWith`. -/
public theorem kissat_decide_core_wp_framed
    (PHdrR PHdrN : FullHdr → FullHdr → Prop)
    (PVsR PVsN : ArrVals → ArrVals → Prop)
    (POut : FullHdr → ArrVals → FullHdr → ArrVals → Prop)
    (HInv HAssignPre : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop)
    (hRandRefl : ∀ h, PHdrR h h)
    (hRandVsRefl : ∀ vs, PVsR vs vs)
    (hNextRefl : ∀ h, PHdrN h h)
    (hNextVsRefl : ∀ vs, PVsN vs vs)
    (hOut_0 : ∀ h vs h1 vs1 h2 vs2,
      CoreHdrEq h h1 → PHdrR h h1 → CoreArrsEq vs vs1 → PVsR vs vs1 →
      GuPrefixPres vs.glue_used vs1.glue_used →
      CoreHdrEq h1 h2 → PHdrN h1 h2 → CoreArrsEq vs1 vs2 → PVsN vs1 vs2 →
      POut h vs h2 vs2)
    (hOut_1 : ∀ h vs h1 vs1 h2 vs2 flags' unass' phases',
      CoreHdrEq h h1 → PHdrR h h1 → CoreArrsEq vs vs1 → PVsR vs vs1 →
      GuPrefixPres vs.glue_used vs1.glue_used →
      CoreHdrEq h1 h2 → PHdrN h1 h2 → CoreArrsEq vs1 vs2 → PVsN vs1 vs2 →
      flags'.length = h2.max_vars.toNat → phases'.length = h2.max_vars.toNat →
      ∀ lit : BitVec 32,
        let nlvl := h2.cur_level + 1#64
        let ftrl' := vs2.frame_trail.set nlvl.toNat (BitVec.ofNat 32 h2.trail_end.toNat)
        let fdec' := vs2.frame_dec.set nlvl.toNat lit
        let h4 := decideHdr h2 (h2.trail_end + 1#64) nlvl unass' h2.rng_state
          h2.heap_len h2.q_search_idx h2.q_search_stamp
        let vs4 : ArrVals :=
          { vs2 with
            values := (vs2.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
            flags := flags'
            level := vs2.level.set (lit.toNat / 2) (BitVec.ofNat 32 nlvl.toNat)
            reason := vs2.reason.set (lit.toNat / 2) 0xFFFFFFFF#32
            trail := vs2.trail.set h2.trail_end.toNat lit
            trail_pos := vs2.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 h2.trail_end.toNat)
            frame_trail := ftrl', frame_dec := fdec', phases := phases' }
        POut h vs h4 vs4)
    (hPush : ∀ (hp : BitVec 64) (h_pre : FullHdr) (vs_pre : ArrVals) (F_pre : Mem 64 → Prop)
        (lit : BitVec 32),
      DenseHdrBounds h_pre → ArrLensOk h_pre decideArrs vs_pre →
      lit.toNat / 2 < h_pre.cur_vars.toNat →
      vs_pre.values[lit.toNat]?.getD 0#8 = 0#8 →
      h_pre.trail_end.toNat < h_pre.cur_vars.toNat →
      (h_pre.cur_level + 1#64).toNat = h_pre.cur_level.toNat + 1 →
      (h_pre.cur_level + 1#64).toNat ≤ h_pre.max_vars.toNat →
      HInv hp h_pre vs_pre F_pre →
      let nlvl := h_pre.cur_level + 1#64
      let ftrl' := vs_pre.frame_trail.set nlvl.toNat (BitVec.ofNat 32 h_pre.trail_end.toNat)
      let fdec' := vs_pre.frame_dec.set nlvl.toNat lit
      HAssignPre hp (h_pre.set_cur_level nlvl)
        { vs_pre with frame_trail := ftrl', frame_dec := fdec' } F_pre)
    (Γ : Env)
    (hRand : Γ.Has "kissat_next_random_decision" (dcRandSpecWith PHdrR PVsR HInv))
    (hNext : Γ.Has "kissat_next_decision_variable" (dcNextSpecWith PHdrN PVsN HInv))
    (hAssign : Γ.Has "kissat_assign" (dcAssignSpecWith HAssignPre HInv)) :
    ∀ xs m Q X, decideCoreSpecWith POut HInv xs m Q X →
      Func.wp Γ kissat_decide_core_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, F, R, hb, hlen, hw, hfd, hInv, hm, hQ⟩
  unfold Func.wp kissat_decide_core_body
  let RandJoinInv : (BitVec 64 × FullHdr × ArrVals × (Mem 64 → Prop)) → Mem 64 → Prop :=
    fun (ch0, h1, vs1, F1) m1 =>
      CoreHdrEq h h1 ∧ PHdrR h h1 ∧ ArrLensOk h1 decideArrs vs1 ∧
      CoreArrsEq vs vs1 ∧ PVsR vs vs1 ∧ GuPrefixPres vs.glue_used vs1.glue_used ∧
      RandecVarOk h vs.flags vs.values ch0 ∧
      HInv hp h1 vs1 F1 ∧ (Eq (h1.At hp) ⋆ ArrSet h1 decideArrs vs1 ⋆ F1 ⋆ R) m1
  refine wp_join_state1 (t := i64) (fun st => st.1) RandJoinInv ?_ ?_
  ·
      rintro Jrand ⟨ch0, h1, vs1, F1⟩ m1
        ⟨h1_core, h1_ph, hlen1, hvs1_core, hvs1_p, hgu1_pre, hrand1, hInv1, hm1_full⟩
      rw [Blocks.get_here]
      let ChosenInv : BitVec 64 → Mem 64 → Prop := fun chosen m2 =>
        ∃ (h2 : FullHdr) (vs2 : ArrVals) (F2 : Mem 64 → Prop),
          CoreHdrEq h1 h2 ∧ PHdrN h1 h2 ∧ ArrLensOk h2 decideArrs vs2 ∧
          CoreArrsEq vs1 vs2 ∧ PVsN vs1 vs2 ∧
          (chosen = 18446744073709551615#64 ∨
            chosen.toNat < h.cur_vars.toNat ∧ vs.values[2 * chosen.toNat]?.getD 0#8 = 0#8) ∧
          HInv hp h2 vs2 F2 ∧ (Eq (h2.At hp) ⋆ ArrSet h2 decideArrs vs2 ⋆ F2 ⋆ R) m2
      sym =>
        fsteps_nogrp
        ftactic => (
          refine wp_join_state (ts := [i64]) (fun c : BitVec 64 => (c, ())) ChosenInv ?_ ?_
          · intro Jch chosen m2 ⟨h2, vs2, F2, h12_core, h2_ph, hlen2, h12_arrs, h2_vp, hch,
                hInv2, hm2'⟩
            rw [Blocks.get_here]
            have h2_core : CoreHdrEq h h2 := h1_core.trans h12_core
            have hvs2_core : CoreArrsEq vs vs2 := hvs1_core.trans h12_arrs
            have hb2 : DenseHdrBounds h2 :=
              denseHdrBounds_congr_scratch hb h2_core.cfg h2_core.cur_vars h2_core.arena_len
                h2_core.wlen h2_core.trail_end h2_core.propagated
            have hw2 : CoreWitnessInv F0 F_cur h2 vs2 :=
              coreWitness_congr_scratch hw h2_core.cur_vars h2_core.arena_len h2_core.wlen
                h2_core.dense_mode h2_core.cur_level h2_core.trail_end h2_core.inconsistent
                hvs2_core.values hvs2_core.level hvs2_core.reason hvs2_core.trail
                hvs2_core.trail_pos hvs2_core.frame_trail hvs2_core.arena
                hvs2_core.watch_vec hvs2_core.watch_stk
            have hfd2 : DecideFrameDecOk h2 vs2.frame_dec := fun L hL1 hLle => by
              rw [h2_core.cur_vars, hvs2_core.frame_dec]
              exact hfd L hL1 (by rw [← h2_core.cur_level]; exact hLle)
            sym =>
              fsteps_nogrp
              · ftactic => (
                  have hch_neg : chosen = 18446744073709551615#64 := by assumption
                  subst hch_neg
                  have hdp0 : DecidePostFlex F0 F_cur h h2 vs vs2 0#64 :=
                    ⟨hb2, hlen2, hw2, hfd2, Or.inl rfl,
                      fun _ => ⟨h2_core.cfg, h2_core.cur_vars, h2_core.arena_len, h2_core.wlen,
                        h2_core.dense_mode, h2_core.propagated, h2_core.inconsistent,
                        h2_core.cur_level, h2_core.trail_end⟩,
                      fun h1 => by simp at h1⟩
                  have hOut0 := hOut_0 h vs h1 vs1 h2 vs2 h1_core h1_ph hvs1_core hvs1_p hgu1_pre
                    h12_core h2_ph h12_arrs h2_vp
                  exact hQ 0#64 h2 vs2 F2 m2 hdp0 hOut0 hInv2 hm2')
              · ftactic => (
                  have hch_ne : chosen ≠ 18446744073709551615#64 := by assumption
                  rcases hch with rfl | ⟨hch_lt_h, hch_val_h⟩
                  · exact absurd rfl hch_ne
                  · have hch_lt : chosen.toNat < h2.cur_vars.toNat :=
                      h2_core.cur_vars.symm ▸ hch_lt_h
                    have hch_val : vs2.values[2 * chosen.toNat]?.getD 0#8 = 0#8 :=
                      hvs2_core.values.symm ▸ hch_val_h
                    have hcv_le : h2.cur_vars.toNat ≤ h2.max_vars.toNat := hb2.cur_vars_le
                    have hmax_lt : h2.max_vars.toNat < 2 ^ 30 :=
                      Nat.lt_trans hb2.max_vars_lt (by decide)
                    have hch_mv : chosen.toNat < h2.max_vars.toNat :=
                      Nat.lt_of_lt_of_le hch_lt hcv_le
                    have hch_u30 : chosen.toNat < 2 ^ 30 := Nat.lt_trans hch_mv hmax_lt
                    have hph_len : vs2.phases.length = h2.max_vars.toNat :=
                      hlen2 .phases (by decide)
                    have hpt_len : vs2.phases_target.length = h2.max_vars.toNat :=
                      hlen2 .phases_target (by decide)
                    have hch_div1_ph : chosen.toNat / 1 < vs2.phases.length := by
                      rw [Nat.div_one]; omega
                    have hch_div1_pt : chosen.toNat / 1 < vs2.phases_target.length := by
                      rw [Nat.div_one]; omega
                    have hm2_sep := hm2'
                    simp only [decideArrs, ArrSet, ArrSet.sepL, List.map, arrset_simp] at hm2_sep
                    clear hm2'
                    let MemEq : BitVec 8 → Mem 64 → Prop := fun _ m' => m' = m2
                    let LitInv : BitVec 32 → Mem 64 → Prop := fun lit m' =>
                      m' = m2 ∧ (lit.toNat = 2 * chosen.toNat ∨ lit.toNat = 2 * chosen.toNat + 1)
                    sym =>
                      fsteps_nogrp
                      ftactic => (
                        refine wp_join_state (ts := [i8]) (fun x : BitVec 8 => (x, ()))
                          MemEq ?_ ?_
                        · intro J0 dph0 m3 hm3
                          subst m3
                          rw [Blocks.get_here]
                          sym =>
                            fsteps_nogrp
                            ftactic => (
                              refine wp_join_state (ts := [i8]) (fun x : BitVec 8 => (x, ()))
                                MemEq ?_ ?_
                              · intro J1 dph1 m3 hm3
                                subst m3
                                rw [Blocks.get_here]
                                sym =>
                                  fsteps_nogrp
                                  ftactic => (
                                    refine wp_join_state (ts := [i8])
                                      (fun x : BitVec 8 => (x, ())) MemEq ?_ ?_
                                    · intro J2 dph2 m3 hm3
                                      subst m3
                                      rw [Blocks.get_here]
                                      sym =>
                                        fsteps_nogrp
                                        ftactic => (
                                          refine wp_join_state (ts := [i32])
                                            (fun l : BitVec 32 => (l, ())) LitInv ?_ ?_
                                          · intro Jlit lit m3 ⟨hm3, hlit_eq⟩
                                            subst m3
                                            rw [Blocks.get_here]
                                            have hte_lt : h2.trail_end.toNat < h2.cur_vars.toNat :=
                                              coreWitness_trail_end_lt hw2 (by omega) hch_val
                                            have hcl_le : h2.cur_level.toNat ≤ h2.trail_end.toNat :=
                                              hw2.cur_level_le
                                            have hnl_toNat : (h2.cur_level + 1#64).toNat =
                                                h2.cur_level.toNat + 1 :=
                                              bv64_add1_toNat (by omega)
                                            have hnl_le : (h2.cur_level + 1#64).toNat ≤
                                                h2.max_vars.toNat := by omega
                                            have hmul4_nl :
                                                ((h2.cur_level + 1#64) * 4#64).toNat =
                                                  (h2.cur_level + 1#64).toNat * 4 := by
                                              rw [BitVec.toNat_mul,
                                                show (4#64 : BitVec 64).toNat = 4 from rfl,
                                                Nat.mod_eq_of_lt (by omega)]
                                            have hnl_m4 :
                                                ((h2.cur_level + 1#64) * 4#64).toNat % 4 = 0 := by
                                              rw [hmul4_nl]; exact Nat.mul_mod_left _ 4
                                            have hft_len : vs2.frame_trail.length =
                                                h2.max_vars.toNat + 1 :=
                                              hlen2 .frame_trail (by decide)
                                            have hfd_len : vs2.frame_dec.length =
                                                h2.max_vars.toNat + 1 :=
                                              hlen2 .frame_dec (by decide)
                                            have hnl_ft :
                                                ((h2.cur_level + 1#64) * 4#64).toNat / 4 <
                                                  vs2.frame_trail.length := by
                                              rw [hmul4_nl, Nat.mul_div_cancel _ (by decide)]
                                              omega
                                            have hnl_fd :
                                                ((h2.cur_level + 1#64) * 4#64).toNat / 4 <
                                                  vs2.frame_dec.length := by
                                              rw [hmul4_nl, Nat.mul_div_cancel _ (by decide)]
                                              omega
                                            sym =>
                                              fsteps_nogrp
                                              ftactic => (
                                                have hdv_nl :
                                                    ((h2.cur_level + 1#64) * 4#64).toNat / 4 =
                                                      (h2.cur_level + 1#64).toNat := by
                                                  rw [hmul4_nl, Nat.mul_div_cancel _ (by decide)]
                                                let nlvl := h2.cur_level + 1#64
                                                let ftrl' := vs2.frame_trail.set nlvl.toNat
                                                  (BitVec.ofNat 32 h2.trail_end.toNat)
                                                let fdec' := vs2.frame_dec.set nlvl.toNat lit
                                                let h3 := h2.set_cur_level nlvl
                                                let vs3 : ArrVals :=
                                                  { vs2 with
                                                    frame_trail := ftrl', frame_dec := fdec' }
                                                have hte32 : h2.trail_end.toNat < 2 ^ 32 := by omega
                                                have h3_cl : h3.cur_level.toNat =
                                                    h2.cur_level.toNat + 1 := by
                                                  change nlvl.toNat = h2.cur_level.toNat + 1
                                                  exact hnl_toNat
                                                have h3_ok : AssignOk h3 vs3 :=
                                                  ⟨hb2.max_vars_lt, hb2.cur_vars_le,
                                                    hb2.trail_end_le, by rw [h3_cl]; omega,
                                                    by change nlvl.toNat ≤ h2.max_vars.toNat; omega,
                                                    hlen2 .values (by decide),
                                                    hlen2 .flags (by decide),
                                                    hlen2 .level (by decide),
                                                    hlen2 .reason (by decide),
                                                    hlen2 .trail (by decide),
                                                    hlen2 .trail_pos (by decide),
                                                    hlen2 .phases (by decide)⟩
                                                have hlit_v :
                                                    lit.toNat / 2 < h3.cur_vars.toNat := by
                                                  change lit.toNat / 2 < h2.cur_vars.toNat; omega
                                                have hte_mv : h3.trail_end.toNat <
                                                    h3.max_vars.toNat := by
                                                  change h2.trail_end.toNat < h2.max_vars.toNat
                                                  omega
                                                have hdp_all := decide_preserves_coreWitness hb2
                                                  hlen2 hw2 hfd2 (v := chosen.toNat) (lit := lit)
                                                  (flags' := vs2.flags) (phases' := vs2.phases)
                                                  (unass' := h2.unassigned) (rng' := h2.rng_state)
                                                  (hl' := h2.heap_len) (qsi' := h2.q_search_idx)
                                                  (qss' := h2.q_search_stamp)
                                                  (hlen2 .flags (by decide))
                                                  (hlen2 .phases (by decide)) hch_lt hch_val hlit_eq
                                                have hlit_val : vs3.values[lit.toNat]?.getD 0#8 =
                                                    0#8 := hdp_all.2.2.2.2.1
                                                have hInv3 : HAssignPre hp h3 vs3 F2 := by
                                                  exact hPush hp h2 vs2 F2 lit hb2 hlen2 hlit_v
                                                    hlit_val hte_lt hnl_toNat hnl_le hInv2
                                                refine wp_call_of_spec _ _ ?_
                                                dsimp only [LeanQbe.T.vals, Arg.val]
                                                apply hAssign
                                                refine ⟨h3, vs3, F2, R, h3_ok, hlit_v, hte_mv,
                                                  hlit_val, hInv3, ?_, ?_⟩
                                                · have hpt_eq : BitVec.setWidth 32 h2.trail_end =
                                                      BitVec.ofNat 32 h2.trail_end.toNat :=
                                                    BitVec.eq_of_toNat_eq (by
                                                      simp [BitVec.toNat_setWidth,
                                                        Nat.mod_eq_of_lt hte32])
                                                  have hft_eq :
                                                      vs2.frame_trail.set
                                                        (((h2.cur_level + 1#64) * 4#64).toNat / 4)
                                                        (BitVec.setWidth 32 h2.trail_end) =
                                                      ftrl' := by
                                                    rw [hdv_nl, hpt_eq]
                                                  have hfd_eq :
                                                      vs2.frame_dec.set
                                                        (((h2.cur_level + 1#64) * 4#64).toNat / 4)
                                                        lit = fdec' := by
                                                    rw [hdv_nl]
                                                  dsimp only [vs3, h3]
                                                  simp only [decideArrs, ArrSet, ArrSet.sepL,
                                                    List.map, arrset_simp]
                                                  rw [← hft_eq, ← hfd_eq]
                                                  framecalc
                                                · intro flags' unass' phases' m4 hfll hphl _ _ _
                                                    hInv4 hm4
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic => (
                                                      exact decide_core_after_assign
                                                        (HInv := HInv hp) hb2 hlen2 hw2
                                                        hfd2 h2_core hch_lt hch_val
                                                        hlit_eq hfll hphl
                                                        (hOut_1 h vs h1 vs1 h2 vs2 flags' unass'
                                                          phases' h1_core h1_ph hvs1_core hvs1_p
                                                          hgu1_pre h12_core h2_ph h12_arrs h2_vp
                                                          hfll hphl lit)
                                                        hQ hInv4 hm4))
                                          · intro Jlit hJlit
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  exact ⟨rfl, Or.inr (bv32_lit_odd hch_u30)⟩
                                              · ftactic =>
                                                  exact ⟨rfl, Or.inl (bv32_lit_even hch_u30)⟩)
                                    · intro J2 hJ2
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => rfl
                                        · ftactic => rfl)
                              · intro J1 hJ1
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => rfl
                                  · ftactic => rfl
                                  · ftactic => rfl
                                  · ftactic => rfl)
                        · intro J0 hJ0
                          sym =>
                            fsteps_nogrp
                            · ftactic => (
                                refine wp_join_state (ts := [i8]) (fun x : BitVec 8 => (x, ()))
                                  MemEq ?_ ?_
                                · intro J0a da m3 hm3
                                  subst m3
                                  rw [Blocks.get_here]
                                  sym =>
                                    fsteps_nogrp
                                    ftactic => rfl
                                · intro J0a hJ0a
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => rfl
                                    · ftactic => (
                                        refine wp_join_state (ts := [i8])
                                          (fun x : BitVec 8 => (x, ())) MemEq ?_ ?_
                                        · intro J0b db m3 hm3
                                          subst m3
                                          rw [Blocks.get_here]
                                          sym =>
                                            fsteps_nogrp
                                            ftactic => rfl
                                        · intro J0b hJ0b
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic => rfl
                                            · ftactic => rfl))
                            · ftactic => rfl))
          · intro Jch hJch
            sym =>
              fsteps_nogrp
              · ftactic => (
                  have hb1 : DenseHdrBounds h1 :=
                    denseHdrBounds_congr_scratch hb h1_core.cfg h1_core.cur_vars h1_core.arena_len
                      h1_core.wlen h1_core.trail_end h1_core.propagated
                  refine wp_call_of_spec _ _ ?_
                  dsimp only [LeanQbe.T.vals, Arg.val]
                  apply hNext
                  have hcv_max1 : h1.cur_vars.toNat ≤ h1.max_vars.toNat := hb1.cur_vars_le
                  have hnext_ok : NextDecVarOk h1 vs1 :=
                    { cur_vars_lt := Nat.lt_of_le_of_lt hcv_max1
                        (Nat.lt_trans hb1.max_vars_lt (by decide))
                      values_le := by
                        have := hlen1 .values (by decide)
                        change vs1.values.length = 2 * h1.max_vars.toNat at this; omega
                      flags_le := by
                        have := hlen1 .flags (by decide)
                        change vs1.flags.length = h1.max_vars.toNat at this; omega
                      heap_le := by
                        have := hlen1 .heap (by decide)
                        change vs1.heap.length = h1.max_vars.toNat at this; omega
                      pos_le := by
                        have := hlen1 .pos (by decide)
                        change vs1.pos.length = h1.max_vars.toNat at this; omega
                      score_le := by
                        have := hlen1 .score (by decide)
                        change vs1.score.length = h1.max_vars.toNat at this; omega
                      q_prev_le := by
                        have := hlen1 .q_prev (by decide)
                        change vs1.q_prev.length = h1.max_vars.toNat at this; omega
                      q_stamp_le := by
                        have := hlen1 .q_stamp (by decide)
                        change vs1.q_stamp.length = h1.max_vars.toNat at this; omega }
                  refine ⟨h1, vs1, F1, R, hnext_ok, hlen1, hInv1, hm1_full, ?_⟩
                  intro h2 vs2 chosen F2 m2 h12_core h2_ph hlen2 h12_arrs h2_vp hch hInv2 hm2_full
                  sym =>
                    fsteps_nogrp
                    ftactic => exact ⟨h2, vs2, F2, h12_core, h2_ph, hlen2, h12_arrs, h2_vp,
                      by
                        rcases hch with rfl | ⟨hlt, hval⟩
                        · exact Or.inl rfl
                        · exact Or.inr ⟨h1_core.cur_vars ▸ hlt, hvs1_core.values ▸ hval⟩,
                      hInv2, hm2_full⟩)
              · ftactic => (
                  refine ⟨h1, vs1, F1, CoreHdrEq.refl h1, hNextRefl h1, hlen1,
                    CoreArrsEq.refl vs1, hNextVsRefl vs1, ?_, hInv1, hm1_full⟩
                  right
                  rcases hrand1 with rfl | ⟨hlt, _, hv⟩
                  · exact absurd rfl (by assumption)
                  · exact ⟨hlt, hv⟩))
  · intro Jrand hJrand
    sym =>
      fsteps_nogrp
      · ftactic => (
          refine wp_call_of_spec _ _ ?_
          dsimp only [LeanQbe.T.vals, Arg.val]
          apply hRand
          have hvl : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
          have hfl : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
          have hcv_max : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.cur_vars_le
          have hrand_ok : RandecOk h vs :=
            ⟨Nat.lt_of_le_of_lt hb.cur_vars_le (Nat.lt_trans hb.max_vars_lt (by decide)),
             by omega, by omega, hlen .glue_used (by decide)⟩
          refine ⟨h, vs, F, R, hrand_ok, hlen, hInv, hm, ?_⟩
          intro h1 vs1 ch0 F1 m1 h1_core h1_ph hlen1 hvs1_core hvs1_p hgu1_pre hrand1 hInv1
            hm1_full
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hJrand ⟨ch0, h1, vs1, F1⟩ m1
                ⟨h1_core, h1_ph, hlen1, hvs1_core, hvs1_p, hgu1_pre, hrand1, hInv1, hm1_full⟩)
      · ftactic =>
          exact hJrand ⟨18446744073709551615#64, h, vs, F⟩ m
            ⟨CoreHdrEq.refl h, hRandRefl h, hlen, CoreArrsEq.refl vs, hRandVsRefl vs,
             fun _ _ => rfl, Or.inl rfl, hInv, hm⟩
      · ftactic =>
          exact hJrand ⟨18446744073709551615#64, h, vs, F⟩ m
            ⟨CoreHdrEq.refl h, hRandRefl h, hlen, CoreArrsEq.refl vs, hRandVsRefl vs,
             fun _ _ => rfl, Or.inl rfl, hInv, hm⟩

/-- Soundness proof of `kissat_decide_core` against `decideCoreSpec`. -/
public theorem kissat_decide_core_wp (Γ : Env)
    (hRand : Γ.Has "kissat_next_random_decision" randecVarSpec)
    (hNext : Γ.Has "kissat_next_decision_variable" nextDecVarSpec)
    (hAssign : Γ.Has "kissat_assign" assignSpec) :
    ∀ xs m Q X, decideCoreSpec xs m Q X → Func.wp Γ kissat_decide_core_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, R, hb, hlen, hw, hfd, hm, hQ⟩
  refine kissat_decide_core_wp_framed
    (fun h h' => ∃ rng', h' = h.set_rng_state rng')
    (fun h h' => ∃ hl' qsi' qss', h' = nextDecVarHdr h hl' qsi' qss')
    (fun vs vs' => ∃ gu', vs' = { vs with glue_used := gu' })
    (fun vs vs' => ∃ hp' ps', vs' = { vs with heap := hp', pos := ps' } ∧
      hp'.length = vs.heap.length ∧ ps'.length = vs.pos.length)
    DecideSmallOut
    (fun _ _ _ F => F = emp) (fun _ _ _ F => F = emp)
    (fun h => ⟨h.rng_state, by cases h; rfl⟩)
    (fun vs => ⟨vs.glue_used, by cases vs; rfl⟩)
    (fun h => ⟨h.heap_len, h.q_search_idx, h.q_search_stamp, (nextDecVarHdr_self h).symm⟩)
    (fun vs => ⟨vs.heap, vs.pos, by cases vs; rfl, rfl, rfl⟩)
    (fun h vs h1 vs1 h2 vs2 _ hR _ hVR hgu1 _ hN _ hVN => by
      rcases hR with ⟨rng1, rfl⟩; rcases hVR with ⟨gu1, rfl⟩
      rcases hN with ⟨hl2, qsi2, qss2, rfl⟩; rcases hVN with ⟨hp2, ps2, rfl, _, _⟩
      exact ⟨h2_decideHdr_eq h rng1 hl2 qsi2 qss2,
       fun a ha => by cases a <;> first | exact absurd ha (by decide) | rfl,
       ⟨rfl, rfl, rfl, rfl⟩,
       by simpa only using hgu1⟩)
    (fun h vs h1 vs1 h2 vs2 flags' unass' phases' _ hR _ hVR hgu1 _ hN _ hVN _ _ lit => by
      rcases hR with ⟨rng1, rfl⟩; rcases hVR with ⟨gu1, rfl⟩
      rcases hN with ⟨hl2, qsi2, qss2, rfl⟩; rcases hVN with ⟨hp2, ps2, rfl, _, _⟩
      exact ⟨h4_decideHdr_eq h rng1 hl2 qsi2 qss2 unass',
       fun a ha => by cases a <;> first | exact absurd ha (by decide) | rfl,
       ⟨rfl, rfl, rfl, rfl⟩,
       by simpa only using hgu1⟩)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ rfl => rfl)
    Γ (dcRand_of_small hRand) (dcNext_of_small hNext) (dcAssign_of_small hAssign)
    (hp, ()) m Q X
    ⟨F0, F_cur, h, vs, emp, R, hb, hlen, hw, hfd, rfl, by framecalc,
      fun r h' vs' F' m' hpst ⟨hh', hun', hro', hgu'⟩ hF hm' => by
        subst hF
        exact hQ r h' vs' m'
          ⟨hh', hpst.bounds, hpst.lens_ok, hun', hro', hgu', hpst.witness, hpst.frame_dec_ok,
            hpst.ret_cases,
            fun h0 => ⟨(hpst.on_0 h0).2.2.2.2.2.2.2.1, (hpst.on_0 h0).2.2.2.2.2.2.2.2⟩,
            fun h1 => ⟨(hpst.on_1 h1).2.2.2.2.2.2.2.1, (hpst.on_1 h1).2.2.2.2.2.2.2.2⟩⟩
          (by framecalc)⟩

end LeanQbe.T.Examples.Kissat.Proofs.Decide
