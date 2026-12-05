/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Restart.Base
public import LeanQbe.T.Examples.Kissat.Spec.Decide.Base
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.MemLemmas

/-!
# Pure & Spatial Helpers for `Proofs.Restart` (`Proofs.Restart.Basic`)

Footprint containment / nodup lemmas, `FullHdr` transition lemmas (`restartingHdr`,
`restartHdr`, `backtrackHdr`, `SwitchModeHdrMod`), and `glue_used` slot-update preservation
for `Proofs.Restart.*` (`0` `Proof.*` imports, `0` `FullMem`, `0` `public section`,
`set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Restart

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Decide
open LeanQbe.T.Examples.Kissat.Spec.Restart

/-! ## 1. `ArrSet` Footprint Subset, Nodup & `ArrVals` Helpers -/

public theorem restartArrs_nodup : restartArrs.Nodup := by decide

public theorem switchModeArrs_nodup : switchModeArrs.Nodup := by decide

public theorem randecArrs_sub_restart : randecArrs ⊆ restartArrs := by decide

public theorem nextDecVarArrs_sub_restart : nextDecVarArrs ⊆ restartArrs := by decide

/-- Exact `13`-array footprint of `kissat_backtrack` (`restartArrs` minus
`[.frame_dec, .q_prev, .glue_used]`). -/
@[expose] public def backtrackArrays : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .frame_trail,
   .phases_target, .phases_best, .heap, .pos, .score, .q_stamp]

public theorem backtrackArrays_nodup : backtrackArrays.Nodup := by decide

public theorem backtrackArrays_sub_restart : backtrackArrays ⊆ restartArrs := by decide

/-- Exact `3`-array VSIDS heap footprint (`[.heap, .pos, .score]`). -/
@[expose] public def heapArrs : List ArrayFieldTag := [.heap, .pos, .score]

public theorem heapArrs_nodup : heapArrs.Nodup := by decide

public theorem heapArrs_sub_switch : heapArrs ⊆ switchModeArrs := by decide

/-- Exact `1`-array extension-table footprint (`[.glue_used]`). -/
@[expose] public def extArrs : List ArrayFieldTag := [.glue_used]

public theorem extArrs_nodup : extArrs.Nodup := by decide

public theorem extArrs_sub_switch : extArrs ⊆ switchModeArrs := by decide

public theorem guPres_refl (gu : List (BitVec 32)) : GuPrefixPres gu gu :=
  fun _ _ => rfl

public theorem guPres_trans {a b c : List (BitVec 32)}
    (hab : GuPrefixPres a b) (hbc : GuPrefixPres b c) : GuPrefixPres a c :=
  fun j hj => (hbc j hj).trans (hab j hj)

public theorem gu_set64_upd {gu : List (BitVec 32)} (hgu : gu.length = 64)
    {idx : BitVec 64} {val : BitVec 64} (h36 : 36 ≤ idx.toNat) (h63 : idx.toNat < 63) :
    let gu' := if idx.toNat < 63 then extSet64List gu idx.toNat val else gu
    gu'.length = 64 ∧ GuPrefixPres gu gu' := by
  dsimp only
  simp only [h63, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · unfold extSet64List
    rw [List.length_set, List.length_set, hgu]
  · intro j hj
    unfold extSet64List
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]

public theorem bv64_add1_toNat {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

public theorem denseHdrBounds_congr_scratch {h h' : FullHdr} (hb : DenseHdrBounds h)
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

public theorem coreWitness_congr_scratch {F0 : CNF Nat} {F_cur : List (List Nat)}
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
    cur_level_le := by rw [hcl, hte]; exact hw.cur_level_le
    trail_lits_lt := fun i hi => by rw [hte] at hi; rw [hcv, htrl]; exact hw.trail_lits_lt i hi
    trail_vars_nodup := fun i j hi hj => by
      rw [hte] at hi hj; rw [htrl]; exact hw.trail_vars_nodup i j hi hj
    vals_domain := fun l hl => by rw [hcv] at hl; rw [hvals]; exact hw.vals_domain l hl
    vals_neg_iff := fun l hl => by
      rw [hcv] at hl; rw [hvals]; exact hw.vals_neg_iff l hl
    trail_vals_true := fun i hi => by
      rw [hte] at hi; rw [hvals, htrl]; exact hw.trail_vals_true i hi
    vals_pos_on_trail := fun l hl h1 hpos => by
      rw [hcv] at hl; rw [hvals] at h1; rw [hlvl] at hpos; rw [hte, htrl]
      exact hw.vals_pos_on_trail l hl h1 hpos
    vals_lvl_le := fun l hl h1 => by
      rw [hcv] at hl; rw [hvals] at h1; rw [hcl, hlvl]; exact hw.vals_lvl_le l hl h1
    dec_earliest := fun i j hi hj => by
      rw [hte] at hi hj; rw [htrl, hlvl, hrsn]; exact hw.dec_earliest i j hi hj
    levels_inhabited := fun L h1 h2 => by
      rw [hcl] at h2; rw [hte, htrl, hlvl]; exact hw.levels_inhabited L h1 h2
    vals_level0_sound := fun l hl h1 hl0 => by
      rw [hcv] at hl; rw [hvals] at h1; rw [hlvl] at hl0; exact hw.vals_level0_sound l hl h1 hl0
    trail_pos_inv := fun i hi => by
      rw [hte] at hi; rw [htrl, htp]; exact hw.trail_pos_inv i hi
    vals_level0_rsn_none := fun l hl h1 hl0 => by
      rw [hcv] at hl; rw [hvals] at h1; rw [hlvl] at hl0; rw [hrsn]
      exact hw.vals_level0_rsn_none l hl h1 hl0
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
      rw [hte] at hidx; rw [htrl, hrsn, har]; exact hw.reason_lit_mem idx hidx
    srch_ok := by rw [hal, har]; exact hw.srch_ok }

/-! ## 2. `restartingHdr`, `restartHdr`, and `backtrackHdr` Transitions -/

public theorem restartingHdr_self (h : FullHdr) :
    restartingHdr h h.rel_trigger h.restart_limit = h := by
  cases h; rfl

public theorem restartingHdr_set_rt (h : FullHdr) (rt' : BitVec 64) :
    h.set_rel_trigger rt' = restartingHdr h rt' h.restart_limit := by
  cases h; rfl

public theorem restartingHdr_set_rl (h : FullHdr) (rl' : BitVec 64) :
    h.set_restart_limit rl' = restartingHdr h h.rel_trigger rl' := by
  cases h; rfl

/-- Exact `FullHdr` transition of `kissat_backtrack(h, lvl)`. -/
@[expose] public noncomputable def backtrackHdr (h : FullHdr)
    (hl qsi qss te prop cl unass ta ba : BitVec 64) : FullHdr :=
  ((((((((h.set_heap_len hl).set_q_search_idx qsi).set_q_search_stamp qss).set_trail_end
    te).set_propagated prop).set_cur_level cl).set_unassigned unass).set_target_assigned
      ta).set_best_assigned ba

public theorem nextDecVarHdr_self (h : FullHdr) :
    nextDecVarHdr h h.heap_len h.q_search_idx h.q_search_stamp = h := by
  cases h; rfl

public theorem restartHdr_after_backtrack (h : FullHdr)
    (rst rng hl0 qsi0 qss0 hl qsi qss te prop cl unass ta ba : BitVec 64) :
    backtrackHdr (nextDecVarHdr ((h.set_restarts rst).set_rng_state rng) hl0 qsi0 qss0)
      hl qsi qss te prop cl unass ta ba =
      restartHdr h rst rng hl qsi qss te prop cl unass ta ba := by
  cases h; rfl

/-! ## 3. `switchModeHdr` Existential Frame Helpers -/

/-- Exact `20`-field header transition witness for `kissat_switch_search_mode`. -/
@[expose] public def SwitchModeHdrMod (h h' : FullHdr) : Prop :=
  ∃ st mtl mcl mst rw ru rv rt hl qsi qss sw mc rl fb fe sb se t1 t2,
    h' = switchModeHdr h st mtl mcl mst rw ru rv rt hl qsi qss sw mc rl fb fe sb se t1 t2

public theorem switchModeHdrMod_refl (h : FullHdr) : SwitchModeHdrMod h h :=
  ⟨h.stable, h.mode_tick_lim, h.mode_confl_lim, h.mode_saved_ticks, h.rel_wait, h.rel_u,
    h.rel_v, h.rel_trigger, h.heap_len, h.q_search_idx, h.q_search_stamp, h.switched,
    h.mode_count, h.restart_limit, h.ema_fast_biased, h.ema_fast_exp, h.ema_slow_biased,
    h.ema_slow_exp, h.tier1, h.tier2, by cases h; rfl⟩

public theorem switchModeHdrMod_to_post {h h' : FullHdr} (hm : SwitchModeHdrMod h h') :
    h' = switchModeHdr h h'.stable h'.mode_tick_lim h'.mode_confl_lim h'.mode_saved_ticks
      h'.rel_wait h'.rel_u h'.rel_v h'.rel_trigger h'.heap_len h'.q_search_idx h'.q_search_stamp
      h'.switched h'.mode_count h'.restart_limit h'.ema_fast_biased h'.ema_fast_exp
      h'.ema_slow_biased h'.ema_slow_exp h'.tier1 h'.tier2 := by
  rcases hm with ⟨st, mtl, mcl, mst, rw, ru, rv, rt, hl, qsi, qss, sw, mc, rl, fb, fe, sb, se,
    t1, t2, rfl⟩
  cases h; rfl

public theorem switchModeHdrMod_cfgEq {h h' : FullHdr} (hm : SwitchModeHdrMod h h') :
    h.CfgEq h' := by
  rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  rfl

public theorem switchModeHdrMod_cur_vars {h h' : FullHdr} (hm : SwitchModeHdrMod h h') :
    h'.cur_vars = h.cur_vars := by
  rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  rfl

public theorem switchModeHdrMod_set_stable {h h' : FullHdr} (hm : SwitchModeHdrMod h h')
    (v : BitVec 64) : SwitchModeHdrMod h (h'.set_stable v) := by
  rcases hm with ⟨st, mtl, mcl, mst, rw, ru, rv, rt, hl, qsi, qss, sw, mc, rl, fb, fe, sb, se,
    t1, t2, rfl⟩
  exact ⟨v, mtl, mcl, mst, rw, ru, rv, rt, hl, qsi, qss, sw, mc, rl, fb, fe, sb, se, t1, t2,
    by cases h; rfl⟩

public theorem switchModeHdrMod_set_mode_tick_lim {h h' : FullHdr} (hm : SwitchModeHdrMod h h')
    (v : BitVec 64) : SwitchModeHdrMod h (h'.set_mode_tick_lim v) := by
  rcases hm with ⟨st, mtl, mcl, mst, rw, ru, rv, rt, hl, qsi, qss, sw, mc, rl, fb, fe, sb, se,
    t1, t2, rfl⟩
  exact ⟨st, v, mcl, mst, rw, ru, rv, rt, hl, qsi, qss, sw, mc, rl, fb, fe, sb, se, t1, t2,
    by cases h; rfl⟩

public theorem switchModeHdrMod_set_mode_confl_lim {h h' : FullHdr} (hm : SwitchModeHdrMod h h')
    (v : BitVec 64) : SwitchModeHdrMod h (h'.set_mode_confl_lim v) := by
  rcases hm with ⟨st, mtl, mcl, mst, rw, ru, rv, rt, hl, qsi, qss, sw, mc, rl, fb, fe, sb, se,
    t1, t2, rfl⟩
  exact ⟨st, mtl, v, mst, rw, ru, rv, rt, hl, qsi, qss, sw, mc, rl, fb, fe, sb, se, t1, t2,
    by cases h; rfl⟩

public theorem switchModeHdrMod_set_mode_saved_ticks {h h' : FullHdr}
    (hm : SwitchModeHdrMod h h') (v : BitVec 64) :
    SwitchModeHdrMod h (h'.set_mode_saved_ticks v) := by
  rcases hm with ⟨st, mtl, mcl, mst, rw, ru, rv, rt, hl, qsi, qss, sw, mc, rl, fb, fe, sb, se,
    t1, t2, rfl⟩
  exact ⟨st, mtl, mcl, v, rw, ru, rv, rt, hl, qsi, qss, sw, mc, rl, fb, fe, sb, se, t1, t2,
    by cases h; rfl⟩

public theorem switchModeHdrMod_set_rel_wait {h h' : FullHdr} (hm : SwitchModeHdrMod h h')
    (v : BitVec 64) : SwitchModeHdrMod h (h'.set_rel_wait v) := by
  rcases hm with ⟨st, mtl, mcl, mst, rw, ru, rv, rt, hl, qsi, qss, sw, mc, rl, fb, fe, sb, se,
    t1, t2, rfl⟩
  exact ⟨st, mtl, mcl, mst, v, ru, rv, rt, hl, qsi, qss, sw, mc, rl, fb, fe, sb, se, t1, t2,
    by cases h; rfl⟩

public theorem switchModeHdrMod_set_rel_u {h h' : FullHdr} (hm : SwitchModeHdrMod h h')
    (v : BitVec 64) : SwitchModeHdrMod h (h'.set_rel_u v) := by
  rcases hm with ⟨st, mtl, mcl, mst, rw, ru, rv, rt, hl, qsi, qss, sw, mc, rl, fb, fe, sb, se,
    t1, t2, rfl⟩
  exact ⟨st, mtl, mcl, mst, rw, v, rv, rt, hl, qsi, qss, sw, mc, rl, fb, fe, sb, se, t1, t2,
    by cases h; rfl⟩

public theorem switchModeHdrMod_set_rel_v {h h' : FullHdr} (hm : SwitchModeHdrMod h h')
    (v : BitVec 64) : SwitchModeHdrMod h (h'.set_rel_v v) := by
  rcases hm with ⟨st, mtl, mcl, mst, rw, ru, rv, rt, hl, qsi, qss, sw, mc, rl, fb, fe, sb, se,
    t1, t2, rfl⟩
  exact ⟨st, mtl, mcl, mst, rw, ru, v, rt, hl, qsi, qss, sw, mc, rl, fb, fe, sb, se, t1, t2,
    by cases h; rfl⟩

public theorem switchModeHdrMod_set_rel_trigger {h h' : FullHdr} (hm : SwitchModeHdrMod h h')
    (v : BitVec 64) : SwitchModeHdrMod h (h'.set_rel_trigger v) := by
  rcases hm with ⟨st, mtl, mcl, mst, rw, ru, rv, rt, hl, qsi, qss, sw, mc, rl, fb, fe, sb, se,
    t1, t2, rfl⟩
  exact ⟨st, mtl, mcl, mst, rw, ru, rv, v, hl, qsi, qss, sw, mc, rl, fb, fe, sb, se, t1, t2,
    by cases h; rfl⟩

public theorem switchModeHdrMod_set_heap_len {h h' : FullHdr} (hm : SwitchModeHdrMod h h')
    (v : BitVec 64) : SwitchModeHdrMod h (h'.set_heap_len v) := by
  rcases hm with ⟨st, mtl, mcl, mst, rw, ru, rv, rt, hl, qsi, qss, sw, mc, rl, fb, fe, sb, se,
    t1, t2, rfl⟩
  exact ⟨st, mtl, mcl, mst, rw, ru, rv, rt, v, qsi, qss, sw, mc, rl, fb, fe, sb, se, t1, t2,
    by cases h; rfl⟩

public theorem switchModeHdrMod_set_q_search_idx {h h' : FullHdr} (hm : SwitchModeHdrMod h h')
    (v : BitVec 64) : SwitchModeHdrMod h (h'.set_q_search_idx v) := by
  rcases hm with ⟨st, mtl, mcl, mst, rw, ru, rv, rt, hl, qsi, qss, sw, mc, rl, fb, fe, sb, se,
    t1, t2, rfl⟩
  exact ⟨st, mtl, mcl, mst, rw, ru, rv, rt, hl, v, qss, sw, mc, rl, fb, fe, sb, se, t1, t2,
    by cases h; rfl⟩

public theorem switchModeHdrMod_set_q_search_stamp {h h' : FullHdr} (hm : SwitchModeHdrMod h h')
    (v : BitVec 64) : SwitchModeHdrMod h (h'.set_q_search_stamp v) := by
  rcases hm with ⟨st, mtl, mcl, mst, rw, ru, rv, rt, hl, qsi, qss, sw, mc, rl, fb, fe, sb, se,
    t1, t2, rfl⟩
  exact ⟨st, mtl, mcl, mst, rw, ru, rv, rt, hl, qsi, v, sw, mc, rl, fb, fe, sb, se, t1, t2,
    by cases h; rfl⟩

public theorem switchModeHdrMod_set_switched {h h' : FullHdr} (hm : SwitchModeHdrMod h h')
    (v : BitVec 64) : SwitchModeHdrMod h (h'.set_switched v) := by
  rcases hm with ⟨st, mtl, mcl, mst, rw, ru, rv, rt, hl, qsi, qss, sw, mc, rl, fb, fe, sb, se,
    t1, t2, rfl⟩
  exact ⟨st, mtl, mcl, mst, rw, ru, rv, rt, hl, qsi, qss, v, mc, rl, fb, fe, sb, se, t1, t2,
    by cases h; rfl⟩

public theorem switchModeHdrMod_set_mode_count {h h' : FullHdr} (hm : SwitchModeHdrMod h h')
    (v : BitVec 64) : SwitchModeHdrMod h (h'.set_mode_count v) := by
  rcases hm with ⟨st, mtl, mcl, mst, rw, ru, rv, rt, hl, qsi, qss, sw, mc, rl, fb, fe, sb, se,
    t1, t2, rfl⟩
  exact ⟨st, mtl, mcl, mst, rw, ru, rv, rt, hl, qsi, qss, sw, v, rl, fb, fe, sb, se, t1, t2,
    by cases h; rfl⟩

public theorem switchModeHdrMod_set_restart_limit {h h' : FullHdr} (hm : SwitchModeHdrMod h h')
    (v : BitVec 64) : SwitchModeHdrMod h (h'.set_restart_limit v) := by
  rcases hm with ⟨st, mtl, mcl, mst, rw, ru, rv, rt, hl, qsi, qss, sw, mc, rl, fb, fe, sb, se,
    t1, t2, rfl⟩
  exact ⟨st, mtl, mcl, mst, rw, ru, rv, rt, hl, qsi, qss, sw, mc, v, fb, fe, sb, se, t1, t2,
    by cases h; rfl⟩

public theorem switchModeHdrMod_set_tier12 {h h' : FullHdr} (hm : SwitchModeHdrMod h h')
    (t1' t2' : BitVec 64) : SwitchModeHdrMod h ((h'.set_tier1 t1').set_tier2 t2') := by
  rcases hm with ⟨st, mtl, mcl, mst, rw, ru, rv, rt, hl, qsi, qss, sw, mc, rl, fb, fe, sb, se,
    _t1, _t2, rfl⟩
  exact ⟨st, mtl, mcl, mst, rw, ru, rv, rt, hl, qsi, qss, sw, mc, rl, fb, fe, sb, se, t1', t2',
    by cases h; rfl⟩

public theorem switchModeHdrMod_swapAverages {h h' : FullHdr} (hm : SwitchModeHdrMod h h')
    (st' fb' fe' sb' se' : BitVec 64) :
    SwitchModeHdrMod h
      (((((h'.set_stable st').set_ema_fast_biased fb').set_ema_fast_exp
        fe').set_ema_slow_biased sb').set_ema_slow_exp se') := by
  rcases hm with ⟨st, mtl, mcl, mst, rw, ru, rv, rt, hl, qsi, qss, sw, mc, rl, fb, fe, sb, se,
    t1, t2, rfl⟩
  exact ⟨st', mtl, mcl, mst, rw, ru, rv, rt, hl, qsi, qss, sw, mc, rl, fb', fe', sb', se',
    t1, t2, by cases h; rfl⟩

end LeanQbe.T.Examples.Kissat.Proofs.Restart
