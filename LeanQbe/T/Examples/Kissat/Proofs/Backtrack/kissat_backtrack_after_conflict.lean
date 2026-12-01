/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.Base
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_update_target_and_best_phases
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack_without_updating_phases
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack_after_conflict
public import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.Basic
public import LeanQbe.T.Examples.Kissat.Src.Backtrack
public import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.Deps
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness Proof for `kissat_backtrack_after_conflict`

(`Proofs/Backtrack/kissat_backtrack_after_conflict.lean`, `set_option framecalc.check true`,
`0` `Proof.*` imports, `0` `FullMem`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Backtrack

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC ProofUtil
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Src.Backtrack

private theorem sp_fields (h : FullHdr) :
    (savePhasesHdrSet h).cur_vars = h.cur_vars ∧
    (savePhasesHdrSet h).max_vars = h.max_vars ∧
    (savePhasesHdrSet h).trail_end = h.trail_end ∧
    (savePhasesHdrSet h).cur_level = h.cur_level ∧
    (savePhasesHdrSet h).heap_len = h.heap_len ∧
    (savePhasesHdrSet h).q_search_idx = h.q_search_idx ∧
    (savePhasesHdrSet h).q_search_stamp = h.q_search_stamp ∧
    (savePhasesHdrSet h).stable = h.stable ∧
    (savePhasesHdrSet h).probing = h.probing := by
  by_cases h1 : h.probing ≠ 0#64 ∨ h.stable = 0#64
  · simp [savePhasesHdrSet, h1]
  · simp only [savePhasesHdrSet, h1, ↓reduceIte]
    by_cases h2 : h.target_assigned.toNat < (savePhasesAssigned h).toNat <;>
      by_cases h3 : h.best_assigned.toNat < (savePhasesAssigned h).toNat <;>
      simp [h2, h3, FullHdr.set_target_assigned, FullHdr.set_best_assigned]

private theorem btTrailInv_of_fields {h1 h2 : FullHdr} {vals : List (BitVec 8)}
    {lvl trl tpos ftrl : List (BitVec 32)}
    (hcv : h1.cur_vars = h2.cur_vars) (hte : h1.trail_end = h2.trail_end)
    (hcl : h1.cur_level = h2.cur_level)
    (inv : BacktrackTrailInv h1 vals lvl trl tpos ftrl) :
    BacktrackTrailInv h2 vals lvl trl tpos ftrl :=
  ⟨by rw [← hte, ← hcv]; exact inv.trail_lits_lt,
   by rw [← hte]; exact inv.trail_vars_nodup,
   by rw [← hcv]; exact inv.vals_domain,
   by rw [← hcv, ← hte]; exact inv.vals_true_iff,
   by rw [← hcv, ← hte]; exact inv.vals_false_iff,
   by rw [← hte, ← hcl]; exact inv.lvl_le,
   by rw [← hte]; exact inv.trail_pos_inv,
   by rw [← hcl, ← hte]; exact inv.frame_trail_lt,
   by rw [← hcl]; exact inv.frame_trail_mono,
   by rw [← hcl]; exact inv.frame_trail_before_lt⟩

private theorem btMem_hdr_congr {p : BitVec 64} {h1 h2 : FullHdr} (hcfg : h1.cfg = h2.cfg)
    {vals ptgt pbst : List (BitVec 8)} {fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32)}
    {sc : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h1.toBytes.At p) ⋆ (array (t := i8) h2.values vals ⋆
      (array (t := i8) h2.phases_target ptgt ⋆ (array (t := i8) h2.phases_best pbst ⋆
      (array (t := i32) h2.flags fl ⋆ (array (t := i32) h2.level lvl ⋆
      (array (t := i32) h2.reason rsns ⋆ (array (t := i32) h2.trail trl ⋆
      (array (t := i32) h2.trail_pos tpos ⋆ (array (t := i32) h2.q_stamp qs ⋆
      (array (t := i32) h2.frame_trail ftrl ⋆ (array (t := i32) h2.heap hp ⋆
      (array (t := i32) h2.pos ps ⋆ (array64 h2.score sc ⋆ R)))))))))))))) m) :
    (BacktrackMem p h1 vals ptgt pbst fl lvl rsns trl tpos qs ftrl hp ps sc ⋆ R) m := by
  have hv := congrArg FullHdrCfg.values hcfg
  have hpt := congrArg FullHdrCfg.phases_target hcfg
  have hpb := congrArg FullHdrCfg.phases_best hcfg
  have hfl := congrArg FullHdrCfg.flags hcfg
  have hlv := congrArg FullHdrCfg.level hcfg
  have hrs := congrArg FullHdrCfg.reason hcfg
  have htr := congrArg FullHdrCfg.trail hcfg
  have htp := congrArg FullHdrCfg.trail_pos hcfg
  have hqs := congrArg FullHdrCfg.q_stamp hcfg
  have hft := congrArg FullHdrCfg.frame_trail hcfg
  have hhp := congrArg FullHdrCfg.heap hcfg
  have hps := congrArg FullHdrCfg.pos hcfg
  have hsc := congrArg FullHdrCfg.score hcfg
  dsimp only [FullHdr.cfg] at hv hpt hpb hfl hlv hrs htr htp hqs hft hhp hps hsc
  unfold BacktrackMem
  dsimp only [FullHdr.At]
  rw [hv, hpt, hpb, hfl, hlv, hrs, htr, htp, hqs, hft, hhp, hps, hsc]
  exact sep_ac hm

private theorem rawHdr_cur_vars (h : FullHdr) (hl unass qsi qss te prop cl : BitVec 64) :
    (backtrackRawHdrSet h hl unass qsi qss te prop cl).cur_vars = h.cur_vars := by
  cases h; rfl

private theorem rawHdr_trail_end (h : FullHdr) (hl unass qsi qss te prop cl : BitVec 64) :
    (backtrackRawHdrSet h hl unass qsi qss te prop cl).trail_end = te := by
  cases h; rfl

private theorem rawHdr_cur_level (h : FullHdr) (hl unass qsi qss te prop cl : BitVec 64) :
    (backtrackRawHdrSet h hl unass qsi qss te prop cl).cur_level = cl := by
  cases h; rfl

private theorem set_prob_cur_vars (h : FullHdr) (x : BitVec 64) :
    (h.set_probing x).cur_vars = h.cur_vars := by cases h; rfl
private theorem set_prob_max_vars (h : FullHdr) (x : BitVec 64) :
    (h.set_probing x).max_vars = h.max_vars := by cases h; rfl
private theorem set_prob_trail_end (h : FullHdr) (x : BitVec 64) :
    (h.set_probing x).trail_end = h.trail_end := by cases h; rfl
private theorem set_prob_cur_level (h : FullHdr) (x : BitVec 64) :
    (h.set_probing x).cur_level = h.cur_level := by cases h; rfl
private theorem set_prob_heap_len (h : FullHdr) (x : BitVec 64) :
    (h.set_probing x).heap_len = h.heap_len := by cases h; rfl
private theorem set_prob_qsi (h : FullHdr) (x : BitVec 64) :
    (h.set_probing x).q_search_idx = h.q_search_idx := by cases h; rfl
private theorem set_prob_qss (h : FullHdr) (x : BitVec 64) :
    (h.set_probing x).q_search_stamp = h.q_search_stamp := by cases h; rfl
private theorem set_prob_stable (h : FullHdr) (x : BitVec 64) :
    (h.set_probing x).stable = h.stable := by cases h; rfl
private theorem set_prob_unassigned (h : FullHdr) (x : BitVec 64) :
    (h.set_probing x).unassigned = h.unassigned := by cases h; rfl
private theorem set_prob_propagated (h : FullHdr) (x : BitVec 64) :
    (h.set_probing x).propagated = h.propagated := by cases h; rfl

private theorem btOk_raw_prob1 {h : FullHdr} {vals ptgt pbst : List (BitVec 8)}
    {fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32)} {sc : List (BitVec 64)}
    {target_lvl lvl' : BitVec 64}
    (hok : BacktrackOk h vals ptgt pbst fl lvl rsns trl tpos qs ftrl hp ps sc target_lvl)
    (hlvl : lvl'.toNat < h.cur_level.toNat → lvl'.toNat < h.max_vars.toNat) :
    BacktrackRawOk (h.set_probing 1#64) vals fl lvl rsns trl tpos qs ftrl hp ps sc lvl' :=
  ⟨hok.cur_vars_le, hok.max_vars_lt, hok.trail_end_le,
    fun hlt => ⟨hlvl hlt, Nat.lt_of_lt_of_le (Nat.add_lt_add_right (hlvl hlt) 1) hok.ftrl_len⟩,
    hok.vals_len, hok.fl_len, hok.lvl_len, hok.rsns_len, hok.trl_len, hok.tpos_len,
    hok.qs_len, hok.hp_len, hok.ps_len, hok.sc_len⟩

private theorem btOk_raw_sp_prob1 {h : FullHdr} {vals ptgt pbst : List (BitVec 8)}
    {fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32)} {sc : List (BitVec 64)}
    {target_lvl : BitVec 64}
    (hok : BacktrackOk h vals ptgt pbst fl lvl rsns trl tpos qs ftrl hp ps sc target_lvl) :
    BacktrackRawOk ((savePhasesHdrSet h).set_probing 1#64) vals fl lvl rsns trl tpos qs ftrl
      hp ps sc target_lvl := by
  have hs := sp_fields h
  refine ⟨by rw [set_prob_cur_vars, set_prob_max_vars, hs.1, hs.2.1]; exact hok.cur_vars_le,
    by rw [set_prob_max_vars, hs.2.1]; exact hok.max_vars_lt,
    by rw [set_prob_trail_end, set_prob_cur_vars, hs.2.2.1, hs.1]; exact hok.trail_end_le,
    fun hlt => ?_,
    by rw [set_prob_cur_vars, hs.1]; exact hok.vals_len,
    by rw [set_prob_cur_vars, hs.1]; exact hok.fl_len,
    by rw [set_prob_cur_vars, hs.1]; exact hok.lvl_len,
    by rw [set_prob_cur_vars, hs.1]; exact hok.rsns_len,
    by rw [set_prob_cur_vars, hs.1]; exact hok.trl_len,
    by rw [set_prob_cur_vars, hs.1]; exact hok.tpos_len,
    by rw [set_prob_cur_vars, hs.1]; exact hok.qs_len,
    by rw [set_prob_cur_vars, hs.1]; exact hok.hp_len,
    by rw [set_prob_cur_vars, hs.1]; exact hok.ps_len,
    by rw [set_prob_cur_vars, hs.1]; exact hok.sc_len⟩
  rw [set_prob_cur_level, hs.2.2.2.1] at hlt
  have hlt_mv := hok.target_lvl_lt hlt
  exact ⟨by rw [set_prob_max_vars, hs.2.1]; exact hlt_mv,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_right hlt_mv 1) hok.ftrl_len⟩

private theorem btRawPost_of_prob1 {h : FullHdr} {vals : List (BitVec 8)}
    {lvl rsns trl tpos ftrl hp ps : List (BitVec 32)}
    {target_lvl hl' unass' qsi' qss' te' prop' : BitVec 64} {vals' : List (BitVec 8)}
    {lvl' rsns' trl' tpos' hp' ps' : List (BitVec 32)}
    (hpost : BacktrackRawPost (h.set_probing 1#64) vals lvl rsns trl tpos ftrl hp ps target_lvl
      hl' unass' qsi' qss' te' prop' vals' lvl' rsns' trl' tpos' hp' ps') :
    BacktrackRawPost h vals lvl rsns trl tpos ftrl hp ps target_lvl
      hl' unass' qsi' qss' te' prop' vals' lvl' rsns' trl' tpos' hp' ps' := by
  unfold BacktrackRawPost at hpost ⊢
  rw [set_prob_cur_vars, set_prob_trail_end, set_prob_heap_len, set_prob_qsi, set_prob_qss,
    set_prob_stable] at hpost
  refine ⟨hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1, hpost.2.2.2.2.1, hpost.2.2.2.2.2.1,
    hpost.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.1,
    hpost.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.2.1,
    hpost.2.2.2.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fun inv => ?_⟩
  have inv1 : BacktrackTrailInv (h.set_probing 1#64) vals lvl trl tpos ftrl :=
    btTrailInv_of_fields (set_prob_cur_vars h 1#64).symm (set_prob_trail_end h 1#64).symm
      (set_prob_cur_level h 1#64).symm inv
  have hr := hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2 inv1
  have hinv_f : BacktrackTrailInv (backtrackRawHdrSet h hl' unass' qsi' qss' te' prop' target_lvl)
      vals' lvl' trl' tpos' ftrl :=
    btTrailInv_of_fields
      (by rw [rawHdr_cur_vars, rawHdr_cur_vars, set_prob_cur_vars])
      (by rw [rawHdr_trail_end, rawHdr_trail_end])
      (by rw [rawHdr_cur_level, rawHdr_cur_level]) hr.1
  exact ⟨hinv_f, hr.2⟩

private theorem btRawPost_sp_prob1 {h : FullHdr} {vals : List (BitVec 8)}
    {lvl rsns trl tpos ftrl hp ps : List (BitVec 32)}
    {target_lvl hl' unass' qsi' qss' te' prop' : BitVec 64} {vals' : List (BitVec 8)}
    {lvl' rsns' trl' tpos' hp' ps' : List (BitVec 32)}
    (hpost : BacktrackRawPost ((savePhasesHdrSet h).set_probing 1#64) vals lvl rsns trl tpos ftrl
      hp ps target_lvl hl' unass' qsi' qss' te' prop' vals' lvl' rsns' trl' tpos' hp' ps') :
    BacktrackRawPost h vals lvl rsns trl tpos ftrl hp ps target_lvl
      hl' unass' qsi' qss' te' prop' vals' lvl' rsns' trl' tpos' hp' ps' := by
  have hs := sp_fields h
  unfold BacktrackRawPost at hpost ⊢
  rw [set_prob_cur_vars, set_prob_trail_end, set_prob_heap_len, set_prob_qsi, set_prob_qss,
    set_prob_stable, hs.1, hs.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.1] at hpost
  refine ⟨hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1, hpost.2.2.2.2.1, hpost.2.2.2.2.2.1,
    hpost.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.1,
    hpost.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.2.1,
    hpost.2.2.2.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fun inv => ?_⟩
  have inv1 : BacktrackTrailInv ((savePhasesHdrSet h).set_probing 1#64) vals lvl trl tpos ftrl :=
    btTrailInv_of_fields (by rw [set_prob_cur_vars, hs.1])
      (by rw [set_prob_trail_end, hs.2.2.1]) (by rw [set_prob_cur_level, hs.2.2.2.1]) inv
  have hr := hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2 inv1
  have hinv_f : BacktrackTrailInv (backtrackRawHdrSet h hl' unass' qsi' qss' te' prop' target_lvl)
      vals' lvl' trl' tpos' ftrl :=
    btTrailInv_of_fields
      (by rw [rawHdr_cur_vars, rawHdr_cur_vars, set_prob_cur_vars, hs.1])
      (by rw [rawHdr_trail_end, rawHdr_trail_end])
      (by rw [rawHdr_cur_level, rawHdr_cur_level]) hr.1
  exact ⟨hinv_f, hr.2⟩

private theorem btRawPost_compose {h : FullHdr} {vals ptgt pbst : List (BitVec 8)}
    {fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32)} {sc : List (BitVec 64)}
    {back target_lvl ta1 ba1 ta2 ba2 : BitVec 64}
    {hl1 unass1 qsi1 qss1 te1 prop1 : BitVec 64} {vals1 : List (BitVec 8)}
    {lvl1 rsns1 trl1 tpos1 hp1 ps1 : List (BitVec 32)}
    {hl2 unass2 qsi2 qss2 te2 prop2 : BitVec 64} {vals2 : List (BitVec 8)}
    {lvl2 rsns2 trl2 tpos2 hp2 ps2 : List (BitVec 32)}
    (hok : BacktrackOk h vals ptgt pbst fl lvl rsns trl tpos qs ftrl hp ps sc target_lvl)
    (hstab : h.stable ≠ 0#64) (hback_lt : back.toNat < h.cur_level.toNat)
    (htgt_lt : target_lvl.toNat < back.toNat)
    (hpost1 : BacktrackRawPost h vals lvl rsns trl tpos ftrl hp ps back
      hl1 unass1 qsi1 qss1 te1 prop1 vals1 lvl1 rsns1 trl1 tpos1 hp1 ps1)
    (hpost2 :
      let h1 := (((backtrackRawHdrSet (h.set_probing 1#64)
        hl1 unass1 qsi1 qss1 te1 prop1 back).set_target_assigned ta1).set_best_assigned
          ba1).set_probing 0#64
      let h4 := ((h1.set_target_assigned ta2).set_best_assigned ba2).set_probing 1#64
      BacktrackRawPost h4 vals1 lvl1 rsns1 trl1 tpos1 ftrl hp1 ps1 target_lvl
        hl2 unass2 qsi2 qss2 te2 prop2 vals2 lvl2 rsns2 trl2 tpos2 hp2 ps2) :
    BacktrackRawPost h vals lvl rsns trl tpos ftrl hp ps target_lvl
      hl2 unass2 qsi2 qss2 te2 prop2 vals2 lvl2 rsns2 trl2 tpos2 hp2 ps2 := by
  let h1 := (((backtrackRawHdrSet (h.set_probing 1#64)
    hl1 unass1 qsi1 qss1 te1 prop1 back).set_target_assigned ta1).set_best_assigned
      ba1).set_probing 0#64
  let h4 := ((h1.set_target_assigned ta2).set_best_assigned ba2).set_probing 1#64
  have hcv4 : h4.cur_vars = h.cur_vars := by cases h; rfl
  have hte4 : h4.trail_end = te1 := by cases h; rfl
  have hcl4 : h4.cur_level = back := by cases h; rfl
  have hst4 : h4.stable = h.stable := by cases h; rfl
  have hqi4 : h4.q_search_idx = qsi1 := by cases h; rfl
  have hqs4 : h4.q_search_stamp = qss1 := by cases h; rfl
  dsimp only at hpost2
  change BacktrackRawPost h4 vals1 lvl1 rsns1 trl1 tpos1 ftrl hp1 ps1 target_lvl
    hl2 unass2 qsi2 qss2 te2 prop2 vals2 lvl2 rsns2 trl2 tpos2 hp2 ps2 at hpost2
  unfold BacktrackRawPost at hpost1 hpost2 ⊢
  rw [hcv4, hte4, hst4, hqi4, hqs4] at hpost2
  rcases hpost1 with ⟨hlv1, hlvl1, hrs1, htr1, htp1, hhp1, hps1, hte1_le, _hpr1, hqi1_eq,
    _hhl1, hbd1, hk_lvl1, hk_rsns1, htrinv1⟩
  rcases hpost2 with ⟨hlv2, hlvl2, hrs2, htr2, htp2, hhp2, hps2, hte2_le, hpr2, hqi2_eq,
    _hhl2, hbd2, hk_lvl2, hk_rsns2, htrinv2⟩
  have hqs1 := hqi1_eq hstab
  have hqs2 := hqi2_eq hstab
  refine ⟨hlv2.trans hlv1, hlvl2.trans hlvl1, hrs2.trans hrs1, htr2.trans htr1, htp2.trans htp1,
    hhp2.trans hhp1, hps2.trans hps1, Nat.le_trans hte2_le hte1_le, hpr2,
    fun _ => ⟨hqs2.1.trans hqs1.1, hqs2.2.trans hqs1.2⟩,
    fun hz => absurd hz hstab,
    fun hbd => hbd2 (hbd1 hbd),
    fun v hv hle => (hk_lvl2 v hv (by rw [hk_lvl1 v hv (by omega)]; exact hle)).trans
      (hk_lvl1 v hv (by omega)),
    fun v hv hle => (hk_rsns2 v hv (by rw [hk_lvl1 v hv (by omega)]; exact hle)).trans
      (hk_rsns1 v hv (by omega)),
    fun inv => ?_⟩
  rcases htrinv1 inv with ⟨hr1_inv, hr1_te, hr1_trl, hr1_vals, hr1_lvl, hr1_rsns⟩
  have h1_te_le : te1.toNat ≤ trl1.length := by
    rw [htr1]; exact Nat.le_trans hte1_le (Nat.le_trans hok.trail_end_le hok.trl_len)
  have h0_te_le : h.trail_end.toNat ≤ trl.length := Nat.le_trans hok.trail_end_le hok.trl_len
  have hinv_4 : BacktrackTrailInv h4 vals1 lvl1 trl1 tpos1 ftrl :=
    btTrailInv_of_fields
      (by rw [hcv4, rawHdr_cur_vars])
      (by rw [hte4, rawHdr_trail_end])
      (by rw [hcl4, rawHdr_cur_level]) hr1_inv
  rcases htrinv2 hinv_4 with ⟨hr2_inv, hr2_te, hr2_trl, hr2_vals, hr2_lvl, hr2_rsns⟩
  have hinv_f : BacktrackTrailInv
      (backtrackRawHdrSet h hl2 unass2 qsi2 qss2 te2 prop2 target_lvl)
      vals2 lvl2 trl2 tpos2 ftrl :=
    btTrailInv_of_fields
      (by rw [rawHdr_cur_vars, rawHdr_cur_vars, hcv4])
      (by rw [rawHdr_trail_end, rawHdr_trail_end])
      (by rw [rawHdr_cur_level, rawHdr_cur_level]) hr2_inv
  have hkept := btKeptList_compose inv hinv_4 hback_lt htgt_lt (congrArg BitVec.toNat hcl4)
    h0_te_le (by rw [hte4]; exact h1_te_le) (by rw [hte4]; exact hr1_te)
    (by rw [hte4]; exact hr1_trl) hr1_lvl
  have hte2_len : te2.toNat =
      (btKeptList target_lvl.toNat h.trail_end.toNat lvl trl ftrl).length := by
    rw [← hkept, hte4]; exact hr2_te
  have htrl2_eq : ∀ i < te2.toNat, (trl2[i]?.getD 0#32).toNat =
      ((btKeptList target_lvl.toNat h.trail_end.toNat lvl trl ftrl)[i]?.getD 0#32).toNat := by
    intro i hi; rw [← hkept, hte4]; exact hr2_trl i hi
  have hvals2_eq := btVals_compose inv htgt_lt hr1_vals hr1_lvl hr2_vals
  have hlvl2_eq := btLvl_compose (h1 := h4) htgt_lt inv.trail_lits_lt
    (by rw [hte4]; exact h1_te_le) (by rw [hte4]; exact hr1_te)
    (by rw [hte4]; exact hr1_trl) hr1_lvl hk_lvl2
    (by rw [hte4]; exact hr2_lvl) h0_te_le inv hback_lt
  have hrsns2_eq := btRsns_compose (h1 := h4) htgt_lt inv.trail_lits_lt
    (by rw [hte4]; exact h1_te_le) (by rw [hte4]; exact hr1_te)
    (by rw [hte4]; exact hr1_trl) hr1_lvl hr1_rsns hk_rsns2
    (by rw [hte4]; exact hr2_rsns) h0_te_le inv hback_lt
  exact ⟨hinv_f, hte2_len, htrl2_eq, hvals2_eq, hlvl2_eq, hrsns2_eq⟩

private theorem savePhases_noop {h : FullHdr} (hno : h.probing ≠ 0#64 ∨ h.stable = 0#64) :
    savePhasesHdrSet h = h := by
  simp [savePhasesHdrSet, hno]

private theorem tb_fields (h : FullHdr) (ta ba : BitVec 64) :
    let h1 := (h.set_target_assigned ta).set_best_assigned ba
    h1.cur_vars = h.cur_vars ∧ h1.max_vars = h.max_vars ∧ h1.trail_end = h.trail_end ∧
    h1.cur_level = h.cur_level ∧ h1.heap_len = h.heap_len ∧ h1.q_search_idx = h.q_search_idx ∧
    h1.q_search_stamp = h.q_search_stamp ∧ h1.stable = h.stable ∧ h1.probing = h.probing := by
  cases h; simp [FullHdr.set_target_assigned, FullHdr.set_best_assigned]

private theorem btOk_raw_tb_prob1 {h : FullHdr} {vals ptgt pbst : List (BitVec 8)}
    {fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32)} {sc : List (BitVec 64)}
    {target_lvl ta ba : BitVec 64}
    (hok : BacktrackOk h vals ptgt pbst fl lvl rsns trl tpos qs ftrl hp ps sc target_lvl) :
    BacktrackRawOk (((h.set_target_assigned ta).set_best_assigned ba).set_probing 1#64)
      vals fl lvl rsns trl tpos qs ftrl hp ps sc target_lvl := by
  have hs := tb_fields h ta ba
  refine ⟨by rw [set_prob_cur_vars, hs.1, set_prob_max_vars, hs.2.1]; exact hok.cur_vars_le,
    by rw [set_prob_max_vars, hs.2.1]; exact hok.max_vars_lt,
    by rw [set_prob_trail_end, hs.2.2.1, set_prob_cur_vars, hs.1]; exact hok.trail_end_le,
    fun hlt => by
      rw [set_prob_cur_level, hs.2.2.2.1] at hlt
      have hm := hok.target_lvl_lt hlt
      exact ⟨by rw [set_prob_max_vars, hs.2.1]; exact hm,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_right hm 1) hok.ftrl_len⟩,
    by rw [set_prob_cur_vars, hs.1]; exact hok.vals_len,
    by rw [set_prob_cur_vars, hs.1]; exact hok.fl_len,
    by rw [set_prob_cur_vars, hs.1]; exact hok.lvl_len,
    by rw [set_prob_cur_vars, hs.1]; exact hok.rsns_len,
    by rw [set_prob_cur_vars, hs.1]; exact hok.trl_len,
    by rw [set_prob_cur_vars, hs.1]; exact hok.tpos_len,
    by rw [set_prob_cur_vars, hs.1]; exact hok.qs_len,
    by rw [set_prob_cur_vars, hs.1]; exact hok.hp_len,
    by rw [set_prob_cur_vars, hs.1]; exact hok.ps_len,
    by rw [set_prob_cur_vars, hs.1]; exact hok.sc_len⟩

private theorem btRawPost_tb_prob1 {h : FullHdr} {vals : List (BitVec 8)}
    {lvl rsns trl tpos ftrl hp ps : List (BitVec 32)}
    {target_lvl ta ba hl' unass' qsi' qss' te' prop' : BitVec 64}
    {vals' : List (BitVec 8)} {lvl' rsns' trl' tpos' hp' ps' : List (BitVec 32)}
    (hpost : BacktrackRawPost (((h.set_target_assigned ta).set_best_assigned ba).set_probing 1#64)
      vals lvl rsns trl tpos ftrl hp ps target_lvl hl' unass' qsi' qss' te' prop'
      vals' lvl' rsns' trl' tpos' hp' ps') :
    BacktrackRawPost h vals lvl rsns trl tpos ftrl hp ps target_lvl
      hl' unass' qsi' qss' te' prop' vals' lvl' rsns' trl' tpos' hp' ps' := by
  have hs := tb_fields h ta ba
  have hcv : (((h.set_target_assigned ta).set_best_assigned ba).set_probing 1#64).cur_vars =
      h.cur_vars := by rw [set_prob_cur_vars, hs.1]
  have hte : (((h.set_target_assigned ta).set_best_assigned ba).set_probing 1#64).trail_end =
      h.trail_end := by rw [set_prob_trail_end, hs.2.2.1]
  have hcl : (((h.set_target_assigned ta).set_best_assigned ba).set_probing 1#64).cur_level =
      h.cur_level := by rw [set_prob_cur_level, hs.2.2.2.1]
  have hun : (((h.set_target_assigned ta).set_best_assigned ba).set_probing 1#64).heap_len =
      h.heap_len := by cases h; rfl
  have hqi : (((h.set_target_assigned ta).set_best_assigned ba).set_probing 1#64).q_search_idx =
      h.q_search_idx := by rw [set_prob_qsi, hs.2.2.2.2.2.1]
  have hqs : (((h.set_target_assigned ta).set_best_assigned ba).set_probing 1#64).q_search_stamp =
      h.q_search_stamp := by rw [set_prob_qss, hs.2.2.2.2.2.2.1]
  have hst : (((h.set_target_assigned ta).set_best_assigned ba).set_probing 1#64).stable =
      h.stable := by rw [set_prob_stable, hs.2.2.2.2.2.2.2.1]
  unfold BacktrackRawPost at hpost ⊢
  rw [hcv, hte, hun, hqi, hqs, hst] at hpost
  refine ⟨hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1, hpost.2.2.2.2.1, hpost.2.2.2.2.2.1,
    hpost.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.1,
    hpost.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.2.1,
    hpost.2.2.2.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fun inv => ?_⟩
  have inv1 : BacktrackTrailInv (((h.set_target_assigned ta).set_best_assigned ba).set_probing
      1#64) vals lvl trl tpos ftrl := btTrailInv_of_fields hcv.symm hte.symm hcl.symm inv
  have hr := hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2 inv1
  have hinv_f : BacktrackTrailInv (backtrackRawHdrSet h hl' unass' qsi' qss' te' prop' target_lvl)
      vals' lvl' trl' tpos' ftrl :=
    btTrailInv_of_fields (by rw [rawHdr_cur_vars, rawHdr_cur_vars]; exact hcv)
      (by rw [rawHdr_trail_end, rawHdr_trail_end])
      (by rw [rawHdr_cur_level, rawHdr_cur_level]) hr.1
  exact ⟨hinv_f, hr.2⟩

private theorem hdr_tb_repack (h : FullHdr)
    (ta1 ba1 ta2 ba2 hl unass qsi qss te prop cl : BitVec 64) :
    (((backtrackRawHdrSet (((h.set_target_assigned ta1).set_best_assigned ba1).set_probing 1#64)
      hl unass qsi qss te prop cl).set_target_assigned ta2).set_best_assigned ba2).set_probing
        h.probing =
      backtrackHdrSet h ta2 ba2 hl unass qsi qss te prop cl := by
  cases h; rfl

private theorem hdr_one_tb_repack (h : FullHdr) (hprob : h.probing = 0#64)
    (ta1 ba1 ta2 ba2 hl1 unass1 qsi1 qss1 te1 prop1 back : BitVec 64) :
    let h1 := (((backtrackRawHdrSet (h.set_probing 1#64)
      hl1 unass1 qsi1 qss1 te1 prop1 back).set_target_assigned ta1).set_best_assigned
        ba1).set_probing 0#64
    (h1.set_target_assigned ta2).set_best_assigned ba2 =
      backtrackHdrSet h ta2 ba2 hl1 unass1 qsi1 qss1 te1 prop1 back := by
  cases h; cases hprob; rfl

private theorem hdr_two_tb_repack (h : FullHdr) (hprob : h.probing = 0#64)
    (ta1 ba1 ta2 ba2 ta3 ba3 hl1 unass1 qsi1 qss1 te1 prop1 back
      hl2 unass2 qsi2 qss2 te2 prop2 tlvl : BitVec 64) :
    let h1 := (((backtrackRawHdrSet (h.set_probing 1#64)
      hl1 unass1 qsi1 qss1 te1 prop1 back).set_target_assigned ta1).set_best_assigned
        ba1).set_probing 0#64
    let h2 := (h1.set_target_assigned ta2).set_best_assigned ba2
    (((backtrackRawHdrSet (h2.set_probing 1#64)
      hl2 unass2 qsi2 qss2 te2 prop2 tlvl).set_target_assigned ta3).set_best_assigned
        ba3).set_probing 0#64 =
      backtrackHdrSet h ta3 ba3 hl2 unass2 qsi2 qss2 te2 prop2 tlvl := by
  cases h; cases hprob; rfl

private theorem backtrackHdrSet_fields (h : FullHdr)
    (ta ba hl unass qsi qss te prop cl : BitVec 64) :
    let h' := backtrackHdrSet h ta ba hl unass qsi qss te prop cl
    h'.target_assigned = ta ∧ h'.best_assigned = ba ∧ h'.heap_len = hl ∧
    h'.unassigned = unass ∧ h'.q_search_idx = qsi ∧ h'.q_search_stamp = qss ∧
    h'.trail_end = te ∧ h'.propagated = prop := by
  cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem raw_set_prob_fields (h : FullHdr) (hl unass qsi qss te prop cl : BitVec 64)
    (p' : BitVec 64) :
    let h1 := (backtrackRawHdrSet h hl unass qsi qss te prop cl).set_probing p'
    h1.heap_len = hl ∧ h1.unassigned = unass ∧ h1.q_search_idx = qsi ∧
    h1.q_search_stamp = qss ∧ h1.trail_end = te ∧ h1.propagated = prop := by
  cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem btSaveHdrEq_ta_ba (h : FullHdr) (ta ba : BitVec 64) :
    BtSaveHdrEq h ((h.set_target_assigned ta).set_best_assigned ba) := by
  cases h; rfl

private theorem btRawHdrEq_mk (h : FullHdr) (ta ba hl unass qsi qss te prop cl : BitVec 64) :
    BtRawHdrEq cl h (((backtrackRawHdrSet h hl unass qsi qss te prop cl).set_target_assigned
      ta).set_best_assigned ba) := by
  cases h; rfl

private theorem ta_ba_assigns (h : FullHdr) (ta ba : BitVec 64) :
    let h' := (h.set_target_assigned ta).set_best_assigned ba
    h'.target_assigned = ta ∧ h'.best_assigned = ba := by
  cases h; exact ⟨rfl, rfl⟩

private theorem raw_ta_ba_fields (h : FullHdr) (ta ba hl unass qsi qss te prop cl : BitVec 64) :
    let h' := ((backtrackRawHdrSet h hl unass qsi qss te prop cl).set_target_assigned
      ta).set_best_assigned ba
    h'.target_assigned = ta ∧ h'.best_assigned = ba ∧ h'.heap_len = hl ∧
    h'.unassigned = unass ∧ h'.q_search_idx = qsi ∧ h'.q_search_stamp = qss ∧
    h'.trail_end = te ∧ h'.propagated = prop := by
  cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem btSaveHdrEq_fields {h h' : FullHdr} (heq : BtSaveHdrEq h h') :
    h'.cur_vars = h.cur_vars ∧ h'.max_vars = h.max_vars ∧ h'.trail_end = h.trail_end ∧
    h'.cur_level = h.cur_level ∧ h'.heap_len = h.heap_len ∧ h'.unassigned = h.unassigned ∧
    h'.q_search_idx = h.q_search_idx ∧ h'.q_search_stamp = h.q_search_stamp ∧
    h'.propagated = h.propagated ∧ h'.stable = h.stable ∧ h'.probing = h.probing ∧
    h'.cfg = h.cfg := by
  dsimp only [BtSaveHdrEq] at heq; rw [heq]; cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem bt_ac_back_lt_branch (Γ : Env)
    {p target_lvl : BitVec 64} {fl qs ftrl : List (BitVec 32)} {sc : List (BitVec 64)}
    (F : Mem 64 → Prop) (Inv : BtSnap → Prop)
    (SaveR : BtSnap → BtSnap → Prop) (RawR : BitVec 64 → BtSnap → BtSnap → Prop)
    (hSave : BtSaveCall p fl qs ftrl sc F Inv SaveR Γ)
    (hBtRaw : BtRawCall p fl qs ftrl sc F Inv RawR Γ)
    (hInv_prob : ∀ sn p', Inv sn → Inv { sn with h := sn.h.set_probing p' })
    {h : FullHdr} {vals ptgt pbst : List (BitVec 8)}
    {lvl rsns trl tpos hp ps : List (BitVec 32)} {R : Mem 64 → Prop} {m1 : Mem 64}
    {Q : Post []} {X : XPost}
    (hok : BacktrackOk h vals ptgt pbst fl lvl rsns trl tpos qs ftrl hp ps sc target_lvl)
    (hprob : h.probing = 0#64) (hstab : h.stable ≠ 0#64)
    (hback_lt_mv : (h.cur_level - 1#64).toNat < h.max_vars.toNat)
    (hlt_cl : target_lvl.toNat < h.cur_level.toNat)
    (hInv0 : Inv ⟨h, vals, ptgt, pbst, lvl, rsns, trl, tpos, hp, ps⟩)
    (hm1 : (Eq ((h.set_probing 1#64).toBytes.At p) ⋆
      (array (t := i8) h.values vals ⋆ (array (t := i8) h.phases_target ptgt ⋆
      (array (t := i8) h.phases_best pbst ⋆ (array (t := i32) h.flags fl ⋆
      (array (t := i32) h.level lvl ⋆ (array (t := i32) h.reason rsns ⋆
      (array (t := i32) h.trail trl ⋆ (array (t := i32) h.trail_pos tpos ⋆
      (array (t := i32) h.q_stamp qs ⋆ (array (t := i32) h.frame_trail ftrl ⋆
      (array (t := i32) h.heap hp ⋆ (array (t := i32) h.pos ps ⋆
      (array64 h.score sc ⋆ (F ⋆ R))))))))))))))) m1)
    (hPost :
      let sn0 : BtSnap := ⟨h, vals, ptgt, pbst, lvl, rsns, trl, tpos, hp, ps⟩
      ∀ sn' m',
        let h' := backtrackHdrSet h sn'.h.target_assigned sn'.h.best_assigned
          sn'.h.heap_len sn'.h.unassigned sn'.h.q_search_idx sn'.h.q_search_stamp
          sn'.h.trail_end sn'.h.propagated target_lvl
        sn'.h = h' →
        BtAcTrace SaveR RawR target_lvl sn0 sn' →
        Inv sn' →
        (BacktrackMem p h' sn'.vals sn'.ptgt sn'.pbst fl sn'.lvl sn'.rsns sn'.trl sn'.tpos
          qs ftrl sn'.hp sn'.ps sc ⋆ (F ⋆ R)) m' → Q () m') :
    wp Γ Q X
      (Expr.call "kissat_backtrack_without_updating_phases" (as := [i64, i64]) (bs := [])
        (Arg.var p, Arg.var (h.cur_level - 1#64), ()) fun _ =>
        Expr.let_ (op2 (OpCode.add i64) (Arg.var p) (Arg.imm 520)) fun p_2 =>
          Expr.store (t := i64) (Arg.imm 0) (Arg.var p_2.fst)
            (Expr.call "kissat_update_target_and_best_phases" (as := [i64]) (bs := [])
              (Arg.var p, ()) fun _ =>
              Expr.group (sig := [[]])
                (fun _ => Blocks.cons (fun _ => Expr.ret ()) Blocks.nil) fun Js =>
                Expr.let_ (op2 (OpCode.ult i64) (Arg.var target_lvl)
                    (Arg.var (h.cur_level - 1#64))) fun p_4 =>
                  Expr.jnz (Arg.var p_4.fst)
                    (Expr.let_ (op2 (OpCode.add i64) (Arg.var p) (Arg.imm 520)) fun p_5 =>
                      Expr.store (t := i64) (Arg.imm 1) (Arg.var p_5.fst)
                        (Expr.call "kissat_backtrack_without_updating_phases"
                          (as := [i64, i64]) (bs := [])
                          (Arg.var p, Arg.var target_lvl, ()) fun _ =>
                          Expr.let_ (op2 (OpCode.add i64) (Arg.var p) (Arg.imm 520)) fun p =>
                            Expr.store (t := i64) (Arg.imm 0) (Arg.var p.fst)
                              (Expr.jump Js.fst ())))
                    (Expr.jump Js.fst ()))) m1 := by
  let sn0 : BtSnap := ⟨h, vals, ptgt, pbst, lvl, rsns, trl, tpos, hp, ps⟩
  let h1p := h.set_probing 1#64
  let sn1p : BtSnap := { sn0 with h := h1p }
  have hcl_pos : 1 ≤ h.cur_level.toNat := by omega
  have hback_nat : (h.cur_level - 1#64).toNat = h.cur_level.toNat - 1 := by
    have h1 : (1#64).toNat ≤ h.cur_level.toNat := by simpa using hcl_pos
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h1)]
    rfl
  have hback_lt_cl : (h.cur_level - 1#64).toNat < h.cur_level.toNat := by omega
  have hInv1p : Inv sn1p := hInv_prob sn0 1#64 hInv0
  have hm1' : (BacktrackMem p h1p vals ptgt pbst fl lvl rsns trl tpos qs ftrl hp ps sc ⋆
      (F ⋆ R)) m1 :=
    btMem_hdr_congr (FullHdr.cfg_set_probing h 1#64) hm1
  have hok1p : BacktrackRawOk h1p vals fl lvl rsns trl tpos qs ftrl hp ps sc
      (h.cur_level - 1#64) :=
    btOk_raw_prob1 hok (fun _ => hback_lt_mv)
  have hlt1p : (h.cur_level - 1#64).toNat < sn1p.h.cur_level.toNat := by
    dsimp only [sn1p, h1p]; rw [set_prob_cur_level]; omega
  refine LeanQbe.T.wp_call_of_spec _ _
    (hBtRaw (h.cur_level - 1#64) sn1p R m1 _ _ hok1p hlt1p hInv1p hm1' ?_)
  dsimp only
  intro ta1 ba1 hl1 unass1 qsi1 qss1 te1 prop1 vals1 ptgt1 pbst1 lvl1 rsns1 trl1 tpos1
    hp1 ps1 m2 hsh1r hr1r hInv1r hm2
  let h1r := ((backtrackRawHdrSet h1p hl1 unass1 qsi1 qss1 te1 prop1
    (h.cur_level - 1#64)).set_target_assigned ta1).set_best_assigned ba1
  let sn1r : BtSnap :=
    { h := h1r, vals := vals1, ptgt := ptgt1, pbst := pbst1, lvl := lvl1, rsns := rsns1,
      trl := trl1, tpos := tpos1, hp := hp1, ps := ps1 }
  have h1r_f : h1r.target_assigned = ta1 ∧ h1r.best_assigned = ba1 ∧ h1r.heap_len = hl1 ∧
      h1r.unassigned = unass1 ∧ h1r.q_search_idx = qsi1 ∧ h1r.q_search_stamp = qss1 ∧
      h1r.trail_end = te1 ∧ h1r.propagated = prop1 := by
    dsimp only [h1r]; cases h1p; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hsn1r_heq : BtRawHdrEq (h.cur_level - 1#64) sn1p.h sn1r.h :=
    btRawHdrEq_mk h1p ta1 ba1 hl1 unass1 qsi1 qss1 te1 prop1 (h.cur_level - 1#64)
  unfold BacktrackMem at hm2
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i m3 hm3
        let h2p := h1r.set_probing 0#64
        let sn2p : BtSnap := { sn1r with h := h2p }
        have hInv2p : Inv sn2p := hInv_prob sn1r 0#64 hInv1r
        have hm3' : (BacktrackMem p h2p vals1 ptgt1 pbst1 fl lvl1 rsns1 trl1 tpos1 qs ftrl
            hp1 ps1 sc ⋆ (F ⋆ R)) m3 :=
          btMem_hdr_congr (FullHdr.cfg_set_probing h1r 0#64) hm3
        have h2p_cm : h2p.cur_vars = h.cur_vars ∧ h2p.max_vars = h.max_vars := by
          dsimp only [h2p, h1r, h1p]; cases h; exact ⟨rfl, rfl⟩
        have hok2p : SavePhasesOk h2p vals1 ptgt1 pbst1 :=
          ⟨by rw [h2p_cm.1]; exact Nat.lt_of_le_of_lt hok.cur_vars_le hok.max_vars_lt,
           by rw [h2p_cm.1, hsh1r.1]; exact hok.vals_len,
           by rw [h2p_cm.1, hsh1r.2.1]; exact hok.ptgt_len,
           by rw [h2p_cm.1, hsh1r.2.2.1]; exact hok.pbst_len⟩
        refine LeanQbe.T.wp_call_of_spec _ _
          (hSave sn2p R m3 _ _ hok2p hInv2p hm3'
            fun ta2 ba2 ptgt2 pbst2 m4 hsh2s hr2s hInv2s hm4 => ?_)
        let h3s := (h2p.set_target_assigned ta2).set_best_assigned ba2
        let sn3s : BtSnap := { sn2p with h := h3s, ptgt := ptgt2, pbst := pbst2 }
        have h3s_heq : BtSaveHdrEq sn2p.h sn3s.h := btSaveHdrEq_ta_ba h2p ta2 ba2
        have h3s_f := btSaveHdrEq_fields h3s_heq
        have h3s_cm : h3s.cur_vars = h.cur_vars ∧ h3s.max_vars = h.max_vars ∧
            h3s.trail_end = te1 ∧ h3s.cur_level = h.cur_level - 1#64 := by
          dsimp only [h3s, h2p, h1r, h1p]; cases h; exact ⟨rfl, rfl, rfl, rfl⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine wp_join_group (ts := []) (fun _ m_ret =>
                ∃ sn' : BtSnap,
                  let h' := backtrackHdrSet h sn'.h.target_assigned sn'.h.best_assigned
                    sn'.h.heap_len sn'.h.unassigned sn'.h.q_search_idx sn'.h.q_search_stamp
                    sn'.h.trail_end sn'.h.propagated target_lvl
                  sn'.h = h' ∧
                  BtAcTrace SaveR RawR target_lvl sn0 sn' ∧
                  Inv sn' ∧
                  (BacktrackMem p h' sn'.vals sn'.ptgt sn'.pbst fl sn'.lvl sn'.rsns sn'.trl
                    sn'.tpos qs ftrl sn'.hp sn'.ps sc ⋆ (F ⋆ R)) m_ret) ?_ ?_
              · rintro _ ⟨⟩ m_ret ⟨sn', hhdr', htr', hInv', hm'⟩
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  · ftactic => exact hPost sn' m_ret hhdr' htr' hInv' hm'
              · intro Js_in hJs_in
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      rename_i m5 hm5
                      have hlt_tgt : target_lvl.toNat < (h.cur_level - 1#64).toNat := hc
                      let h4p := h3s.set_probing 1#64
                      let sn4p : BtSnap := { sn3s with h := h4p }
                      have hInv4p : Inv sn4p := hInv_prob sn3s 1#64 hInv2s
                      have hm5' : (BacktrackMem p h4p vals1 ptgt2 pbst2 fl lvl1 rsns1 trl1 tpos1
                          qs ftrl hp1 ps1 sc ⋆ (F ⋆ R)) m5 :=
                        btMem_hdr_congr (FullHdr.cfg_set_probing h3s 1#64) hm5
                      have h4p_f : h4p.cur_vars = h.cur_vars ∧ h4p.max_vars = h.max_vars ∧
                          h4p.trail_end = te1 ∧ h4p.cur_level = h.cur_level - 1#64 := by
                        dsimp only [h4p]
                        rw [set_prob_cur_vars, set_prob_max_vars, set_prob_trail_end,
                          set_prob_cur_level]
                        exact h3s_cm
                      have hok4p : BacktrackRawOk h4p vals1 fl lvl1 rsns1 trl1 tpos1 qs ftrl
                          hp1 ps1 sc target_lvl :=
                        ⟨by rw [h4p_f.1, h4p_f.2.1]; exact hok.cur_vars_le,
                         by rw [h4p_f.2.1]; exact hok.max_vars_lt,
                         by rw [h4p_f.2.2.1, h4p_f.1]
                            exact Nat.le_trans hsh1r.2.2.2.2.2.2.2.2.2.1 hok.trail_end_le,
                         fun hlt => by
                           have hmv := hok.target_lvl_lt (Nat.lt_trans (by
                             rw [h4p_f.2.2.2] at hlt; exact hlt) hback_lt_cl)
                           exact ⟨by rw [h4p_f.2.1]; exact hmv,
                             Nat.lt_of_lt_of_le (Nat.add_lt_add_right hmv 1) hok.ftrl_len⟩,
                         by rw [h4p_f.1, hsh1r.1]; exact hok.vals_len,
                         by rw [h4p_f.1]; exact hok.fl_len,
                         by rw [h4p_f.1, hsh1r.2.2.2.1]; exact hok.lvl_len,
                         by rw [h4p_f.1, hsh1r.2.2.2.2.1]; exact hok.rsns_len,
                         by rw [h4p_f.1, hsh1r.2.2.2.2.2.1]; exact hok.trl_len,
                         by rw [h4p_f.1, hsh1r.2.2.2.2.2.2.1]; exact hok.tpos_len,
                         by rw [h4p_f.1]; exact hok.qs_len,
                         by rw [h4p_f.1, hsh1r.2.2.2.2.2.2.2.1]; exact hok.hp_len,
                         by rw [h4p_f.1, hsh1r.2.2.2.2.2.2.2.2.1]; exact hok.ps_len,
                         by rw [h4p_f.1]; exact hok.sc_len⟩
                      have hlt4p : target_lvl.toNat < sn4p.h.cur_level.toNat := by
                        dsimp only [sn4p]; rw [h4p_f.2.2.2]; exact hlt_tgt
                      refine LeanQbe.T.wp_call_of_spec _ _
                        (hBtRaw target_lvl sn4p R m5 _ _ hok4p hlt4p hInv4p hm5' ?_)
                      dsimp only
                      intro ta3 ba3 hl2 unass2 qsi2 qss2 te2 prop2 vals2 ptgt3 pbst3 lvl2 rsns2
                        trl2 tpos2 hp2 ps2 m6 hsh5r hr5r hInv5r hm6
                      let h5r := ((backtrackRawHdrSet h4p hl2 unass2 qsi2 qss2 te2 prop2
                        target_lvl).set_target_assigned ta3).set_best_assigned ba3
                      let sn5r : BtSnap :=
                        { h := h5r, vals := vals2, ptgt := ptgt3, pbst := pbst3, lvl := lvl2,
                          rsns := rsns2, trl := trl2, tpos := tpos2, hp := hp2, ps := ps2 }
                      have hsn5r_heq : BtRawHdrEq target_lvl sn4p.h sn5r.h :=
                        btRawHdrEq_mk h4p ta3 ba3 hl2 unass2 qsi2 qss2 te2 prop2 target_lvl
                      unfold BacktrackMem at hm6
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            rename_i m7 hm7
                            have hfin_hdr : h5r.set_probing 0#64 =
                                backtrackHdrSet h ta3 ba3 hl2 unass2 qsi2 qss2 te2 prop2
                                  target_lvl := by
                              dsimp only [h5r, h4p, h3s, h2p, h1r, h1p]
                              exact hdr_two_tb_repack h hprob ta1 ba1 ta2 ba2 ta3 ba3 hl1 unass1
                                qsi1 qss1 te1 prop1 (h.cur_level - 1#64) hl2 unass2 qsi2 qss2 te2
                                prop2 target_lvl
                            let h_fin := backtrackHdrSet h ta3 ba3 hl2 unass2 qsi2 qss2 te2
                              prop2 target_lvl
                            let sn' : BtSnap := { sn5r with h := h_fin }
                            have hfin_f := backtrackHdrSet_fields h ta3 ba3 hl2 unass2 qsi2 qss2
                              te2 prop2 target_lvl
                            have hhdr_self : sn'.h = backtrackHdrSet h sn'.h.target_assigned
                                sn'.h.best_assigned sn'.h.heap_len sn'.h.unassigned
                                sn'.h.q_search_idx sn'.h.q_search_stamp sn'.h.trail_end
                                sn'.h.propagated target_lvl := by
                              dsimp only [sn', h_fin]
                              rw [hfin_f.1, hfin_f.2.1, hfin_f.2.2.1, hfin_f.2.2.2.1,
                                hfin_f.2.2.2.2.1, hfin_f.2.2.2.2.2.1, hfin_f.2.2.2.2.2.2.1,
                                hfin_f.2.2.2.2.2.2.2]
                            have hcfg7 : h_fin.cfg = h5r.cfg := by
                              dsimp only [h_fin]
                              rw [← hfin_hdr, FullHdr.cfg_set_probing]
                            have hInv7 : Inv sn' := by
                              dsimp only [sn', h_fin]
                              exact hfin_hdr ▸ hInv_prob sn5r 0#64 hInv5r
                            have hm7' : (BacktrackMem p h_fin vals2 ptgt3 pbst3 fl lvl2 rsns2
                                trl2 tpos2 qs ftrl hp2 ps2 sc ⋆ (F ⋆ R)) m7 := by
                              dsimp only [h_fin]
                              rw [← hfin_hdr]
                              exact btMem_hdr_congr (FullHdr.cfg_set_probing h5r 0#64) hm7
                            have htr : BtAcTrace SaveR RawR target_lvl sn0 sn' :=
                              .twoStep hprob hstab hlt_tgt ⟨hsh1r, hr1r, hsn1r_heq, hsh2s, hr2s,
                                h3s_heq, hsh5r, hr5r, hsn5r_heq, by
                                  dsimp only [sn', h_fin]; rw [← hfin_hdr]⟩
                            have hm7'' : (BacktrackMem p (backtrackHdrSet h sn'.h.target_assigned
                                sn'.h.best_assigned sn'.h.heap_len sn'.h.unassigned
                                sn'.h.q_search_idx sn'.h.q_search_stamp sn'.h.trail_end
                                sn'.h.propagated target_lvl) sn'.vals sn'.ptgt sn'.pbst fl
                                sn'.lvl sn'.rsns sn'.trl sn'.tpos qs ftrl sn'.hp sn'.ps sc ⋆
                                (F ⋆ R)) m7 := by
                              rw [← hhdr_self]; exact hm7'
                            exact ⟨sn', hhdr_self, htr, hInv7, hm7''⟩
                  · ftactic =>
                      have hnot_tgt : ¬target_lvl.toNat < (h.cur_level - 1#64).toNat := hc
                      have hback_eq_tgt : h.cur_level - 1#64 = target_lvl :=
                        BitVec.eq_of_toNat_eq (by omega)
                      have hfin_hdr : h3s =
                          backtrackHdrSet h ta2 ba2 hl1 unass1 qsi1 qss1 te1 prop1
                            target_lvl := by
                        rw [← hback_eq_tgt]
                        dsimp only [h3s, h2p, h1r, h1p]
                        exact hdr_one_tb_repack h hprob ta1 ba1 ta2 ba2 hl1 unass1 qsi1 qss1
                          te1 prop1 (h.cur_level - 1#64)
                      have h3s_ta := ta_ba_assigns h2p ta2 ba2
                      have h1r_s := raw_ta_ba_fields h1p ta1 ba1 hl1 unass1 qsi1 qss1 te1 prop1
                        (h.cur_level - 1#64)
                      have h3s_hl : h3s.heap_len = hl1 ∧ h3s.unassigned = unass1 ∧
                          h3s.q_search_idx = qsi1 ∧ h3s.q_search_stamp = qss1 ∧
                          h3s.trail_end = te1 ∧ h3s.propagated = prop1 :=
                        ⟨h3s_f.2.2.2.2.1.trans (set_prob_heap_len h1r 0#64 |>.trans h1r_s.2.2.1),
                         h3s_f.2.2.2.2.2.1.trans (set_prob_unassigned h1r 0#64 |>.trans
                           h1r_s.2.2.2.1),
                         h3s_f.2.2.2.2.2.2.1.trans (set_prob_qsi h1r 0#64 |>.trans
                           h1r_s.2.2.2.2.1),
                         h3s_f.2.2.2.2.2.2.2.1.trans (set_prob_qss h1r 0#64 |>.trans
                           h1r_s.2.2.2.2.2.1),
                         h3s_f.2.2.1.trans (set_prob_trail_end h1r 0#64 |>.trans
                           h1r_s.2.2.2.2.2.2.1),
                         h3s_f.2.2.2.2.2.2.2.2.1.trans (set_prob_propagated h1r 0#64 |>.trans
                           h1r_s.2.2.2.2.2.2.2)⟩
                      have hhdr_self : sn3s.h = backtrackHdrSet h sn3s.h.target_assigned
                          sn3s.h.best_assigned sn3s.h.heap_len sn3s.h.unassigned
                          sn3s.h.q_search_idx sn3s.h.q_search_stamp sn3s.h.trail_end
                          sn3s.h.propagated target_lvl := by
                        dsimp only [sn3s]
                        rw [h3s_ta.1, h3s_ta.2, h3s_hl.1, h3s_hl.2.1, h3s_hl.2.2.1,
                          h3s_hl.2.2.2.1, h3s_hl.2.2.2.2.1, h3s_hl.2.2.2.2.2, ← hfin_hdr]
                      have hm4' : (BacktrackMem p (backtrackHdrSet h sn3s.h.target_assigned
                          sn3s.h.best_assigned sn3s.h.heap_len sn3s.h.unassigned
                          sn3s.h.q_search_idx sn3s.h.q_search_stamp sn3s.h.trail_end
                          sn3s.h.propagated target_lvl) sn3s.vals sn3s.ptgt sn3s.pbst fl sn3s.lvl
                          sn3s.rsns sn3s.trl sn3s.tpos qs ftrl sn3s.hp sn3s.ps sc ⋆
                          (F ⋆ R)) m4 := by
                        rw [← hhdr_self]
                        exact hm4
                      have htr : BtAcTrace SaveR RawR target_lvl sn0 sn3s :=
                        .oneStep hprob hstab hback_eq_tgt
                          ⟨hsh1r, hr1r, hsn1r_heq, hsh2s, hr2s, h3s_heq⟩
                      exact ⟨sn3s, hhdr_self, htr, hInv2s, hm4'⟩

/-- Frame-parameterized WP proof for `kissat_backtrack_after_conflict` over
`BacktrackMem ⋆ (F ⋆ R)`. -/
public theorem kissat_backtrack_after_conflict_wp_framed (Γ : Env)
    {p target_lvl : BitVec 64} {fl qs ftrl : List (BitVec 32)} {sc : List (BitVec 64)}
    (F : Mem 64 → Prop) (Inv : BtSnap → Prop)
    (SaveR : BtSnap → BtSnap → Prop) (RawR : BitVec 64 → BtSnap → BtSnap → Prop)
    (hSave : BtSaveCall p fl qs ftrl sc F Inv SaveR Γ)
    (hBtRaw : BtRawCall p fl qs ftrl sc F Inv RawR Γ)
    (hInv_prob : ∀ sn p', Inv sn → Inv { sn with h := sn.h.set_probing p' })
    (hSave_noop : ∀ sn, sn.h.probing ≠ 0#64 ∨ sn.h.stable = 0#64 → SaveR sn sn)
    {sn0 : BtSnap} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post []} {X : XPost}
    (hok : BacktrackOk sn0.h sn0.vals sn0.ptgt sn0.pbst fl sn0.lvl sn0.rsns sn0.trl sn0.tpos
      qs ftrl sn0.hp sn0.ps sc target_lvl)
    (hInv0 : Inv sn0)
    (hm : (BacktrackMem p sn0.h sn0.vals sn0.ptgt sn0.pbst fl sn0.lvl sn0.rsns sn0.trl sn0.tpos
      qs ftrl sn0.hp sn0.ps sc ⋆ (F ⋆ R)) m)
    (hPost :
      if sn0.h.cur_level.toNat ≤ target_lvl.toNat then Q () m
      else
        ∀ sn' m',
          let h' := backtrackHdrSet sn0.h sn'.h.target_assigned sn'.h.best_assigned
            sn'.h.heap_len sn'.h.unassigned sn'.h.q_search_idx sn'.h.q_search_stamp
            sn'.h.trail_end sn'.h.propagated target_lvl
          sn'.h = h' →
          BtAcTrace SaveR RawR target_lvl sn0 sn' →
          Inv sn' →
          (BacktrackMem p h' sn'.vals sn'.ptgt sn'.pbst fl sn'.lvl sn'.rsns sn'.trl sn'.tpos
            qs ftrl sn'.hp sn'.ps sc ⋆ (F ⋆ R)) m' → Q () m') :
    Func.wp Γ kissat_backtrack_after_conflict_body (p, target_lvl, ()) m Q X := by
  rcases sn0 with ⟨h, vals, ptgt, pbst, lvl, rsns, trl, tpos, hp, ps⟩
  dsimp only at hok hInv0 hm hPost
  unfold kissat_backtrack_after_conflict_body
  dsimp only [Func.wp]
  let sn0 : BtSnap := ⟨h, vals, ptgt, pbst, lvl, rsns, trl, tpos, hp, ps⟩
  sym =>
    fsteps_nogrp
    · ftactic =>
        simp only [hc, ↓reduceIte] at hPost
        exact hPost
    · ftactic =>
        simp only [hc, ↓reduceIte] at hPost
        have hlt_cl : target_lvl.toNat < h.cur_level.toNat := Nat.lt_of_not_le hc
        refine wp_join_group (ts := []) (fun _ m_fb =>
          ∃ (sn1 : BtSnap) (ta1 ba1 : BitVec 64),
            BtSaveShape sn0 sn1 ∧ SaveR sn0 sn1 ∧
            sn1.h = (h.set_target_assigned ta1).set_best_assigned ba1 ∧
            Inv sn1 ∧
            (BacktrackMem p sn1.h sn1.vals sn1.ptgt sn1.pbst fl sn1.lvl sn1.rsns sn1.trl
              sn1.tpos qs ftrl sn1.hp sn1.ps sc ⋆ (F ⋆ R)) m_fb) ?_ ?_
        · rintro _ ⟨⟩ m_fb ⟨sn1, ta1, ba1, hsh1, hr1, hsn1_eq, hInv_fb, hm_fb⟩
          have htb1 := tb_fields h ta1 ba1
          have hcv1 : sn1.h.cur_vars = h.cur_vars := by rw [hsn1_eq]; exact htb1.1
          have hmv1 : sn1.h.max_vars = h.max_vars := by rw [hsn1_eq]; exact htb1.2.1
          have hte1 : sn1.h.trail_end = h.trail_end := by rw [hsn1_eq]; exact htb1.2.2.1
          have hcl1 : sn1.h.cur_level = h.cur_level := by rw [hsn1_eq]; exact htb1.2.2.2.1
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i m2 hm2
                let h2 := sn1.h.set_probing 1#64
                let sn2 : BtSnap := { sn1 with h := h2 }
                have hInv2 : Inv sn2 := hInv_prob _ 1#64 hInv_fb
                have hcfg2 : h2.cfg = sn1.h.cfg := FullHdr.cfg_set_probing sn1.h 1#64
                have hm2' :
                    (BacktrackMem p h2 sn1.vals sn1.ptgt sn1.pbst fl sn1.lvl sn1.rsns sn1.trl
                      sn1.tpos qs ftrl sn1.hp sn1.ps sc ⋆ (F ⋆ R)) m2 :=
                  btMem_hdr_congr (h2 := sn1.h) hcfg2 hm2
                have hok2 : BacktrackRawOk h2 sn1.vals fl sn1.lvl sn1.rsns sn1.trl sn1.tpos qs
                    ftrl sn1.hp sn1.ps sc target_lvl := by
                  rw [hsh1.1, hsh1.2.2.2.1, hsh1.2.2.2.2.1, hsh1.2.2.2.2.2.1, hsh1.2.2.2.2.2.2.1,
                    hsh1.2.2.2.2.2.2.2.1, hsh1.2.2.2.2.2.2.2.2]
                  refine ⟨by rw [set_prob_cur_vars, hcv1, set_prob_max_vars, hmv1];
                              exact hok.cur_vars_le,
                    by rw [set_prob_max_vars, hmv1]; exact hok.max_vars_lt,
                    by rw [set_prob_trail_end, hte1, set_prob_cur_vars, hcv1];
                       exact hok.trail_end_le,
                    fun hlt => by
                      rw [set_prob_cur_level, hcl1] at hlt
                      have hm := hok.target_lvl_lt hlt
                      exact ⟨by rw [set_prob_max_vars, hmv1]; exact hm,
                        Nat.lt_of_lt_of_le (Nat.add_lt_add_right hm 1) hok.ftrl_len⟩,
                    by rw [set_prob_cur_vars, hcv1]; exact hok.vals_len,
                    by rw [set_prob_cur_vars, hcv1]; exact hok.fl_len,
                    by rw [set_prob_cur_vars, hcv1]; exact hok.lvl_len,
                    by rw [set_prob_cur_vars, hcv1]; exact hok.rsns_len,
                    by rw [set_prob_cur_vars, hcv1]; exact hok.trl_len,
                    by rw [set_prob_cur_vars, hcv1]; exact hok.tpos_len,
                    by rw [set_prob_cur_vars, hcv1]; exact hok.qs_len,
                    by rw [set_prob_cur_vars, hcv1]; exact hok.hp_len,
                    by rw [set_prob_cur_vars, hcv1]; exact hok.ps_len,
                    by rw [set_prob_cur_vars, hcv1]; exact hok.sc_len⟩
                have hlt2 : target_lvl.toNat < sn2.h.cur_level.toNat := by
                  dsimp only [sn2, h2]
                  rw [set_prob_cur_level, hcl1]
                  exact Nat.lt_of_not_le hc
                refine LeanQbe.T.wp_call_of_spec _ _
                  (hBtRaw target_lvl sn2 R m2 _ _ hok2 hlt2 hInv2 hm2' ?_)
                dsimp only
                intro ta' ba' hl' unass' qsi' qss' te' prop' vals' ptgt' pbst' lvl' rsns' trl'
                  tpos' hp' ps' m3 hsh3 hr3 hInv3 hm3
                let h3 := ((backtrackRawHdrSet h2 hl' unass' qsi' qss' te' prop'
                  target_lvl).set_target_assigned ta').set_best_assigned ba'
                let sn3 : BtSnap :=
                  { h := h3, vals := vals', ptgt := ptgt', pbst := pbst',
                    lvl := lvl', rsns := rsns', trl := trl', tpos := tpos',
                    hp := hp', ps := ps' }
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      rename_i m4 hm4
                      have hprob1 : sn1.h.probing = h.probing := by
                        rw [hsn1_eq]; exact htb1.2.2.2.2.2.2.2.2
                      have hfin_hdr : h3.set_probing h.probing =
                          backtrackHdrSet h ta' ba' hl' unass' qsi' qss' te' prop' target_lvl := by
                        dsimp only [h3, h2]; rw [hsn1_eq]
                        exact hdr_tb_repack h ta1 ba1 ta' ba' hl' unass' qsi' qss' te' prop'
                          target_lvl
                      have hfields : h3.target_assigned = ta' ∧ h3.best_assigned = ba' ∧
                          h3.heap_len = hl' ∧ h3.unassigned = unass' ∧
                          h3.q_search_idx = qsi' ∧ h3.q_search_stamp = qss' ∧
                          h3.trail_end = te' ∧ h3.propagated = prop' := by
                        dsimp only [h3]; cases h2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                      let h_fin := backtrackHdrSet h ta' ba' hl' unass' qsi' qss' te' prop'
                        target_lvl
                      let sn' : BtSnap := { sn3 with h := h_fin }
                      have hfin_f := backtrackHdrSet_fields h ta' ba' hl' unass' qsi' qss' te' prop'
                        target_lvl
                      have hhdr_self : sn'.h = backtrackHdrSet h sn'.h.target_assigned
                          sn'.h.best_assigned sn'.h.heap_len sn'.h.unassigned sn'.h.q_search_idx
                          sn'.h.q_search_stamp sn'.h.trail_end sn'.h.propagated target_lvl := by
                        dsimp only [sn', h_fin]
                        rw [hfin_f.1, hfin_f.2.1, hfin_f.2.2.1, hfin_f.2.2.2.1,
                          hfin_f.2.2.2.2.1, hfin_f.2.2.2.2.2.1, hfin_f.2.2.2.2.2.2.1,
                          hfin_f.2.2.2.2.2.2.2]
                      have hcfg4 : h_fin.cfg = h3.cfg := by
                        dsimp only [h_fin]; rw [← hfin_hdr, FullHdr.cfg_set_probing]
                      have hInv4 : Inv sn' := by
                        dsimp only [sn', h_fin]; exact hfin_hdr ▸ hInv_prob _ h.probing hInv3
                      have hm4' : (BacktrackMem p h_fin vals' ptgt' pbst' fl lvl' rsns' trl' tpos'
                          qs ftrl hp' ps' sc ⋆ (F ⋆ R)) m4 := by
                        have hm4_rw := hm4
                        change (Eq ((h3.set_probing sn1.h.probing).toBytes.At p) ⋆
                          (array (t := i8) h3.values vals' ⋆
                          (array (t := i8) h3.phases_target ptgt' ⋆
                          (array (t := i8) h3.phases_best pbst' ⋆
                          (array (t := i32) h3.flags fl ⋆ (array (t := i32) h3.level lvl' ⋆
                          (array (t := i32) h3.reason rsns' ⋆ (array (t := i32) h3.trail trl' ⋆
                          (array (t := i32) h3.trail_pos tpos' ⋆ (array (t := i32) h3.q_stamp qs ⋆
                          (array (t := i32) h3.frame_trail ftrl ⋆ (array (t := i32) h3.heap hp' ⋆
                          (array (t := i32) h3.pos ps' ⋆
                          (array64 h3.score sc ⋆ (F ⋆ R))))))))))))))) m4 at hm4_rw
                        rw [hprob1, hfin_hdr] at hm4_rw
                        exact btMem_hdr_congr hcfg4 hm4_rw
                      have hsn1_heq : BtSaveHdrEq h sn1.h := by
                        dsimp only [BtSaveHdrEq]; rw [hsn1_eq]; cases h; rfl
                      have hsn3_heq : BtRawHdrEq target_lvl sn2.h sn3.h := by
                        dsimp only [BtRawHdrEq, sn3, sn2]
                        rw [hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2.1,
                          hfields.2.2.2.2.1, hfields.2.2.2.2.2.1, hfields.2.2.2.2.2.2.1,
                          hfields.2.2.2.2.2.2.2]
                      have htr : BtAcTrace SaveR RawR target_lvl sn0 sn' :=
                        .onePass hsh1 hr1 hsn1_heq ⟨hsh3, hr3, hsn3_heq, by
                          dsimp only [sn', h_fin]; rw [← hfin_hdr]⟩
                      exact hPost sn' m4 hhdr_self htr hInv4 hm4'
        · intro Js hJs
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i _ hprob hstab m1 hm1
                exact bt_ac_back_lt_branch Γ F Inv SaveR RawR hSave hBtRaw hInv_prob hok
                  hprob hstab hc hlt_cl hInv0 hm1 hPost
            · ftactic =>
                have hm' : (BacktrackMem p h vals ptgt pbst fl lvl rsns trl tpos qs ftrl
                    hp ps sc ⋆ (F ⋆ R)) m := hm
                refine LeanQbe.T.wp_call_of_spec _ _
                  (hSave sn0 R m _ _ (btOk_to_savePhasesOk hok) hInv0 hm'
                    fun ta1 ba1 ptgt1 pbst1 m1 hsh1 hr1 hInv1 hm1 => ?_)
                let h1 := (h.set_target_assigned ta1).set_best_assigned ba1
                let sn1 : BtSnap := { sn0 with h := h1, ptgt := ptgt1, pbst := pbst1 }
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact ⟨sn1, ta1, ba1, hsh1, hr1, rfl, hInv1, hm1⟩
            · ftactic =>
                exact ⟨sn0, h.target_assigned, h.best_assigned,
                  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
                  hSave_noop sn0 (Or.inr ‹_›), by cases h; rfl, hInv0, hm⟩
            · ftactic =>
                exact ⟨sn0, h.target_assigned, h.best_assigned,
                  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
                  hSave_noop sn0 (Or.inl ‹_›), by cases h; rfl, hInv0, hm⟩

/-- WP soundness proof for `kissat_backtrack_after_conflict`. -/
public theorem kissat_backtrack_after_conflict_wp (Γ : Env)
    (hSave : Γ.Has "kissat_update_target_and_best_phases" updateTargetAndBestPhasesSpec)
    (hBtRaw : Γ.Has "kissat_backtrack_without_updating_phases" backtrackWithoutUpdatingPhasesSpec) :
    ∀ a m Q X, backtrackAfterConflictSpec a m Q X →
      Func.wp Γ kissat_backtrack_after_conflict_body a m Q X := by
  rintro ⟨p, target_lvl, ⟨⟩⟩ m Q X
    ⟨h, vals, ptgt, pbst, fl, lvl, rsns, trl, tpos, qs, ftrl, hp, ps, sc, R, hok, hm, hPost⟩
  rw [← Std.ExtHashMap.emp_sep R] at hm
  refine kissat_backtrack_after_conflict_wp_framed Γ Std.ExtHashMap.emp (fun _ => True)
    (fun _ _ => True) (CanonBtRawR ftrl)
    (btSaveCall_of_spec hSave) (btRawCall_of_spec hBtRaw) (fun _ _ _ => trivial)
    (fun _ _ => trivial)
    (sn0 := ⟨h, vals, ptgt, pbst, lvl, rsns, trl, tpos, hp, ps⟩) (R := R)
    hok trivial hm ?_
  by_cases hc : h.cur_level.toNat ≤ target_lvl.toNat
  · simp only [hc, ↓reduceIte] at hPost ⊢
    exact hPost
  · simp only [hc, ↓reduceIte] at hPost ⊢
    intro sn' m' hhdr htr _ hm'
    rw [Std.ExtHashMap.emp_sep R] at hm'
    have hlt_cl : target_lvl.toNat < h.cur_level.toNat := Nat.lt_of_not_le hc
    have hcl_pos : 1 ≤ h.cur_level.toNat := by omega
    have hback_lt_cl : (h.cur_level - 1#64).toNat < h.cur_level.toNat := by
      have h1 : (1#64).toNat ≤ h.cur_level.toNat := by simpa using hcl_pos
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h1)]
      show h.cur_level.toNat - 1 < h.cur_level.toNat; omega
    have hpost' : BacktrackPost h vals ptgt pbst lvl rsns trl tpos ftrl hp ps target_lvl
        sn'.h.heap_len sn'.h.unassigned sn'.h.q_search_idx sn'.h.q_search_stamp sn'.h.trail_end
        sn'.h.propagated sn'.vals sn'.ptgt sn'.pbst sn'.lvl sn'.rsns sn'.trl sn'.tpos
        sn'.hp sn'.ps := by
      refine (match htr with
      | .onePass (sn1 := sn1) (sn3 := sn3) hsh1 _ hheq1 ⟨hsh3, hr3, hheq3, hsn'⟩ => by
        have hraw := hr3
        dsimp only [CanonBtRawR] at hraw
        dsimp only [BtSaveHdrEq] at hheq1
        rw [hheq1, hsh1.1, hsh1.2.2.2.1, hsh1.2.2.2.2.1, hsh1.2.2.2.2.2.1, hsh1.2.2.2.2.2.2.1,
          hsh1.2.2.2.2.2.2.2.1, hsh1.2.2.2.2.2.2.2.2] at hraw
        have hraw' := btRawPost_tb_prob1 hraw
        have hsn_f : sn'.h.heap_len = sn3.h.heap_len ∧ sn'.h.unassigned = sn3.h.unassigned ∧
            sn'.h.q_search_idx = sn3.h.q_search_idx ∧
            sn'.h.q_search_stamp = sn3.h.q_search_stamp ∧
            sn'.h.trail_end = sn3.h.trail_end ∧ sn'.h.propagated = sn3.h.propagated ∧
            sn'.vals = sn3.vals ∧ sn'.ptgt = sn3.ptgt ∧ sn'.pbst = sn3.pbst ∧
            sn'.lvl = sn3.lvl ∧ sn'.rsns = sn3.rsns ∧ sn'.trl = sn3.trl ∧
            sn'.tpos = sn3.tpos ∧ sn'.hp = sn3.hp ∧ sn'.ps = sn3.ps := by
          rw [hsn']; cases sn3.h
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨(hsn_f.2.2.2.2.2.2.2.1 ▸ hsh3.2.1).trans hsh1.2.1,
          (hsn_f.2.2.2.2.2.2.2.2.1 ▸ hsh3.2.2.1).trans hsh1.2.2.1, ?_⟩
        rw [hsn_f.1, hsn_f.2.1, hsn_f.2.2.1, hsn_f.2.2.2.1, hsn_f.2.2.2.2.1, hsn_f.2.2.2.2.2.1,
          hsn_f.2.2.2.2.2.2.1, hsn_f.2.2.2.2.2.2.2.2.2.1, hsn_f.2.2.2.2.2.2.2.2.2.2.1,
          hsn_f.2.2.2.2.2.2.2.2.2.2.2.1, hsn_f.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hsn_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsn_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
        exact hraw'
      | .oneStep (sn1r := sn1r) hprob hstab hback_eq ⟨hsh1r, hr1r, hheq1r, hsh2s, _, hheq2s⟩ => by
        have h2f := btSaveHdrEq_fields hheq2s
        have hraw1 : BacktrackRawPost (h.set_probing 1#64) vals lvl rsns trl tpos ftrl hp ps
            (h.cur_level - 1#64) sn1r.h.heap_len sn1r.h.unassigned sn1r.h.q_search_idx
            sn1r.h.q_search_stamp sn1r.h.trail_end sn1r.h.propagated sn1r.vals sn1r.lvl sn1r.rsns
            sn1r.trl sn1r.tpos sn1r.hp sn1r.ps := hr1r
        rw [hback_eq] at hraw1
        have hraw1' := btRawPost_of_prob1 hraw1
        refine ⟨hsh2s.2.1.trans hsh1r.2.1, hsh2s.2.2.1.trans hsh1r.2.2.1, ?_⟩
        rw [h2f.2.2.2.2.1, h2f.2.2.2.2.2.1, h2f.2.2.2.2.2.2.1, h2f.2.2.2.2.2.2.2.1,
          h2f.2.2.1, h2f.2.2.2.2.2.2.2.2.1, hsh2s.1, hsh2s.2.2.2.1, hsh2s.2.2.2.2.1,
          hsh2s.2.2.2.2.2.1, hsh2s.2.2.2.2.2.2.1, hsh2s.2.2.2.2.2.2.2.1,
          hsh2s.2.2.2.2.2.2.2.2]
        exact hraw1'
      | .twoStep (sn1r := sn1r) (sn3s := sn3s) (sn5r := sn5r) hprob hstab htgt_lt
          ⟨hsh1r, hr1r, hheq1r, hsh2s, _, hheq2s, hsh5r, hr5r, hheq5r, hsn'⟩ => by
        have hpost1 := btRawPost_of_prob1 (by exact hr1r)
        have h1f := hheq1r
        dsimp only [BtRawHdrEq] at h1f
        have h2f := hheq2s
        dsimp only [BtSaveHdrEq] at h2f
        have hpost2 := hr5r
        dsimp only [CanonBtRawR] at hpost2
        rw [h2f, h1f, hsh2s.1, hsh2s.2.2.2.1, hsh2s.2.2.2.2.1, hsh2s.2.2.2.2.2.1,
          hsh2s.2.2.2.2.2.2.1, hsh2s.2.2.2.2.2.2.2.1, hsh2s.2.2.2.2.2.2.2.2] at hpost2
        have hcomp := btRawPost_compose hok hstab hback_lt_cl htgt_lt hpost1 hpost2
        have hsn_f : sn'.h.heap_len = sn5r.h.heap_len ∧ sn'.h.unassigned = sn5r.h.unassigned ∧
            sn'.h.q_search_idx = sn5r.h.q_search_idx ∧
            sn'.h.q_search_stamp = sn5r.h.q_search_stamp ∧
            sn'.h.trail_end = sn5r.h.trail_end ∧ sn'.h.propagated = sn5r.h.propagated ∧
            sn'.vals = sn5r.vals ∧ sn'.ptgt = sn5r.ptgt ∧ sn'.pbst = sn5r.pbst ∧
            sn'.lvl = sn5r.lvl ∧ sn'.rsns = sn5r.rsns ∧ sn'.trl = sn5r.trl ∧
            sn'.tpos = sn5r.tpos ∧ sn'.hp = sn5r.hp ∧ sn'.ps = sn5r.ps := by
          rw [hsn']; cases sn5r.h
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨(hsn_f.2.2.2.2.2.2.2.1 ▸ hsh5r.2.1).trans (hsh2s.2.1.trans hsh1r.2.1),
          (hsn_f.2.2.2.2.2.2.2.2.1 ▸ hsh5r.2.2.1).trans (hsh2s.2.2.1.trans hsh1r.2.2.1), ?_⟩
        rw [hsn_f.1, hsn_f.2.1, hsn_f.2.2.1, hsn_f.2.2.2.1, hsn_f.2.2.2.2.1, hsn_f.2.2.2.2.2.1,
          hsn_f.2.2.2.2.2.2.1, hsn_f.2.2.2.2.2.2.2.2.2.1, hsn_f.2.2.2.2.2.2.2.2.2.2.1,
          hsn_f.2.2.2.2.2.2.2.2.2.2.2.1, hsn_f.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hsn_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsn_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
        exact hcomp)
    have hm'' : (BacktrackMem p (backtrackHdrSet h sn'.h.target_assigned sn'.h.best_assigned
        sn'.h.heap_len sn'.h.unassigned sn'.h.q_search_idx sn'.h.q_search_stamp sn'.h.trail_end
        sn'.h.propagated target_lvl) sn'.vals sn'.ptgt sn'.pbst fl sn'.lvl sn'.rsns sn'.trl sn'.tpos
        qs ftrl sn'.hp sn'.ps sc ⋆ R) m' := hm'
    exact hPost sn'.h.target_assigned sn'.h.best_assigned sn'.h.heap_len sn'.h.unassigned
      sn'.h.q_search_idx sn'.h.q_search_stamp sn'.h.trail_end sn'.h.propagated
      sn'.vals sn'.ptgt sn'.pbst sn'.lvl sn'.rsns sn'.trl sn'.tpos sn'.hp sn'.ps m' hpost' hm''

end LeanQbe.T.Examples.Kissat.Proofs.Backtrack
