/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.Base
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_update_target_and_best_phases
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack_without_updating_phases
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack
public import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.Basic
public import LeanQbe.T.Examples.Kissat.Src.Backtrack
public import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.Deps
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_backtrack`

(`Proofs/Backtrack/kissat_backtrack.lean`, `set_option framecalc.check true`,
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

private theorem savePhases_preserves_fields (h : FullHdr) :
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

private theorem savePhases_probing1_fields (h : FullHdr) :
    ((savePhasesHdrSet h).set_probing 1#64).cur_vars = h.cur_vars ∧
    ((savePhasesHdrSet h).set_probing 1#64).max_vars = h.max_vars ∧
    ((savePhasesHdrSet h).set_probing 1#64).trail_end = h.trail_end ∧
    ((savePhasesHdrSet h).set_probing 1#64).cur_level = h.cur_level ∧
    ((savePhasesHdrSet h).set_probing 1#64).heap_len = h.heap_len ∧
    ((savePhasesHdrSet h).set_probing 1#64).q_search_idx = h.q_search_idx ∧
    ((savePhasesHdrSet h).set_probing 1#64).q_search_stamp = h.q_search_stamp ∧
    ((savePhasesHdrSet h).set_probing 1#64).stable = h.stable := by
  have hs := savePhases_preserves_fields h
  cases hsp : savePhasesHdrSet h
  simp only [hsp] at hs
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1⟩

private theorem btTrailInv_of_fields {h1 h2 : FullHdr} {vals : List (BitVec 8)}
    {lvl trl tpos ftrl : List (BitVec 32)}
    (hcv : h1.cur_vars = h2.cur_vars) (hte : h1.trail_end = h2.trail_end)
    (hcl : h1.cur_level = h2.cur_level)
    (inv : BacktrackTrailInv h1 vals lvl trl tpos ftrl) :
    BacktrackTrailInv h2 vals lvl trl tpos ftrl :=
  ⟨by rw [← hte, ← hcv]; exact inv.trail_lits_lt,
   by rw [← hte]; exact inv.trail_vars_nodup,
   by rw [← hcv]; exact inv.vals_domain,
   by rw [← hcv]; exact inv.vals_neg_iff,
   by rw [← hte]; exact inv.trail_vals_true,
   by rw [← hcv, ← hte]; exact inv.vals_pos_on_trail,
   by rw [← hcv, ← hcl]; exact inv.vals_lvl_le,
   by rw [← hte]; exact inv.trail_pos_inv,
   by rw [← hcl, ← hte]; exact inv.frame_trail_lt,
   by rw [← hcl]; exact inv.frame_trail_mono,
   by rw [← hcl]; exact inv.frame_trail_before_lt⟩

private theorem btOk_after_savePhases {h : FullHdr} {vals ptgt pbst : List (BitVec 8)}
    {fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32)} {sc : List (BitVec 64)}
    {target_lvl : BitVec 64}
    (hok : BacktrackOk h vals ptgt pbst fl lvl rsns trl tpos qs ftrl hp ps sc target_lvl) :
    BacktrackRawOk ((savePhasesHdrSet h).set_probing 1#64) vals fl lvl rsns trl tpos qs ftrl
      hp ps sc target_lvl := by
  obtain ⟨hcv, hmv, hte, hcl, _, _, _, _⟩ := savePhases_probing1_fields h
  exact ⟨by rw [hcv, hmv]; exact hok.cur_vars_le,
    by rw [hmv]; exact hok.max_vars_lt,
    by rw [hte, hcv]; exact hok.trail_end_le,
    fun hlt => by
      rw [hcl] at hlt
      have hmv_lt := hok.target_lvl_lt hlt
      refine ⟨by rw [hmv]; exact hmv_lt, ?_⟩
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hmv_lt 1) hok.ftrl_len,
    by rw [hcv]; exact hok.vals_len,
    by rw [hcv]; exact hok.fl_len,
    by rw [hcv]; exact hok.lvl_len,
    by rw [hcv]; exact hok.rsns_len,
    by rw [hcv]; exact hok.trl_len,
    by rw [hcv]; exact hok.tpos_len,
    by rw [hcv]; exact hok.qs_len,
    by rw [hcv]; exact hok.hp_len,
    by rw [hcv]; exact hok.ps_len,
    by rw [hcv]; exact hok.sc_len⟩

private theorem rawHdr_cur_vars (h : FullHdr) (hl unass qsi qss te prop cl : BitVec 64) :
    (backtrackRawHdrSet h hl unass qsi qss te prop cl).cur_vars = h.cur_vars := by
  cases h; rfl

private theorem rawHdr_trail_end (h : FullHdr) (hl unass qsi qss te prop cl : BitVec 64) :
    (backtrackRawHdrSet h hl unass qsi qss te prop cl).trail_end = te := by
  cases h; rfl

private theorem rawHdr_cur_level (h : FullHdr) (hl unass qsi qss te prop cl : BitVec 64) :
    (backtrackRawHdrSet h hl unass qsi qss te prop cl).cur_level = cl := by
  cases h; rfl

private theorem btRawPost_after_savePhases {h : FullHdr} {vals : List (BitVec 8)}
    {lvl rsns trl tpos ftrl hp ps : List (BitVec 32)}
    {target_lvl hl' unass' qsi' qss' te' prop' : BitVec 64} {vals' : List (BitVec 8)}
    {lvl' rsns' trl' tpos' hp' ps' : List (BitVec 32)}
    (hpost : BacktrackRawPost ((savePhasesHdrSet h).set_probing 1#64) vals lvl rsns trl tpos ftrl
      hp ps target_lvl hl' unass' qsi' qss' te' prop' vals' lvl' rsns' trl' tpos' hp' ps') :
    BacktrackRawPost h vals lvl rsns trl tpos ftrl hp ps target_lvl
      hl' unass' qsi' qss' te' prop' vals' lvl' rsns' trl' tpos' hp' ps' := by
  obtain ⟨hcv, _, hte, hcl, hun, hqi, hqs, hst⟩ := savePhases_probing1_fields h
  unfold BacktrackRawPost at hpost ⊢
  rw [hcv, hte, hun, hqi, hqs, hst] at hpost
  refine ⟨hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1, hpost.2.2.2.2.1, hpost.2.2.2.2.2.1,
    hpost.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.1,
    hpost.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.2.1,
    hpost.2.2.2.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fun inv => ?_⟩
  have inv1 : BacktrackTrailInv ((savePhasesHdrSet h).set_probing 1#64) vals lvl trl tpos ftrl :=
    btTrailInv_of_fields hcv.symm hte.symm hcl.symm inv
  have hr := hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2 inv1
  have hinv_f : BacktrackTrailInv (backtrackRawHdrSet h hl' unass' qsi' qss' te' prop' target_lvl)
      vals' lvl' trl' tpos' ftrl :=
    btTrailInv_of_fields
      (by rw [rawHdr_cur_vars, rawHdr_cur_vars]; exact hcv)
      (by rw [rawHdr_trail_end, rawHdr_trail_end])
      (by rw [rawHdr_cur_level, rawHdr_cur_level]) hr.1
  exact ⟨hinv_f, hr.2⟩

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
  unfold BacktrackMem
  rw [show h1.values = h2.values from congrArg (·.values) hcfg,
    show h1.phases_target = h2.phases_target from congrArg (·.phases_target) hcfg,
    show h1.phases_best = h2.phases_best from congrArg (·.phases_best) hcfg,
    show h1.flags = h2.flags from congrArg (·.flags) hcfg,
    show h1.level = h2.level from congrArg (·.level) hcfg,
    show h1.reason = h2.reason from congrArg (·.reason) hcfg,
    show h1.trail = h2.trail from congrArg (·.trail) hcfg,
    show h1.trail_pos = h2.trail_pos from congrArg (·.trail_pos) hcfg,
    show h1.q_stamp = h2.q_stamp from congrArg (·.q_stamp) hcfg,
    show h1.frame_trail = h2.frame_trail from congrArg (·.frame_trail) hcfg,
    show h1.heap = h2.heap from congrArg (·.heap) hcfg,
    show h1.pos = h2.pos from congrArg (·.pos) hcfg,
    show h1.score = h2.score from congrArg (·.score) hcfg]
  fperm [BacktrackMem] hm

private theorem ta_ba_preserves_fields (h : FullHdr) (ta ba : BitVec 64) :
    let h1 := (h.set_target_assigned ta).set_best_assigned ba
    h1.cur_vars = h.cur_vars ∧ h1.max_vars = h.max_vars ∧ h1.trail_end = h.trail_end ∧
    h1.cur_level = h.cur_level ∧ h1.heap_len = h.heap_len ∧ h1.q_search_idx = h.q_search_idx ∧
    h1.q_search_stamp = h.q_search_stamp ∧ h1.stable = h.stable ∧ h1.probing = h.probing ∧
    h1.cfg = h.cfg := by
  cases h; simp [FullHdr.set_target_assigned, FullHdr.set_best_assigned, FullHdr.cfg]

private theorem ta_ba_probing1_fields (h : FullHdr) (ta ba : BitVec 64) :
    let h2 := ((h.set_target_assigned ta).set_best_assigned ba).set_probing 1#64
    h2.cur_vars = h.cur_vars ∧ h2.max_vars = h.max_vars ∧ h2.trail_end = h.trail_end ∧
    h2.cur_level = h.cur_level ∧ h2.heap_len = h.heap_len ∧ h2.q_search_idx = h.q_search_idx ∧
    h2.q_search_stamp = h.q_search_stamp ∧ h2.stable = h.stable := by
  cases h; simp [FullHdr.set_target_assigned, FullHdr.set_best_assigned, FullHdr.set_probing]

private theorem btOk_after_ta_ba {h : FullHdr} {vals ptgt pbst : List (BitVec 8)}
    {fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32)} {sc : List (BitVec 64)}
    {target_lvl ta ba : BitVec 64}
    (hok : BacktrackOk h vals ptgt pbst fl lvl rsns trl tpos qs ftrl hp ps sc target_lvl) :
    BacktrackRawOk (((h.set_target_assigned ta).set_best_assigned ba).set_probing 1#64)
      vals fl lvl rsns trl tpos qs ftrl hp ps sc target_lvl := by
  obtain ⟨hcv, hmv, hte, hcl, _, _, _, _⟩ := ta_ba_probing1_fields h ta ba
  exact ⟨by rw [hcv, hmv]; exact hok.cur_vars_le, by rw [hmv]; exact hok.max_vars_lt,
    by rw [hte, hcv]; exact hok.trail_end_le,
    fun hlt => by
      rw [hcl] at hlt
      have hmv_lt := hok.target_lvl_lt hlt
      exact ⟨by rw [hmv]; exact hmv_lt, Nat.lt_of_lt_of_le (Nat.add_lt_add_right hmv_lt 1)
        hok.ftrl_len⟩,
    by rw [hcv]; exact hok.vals_len, by rw [hcv]; exact hok.fl_len,
    by rw [hcv]; exact hok.lvl_len, by rw [hcv]; exact hok.rsns_len,
    by rw [hcv]; exact hok.trl_len, by rw [hcv]; exact hok.tpos_len,
    by rw [hcv]; exact hok.qs_len, by rw [hcv]; exact hok.hp_len,
    by rw [hcv]; exact hok.ps_len, by rw [hcv]; exact hok.sc_len⟩

private theorem btRawPost_after_ta_ba {h : FullHdr} {vals : List (BitVec 8)}
    {lvl rsns trl tpos ftrl hp ps : List (BitVec 32)}
    {target_lvl ta ba hl' unass' qsi' qss' te' prop' : BitVec 64}
    {vals' : List (BitVec 8)} {lvl' rsns' trl' tpos' hp' ps' : List (BitVec 32)}
    (hpost : BacktrackRawPost (((h.set_target_assigned ta).set_best_assigned ba).set_probing 1#64)
      vals lvl rsns trl tpos ftrl hp ps target_lvl hl' unass' qsi' qss' te' prop'
      vals' lvl' rsns' trl' tpos' hp' ps') :
    BacktrackRawPost h vals lvl rsns trl tpos ftrl hp ps target_lvl
      hl' unass' qsi' qss' te' prop' vals' lvl' rsns' trl' tpos' hp' ps' := by
  obtain ⟨hcv, _, hte, hcl, hun, hqi, hqs, hst⟩ := ta_ba_probing1_fields h ta ba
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

private theorem hdr_ta_ba_repack (h : FullHdr)
    (ta1 ba1 ta2 ba2 hl unass qsi qss te prop cl : BitVec 64) :
    (((backtrackRawHdrSet (((h.set_target_assigned ta1).set_best_assigned ba1).set_probing 1#64)
      hl unass qsi qss te prop cl).set_target_assigned ta2).set_best_assigned ba2).set_probing
        h.probing =
      backtrackHdrSet h ta2 ba2 hl unass qsi qss te prop cl := by
  cases h; rfl

/-- Frame-parameterized WP proof for `kissat_backtrack` over `BacktrackMem ⋆ (F ⋆ R)`. -/
public theorem kissat_backtrack_wp_framed (Γ : Env)
    {p target_lvl : BitVec 64} {fl qs ftrl : List (BitVec 32)} {sc : List (BitVec 64)}
    (F : Mem 64 → Prop) (Inv : BtSnap → Prop)
    (SaveR : BtSnap → BtSnap → Prop) (RawR : BitVec 64 → BtSnap → BtSnap → Prop)
    (hSave : BtSaveCall p fl qs ftrl sc F Inv SaveR Γ)
    (hBtRaw : BtRawCall p fl qs ftrl sc F Inv RawR Γ)
    (hInv_prob : ∀ sn p', Inv sn → Inv { sn with h := sn.h.set_probing p' })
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
        ∀ sn1 sn3 m',
          let h' := backtrackHdrSet sn0.h sn3.h.target_assigned sn3.h.best_assigned
            sn3.h.heap_len sn3.h.unassigned sn3.h.q_search_idx sn3.h.q_search_stamp
            sn3.h.trail_end sn3.h.propagated target_lvl
          let sn2 := { sn1 with h := sn1.h.set_probing 1#64 }
          let sn' := { sn3 with h := h' }
          BtSaveShape sn0 sn1 → SaveR sn0 sn1 → BtSaveHdrEq sn0.h sn1.h →
          BtRawShape sn2 sn3 → RawR target_lvl sn2 sn3 → BtRawHdrEq target_lvl sn2.h sn3.h →
          Inv sn' →
          (BacktrackMem p h' sn'.vals sn'.ptgt sn'.pbst fl sn'.lvl sn'.rsns sn'.trl sn'.tpos
            qs ftrl sn'.hp sn'.ps sc ⋆ (F ⋆ R)) m' → Q () m') :
    Func.wp Γ kissat_backtrack_body (p, target_lvl, ()) m Q X := by
  rcases sn0 with ⟨h, vals, ptgt, pbst, lvl, rsns, trl, tpos, hp, ps⟩
  dsimp only at hok hInv0 hm hPost
  unfold kissat_backtrack_body
  dsimp only [Func.wp]
  sym =>
    fsteps_nogrp
    · ftactic =>
        simp only [hc, ↓reduceIte] at hPost
        exact hPost
    · ftactic =>
        simp only [hc, ↓reduceIte] at hPost
        let sn0 : BtSnap := ⟨h, vals, ptgt, pbst, lvl, rsns, trl, tpos, hp, ps⟩
        refine LeanQbe.T.wp_call_of_spec _ _
          (hSave sn0 R m _ _ (btOk_to_savePhasesOk hok) hInv0 hm
            fun ta1 ba1 ptgt1 pbst1 m1 hsh1 hr1 hInv1 hm1 => ?_)
        let h1 := (h.set_target_assigned ta1).set_best_assigned ba1
        let sn1 : BtSnap := { sn0 with h := h1, ptgt := ptgt1, pbst := pbst1 }
        have hs1 := ta_ba_preserves_fields h ta1 ba1
        sym =>
          fsteps_nogrp
          · ftactic =>
              rename_i m2 hm2
              let h2 := h1.set_probing 1#64
              let sn2 : BtSnap := { sn1 with h := h2 }
              have hInv2 : Inv sn2 := hInv_prob _ 1#64 hInv1
              have hcfg2 : h2.cfg = h1.cfg := FullHdr.cfg_set_probing h1 1#64
              have hm2' :
                  (BacktrackMem p h2 vals ptgt1 pbst1 fl lvl rsns trl tpos qs ftrl hp ps sc ⋆
                    (F ⋆ R)) m2 :=
                btMem_hdr_congr (h2 := h1) hcfg2 hm2
              clear hm2
              have hlt2 : target_lvl.toNat < sn2.h.cur_level.toNat := by
                dsimp only [sn2]
                rw [(ta_ba_probing1_fields h ta1 ba1).2.2.2.1]
                exact Nat.lt_of_not_le hc
              refine LeanQbe.T.wp_call_of_spec _ _
                (hBtRaw target_lvl sn2 R m2 _ _ (btOk_after_ta_ba hok) hlt2 hInv2 hm2' ?_)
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
                    have hfin_hdr : h3.set_probing h.probing =
                        backtrackHdrSet h ta' ba' hl' unass' qsi' qss' te' prop' target_lvl :=
                      hdr_ta_ba_repack h ta1 ba1 ta' ba' hl' unass' qsi' qss' te' prop' target_lvl
                    have hfields : h3.target_assigned = ta' ∧ h3.best_assigned = ba' ∧
                        h3.heap_len = hl' ∧ h3.unassigned = unass' ∧
                        h3.q_search_idx = qsi' ∧ h3.q_search_stamp = qss' ∧
                        h3.trail_end = te' ∧ h3.propagated = prop' := by
                      dsimp only [h3]; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                    have hhdr' : h3.set_probing h.probing =
                        backtrackHdrSet h sn3.h.target_assigned sn3.h.best_assigned
                          sn3.h.heap_len sn3.h.unassigned sn3.h.q_search_idx
                          sn3.h.q_search_stamp sn3.h.trail_end sn3.h.propagated target_lvl := by
                      dsimp only [sn3]
                      rw [hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2.1,
                        hfields.2.2.2.2.1, hfields.2.2.2.2.2.1, hfields.2.2.2.2.2.2.1,
                        hfields.2.2.2.2.2.2.2]
                      exact hfin_hdr
                    have hcfg4 : (backtrackHdrSet h ta' ba' hl' unass' qsi' qss' te' prop'
                        target_lvl).cfg = h3.cfg := by
                      rw [← hfin_hdr, FullHdr.cfg_set_probing]
                    have hInv4 : Inv { sn3 with h := (backtrackHdrSet h sn3.h.target_assigned
                        sn3.h.best_assigned sn3.h.heap_len sn3.h.unassigned sn3.h.q_search_idx
                        sn3.h.q_search_stamp sn3.h.trail_end sn3.h.propagated target_lvl) } :=
                      hhdr' ▸ hInv_prob _ h.probing hInv3
                    rw [hfin_hdr] at hm4
                    have hm4' := btMem_hdr_congr hcfg4 hm4
                    have hm4'' : (BacktrackMem p (backtrackHdrSet h sn3.h.target_assigned
                        sn3.h.best_assigned sn3.h.heap_len sn3.h.unassigned sn3.h.q_search_idx
                        sn3.h.q_search_stamp sn3.h.trail_end sn3.h.propagated target_lvl)
                        vals' ptgt' pbst' fl lvl' rsns' trl' tpos' qs ftrl hp' ps' sc ⋆
                        (F ⋆ R)) m4 := by
                      dsimp only [sn3]
                      rwa [hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2.1,
                        hfields.2.2.2.2.1, hfields.2.2.2.2.2.1, hfields.2.2.2.2.2.2.1,
                        hfields.2.2.2.2.2.2.2]
                    have hsn1_heq : BtSaveHdrEq h sn1.h := by
                      dsimp only [BtSaveHdrEq, sn1, h1]; cases h; rfl
                    have hsn3_heq : BtRawHdrEq target_lvl h2 sn3.h := by
                      dsimp only [BtRawHdrEq, sn3]
                      rw [hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2.1,
                        hfields.2.2.2.2.1, hfields.2.2.2.2.2.1, hfields.2.2.2.2.2.2.1,
                        hfields.2.2.2.2.2.2.2]
                    exact hPost sn1 sn3 m4 hsh1 hr1 hsn1_heq hsh3 hr3 hsn3_heq hInv4 hm4''

/-- WP soundness proof for `kissat_backtrack`. -/
public theorem kissat_backtrack_wp (Γ : Env)
    (hSave : Γ.Has "kissat_update_target_and_best_phases" updateTargetAndBestPhasesSpec)
    (hBtRaw : Γ.Has "kissat_backtrack_without_updating_phases" backtrackWithoutUpdatingPhasesSpec) :
    ∀ a m Q X, backtrackSpec a m Q X → Func.wp Γ kissat_backtrack_body a m Q X := by
  rintro ⟨p, target_lvl, ⟨⟩⟩ m Q X
    ⟨h, vals, ptgt, pbst, fl, lvl, rsns, trl, tpos, qs, ftrl, hp, ps, sc, R, hok, hm, hPost⟩
  rw [← Std.ExtHashMap.emp_sep R] at hm
  refine kissat_backtrack_wp_framed Γ Std.ExtHashMap.emp (fun _ => True)
    (fun _ _ => True) (CanonBtRawR ftrl)
    (btSaveCall_of_spec hSave) (btRawCall_of_spec hBtRaw) (fun _ _ _ => trivial)
    (sn0 := ⟨h, vals, ptgt, pbst, lvl, rsns, trl, tpos, hp, ps⟩) (R := R)
    hok trivial hm ?_
  by_cases hc : h.cur_level.toNat ≤ target_lvl.toNat
  · simp only [hc, ↓reduceIte] at hPost ⊢
    exact hPost
  · simp only [hc, ↓reduceIte] at hPost ⊢
    intro sn1 sn3 m' hsh1 _ hheq1 hsh3 hr3 _ _ hm'
    rw [Std.ExtHashMap.emp_sep R] at hm'
    dsimp only [CanonBtRawR] at hr3
    have hpost' : BacktrackPost h vals ptgt pbst lvl rsns trl tpos ftrl hp ps target_lvl
        sn3.h.heap_len sn3.h.unassigned sn3.h.q_search_idx sn3.h.q_search_stamp sn3.h.trail_end
        sn3.h.propagated sn3.vals sn3.ptgt sn3.pbst sn3.lvl sn3.rsns sn3.trl sn3.tpos
        sn3.hp sn3.ps := by
      refine ⟨hsh3.2.1.trans hsh1.2.1, hsh3.2.2.1.trans hsh1.2.2.1, ?_⟩
      dsimp only [BtSaveHdrEq] at hheq1
      rw [hheq1, hsh1.1, hsh1.2.2.2.1, hsh1.2.2.2.2.1, hsh1.2.2.2.2.2.1, hsh1.2.2.2.2.2.2.1,
        hsh1.2.2.2.2.2.2.2.1, hsh1.2.2.2.2.2.2.2.2] at hr3
      exact btRawPost_after_ta_ba hr3
    exact hPost sn3.h.target_assigned sn3.h.best_assigned sn3.h.heap_len sn3.h.unassigned
      sn3.h.q_search_idx sn3.h.q_search_stamp sn3.h.trail_end sn3.h.propagated
      sn3.vals sn3.ptgt sn3.pbst sn3.lvl sn3.rsns sn3.trl sn3.tpos sn3.hp sn3.ps m' hpost' hm'

end LeanQbe.T.Examples.Kissat.Proofs.Backtrack
