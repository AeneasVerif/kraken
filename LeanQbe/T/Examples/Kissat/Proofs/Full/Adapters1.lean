/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Clause.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Analyze.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Decide.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Restart.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Reorder.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_pop_watch
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_defrag_vectors
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_has_binary
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_unwatch_large
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_deduce_first_uip_clause
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack_after_conflict
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_assign_at_level
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_assign
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_clause
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_reset_analyzed
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_bump_analyzed
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_rescale_scores
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_tick_reluctant
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_update_smooth
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_delaying
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_decision_rate_allow
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_bump_delay
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_reduce_delay
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_update_tier_limits
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_decision_rate_update
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Full.Adapters1Base
import LeanQbe.T.Examples.Kissat.Proofs.Clause.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas

/-!
# Leaf Spec Adapters — Shard 1 (`Proofs.Full.Adapters1`)

Bridges custom local `Deps` contracts in `Proofs.{Clause,Deduce,Learn,Analyze,Decide,Restart,
Reorder}` to canonical `Spec.*` contracts (`S_dep.Le S_canon`).

Covers all `30` Shard 1 entries:
- `Clause` (`5/5`),
- `Deduce` (`3/3`),
- `Learn` (`6/6`),
- `Analyze` (`13/13`),
- `Decide` (`1/1`), `Restart` (`1/1`), `Reorder` (`1/1`).

R9-compliant (`0` top-level `Spec.*` / `Proofs.*` hub imports, `0` `Proof.*`, `0` `FullMem`,
`0` `public section`, `set_option framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Full

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

/-! ## 5. `Clause` Adapters (`5/5`) -/

/-- Adapter `Proofs.Clause.hasBinSpec ≤ Spec.Watch.hasBinarySpec`. -/
public theorem clause_hasBin_le : Proofs.Clause.hasBinSpec.Le Spec.Watch.hasBinarySpec := by
  rintro ⟨hp, a, b, ⟨⟩⟩ m Q X
    ⟨h, wvec, wstk, R, hmv, hwc, hcv, hwl, hwv, hws, _hlay, ⟨F_cur, alen, ar, hmw⟩, hm, hQ⟩
  let vs0 : ArrVals := { ArrVals.empty with watch_vec := wvec, watch_stk := wstk }
  refine ⟨h, F_cur, alen, ar, vs0, R, ⟨hmv, hwc, hcv, hwl⟩,
    (fun a ha => by cases a <;> first | exact hwv | exact hws | exact absurd ha (by decide)),
    hmw, by rw [watchBaseArrs_mem_iff]; exact hm, fun ok _ => hQ ok⟩

/-- Adapter `Proofs.Clause.pushWatchSpec ≤ Spec.Watch.pushWatchSpec`. -/
public theorem clause_pushWatch_le : Proofs.Clause.pushWatchSpec.Le Spec.Watch.pushWatchSpec := by
  rintro ⟨hp, lit, w0, w1, cnt, ⟨⟩⟩ m Q X
    ⟨h, wvec, wstk, wsort, R, hmv, hwc, hcv, hwl, hwv, hws, hwo, hlay, hc1, hc2, hm, hQ⟩
  let vs0 : ArrVals := { ArrVals.empty with watch_vec := wvec, watch_stk := wstk, wsort := wsort }
  refine pushWatch_core (vs := vs0) rfl hmv hwc hcv hwl hwv hws hwo hlay hc1 hc2
    (by rw [watchPushArrs_mem_iff]; dsimp [vs0]; framecalc using hm)
    (fun ok wvec' wstk' wsort' wlen' wu' m' hwl' hwv' hws' hwo' hlay' hoth hok1 hok0 hmem' => by
      rw [watchPushArrs_mem_iff] at hmem'
      exact hQ ok wlen' wu' wvec' wstk' wsort' m' ⟨hwl', hwv', hws', hwo', hlay', hoth, hok1, hok0⟩
        (by dsimp only [Spec.Watch.pushWatchHdr] at hmem'; framecalc using hmem'))

/-- Adapter `Proofs.Clause.popWatchSpec ≤ Spec.Watch.popWatchSpec`. -/
public theorem clause_popWatch_le : Proofs.Clause.popWatchSpec.Le Spec.Watch.popWatchSpec := by
  rintro ⟨hp, lit, cnt, ⟨⟩⟩ m Q X
    ⟨h, wvec, wstk, R, hmv, hwc, hcv, hwl, hwv, hws, hlay, hlt, hcp, hcl, hm, hQ⟩
  let vs0 : ArrVals := { ArrVals.empty with watch_vec := wvec, watch_stk := wstk }
  refine ⟨h, vs0, R, ⟨hmv, hwc, hcv, hwl⟩,
    (by intro a ha; cases a <;> first | exact hwv | exact hws | exact absurd ha (by decide)),
    hlay, hlt, hcp, hcl, by rw [watchBaseArrs_mem_iff]; framecalc, ?_⟩
  intro wvec' wstk' wu' m' hwb' hlen' hoth hlay' ho hwo hwsz hwk hmem'
  dsimp only [hwb', hlen', ArrVals.set, ArrVals.get, Spec.Dense.expectedArrLen] at hoth hmem'
  rw [watchBaseArrs_mem_iff] at hmem'
  exact hQ wu' wvec' wstk' m' ⟨hoth .watch_vec (by decide), hoth .watch_stk (by decide),
    hlay', ho, hwo, hwsz, hwk⟩ (by framecalc using hmem')

/-- Adapter `Proofs.Clause.assignAtLevelSpec ≤ Spec.Backtrack.assignAtLevelSpec`. -/
public theorem clause_assignAtLevel_le :
    Proofs.Clause.assignAtLevelSpec.Le Spec.Backtrack.assignAtLevelSpec := by
  rintro ⟨hp, lit, rsn, alvl, ⟨⟩⟩ m Q X ⟨h, vs, R, hmv, hcv, hte, hlit, hval, halvl, hlen, hm, hQ⟩
  obtain ⟨_, hph_l, hfl_l, _, _, _, _⟩ := assignArrLens_of_dense hlen
    (fun _ ha => (by decide : assignStdArrs ⊆ Proofs.Clause.assignLvlArrs) ha)
  have hperm : Proofs.Clause.assignLvlArrs.Perm assignDeactStdArrs := by decide
  have ha : ∀ a, a ∈ assignDeactStdArrs → a ∈ Proofs.Clause.assignLvlArrs :=
    fun a hmem => hperm.symm.mem_iff.mp hmem
  refine assignAtLevel_lvl0_core hperm halvl hcv hmv
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    ((hlen .q_prev (ha _ (by decide))) ▸ hcv) ((hlen .q_next (ha _ (by decide))) ▸ hcv)
    ((hlen .q_stamp (ha _ (by decide))) ▸ hcv) ((hlen .heap (ha _ (by decide))) ▸ hcv)
    ((hlen .pos (ha _ (by decide))) ▸ hcv) ((hlen .score (ha _ (by decide))) ▸ hcv)
    (by omega) (by omega) hval hm
    fun unass' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' m' hfl' hqp' hqn' hhp' hps' hm' => ?_
  let ph' := if h.probing = 0#64
    then vs.phases.set (lit.toNat / 2) (if lit &&& 1#32 ≠ 0#32 then 255#8 else 1#8) else vs.phases
  refine hQ fl' qp' qn' hp' ps' ph' unass' (h.unflushed + 1#64) qsi' qss' qf' ql' hl' m'
    (by omega) (by dsimp [ph']; split <;> simp [hph_l])
    (hqp'.trans (hlen .q_prev (ha _ (by decide))))
    (hqn'.trans (hlen .q_next (ha _ (by decide))))
    (hhp'.trans (hlen .heap (ha _ (by decide))))
    (hps'.trans (hlen .pos (ha _ (by decide)))) ?_
  rw [clause_assignLvlHdr_eq]
  simpa only [ph'] using hm'

/-- Adapter `Proofs.Clause.backtrackSpec ≤ Spec.Backtrack.backtrackSpec`. -/
public theorem clause_backtrack_le :
    Proofs.Clause.backtrackSpec.Le Spec.Backtrack.backtrackSpec := by
  rintro ⟨hp, tgt, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, R, hmv, hcv, hte, hpr, _, hlen, hcok, htgt, hm, hQ⟩
  have hperm : Proofs.Clause.backtrackArrs.Perm btStdArrs := by decide
  refine ⟨h, vs.values, vs.phases_target, vs.phases_best, vs.flags, vs.level, vs.reason, vs.trail,
    vs.trail_pos, vs.q_stamp, vs.frame_trail, vs.heap, vs.pos, vs.score, R,
    backtrackOk_of_dense hperm hlen hmv hcv hte hcok.cur_level_le,
    by rw [← backtrackArrs_mem_iff hp h vs hperm]; exact hm, ?_⟩
  by_cases hle : h.cur_level.toNat ≤ tgt.toNat
  · simp only [hle, ↓reduceIte]
    have hcl0 : h.cur_level = 0#64 :=
      BitVec.eq_of_toNat_eq (Nat.le_zero.mp (by rw [htgt] at hle; exact hle))
    have hhdr : Proofs.Clause.backtrackHdr h h.trail_end h.propagated 0#64 h.unassigned
        h.target_assigned h.best_assigned h.heap_len h.q_search_idx h.q_search_stamp = h := by
      rw [← hcl0]; exact clause_backtrackHdr_self h
    exact hQ h.trail_end h.propagated 0#64 h.unassigned h.target_assigned h.best_assigned
      h.heap_len h.q_search_idx h.q_search_stamp vs m
      (by rw [hhdr]; exact ⟨hlen, fun _ _ => rfl, Nat.le_refl _, hpr, hcl0⟩)
      (by rw [hhdr]; exact hcok) (by rw [hhdr]; exact hm)
  · simp only [hle, ↓reduceIte]
    intro ta' ba' hl' unass' qsi' qss' te' prop' vals' ptgt' pbst' lvl' rsns' trl' tpos'
      hp' ps' m' ⟨hptl, hpbl, hraw⟩ hm'
    refine bt_else_core hperm hlen hcv hte (Nat.lt_of_not_le hle)
      ⟨hcok.trail_lits_lt, hcok.trail_vars_nodup, hcok.vals_domain, hcok.vals_neg_iff,
        hcok.trail_vals_true, hcok.vals_pos_on_trail, hcok.vals_lvl_le, hcok.dec_earliest,
        hcok.levels_inhabited, hcok.vals_level0_sound, hcok.trail_pos_inv,
          hcok.vals_level0_rsn_none,
        hcok.frame_trail_lt, hcok.frame_trail_mono, hcok.frame_trail_before_lt⟩ hptl hpbl hraw hm'
      fun _ hx hlen' h_unowned htele hprople _ _ hm'' => ?_
    obtain ⟨_, _, _, _, _, _, _, hcl', _⟩ :=
      backtrackHdrSet_fields h ta' ba' hl' unass' qsi' qss' te' prop' tgt
    have hhdr_eq : Proofs.Clause.backtrackHdr h te' prop' 0#64 unass' ta' ba' hl' qsi' qss' =
        btHdr h ta' ba' hl' unass' qsi' qss' te' prop' tgt := by
      subst htgt; exact clause_backtrackHdr_eq h te' prop' 0#64 unass' ta' ba' hl' qsi' qss'
    let p := hx.pre
    exact hQ te' prop' 0#64 unass' ta' ba' hl' qsi' qss' _ m'
      (by rw [hhdr_eq]; exact ⟨hlen', h_unowned, htele, hprople, hcl'.trans htgt⟩)
      (by rw [hhdr_eq]; exact ⟨hcok.ext_sound, hcok.inconsistent_sound, hx.cur_level_le,
        p.trail_lits_lt, p.trail_vars_nodup, p.vals_domain, p.vals_neg_iff, p.trail_vals_true,
        p.vals_pos_on_trail, p.vals_lvl_le, p.dec_earliest, p.levels_inhabited, p.vals_level0_sound,
        p.trail_pos_inv, p.vals_level0_rsn_none, p.frame_trail_lt, p.frame_trail_mono,
        p.frame_trail_before_lt⟩)
      (by rw [hhdr_eq]; exact hm'')

/-! ## 6. `Deduce` Adapters (`3/3`) -/

private theorem unwatchArrs_mem_eq {h : FullHdr} {as1 as2 : List ArrayFieldTag}
    (heq : as1 = Spec.Watch.watchBaseArrs) (heq2 : as2 = [.watch_vec, .watch_stk])
    {vs vs' : ArrVals} (hwv : vs.watch_vec = vs'.watch_vec) (hws : vs.watch_stk = vs'.watch_stk) :
    ArrSet h as1 vs = ArrSet h as2 vs' := by
  subst heq heq2
  exact ArrSet.congr_vals fun a ha => by
    rcases (by decide : ∀ x, x ∈ Spec.Watch.watchBaseArrs → x = .watch_vec ∨ x = .watch_stk) a ha
      with rfl | rfl <;> assumption

/-- Adapter `Proofs.Deduce.unwatchLargeSpec ≤ Spec.Watch.unwatchLargeSpec`. -/
public theorem deduce_unwatchLarge_le :
    Proofs.Deduce.unwatchLargeSpec.Le Spec.Watch.unwatchLargeSpec := by
  rintro ⟨hp, lit, cref, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hmv, hwc, hcv, hwl, hwv, hws, hlay, hdm, hm, hQ⟩
  refine ⟨h, vs, R, ⟨hmv, hwc, hcv, hwl⟩,
    (fun a ha => by cases a <;> first | exact hwv | exact hws | exact absurd ha (by decide)),
    watchLayout_of_reduce hlay,
    by rw [unwatchArrs_mem_eq rfl rfl rfl rfl (vs := vs) (vs' := vs)]; exact hm, ?_⟩
  intro wvec' wstk' wu' m' h' vs' hlen' hlay' hmw_imp hsub_imp hne_imp hm'
  let vs_out := { vs with watch_vec := wvec', watch_stk := wstk' }
  have hdm' : h'.dense_mode = 0#64 := hdm
  have hmem' : (Eq (h'.At hp) ⋆ ArrSet h' Proofs.Deduce.unwatchArrs vs_out ⋆ R) m' := by
    rw [← unwatchArrs_mem_eq (as2 := Proofs.Deduce.unwatchArrs) rfl rfl rfl rfl
      (vs := vs') (vs' := vs_out)]
    exact hm'
  refine hQ wu' wvec' wstk' m' (hlen' .watch_vec (by decide)) (hlen' .watch_stk (by decide))
    (watchLayout_to_reduce hlay') ?_ ?_ ?_ hmem'
  · intro F_cur ar hsl
    have hmw0 : Spec.Dense.ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
        h.dense_mode ar vs.watch_vec vs.watch_stk := by
      simp only [Spec.Dense.ModeWatchesInv, hdm, ↓reduceIte]
      exact sparseWatchSlicesInv_to_dense hsl
    have hmw1 := hmw_imp F_cur h.arena_len.toNat ar hmw0
    simp only [Spec.Dense.ModeWatchesInv, hdm', ↓reduceIte] at hmw1
    exact watchesInv_to_sparseSlices hmw1
  · intro hdm0 F_cur ar hal30 hsl l hl
    exact hsub_imp hdm0 F_cur h.arena_len.toNat ar hal30
      (sparseWatchSlicesInv_to_dense hsl) l hl
  · intro hlt hmsk hdm0 F_cur ar hal30 hsl hnd pr hpr
    exact hne_imp hlt hmsk hdm0 F_cur h.arena_len.toNat ar hal30
      (sparseWatchSlicesInv_to_dense hsl) hnd pr hpr

/-- Adapter `Proofs.Deduce.pushWatchSpec ≤ Spec.Watch.pushWatchSpec`. -/
public theorem deduce_pushWatch_le : Proofs.Deduce.pushWatchSpec.Le Spec.Watch.pushWatchSpec := by
  rintro ⟨hp, lit, w0, w1, cnt, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hmv, hwc, hcv, hwl, hwv, hws, hwo, hlay, hc1, hc2, hm, hQ⟩
  exact pushWatch_core rfl hmv hwc hcv hwl hwv hws hwo (watchLayout_of_reduce hlay) hc1 hc2 hm
    (fun ok wvec' wstk' wsort' wlen' wu' m' hwl' hwv' hws' hwo' hlay' hoth hok1 hok0 hmem' =>
      hQ ok wlen' wu' wvec' wstk' wsort' m'
        ⟨hwl', hwv', hws', hwo', watchLayout_to_reduce hlay', hoth, hok1, hok0⟩ hmem')

/-- Adapter `Proofs.Deduce.defragVectorsSpec ≤ Spec.Watch.defragVectorsSpec`. -/
public theorem deduce_defragVectors_le :
    Proofs.Deduce.defragVectorsSpec.Le Spec.Watch.defragVectorsSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, R, hmv, hwc, hcv, hwl, hwv, hws, hwo, hlay, hm, hQ⟩
  exact defrag_core rfl hmv hwc hcv hwl hwv hws hwo (watchLayout_of_reduce hlay) hm
    (fun wlen' wvec' wstk' wsort' m' hwl' hw1 hwv' hws' hwo' hlay' hpres hmem' =>
      hQ wlen' wvec' wstk' wsort' m' hwl' hw1 hwv' hws' hwo'
        (watchLayout_to_reduce hlay') hpres hmem')

/-! ## 7. `Learn` Adapters (`6/6`) -/

/-- Adapter `Proofs.Learn.unwatchLargeSpec ≤ Spec.Watch.unwatchLargeSpec`. -/
public theorem learn_unwatchLarge_le :
    Proofs.Learn.unwatchLargeSpec.Le Spec.Watch.unwatchLargeSpec := by
  rintro ⟨hp, lit, cref, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hmv, hwc, hcv, hwl, hwv, hws, hlay, hdm, hal30, hm, hQ⟩
  refine ⟨h, vs, R, ⟨hmv, hwc, hcv, hwl⟩,
    (fun a ha => by cases a <;> first | exact hwv | exact hws | exact absurd ha (by decide)),
    ⟨hlay.bounds, hlay.pos_off, hlay.disjoint, hlay.no_sentinel⟩,
    by rw [unwatchArrs_mem_eq rfl rfl rfl rfl (vs := vs) (vs' := vs)]; exact hm, ?_⟩
  intro wvec' wstk' wu' m' h' vs' hlen' hlay' hmw_imp hsub_imp hne_imp hm'
  let vs_out := { vs with watch_vec := wvec', watch_stk := wstk' }
  have hdm' : h'.dense_mode = 0#64 := hdm
  have hmem' : (Eq (h'.At hp) ⋆ ArrSet h' Proofs.Learn.unwatchLargeArrays vs_out ⋆ R) m' := by
    rw [← unwatchArrs_mem_eq (as2 := Proofs.Learn.unwatchLargeArrays) rfl rfl rfl rfl
      (vs := vs') (vs' := vs_out)]
    exact hm'
  refine hQ wvec' wstk' wu' m' (hlen' .watch_vec (by decide)) (hlen' .watch_stk (by decide))
    ⟨hlay'.bounds, hlay'.pos_off, hlay'.disjoint, hlay'.no_sentinel⟩
    (fun F_cur ar hsl => ?_) hmem'
  have hmw0 : Spec.Dense.ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      h.dense_mode ar vs.watch_vec vs.watch_stk := by
    simp only [Spec.Dense.ModeWatchesInv, hdm, ↓reduceIte]
    exact sparseWatchSlicesInv_to_dense hsl
  have hmw1 := hmw_imp F_cur h.arena_len.toNat ar hmw0
  simp only [Spec.Dense.ModeWatchesInv, hdm', ↓reduceIte] at hmw1
  exact ⟨watchesInv_to_sparseSlices hmw1,
    fun l hl => hsub_imp hdm F_cur h.arena_len.toNat ar hal30
      (sparseWatchSlicesInv_to_dense hsl) l hl,
    fun hlt hmsk hnd pr hpr =>
      hne_imp hlt hmsk hdm F_cur h.arena_len.toNat ar hal30
        (sparseWatchSlicesInv_to_dense hsl) hnd pr hpr⟩

private theorem learn_newClause_mem_eq {h' : FullHdr} {vs vs' : ArrVals}
    (hf : vs.flags = vs'.flags) (hwv : vs.watch_vec = vs'.watch_vec)
    (ha : vs.arena = vs'.arena) (hws : vs.watch_stk = vs'.watch_stk)
    (hwo : vs.wsort = vs'.wsort) (ht : vs.tmp_lits = vs'.tmp_lits)
    (hgu : vs.glue_used = vs'.glue_used) :
    ArrSet h' Proofs.Learn.newClauseArrays vs = ArrSet h' Spec.Clause.newClauseArrs vs' :=
  ArrSet.congr_vals (h := h') (as := Proofs.Learn.newClauseArrays) (vs := vs') (vs' := vs)
    fun a ha_mem => by
      rcases (by decide : ∀ x, x ∈ Proofs.Learn.newClauseArrays → x = .flags ∨ x = .watch_vec ∨
        x = .arena ∨ x = .watch_stk ∨ x = .wsort ∨ x = .tmp_lits ∨ x = .glue_used) a ha_mem with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Adapter `Proofs.Learn.newClauseSpec ≤ Spec.Clause.newClauseSpec`. -/
public theorem learn_newClause_le : Proofs.Learn.newClauseSpec.Le Spec.Clause.newClauseSpec := by
  rintro ⟨hp, len, glue, red, ⟨⟩⟩ m Q X
    ⟨F_cur, h, vs, R, hlen, hred, hdm, har, hnd, hwa, hll, hge2, hm, hQ⟩
  have har_lens : Spec.Dense.ArrLensOk h Spec.Clause.newClauseArrs vs := fun a ha => by
    cases a <;> first
      | exact absurd ha (by decide) | exact hlen.flags_len | exact hlen.watch_vec_len
      | exact hlen.arena_len_arr | exact hlen.watch_stk_len | exact hlen.wsort_len
      | exact hlen.tmp_lits_len | exact hlen.glue_used_len
  have hsrch_in : Spec.Arena.arenaLargeSrchOk
      (Spec.Dense.arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena := fun r hr =>
    hwa.srch_ok r ((arenaClauseRefs_reduce_eq h vs.arena).symm ▸ hr)
  have hdw_in : Spec.Dense.DenseWatchLargeOk h vs := fun _ l hl => by
    have h0 := hwa.large_pairs_ok l hl
    rw [arenaClauseRefs_reduce_eq] at h0
    exact h0
  refine ⟨F_cur, h, vs, R,
    ⟨hlen.max_vars_lt, hlen.arena_cap_lt, hlen.wcap_lt, hlen.cur_vars_le, hlen.arena_len_le,
      hlen.wlen_le, hdm, har_lens,
      arenaClausesInv_reduce_to_dense har, sparseWatchesInv_to_dense hwa⟩, ⟨hll, hge2⟩, hm, ?_⟩
  by_cases hlt2 : len.toNat < 2
  · simp only [hlt2, ↓reduceIte] at hQ ⊢; exact hQ
  · simp only [hlt2, ↓reduceIte] at hQ ⊢
    by_cases heq2 : len.toNat = 2
    · simp only [heq2, ↓reduceIte] at hQ ⊢
      intro r wlen' wu' nb' vs' m' hpost hm'
      have hret := hpost.ret; have hok' := hpost.ok
      have hareq := hpost.arena_eq; have htmpeq := hpost.tmp_eq
      let h' := Proofs.Learn.newClauseBinHdr h wlen' wu' nb'
      let vs'' : ArrVals :=
        { vs with
          flags := vs'.flags, watch_vec := vs'.watch_vec, watch_stk := vs'.watch_stk,
          wsort := vs'.wsort, glue_used := vs'.glue_used }
      obtain ⟨hsrch', hdw'⟩ := Proofs.Clause.newClauseBin_srch_watchOk
        (h' := Spec.Clause.newClauseBinHdr h wlen' wu' nb')
        (sparseWatchesInv_to_dense hwa) hsrch_in hdw_in rfl rfl rfl rfl hpost
      exact hQ r wlen' wu' nb' vs'.flags vs'.watch_vec vs'.watch_stk vs'.wsort vs'.glue_used m'
        hret
          ⟨hok'.max_vars_lt, hok'.arena_cap_lt, hok'.wcap_lt, hok'.cur_vars_le, hok'.arena_len_le,
          hok'.wlen_le, hok'.arr_lens .flags (by decide), hok'.arr_lens .watch_vec (by decide),
          hareq ▸ (hok'.arr_lens .arena (by decide) : vs'.arena.length = h'.arena_cap.toNat),
          hok'.arr_lens .watch_stk (by decide), hok'.arr_lens .wsort (by decide),
          htmpeq ▸ (hok'.arr_lens .tmp_lits (by decide) : vs'.tmp_lits.length = h'.max_vars.toNat),
          hok'.arr_lens .glue_used (by decide)⟩
        (watchesInv_to_sparse (hareq ▸ hok'.watches) (hareq ▸ hsrch')
          (fun l hl => hareq ▸ hdw' hdm l hl))
        hpost.glue_used_23_eq
        (learn_newClause_mem_eq (h' := h') (vs := vs'') (vs' := vs')
          rfl rfl hareq.symm rfl rfl htmpeq.symm rfl ▸ hm')
    · simp only [heq2, ↓reduceIte] at hQ ⊢
      intro r alen' wlen' wu' fred' ni' nr' vs' m' hpost hm'
      have hret := hpost.ret; have hok' := hpost.ok
      obtain ⟨hfleq, hgueq⟩ := hpost.flags_eq_red hred
      have htmpeq := hpost.tmp_eq; have hold := hpost.old_refs; have hndp := hpost.nodup_pres
      have honok := hpost.on_ok
      let h' := Proofs.Learn.newClauseLargeHdr h alen' wlen' wu' fred' ni' nr'
      let vs'' : ArrVals :=
        { vs with
          flags := vs'.flags, watch_vec := vs'.watch_vec, arena := vs'.arena,
          watch_stk := vs'.watch_stk, wsort := vs'.wsort, glue_used := vs'.glue_used }
      obtain ⟨hsrch', hdw'⟩ := Proofs.Clause.newClauseLarge_srch_watchOk har_lens
        (arenaClausesInv_reduce_to_dense har) (sparseWatchesInv_to_dense hwa)
        hsrch_in hdw_in ⟨hll, hge2⟩ (by omega) hpost.on_fail_alen
        (fun hrok => (honok hrok).1) rfl rfl rfl rfl hpost
      refine hQ r alen' wlen' wu' fred' ni' nr' vs'.flags vs'.arena vs'.watch_vec vs'.watch_stk
        vs'.wsort vs'.glue_used m'
        hret ⟨hok'.max_vars_lt, hok'.arena_cap_lt, hok'.wcap_lt, hok'.cur_vars_le,
          hok'.arena_len_le, hok'.wlen_le,
          hok'.arr_lens .flags (by decide), hok'.arr_lens .watch_vec (by decide),
          hok'.arr_lens .arena (by decide), hok'.arr_lens .watch_stk (by decide),
          hok'.arr_lens .wsort (by decide),
          htmpeq ▸ (hok'.arr_lens .tmp_lits (by decide) : vs'.tmp_lits.length = h'.max_vars.toNat),
          hok'.arr_lens .glue_used (by decide)⟩
        hfleq hgueq
        (arenaClausesInv_dense_to_reduce hok'.arena)
        (arenaVarsNodup_dense_to_reduce (hndp (arenaVarsNodup_reduce_to_dense hnd)))
        (watchesInv_to_sparse hok'.watches hsrch' (fun l hl => hdw' hdm l hl))
        (fun ref href => by
          rw [arenaClauseRefs_reduce_eq] at href ⊢; obtain ⟨hr, hg, hl⟩ := hold ref href
          exact ⟨hr, hg, by simpa only [arenaClauseLits_reduce_eq] using hl⟩)
        (fun hrok => by obtain ⟨ha1, ha2, ha3, ha4⟩ := honok hrok; exact ⟨ha1,
          by rwa [arenaClauseRefs_reduce_eq], ha3,
          by simpa only [arenaClauseLits_reduce_eq] using ha4⟩)
        (learn_newClause_mem_eq (h' := h') (vs := vs'') (vs' := vs')
          rfl rfl rfl rfl rfl htmpeq.symm rfl ▸ hm')

/-- Adapter `Proofs.Learn.pushWatchSpec ≤ Spec.Watch.pushWatchSpec`. -/
public theorem learn_pushWatch_le : Proofs.Learn.pushWatchSpec.Le Spec.Watch.pushWatchSpec := by
  rintro ⟨hp, lit, w0, w1, cnt, ⟨⟩⟩ m Q X ⟨h, vs, R, hlen, hlay, hc1, hc2, hm, hQ⟩
  exact pushWatch_core rfl hlen.max_vars_lt hlen.wcap_lt hlen.cur_vars_le hlen.wlen_le
    hlen.watch_vec_len hlen.watch_stk_len hlen.wsort_len
    ⟨hlay.bounds, hlay.pos_off, hlay.disjoint, hlay.no_sentinel⟩ hc1 hc2 hm
    (fun ok wvec' wstk' wsort' wlen' wu' m' hwl' hwv' hws' hwo' hlay' hoth hok1 hok0 hmem' =>
      hQ ok wvec' wstk' wsort' wlen' wu' m'
        ⟨hlen.max_vars_lt, hlen.wcap_lt, hlen.cur_vars_le, hwl', hwv', hws', hwo'⟩
        ⟨hlay'.bounds, hlay'.pos_off, hlay'.disjoint, hlay'.no_sentinel⟩ hoth hok1 hok0 hmem')

/-- Adapter `Proofs.Learn.defragVectorsSpec ≤ Spec.Watch.defragVectorsSpec`. -/
public theorem learn_defragVectors_le :
    Proofs.Learn.defragVectorsSpec.Le Spec.Watch.defragVectorsSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, R, hlen, hlay, hm, hQ⟩
  exact defrag_core rfl hlen.max_vars_lt hlen.wcap_lt hlen.cur_vars_le hlen.wlen_le
    hlen.watch_vec_len hlen.watch_stk_len hlen.wsort_len
    ⟨hlay.bounds, hlay.pos_off, hlay.disjoint, hlay.no_sentinel⟩ hm
    (fun wlen' wvec' wstk' wsort' m' hwl' hw1 hwv' hws' hwo' hlay' hpres hmem' =>
      hQ wvec' wstk' wsort' wlen' m'
        ⟨hlen.max_vars_lt, hlen.wcap_lt, hlen.cur_vars_le, hwl', hwv', hws', hwo'⟩
        ⟨hlay'.bounds, hlay'.pos_off, hlay'.disjoint, hlay'.no_sentinel⟩ hw1 hpres hmem')

/-- Adapter `Proofs.Learn.assignAtLevelSpec ≤ Spec.Backtrack.assignAtLevelSpec`. -/
public theorem learn_assignAtLevel_le :
    Proofs.Learn.assignAtLevelSpec.Le Spec.Backtrack.assignAtLevelSpec := by
  rintro ⟨hp, lit, rsn, alvl, ⟨⟩⟩ m Q X ⟨h, vs, R, hlen, hm, hQ⟩; have hcv := hlen.cur_vars_le
  by_cases hcond : h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
      vs.values[lit.toNat]?.getD 0#8 ≠ 0#8
  · simp only [hcond, ↓reduceIte] at hQ
    have hm_c := ArrSet.carve (h := h) (as := Proofs.Learn.assignLvlArrays) (vs := vs)
      assignStdArrs (by decide) (by decide) (by decide)
    have hm0 : (Spec.Backtrack.AssignMem hp h vs.values vs.phases vs.flags vs.level vs.reason
        vs.trail vs.trail_pos ⋆
        (ArrSet h (Proofs.Learn.assignLvlArrays.filter (· ∉ assignStdArrs)) vs ⋆ R)) m := by
      rw [hm_c] at hm; rw [← assignArrs_mem_iff]; framecalc using hm
    have hcond_full : h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
        vs.values[lit.toNat]?.getD 0#8 ≠ 0#8 ∨ alvl ≠ 0#32 := by
      rcases hcond with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
    refine ⟨h, vs.values, vs.phases, vs.flags, vs.level, vs.reason, vs.trail, vs.trail_pos,
      ArrSet h (Proofs.Learn.assignLvlArrays.filter (· ∉ assignStdArrs)) vs ⋆ R,
      ⟨hcv, by have hmv := hlen.max_vars_lt; rw [dimacsBound_val] at hmv; omega,
        hlen.values_len ▸ Nat.mul_le_mul_left 2 hcv, hlen.phases_len ▸ hcv, hlen.flags_len ▸ hcv,
        hlen.level_len ▸ hcv, hlen.reason_len ▸ hcv, hlen.trail_pos_len ▸ hcv,
        Nat.le_of_eq hlen.trail_len.symm⟩, ?_⟩
    simp only [hcond_full, hcond, ↓reduceIte]; exact ⟨hm0, hQ⟩
  · simp only [hcond, ↓reduceIte] at hQ; simp only [not_or, Nat.not_le, Decidable.not_not] at hcond
    rcases hcond with ⟨hlit, hte, h0⟩; let v := lit.toNat / 2
    by_cases hal : alvl = 0#32
    · refine assignAtLevel_lvl0_core
        (by decide : Proofs.Learn.assignLvlArrays.Perm assignDeactStdArrs)
        hal hcv hlen.max_vars_lt (hlen.values_len ▸ Nat.mul_le_mul_left 2 hcv)
        (hlen.phases_len ▸ hcv) (hlen.flags_len ▸ hcv) (hlen.level_len ▸ hcv)
        (hlen.reason_len ▸ hcv) (hlen.trail_pos_len ▸ hcv) (Nat.le_of_eq hlen.trail_len.symm)
        (hlen.q_prev_len ▸ hcv) (hlen.q_next_len ▸ hcv) (hlen.q_stamp_len ▸ hcv)
        (hlen.heap_len_arr ▸ hcv) (hlen.pos_len ▸ hcv) (hlen.score_len ▸ hcv) hlit hte h0 hm ?_
      intro unass' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' m' h_b vs_b hfl' hqp' hqn' hhp' hps'
        hm'
      let ph' := if h.probing = 0#64
        then vs.phases.set v (if lit &&& 1#32 ≠ 0#32 then 255#8 else 1#8) else vs.phases
      refine hQ unass' (h.unflushed + 1#64) qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' ph' m'
        (hfl'.trans hlen.flags_len) (by dsimp [ph']; split <;> simp [hlen.phases_len])
        (hqp'.trans hlen.q_prev_len) (hqn'.trans hlen.q_next_len) (hhp'.trans hlen.heap_len_arr)
        (hps'.trans hlen.pos_len) (fun hnz => absurd hal hnz) ?_
      have hh' : Spec.Backtrack.assignHdrLvl0Set h unass' qsi' qss' qf' ql' hl' =
          Proofs.Learn.assignLvlDeactHdr h unass' (h.unflushed + 1#64) qsi' qss' qf' ql' hl' := by
        cases h; rfl
      have hvs' :
          ({ vs with
            values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
            phases := ph'
            flags := fl', level := vs.level.set v 0#32
            reason := vs.reason.set v 4294967295#32
            trail := vs.trail.set h.trail_end.toNat lit
            trail_pos := vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat)
            q_prev := qp', q_next := qn', heap := hp', pos := ps' } : ArrVals) =
          Proofs.Learn.assignLvlDeactArrVals h vs lit rsn alvl fl' qp' qn' hp' ps' ph' := by
        dsimp only [Proofs.Learn.assignLvlDeactArrVals, Proofs.Learn.assignLvlArrVals, ph', v]
        simp only [hal, ↓reduceIte]
      dsimp only [h_b, vs_b] at hm'
      rw [hh', hvs'] at hm'; exact hm'
    · let unass' := if vs.flags[v]?.getD 0#32 &&& 1#32 ≠ 0#32 ∧ 0 < h.unassigned.toNat
        then h.unassigned - 1#64 else h.unassigned
      let ph' := if h.probing = 0#64
        then vs.phases.set v (if lit &&& 1#32 ≠ 0#32 then 255#8 else 1#8) else vs.phases
      have hm_c := ArrSet.carve (h := h) (as := Proofs.Learn.assignLvlArrays) (vs := vs)
        assignStdArrs (by decide) (by decide) (by decide)
      have hm0 : (Eq (h.At hp) ⋆ ArrSet h assignStdArrs vs ⋆
          (ArrSet h (Proofs.Learn.assignLvlArrays.filter (· ∉ assignStdArrs)) vs ⋆ R)) m := by
        rw [hm_c] at hm; framecalc using hm
      refine assignAtLevel_core (List.Perm.refl assignStdArrs) hal hcv hlen.max_vars_lt
        (hlen.values_len ▸ Nat.mul_le_mul_left 2 hcv) (hlen.phases_len ▸ hcv)
        (hlen.flags_len ▸ hcv) (hlen.level_len ▸ hcv) (hlen.reason_len ▸ hcv)
        (hlen.trail_pos_len ▸ hcv) (Nat.le_of_eq hlen.trail_len.symm) hlit hte h0 hm0 ?_
      intro m' _ hm'
      let h_c := Spec.Backtrack.assignHdrSet h lit vs.flags alvl
      let vs_c := assignVs h vs lit rsn alvl
      have h_eq : h_c = Proofs.Learn.assignLvlDeactHdr h unass' h.unflushed h.q_search_idx
          h.q_search_stamp h.q_first h.q_last h.heap_len := by
        dsimp only [h_c, Spec.Backtrack.assignHdrSet, Proofs.Learn.assignLvlDeactHdr, unass']
        rw [ite_eq_right hal]; cases h; rfl
      have hvs_eq : vs_c = Proofs.Learn.assignLvlDeactArrVals h vs lit rsn alvl vs.flags
          vs.q_prev vs.q_next vs.heap vs.pos ph' := by
        dsimp only [vs_c, assignVs, Proofs.Learn.assignLvlDeactArrVals,
          Proofs.Learn.assignLvlArrVals, ph', v]
        simp only [hal, ↓reduceIte]
      have hrest_hdr : ArrSet h (Proofs.Learn.assignLvlArrays.filter (· ∉ assignStdArrs)) vs =
          ArrSet h_c (Proofs.Learn.assignLvlArrays.filter (· ∉ assignStdArrs)) vs_c := by
        rw [ArrSet.congr_hdr (h' := h_c) (by cases h; rfl)]
        exact ArrSet.congr_vals fun a ha => by
          cases a <;> first | exact absurd ha (by decide) | rfl
      have hm_m : (Eq (h_c.At hp) ⋆ ArrSet h_c Proofs.Learn.assignLvlArrays vs_c ⋆ R) m' := by
        rw [hrest_hdr] at hm'
        rw [ArrSet.carve (h := h_c) (as := Proofs.Learn.assignLvlArrays) (vs := vs_c)
          assignStdArrs (by decide) (by decide) (by decide)]
        framecalc using hm'
      rw [h_eq, hvs_eq] at hm_m
      exact hQ unass' h.unflushed h.q_search_idx h.q_search_stamp h.q_first h.q_last h.heap_len
        vs.flags vs.q_prev vs.q_next vs.heap vs.pos ph' m' hlen.flags_len
        (by dsimp [ph']; split <;> simp [hlen.phases_len])
        hlen.q_prev_len hlen.q_next_len hlen.heap_len_arr hlen.pos_len
        (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hm_m

/-- `Proofs.Learn.backtrackAfterConflictSpec ≤ Spec.Backtrack.backtrackAfterConflictSpec`. -/
public theorem learn_backtrackAfterConflict_le :
    Proofs.Learn.backtrackAfterConflictSpec.Le Spec.Backtrack.backtrackAfterConflictSpec := by
  rintro ⟨hp, tgt, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, R, hlen, hotfs, _, hm, hQ⟩
  have hperm : Proofs.Learn.backtrackArrays.Perm btStdArrs := by decide
  have hden := backtrackArrLens_build (fun _ ha => hperm.mem_iff.mp ha)
    hlen.values_len hlen.flags_len hlen.level_len hlen.reason_len hlen.trail_len hlen.trail_pos_len
    hlen.frame_trail_len hlen.phases_target_len hlen.phases_best_len hlen.heap_len_arr hlen.pos_len
    hlen.q_stamp_len hlen.score_len
  refine ⟨h, vs.values, vs.phases_target, vs.phases_best, vs.flags, vs.level, vs.reason, vs.trail,
    vs.trail_pos, vs.q_stamp, vs.frame_trail, vs.heap, vs.pos, vs.score, R,
    backtrackOk_of_dense hperm hden hlen.max_vars_lt hlen.cur_vars_le
      hlen.trail_end_le hotfs.cur_level_le,
    by rw [← backtrackArrs_mem_iff hp h vs hperm]; exact hm, ?_⟩
  by_cases hle : h.cur_level.toNat ≤ tgt.toNat
  · simp only [hle, ↓reduceIte]; have hhdr := learn_backtrackHdr_self h
    refine hQ h.trail_end h.propagated h.cur_level h.unassigned h.target_assigned h.best_assigned
      h.heap_len h.q_search_idx h.q_search_stamp vs m (by rw [hhdr]; refine ⟨hlen, fun _ _ => rfl,
        Nat.le_refl _, (Nat.min_eq_left hle).symm, (fun l hl => by
          rcases hotfs.vals_domain l hl with h0 | h1 | h255
          · simp only [h0]; split <;> rfl
          · simp only [Nat.le_trans (hotfs.vals_lvl_le l hl h1) hle, ↓reduceIte]
          · have h1 := (hotfs.vals_neg_iff l hl).mp h255
            have hlt1 : l ^^^ 1 < 2 * h.cur_vars.toNat := Spec.Dense.xor1_lt_two_mul hl
            have hli := hotfs.vals_lvl_le (l ^^^ 1) hlt1 h1
            rw [div2_xor_one] at hli
            simp only [Nat.le_trans hli hle, ↓reduceIte]),
        (fun i hi => by
          dsimp
          have hti := hotfs.vals_lvl_le _ (hotfs.trail_lits_lt i hi) (hotfs.trail_vals_true i hi)
          simp only [Nat.le_trans hti hle, ↓reduceIte]),
        fun _ _ _ => rfl,
        fun hlt => absurd hlt (Nat.not_lt_of_ge hle), fun hsps _ => hsps⟩)
      (by rw [hhdr]; exact hm)
  · simp only [hle, ↓reduceIte]
    intro ta' ba' hl' unass' qsi' qss' te' prop' vals' ptgt' pbst' lvl' rsns' trl' tpos'
      hp' ps' m' ⟨hptl, hpbl, hraw⟩ hm'
    refine bt_else_core hperm hden hlen.cur_vars_le hlen.trail_end_le (Nat.lt_of_not_le hle)
      ⟨hotfs.trail_lits_lt, hotfs.trail_vars_nodup, hotfs.vals_domain, hotfs.vals_neg_iff,
        hotfs.trail_vals_true, hotfs.vals_pos_on_trail, hotfs.vals_lvl_le, hotfs.dec_earliest,
        hotfs.levels_inhabited, hotfs.vals_level0_sound, hotfs.trail_pos_inv,
        hotfs.vals_level0_rsn_none, hotfs.frame_trail_lt, hotfs.frame_trail_mono,
        hotfs.frame_trail_before_lt⟩ hptl hpbl hraw hm'
      fun hinv hx hlen' h_unowned htele hprople hvals_eq hlvl_eq hm'' => ?_
    obtain ⟨hmv2, hcv', hal', hwl', hdm', hinc', _, hcl', _⟩ :=
      backtrackHdrSet_fields h ta' ba' hl' unass' qsi' qss' te' prop' tgt
    have ⟨hri', hrm'⟩ := backtrack_reduce_reasons_xfer hx hraw hinv (Nat.lt_of_not_le hle)
      hotfs.arena hotfs.reason_inv_below hotfs.reason_lit_mem_below
    let p := hx.pre; let h' := btHdr h ta' ba' hl' unass' qsi' qss' te' prop' tgt
    let vs' := btVs vs vals' ptgt' pbst' lvl' rsns' trl' tpos' hp' ps'
    have hhdr_eq := learn_backtrackHdr_eq h te' prop' tgt unass' ta' ba' hl' qsi' qss'
    have hoom' : h'.oom = h.oom := by cases h; rfl
    have hsps' : Spec.Learn.LearnSparseCoreInvW F0 F_cur h' vs' :=
      ⟨⟨hcv' ▸ hotfs.ext_sound, hinc' ▸ hotfs.inconsistent_sound, hdm' ▸ hotfs.dense_zero,
        arenaClausesInv_of_hdr_eq hcv' hal' hotfs.arena,
        arenaVarsNodup_of_hdr_eq hal' hotfs.arena_nodup,
        sparseWatchesInv_of_hdr_eq hcv' hal' hwl' hoom' hotfs.watches, hx.cur_level_le,
        p.trail_lits_lt, p.trail_vars_nodup, p.vals_domain, p.vals_neg_iff, p.trail_vals_true,
        p.vals_pos_on_trail, p.vals_lvl_le, p.dec_earliest, p.levels_inhabited,
        p.vals_level0_sound, p.trail_pos_inv, p.vals_level0_rsn_none,
        p.frame_trail_lt, p.frame_trail_mono, p.frame_trail_before_lt,
        fun idx hidx _ => hri' idx hidx trivial, fun idx hidx _ => hrm' idx hidx trivial⟩,
        fun idx hidx => hri' idx hidx trivial, fun idx hidx => hrm' idx hidx trivial⟩
    exact hQ te' prop' tgt unass' ta' ba' hl' qsi' qss' _ m'
      (by rw [hhdr_eq]; exact ⟨⟨hmv2.symm ▸ hlen.max_vars_lt, hmv2.symm ▸ hcv' ▸ hlen.cur_vars_le,
        hcv' ▸ Nat.le_trans htele hlen.trail_end_le, hprople, hlen' .values (by decide),
        hlen' .flags (by decide), hlen' .level (by decide), hlen' .reason (by decide),
        hlen' .trail (by decide), hlen' .trail_pos (by decide), hlen' .frame_trail (by decide),
        hlen' .phases_target (by decide), hlen' .phases_best (by decide), hlen' .heap (by decide),
        hlen' .pos (by decide), hlen' .q_stamp (by decide), hlen' .score (by decide)⟩, h_unowned,
        htele, by rw [hcl']; exact (Nat.min_eq_right (Nat.le_of_not_le hle)).symm,
        hvals_eq, hlvl_eq, hraw.2.2.2.2.2.2.2.2.2.2.2.2.1, fun _ => hsps', fun _ _ => hsps'⟩)
      (by rw [hhdr_eq]; exact hm'')

/-! ## 8. `Analyze` Adapters (`13/13`) -/

private theorem analyze_deduce_sub : Spec.Deduce.deduceArrs ⊆ Spec.Analyze.analyzeArrays := by
  decide

private theorem analyze_deduce_lengths {h : FullHdr} {vs : ArrVals}
    (hl : Spec.Analyze.AnalyzeLengthsOk h vs) : Spec.Deduce.DeduceLengthsOk h vs :=
  { max_vars_lt := hl.max_vars_lt
    arena_cap_lt := hl.arena_cap_lt
    wcap_lt := hl.wcap_lt
    cur_vars_le := hl.cur_vars_le
    arena_len_le := hl.arena_len_le
    wlen_le := hl.wlen_le
    trail_end_le := hl.trail_end_le
    tmp_len_le := hl.tmp_len_le
    min_clr_len_le := hl.min_clr_len_le
    mark_len := hl.mark_len
    level_len := hl.level_len
    reason_len := hl.reason_len
    trail_len := hl.trail_len
    tmp_lits_len := hl.tmp_lits_len
    work_stk1_len := hl.work_stk1_len
    arena_len_arr := hl.arena_len_arr
    frame_trail_len := hl.frame_trail_len
    min_clr_len_arr := hl.min_clr_len_arr
    flags_len := hl.flags_len
    watch_vec_len := hl.watch_vec_len
    watch_stk_len := hl.watch_stk_len
    wsort_len := hl.wsort_len
    glue_used_len := hl.glue_used_len }

private theorem deduce_analyze_lengths {h h' : FullHdr} {vs vs' : ArrVals}
    (hfrm : Spec.Deduce.DeduceHdrFrame h h')
    (hl0 : Spec.Analyze.AnalyzeLengthsOk h vs)
    (hl' : Spec.Deduce.DeduceLengthsOk h' vs')
    (hun : ∀ a, a ∉ Spec.Deduce.deduceArrs → vs' a = vs a) :
    Spec.Analyze.AnalyzeLengthsOk h' vs' := by
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfrm.cfg
  have hac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hfrm.cfg
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hfrm.cfg
  have hdc : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hfrm.cfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hfrm.cfg
  have hrc : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hfrm.cfg
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hfrm.cfg
  have hd_mv : h'.d.mv = h.d.mv := congrArg FullHdrCfg.mv hfrm.cfg
  have hbc : h'.bva_cap = h.bva_cap := congrArg FullHdrCfg.bva_cap hfrm.cfg
  have hpr : h'.propagated = h.propagated :=
    congrArg Spec.Deduce.DeduceStaticHdr.propagated hfrm.static
  have hte : h'.trail_end = h.trail_end :=
    congrArg Spec.Deduce.DeduceStaticHdr.trail_end hfrm.static
  have hel : h'.extend_len = h.extend_len :=
    congrArg Spec.Deduce.DeduceStaticHdr.extend_len hfrm.static
  exact
    { max_vars_lt := hl'.max_vars_lt
      arena_cap_lt := hl'.arena_cap_lt
      wcap_lt := hl'.wcap_lt
      delayed_cap_lt := hdc ▸ hl0.delayed_cap_lt
      scratch_cap_lt := hsc ▸ hl0.scratch_cap_lt
      cur_vars_le := hl'.cur_vars_le
      arena_len_le := hl'.arena_len_le
      wlen_le := hl'.wlen_le
      trail_end_le := hl'.trail_end_le
      propagated_le := hpr ▸ hte ▸ hl0.propagated_le
      values_len := hmv ▸ ((show vs'.values = vs.values from hun .values (by decide)) ▸
        hl0.values_len)
      flags_len := hl'.flags_len
      level_len := hl'.level_len
      reason_len := hl'.reason_len
      trail_len := hl'.trail_len
      trail_pos_len := hmv ▸ ((show vs'.trail_pos = vs.trail_pos from hun .trail_pos (by decide)) ▸
        hl0.trail_pos_len)
      frame_trail_len := hl'.frame_trail_len
      watch_vec_len := hl'.watch_vec_len
      arena_len_arr := hl'.arena_len_arr
      watch_stk_len := hl'.watch_stk_len
      phases_len := hmv ▸ ((show vs'.phases = vs.phases from hun .phases (by decide)) ▸
        hl0.phases_len)
      phases_target_len := hmv ▸ ((show vs'.phases_target = vs.phases_target from
        hun .phases_target (by decide)) ▸ hl0.phases_target_len)
      phases_best_len := hmv ▸ ((show vs'.phases_best = vs.phases_best from
        hun .phases_best (by decide)) ▸ hl0.phases_best_len)
      heap_len_arr := hmv ▸ ((show vs'.heap = vs.heap from hun .heap (by decide)) ▸
        hl0.heap_len_arr)
      pos_len := hmv ▸ ((show vs'.pos = vs.pos from hun .pos (by decide)) ▸ hl0.pos_len)
      q_stamp_len := hmv ▸ ((show vs'.q_stamp = vs.q_stamp from hun .q_stamp (by decide)) ▸
        hl0.q_stamp_len)
      wsort_len := hl'.wsort_len
      score_len := hmv ▸ ((show vs'.score = vs.score from hun .score (by decide)) ▸
        hl0.score_len)
      last_learned_len := (show vs'.last_learned = vs.last_learned from
        hun .last_learned (by decide)) ▸ hl0.last_learned_len
      delayed_len_arr := hdc ▸ ((show vs'.delayed = vs.delayed from hun .delayed (by decide)) ▸
        hl0.delayed_len_arr)
      scratch_buf_len := hsc ▸ ((show vs'.scratch_buf = vs.scratch_buf from
        hun .scratch_buf (by decide)) ▸ hl0.scratch_buf_len)
      red_cap_lt := hrc ▸ hl0.red_cap_lt
      extend_cap_lt := hec ▸ hl0.extend_cap_lt
      extend_len_le := hel ▸ hec ▸ hl0.extend_len_le
      mv_le_max := hd_mv ▸ hmv ▸ hl0.mv_le_max
      bva_cap_eq := hbc ▸ hmv ▸ hd_mv ▸ hl0.bva_cap_eq
      glue_used_len := hl'.glue_used_len
      frame_dec_len := hmv ▸ ((show vs'.frame_dec = vs.frame_dec from hun .frame_dec (by decide)) ▸
        hl0.frame_dec_len)
      walk_best_len := hmv ▸ ((show vs'.walk_best = vs.walk_best from hun .walk_best (by decide)) ▸
        hl0.walk_best_len)
      q_prev_len := hmv ▸ ((show vs'.q_prev = vs.q_prev from hun .q_prev (by decide)) ▸
        hl0.q_prev_len)
      q_next_len := hmv ▸ ((show vs'.q_next = vs.q_next from hun .q_next (by decide)) ▸
        hl0.q_next_len)
      work_stk1_len := hl'.work_stk1_len
      work_stk2_len := hmv ▸ ((show vs'.work_stk2 = vs.work_stk2 from hun .work_stk2 (by decide)) ▸
        hl0.work_stk2_len)
      red_refs_len := hrc ▸ ((show vs'.red_refs = vs.red_refs from hun .red_refs (by decide)) ▸
        hl0.red_refs_len)
      extend_stk_len := hec ▸ ((show vs'.extend_stk = vs.extend_stk from
        hun .extend_stk (by decide)) ▸ hl0.extend_stk_len)
      tmp_len_le := hl'.tmp_len_le
      lit_mark_len := hmv ▸ ((show vs'.lit_mark = vs.lit_mark from hun .lit_mark (by decide)) ▸
        hl0.lit_mark_len)
      tmp_lits_len := hl'.tmp_lits_len
      min_clr_len_le := hl'.min_clr_len_le
      mark_len := hl'.mark_len
      min_clr_len_arr := hl'.min_clr_len_arr
      repr_len := hmv ▸ ((show vs'.repr = vs.repr from hun .repr (by decide)) ▸ hl0.repr_len)
      shrink_stk_len := hmv ▸ ((show vs'.shrink_stk = vs.shrink_stk from
        hun .shrink_stk (by decide)) ▸ hl0.shrink_stk_len) }

private theorem learnCut_to_deduceCut {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs : ArrVals} (hc : Spec.Learn.LearnCutCoreInvW F0 F_cur cut h vs) :
    Spec.Deduce.DeduceCutCoreInvW F0 F_cur cut h vs :=
  { ext_sound := hc.ext_sound, inconsistent_sound := hc.inconsistent_sound
    dense_zero := hc.dense_zero, arena := hc.arena, arena_nodup := hc.arena_nodup
    watches := hc.watches, cur_level_le := hc.cur_level_le, trail_lits_lt := hc.trail_lits_lt
    trail_vars_nodup := hc.trail_vars_nodup, vals_domain := hc.vals_domain
    vals_neg_iff := hc.vals_neg_iff, trail_vals_true := hc.trail_vals_true
    vals_pos_on_trail := hc.vals_pos_on_trail, vals_lvl_le := hc.vals_lvl_le
    dec_earliest := hc.dec_earliest, levels_inhabited := hc.levels_inhabited
    vals_level0_sound := hc.vals_level0_sound, trail_pos_inv := hc.trail_pos_inv
    vals_level0_rsn_none := hc.vals_level0_rsn_none, frame_trail_lt := hc.frame_trail_lt
    frame_trail_mono := hc.frame_trail_mono, frame_trail_before_lt := hc.frame_trail_before_lt
    reason_inv_below := hc.reason_inv_below, reason_lit_mem_below := hc.reason_lit_mem_below
    cut_le := hc.cut_le, reason_inv_cut := hc.reason_inv_cut
    reason_lit_mem_cut := hc.reason_lit_mem_cut }

private theorem deduceOtfs_to_learnOtfs {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hc : Spec.Deduce.DeduceOtfsCoreInvW F0 F_cur h vs) :
    Spec.Learn.LearnOtfsCoreInvW F0 F_cur h vs :=
  { ext_sound := hc.ext_sound, inconsistent_sound := hc.inconsistent_sound
    dense_zero := hc.dense_zero, arena := hc.arena, arena_nodup := hc.arena_nodup
    watches := hc.watches, cur_level_le := hc.cur_level_le, trail_lits_lt := hc.trail_lits_lt
    trail_vars_nodup := hc.trail_vars_nodup, vals_domain := hc.vals_domain
    vals_neg_iff := hc.vals_neg_iff, trail_vals_true := hc.trail_vals_true
    vals_pos_on_trail := hc.vals_pos_on_trail, vals_lvl_le := hc.vals_lvl_le
    dec_earliest := hc.dec_earliest, levels_inhabited := hc.levels_inhabited
    vals_level0_sound := hc.vals_level0_sound, trail_pos_inv := hc.trail_pos_inv
    vals_level0_rsn_none := hc.vals_level0_rsn_none, frame_trail_lt := hc.frame_trail_lt
    frame_trail_mono := hc.frame_trail_mono, frame_trail_before_lt := hc.frame_trail_before_lt
    reason_inv_below := hc.reason_inv_below, reason_lit_mem_below := hc.reason_lit_mem_below }

private theorem deduceCut_to_learnCut {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs : ArrVals} (hc : Spec.Deduce.DeduceCutCoreInvW F0 F_cur cut h vs) :
    Spec.Learn.LearnCutCoreInvW F0 F_cur cut h vs :=
  ⟨deduceOtfs_to_learnOtfs hc.toDeduceOtfsCoreInvW, hc.cut_le, hc.reason_inv_cut,
   hc.reason_lit_mem_cut⟩

/-- Adapter `Proofs.Analyze.deduce1uipSpec ≤ Spec.Deduce.deduceFirstUipSpec`. -/
public theorem analyze_deduce1uip_le :
    Proofs.Analyze.deduce1uipSpec.Le Spec.Deduce.deduceFirstUipSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, cut, h, ext, vs, R, hcut, hlp, hcl_pos, hcf, hm, hQ⟩
  have hm0 : (Spec.Analyze.AnalyzeMem hp h ext vs ⋆ R) m := by
    simpa [Proofs.Analyze.analyzeEmpFrame, sep_emp, sep_assoc] using hm
  have hc0 := ArrSet.carve (h := h) (as := Spec.Analyze.analyzeArrays) (vs := vs)
    Spec.Deduce.deduceArrs analyze_deduce_sub Spec.Analyze.analyzeArrays_nodup
    Spec.Deduce.deduceArrs_nodup
  dsimp only [Spec.Analyze.AnalyzeMem] at hm0
  rw [hc0] at hm0
  refine ⟨F0, F_cur, cut, h, ext, vs,
    ArrSet h (Spec.Analyze.analyzeArrays.filter (· ∉ Spec.Deduce.deduceArrs)) vs ⋆ R,
    ⟨hcut.m6, analyze_deduce_lengths hcut.lengths, learnCut_to_deduceCut hcut.core, hcut.mrk_zero⟩,
    hlp, hcl_pos, hcf, by framecalc using hm0, ?_⟩
  intro r h' ext' vs' m' hfrm hm6' _hext hlen' hun hrefs hgu23 hret h20 h0 h1 h2 hm'
  have hcr := ArrSet.congr_hdr hfrm.cfg (as := Spec.Analyze.analyzeArrays.filter
    (· ∉ Spec.Deduce.deduceArrs)) (vs := vs)
  have hcv_rest : ArrSet h' (Spec.Analyze.analyzeArrays.filter (· ∉ Spec.Deduce.deduceArrs)) vs =
      ArrSet h' (Spec.Analyze.analyzeArrays.filter (· ∉ Spec.Deduce.deduceArrs)) vs' :=
    ArrSet.congr_vals fun a ha => (hun a (of_decide_eq_true (List.mem_filter.mp ha).2)).symm
  have hc1 := ArrSet.carve (h := h') (as := Spec.Analyze.analyzeArrays) (vs := vs')
    Spec.Deduce.deduceArrs analyze_deduce_sub Spec.Analyze.analyzeArrays_nodup
    Spec.Deduce.deduceArrs_nodup
  have hm_fin : (Spec.Analyze.AnalyzeMem hp h' ext' vs' ⋆
      Proofs.Analyze.analyzeEmpFrame hp h' ⋆ R) m' := by
    dsimp only [Spec.Analyze.AnalyzeMem, Proofs.Analyze.analyzeEmpFrame]
    rw [hc1, ← hcv_rest, ← hcr]
    framecalc using hm'
  have hcv' : h'.cur_vars = h.cur_vars := congrArg Spec.Deduce.DeduceStaticHdr.cur_vars hfrm.static
  have hcl' : h'.cur_level = h.cur_level :=
    congrArg Spec.Deduce.DeduceStaticHdr.cur_level hfrm.static
  have hal' : h'.arena_len = h.arena_len :=
    congrArg Spec.Deduce.DeduceStaticHdr.arena_len hfrm.static
  have hmv' : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfrm.cfg
  have hfu' : h'.fuel = h.fuel := congrArg Spec.Deduce.DeduceStaticHdr.fuel hfrm.static
  have hdm' : h'.dense_mode = h.dense_mode :=
    congrArg Spec.Deduce.DeduceStaticHdr.dense_mode hfrm.static
  have hlen_a := deduce_analyze_lengths hfrm hcut.lengths hlen' hun
  have hll' : Spec.Reduce.LastLearnedWf h' vs'.arena vs'.last_learned := by
    intro i hi
    have hprev := hcut.last_learned i hi
    have hll_eq : vs'.last_learned = vs.last_learned := hun .last_learned (by decide)
    rw [hll_eq]
    rcases hprev with hnil | hmem
    · exact Or.inl hnil
    · right; rwa [hrefs]
  have hfd' : Spec.Reduce.FrameDecOk h' vs'.frame_dec := by
    intro L h1L hLcl
    have hfd_eq : vs'.frame_dec = vs.frame_dec := hun .frame_dec (by decide)
    rw [hfd_eq, hcv']
    exact hcut.frame_dec_ok L h1L (hcl' ▸ hLcl)
  have hlm' : Spec.Learn.LitMarkZero h' vs'.lit_mark := by
    intro l hl
    have hlm_eq : vs'.lit_mark = vs.lit_mark := hun .lit_mark (by decide)
    rw [hlm_eq]
    exact hcut.lit_mark_zero l (hmv' ▸ hl)
  refine hQ r h' ext' vs' m'
    { cfg_eq := hfrm.cfg, m6 := hm6', lengths := hlen_a, ret_cases := hret
      cur_vars_eq := hcv', fuel_eq := hfu', glue_used23_eq := hgu23
      on_20 := fun eq =>
        let ⟨huns, ho⟩ := h20 eq
        ⟨huns, ⟨ho.m6, hlen_a, deduceOtfs_to_learnOtfs ho.core, hll', hfd', ho.mrk_zero, hlm'⟩,
         Nat.le_of_eq (congrArg BitVec.toNat hcl'), hdm'⟩
      on_0 := fun eq =>
        let ho := h0 eq
        ⟨ho.m6, hlen_a, deduceOtfs_to_learnOtfs ho.core, hll', hfd', ho.mrk_zero, hlm'⟩
      on_1 := fun eq =>
        let ⟨ho, htl1, htl_cv, hnd, hvals, htl_lv, h0_lv, hent⟩ := h1 eq
        ⟨⟨ho.m6, hlen_a, deduceOtfs_to_learnOtfs ho.core, hll', hfd', ho.mrk_zero, hlm'⟩,
         hcl', htl1, htl_cv, hnd, hvals, htl_lv, h0_lv, hent⟩
      on_2 := fun eq =>
        let ⟨cut', hcle, hc, hlp', hcf'⟩ := h2 eq
        ⟨cut', hcle, ⟨hc.m6, hlen_a, deduceCut_to_learnCut hc.core, hll', hfd', hc.mrk_zero, hlm'⟩,
         hlp', hcl', hcf'⟩ } hm_fin

/-- Adapter `Proofs.Analyze.resetAnalyzedSpec ≤ Spec.Deduce.resetAnalyzedSpec`. -/
public theorem analyze_resetAnalyzed_le :
    Proofs.Analyze.resetAnalyzedSpec.Le Spec.Deduce.resetAnalyzedSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, mrk, ws1, R, hmv, hcv, hmcl, hmk, hws, hm, hQ⟩
  refine ⟨h, { ArrVals.empty with mark := mrk, work_stk1 := ws1 }, R, ⟨hmv, hcv, hmcl, hmk, hws⟩,
    by simp only [Spec.Deduce.resetAnaArrs, ArrSet, ArrSet.sepL, List.map, arrAtom, sep_emp]
       framecalc using hm,
    fun mrk' m' hmk' hzero _ hcov' hm' => by
      simp only [Spec.Deduce.resetAnaArrs, ArrSet, ArrSet.sepL, List.map, arrAtom,
        sep_emp, sep_assoc] at hm'
      exact hQ mrk' m' hmk' hzero hcov' (by framecalc using hm')⟩

/-- Adapter `Proofs.Analyze.bumpAnalyzedSpec ≤ Spec.Bump.bumpAnalyzedSpec`. -/
public theorem analyze_bumpAnalyzed_le :
    Proofs.Analyze.bumpAnalyzedSpec.Le Spec.Bump.bumpAnalyzedSpec := by
  rintro ⟨hp, allow_r, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hm6, hlen, hpre, hm, hQ⟩
  have hblen : Spec.Bump.BumpLengthsOk h (toBumpArrs vs) :=
    ⟨hlen.max_vars_lt, hlen.arena_cap_lt, hlen.scratch_cap_lt, hlen.cur_vars_le, hlen.arena_len_le,
      hlen.tmp_len_le, hlen.min_clr_len_le, hlen.values_len, hlen.mark_len, hlen.flags_len,
      hlen.level_len, hlen.reason_len, hlen.tmp_lits_len, hlen.repr_len, hlen.arena_len_arr,
      hlen.heap_len_arr, hlen.pos_len, hlen.q_prev_len, hlen.q_next_len, hlen.q_stamp_len,
      hlen.wsort_len, hlen.work_stk1_len, hlen.score_len, hlen.scratch_buf_len⟩
  have hbmode : Spec.Bump.BumpAnalyzedModePre allow_r h (toBumpArrs vs) := by
    dsimp [Spec.Bump.BumpAnalyzedModePre]; dsimp [Proofs.Analyze.BumpPre] at hpre
    split at hpre <;> rename_i hc <;> simp only [hc] <;> exact hpre
  refine ⟨h, ext, toBumpArrs vs, R, ⟨hm6, hblen, hbmode⟩,
    by rw [← restoreBumpMem_eq_bumpMem]
       simpa [Proofs.Analyze.analyzeEmpFrame, sep_emp, sep_assoc] using hm, ?_⟩
  intro h' ext' arrs' m' hpost hm'
  let vs' : ArrVals :=
    { vs with
      values := arrs'.values, mark := arrs'.mark, flags := arrs'.flags,
      level := arrs'.level, reason := arrs'.reason, tmp_lits := arrs'.tmp_lits, repr := arrs'.repr,
      arena := arrs'.arena, heap := arrs'.heap, pos := arrs'.pos, q_prev := arrs'.q_prev,
      q_next := arrs'.q_next, q_stamp := arrs'.q_stamp, wsort := arrs'.wsort,
      work_stk1 := arrs'.work_stk1, score := arrs'.score, scratch_buf := arrs'.scratch_buf }
  have hm'' : (Spec.Analyze.RestoreBumpMem hp h' ext' vs' ⋆
      Proofs.Analyze.analyzeEmpFrame hp h' ⋆ R) m' := by
    rw [restoreBumpMem_eq_bumpMem, show toBumpArrs vs' = arrs' by cases arrs'; rfl]
    simpa [Proofs.Analyze.analyzeEmpFrame, sep_emp, sep_assoc] using hm'
  have hl := hpost.lengths
  exact hQ h' ext' vs' m'
    ⟨⟨hpost.hdr.cfg, bumpCore_to_analyze hpost.hdr.core, hpost.hdr.extend_len⟩,
      hpost.m6, hpost.ext_w2a,
      ⟨hl.max_vars_lt, hl.arena_cap_lt, hl.scratch_cap_lt, hl.cur_vars_le, hl.arena_len_le,
        hl.tmp_len_le, hl.min_clr_len_le, hl.values_len, hl.mark_len, hl.flags_len, hl.level_len,
        hl.reason_len, hl.tmp_lits_len, hl.repr_len, hl.arena_len_arr, hl.heap_len_arr, hl.pos_len,
        hl.q_prev_len, hl.q_next_len, hl.q_stamp_len, hl.wsort_len, hl.work_stk1_len, hl.score_len,
        hl.scratch_buf_len⟩,
      hpost.values_eq, hpost.flags_eq, hpost.level_eq, hpost.reason_eq, hpost.tmp_lits_eq,
      hpost.arena_eq, hpost.cov_pres, hpost.no_reasons⟩ hm''

/-- Adapter `Proofs.Analyze.hdrScratchVoidSpec [] ≤ Spec.Limits.tickReluctantSpec`. -/
public theorem analyze_tickReluctant_le :
    (Proofs.Analyze.hdrScratchVoidSpec []).Le Spec.Limits.tickReluctantSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, R, hm, hQ⟩; obtain ⟨hf, hmcl⟩ := tickReluctantHdr_frame h
  exact ⟨h, R, hm, fun m' hm' => hQ _ m' hf hmcl hm'⟩

/-- Adapter `Proofs.Analyze.hdrScratchVoidSpec [i64] ≤ Spec.Limits.updateSmoothSpec`. -/
public theorem analyze_updateSmooth_le :
    (Proofs.Analyze.hdrScratchVoidSpec [i64]).Le Spec.Limits.updateSmoothSpec := by
  rintro ⟨hp, glue, ⟨⟩⟩ m Q X ⟨h, R, hm, hQ⟩; refine ⟨h, R, hm, ?_⟩
  split
  · exact hQ h m ⟨rfl, rfl, rfl⟩ rfl hm
  · intro fb fe sb se m' _ hm'; obtain ⟨hf, hmcl⟩ := updateSmoothHdr_frame h fb fe sb se
    exact hQ _ m' hf hmcl hm'

/-- Adapter `Proofs.Analyze.m6DelayW2aSpec [i64] [Ty.bool] ≤ Spec.Tiers.delayingSpec`. -/
public theorem analyze_delaying_le :
    (Proofs.Analyze.m6DelayW2aSpec [i64] [Ty.bool]).Le Spec.Tiers.delayingSpec := by
  rintro ⟨hp, id, ⟨⟩⟩ m Q X ⟨h, ext, R, hm6, hm, hQ⟩
  exact ⟨h, ext, R, hm6, hm, fun r ext' m' hm6' hrel hm' => hQ (r, ()) ext' m' hm6' hrel hm'⟩

/-- Adapter `Proofs.Analyze.m6DelayW2aSpec [] [Ty.bool] ≤ Spec.Tiers.decisionRateAllowSpec`. -/
public theorem analyze_decisionRateAllow_le :
    (Proofs.Analyze.m6DelayW2aSpec [] [Ty.bool]).Le Spec.Tiers.decisionRateAllowSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, R, hm6, hm, hQ⟩
  exact ⟨h, ext, R, hm6, hm, fun r ext' m' hm6' hok' heq hm' =>
    hQ (r, ()) ext' m' hm6' (fun hok => ⟨hok', fun _ _ _ => (heq hok) ▸ rfl⟩) hm'⟩

/-- Adapter `Proofs.Analyze.m6DelayW2aSpec [i64] [] ≤ Spec.Tiers.bumpDelaySpec`. -/
public theorem analyze_bumpDelay_le :
    (Proofs.Analyze.m6DelayW2aSpec [i64] []).Le Spec.Tiers.bumpDelaySpec := by
  rintro ⟨hp, id, ⟨⟩⟩ m Q X ⟨h, ext, R, hm6, hm, hQ⟩
  exact ⟨h, ext, R, hm6, hm, fun ext' m' hm6' hrel hm' => hQ () ext' m' hm6' hrel hm'⟩

/-- Adapter `Proofs.Analyze.m6DelayW2aSpec [i64] [] ≤ Spec.Tiers.reduceDelaySpec`. -/
public theorem analyze_reduceDelay_le :
    (Proofs.Analyze.m6DelayW2aSpec [i64] []).Le Spec.Tiers.reduceDelaySpec := by
  rintro ⟨hp, id, ⟨⟩⟩ m Q X ⟨h, ext, R, hm6, hm, hQ⟩
  exact ⟨h, ext, R, hm6, hm, fun ext' m' hm6' hrel hm' => hQ () ext' m' hm6' hrel hm'⟩

/-- Adapter `Proofs.Analyze.updateTierLimitsSpec ≤ Spec.Tiers.updateTierLimitsSpec`. -/
public theorem analyze_updateTierLimits_le :
    Proofs.Analyze.updateTierLimitsSpec.Le Spec.Tiers.updateTierLimitsSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, R, hm6, hm, hQ⟩
  refine ⟨h, ext, R, hm6, hm, fun t1' t2' ext' m' hm6' hok' hpres hm' => ?_⟩
  obtain ⟨hf, hmcl⟩ := tierLimitsHdr_frame h t1' t2'
  exact hQ _ ext' m' hf hmcl hm6' (fun hok => ⟨hok', hpres hok⟩) hm'

/-- Adapter `Proofs.Analyze.drUpdateSpec ≤ Spec.Tiers.decisionRateUpdateSpec`. -/
public theorem analyze_drUpdate_le :
    Proofs.Analyze.drUpdateSpec.Le Spec.Tiers.decisionRateUpdateSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, R, hm6, hm, hQ⟩
  exact ⟨h, ext, R, hm6, hm, fun ext' m' hm6' _ _ hm' => hQ ext' m' hm6' hm'⟩

/-- Adapter `Proofs.Analyze.assignAtLevel0Spec ≤ Spec.Backtrack.assignAtLevelSpec`. -/
public theorem analyze_assignAtLevel0_le :
    Proofs.Analyze.assignAtLevel0Spec.Le Spec.Backtrack.assignAtLevelSpec := by
  rintro ⟨hp, lit, rsn, alvl, ⟨⟩⟩ m Q X ⟨h, vs, R, hlen, halvl, hlit, hte, h0, hm, hQ⟩
  have hrl := hlen.toRestoreBumpLengthsOk; have hcv := hrl.cur_vars_le; let v := lit.toNat / 2
  let ph' := if h.probing = 0#64
    then vs.phases.set v (if lit &&& 1#32 ≠ 0#32 then 255#8 else 1#8) else vs.phases
  refine assignAtLevel_lvl0_core (by decide : Proofs.Analyze.assign0Arrays.Perm assignDeactStdArrs)
    halvl hcv hrl.max_vars_lt (hrl.values_len ▸ Nat.mul_le_mul_left 2 hcv) (hlen.phases_len ▸ hcv)
    (hrl.flags_len ▸ hcv) (hrl.level_len ▸ hcv) (hrl.reason_len ▸ hcv)
    (hlen.trail_pos_len ▸ hcv) (Nat.le_of_eq hlen.trail_len.symm)
    (hlen.q_prev_len ▸ hcv) (hlen.q_next_len ▸ hcv) (hrl.q_stamp_len ▸ hcv)
    (hrl.heap_len_arr ▸ hcv) (hrl.pos_len ▸ hcv) (hrl.score_len ▸ hcv) hlit hte h0 hm ?_
  intro unass' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' m' h_b vs_b hfl' hqp' hqn' hhp' hps' hm'
  have hsw : BitVec.setWidth 32 h.trail_end = BitVec.ofNat 32 h.trail_end.toNat :=
    BitVec.eq_of_toNat_eq (by simp)
  refine hQ fl' qp' qn' hp' ps' ph' unass' (h.unflushed + 1#64) qsi' qss' qf' ql' hl' m'
    (hfl'.trans hrl.flags_len) (by dsimp [ph']; split <;> simp [hlen.phases_len])
    (hqp'.trans hlen.q_prev_len) (hqn'.trans hlen.q_next_len) (hhp'.trans hrl.heap_len_arr)
    (hps'.trans hrl.pos_len) ?_
  have hh' : Spec.Backtrack.assignHdrLvl0Set h unass' qsi' qss' qf' ql' hl' =
      { h with trail_end := h.trail_end + 1#64, unassigned := unass',
               unflushed := h.unflushed + 1#64, q_search_idx := qsi', q_search_stamp := qss',
               q_first := qf', q_last := ql', heap_len := hl' } := by
    cases h; rfl
  dsimp only [h_b, vs_b] at hm'
  rw [hh'] at hm'
  simpa only [ph', v, hsw, show (255#8 : BitVec 8) = 0xFF#8 from rfl,
    show (4294967295#32 : BitVec 32) = 0xFFFFFFFF#32 from rfl] using hm'

/-- Adapter `Proofs.Analyze.btAfterConfl0Spec ≤ Spec.Backtrack.backtrackAfterConflictSpec`. -/
public theorem analyze_btAfterConfl0_le :
    Proofs.Analyze.btAfterConfl0Spec.Le Spec.Backtrack.backtrackAfterConflictSpec := by
  rintro ⟨hp, tgt, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, R, hlen, hotfs, hcl_pos, htgt, hm, hQ⟩
  have hrl := hlen.toRestoreBumpLengthsOk
  have hperm : Proofs.Analyze.backtrackArrays.Perm btStdArrs := by decide
  have hden := backtrackArrLens_build (fun _ ha => hperm.mem_iff.mp ha) hrl.values_len hrl.flags_len
    hrl.level_len hrl.reason_len hlen.trail_len hlen.trail_pos_len hlen.frame_trail_len
    hlen.phases_target_len hlen.phases_best_len hrl.heap_len_arr hrl.pos_len hrl.q_stamp_len
    hrl.score_len
  refine ⟨h, vs.values, vs.phases_target, vs.phases_best, vs.flags, vs.level, vs.reason, vs.trail,
    vs.trail_pos, vs.q_stamp, vs.frame_trail, vs.heap, vs.pos, vs.score, R,
    backtrackOk_of_dense hperm hden hrl.max_vars_lt hrl.cur_vars_le
      hlen.trail_end_le hotfs.cur_level_le,
    by rw [← backtrackArrs_mem_iff hp h vs hperm]; exact hm, ?_⟩
  have hnot : ¬ (h.cur_level.toNat ≤ tgt.toNat) := by rw [htgt]; exact Nat.not_le_of_gt hcl_pos
  simp only [hnot, ↓reduceIte]
  intro ta' ba' hl' unass' qsi' qss' te' prop' vals' ptgt' pbst' lvl' rsns' trl' tpos'
    hp' ps' m' ⟨hptl, hpbl, hraw⟩ hm'
  refine bt_else_core hperm hden hrl.cur_vars_le hlen.trail_end_le (Nat.lt_of_not_le hnot)
    ⟨hotfs.trail_lits_lt, hotfs.trail_vars_nodup, hotfs.vals_domain, hotfs.vals_neg_iff,
      hotfs.trail_vals_true, hotfs.vals_pos_on_trail, hotfs.vals_lvl_le, hotfs.dec_earliest,
      hotfs.levels_inhabited, hotfs.vals_level0_sound, hotfs.trail_pos_inv,
      hotfs.vals_level0_rsn_none, hotfs.frame_trail_lt, hotfs.frame_trail_mono,
      hotfs.frame_trail_before_lt⟩ hptl hpbl hraw hm'
    fun hinv hx hlen' h_unowned htele hprople _ _ hm'' => ?_
  obtain ⟨hmv2, hcv', hal', hwl', hdm', hinc', _, hcl', _, hfl', hpr', hel', htl', hmcl', hcfg'⟩ :=
    backtrackHdrSet_fields h ta' ba' hl' unass' qsi' qss' te' prop' tgt
  have ⟨hri', hrm'⟩ := backtrack_reduce_reasons_xfer hx hraw hinv (Nat.lt_of_not_le hnot)
    hotfs.arena hotfs.reason_inv_below hotfs.reason_lit_mem_below
  let p := hx.pre; let h' := btHdr h ta' ba' hl' unass' qsi' qss' te' prop' tgt
  let vs' := btVs vs vals' ptgt' pbst' lvl' rsns' trl' tpos' hp' ps'
  have hotfs' : Spec.Analyze.FailedLitOtfsCoreInvW F0 F_cur h' vs' :=
    ⟨hcv' ▸ hotfs.ext_sound, hinc' ▸ hotfs.inconsistent_sound, hdm' ▸ hotfs.dense_zero,
      arenaClausesInv_of_hdr_eq hcv' hal' hotfs.arena, hx.cur_level_le, p.trail_lits_lt,
      p.trail_vars_nodup, p.vals_domain, p.vals_neg_iff, p.trail_vals_true,
      p.vals_pos_on_trail, p.vals_lvl_le, p.dec_earliest, p.levels_inhabited,
      p.vals_level0_sound, p.trail_pos_inv, p.vals_level0_rsn_none,
      p.frame_trail_lt, p.frame_trail_mono, p.frame_trail_before_lt,
      fun idx hidx _ => hri' idx hidx trivial, fun idx hidx _ => hrm' idx hidx trivial⟩
  exact hQ h' vs' m' ⟨hcfg',
    ⟨⟨hmv2.symm ▸ hrl.max_vars_lt, hrl.arena_cap_lt, hrl.scratch_cap_lt,
        hmv2.symm ▸ hcv' ▸ hrl.cur_vars_le, hal' ▸ hrl.arena_len_le,
        hmv2.symm ▸ htl' ▸ hrl.tmp_len_le, hmv2.symm ▸ hmcl' ▸ hrl.min_clr_len_le,
        hlen' .values (by decide), hmv2.symm ▸ hrl.mark_len, hlen' .flags (by decide),
        hlen' .level (by decide), hlen' .reason (by decide), hmv2.symm ▸ hrl.tmp_lits_len,
        hmv2.symm ▸ hrl.repr_len, hrl.arena_len_arr, hlen' .heap (by decide),
        hlen' .pos (by decide),
        hmv2.symm ▸ hrl.q_prev_len, hmv2.symm ▸ hrl.q_next_len, hlen' .q_stamp (by decide),
        hmv2.symm ▸ hrl.wsort_len, hmv2.symm ▸ hrl.work_stk1_len, hlen' .score (by decide),
        hrl.scratch_buf_len⟩,
      hcv' ▸ Nat.le_trans htele hlen.trail_end_le, hprople, hlen' .trail (by decide),
      hlen' .trail_pos (by decide), hlen' .frame_trail (by decide), hmv2.symm ▸ hlen.frame_dec_len,
      hmv2.symm ▸ hlen.phases_len, hlen' .phases_target (by decide),
      hlen' .phases_best (by decide)⟩,
    h_unowned,
    ⟨hotfs', fun idx hidx => hri' idx hidx trivial, fun idx hidx => hrm' idx hidx trivial⟩,
    hcl'.trans htgt, hcv', hal', hwl', hfl', hpr', hdm', rfl, hel', htl', hmcl'⟩ hm''

/-! ## 9. `Decide` Adapter (`1/1`) -/

/-- Adapter `Proofs.Decide.assignSpec ≤ Spec.Backtrack.assignSpec`. -/
public theorem decide_assign_le : Proofs.Decide.assignSpec.Le Spec.Backtrack.assignSpec := by
  rintro ⟨hp, lit, rsn, ⟨⟩⟩ m Q X ⟨h, vs, R, hok, hlit, hte, h0, hm, hQ⟩
  let alvl := BitVec.ofNat 32 h.cur_level.toNat
  have hmv31 : h.max_vars.toNat < 2 ^ 31 := by
    have h1 := hok.max_vars_lt; rw [dimacsBound_val] at h1; omega
  have halvl : alvl ≠ 0#32 := fun heq => Nat.ne_of_gt hok.cur_level_pos <| by
    have h1 := congrArg BitVec.toNat heq; have hmv32 : h.max_vars.toNat < 2 ^ 32 := by omega
    simpa [alvl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hok.cur_level_le hmv32)] using h1
  have hcv := hok.cur_vars_le
  have hnot : ¬ (h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
      vs.values[lit.toNat]?.getD 0#8 ≠ 0#8) :=
    not_or.mpr ⟨Nat.not_le.mpr hlit, not_or.mpr ⟨Nat.not_le.mpr hte, fun hc => hc h0⟩⟩
  have hcond_full : h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
      vs.values[lit.toNat]?.getD 0#8 ≠ 0#8 ∨ alvl ≠ 0#32 := Or.inr (Or.inr (Or.inr halvl))
  refine ⟨h, vs.values, vs.phases, vs.flags, vs.level, vs.reason, vs.trail, vs.trail_pos, R,
    ⟨hcv, hmv31, hok.values_len ▸ Nat.mul_le_mul_left 2 hcv, hok.phases_len ▸ hcv,
      hok.flags_len ▸ hcv, hok.level_len ▸ hcv, hok.reason_len ▸ hcv,
      hok.trail_pos_len ▸ hcv, Nat.le_of_eq hok.trail_len.symm⟩, ?_⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcond_full)]
  refine ⟨by rw [← assignArrs_mem_iff hp h vs,
      ← ArrSet.perm (by decide : Proofs.Decide.assignArrays.Perm assignStdArrs)]; exact hm, ?_⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  intro m' hm'; dsimp [Spec.Backtrack.assignPostMem] at hm'
  let v := lit.toNat / 2
  let unass' := if vs.flags[v]?.getD 0#32 &&& 1#32 ≠ 0#32 ∧ 0 < h.unassigned.toNat
    then h.unassigned - 1#64 else h.unassigned
  let ph' := if h.probing = 0#64
    then vs.phases.set v (if lit &&& 1#32 ≠ 0#32 then 255#8 else 1#8) else vs.phases
  let h' := Spec.Backtrack.assignHdrSet h lit vs.flags alvl; let vs' := assignVs h vs lit rsn alvl
  change (Spec.Backtrack.AssignMem hp h' vs'.values vs'.phases vs'.flags vs'.level
    vs'.reason vs'.trail vs'.trail_pos ⋆ R) m' at hm'
  rw [← assignArrs_mem_iff hp h' vs',
    ← ArrSet.perm (by decide : Proofs.Decide.assignArrays.Perm assignStdArrs)] at hm'
  dsimp only [vs', assignVs, h'] at hm'; simp only [halvl, ne_eq, ↓reduceIte] at hm'
  rw [← decide_assignHdr_eq h lit vs.flags alvl halvl unass' rfl] at hm'
  exact hQ vs.flags unass' ph' m' hok.flags_len
    (by dsimp [ph']; split <;> simp [hok.phases_len]) hm'

/-! ## 10. `Restart` Adapter (`1/1`) -/

/-- Adapter `Proofs.Restart.backtrackSpec ≤ Spec.Backtrack.backtrackSpec`. -/
public theorem restart_backtrack_le :
    Proofs.Restart.backtrackSpec.Le Spec.Backtrack.backtrackSpec := by
  rintro ⟨hp, tgt, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, R, ⟨hb, hlen, hcw, _⟩, hm, hQ⟩
  have hperm : Proofs.Restart.backtrackArrays.Perm btStdArrs := by decide
  refine ⟨h, vs.values, vs.phases_target, vs.phases_best, vs.flags, vs.level, vs.reason, vs.trail,
    vs.trail_pos, vs.q_stamp, vs.frame_trail, vs.heap, vs.pos, vs.score, R,
    backtrackOk_of_dense hperm hlen hb.max_vars_lt hb.cur_vars_le hb.trail_end_le hcw.cur_level_le,
    by rw [← backtrackArrs_mem_iff hp h vs hperm]; exact hm, ?_⟩
  by_cases hle : h.cur_level.toNat ≤ tgt.toNat
  · simp only [hle, ↓reduceIte]
    exact hQ h vs m ⟨by cases h; rfl, hb, hlen, fun _ _ => rfl,
      ⟨rfl, rfl, rfl, rfl⟩, hcw, (Nat.min_eq_left hle).symm⟩ hm
  · simp only [hle, ↓reduceIte]
    intro ta' ba' hl' unass' qsi' qss' te' prop' vals' ptgt' pbst' lvl' rsns' trl' tpos'
      hp' ps' m' ⟨hptl, hpbl, hraw⟩ hm'
    refine bt_else_core hperm hlen hb.cur_vars_le hb.trail_end_le (Nat.lt_of_not_le hle)
      ⟨hcw.trail_lits_lt, hcw.trail_vars_nodup, hcw.vals_domain, hcw.vals_neg_iff,
        hcw.trail_vals_true, hcw.vals_pos_on_trail, hcw.vals_lvl_le, hcw.dec_earliest,
        hcw.levels_inhabited, hcw.vals_level0_sound, hcw.trail_pos_inv, hcw.vals_level0_rsn_none,
        hcw.frame_trail_lt, hcw.frame_trail_mono, hcw.frame_trail_before_lt⟩ hptl hpbl hraw hm'
      fun hinv hx hlen' h_unowned htele hprople _ _ hm'' => ?_
    obtain ⟨hmv2, hcv', hal', hwl', hdm', hinc', _, hcl', _⟩ :=
      backtrackHdrSet_fields h ta' ba' hl' unass' qsi' qss' te' prop' tgt
    have ⟨hri', hrm'⟩ := backtrack_dense_reasons_xfer hx hraw hinv (Nat.lt_of_not_le hle)
      hcw.arena hcw.reason_inv hcw.reason_lit_mem
    let p := hx.pre; let h' := btHdr h ta' ba' hl' unass' qsi' qss' te' prop' tgt
    let vs' := btVs vs vals' ptgt' pbst' lvl' rsns' trl' tpos' hp' ps'
    exact hQ h' vs' m' ⟨by cases h; rfl,
      ⟨hmv2.symm ▸ hb.max_vars_lt, hb.arena_cap_lt, hb.wcap_lt, hmv2.symm ▸ hcv' ▸ hb.cur_vars_le,
        hal' ▸ hb.arena_len_le, hwl' ▸ hb.wlen_le,
        hcv' ▸ Nat.le_trans htele hb.trail_end_le, hprople⟩,
      hlen', h_unowned, ⟨rfl, rfl, rfl, rfl⟩,
      ⟨hcv' ▸ hcw.ext_sound, hinc' ▸ hcw.inconsistent_sound, hcv' ▸ hal' ▸ hcw.arena,
        hcv' ▸ hal' ▸ hwl' ▸ hdm' ▸ hcw.watches, hx.cur_level_le, p.trail_lits_lt,
        p.trail_vars_nodup, p.vals_domain, p.vals_neg_iff, p.trail_vals_true,
        p.vals_pos_on_trail, p.vals_lvl_le, p.dec_earliest, p.levels_inhabited,
        p.vals_level0_sound, p.trail_pos_inv, p.vals_level0_rsn_none,
        p.frame_trail_lt, p.frame_trail_mono, p.frame_trail_before_lt, hri', hrm',
        hal' ▸ hcw.srch_ok⟩,
      by rw [hcl']; exact (Nat.min_eq_right (Nat.le_of_not_le hle)).symm⟩ hm''

/-! ## 11. `Reorder` Adapter (`1/1`) -/

/-- Adapter `Proofs.Reorder.rescaleScoresSpec ≤ Spec.Bump.rescaleScoresSpec`. -/
public theorem reorder_rescaleScores_le :
    Proofs.Reorder.rescaleScoresSpec.Le Spec.Bump.rescaleScoresSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, sc, R, hcv, hm, hQ⟩
  exact ⟨h, sc, R, ⟨hcv, array64_length_lt_pow61_of_hdr hm⟩, hm, hQ⟩

end LeanQbe.T.Examples.Kissat.Proofs.Full
