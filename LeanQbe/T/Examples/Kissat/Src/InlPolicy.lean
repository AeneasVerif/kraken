/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Inline
public import LeanQbe.T.Examples.Kissat.Src.Full
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainLemmas

/-!
# Legacy-Free `418`-Fn Profile-Guided Inline Policy (`Src.InlPolicy`)

Clean, `Full*`-free, `PatchModule`-free, `Solver`-free PGO inline policy for
`Src.Full.kissatModule` (`418` live functions), matching Step-13 `OPT-9` Arm B + Tier A/B PGO
budgets filtered strictly to the `418` live functions in `Src.Full.kissatFns`:
* **Wave-6 P3 C4 rebalance**: `kissat_analyze_reason => 0`, `kissat_bump_variable => 0`,
  `kissat_move_to_front => 0` (all in `keepOutOfLine`), `f64u_add => 165`, and
  `kissat_minimize_mark => 45` (removing `f64u_add` and `kissat_minimize_mark` from
  `keepOutOfLine`), overriding Tier A (`kissat_analyze_reason => 480`) and keeping `Tier B`
  (`f64u_round_pack => 0` out-of-line).
* **Gate-G4-winning `OPT-9` Arm B**: `kissat_forward_scan_literal => 260`,
  `kissat_update_target_and_best_phases => 95`, and `kissat_assign_unit => 0` (+
  `"kissat_assign_unit"` in
  `keepOutOfLine`).
* **Wave-10 `PR-R55-1` + `PR-R69-3` rebalance**: keep cold `kissat_propagate_watch_overflow => 0`
  out-of-line in `keepOutOfLine` (restoring `WAVE9-KISSAT-2` `coldLoopCall` across all 3
  propagators instead of inlining into `kissat_push_watch`), de-inline over-inlined bloaters and
  cold inits (`f64u_add => 0`, `kissat_sort_u32 => 0`, `kissat_add_ticks => 0`,
  `kissat_rescale_scores_impl => 0`, `kissat_rescale_scores => 0`, `kissat_decision_rate_init => 0`,
  plus keeping `kissat_decision_rate_update`, `kissat_update_smooth`, `kissat_scale_delta`,
  `kissat_scale_delta_probe`, and `kissat_walk_fit_cbval` at `0` so de-inlining `f64u_add` causes
  zero cascade bloat), and inline hot helpers `kissat_mark_added_literal => 70` (`70` post-ext
  leaf nodes), `kissat_bump_score_increment => 25`, `kissat_analyze => 35`, and
  `kissat_sweep_schedule_inner => 125`.
* **Parity guards**: every named override and `keepOutOfLine` symbol exists in
  `Src.Full.kissatFns`, `kissatPgoBudget` agrees with `kissatPgoOverrides`, every out-of-line
  entry has budget `0`, and `kissatInlChunkPolicy.singleSiteMax = 0`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Src.InlPolicy

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Full

/-- Exact `151`-entry per-callee PGO override table for `Src.Full.kissatFns` (`418` live fns),
combining `OPT-9` Arm B (`kissat_forward_scan_literal => 260`,
`kissat_update_target_and_best_phases => 95`, `kissat_assign_unit => 0`),
`W3-X64-INLINE-GPR` spill-bloat exclusions (`f64u_msb64 => 0`, `kissat_assign_at_level => 0`,
`kissat_set_watermark => 0`, `kissat_reset_analyzed => 0`,
`kissat_forward_mark_removed_clause => 0`, `kissat_walk_break_value => 0`), Wave-6 P3 C4 rebalance
(`kissat_analyze_reason => 0`, `kissat_bump_variable => 0`, `kissat_move_to_front => 0`,
`kissat_minimize_mark => 45`), Wave-10 `PR-R55-1` + `PR-R69-3` rebalance
(`kissat_propagate_watch_overflow => 0`, `f64u_add => 0`, `kissat_sort_u32 => 0`,
`kissat_add_ticks => 0`, `kissat_rescale_scores{,_impl} => 0`, `kissat_decision_rate_init => 0`,
`kissat_mark_added_literal => 70`, `kissat_bump_score_increment => 25`, `kissat_analyze => 35`,
`kissat_sweep_schedule_inner => 125`, and `0`-cascade locks on soft-float helpers), and live
M6/M7/Fidelity PGO budgets in topological order. -/
@[expose] def kissatPgoOverrides : List (Sym × Nat) :=
  [ ("f64u_msb64", 0)
  , ("f64u_round_pack", 0)
  , ("f64u_add_slow", 0)
  , ("f64u_add", 0)
  , ("kissat_skip_ws_comments", 45)
  , ("kissat_read_nat", 69)
  , ("kissat_next_lit", 0)
  , ("kissat_isqrt", 38)
  , ("kissat_tick_reluctant", 96)
  , ("kissat_scale_delta_probe", 0)
  , ("kissat_update_smooth", 0)
  , ("kissat_scale_delta", 0)
  , ("kissat_fill_u64", 40)
  , ("kissat_sort_u32", 0)
  , ("kissat_elim_delta_ticks", 42)
  , ("kissat_ext_get64", 24)
  , ("kissat_ext_set64", 24)
  , ("kissat_mark_added_literal", 70)
  , ("kissat_arena_next", 55)
  , ("kissat_allocate_clause", 39)
  , ("kissat_vector_sift", 65)
  , ("kissat_push_watch_slow", 0)
  , ("kissat_push_watch_impl", 200)
  , ("kissat_push_watch", 0)
  , ("kissat_unwatch_large", 0)
  , ("kissat_has_binary", 86)
  , ("kissat_remove_binary_watch", 102)
  , ("kissat_sort_binary_watches", 110)
  , ("kissat_bubble_up", 83)
  , ("kissat_bubble_down", 0)
  , ("kissat_push_heap", 0)
  , ("kissat_pop_heap", 0)
  , ("kissat_assign_at_level", 0)
  , ("kissat_assign", 150)
  , ("kissat_update_target_and_best_phases", 95)
  , ("kissat_backtrack", 64)
  , ("kissat_assign_unit", 0)
  , ("kissat_tiers_init", 0)
  , ("kissat_tiers_ensure_init", 75)
  , ("kissat_add_ticks", 0)
  , ("kissat_sync_tier_limits", 30)
  , ("kissat_update_tier_limits", 58)
  , ("kissat_record_glue_used", 60)
  , ("kissat_delaying", 40)
  , ("kissat_bump_delay", 82)
  , ("kissat_reduce_delay", 48)
  , ("kissat_get_watermark", 21)
  , ("kissat_set_watermark", 0)
  , ("kissat_decision_rate_init", 0)
  , ("kissat_decision_rate_update", 0)
  , ("kissat_decision_rate_allow", 50)
  , ("kissat_rescale_scores_impl", 0)
  , ("kissat_rescale_scores", 0)
  , ("kissat_bump_variable", 0)
  , ("kissat_bump_score_increment", 25)
  , ("kissat_reassign_queue_stamps", 46)
  , ("kissat_move_to_front", 0)
  , ("kissat_bump_queue_sift", 77)
  , ("kissat_deactivate_variable", 53)
  , ("kissat_propagate_watch_overflow", 0)
  , ("kissat_flush_delayed_slow", 0)
  , ("kissat_flush_delayed_watches", 0)
  , ("kissat_propagate_ignore_hot", 0)
  , ("kissat_flush_trail", 52)
  , ("kissat_collect_lit_rank", 30)
  , ("kissat_sparse_sweep_clause", 315)
  , ("kissat_move_redundant_pass2", 74)
  , ("kissat_mark_reason_clauses_impl", 87)
  , ("kissat_mark_reason_clauses", 89)
  , ("kissat_compacting", 26)
  , ("kissat_compact_queue_sift", 56)
  , ("kissat_reducible_less", 26)
  , ("kissat_reducible_sift", 103)
  , ("kissat_analyze_literal", 103)
  , ("kissat_analyze_reason", 0)
  , ("kissat_reset_analyzed", 0)
  , ("kissat_on_the_fly_subsume", 130)
  , ("kissat_minimize_mark", 45)
  , ("kissat_shrink_lower_literal", 0)
  , ("kissat_determine_new_level", 18)
  , ("kissat_analyze", 35)
  , ("kissat_decide_core", 265)
  , ("kissat_decide", 130)
  , ("kissat_restarting", 130)
  , ("kissat_restart", 95)
  , ("kissat_weaken_binary", 97)
  , ("kissat_vivify_unreason", 39)
  , ("kissat_vivify_subsumes_binary", 69)
  , ("kissat_vivify_subsumes_clause", 58)
  , ("kissat_vivify_best_implied", 41)
  , ("kissat_vivify_sort_by_counts", 55)
  , ("kissat_vivify_tier_match", 47)
  , ("kissat_backbone_backtrack", 33)
  , ("kissat_backbone_analyze", 109)
  , ("kissat_tarjan_pop_scc", 118)
  , ("kissat_resume_sparse_nosort", 0)
  , ("kissat_resume_sparse_mode", 29)
  , ("kissat_dense_propagate", 44)
  , ("kissat_dense_flush_units", 40)
  , ("kissat_congruence_find", 52)
  , ("kissat_congruence_mark_trail", 76)
  , ("kissat_congruence_unit_fold", 72)
  , ("kissat_congruence_emit_xor", 41)
  , ("kissat_congruence_match_binary", 200)
  , ("kissat_congruence_match_and", 105)
  , ("kissat_congruence_enqueue_var", 85)
  , ("kissat_congruence_sift_pairs", 95)
  , ("kissat_congruence_u64_sift", 60)
  , ("kissat_congruence_u64_sort", 146)
  , ("kissat_congruence_bsearch_u64", 24)
  , ("kissat_congruence", 0)
  , ("kitten_max_vars", 32)
  , ("kitten_add_ticks", 18)
  , ("kitten_init", 0)
  , ("kitten_watch_clause", 70)
  , ("kitten_assign", 97)
  , ("kitten_move_to_front", 177)
  , ("kitten_backtrack", 137)
  , ("kitten_flip_literal", 0)
  , ("kissat_sweep_refine_signatures", 90)
  , ("kissat_sweep_randomize_phases", 110)
  , ("kissat_sweep_solve", 115)
  , ("kissat_sweep_schedule_inner", 125)
  , ("kissat_forward_scan_literal", 260)
  , ("kissat_forward_mark_removed_clause", 0)
  , ("kissat_match_ternary_clause", 115)
  , ("kissat_def_kitten_max_vars", 25)
  , ("kissat_def_kitten_add_ticks", 30)
  , ("kissat_def_kitten_watch", 90)
  , ("kissat_def_kitten_assign", 115)
  , ("kissat_def_kitten_mtf", 135)
  , ("kissat_def_kitten_backtrack", 120)
  , ("kissat_def_kitten_analyze_clause", 145)
  , ("kissat_bve_collect_occurrences", 90)
  , ("kissat_bve_extend_need", 31)
  , ("kissat_eliminate_variable_score", 68)
  , ("kissat_elim_heap_up", 71)
  , ("kissat_elim_heap_down", 99)
  , ("kissat_factor_steps_cap", 20)
  , ("kissat_factor_clause_lines", 15)
  , ("kissat_factor_heap_up", 55)
  , ("kissat_factor_heap_down", 80)
  , ("kissat_factor_count_literal_degree", 55)
  , ("kissat_factor_match_large", 70)
  , ("kissat_factor_pick_candidate", 74)
  , ("kissat_reorder_sift", 105)
  , ("kissat_walk_fit_cbval", 0)
  , ("kissat_walk_effort", 38)
  , ("kissat_walk_break_value", 0)
  , ("kissat_walk_flip_literal", 0)
  , ("kissat_walk_save_minimum", 108) ]

/-- Per-callee PGO inline budget for `Src.Full.kissatModule` (`15` base threshold for
unlisted symbols; Step-13 `OPT-9` Arm B + Tier A/B budgets for live symbols). -/
@[expose] def kissatPgoBudget (s : Sym) : Nat :=
  (kissatPgoOverrides.find? (fun p => p.1 == s)).elim 15 Prod.snd

/-- Canonical legacy-free `InlinePolicy` for `Src.Full.kissatModule` (`maxCallerSize := 2800`,
`leafMax := 75`, `maxCalleeLoops := some 1`, `maxTotalDup := 1500`, `maxCallerCalls := 24`,
`OPT-9` Arm B `kissat_assign_unit` out of line, and `W3-X64-INLINE-GPR` high-pressure
multi-site/soft-float callees kept out of line). -/
@[expose] def kissatInlPolicy : InlinePolicy :=
  { budget := kissatPgoBudget
    leafMax := 75
    singleSiteMax := 0
    maxCallerSize := 2800
    maxCalleeCalls := 2
    maxCalleeLoops := some 1
    maxTotalDup := 1500
    requireLoopSite := false
    maxCallerCalls := 24
    keepOutOfLine :=
      [ "kissat_assign_unit"
      , "kissat_assign_at_level"
      , "kissat_tiers_init"
      , "kissat_push_watch_slow"
      , "kissat_push_watch"
      , "kissat_push_heap"
      , "kissat_pop_heap"
      , "kissat_bubble_down"
      , "kissat_set_watermark"
      , "kissat_flush_delayed_slow"
      , "kissat_flush_delayed_watches"
      , "kissat_propagate_ignore_hot"
      , "kissat_reset_analyzed"
      , "kitten_init"
      , "kitten_flip_literal"
      , "kissat_forward_mark_removed_clause"
      , "kissat_walk_break_value"
      , "kissat_walk_flip_literal"
      , "kissat_next_lit"
      , "f64u_msb64"
      , "f64u_add_slow"
      , "f64u_round_pack"
      , "kissat_bump_variable"
      , "kissat_move_to_front"
      , "kissat_analyze_reason"
      , "kissat_shrink_lower_literal"
      , "kissat_propagate_watch_overflow"
      , "f64u_add"
      , "kissat_sort_u32"
      , "kissat_add_ticks"
      , "kissat_rescale_scores_impl"
      , "kissat_rescale_scores"
      , "kissat_decision_rate_init"
      , "kissat_decision_rate_update"
      , "kissat_update_smooth"
      , "kissat_scale_delta"
      , "kissat_scale_delta_probe"
      , "kissat_walk_fit_cbval" ] }

/-- Zero-scan chunkable `InlinePolicy` matching `kissatInlPolicy`: sets `singleSiteMax := 0`,
`maxTotalDup := 0`, and `requireLoopSite := false` so `inlSiteCounts` and `inlLoopCounts`
reduce to `[]` in `O(1)` inside `inline_chunk_base!`. -/
@[expose] def kissatInlChunkPolicy : InlinePolicy :=
  { kissatInlPolicy with
    singleSiteMax := 0
    maxTotalDup := 0
    requireLoopSite := false }

private def memSymTR (s : Sym) : List Sym → Bool
  | [] => false
  | x :: xs => if s == x then true else memSymTR s xs

private theorem mem_of_memSymTR {s : Sym} : ∀ {xs : List Sym}, memSymTR s xs = true → s ∈ xs
  | [], h => by cases h
  | x :: xs, h => by
    dsimp only [memSymTR] at h
    split at h
    · rename_i heq
      rw [beq_iff_eq] at heq
      subst heq
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_memSymTR h)

private def allOverridesLiveTR (live : List Sym) : List (Sym × Nat) → Bool
  | [] => true
  | p :: ps => if memSymTR p.1 live then allOverridesLiveTR live ps else false

private theorem allOverridesLive_of_TR (live : List Sym) :
    ∀ {ps : List (Sym × Nat)}, allOverridesLiveTR live ps = true →
      ∀ p ∈ ps, p.1 ∈ live
  | [], _, _, hp => nomatch hp
  | p :: ps, h, q, hq => by
    dsimp only [allOverridesLiveTR] at h
    split at h
    · rename_i hm
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact mem_of_memSymTR hm
      · exact allOverridesLive_of_TR live h q hq'
    · cases h

private def allBudgetsMatchTR : List (Sym × Nat) → Bool
  | [] => true
  | p :: ps => if kissatPgoBudget p.1 == p.2 then allBudgetsMatchTR ps else false

private theorem allBudgetsMatch_of_TR :
    ∀ {ps : List (Sym × Nat)}, allBudgetsMatchTR ps = true →
      ∀ p ∈ ps, kissatPgoBudget p.1 = p.2
  | [], _, _, hp => nomatch hp
  | p :: ps, h, q, hq => by
    dsimp only [allBudgetsMatchTR] at h
    split at h
    · rename_i heq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact beq_iff_eq.mp heq
      · exact allBudgetsMatch_of_TR h q hq'
    · cases h

private def allKoolLiveTR (live : List Sym) : List Sym → Bool
  | [] => true
  | s :: ss =>
    if memSymTR s live then
      if kissatPgoBudget s == 0 then allKoolLiveTR live ss else false
    else false

private theorem allKoolLive_of_TR (live : List Sym) :
    ∀ {ss : List Sym}, allKoolLiveTR live ss = true →
      ∀ s ∈ ss, s ∈ live ∧ kissatPgoBudget s = 0
  | [], _, _, hs => nomatch hs
  | s :: ss, h, t, ht => by
    dsimp only [allKoolLiveTR] at h
    split at h
    · rename_i hm
      split at h
      · rename_i hz
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact ⟨mem_of_memSymTR hm, beq_iff_eq.mp hz⟩
        · exact allKoolLive_of_TR live h t ht'
      · cases h
    · cases h

private theorem kissatPgoOverrides_check_live :
    allOverridesLiveTR (kissatFns.map Fn.name) kissatPgoOverrides = true := by
  t_kernel_rfl

private theorem kissatPgoOverrides_check_nodup :
    stringsNodup (kissatPgoOverrides.map Prod.fst) = true := by
  t_kernel_rfl

private theorem kissatPgoOverrides_check_budget :
    allBudgetsMatchTR kissatPgoOverrides = true := by
  t_kernel_rfl

private theorem kissatInlPolicy_check_kool_live :
    allKoolLiveTR (kissatFns.map Fn.name) kissatInlPolicy.keepOutOfLine = true := by
  t_kernel_rfl

/-- Every named PGO override symbol in `kissatPgoOverrides` exists in `Src.Full.kissatFns`. -/
theorem kissatPgoOverrides_live :
    ∀ s ∈ kissatPgoOverrides.map Prod.fst, s ∈ kissatFns.map Fn.name := by
  intro s hs
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
  exact allOverridesLive_of_TR (kissatFns.map Fn.name) kissatPgoOverrides_check_live p hp

/-- No duplicate override symbol keys in `kissatPgoOverrides`. -/
theorem kissatPgoOverrides_nodup :
    (kissatPgoOverrides.map Prod.fst).Nodup :=
  stringsNodup_nodup kissatPgoOverrides_check_nodup

/-- `kissatPgoBudget` returns the exact table budget on every override entry. -/
theorem kissatPgoBudget_eq_of_mem :
    ∀ p ∈ kissatPgoOverrides, kissatPgoBudget p.1 = p.2 :=
  allBudgetsMatch_of_TR kissatPgoOverrides_check_budget

/-- Any symbol with non-default (`≠ 15`) budget in `kissatPgoBudget` is a live function in
`Src.Full.kissatFns`. -/
theorem kissatPgoBudget_ne_default_live :
    ∀ s : Sym, kissatPgoBudget s ≠ 15 → s ∈ kissatFns.map Fn.name := by
  intro s hne
  unfold kissatPgoBudget at hne
  cases hlk : kissatPgoOverrides.find? (fun p => p.1 == s) with
  | none =>
    rw [hlk] at hne
    exact absurd rfl hne
  | some p =>
    have hpMem : p ∈ kissatPgoOverrides := List.mem_of_find?_eq_some hlk
    have hbeq : (p.1 == s) = true := List.find?_some (p := fun q : Sym × Nat => q.1 == s) hlk
    rw [beq_iff_eq] at hbeq
    subst hbeq
    exact kissatPgoOverrides_live p.1 (List.mem_map_of_mem hpMem)

/-- Every `keepOutOfLine` symbol in `kissatInlPolicy` exists in `Src.Full.kissatFns`. -/
theorem kissatInlPolicy_keepOutOfLine_live :
    ∀ s ∈ kissatInlPolicy.keepOutOfLine, s ∈ kissatFns.map Fn.name := fun s hs =>
  (allKoolLive_of_TR (kissatFns.map Fn.name) kissatInlPolicy_check_kool_live s hs).1

/-- Every `keepOutOfLine` symbol in `kissatInlPolicy` also has base budget `0`. -/
theorem kissatInlPolicy_keepOutOfLine_zero :
    ∀ s ∈ kissatInlPolicy.keepOutOfLine, kissatPgoBudget s = 0 := fun s hs =>
  (allKoolLive_of_TR (kissatFns.map Fn.name) kissatInlPolicy_check_kool_live s hs).2

/-- `kissatInlChunkPolicy` has `singleSiteMax = 0` for `O(1)` site-count elimination. -/
theorem kissatInlChunkPolicy_singleSiteMax :
    kissatInlChunkPolicy.singleSiteMax = 0 :=
  rfl

/-- `kissatInlChunkPolicy` has `maxTotalDup = 0` for `O(1)` site-count elimination. -/
theorem kissatInlChunkPolicy_maxTotalDup :
    kissatInlChunkPolicy.maxTotalDup = 0 :=
  rfl

/-- `kissatInlChunkPolicy` has `requireLoopSite = false` for `O(1)` loop-site elimination. -/
theorem kissatInlChunkPolicy_requireLoopSite :
    kissatInlChunkPolicy.requireLoopSite = false :=
  rfl

/-- `kissatInlChunkPolicy` matches `kissatInlPolicy` on `budget`, `leafMax`, `maxCallerSize`,
`maxCalleeCalls`, `maxCalleeLoops`, `maxCallerCalls`, and `keepOutOfLine`. -/
theorem kissatInlChunkPolicy_parity :
    kissatInlChunkPolicy.budget = kissatInlPolicy.budget ∧
    kissatInlChunkPolicy.leafMax = kissatInlPolicy.leafMax ∧
    kissatInlChunkPolicy.maxCallerSize = kissatInlPolicy.maxCallerSize ∧
    kissatInlChunkPolicy.maxCalleeCalls = kissatInlPolicy.maxCalleeCalls ∧
    kissatInlChunkPolicy.maxCalleeLoops = kissatInlPolicy.maxCalleeLoops ∧
    kissatInlChunkPolicy.maxCallerCalls = kissatInlPolicy.maxCallerCalls ∧
    kissatInlChunkPolicy.keepOutOfLine = kissatInlPolicy.keepOutOfLine :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end LeanQbe.T.Examples.Kissat.Src.InlPolicy
