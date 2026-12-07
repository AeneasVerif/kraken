/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten.Internal
public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_max_vars
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_add_ticks
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_init
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_watch_clause
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_assign
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_add_clause
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_move_to_front
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_backtrack
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_propagate
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_analyze_clause
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_analyze
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_record_inconsistent_cid
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_compute_failing_cid
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_save_core_to_top
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_solve
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_flip_literal
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_shrink_to_clausal_core
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_shuffle_clauses

/-!
# Canonical Upward-Only Certificate Hub for All `16` Kitten Functions (`Proofs.Kitten`)

Assembles `SegCert [] Src.Kitten.fns Spec.Kitten.allSpecs` from all `16` per-function FrameCalc WP
proofs under `LeanQbe.T.Examples.Kissat.Proofs.Kitten.*` (`0` `Proof.*` imports,
`0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

public theorem allSpecs_sigs :
    allSpecs.map SpecEntry.sig = Src.Kitten.fns.map Fn.sig := rfl

public theorem allSpecs_nodup :
    (allSpecs.map SpecEntry.name).Nodup := by
  decide

public theorem allSpecs_noExit :
    allSpecs.all SpecEntry.noExit = true := rfl

public theorem cert : SegCert [] Src.Kitten.fns allSpecs := by
  intro Γ _hDeps hOwn
  have hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec :=
    Env.Sat.has hOwn (e := ⟨"kitten_max_vars", [i64], [i64], kittenMaxVarsSpec, true⟩)
      (by simp [allSpecs]) (by xfree)
  have hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec :=
    Env.Sat.has hOwn (e := ⟨"kitten_add_ticks", [i64, i64], [], kittenAddTicksSpec, true⟩)
      (by simp [allSpecs]) (by xfree)
  have hWatch : Γ.Has "kitten_watch_clause" kittenWatchClauseSpec :=
    Env.Sat.has hOwn (e := ⟨"kitten_watch_clause", [i64, i32, i32, i32], [],
      kittenWatchClauseSpec, true⟩) (by simp [allSpecs]) (by xfree)
  have hAssign : Γ.Has "kitten_assign" kittenAssignSpec :=
    Env.Sat.has hOwn (e := ⟨"kitten_assign", [i64, i32, i32], [], kittenAssignSpec, true⟩)
      (by simp [allSpecs]) (by xfree)
  have hMtf : Γ.Has "kitten_move_to_front" kittenMoveToFrontSpec :=
    Env.Sat.has hOwn (e := ⟨"kitten_move_to_front", [i64, i32], [], kittenMoveToFrontSpec, true⟩)
      (by simp [allSpecs]) (by xfree)
  have hBt : Γ.Has "kitten_backtrack" kittenBacktrackSpec :=
    Env.Sat.has hOwn (e := ⟨"kitten_backtrack", [i64, i32], [], kittenBacktrackSpec, true⟩)
      (by simp [allSpecs]) (by xfree)
  have hProp : Γ.Has "kitten_propagate" kittenPropagateSpec :=
    Env.Sat.has hOwn (e := ⟨"kitten_propagate", [i64], [i32], kittenPropagateSpec, true⟩)
      (by simp [allSpecs]) (by xfree)
  have hAnaCl : Γ.Has "kitten_analyze_clause" kittenAnalyzeClauseSpec :=
    Env.Sat.has hOwn (e := ⟨"kitten_analyze_clause", [i64, i32, i32], [],
      kittenAnalyzeClauseSpec, true⟩) (by simp [allSpecs]) (by xfree)
  have hAna : Γ.Has "kitten_analyze" kittenAnalyzeSpec :=
    Env.Sat.has hOwn (e := ⟨"kitten_analyze", [i64, i32], [.bool], kittenAnalyzeSpec, true⟩)
      (by simp [allSpecs]) (by xfree)
  have hRecIncons : Γ.Has "kitten_record_inconsistent_cid" kittenRecordInconsistentCidSpec :=
    Env.Sat.has hOwn (e := ⟨"kitten_record_inconsistent_cid", [i64, i32], [i32],
      kittenRecordInconsistentCidSpec, true⟩) (by simp [allSpecs]) (by xfree)
  have hCompFail : Γ.Has "kitten_compute_failing_cid" kittenComputeFailingCidSpec :=
    Env.Sat.has hOwn (e := ⟨"kitten_compute_failing_cid", [i64, i32], [i32],
      kittenComputeFailingCidSpec, true⟩) (by simp [allSpecs]) (by xfree)
  simp only [Src.Kitten.fns, allSpecs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kitten_max_vars_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kitten_add_ticks_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kitten_init_full_wp_spec Γ hMaxV⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kitten_watch_clause_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kitten_assign_wp Γ hAddTicks⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kitten_add_clause_full_wp_spec Γ hMaxV hAddTicks hWatch⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kitten_move_to_front_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kitten_backtrack_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kitten_propagate_wp Γ hAssign hAddTicks⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kitten_analyze_clause_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kitten_analyze_wp Γ hAnaCl hAddTicks hBt hMtf hWatch hAssign⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kitten_record_inconsistent_cid_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kitten_compute_failing_cid_wp Γ hAddTicks⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kitten_save_core_to_top_wp Γ hMaxV⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kitten_solve_full_wp_spec Γ hMaxV hRecIncons hAssign hProp hAna hCompFail⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kitten_flip_literal_full_wp Γ hMaxV hAddTicks⟩

public theorem k3Specs_sigs :
    k3Specs.map SpecEntry.sig = Src.Kitten.k3_fns.map Fn.sig := rfl

public theorem k3Specs_nodup :
    (k3Specs.map SpecEntry.name).Nodup := by
  decide

public theorem k3Specs_noExit :
    k3Specs.all SpecEntry.noExit = true := rfl

public theorem k3Cert : SegCert allSpecs Src.Kitten.k3_fns k3Specs := by
  intro Γ hDeps _hOwn
  have hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec :=
    Env.Sat.has hDeps (e := ⟨"kitten_max_vars", [i64], [i64], kittenMaxVarsSpec, true⟩)
      (by simp [allSpecs]) (by xfree)
  have hWatch : Γ.Has "kitten_watch_clause" kittenWatchClauseSpec :=
    Env.Sat.has hDeps (e := ⟨"kitten_watch_clause", [i64, i32, i32, i32], [],
      kittenWatchClauseSpec, true⟩) (by simp [allSpecs]) (by xfree)
  simp only [Src.Kitten.k3_fns, k3Specs]
  refine ⟨?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kitten_shrink_to_clausal_core_wp Γ hMaxV hWatch⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kitten_shuffle_clauses_wp Γ hMaxV⟩

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
