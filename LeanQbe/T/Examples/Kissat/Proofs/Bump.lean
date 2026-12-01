/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Bump
public import LeanQbe.T.Examples.Kissat.Spec.Float64
public import LeanQbe.T.Examples.Kissat.Spec.Heap
public import LeanQbe.T.Examples.Kissat.Spec.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Bump
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Bump.kissat_rescale_scores_impl
import LeanQbe.T.Examples.Kissat.Proofs.Bump.kissat_rescale_scores
import LeanQbe.T.Examples.Kissat.Proofs.Bump.kissat_bump_variable
import LeanQbe.T.Examples.Kissat.Proofs.Bump.kissat_bump_score_increment
import LeanQbe.T.Examples.Kissat.Proofs.Bump.kissat_reassign_queue_stamps
import LeanQbe.T.Examples.Kissat.Proofs.Bump.kissat_move_to_front
import LeanQbe.T.Examples.Kissat.Proofs.Bump.kissat_bump_queue_sift
import LeanQbe.T.Examples.Kissat.Proofs.Bump.kissat_sort_bump_queue
import LeanQbe.T.Examples.Kissat.Proofs.Bump.kissat_bump_analyzed

/-!
# Canonical Upward-Only Certificate Hub for `Bump` (`Proofs.Bump`)

Assembles `SegCert deps Src.Bump.fns Spec.Bump.specs` from the `9` per-function FrameCalc WP
proofs under `LeanQbe.T.Examples.Kissat.Proofs.Bump.*` (`set_option framecalc.check true`,
`0` `Proof.*` imports, `0` `FullMem`, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Bump

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Bump
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Bump

/-- Small-footprint upstream specification table covering all external callees of `Src.Bump`. -/
@[expose] public def deps : List SpecEntry :=
  Spec.Float64.specs ++ Spec.Heap.specs ++ Spec.Tiers.specs

public theorem specs_sigs :
    Spec.Bump.specs.map SpecEntry.sig = Src.Bump.fns.map Fn.sig := by
  decide

public theorem specs_nodup :
    (Spec.Bump.specs.map SpecEntry.name).Nodup := by
  decide

public theorem specs_noExit :
    Spec.Bump.specs.all SpecEntry.noExit = true := rfl

public theorem cert : SegCert deps Src.Bump.fns Spec.Bump.specs := by
  intro Γ hDeps hRows
  have hAdd : Γ.Has "f64u_add" f64uAddSpec :=
    hDeps.has (e := ⟨"f64u_add", [i64, i64], [i64], f64uAddSpec, true⟩)
      (by simp [deps, Spec.Float64.specs]) (by xfree)
  have hMul : Γ.Has "f64u_mul" f64uMulSpec :=
    hDeps.has (e := ⟨"f64u_mul", [i64, i64], [i64], f64uMulSpec, true⟩)
      (by simp [deps, Spec.Float64.specs]) (by xfree)
  have hDiv : Γ.Has "f64u_div" f64uDivSpec :=
    hDeps.has (e := ⟨"f64u_div", [i64, i64], [i64], f64uDivSpec, true⟩)
      (by simp [deps, Spec.Float64.specs]) (by xfree)
  have hHeapUp : Γ.Has "kissat_bubble_up" bubbleUpSpec :=
    hDeps.has (e := ⟨"kissat_bubble_up", [i64, i32], [], bubbleUpSpec, true⟩)
      (by simp [deps, Spec.Heap.specs]) (by xfree)
  have hDel : Γ.Has "kissat_delaying" delayingSpec :=
    hDeps.has (e := ⟨"kissat_delaying", [i64, i64], [.bool], delayingSpec, true⟩)
      (by simp [deps, Spec.Tiers.specs]) (by xfree)
  have hDr : Γ.Has "kissat_decision_rate_allow" decisionRateAllowSpec :=
    hDeps.has (e := ⟨"kissat_decision_rate_allow", [i64], [.bool], decisionRateAllowSpec, true⟩)
      (by simp [deps, Spec.Tiers.specs]) (by xfree)
  have hBumpD : Γ.Has "kissat_bump_delay" bumpDelaySpec :=
    hDeps.has (e := ⟨"kissat_bump_delay", [i64, i64], [], bumpDelaySpec, true⟩)
      (by simp [deps, Spec.Tiers.specs]) (by xfree)
  have hRedD : Γ.Has "kissat_reduce_delay" reduceDelaySpec :=
    hDeps.has (e := ⟨"kissat_reduce_delay", [i64, i64], [], reduceDelaySpec, true⟩)
      (by simp [deps, Spec.Tiers.specs]) (by xfree)
  have hImpl : Γ.Has "kissat_rescale_scores_impl" rescaleScoresImplSpec :=
    hRows.has (e := ⟨"kissat_rescale_scores_impl", [i64], [], rescaleScoresImplSpec, true⟩)
      (by simp [Spec.Bump.specs]) (by xfree)
  have hRescale : Γ.Has "kissat_rescale_scores" rescaleScoresSpec :=
    hRows.has (e := ⟨"kissat_rescale_scores", [i64], [], rescaleScoresSpec, true⟩)
      (by simp [Spec.Bump.specs]) (by xfree)
  have hBumpVar : Γ.Has "kissat_bump_variable" bumpVariableSpec :=
    hRows.has (e := ⟨"kissat_bump_variable", [i64, i32], [], bumpVariableSpec, true⟩)
      (by simp [Spec.Bump.specs]) (by xfree)
  have hDecay : Γ.Has "kissat_bump_score_increment" bumpScoreIncrementSpec :=
    hRows.has (e := ⟨"kissat_bump_score_increment", [i64], [], bumpScoreIncrementSpec, true⟩)
      (by simp [Spec.Bump.specs]) (by xfree)
  have hRen : Γ.Has "kissat_reassign_queue_stamps" reassignQueueStampsSpec :=
    hRows.has (e := ⟨"kissat_reassign_queue_stamps", [i64], [], reassignQueueStampsSpec, true⟩)
      (by simp [Spec.Bump.specs]) (by xfree)
  have hMtf : Γ.Has "kissat_move_to_front" moveToFrontSpec :=
    hRows.has (e := ⟨"kissat_move_to_front", [i64, i32], [], moveToFrontSpec, true⟩)
      (by simp [Spec.Bump.specs]) (by xfree)
  have hSift : Γ.Has "kissat_bump_queue_sift" bumpQueueSiftSpec :=
    hRows.has
      (e := ⟨"kissat_bump_queue_sift", [i64, i64, i64, i64, i64], [], bumpQueueSiftSpec, true⟩)
      (by simp [Spec.Bump.specs]) (by xfree)
  have hSort : Γ.Has "kissat_sort_bump_queue" sortBumpQueueSpec :=
    hRows.has (e := ⟨"kissat_sort_bump_queue", [i64, i64], [], sortBumpQueueSpec, true⟩)
      (by simp [Spec.Bump.specs]) (by xfree)
  refine ⟨SpecEntry.Impl.of (kissat_rescale_scores_impl_wp Γ hMul hDiv), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_rescale_scores_wp Γ hImpl), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_bump_variable_wp Γ hAdd hHeapUp hRescale), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_bump_score_increment_wp Γ hMul hRescale), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_reassign_queue_stamps_wp Γ), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_move_to_front_wp Γ hRen), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_bump_queue_sift_wp Γ), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_sort_bump_queue_wp Γ hSift), ?_⟩
  refine ⟨SpecEntry.Impl.of
    (kissat_bump_analyzed_wp Γ hDel hDr hBumpD hRedD hSort hMtf hBumpVar hDecay), trivial⟩

end LeanQbe.T.Examples.Kissat.Proofs.Bump
