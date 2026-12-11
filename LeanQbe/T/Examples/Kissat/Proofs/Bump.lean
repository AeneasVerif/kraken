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
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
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
open LeanQbe.T.Examples.Kissat.Proofs.Lib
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
  have hF64 : Γ.Sat Spec.Float64.specs := hDeps.left.left
  have hHeap : Γ.Sat Spec.Heap.specs := hDeps.left.right
  have hTiers : Γ.Sat Spec.Tiers.specs := hDeps.right
  have hAdd : Γ.Has "f64u_add" f64uAddSpec :=
    SpecTable.has_at hF64 3 rfl (by xfree)
  have hMul : Γ.Has "f64u_mul" f64uMulSpec :=
    SpecTable.has_at hF64 5 rfl (by xfree)
  have hDiv : Γ.Has "f64u_div" f64uDivSpec :=
    SpecTable.has_at hF64 6 rfl (by xfree)
  have hHeapUp : Γ.Has "kissat_bubble_up" bubbleUpSpec :=
    SpecTable.has_at hHeap 0 rfl (by xfree)
  have hDel : Γ.Has "kissat_delaying" delayingSpec :=
    SpecTable.has_at hTiers 10 rfl (by xfree)
  have hDr : Γ.Has "kissat_decision_rate_allow" decisionRateAllowSpec :=
    SpecTable.has_at hTiers 17 rfl (by xfree)
  have hBumpD : Γ.Has "kissat_bump_delay" bumpDelaySpec :=
    SpecTable.has_at hTiers 11 rfl (by xfree)
  have hRedD : Γ.Has "kissat_reduce_delay" reduceDelaySpec :=
    SpecTable.has_at hTiers 12 rfl (by xfree)
  have hImpl : Γ.Has "kissat_rescale_scores_impl" rescaleScoresImplSpec :=
    SpecTable.has_at hRows 0 rfl (by xfree)
  have hRescale : Γ.Has "kissat_rescale_scores" rescaleScoresSpec :=
    SpecTable.has_at hRows 1 rfl (by xfree)
  have hBumpVar : Γ.Has "kissat_bump_variable" bumpVariableSpec :=
    SpecTable.has_at hRows 2 rfl (by xfree)
  have hDecay : Γ.Has "kissat_bump_score_increment" bumpScoreIncrementSpec :=
    SpecTable.has_at hRows 3 rfl (by xfree)
  have hRen : Γ.Has "kissat_reassign_queue_stamps" reassignQueueStampsSpec :=
    SpecTable.has_at hRows 4 rfl (by xfree)
  have hMtf : Γ.Has "kissat_move_to_front" moveToFrontSpec :=
    SpecTable.has_at hRows 5 rfl (by xfree)
  have hSift : Γ.Has "kissat_bump_queue_sift" bumpQueueSiftSpec :=
    SpecTable.has_at hRows 6 rfl (by xfree)
  have hSort : Γ.Has "kissat_sort_bump_queue" sortBumpQueueSpec :=
    SpecTable.has_at hRows 7 rfl (by xfree)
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

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Bump.fns, Spec.Bump.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Bump
