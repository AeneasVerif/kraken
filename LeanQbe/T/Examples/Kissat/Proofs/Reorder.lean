/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Reorder
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Float64
public import LeanQbe.T.Examples.Kissat.Spec.Heap
public import LeanQbe.T.Examples.Kissat.Spec.Reorder
public import LeanQbe.T.Examples.Kissat.Proofs.Reorder.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Reorder.Deps
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
import LeanQbe.T.Examples.Kissat.Proofs.Reorder.kissat_reorder_sift
import LeanQbe.T.Examples.Kissat.Proofs.Reorder.kissat_reorder_impl
import LeanQbe.T.Examples.Kissat.Proofs.Reorder.kissat_reorder

/-!
# Canonical FrameCalc Certification Hub for `Reorder` (`Proofs.Reorder`)

Collects all `3` per-function FrameCalc WP proofs in `Proofs.Reorder.*` (`framecalc.check true`,
`0` `Proof.*` imports, `0` `FullMem`, `0` `public section`) into
`cert : SegCert deps Src.Reorder.fns Spec.Reorder.specs`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Reorder

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Reorder
open LeanQbe.T.Examples.Kissat.Spec.Reorder

/-- Canonical external dependencies required by `Kissat.Src.Reorder`:
`Float64`, `Arena`, local small-footprint `kissat_rescale_scores`, and `Heap`. -/
@[expose] public def deps : List SpecEntry :=
  Spec.Float64.specs ++ Spec.Arena.specs ++
    [ ⟨"kissat_rescale_scores", [i64], [], rescaleScoresSpec, true⟩
    , ⟨"kissat_move_to_front", [i64, i32], [], Spec.Bump.moveToFrontSpec, true⟩ ] ++
    Spec.Heap.specs

public theorem specs_nodup : (Spec.Reorder.specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : Spec.Reorder.specs.all SpecEntry.noExit = true := rfl

public theorem specs_sigs :
    Spec.Reorder.specs.map SpecEntry.sig = Src.Reorder.fns.map Fn.sig := by
  decide

/-- Canonical `FrameCalc` segment certificate for `Kissat.Src.Reorder.fns`. -/
public theorem cert : SegCert deps Src.Reorder.fns Spec.Reorder.specs := by
  intro Γ hdeps hrows
  have hAdd : Γ.Has "f64u_add" Spec.Float64.f64uAddSpec :=
    SpecTable.has_at hdeps.left.left.left 3 rfl (by xfree)
  have hMul : Γ.Has "f64u_mul" Spec.Float64.f64uMulSpec :=
    SpecTable.has_at hdeps.left.left.left 5 rfl (by xfree)
  have hArenaNext := SpecTable.has_at hdeps.left.left.right 0 rfl (fun _ _ _ _ _ h => h)
  have hRescale : Γ.Has "kissat_rescale_scores" rescaleScoresSpec :=
    SpecTable.has_at hdeps.left.right 0 rfl rescaleScoresSpec_xfree
  have hMtf : Γ.Has "kissat_move_to_front" Spec.Bump.moveToFrontSpec :=
    SpecTable.has_at hdeps.left.right 1 rfl (by xfree)
  have hHeapUp : Γ.Has "kissat_bubble_up" Spec.Heap.bubbleUpSpec :=
    SpecTable.has_at hdeps.right 0 rfl (by xfree)
  have hSift : Γ.Has "kissat_reorder_sift" reorderSiftSpec :=
    SpecTable.has_at hrows 0 rfl (by xfree)
  have hImpl : Γ.Has "kissat_reorder_impl" reorderImplSpec :=
    SpecTable.has_at hrows 1 rfl (by xfree)
  unfold Src.Reorder.fns Spec.Reorder.specs
  exact ⟨SpecEntry.Impl.of (kissat_reorder_sift_wp Γ),
         SpecEntry.Impl.of
           (kissat_reorder_impl_wp hAdd hMul hArenaNext hRescale hHeapUp hSift hMtf),
         SpecEntry.Impl.of (kissat_reorder_wp Γ hImpl),
         ⟨⟩⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Reorder.fns, Spec.Reorder.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Reorder
