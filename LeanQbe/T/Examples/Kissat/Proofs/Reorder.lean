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
public import LeanQbe.T.Examples.Kissat.Proofs.Reorder.kissat_reorder_sift
public import LeanQbe.T.Examples.Kissat.Proofs.Reorder.kissat_reorder_impl
public import LeanQbe.T.Examples.Kissat.Proofs.Reorder.kissat_reorder
public import LeanQbe.T.Logic.CanonicalEnv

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
open LeanQbe.T.Examples.Kissat.Src.Reorder
open LeanQbe.T.Examples.Kissat.Spec.Reorder

/-- Canonical external dependencies required by `Kissat.Src.Reorder`:
`Float64`, `Arena`, local small-footprint `kissat_rescale_scores`, and `Heap`. -/
@[expose] public def deps : List SpecEntry :=
  Spec.Float64.specs ++ Spec.Arena.specs ++
    [ ⟨"kissat_rescale_scores", [i64], [], rescaleScoresSpec, true⟩
    , ⟨"kissat_move_to_front", [i64, i32], [], Spec.Bump.moveToFrontSpec, true⟩ ] ++
    Spec.Heap.specs

public theorem reorderSiftSpec_xfree : reorderSiftSpec.XFree := by xfree
public theorem reorderImplSpec_xfree : reorderImplSpec.XFree := by xfree
public theorem reorderSpec_xfree : reorderSpec.XFree := by xfree

public theorem specs_nodup : (Spec.Reorder.specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : Spec.Reorder.specs.all SpecEntry.noExit = true := rfl

public theorem specs_xfree : ∀ e ∈ Spec.Reorder.specs, e.spec.XFree := by
  intro e he
  simp only [Spec.Reorder.specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> xfree

public theorem specs_sigs :
    Spec.Reorder.specs.map SpecEntry.sig = Src.Reorder.fns.map Fn.sig := by
  decide

public theorem mem_kissat_reorder_sift :
    ⟨"kissat_reorder_sift", [i64, i64, i64], [], reorderSiftSpec, true⟩ ∈
      Spec.Reorder.specs := by
  simp [Spec.Reorder.specs]

public theorem mem_kissat_reorder_impl :
    ⟨"kissat_reorder_impl", [i64], [i64], reorderImplSpec, true⟩ ∈ Spec.Reorder.specs := by
  simp [Spec.Reorder.specs]

public theorem mem_kissat_reorder :
    ⟨"kissat_reorder", [i64, i64], [i64], reorderSpec, true⟩ ∈ Spec.Reorder.specs := by
  simp [Spec.Reorder.specs]

public theorem has_kissat_reorder_sift {Γ : Env} (h : Γ.Sat Spec.Reorder.specs) :
    Γ.Has "kissat_reorder_sift" reorderSiftSpec :=
  Env.Sat.has h mem_kissat_reorder_sift reorderSiftSpec_xfree

public theorem has_kissat_reorder_impl {Γ : Env} (h : Γ.Sat Spec.Reorder.specs) :
    Γ.Has "kissat_reorder_impl" reorderImplSpec :=
  Env.Sat.has h mem_kissat_reorder_impl reorderImplSpec_xfree

public theorem has_kissat_reorder {Γ : Env} (h : Γ.Sat Spec.Reorder.specs) :
    Γ.Has "kissat_reorder" reorderSpec :=
  Env.Sat.has h mem_kissat_reorder reorderSpec_xfree

/-- Canonical `FrameCalc` segment certificate for `Kissat.Src.Reorder.fns`. -/
public theorem cert : SegCert deps Src.Reorder.fns Spec.Reorder.specs := by
  intro Γ hdeps hrows
  have hAdd := Spec.Float64.has_f64u_add hdeps.left.left.left
  have hMul := Spec.Float64.has_f64u_mul hdeps.left.left.left
  have hArenaNext := Spec.Arena.has_kissat_arena_next hdeps.left.left.right
  have hRescale : Γ.Has "kissat_rescale_scores" rescaleScoresSpec :=
    Env.Sat.has hdeps.left.right (List.Mem.head _) rescaleScoresSpec_xfree
  have hMtf : Γ.Has "kissat_move_to_front" Spec.Bump.moveToFrontSpec :=
    Env.Sat.has hdeps.left.right (List.Mem.tail _ (List.Mem.head _)) (by xfree)
  have hHeapUp := Spec.Heap.has_kissat_bubble_up hdeps.right
  have hSift := has_kissat_reorder_sift hrows
  have hImpl := has_kissat_reorder_impl hrows
  unfold Src.Reorder.fns Spec.Reorder.specs
  exact ⟨SpecEntry.Impl.of (kissat_reorder_sift_wp Γ),
         SpecEntry.Impl.of
           (kissat_reorder_impl_wp hAdd hMul hArenaNext hRescale hHeapUp hSift hMtf),
         SpecEntry.Impl.of (kissat_reorder_wp Γ hImpl),
         ⟨⟩⟩

end LeanQbe.T.Examples.Kissat.Proofs.Reorder
