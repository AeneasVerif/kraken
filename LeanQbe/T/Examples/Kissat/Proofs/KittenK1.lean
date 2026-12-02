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
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_watch_clause
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_assign
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_move_to_front
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_backtrack
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_propagate
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_analyze_clause
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_flip_literal

/-!
# Canonical Upward-Only Certificate Hub for K1 Kitten (`Proofs.KittenK1`)

Assembles `SegCert [] k1Fns Spec.Kitten.k1Specs` from the `9` per-function FrameCalc WP proofs
under `LeanQbe.T.Examples.Kissat.Proofs.Kitten.*` (`0` `Proof.*` imports, `0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.KittenK1

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Proofs.Kitten

/-- The `9` K1 Kitten C0 functions in `Spec.Kitten.k1Specs` order. -/
@[expose] public def k1Fns : List Fn :=
  [ Src.Kitten.fns[0], Src.Kitten.fns[1], Src.Kitten.fns[3], Src.Kitten.fns[4],
    Src.Kitten.fns[6], Src.Kitten.fns[7], Src.Kitten.fns[8], Src.Kitten.fns[9],
    Src.Kitten.fns[12] ]

public theorem k1Fns_subset : ∀ f ∈ k1Fns, f ∈ Src.Kitten.fns := by
  intro f hf
  simp only [k1Fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

public theorem k1Specs_sigs : k1Specs.map SpecEntry.sig = k1Fns.map Fn.sig := rfl

public theorem cert : SegCert [] k1Fns k1Specs := by
  intro Γ _hDeps hOwn
  have hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec :=
    Env.Sat.has hOwn (e := ⟨"kitten_max_vars", [i64], [i64], kittenMaxVarsSpec, true⟩)
      (by simp [k1Specs]) (by xfree)
  have hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec :=
    Env.Sat.has hOwn (e := ⟨"kitten_add_ticks", [i64, i64], [], kittenAddTicksSpec, true⟩)
      (by simp [k1Specs]) (by xfree)
  simp only [k1Fns, k1Specs, Src.Kitten.fns]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kitten_max_vars_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kitten_add_ticks_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kitten_watch_clause_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kitten_assign_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kitten_move_to_front_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kitten_backtrack_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kitten_propagate_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kitten_analyze_clause_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kitten_flip_literal_wp Γ hMaxV hAddTicks⟩

end LeanQbe.T.Examples.Kissat.Proofs.KittenK1
