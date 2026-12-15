/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Src.Cardinality
public import LeanQbe.T.Examples.Vibesat.Spec.Cardinality
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Vibesat.Proofs.Cardinality.vibesat_card_uf_find
import LeanQbe.T.Examples.Vibesat.Proofs.Cardinality.vibesat_card_refute

/-!
# Canonical Upward-Only Certificate Hub for `Cardinality` (`Vibesat.Proofs.Cardinality`)

Assembles `SegCert deps Vibesat.Src.Cardinality.fns Vibesat.Spec.Cardinality.specs` from the
per-function FrameCalc WP proofs (`vibesat_card_uf_find_wp`, `vibesat_card_refute_wp`,
`set_option framecalc.check true`, `<= std3`, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Proofs.Cardinality

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.Cardinality
open LeanQbe.T.Examples.Vibesat.Src

/-- External host callee table required by `Vibesat.Src.Cardinality` (`Arena` only). -/
@[expose] public def deps : List SpecEntry :=
  Kissat.Spec.Arena.specs

public theorem specs_sigs :
    Spec.Cardinality.specs.map SpecEntry.sig = Cardinality.fns.map Fn.sig := by
  decide

public theorem specs_nodup : (Spec.Cardinality.specs.map SpecEntry.name).Nodup := by
  decide

public theorem specs_noExit : Spec.Cardinality.specs.all SpecEntry.noExit = true := rfl

public theorem specs_xfree : ∀ e ∈ Spec.Cardinality.specs, Spec.XFree e.spec := by
  intro e he
  simp only [Spec.Cardinality.specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · unfold vibesatCardUfFindSpec; xfree
  · unfold vibesatCardRefuteSpec; xfree

/-- Canonical `SegCert` for `Vibesat.Src.Cardinality`. -/
public theorem cert :
    SegCert deps Cardinality.fns Spec.Cardinality.specs := by
  intro Γ hDeps hOwn
  have hNext : Γ.Has "kissat_arena_next" Kissat.Spec.Arena.arenaNextSpec :=
    Env.Sat.has hDeps List.mem_cons_self (fun _ _ _ _ _ h => h)
  have hFind : Γ.Has "vibesat_card_uf_find" vibesatCardUfFindSpec :=
    Env.Sat.has hOwn List.mem_cons_self (by unfold vibesatCardUfFindSpec; xfree)
  simp only [Cardinality.fns, Spec.Cardinality.specs]
  refine ⟨?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, vibesat_card_uf_find_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, vibesat_card_refute_wp Γ hFind hNext⟩

end LeanQbe.T.Examples.Vibesat.Proofs.Cardinality
