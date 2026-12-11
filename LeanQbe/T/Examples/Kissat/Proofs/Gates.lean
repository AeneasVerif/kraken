/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Examples.Kissat.Spec.Gates
public import LeanQbe.T.Examples.Kissat.Proofs.Gates.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Gates.BasicM8
public import LeanQbe.T.Examples.Kissat.Proofs.Gates.Deps
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_find_equivalence_gate_dir
import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_eliminate_variable_score
import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_elim_heap_up
import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_elim_heap_down
import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_elim_heap_push
import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_bve_elim_clause
import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_find_and_gate
import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_bve_get_ternary_clause
import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_match_ternary_clause
import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_find_ite_gate_side

/-!
# Canonical FrameCalc Certification Hub for `Gates` (`Proofs.Gates`)

Collects all `10` per-function FrameCalc WP proofs in
`Proofs.Gates.*` (`set_option framecalc.check true`, `0` `Proof.*` imports, `0` `public section`)
into `cert : SegCert deps Src.Gates.fns Spec.Gates.specs`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Spec.Gates

public theorem specs_sigs :
    Spec.Gates.specs.map SpecEntry.sig = Src.Gates.fns.map Fn.sig := by
  decide

public theorem specs_nodup : (Spec.Gates.specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : Spec.Gates.specs.all SpecEntry.noExit = true := rfl

/-- Canonical `SegCert` for all `10` functions of `Src.Gates.fns` against `deps`. -/
public theorem cert : SegCert deps Src.Gates.fns Spec.Gates.specs := by
  intro Γ hExt hSat
  have hScore : Γ.Has "kissat_eliminate_variable_score" eliminateVariableScoreSpec :=
    SpecTable.has_at hSat 1 rfl eliminateVariableScoreSpec_xfree
  have hUp : Γ.Has "kissat_elim_heap_up" elimHeapUpSpec :=
    SpecTable.has_at hSat 2 rfl elimHeapUpSpec_xfree
  have hDown : Γ.Has "kissat_elim_heap_down" elimHeapDownSpec :=
    SpecTable.has_at hSat 3 rfl elimHeapDownSpec_xfree
  have hPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec :=
    SpecTable.has_at hSat 4 rfl elimHeapPushSpec_xfree
  have hElimCl : Γ.Has "kissat_bve_elim_clause" bveElimClauseSpec :=
    SpecTable.has_at hSat 5 rfl bveElimClauseSpec_xfree
  have hGetTern : Γ.Has "kissat_bve_get_ternary_clause" bveGetTernaryClauseSpec :=
    SpecTable.has_at hSat 7 rfl bveGetTernaryClauseSpec_xfree
  have hMatchTern : Γ.Has "kissat_match_ternary_clause" matchTernaryClauseSpec :=
    SpecTable.has_at hSat 8 rfl matchTernaryClauseSpec_xfree
  simp only [Gates.fns, Gates.gates_fns, Spec.Gates.specs, TableImpl]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact SpecEntry.Impl.of (kissat_find_equivalence_gate_dir_wp Γ)
  · exact SpecEntry.Impl.of
      (kissat_eliminate_variable_score_wp Γ
        (has_kissat_count_watches hExt) (has_f64u_from_u64 hExt) (has_f64s_add hExt))
  · exact SpecEntry.Impl.of (kissat_elim_heap_up_wp Γ)
  · exact SpecEntry.Impl.of (kissat_elim_heap_down_wp Γ)
  · exact SpecEntry.Impl.of (kissat_elim_heap_push_wp Γ hScore hUp hDown)
  · exact SpecEntry.Impl.of (kissat_bve_elim_clause_wp Γ (has_kissat_dec_clause_count hExt) hPush)
  · exact SpecEntry.Impl.of (kissat_find_and_gate_wp Γ hElimCl)
  · exact SpecEntry.Impl.of (kissat_bve_get_ternary_clause_wp Γ hElimCl)
  · exact SpecEntry.Impl.of (kissat_match_ternary_clause_wp Γ hElimCl)
  · exact SpecEntry.Impl.of (kissat_find_ite_gate_side_wp Γ hGetTern hMatchTern)

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Gates.fns, Spec.Gates.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Gates
