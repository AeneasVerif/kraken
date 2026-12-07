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
public import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_find_equivalence_gate_dir
public import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_eliminate_variable_score
public import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_elim_heap_up
public import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_elim_heap_down
public import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_elim_heap_push
public import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_bve_elim_clause
public import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_find_and_gate
public import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_bve_get_ternary_clause
public import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_match_ternary_clause
public import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_find_ite_gate_side
public import LeanQbe.T.Logic.CanonicalEnv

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
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Spec.Gates

public theorem specs_sigs :
    Spec.Gates.specs.map SpecEntry.sig = Src.Gates.fns.map Fn.sig := by
  decide

public theorem specs_nodup : (Spec.Gates.specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : Spec.Gates.specs.all SpecEntry.noExit = true := rfl

public theorem specs_xfree : ∀ e ∈ Spec.Gates.specs, e.spec.XFree := by
  intro e he
  simp only [Spec.Gates.specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    xfree

public theorem mem_kissat_find_equivalence_gate_dir :
    ⟨"kissat_find_equivalence_gate_dir", [i64, i32, i32, .bool], [.bool],
      findEquivalenceGateDirSpec, true⟩ ∈ Spec.Gates.specs := by
  simp [Spec.Gates.specs]

public theorem mem_kissat_eliminate_variable_score :
    ⟨"kissat_eliminate_variable_score", [i64, i32], [i64],
      eliminateVariableScoreSpec, true⟩ ∈ Spec.Gates.specs := by
  simp [Spec.Gates.specs]

public theorem mem_kissat_elim_heap_up :
    ⟨"kissat_elim_heap_up", [i64, i64, i32], [],
      elimHeapUpSpec, true⟩ ∈ Spec.Gates.specs := by
  simp [Spec.Gates.specs]

public theorem mem_kissat_elim_heap_down :
    ⟨"kissat_elim_heap_down", [i64, i64, i32], [],
      elimHeapDownSpec, true⟩ ∈ Spec.Gates.specs := by
  simp [Spec.Gates.specs]

public theorem mem_kissat_elim_heap_push :
    ⟨"kissat_elim_heap_push", [i64, i64, i32], [i64],
      elimHeapPushSpec, true⟩ ∈ Spec.Gates.specs := by
  simp [Spec.Gates.specs]

public theorem mem_kissat_bve_elim_clause :
    ⟨"kissat_bve_elim_clause", [i64, i32, i32], [],
      bveElimClauseSpec, true⟩ ∈ Spec.Gates.specs := by
  simp [Spec.Gates.specs]

public theorem mem_kissat_find_and_gate :
    ⟨"kissat_find_and_gate", [i64, i32, i32, i32], [.bool],
      findAndGateSpec, true⟩ ∈ Spec.Gates.specs := by
  simp [Spec.Gates.specs]

public theorem mem_kissat_bve_get_ternary_clause :
    ⟨"kissat_bve_get_ternary_clause", [i64, i32, i32, i32], [.bool],
      bveGetTernaryClauseSpec, true⟩ ∈ Spec.Gates.specs := by
  simp [Spec.Gates.specs]

public theorem mem_kissat_match_ternary_clause :
    ⟨"kissat_match_ternary_clause", [i64, i32, i32, i32, i32, i32], [i32],
      matchTernaryClauseSpec, true⟩ ∈ Spec.Gates.specs := by
  simp [Spec.Gates.specs]

public theorem mem_kissat_find_ite_gate_side :
    ⟨"kissat_find_ite_gate_side", [i64, i32, i32, i32, .bool], [.bool],
      findIteGateSideSpec, true⟩ ∈ Spec.Gates.specs := by
  simp [Spec.Gates.specs]

public theorem has_kissat_find_equivalence_gate_dir {Γ : Env}
    (h : Γ.Sat Spec.Gates.specs) :
    Γ.Has "kissat_find_equivalence_gate_dir" findEquivalenceGateDirSpec :=
  Env.Sat.has h mem_kissat_find_equivalence_gate_dir findEquivalenceGateDirSpec_xfree

public theorem has_kissat_eliminate_variable_score {Γ : Env}
    (h : Γ.Sat Spec.Gates.specs) :
    Γ.Has "kissat_eliminate_variable_score" eliminateVariableScoreSpec :=
  Env.Sat.has h mem_kissat_eliminate_variable_score eliminateVariableScoreSpec_xfree

public theorem has_kissat_elim_heap_up {Γ : Env}
    (h : Γ.Sat Spec.Gates.specs) :
    Γ.Has "kissat_elim_heap_up" elimHeapUpSpec :=
  Env.Sat.has h mem_kissat_elim_heap_up elimHeapUpSpec_xfree

public theorem has_kissat_elim_heap_down {Γ : Env}
    (h : Γ.Sat Spec.Gates.specs) :
    Γ.Has "kissat_elim_heap_down" elimHeapDownSpec :=
  Env.Sat.has h mem_kissat_elim_heap_down elimHeapDownSpec_xfree

public theorem has_kissat_elim_heap_push {Γ : Env}
    (h : Γ.Sat Spec.Gates.specs) :
    Γ.Has "kissat_elim_heap_push" elimHeapPushSpec :=
  Env.Sat.has h mem_kissat_elim_heap_push elimHeapPushSpec_xfree

public theorem has_kissat_bve_elim_clause {Γ : Env}
    (h : Γ.Sat Spec.Gates.specs) :
    Γ.Has "kissat_bve_elim_clause" bveElimClauseSpec :=
  Env.Sat.has h mem_kissat_bve_elim_clause bveElimClauseSpec_xfree

public theorem has_kissat_find_and_gate {Γ : Env}
    (h : Γ.Sat Spec.Gates.specs) :
    Γ.Has "kissat_find_and_gate" findAndGateSpec :=
  Env.Sat.has h mem_kissat_find_and_gate findAndGateSpec_xfree

public theorem has_kissat_bve_get_ternary_clause {Γ : Env}
    (h : Γ.Sat Spec.Gates.specs) :
    Γ.Has "kissat_bve_get_ternary_clause" bveGetTernaryClauseSpec :=
  Env.Sat.has h mem_kissat_bve_get_ternary_clause bveGetTernaryClauseSpec_xfree

public theorem has_kissat_match_ternary_clause {Γ : Env}
    (h : Γ.Sat Spec.Gates.specs) :
    Γ.Has "kissat_match_ternary_clause" matchTernaryClauseSpec :=
  Env.Sat.has h mem_kissat_match_ternary_clause matchTernaryClauseSpec_xfree

public theorem has_kissat_find_ite_gate_side {Γ : Env}
    (h : Γ.Sat Spec.Gates.specs) :
    Γ.Has "kissat_find_ite_gate_side" findIteGateSideSpec :=
  Env.Sat.has h mem_kissat_find_ite_gate_side findIteGateSideSpec_xfree

/-- Canonical `SegCert` for all `10` functions of `Src.Gates.fns` against `deps`. -/
public theorem cert : SegCert deps Src.Gates.fns Spec.Gates.specs := by
  intro Γ hExt hSat
  simp only [Gates.fns, Gates.gates_fns, Spec.Gates.specs, TableImpl]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact SpecEntry.Impl.of (kissat_find_equivalence_gate_dir_wp Γ)
  · exact SpecEntry.Impl.of
      (kissat_eliminate_variable_score_wp Γ
        (has_kissat_count_watches hExt) (has_f64u_from_u64 hExt) (has_f64s_add hExt))
  · exact SpecEntry.Impl.of (kissat_elim_heap_up_wp Γ)
  · exact SpecEntry.Impl.of (kissat_elim_heap_down_wp Γ)
  · exact SpecEntry.Impl.of
      (kissat_elim_heap_push_wp Γ
        (has_kissat_eliminate_variable_score hSat)
        (has_kissat_elim_heap_up hSat) (has_kissat_elim_heap_down hSat))
  · exact SpecEntry.Impl.of
      (kissat_bve_elim_clause_wp Γ
        (has_kissat_dec_clause_count hExt) (has_kissat_elim_heap_push hSat))
  · exact SpecEntry.Impl.of
      (kissat_find_and_gate_wp Γ (has_kissat_bve_elim_clause hSat))
  · exact SpecEntry.Impl.of
      (kissat_bve_get_ternary_clause_wp Γ (has_kissat_bve_elim_clause hSat))
  · exact SpecEntry.Impl.of
      (kissat_match_ternary_clause_wp Γ (has_kissat_bve_elim_clause hSat))
  · exact SpecEntry.Impl.of
      (kissat_find_ite_gate_side_wp Γ
        (has_kissat_bve_get_ternary_clause hSat) (has_kissat_match_ternary_clause hSat))

end LeanQbe.T.Examples.Kissat.Proofs.Gates
