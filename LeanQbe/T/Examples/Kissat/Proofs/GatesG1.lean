/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Examples.Kissat.Spec.GatesG1
public import LeanQbe.T.Examples.Kissat.Proofs.Gates.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_find_equivalence_gate_fallback
public import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_find_and_gate_fallback
public import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_get_ternary_clause
public import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_match_ternary_clause_fallback
public import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_find_ite_gate_side_fallback
public import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_find_if_then_else_gate_fallback
public import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_xor_gate_pattern
public import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_find_xor_gate
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical FrameCalc Certification Hub for `Gates` G1 (`Proofs.GatesG1`)

Collects all `8` Gates-G1 (`M7`) per-function FrameCalc WP proofs in `Proofs.Gates.*`
(`framecalc.check true`, `0` `Proof.*` imports) into
`cert : SegCert [] g1Fns Spec.GatesG1.specs`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.GatesG1

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Proofs.Gates

/-- The `8` Gates-G1 (`M7`) functions (`Src.Gates.fns.take 8`). -/
@[expose] public def g1Fns : List Fn := Src.Gates.fns.take 8

public theorem findEquivGateFallbackSpec_xfree : findEquivGateFallbackSpec.XFree := by xfree
public theorem findAndGateFallbackSpec_xfree : findAndGateFallbackSpec.XFree := by xfree
public theorem getTernaryClauseSpec_xfree : getTernaryClauseSpec.XFree := by xfree
public theorem matchTernaryClauseFallbackSpec_xfree :
    matchTernaryClauseFallbackSpec.XFree := by xfree
public theorem findIteGateSideFallbackSpec_xfree : findIteGateSideFallbackSpec.XFree := by xfree
public theorem findIfThenElseGateFallbackSpec_xfree :
    findIfThenElseGateFallbackSpec.XFree := by xfree
public theorem xorGatePatternSpec_xfree : xorGatePatternSpec.XFree := by xfree
public theorem findXorGateSpec_xfree : findXorGateSpec.XFree := by xfree

public theorem specs_nodup : (Spec.GatesG1.specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : Spec.GatesG1.specs.all SpecEntry.noExit = true := rfl

public theorem specs_xfree : ∀ e ∈ Spec.GatesG1.specs, e.spec.XFree := by
  intro e he
  simp only [Spec.GatesG1.specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> xfree

public theorem specs_sigs :
    Spec.GatesG1.specs.map SpecEntry.sig = g1Fns.map Fn.sig := by
  decide

public theorem mem_kissat_find_equivalence_gate_fallback :
    ⟨"kissat_find_equivalence_gate_fallback", [i64, i32, i32], [.bool],
      findEquivGateFallbackSpec, true⟩ ∈ Spec.GatesG1.specs := by
  simp [Spec.GatesG1.specs]

public theorem mem_kissat_find_and_gate_fallback :
    ⟨"kissat_find_and_gate_fallback", [i64, i32, i32, i32], [.bool],
      findAndGateFallbackSpec, true⟩ ∈ Spec.GatesG1.specs := by
  simp [Spec.GatesG1.specs]

public theorem mem_kissat_get_ternary_clause :
    ⟨"kissat_get_ternary_clause", [i64, i32, i32, i32], [.bool],
      getTernaryClauseSpec, true⟩ ∈ Spec.GatesG1.specs := by
  simp [Spec.GatesG1.specs]

public theorem mem_kissat_match_ternary_clause_fallback :
    ⟨"kissat_match_ternary_clause_fallback", [i64, i32, i32, i32, i32, i32], [i32],
      matchTernaryClauseFallbackSpec, true⟩ ∈ Spec.GatesG1.specs := by
  simp [Spec.GatesG1.specs]

public theorem mem_kissat_find_ite_gate_side_fallback :
    ⟨"kissat_find_ite_gate_side_fallback", [i64, i32, i32, i32, .bool], [.bool],
      findIteGateSideFallbackSpec, true⟩ ∈ Spec.GatesG1.specs := by
  simp [Spec.GatesG1.specs]

public theorem mem_kissat_find_if_then_else_gate_fallback :
    ⟨"kissat_find_if_then_else_gate_fallback", [i64, i32, i32, i32], [.bool],
      findIfThenElseGateFallbackSpec, true⟩ ∈ Spec.GatesG1.specs := by
  simp [Spec.GatesG1.specs]

public theorem mem_kissat_xor_gate_pattern :
    ⟨"kissat_xor_gate_pattern", [i64, i32, i32, i32], [i32],
      xorGatePatternSpec, true⟩ ∈ Spec.GatesG1.specs := by
  simp [Spec.GatesG1.specs]

public theorem mem_kissat_find_xor_gate :
    ⟨"kissat_find_xor_gate", [i64, i32, i32, i32], [.bool],
      findXorGateSpec, true⟩ ∈ Spec.GatesG1.specs := by
  simp [Spec.GatesG1.specs]

public theorem has_kissat_find_equivalence_gate_fallback {Γ : Env}
    (h : Γ.Sat Spec.GatesG1.specs) :
    Γ.Has "kissat_find_equivalence_gate_fallback" findEquivGateFallbackSpec :=
  Env.Sat.has h mem_kissat_find_equivalence_gate_fallback findEquivGateFallbackSpec_xfree

public theorem has_kissat_find_and_gate_fallback {Γ : Env}
    (h : Γ.Sat Spec.GatesG1.specs) :
    Γ.Has "kissat_find_and_gate_fallback" findAndGateFallbackSpec :=
  Env.Sat.has h mem_kissat_find_and_gate_fallback findAndGateFallbackSpec_xfree

public theorem has_kissat_get_ternary_clause {Γ : Env}
    (h : Γ.Sat Spec.GatesG1.specs) :
    Γ.Has "kissat_get_ternary_clause" getTernaryClauseSpec :=
  Env.Sat.has h mem_kissat_get_ternary_clause getTernaryClauseSpec_xfree

public theorem has_kissat_match_ternary_clause_fallback {Γ : Env}
    (h : Γ.Sat Spec.GatesG1.specs) :
    Γ.Has "kissat_match_ternary_clause_fallback" matchTernaryClauseFallbackSpec :=
  Env.Sat.has h mem_kissat_match_ternary_clause_fallback matchTernaryClauseFallbackSpec_xfree

public theorem has_kissat_find_ite_gate_side_fallback {Γ : Env}
    (h : Γ.Sat Spec.GatesG1.specs) :
    Γ.Has "kissat_find_ite_gate_side_fallback" findIteGateSideFallbackSpec :=
  Env.Sat.has h mem_kissat_find_ite_gate_side_fallback findIteGateSideFallbackSpec_xfree

public theorem has_kissat_find_if_then_else_gate_fallback {Γ : Env}
    (h : Γ.Sat Spec.GatesG1.specs) :
    Γ.Has "kissat_find_if_then_else_gate_fallback" findIfThenElseGateFallbackSpec :=
  Env.Sat.has h mem_kissat_find_if_then_else_gate_fallback findIfThenElseGateFallbackSpec_xfree

public theorem has_kissat_xor_gate_pattern {Γ : Env}
    (h : Γ.Sat Spec.GatesG1.specs) :
    Γ.Has "kissat_xor_gate_pattern" xorGatePatternSpec :=
  Env.Sat.has h mem_kissat_xor_gate_pattern xorGatePatternSpec_xfree

public theorem has_kissat_find_xor_gate {Γ : Env}
    (h : Γ.Sat Spec.GatesG1.specs) :
    Γ.Has "kissat_find_xor_gate" findXorGateSpec :=
  Env.Sat.has h mem_kissat_find_xor_gate findXorGateSpec_xfree

/-- Canonical `SegCert` for all `8` functions of `Gates-G1` (`0` externs). -/
public theorem cert : SegCert [] g1Fns Spec.GatesG1.specs := by
  intro Γ _ hSat
  simp only [g1Fns, Gates.fns, Gates.gates_fns, List.take, Spec.GatesG1.specs, TableImpl]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact SpecEntry.Impl.of (kissat_find_equivalence_gate_fallback_wp Γ)
  · exact SpecEntry.Impl.of (kissat_find_and_gate_fallback_wp Γ)
  · exact SpecEntry.Impl.of (kissat_get_ternary_clause_wp Γ)
  · exact SpecEntry.Impl.of (kissat_match_ternary_clause_fallback_wp Γ)
  · exact SpecEntry.Impl.of
      (kissat_find_ite_gate_side_fallback_wp Γ
        (has_kissat_get_ternary_clause hSat) (has_kissat_match_ternary_clause_fallback hSat))
  · exact SpecEntry.Impl.of
      (kissat_find_if_then_else_gate_fallback_wp Γ (has_kissat_find_ite_gate_side_fallback hSat))
  · exact SpecEntry.Impl.of (kissat_xor_gate_pattern_wp Γ)
  · exact SpecEntry.Impl.of
      (kissat_find_xor_gate_wp Γ (has_kissat_xor_gate_pattern hSat))

end LeanQbe.T.Examples.Kissat.Proofs.GatesG1
