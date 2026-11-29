/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Definition
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Definition
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Definition.KissatDefKittenAnalyzeFallback
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Definition.KissatDefKittenSolveFallback
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Definition.KissatDefKittenCoreFallback
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Definition.KissatDefCertifyUnit
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Definition.KissatFindDefinitionFallback
import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
import LeanQbe.T.Examples.Bitblast.Build.CertElab

/-!
# Hint-Equality Shard `S11` for `Bitblast.Build.Amd64.KLinked`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Amd64.KHints.S11

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Bitblast.Build.CertHelpers
open LeanQbe.T.Examples.Bitblast.Build.CertElab
open LeanQbe.T.Examples

private theorem h_s11_0 :
    [Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_watch_fallback,
      Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_assign_fallback,
      Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_mtf_fallback,
      Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_backtrack_fallback,
      Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_propagate_fallback,
      Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_analyze_clause_fallback] =
      chunksHints
        (Kissat.Build.Amd64.Definition.cert.part0.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Definition

private theorem h_s11_1 :
    [Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_analyze_fallback] =
      chunksHints
        (Kissat.Build.Amd64.Definition.KissatDefKittenAnalyzeFallback.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Definition

private theorem h_s11_2 :
    [Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_solve_fallback] =
      chunksHints
        (Kissat.Build.Amd64.Definition.KissatDefKittenSolveFallback.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Definition

private theorem h_s11_3 :
    [Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_core_fallback] =
      chunksHints
        (Kissat.Build.Amd64.Definition.KissatDefKittenCoreFallback.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Definition

private theorem h_s11_4 :
    [Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_certify_unit] =
      chunksHints
        (Kissat.Build.Amd64.Definition.KissatDefCertifyUnit.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Definition

private theorem h_s11_5 :
    [Kissat.Build.Oracle.Amd64.Definition.hint_kissat_find_definition_fallback] =
      chunksHints
        (Kissat.Build.Amd64.Definition.KissatFindDefinitionFallback.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Definition

@[expose] def lhs : List x64Isa.Hints :=
  [Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_watch_fallback,
    Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_assign_fallback,
    Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_mtf_fallback,
    Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_backtrack_fallback,
    Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_propagate_fallback,
    Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_analyze_clause_fallback,
    Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_analyze_fallback,
    Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_solve_fallback,
    Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_core_fallback,
    Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_certify_unit,
    Kissat.Build.Oracle.Amd64.Definition.hint_kissat_find_definition_fallback]

theorem s11_eq :
    lhs =
      chunksHints (SegChunks.allChunks [Kissat.Build.Amd64.Definition.cert.part0,
        Kissat.Build.Amd64.Definition.KissatDefKittenAnalyzeFallback.cert,
        Kissat.Build.Amd64.Definition.KissatDefKittenSolveFallback.cert,
        Kissat.Build.Amd64.Definition.KissatDefKittenCoreFallback.cert,
        Kissat.Build.Amd64.Definition.KissatDefCertifyUnit.cert,
        Kissat.Build.Amd64.Definition.KissatFindDefinitionFallback.cert]) := by
  change
      [Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_watch_fallback,
      Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_assign_fallback,
      Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_mtf_fallback,
      Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_backtrack_fallback,
      Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_propagate_fallback,
      Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_analyze_clause_fallback] ++
      ([Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_analyze_fallback] ++
      ([Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_solve_fallback] ++
      ([Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_core_fallback] ++
      ([Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_certify_unit] ++
      [Kissat.Build.Oracle.Amd64.Definition.hint_kissat_find_definition_fallback])))) = _
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_s11_0
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_s11_1
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_s11_2
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_s11_3
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_s11_4
  exact hints_singleton_eq (T := x64Target) h_s11_5

end LeanQbe.T.Examples.Bitblast.Build.Amd64.KHints.S11
