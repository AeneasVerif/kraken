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
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Definition.KissatDefKittenAnalyze
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Definition.KissatDefKittenSolve
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Definition.KissatDefKittenCore
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Definition.KissatDefKittenExtractAndSolve
import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
import LeanQbe.T.Examples.Bitblast.Build.CertElab

/-!
# Hint-Equality Shard `S12` for `Bitblast.Build.Amd64.KLinked`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Amd64.KHints.S12

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Bitblast.Build.CertHelpers
open LeanQbe.T.Examples.Bitblast.Build.CertElab
open LeanQbe.T.Examples

private theorem h_s12_0 :
    [Kissat.Build.Oracle.Amd64.Definition.hint_kissat_find_gates_fallback,
      Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_max_vars,
      Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_add_ticks,
      Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_watch,
      Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_assign,
      Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_mtf,
      Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_backtrack,
      Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_propagate,
      Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_analyze_clause] =
      chunksHints
        (Kissat.Build.Amd64.Definition.cert.part1.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Definition

private theorem h_s12_1 :
    [Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_analyze] =
      chunksHints
        (Kissat.Build.Amd64.Definition.KissatDefKittenAnalyze.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Definition

private theorem h_s12_2 :
    [Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_solve] =
      chunksHints
        (Kissat.Build.Amd64.Definition.KissatDefKittenSolve.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Definition

private theorem h_s12_3 :
    [Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_core] =
      chunksHints
        (Kissat.Build.Amd64.Definition.KissatDefKittenCore.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Definition

private theorem h_s12_4 :
    [Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_extract_and_solve] =
      chunksHints
        (Kissat.Build.Amd64.Definition.KissatDefKittenExtractAndSolve.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Definition

private theorem h_s12_5 :
    [Kissat.Build.Oracle.Amd64.Definition.hint_kissat_find_definition,
      Kissat.Build.Oracle.Amd64.Definition.hint_kissat_find_gates] =
      chunksHints
        (Kissat.Build.Amd64.Definition.cert.part2.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Definition

@[expose] def lhs : List x64Isa.Hints :=
  [Kissat.Build.Oracle.Amd64.Definition.hint_kissat_find_gates_fallback,
    Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_max_vars,
    Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_add_ticks,
    Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_watch,
    Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_assign,
    Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_mtf,
    Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_backtrack,
    Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_propagate,
    Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_analyze_clause,
    Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_analyze,
    Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_solve,
    Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_core,
    Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_extract_and_solve,
    Kissat.Build.Oracle.Amd64.Definition.hint_kissat_find_definition,
    Kissat.Build.Oracle.Amd64.Definition.hint_kissat_find_gates]

theorem s12_eq :
    lhs =
      chunksHints (SegChunks.allChunks [Kissat.Build.Amd64.Definition.cert.part1,
        Kissat.Build.Amd64.Definition.KissatDefKittenAnalyze.cert,
        Kissat.Build.Amd64.Definition.KissatDefKittenSolve.cert,
        Kissat.Build.Amd64.Definition.KissatDefKittenCore.cert,
        Kissat.Build.Amd64.Definition.KissatDefKittenExtractAndSolve.cert,
        Kissat.Build.Amd64.Definition.cert.part2]) := by
  change
      [Kissat.Build.Oracle.Amd64.Definition.hint_kissat_find_gates_fallback,
      Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_max_vars,
      Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_add_ticks,
      Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_watch,
      Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_assign,
      Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_mtf,
      Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_backtrack,
      Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_propagate,
      Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_analyze_clause] ++
      ([Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_analyze] ++
      ([Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_solve] ++
      ([Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_core] ++
      ([Kissat.Build.Oracle.Amd64.Definition.hint_kissat_def_kitten_extract_and_solve] ++
      [Kissat.Build.Oracle.Amd64.Definition.hint_kissat_find_definition,
      Kissat.Build.Oracle.Amd64.Definition.hint_kissat_find_gates])))) = _
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_s12_0
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_s12_1
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_s12_2
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_s12_3
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_s12_4
  exact hints_singleton_eq (T := x64Target) h_s12_5

end LeanQbe.T.Examples.Bitblast.Build.Amd64.KHints.S12
