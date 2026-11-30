/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Vivify
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifySimplify
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyCommit
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyDeduce
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyInstantiate
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyFinish
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyClause
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifySortSift
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyTier
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Backbone
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Backbone
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Transitive
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Transitive
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Substitute
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Substitute
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Dense
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Dense
import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
import LeanQbe.T.Examples.Bitblast.Build.CertElab

/-!
# Hint-Equality Shard `S02` for `Bitblast.Build.Arm64.KLinked`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S02

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Bitblast.Build.CertHelpers
open LeanQbe.T.Examples.Bitblast.Build.CertElab
open LeanQbe.T.Examples

private theorem h_viv :
    LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Vivify.hints =
      chunksHints (SegChunks.allChunks [
        LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.cert.part0,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifySimplify.cert,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyCommit.cert,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.cert.part1,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyDeduce.cert,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.cert.part2,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyInstantiate.cert,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyFinish.cert,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.cert.part3,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyClause.cert,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.cert.part4,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifySortSift.cert,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.cert.part5,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyTier.cert,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.cert.part6]) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Vivify

private theorem h_Backbone :
    LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Backbone.hints =
      chunksHints LeanQbe.T.Examples.Kissat.Build.Arm64.Backbone.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Backbone

private theorem h_Transitive :
    LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Transitive.hints =
      chunksHints LeanQbe.T.Examples.Kissat.Build.Arm64.Transitive.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Transitive

private theorem h_Substitute :
    LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Substitute.hints =
      chunksHints LeanQbe.T.Examples.Kissat.Build.Arm64.Substitute.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Substitute

private theorem h_Dense :
    LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Dense.hints =
      chunksHints LeanQbe.T.Examples.Kissat.Build.Arm64.Dense.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Dense

@[expose] def lhs : List armIsa.Hints :=
  LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Vivify.hints ++
  (LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Backbone.hints ++
  (LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Transitive.hints ++
  (LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Substitute.hints ++
  LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Dense.hints)))

theorem hints_eq :
    lhs =
      chunksHints (SegChunks.allChunks [
        LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.cert.part0,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifySimplify.cert,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyCommit.cert,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.cert.part1,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyDeduce.cert,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.cert.part2,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyInstantiate.cert,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyFinish.cert,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.cert.part3,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyClause.cert,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.cert.part4,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifySortSift.cert,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.cert.part5,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyTier.cert,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.cert.part6,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Backbone.cert,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Transitive.cert,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Substitute.cert,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Dense.cert]) := by
  dsimp only [lhs]
  change _ =
      chunksHints (SegChunks.allChunks
        ([LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.cert.part0,
          LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifySimplify.cert,
          LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyCommit.cert,
          LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.cert.part1,
          LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyDeduce.cert,
          LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.cert.part2,
          LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyInstantiate.cert,
          LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyFinish.cert,
          LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.cert.part3,
          LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyClause.cert,
          LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.cert.part4,
          LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifySortSift.cert,
          LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.cert.part5,
          LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyTier.cert,
          LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.cert.part6] ++
        [LeanQbe.T.Examples.Kissat.Build.Arm64.Backbone.cert,
          LeanQbe.T.Examples.Kissat.Build.Arm64.Transitive.cert,
          LeanQbe.T.Examples.Kissat.Build.Arm64.Substitute.cert,
          LeanQbe.T.Examples.Kissat.Build.Arm64.Dense.cert]))
  refine hints_append_allChunks (T := armTarget) ?_ ?_
  · exact h_viv
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Backbone
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Transitive
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Substitute
  exact hints_singleton_eq (T := armTarget) h_Dense

end LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S02
