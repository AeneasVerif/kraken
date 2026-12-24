/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Examples.NumOpt.Amd64.Convex.S0
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.Flat
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.S0
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.S1
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.S2
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.S3
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.S4
import LeanQbe.T.FlatLemmas

/-!
# Whole-Module SysV x86-64 `LinkedCert` (`NumOpt.Amd64.L0CardChecker.Cert`)

Assembles `bwenL0CardCheckerCert` (`57` fns: reuses `Convex.{cert00,cert01}` for the `18`
`iv64.h` functions plus `16` `L0C1` cert shards `certL0c1_0..certL0c1_15` across `S0..S4`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.NumOpt.Src

@[expose] public noncomputable def l0c1Segs :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  [Convex.cert00, Convex.cert01, certL0c1_0, certL0c1_1, certL0c1_2, certL0c1_3, certL0c1_4,
   certL0c1_5, certL0c1_6, certL0c1_7, certL0c1_8, certL0c1_9, certL0c1_10, certL0c1_11,
   certL0c1_12, certL0c1_13, certL0c1_14, certL0c1_15]

public theorem bwenL0CardChecker_fns_eq :
    (L0CardChecker.bwenL0CardCheckerMod.inlinePlan l0c1InlPlan).fns =
      SegChunks.allFns l0c1Segs := by
  rw [← bwenL0CardCheckerFlatMod_fns_eq]
  dsimp only [l0c1Segs, SegChunks.allFns, bwenL0CardCheckerFlatMod,
    List.cons_append, List.nil_append, List.append_nil]
  simp only [List.append_nil]
  rfl

public theorem bwenL0CardChecker_link :
    checkLinkList x64Layout [] (SegChunks.allChunks l0c1Segs) = true := by
  t_kernel_rfl

@[expose] public noncomputable def bwenL0CardCheckerCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      (L0CardChecker.bwenL0CardCheckerMod.inlinePlan l0c1InlPlan) [] [] 0 4096 :=
  LinkedCert.ofSegs l0c1Segs bwenL0CardChecker_fns_eq bwenL0CardChecker_link

end LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker
