/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Examples.NumOpt.Amd64.Convex.S0
public import LeanQbe.T.Examples.NumOpt.Amd64.Csc.Flat
public import LeanQbe.T.Examples.NumOpt.Amd64.Csc.S0
public import LeanQbe.T.Examples.NumOpt.Amd64.Csc.S1
import LeanQbe.T.FlatLemmas

/-!
# Whole-Module SysV x86-64 `LinkedCert` (`NumOpt.Amd64.Csc.Cert`)

Assembles `bwenCscCheckerCert` (`33` fns: reuses `Convex.{cert00,cert01}` for the `18`
`iv64.h` functions plus `8` CSC cert shards `certCsc0..certCsc7` across `S0..S1`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.Csc

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.NumOpt.Src

@[expose] public noncomputable def cscSegs :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  [Convex.cert00, Convex.cert01, certCsc0, certCsc1, certCsc2, certCsc3,
   certCsc4, certCsc5, certCsc6, certCsc7]

public theorem bwenCscChecker_fns_eq :
    (CscChecker.bwenCscCheckerMod.inlinePlan cscInlPlan).fns = SegChunks.allFns cscSegs := by
  rw [← bwenCscCheckerFlatMod_fns_eq]
  dsimp only [cscSegs, SegChunks.allFns, bwenCscCheckerFlatMod,
    List.cons_append, List.nil_append, List.append_nil]
  simp only [List.append_nil]
  rfl

public theorem bwenCscChecker_link :
    checkLinkList x64Layout [] (SegChunks.allChunks cscSegs) = true := by
  t_kernel_rfl

@[expose] public noncomputable def bwenCscCheckerCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      (CscChecker.bwenCscCheckerMod.inlinePlan cscInlPlan) [] [] 0 4096 :=
  LinkedCert.ofSegs cscSegs bwenCscChecker_fns_eq bwenCscChecker_link

end LeanQbe.T.Examples.NumOpt.Amd64.Csc
