/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Flat
public import LeanQbe.T.Examples.NumOpt.Amd64.Convex.S0
public import LeanQbe.T.Examples.NumOpt.Amd64.Convex.S1
public import LeanQbe.T.Examples.NumOpt.Amd64.Convex.S2
public import LeanQbe.T.Examples.NumOpt.Amd64.Convex.S3
import LeanQbe.T.FlatLemmas

/-!
# Whole-Module SysV x86-64 `LinkedCert`s (`NumOpt.Amd64.Convex.Cert`)

Assembles BOTH:
- `bwenCheckerCert` (`39` fns, `14` slices across `S0..S2`)
- `bwenVerifiedSolverCert` (`58` fns, reusing `chkSegs` + `S3`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.Convex

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.NumOpt.Src

@[expose] public noncomputable def chkSegs :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  [cert00, cert01, cert02, cert03a, cert03b, cert04, cert05a, cert05b,
   cert06a, cert06b, cert06c, cert07, cert08, cert09]

@[expose] public noncomputable def solvSegs :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  chkSegs ++ [cert10, cert11a, cert11b, cert12, cert13a, cert13b, cert14a, cert14b]

public theorem bwenChecker_fns_eq :
    (Checker.bwenCheckerMod.inlinePlan numOptInlPlan).fns = SegChunks.allFns chkSegs := by
  rw [← bwenCheckerFlatMod_fns_eq]
  dsimp only [chkSegs, SegChunks.allFns, bwenCheckerFlatMod,
    List.cons_append, List.nil_append, List.append_nil]
  simp only [List.append_nil]
  rfl

public theorem bwenChecker_link :
    checkLinkList x64Layout [] (SegChunks.allChunks chkSegs) = true := by
  t_kernel_rfl

@[expose] public noncomputable def bwenCheckerCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      (Checker.bwenCheckerMod.inlinePlan numOptInlPlan) [] [] 0 4096 :=
  LinkedCert.ofSegs chkSegs bwenChecker_fns_eq bwenChecker_link

public theorem bwenVerifiedSolver_fns_eq :
    (VerifiedSolver.bwenVerifiedSolverMod.inlinePlan numOptInlPlan).fns =
      SegChunks.allFns solvSegs := by
  rw [← bwenVerifiedSolverFlatMod_fns_eq]
  dsimp only [solvSegs, chkSegs, SegChunks.allFns, bwenVerifiedSolverFlatMod,
    List.cons_append, List.nil_append, List.append_nil]
  simp only [List.append_nil]
  rfl

public theorem bwenVerifiedSolver_link :
    checkLinkList x64Layout [] (SegChunks.allChunks solvSegs) = true := by
  t_kernel_rfl

@[expose] public noncomputable def bwenVerifiedSolverCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      (VerifiedSolver.bwenVerifiedSolverMod.inlinePlan numOptInlPlan) [] [] 0 4096 :=
  LinkedCert.ofSegs solvSegs bwenVerifiedSolver_fns_eq bwenVerifiedSolver_link

end LeanQbe.T.Examples.NumOpt.Amd64.Convex
