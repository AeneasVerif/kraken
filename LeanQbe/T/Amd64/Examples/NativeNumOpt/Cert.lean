/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.Flat
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.S00
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.S01
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.S02
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.S03a
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.S03b
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.S04
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.S05a
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.S05b
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.S06a
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.S06b
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.S06c
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.S07
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.S08
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.S09
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.S10
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.S11a
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.S11b
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.S12
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.S13a
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.S13b
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.S14a
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.S14b
import LeanQbe.T.FlatLemmas

/-!
# Whole-Module SysV x86-64 `LinkedCert`s & 5 Directive Slices (`NativeNumOpt.Cert`)

Assembles BOTH:
- `bwenCheckerCert` (`39` fns, `14` cert shards grouped into `3` directive slices `ds0..ds2`)
- `bwenVerifiedSolverCert` (`55` fns, reusing `cert00..cert09` + `cert10..cert14b`, `5`
  slices `ds0..ds4`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOpt

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.NumOpt.Src

@[expose] public noncomputable def g0 :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  [cert00, cert01, cert02, cert03a, cert03b]
@[expose] public noncomputable def g1 :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  [cert04, cert05a, cert05b, cert06a, cert06b]
@[expose] public noncomputable def g2 :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  [cert06c, cert07, cert08, cert09]
@[expose] public noncomputable def g3 :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  [cert10, cert11a, cert11b, cert12]
@[expose] public noncomputable def g4 :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  [cert13a, cert13b, cert14a, cert14b]

@[expose] public noncomputable def chkSegs :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  g0 ++ g1 ++ g2

@[expose] public noncomputable def solvSegs :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  g0 ++ g1 ++ g2 ++ g3 ++ g4

public theorem bwenChecker_fns_eq :
    (Checker.bwenCheckerMod.inlinePlan numOptInlPlan).fns = SegChunks.allFns chkSegs := by
  rw [← bwenCheckerFlatMod_fns_eq]
  dsimp only [chkSegs, g0, g1, g2, SegChunks.allFns, bwenCheckerFlatMod,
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
  dsimp only [solvSegs, g0, g1, g2, g3, g4, SegChunks.allFns, bwenVerifiedSolverFlatMod,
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

@[expose] public noncomputable def ds0 : _root_.Program :=
  chunksCode (SegChunks.allChunks g0)
@[expose] public noncomputable def ds1 : _root_.Program :=
  chunksCode (SegChunks.allChunks g1)
@[expose] public noncomputable def ds2 : _root_.Program :=
  chunksCode (SegChunks.allChunks g2)
@[expose] public noncomputable def ds3 : _root_.Program :=
  chunksCode (SegChunks.allChunks g3)
@[expose] public noncomputable def ds4 : _root_.Program :=
  chunksCode (SegChunks.allChunks g4)

public theorem bwenCheckerCode_eq_flatten :
    bwenCheckerCert.code = [ds0, ds1, ds2].flatten := by
  change chunksCode (SegChunks.allChunks chkSegs) = ds0 ++ (ds1 ++ (ds2 ++ []))
  dsimp only [chkSegs]
  simp only [SegChunks.allChunks_append, SegChunks.chunksCode_append,
    ds0, ds1, ds2, List.append_nil, List.append_assoc]

public theorem bwenVerifiedSolverCode_eq_flatten :
    bwenVerifiedSolverCert.code = [ds0, ds1, ds2, ds3, ds4].flatten := by
  change chunksCode (SegChunks.allChunks solvSegs) =
    ds0 ++ (ds1 ++ (ds2 ++ (ds3 ++ (ds4 ++ []))))
  dsimp only [solvSegs]
  simp only [SegChunks.allChunks_append, SegChunks.chunksCode_append,
    ds0, ds1, ds2, ds3, ds4, List.append_nil, List.append_assoc]

end LeanQbe.T.Amd64.Examples.NativeNumOpt
