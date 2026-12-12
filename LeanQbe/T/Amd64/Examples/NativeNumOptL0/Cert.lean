/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.Cert
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Flat
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0.S00
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0.S01
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0.S02
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0.S03
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0.S04
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0.S05
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0.S06
import LeanQbe.T.FlatLemmas

/-!
# Whole-Module SysV x86-64 `LinkedCert` & 5 Directive Slices (`NativeNumOptL0.Cert`)

Assembles `bwenL0VerifiedSolverCert` (`53` fns: reuses the `39`-function `NativeNumOpt.chkSegs`
prefix verbatim across `ds0..ds2` plus `7` L0 cert shards `certL0_0..certL0_6` grouped into `2`
directive slices `dsL0_0..dsL0_1`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOptL0

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.NumOpt.Src

@[expose] public noncomputable def gL0_0 :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  [certL0_0, certL0_1, certL0_2, certL0_3]

@[expose] public noncomputable def gL0_1 :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  [certL0_4, certL0_5, certL0_6]

@[expose] public noncomputable def l0Segs :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  NativeNumOpt.chkSegs ++ gL0_0 ++ gL0_1

public theorem bwenL0VerifiedSolver_fns_eq :
    (L0VerifiedSolver.bwenL0VerifiedSolverMod.inlinePlan NativeNumOpt.numOptInlPlan).fns =
      SegChunks.allFns l0Segs := by
  rw [← bwenL0VerifiedSolver_fns_split, NativeNumOpt.bwenChecker_fns_eq]
  dsimp only [l0Segs, gL0_0, gL0_1]
  simp only [SegChunks.allFns_append, SegChunks.allFns, List.append_nil, List.append_assoc]
  rfl

public theorem bwenL0VerifiedSolver_link :
    checkLinkList x64Layout [] (SegChunks.allChunks l0Segs) = true := by
  t_kernel_rfl

@[expose] public noncomputable def bwenL0VerifiedSolverCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      (L0VerifiedSolver.bwenL0VerifiedSolverMod.inlinePlan NativeNumOpt.numOptInlPlan) [] []
      0 4096 :=
  LinkedCert.ofSegs l0Segs bwenL0VerifiedSolver_fns_eq bwenL0VerifiedSolver_link

@[expose] public noncomputable def dsL0_0 : _root_.Program :=
  chunksCode (SegChunks.allChunks gL0_0)

@[expose] public noncomputable def dsL0_1 : _root_.Program :=
  chunksCode (SegChunks.allChunks gL0_1)

public theorem bwenL0VerifiedSolverCode_eq_flatten :
    bwenL0VerifiedSolverCert.code =
      [NativeNumOpt.ds0, NativeNumOpt.ds1, NativeNumOpt.ds2, dsL0_0, dsL0_1].flatten := by
  change chunksCode (SegChunks.allChunks l0Segs) =
    NativeNumOpt.ds0 ++ (NativeNumOpt.ds1 ++ (NativeNumOpt.ds2 ++ (dsL0_0 ++ (dsL0_1 ++ []))))
  dsimp only [l0Segs, NativeNumOpt.chkSegs]
  simp only [SegChunks.allChunks_append, SegChunks.chunksCode_append,
    NativeNumOpt.ds0, NativeNumOpt.ds1, NativeNumOpt.ds2, dsL0_0, dsL0_1,
    List.append_nil, List.append_assoc]

end LeanQbe.T.Amd64.Examples.NativeNumOptL0
