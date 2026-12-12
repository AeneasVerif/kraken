/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.Cert
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Flat
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.S00
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.S01
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.S02
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.S03
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.S04
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.S05
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.S06
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.S07
import LeanQbe.T.FlatLemmas

/-!
# Whole-Module SysV x86-64 `LinkedCert` & 6 Directive Slices (`NativeNumOptL0Card.Cert`)

Assembles `bwenL0CardSolverCert` (`52` fns: reuses the `39`-function `NativeNumOpt.chkSegs`
prefix verbatim across `ds0..ds2` plus `8` L0Card cert shards `certCard0..certCard7` grouped into
`3` directive slices `dsCard0..dsCard2`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOptL0Card

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.NumOpt.Src

@[expose] public noncomputable def gCard0 :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  [certCard0, certCard1, certCard2, certCard3]

@[expose] public noncomputable def gCard1 :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  [certCard4, certCard5]

@[expose] public noncomputable def gCard2 :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  [certCard6, certCard7]

@[expose] public noncomputable def l0CardSegs :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  NativeNumOpt.chkSegs ++ gCard0 ++ gCard1 ++ gCard2

public theorem bwenL0CardSolver_fns_eq :
    (L0CardSolver.bwenL0CardSolverMod.inlinePlan NativeNumOpt.numOptInlPlan).fns =
      SegChunks.allFns l0CardSegs := by
  rw [← bwenL0CardSolver_fns_split, NativeNumOpt.bwenChecker_fns_eq]
  dsimp only [l0CardSegs, gCard0, gCard1, gCard2]
  simp only [SegChunks.allFns_append, SegChunks.allFns, List.append_nil, List.append_assoc]
  rfl

public theorem bwenL0CardSolver_link :
    checkLinkList x64Layout [] (SegChunks.allChunks l0CardSegs) = true := by
  t_kernel_rfl

@[expose] public noncomputable def bwenL0CardSolverCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      (L0CardSolver.bwenL0CardSolverMod.inlinePlan NativeNumOpt.numOptInlPlan) [] []
      0 4096 :=
  LinkedCert.ofSegs l0CardSegs bwenL0CardSolver_fns_eq bwenL0CardSolver_link

@[expose] public noncomputable def dsCard0 : _root_.Program :=
  chunksCode (SegChunks.allChunks gCard0)

@[expose] public noncomputable def dsCard1 : _root_.Program :=
  chunksCode (SegChunks.allChunks gCard1)

@[expose] public noncomputable def dsCard2 : _root_.Program :=
  chunksCode (SegChunks.allChunks gCard2)

public theorem bwenL0CardSolverCode_eq_flatten :
    bwenL0CardSolverCert.code =
      [NativeNumOpt.ds0, NativeNumOpt.ds1, NativeNumOpt.ds2,
       dsCard0, dsCard1, dsCard2].flatten := by
  change chunksCode (SegChunks.allChunks l0CardSegs) =
    NativeNumOpt.ds0 ++ (NativeNumOpt.ds1 ++ (NativeNumOpt.ds2 ++
      (dsCard0 ++ (dsCard1 ++ (dsCard2 ++ [])))))
  dsimp only [l0CardSegs, NativeNumOpt.chkSegs]
  simp only [SegChunks.allChunks_append, SegChunks.chunksCode_append,
    NativeNumOpt.ds0, NativeNumOpt.ds1, NativeNumOpt.ds2, dsCard0, dsCard1, dsCard2,
    List.append_nil, List.append_assoc]

end LeanQbe.T.Amd64.Examples.NativeNumOptL0Card
