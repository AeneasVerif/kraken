/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Cert
public import LeanQbe.T.Examples.NumOpt.Amd64.L0Card.Flat
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Flat
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0Card.Flat
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.InlinePlan
meta import LeanQbe.T.Examples.NumOpt.Src.L0.L0CardSolver

/-!
# Whole-Module SysV x86-64 `LinkedCert` (`NumOpt.Amd64.L0Card.Cert`)

Assembles `bwenL0CardSolverCert` (`55` fns: reuses the `39`-function `Convex.chkSegs`
prefix verbatim plus `8` L0Card cert shards `certCard0..certCard7`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0Card

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.NumOpt.Src
open scoped LeanQbe.T

private meta def liveHintsSlice (plan : InlPlan) (a b : Nat) : List x64Isa.Hints :=
  let inlMod :=
    LeanQbe.T.Examples.NumOpt.Src.L0CardSolver.bwenL0CardSolverMod.inlinePlan plan
  let hintsFn := spillHintsFn x64Isa
  ((inlMod.fns.drop (39 + a)).take (b - a)).map fun f =>
    let tf : TFlatFn := ⟨f.name, f.as, f.rs, reifyFunc f.body⟩
    let ef := earlyOptFlat tf
    let tf4 := midStagePreCrossFlat {} x64LegalTarget ef
    let (mf, packed) :=
      midStageSynthesizeCrossFlat {} x64LegalTarget (tflatSize tf4 ≥ 300) ef tf4
    { hintsFn mf.toFn with crossData := packed }

seg_cert! certCard0 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice0 (hints := live) (ext := ext0)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! certCard1 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice1 (hints := live) (ext := ext1)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! certCard2 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice2 (hints := live) (ext := ext2)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! certCard3 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice3 (hints := live) (ext := ext3)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! certCard4 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice4 (hints := liveHintsSlice Convex.numOptInlPlan 9 10) (ext := ext4)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! certCard5 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice5 (hints := liveHintsSlice Convex.numOptInlPlan 10 11) (ext := ext5)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! certCard6 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice6 (hints := liveHintsSlice Convex.numOptInlPlan 11 14) (ext := ext6)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! certCard7 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice7 (hints := live) (ext := ext7)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

@[expose] public noncomputable def l0CardSegs :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  Convex.chkSegs ++
    [certCard0, certCard1, certCard2, certCard3, certCard4, certCard5, certCard6, certCard7]

public theorem bwenL0CardSolver_fns_eq :
    (L0CardSolver.bwenL0CardSolverMod.inlinePlan Convex.numOptInlPlan).fns =
      SegChunks.allFns l0CardSegs := by
  rw [← bwenL0CardSolver_fns_split, Convex.bwenChecker_fns_eq]
  dsimp only [l0CardSegs]
  simp only [SegChunks.allFns_append, SegChunks.allFns, List.append_nil]
  rfl

public theorem bwenL0CardSolver_link :
    checkLinkList x64Layout [] (SegChunks.allChunks l0CardSegs) = true := by
  t_kernel_rfl

@[expose] public noncomputable def bwenL0CardSolverCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      (L0CardSolver.bwenL0CardSolverMod.inlinePlan Convex.numOptInlPlan) [] []
      0 4096 :=
  LinkedCert.ofSegs l0CardSegs bwenL0CardSolver_fns_eq bwenL0CardSolver_link

end LeanQbe.T.Examples.NumOpt.Amd64.L0Card
