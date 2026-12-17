/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Cert
public import LeanQbe.T.Examples.NumOpt.Amd64.L0.Flat
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Flat
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0.Flat
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.InlinePlan
meta import LeanQbe.T.Examples.NumOpt.Src.L0.L0VerifiedSolver

/-!
# Whole-Module SysV x86-64 `LinkedCert` (`NumOpt.Amd64.L0.Cert`)

Assembles `bwenL0VerifiedSolverCert` (`55` fns: reuses the `39`-function `Convex.chkSegs`
prefix verbatim plus `7` L0 cert shards `certL0_0..certL0_6`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.NumOpt.Src
open scoped LeanQbe.T

private meta def liveHintsSlice (plan : InlPlan) (a b : Nat) : List x64Isa.Hints :=
  let inlMod :=
    LeanQbe.T.Examples.NumOpt.Src.L0VerifiedSolver.bwenL0VerifiedSolverMod.inlinePlan plan
  let hintsFn := spillHintsFn x64Isa
  ((inlMod.fns.drop (39 + a)).take (b - a)).map fun f =>
    let tf : TFlatFn := ⟨f.name, f.as, f.rs, reifyFunc f.body⟩
    let ef := earlyOptFlat tf
    let tf4 := midStagePreCrossFlat {} x64LegalTarget ef
    let (mf, packed) :=
      midStageSynthesizeCrossFlat {} x64LegalTarget (tflatSize tf4 ≥ 300) ef tf4
    { hintsFn mf.toFn with crossData := packed }

seg_cert! certL0_0 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice0 (hints := live) (ext := ext0)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! certL0_1 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice1 (hints := live) (ext := ext1)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! certL0_2 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice2 (hints := liveHintsSlice Convex.numOptInlPlan 5 7) (ext := ext2)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! certL0_3 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice3 (hints := live) (ext := ext3)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! certL0_4 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice4 (hints := live) (ext := ext4)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! certL0_5 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice5 (hints := liveHintsSlice Convex.numOptInlPlan 12 13) (ext := ext5)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! certL0_6 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice6 (hints := live) (ext := ext6)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

@[expose] public noncomputable def l0Segs :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  Convex.chkSegs ++ [certL0_0, certL0_1, certL0_2, certL0_3, certL0_4, certL0_5, certL0_6]

public theorem bwenL0VerifiedSolver_fns_eq :
    (L0VerifiedSolver.bwenL0VerifiedSolverMod.inlinePlan Convex.numOptInlPlan).fns =
      SegChunks.allFns l0Segs := by
  rw [← bwenL0VerifiedSolver_fns_split, Convex.bwenChecker_fns_eq]
  dsimp only [l0Segs]
  simp only [SegChunks.allFns_append, SegChunks.allFns, List.append_nil]
  rfl

public theorem bwenL0VerifiedSolver_link :
    checkLinkList x64Layout [] (SegChunks.allChunks l0Segs) = true := by
  t_kernel_rfl

@[expose] public noncomputable def bwenL0VerifiedSolverCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      (L0VerifiedSolver.bwenL0VerifiedSolverMod.inlinePlan Convex.numOptInlPlan) [] []
      0 4096 :=
  LinkedCert.ofSegs l0Segs bwenL0VerifiedSolver_fns_eq bwenL0VerifiedSolver_link

end LeanQbe.T.Examples.NumOpt.Amd64.L0
