/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Flat
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Flat
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.InlinePlan
meta import LeanQbe.T.Examples.NumOpt.Src.Convex.VerifiedSolver

/-!
# Convex Amd64 Cert Batch `S3` (`cert10..cert14b`, `[39..58)`, `19` fns)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.Convex

open LeanQbe.T LeanQbe.T.Amd64
open scoped LeanQbe.T

private meta def liveHintsSlice (plan : InlPlan) (a b : Nat) : List x64Isa.Hints :=
  let inlMod :=
    LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver.bwenVerifiedSolverMod.inlinePlan plan
  let hintsFn := spillHintsFn x64Isa
  ((inlMod.fns.drop a).take (b - a)).map fun f =>
    let tf : TFlatFn := ⟨f.name, f.as, f.rs, reifyFunc f.body⟩
    let ef := earlyOptFlat tf
    let tf4 := midStagePreCrossFlat {} x64LegalTarget ef
    let (mf, packed) :=
      midStageSynthesizeCrossFlat {} x64LegalTarget (tflatSize tf4 ≥ 300) ef tf4
    { hintsFn mf.toFn with crossData := packed }

seg_cert! cert10 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice14 (hints := live) (ext := ext14)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! cert11a x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice15 (hints := liveHintsSlice numOptInlPlan 43 44) (ext := ext15)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! cert11b x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice16 (hints := live) (ext := ext16)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! cert12 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice17 (hints := live) (ext := ext17)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! cert13a x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice18 (hints := liveHintsSlice numOptInlPlan 48 49) (ext := ext18)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! cert13b x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice19 (hints := live) (ext := ext19)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! cert14a x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice20 (hints := live) (ext := ext20)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! cert14b x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice21 (hints := liveHintsSlice numOptInlPlan 54 58) (ext := ext21)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

end LeanQbe.T.Examples.NumOpt.Amd64.Convex
