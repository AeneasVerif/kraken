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
# Convex Amd64 Cert Batch `S2` (`cert05a..cert09`, `[25..39)`, `14` fns)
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

seg_cert! cert05a x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice6 (hints := live) (ext := ext6)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

seg_cert! cert05b x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice7 (hints := live) (ext := ext7)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

seg_cert! cert06a x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice8 (hints := liveHintsSlice numOptInlPlan 28 29) (ext := ext8)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! cert06b x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice9 (hints := liveHintsSlice numOptInlPlan 29 30) (ext := ext9)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! cert06c x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice10 (hints := live) (ext := ext10)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! cert07 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice11 (hints := live) (ext := ext11)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! cert08 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice12 (hints := liveHintsSlice numOptInlPlan 34 35) (ext := ext12)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! cert09 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice13 (hints := live) (ext := ext13)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

end LeanQbe.T.Examples.NumOpt.Amd64.Convex
