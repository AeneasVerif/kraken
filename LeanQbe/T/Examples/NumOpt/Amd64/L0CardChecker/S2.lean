/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.Flat
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.Flat
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.InlinePlan
meta import LeanQbe.T.Examples.NumOpt.Src.L0.L0CardChecker

/-!
# L0CardChecker Amd64 Cert Batch `S2` (`certL0c1_7,10..13`, `14` fns)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker

open LeanQbe.T LeanQbe.T.Amd64
open scoped LeanQbe.T

private meta def liveHintsSlice (plan : InlPlan) (a b : Nat) : List x64Isa.Hints :=
  let inlMod :=
    LeanQbe.T.Examples.NumOpt.Src.L0CardChecker.bwenL0CardCheckerMod.inlinePlan plan
  let hintsFn := spillHintsFn x64Isa
  ((inlMod.fns.drop (18 + a)).take (b - a)).map fun f =>
    let tf : TFlatFn := ⟨f.name, f.as, f.rs, reifyFunc f.body⟩
    let ef := earlyOptFlat tf
    let tf4 := midStagePreCrossFlat {} x64LegalTarget ef
    let (mf, packed) :=
      midStageSynthesizeCrossFlat {} x64LegalTarget (tflatSize tf4 ≥ 300) ef tf4
    { hintsFn mf.toFn with crossData := packed }

seg_cert! certL0c1_7 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice7 (hints := liveHintsSlice l0c1InlPlan 12 14) (ext := ext7)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! certL0c1_10 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice10 (hints := liveHintsSlice l0c1InlPlan 18 21) (ext := ext10)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! certL0c1_11 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice11 (hints := liveHintsSlice l0c1InlPlan 21 24) (ext := ext11)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! certL0c1_12 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice12 (hints := live) (ext := ext12)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! certL0c1_13 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice13 (hints := liveHintsSlice l0c1InlPlan 28 30) (ext := ext13)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

end LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker
