/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.NumOpt.Amd64.Csc.Flat
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Examples.NumOpt.Amd64.Csc.Flat
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.InlinePlan
meta import LeanQbe.T.Examples.NumOpt.Src.Convex.CscChecker

/-!
# Csc Amd64 Cert Batch `S0` (`certCsc0..certCsc3`, `[0..7)`, `7` fns)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.Csc

open LeanQbe.T LeanQbe.T.Amd64
open scoped LeanQbe.T

private meta def liveHintsSlice (plan : InlPlan) (a b : Nat) : List x64Isa.Hints :=
  let inlMod :=
    LeanQbe.T.Examples.NumOpt.Src.CscChecker.bwenCscCheckerMod.inlinePlan plan
  let hintsFn := spillHintsFn x64Isa
  ((inlMod.fns.drop (18 + a)).take (b - a)).map fun f =>
    let tf : TFlatFn := ⟨f.name, f.as, f.rs, reifyFunc f.body⟩
    let ef := earlyOptFlat tf
    let tf4 := midStagePreCrossFlat {} x64LegalTarget ef
    let (mf, packed) :=
      midStageSynthesizeCrossFlat {} x64LegalTarget (tflatSize tf4 ≥ 300) ef tf4
    { hintsFn mf.toFn with crossData := packed }

seg_cert! certCsc0 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice0 (hints := liveHintsSlice cscInlPlan 0 3) (ext := ext0)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! certCsc1 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice1 (hints := live) (ext := ext1)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! certCsc2 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice2 (hints := liveHintsSlice cscInlPlan 5 6) (ext := ext2)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! certCsc3 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice3 (hints := liveHintsSlice cscInlPlan 6 7) (ext := ext3)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

end LeanQbe.T.Examples.NumOpt.Amd64.Csc
