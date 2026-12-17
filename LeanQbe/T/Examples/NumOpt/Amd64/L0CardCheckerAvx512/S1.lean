/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.Flat
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.Flat
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.InlinePlan
meta import LeanQbe.T.Examples.NumOpt.Src.L0.L0CardCheckerAvx512

/-!
# L0CardCheckerAvx512 Amd64 Cert Batch `S1` (`certL0c1V8_6..certL0c1V8_10`, `[11..19)`, `8` fns)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512

open LeanQbe.T LeanQbe.T.Amd64
open scoped LeanQbe.T

private meta def liveHintsSlice (plan : InlPlan) (a b : Nat) : List x64Isa.Hints :=
  let inlMod :=
    LeanQbe.T.Examples.NumOpt.Src.L0CardCheckerAvx512.bwenL0CardCheckerAvx512Mod.inlinePlan plan
  let hintsFn := spillHintsFn x64Isa
  ((inlMod.fns.drop (18 + a)).take (b - a)).map fun f =>
    let tf : TFlatFn := ⟨f.name, f.as, f.rs, reifyFunc f.body⟩
    let ef := earlyOptFlat tf
    let tf4 := midStagePreCrossFlat {} x64Avx512LegalTarget ef
    let (mf, packed) :=
      midStageSynthesizeCrossFlat {} x64Avx512LegalTarget (tflatSize tf4 ≥ 300) ef tf4
    { hintsFn mf.toFn with crossData := packed }

seg_cert! certL0c1V8_6 x64Target x64Layout x64Avx512LegalTarget x64LabelClean
  fnSlice6 (hints := liveHintsSlice l0c1Avx512InlPlan 11 12) (ext := ext6)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! certL0c1V8_7 x64Target x64Layout x64Avx512LegalTarget x64LabelClean
  fnSlice7 (hints := liveHintsSlice l0c1Avx512InlPlan 12 13) (ext := ext7)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! certL0c1V8_8 x64Target x64Layout x64Avx512LegalTarget x64LabelClean
  fnSlice8 (hints := liveHintsSlice l0c1Avx512InlPlan 13 15) (ext := ext8)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

seg_cert! certL0c1V8_9 x64Target x64Layout x64Avx512LegalTarget x64LabelClean
  fnSlice9 (hints := live) (ext := ext9)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

seg_cert! certL0c1V8_10 x64Target x64Layout x64Avx512LegalTarget x64LabelClean
  fnSlice10 (hints := live) (ext := ext10)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

end LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512
