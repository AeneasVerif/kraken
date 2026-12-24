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
# L0CardCheckerAvx512 Amd64 Cert Batch `S2` (`certL0c1V8_11..certL0c1V8_15`, `[19..32)`, `13` fns)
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

seg_cert! certL0c1V8_11 x64Target x64Layout x64Avx512LegalTarget x64LabelClean
  fnSlice11 (hints := liveHintsSlice l0c1Avx512InlPlan 19 21) (ext := ext11)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

seg_cert! certL0c1V8_12 x64Target x64Layout x64Avx512LegalTarget x64LabelClean
  fnSlice12 (hints := liveHintsSlice l0c1Avx512InlPlan 21 23) (ext := ext12)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

seg_cert! certL0c1V8_13 x64Target x64Layout x64Avx512LegalTarget x64LabelClean
  fnSlice13 (hints := liveHintsSlice l0c1Avx512InlPlan 23 26) (ext := ext13)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

seg_cert! certL0c1V8_14 x64Target x64Layout x64Avx512LegalTarget x64LabelClean
  fnSlice14 (hints := liveHintsSlice l0c1Avx512InlPlan 26 31) (ext := ext14)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

seg_cert! certL0c1V8_15 x64Target x64Layout x64Avx512LegalTarget x64LabelClean
  fnSlice15 (hints := liveHintsSlice l0c1Avx512InlPlan 31 34) (ext := ext15)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

end LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512
