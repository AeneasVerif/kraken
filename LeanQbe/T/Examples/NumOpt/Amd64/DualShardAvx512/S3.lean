/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.Flat
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.InlinePlan
meta import LeanQbe.T.Examples.NumOpt.Src.Convex.DualShardAvx512
meta import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.Flat

/-!
# DualShardAvx512 EVEX-512 Cert Batch `S3` (`cert11..cert17`, `[38..48)`, `10` fns)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512

open LeanQbe.T LeanQbe.T.Amd64
open scoped LeanQbe.T

private meta def liveHintsSlice (plan : InlPlan) (a b : Nat) : List x64Isa.Hints :=
  let inlMod :=
    LeanQbe.T.Examples.NumOpt.Src.DualShardAvx512.bwenDualShardAvx512Mod.inlinePlan plan
  let hintsFn := spillHintsFn x64Isa
  ((inlMod.fns.drop a).take (b - a)).map fun f =>
    let tf : TFlatFn := ⟨f.name, f.as, f.rs, reifyFunc f.body⟩
    let ef := earlyOptFlat tf
    let tf4 := midStagePreCrossFlat {} x64Avx512LegalTarget ef
    let (mf, packed) :=
      midStageSynthesizeCrossFlat {} x64Avx512LegalTarget (tflatSize tf4 ≥ 300) ef tf4
    { hintsFn mf.toFn with crossData := packed }

seg_cert! cert11 x64Target x64Layout x64Avx512LegalTarget x64LabelClean
  fnSlice11 (hints := live) (ext := ext11)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

seg_cert! cert12 x64Target x64Layout x64Avx512LegalTarget x64LabelClean
  fnSlice12 (hints := live) (ext := ext12)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

seg_cert! cert13 x64Target x64Layout x64Avx512LegalTarget x64LabelClean
  fnSlice13 (hints := liveHintsSlice dualShardAvx512InlPlan 40 42) (ext := ext13)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

seg_cert! cert14 x64Target x64Layout x64Avx512LegalTarget x64LabelClean
  fnSlice14 (hints := live) (ext := ext14)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

seg_cert! cert15 x64Target x64Layout x64Avx512LegalTarget x64LabelClean
  fnSlice15 (hints := live) (ext := ext15)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

seg_cert! cert16 x64Target x64Layout x64Avx512LegalTarget x64LabelClean
  fnSlice16 (hints := liveHintsSlice dualShardAvx512InlPlan 44 45) (ext := ext16)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

seg_cert! cert17 x64Target x64Layout x64Avx512LegalTarget x64LabelClean
  fnSlice17 (hints := live) (ext := ext17)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

end LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512
