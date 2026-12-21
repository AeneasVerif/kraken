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
# DualShardAvx512 EVEX-512 Cert Batch `S2` (`cert06..cert10`, `[31..38)`, `7` fns)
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

seg_cert! cert06 x64Target x64Layout x64Avx512LegalTarget x64LabelClean
  fnSlice6 (hints := live) (ext := ext6)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

seg_cert! cert07 x64Target x64Layout x64Avx512LegalTarget x64LabelClean
  fnSlice7 (hints := live) (ext := ext7)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

seg_cert! cert08 x64Target x64Layout x64Avx512LegalTarget x64LabelClean
  fnSlice8 (hints := liveHintsSlice dualShardAvx512InlPlan 35 36) (ext := ext8)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

seg_cert! cert09 x64Target x64Layout x64Avx512LegalTarget x64LabelClean
  fnSlice9 (hints := live) (ext := ext9)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

seg_cert! cert10 x64Target x64Layout x64Avx512LegalTarget x64LabelClean
  fnSlice10 (hints := liveHintsSlice dualShardAvx512InlPlan 37 38) (ext := ext10)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

end LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512
