/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.NumOpt.Amd64.PwqChecker.Flat
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Examples.NumOpt.Amd64.PwqChecker.Flat
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.InlinePlan
meta import LeanQbe.T.Examples.NumOpt.Src.L0.PwqChecker

/-!
# PwqChecker Amd64 Cert Batch `S0` (`certPwq_0,1,2,3,5`, `9` fns)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.PwqChecker

open LeanQbe.T LeanQbe.T.Amd64
open scoped LeanQbe.T

private meta def liveHintsSlice (plan : InlPlan) (a b : Nat) : List x64Isa.Hints :=
  let inlMod :=
    LeanQbe.T.Examples.NumOpt.Src.L0.PwqChecker.bwenPwqL0CheckerMod.inlinePlan plan
  let hintsFn := spillHintsFn x64Isa
  ((inlMod.fns.drop (18 + a)).take (b - a)).map fun f =>
    let tf : TFlatFn := ⟨f.name, f.as, f.rs, reifyFunc f.body⟩
    let ef := earlyOptFlat tf
    let tf4 := midStagePreCrossFlat {} x64LegalTarget ef
    let (mf, packed) :=
      midStageSynthesizeCrossFlat {} x64LegalTarget (tflatSize tf4 ≥ 300) ef tf4
    { hintsFn mf.toFn with crossData := packed }

seg_cert! certPwq_0 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice0 (hints := live) (ext := ext0)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! certPwq_1 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice1 (hints := live) (ext := ext1)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! certPwq_2 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice2 (hints := live) (ext := ext2)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! certPwq_3 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice3 (hints := liveHintsSlice pwqInlPlan 7 8) (ext := ext3)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

seg_cert! certPwq_5 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice5 (hints := liveHintsSlice pwqInlPlan 10 11) (ext := ext5)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

end LeanQbe.T.Examples.NumOpt.Amd64.PwqChecker
