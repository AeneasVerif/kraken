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
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.Bounds

/-! # L0C1 Amd64 Cert Shard `S5` (`certL0c1_12..certL0c1_13`) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker

open LeanQbe.T LeanQbe.T.Amd64

open scoped LeanQbe.T in
seg_cert! certL0c1_12 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice12 (hints := hints12) (ext := ext12)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

open scoped LeanQbe.T in
seg_cert! certL0c1_13 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice13 (hints := hints13) (ext := ext13)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

end LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker
