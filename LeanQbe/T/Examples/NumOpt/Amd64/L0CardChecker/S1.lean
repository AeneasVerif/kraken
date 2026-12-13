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

/-! # L0C1 Amd64 Cert Shard `S1` (`certL0c1_3..certL0c1_5`) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker

open LeanQbe.T LeanQbe.T.Amd64

open scoped LeanQbe.T in
seg_cert! certL0c1_3 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice3 (hints := hints3) (ext := ext3)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

open scoped LeanQbe.T in
seg_cert! certL0c1_4 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice4 (hints := hints4) (ext := ext4)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

open scoped LeanQbe.T in
seg_cert! certL0c1_5 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice5 (hints := hints5) (ext := ext5)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

end LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker
