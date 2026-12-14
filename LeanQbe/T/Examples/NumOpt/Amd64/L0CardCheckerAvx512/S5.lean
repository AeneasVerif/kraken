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
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.Bounds

/-! # L0C1 EVEX-512 Amd64 Cert Shard `S5` (`certL0c1V8_10..certL0c1V8_11`) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512

open LeanQbe.T LeanQbe.T.Amd64

open scoped LeanQbe.T in
seg_cert! certL0c1V8_10 x64Target x64Layout x64Avx512LegalTarget x64LabelClean
  fnSlice10 (hints := hints10) (ext := ext10)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

open scoped LeanQbe.T in
seg_cert! certL0c1V8_11 x64Target x64Layout x64Avx512LegalTarget x64LabelClean
  fnSlice11 (hints := hints11) (ext := ext11)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

end LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512
