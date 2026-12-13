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
meta import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.Bounds

/-! # DualShardAvx512 EVEX-512 Cert Shard `S6` (screen_cached, finalize, worker) -/


set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512

open LeanQbe.T LeanQbe.T.Amd64

open scoped LeanQbe.T in
seg_cert! cert13 x64Target x64Layout x64Avx512LegalTarget x64LabelClean
  fnSlice13 (hints := hints13) (ext := ext13)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

open scoped LeanQbe.T in
seg_cert! cert14 x64Target x64Layout x64Avx512LegalTarget x64LabelClean
  fnSlice14 (hints := hints14) (ext := ext14)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

end LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512
