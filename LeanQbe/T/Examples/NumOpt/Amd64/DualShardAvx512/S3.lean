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

/-! # DualShardAvx512 EVEX-512 Cert Shard `S3` (bwen_slice, elitist_group) -/


set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512

open LeanQbe.T LeanQbe.T.Amd64

open scoped LeanQbe.T in
seg_cert! cert07 x64Target x64Layout x64Avx512LegalTarget x64LabelClean
  fnSlice7 (hints := hints7) (ext := ext7)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

open scoped LeanQbe.T in
seg_cert! cert08 x64Target x64Layout x64Avx512LegalTarget x64LabelClean
  fnSlice8 (hints := hints8) (ext := ext8)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

end LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512
