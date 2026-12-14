/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.Flat
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.Bounds

/-! # `RUQ1` Amd64 Cert Shard `S0` (`certRuq_0..certRuq_2`) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq

open LeanQbe.T LeanQbe.T.Amd64

open scoped LeanQbe.T in
seg_cert! certRuq_0 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice0 (hints := hints0) (ext := ext0)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

open scoped LeanQbe.T in
seg_cert! certRuq_1 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice1 (hints := hints1) (ext := ext1)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

open scoped LeanQbe.T in
seg_cert! certRuq_2 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice2 (hints := hints2) (ext := ext2)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

end LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq
