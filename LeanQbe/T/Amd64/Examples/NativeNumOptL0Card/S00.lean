/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Flat
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Bounds

/-! # `NumOptL0Card` Amd64 Cert Shard `S00` (`[0..3)`: `work_bytes`, `validate`, `primal_upper`) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOptL0Card

open LeanQbe.T LeanQbe.T.Amd64

open scoped LeanQbe.T in
seg_cert! certCard0 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice0 (hints := hints0) (ext := ext0)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

end LeanQbe.T.Amd64.Examples.NativeNumOptL0Card
