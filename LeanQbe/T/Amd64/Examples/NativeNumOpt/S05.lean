/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.Flat
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.Examples.NativeNumOpt.Bounds

/-!
# `NumOpt` Amd64 Cert Shard `S05` (`[25..28)`)
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace LeanQbe.T.Amd64.Examples.NativeNumOpt

open LeanQbe.T LeanQbe.T.Amd64

open scoped LeanQbe.T in
seg_cert! cert05 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice5 (hints := hints5) (ext := ext5)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

end LeanQbe.T.Amd64.Examples.NativeNumOpt
