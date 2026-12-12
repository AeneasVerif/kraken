/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.Flat
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.Bounds

/-!
# `NumOptCsc` Amd64 Cert Shard `S05` (`[8..10)`: `dual_lower`, `sgl_bisect_alpha`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOptCsc

open LeanQbe.T LeanQbe.T.Amd64

open scoped LeanQbe.T in
seg_cert! certCsc5 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice5 (hints := hints5) (ext := ext5)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

end LeanQbe.T.Amd64.Examples.NativeNumOptCsc
