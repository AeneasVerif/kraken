/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Flat
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Bounds

/-!
# `NumOptL0` Amd64 Cert Shard `S04` (`[9..12)`: `refresh_res`, `leaf_ccd`, `leaf_certify`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOptL0

open LeanQbe.T LeanQbe.T.Amd64

open scoped LeanQbe.T in
seg_cert! certL0_4 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice4 (hints := hints4) (ext := ext4)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

end LeanQbe.T.Amd64.Examples.NativeNumOptL0
