/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SFlat
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SBounds

/-!
# `checkCoreExtMod` Amd64 Cert Shard `S19` (`[115..128)`)

`crp_bv64_pow_step..crp_int_neg`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCheckCoreExt

open LeanQbe.T LeanQbe.T.Amd64

open scoped LeanQbe.T in
seg_cert! cert19 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice19 (hints := hints19) (ext := ext19)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Amd64.Examples.NativeCheckCoreExt
