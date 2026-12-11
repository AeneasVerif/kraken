/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SFlat
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SBounds

/-!
# `checkCoreExtMod` Arm64 Cert Shard `S51` (`[365..367)`)

`cpc_bvp_check_int_proj..cpc_bvp_check_bv_simple`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCheckCoreExt

open LeanQbe.T LeanQbe.T.Arm64

open scoped LeanQbe.T in
seg_cert! cert51 armTarget armLayout armLegalTarget armLabelClean
  fnSlice51 (hints := hints51) (ext := ext51)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Arm64.Examples.NativeCheckCoreExt
