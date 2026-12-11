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
# `checkCoreExtMod` Arm64 Cert Shard `S33` (`[262..268)`)

`cpc_dt_check_ctor..cpc_is_var_sym_node`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCheckCoreExt

open LeanQbe.T LeanQbe.T.Arm64

open scoped LeanQbe.T in
seg_cert! cert33 armTarget armLayout armLegalTarget armLabelClean
  fnSlice33 (hints := hints33) (ext := ext33)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Arm64.Examples.NativeCheckCoreExt
