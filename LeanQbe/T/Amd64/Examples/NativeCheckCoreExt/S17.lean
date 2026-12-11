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
# `checkCoreExtMod` Amd64 Cert Shard `S17` (`[99..107)`)

`lia_branch_bn..crp_merge_pass`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCheckCoreExt

open LeanQbe.T LeanQbe.T.Amd64

open scoped LeanQbe.T in
seg_cert! cert17 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice17 (hints := hints17) (ext := ext17)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Amd64.Examples.NativeCheckCoreExt
