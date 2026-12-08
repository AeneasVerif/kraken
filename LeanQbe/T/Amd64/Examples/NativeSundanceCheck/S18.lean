/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.SFlat
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.SBounds

/-!
# `sundanceCheckModule` Amd64 Cert Shard `S18` (`[100..101)`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeSundanceCheck

open LeanQbe.T LeanQbe.T.Amd64

open scoped LeanQbe.T in
seg_cert! cert18 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice18 (hints := hints18) (ext := ext18)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Amd64.Examples.NativeSundanceCheck
