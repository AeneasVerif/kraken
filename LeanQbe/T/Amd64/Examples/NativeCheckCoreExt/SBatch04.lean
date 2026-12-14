/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Native.NativeCheckCoreExtFlat
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SBounds

/-!
# `checkCoreExtMod` Amd64 Cert Batch `SBatch04` (slices `35..39`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCheckCoreExt

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Native.NativeCheckCoreExtFlat
open scoped LeanQbe.T

seg_cert! cert35 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice35 (hints := live) (ext := ext35)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert36 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice36 (hints := live) (ext := ext36)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert37 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice37 (hints := live) (ext := ext37)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert38 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice38 (hints := live) (ext := ext38)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert39 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice39 (hints := live) (ext := ext39)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Amd64.Examples.NativeCheckCoreExt
