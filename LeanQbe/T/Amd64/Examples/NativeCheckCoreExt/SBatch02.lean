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
# `checkCoreExtMod` Amd64 Cert Batch `SBatch02` (slices `20..26`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCheckCoreExt

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Native.NativeCheckCoreExtFlat
open scoped LeanQbe.T

seg_cert! cert20 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice20 (hints := live) (ext := ext20)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert21 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice21 (hints := live) (ext := ext21)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert22 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice22 (hints := live) (ext := ext22)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert23 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice23 (hints := live) (ext := ext23)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert24 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice24 (hints := live) (ext := ext24)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert25 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice25 (hints := live) (ext := ext25)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert26 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice26 (hints := live) (ext := ext26)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Amd64.Examples.NativeCheckCoreExt
