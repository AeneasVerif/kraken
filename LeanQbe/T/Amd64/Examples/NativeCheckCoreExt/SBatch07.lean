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
# `checkCoreExtMod` Amd64 Cert Batch `SBatch07` (slices `50..59`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCheckCoreExt

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Native.NativeCheckCoreExtFlat
open scoped LeanQbe.T

seg_cert! cert50 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice50 (hints := live) (ext := ext50)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert51 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice51 (hints := live) (ext := ext51)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert52 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice52 (hints := live) (ext := ext52)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert53 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice53 (hints := live) (ext := ext53)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert54 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice54 (hints := live) (ext := ext54)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert55 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice55 (hints := live) (ext := ext55)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert56 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice56 (hints := live) (ext := ext56)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert57 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice57 (hints := live) (ext := ext57)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert58 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice58 (hints := live) (ext := ext58)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert59 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice59 (hints := live) (ext := ext59)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Amd64.Examples.NativeCheckCoreExt
