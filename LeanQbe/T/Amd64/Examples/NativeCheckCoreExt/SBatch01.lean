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
# `checkCoreExtMod` Amd64 Cert Batch `SBatch01` (slices `13..19`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCheckCoreExt

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Native.NativeCheckCoreExtFlat
open scoped LeanQbe.T

seg_cert! cert13 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice13 (hints := live) (ext := ext13)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert14 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice14 (hints := live) (ext := ext14)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert15 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice15 (hints := live) (ext := ext15)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert16 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice16 (hints := live) (ext := ext16)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert17 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice17 (hints := live) (ext := ext17)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert18 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice18 (hints := live) (ext := ext18)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert19 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice19 (hints := live) (ext := ext19)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Amd64.Examples.NativeCheckCoreExt
