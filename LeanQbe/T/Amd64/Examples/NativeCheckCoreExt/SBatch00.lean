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
# `checkCoreExtMod` Amd64 Cert Batch `SBatch00` (slices `01..12`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCheckCoreExt

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Native.NativeCheckCoreExtFlat
open scoped LeanQbe.T

seg_cert! cert01 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice1 (hints := live) (ext := ext1)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert03 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice3 (hints := live) (ext := ext3)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert05 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice5 (hints := live) (ext := ext5)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert06 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice6 (hints := live) (ext := ext6)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert09 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice9 (hints := live) (ext := ext9)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert10 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice10 (hints := live) (ext := ext10)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert11 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice11 (hints := live) (ext := ext11)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert12 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice12 (hints := live) (ext := ext12)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Amd64.Examples.NativeCheckCoreExt
