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
# `checkCoreExtMod` Amd64 Cert Batch `SBatch03` (slices `27..34`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCheckCoreExt

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Native.NativeCheckCoreExtFlat
open scoped LeanQbe.T

seg_cert! cert27 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice27 (hints := live) (ext := ext27)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert28 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice28 (hints := live) (ext := ext28)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert29 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice29 (hints := live) (ext := ext29)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert30 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice30 (hints := live) (ext := ext30)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert31 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice31 (hints := live) (ext := ext31)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert32 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice32 (hints := live) (ext := ext32)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert33 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice33 (hints := live) (ext := ext33)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert34 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice34 (hints := live) (ext := ext34)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Amd64.Examples.NativeCheckCoreExt
