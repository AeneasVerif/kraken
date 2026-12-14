/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Native.NativeCheckCoreExtFlat
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SBounds

/-!
# `checkCoreExtMod` Arm64 Cert Batch `SBatch07` (slices `50..59`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCheckCoreExt

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Native.NativeCheckCoreExtFlat
open scoped LeanQbe.T

seg_cert! cert50 armTarget armLayout armLegalTarget armLabelClean
  fnSlice50 (hints := live) (ext := ext50)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert51 armTarget armLayout armLegalTarget armLabelClean
  fnSlice51 (hints := live) (ext := ext51)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert52 armTarget armLayout armLegalTarget armLabelClean
  fnSlice52 (hints := live) (ext := ext52)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert53 armTarget armLayout armLegalTarget armLabelClean
  fnSlice53 (hints := live) (ext := ext53)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert54 armTarget armLayout armLegalTarget armLabelClean
  fnSlice54 (hints := live) (ext := ext54)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert55 armTarget armLayout armLegalTarget armLabelClean
  fnSlice55 (hints := live) (ext := ext55)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert56 armTarget armLayout armLegalTarget armLabelClean
  fnSlice56 (hints := live) (ext := ext56)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert57 armTarget armLayout armLegalTarget armLabelClean
  fnSlice57 (hints := live) (ext := ext57)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert58 armTarget armLayout armLegalTarget armLabelClean
  fnSlice58 (hints := live) (ext := ext58)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert59 armTarget armLayout armLegalTarget armLabelClean
  fnSlice59 (hints := live) (ext := ext59)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Arm64.Examples.NativeCheckCoreExt
