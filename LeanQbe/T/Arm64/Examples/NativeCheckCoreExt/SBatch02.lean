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
# `checkCoreExtMod` Arm64 Cert Batch `SBatch02` (slices `18..25`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCheckCoreExt

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Native.NativeCheckCoreExtFlat
open scoped LeanQbe.T

seg_cert! cert18 armTarget armLayout armLegalTarget armLabelClean
  fnSlice18 (hints := live) (ext := ext18)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert19 armTarget armLayout armLegalTarget armLabelClean
  fnSlice19 (hints := live) (ext := ext19)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert20 armTarget armLayout armLegalTarget armLabelClean
  fnSlice20 (hints := live) (ext := ext20)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert21 armTarget armLayout armLegalTarget armLabelClean
  fnSlice21 (hints := live) (ext := ext21)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert22 armTarget armLayout armLegalTarget armLabelClean
  fnSlice22 (hints := live) (ext := ext22)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert23 armTarget armLayout armLegalTarget armLabelClean
  fnSlice23 (hints := live) (ext := ext23)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert24 armTarget armLayout armLegalTarget armLabelClean
  fnSlice24 (hints := live) (ext := ext24)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert25 armTarget armLayout armLegalTarget armLabelClean
  fnSlice25 (hints := live) (ext := ext25)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Arm64.Examples.NativeCheckCoreExt
