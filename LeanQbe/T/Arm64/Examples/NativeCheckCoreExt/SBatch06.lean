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
# `checkCoreExtMod` Arm64 Cert Batch `SBatch06` (slices `44..49`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCheckCoreExt

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Native.NativeCheckCoreExtFlat
open scoped LeanQbe.T

seg_cert! cert44 armTarget armLayout armLegalTarget armLabelClean
  fnSlice44 (hints := live) (ext := ext44)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert45 armTarget armLayout armLegalTarget armLabelClean
  fnSlice45 (hints := live) (ext := ext45)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert46 armTarget armLayout armLegalTarget armLabelClean
  fnSlice46 (hints := live) (ext := ext46)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert47 armTarget armLayout armLegalTarget armLabelClean
  fnSlice47 (hints := live) (ext := ext47)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert48 armTarget armLayout armLegalTarget armLabelClean
  fnSlice48 (hints := live) (ext := ext48)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert49 armTarget armLayout armLegalTarget armLabelClean
  fnSlice49 (hints := live) (ext := ext49)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Arm64.Examples.NativeCheckCoreExt
