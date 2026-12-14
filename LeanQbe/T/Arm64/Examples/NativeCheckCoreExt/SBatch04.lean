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
# `checkCoreExtMod` Arm64 Cert Batch `SBatch04` (slices `34..39`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCheckCoreExt

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Native.NativeCheckCoreExtFlat
open scoped LeanQbe.T

seg_cert! cert34 armTarget armLayout armLegalTarget armLabelClean
  fnSlice34 (hints := live) (ext := ext34)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert35 armTarget armLayout armLegalTarget armLabelClean
  fnSlice35 (hints := live) (ext := ext35)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert36 armTarget armLayout armLegalTarget armLabelClean
  fnSlice36 (hints := live) (ext := ext36)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert37 armTarget armLayout armLegalTarget armLabelClean
  fnSlice37 (hints := live) (ext := ext37)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert38 armTarget armLayout armLegalTarget armLabelClean
  fnSlice38 (hints := live) (ext := ext38)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert39 armTarget armLayout armLegalTarget armLabelClean
  fnSlice39 (hints := live) (ext := ext39)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Arm64.Examples.NativeCheckCoreExt
