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
# `checkCoreExtMod` Arm64 Cert Batch `SBatch05` (slices `40..43`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCheckCoreExt

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Native.NativeCheckCoreExtFlat
open scoped LeanQbe.T

seg_cert! cert40 armTarget armLayout armLegalTarget armLabelClean
  fnSlice40 (hints := live) (ext := ext40)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert41 armTarget armLayout armLegalTarget armLabelClean
  fnSlice41 (hints := live) (ext := ext41)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert42 armTarget armLayout armLegalTarget armLabelClean
  fnSlice42 (hints := live) (ext := ext42)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert43 armTarget armLayout armLegalTarget armLabelClean
  fnSlice43 (hints := live) (ext := ext43)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Arm64.Examples.NativeCheckCoreExt
