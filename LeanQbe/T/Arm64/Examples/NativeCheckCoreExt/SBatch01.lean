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
# `checkCoreExtMod` Arm64 Cert Batch `SBatch01` (slices `12..17`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCheckCoreExt

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Native.NativeCheckCoreExtFlat
open scoped LeanQbe.T

seg_cert! cert12 armTarget armLayout armLegalTarget armLabelClean
  fnSlice12 (hints := live) (ext := ext12)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert13 armTarget armLayout armLegalTarget armLabelClean
  fnSlice13 (hints := live) (ext := ext13)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert14 armTarget armLayout armLegalTarget armLabelClean
  fnSlice14 (hints := hints14) (ext := ext14)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert15 armTarget armLayout armLegalTarget armLabelClean
  fnSlice15 (hints := live) (ext := ext15)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert16 armTarget armLayout armLegalTarget armLabelClean
  fnSlice16 (hints := live) (ext := ext16)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert17 armTarget armLayout armLegalTarget armLabelClean
  fnSlice17 (hints := live) (ext := ext17)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Arm64.Examples.NativeCheckCoreExt
