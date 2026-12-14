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
# `checkCoreExtMod` Arm64 Cert Batch `SBatch03` (slices `26..33`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCheckCoreExt

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Native.NativeCheckCoreExtFlat
open scoped LeanQbe.T

seg_cert! cert26 armTarget armLayout armLegalTarget armLabelClean
  fnSlice26 (hints := live) (ext := ext26)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert27 armTarget armLayout armLegalTarget armLabelClean
  fnSlice27 (hints := live) (ext := ext27)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert28 armTarget armLayout armLegalTarget armLabelClean
  fnSlice28 (hints := live) (ext := ext28)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert29 armTarget armLayout armLegalTarget armLabelClean
  fnSlice29 (hints := live) (ext := ext29)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert30 armTarget armLayout armLegalTarget armLabelClean
  fnSlice30 (hints := live) (ext := ext30)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert31 armTarget armLayout armLegalTarget armLabelClean
  fnSlice31 (hints := live) (ext := ext31)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert32 armTarget armLayout armLegalTarget armLabelClean
  fnSlice32 (hints := live) (ext := ext32)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert33 armTarget armLayout armLegalTarget armLabelClean
  fnSlice33 (hints := live) (ext := ext33)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Arm64.Examples.NativeCheckCoreExt
