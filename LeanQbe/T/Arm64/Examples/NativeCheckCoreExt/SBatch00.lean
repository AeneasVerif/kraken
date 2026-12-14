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
# `checkCoreExtMod` Arm64 Cert Batch `SBatch00` (slices `00..11`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCheckCoreExt

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Native.NativeCheckCoreExtFlat
open scoped LeanQbe.T

seg_cert! cert00 armTarget armLayout armLegalTarget armLabelClean
  fnSlice0 (hints := live) (ext := ext0)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert01 armTarget armLayout armLegalTarget armLabelClean
  fnSlice1 (hints := live) (ext := ext1)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert02 armTarget armLayout armLegalTarget armLabelClean
  fnSlice2 (hints := live) (ext := ext2)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert03 armTarget armLayout armLegalTarget armLabelClean
  fnSlice3 (hints := live) (ext := ext3)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert05 armTarget armLayout armLegalTarget armLabelClean
  fnSlice5 (hints := live) (ext := ext5)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert06 armTarget armLayout armLegalTarget armLabelClean
  fnSlice6 (hints := live) (ext := ext6)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert07 armTarget armLayout armLegalTarget armLabelClean
  fnSlice7 (hints := live) (ext := ext7)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert08 armTarget armLayout armLegalTarget armLabelClean
  fnSlice8 (hints := live) (ext := ext8)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert09 armTarget armLayout armLegalTarget armLabelClean
  fnSlice9 (hints := live) (ext := ext9)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert10 armTarget armLayout armLegalTarget armLabelClean
  fnSlice10 (hints := live) (ext := ext10)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

seg_cert! cert11 armTarget armLayout armLegalTarget armLabelClean
  fnSlice11 (hints := live) (ext := ext11)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Arm64.Examples.NativeCheckCoreExt
