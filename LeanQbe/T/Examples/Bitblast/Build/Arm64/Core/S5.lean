/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Bitblast.Build.Flat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core

/-!
# Bitblast Core Certificate Shard 5/6 (`Bitblast.Build.Arm64.Core.S5`, fns `[55, 63)`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Arm64.Core.S5

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Bitblast.Build
open scoped LeanQbe.T

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  ((LeanQbe.T.Examples.Bitblast.Build.bitblastFlatMod.fns.drop 55).take 8)
  (hints := (LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hints.drop 55).take 8)
  (ext := LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.allExt)
  (chunkSize := 1) (maxDirs := 600) (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Examples.Bitblast.Build.Arm64.Core.S5
