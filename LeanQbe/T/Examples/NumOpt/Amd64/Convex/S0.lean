/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Flat
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Flat

/-!
# Convex Amd64 Cert Batch `S0` (`cert00..cert02`, `[0..20)`, `20` fns)

Exports `cert00` and `cert01` (`18` `iv64.h` primitives) reused verbatim by `Csc`,
`L0CardChecker`, `RashomonUq`, and `SpectralCond`, plus `cert02` (`[18..20)`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.Convex

open LeanQbe.T LeanQbe.T.Amd64
open scoped LeanQbe.T

seg_cert! cert00 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice0 (hints := live) (ext := ext0)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! cert01 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice1 (hints := live) (ext := ext1)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

seg_cert! cert02 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice2 (hints := live) (ext := ext2)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

end LeanQbe.T.Examples.NumOpt.Amd64.Convex
