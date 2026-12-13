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
meta import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Bounds

/-!
# Convex Amd64 Cert Shard `S4` (`cert10..cert12`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.Convex

open LeanQbe.T LeanQbe.T.Amd64

open scoped LeanQbe.T in
seg_cert! cert10 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice14 (hints := hints14) (ext := ext14)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

open scoped LeanQbe.T in
seg_cert! cert11a x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice15 (hints := hints15) (ext := ext15)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

open scoped LeanQbe.T in
seg_cert! cert11b x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice16 (hints := hints16) (ext := ext16)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

open scoped LeanQbe.T in
seg_cert! cert12 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice17 (hints := hints17) (ext := ext17)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

end LeanQbe.T.Examples.NumOpt.Amd64.Convex
