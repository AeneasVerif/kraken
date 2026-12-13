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
# Convex Amd64 Cert Shard `S5` (`cert13a..cert14b`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.Convex

open LeanQbe.T LeanQbe.T.Amd64

open scoped LeanQbe.T in
seg_cert! cert13a x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice18 (hints := hints18) (ext := ext18)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

open scoped LeanQbe.T in
seg_cert! cert13b x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice19 (hints := hints19) (ext := ext19)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

open scoped LeanQbe.T in
seg_cert! cert14a x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice20 (hints := hints20) (ext := ext20)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

open scoped LeanQbe.T in
seg_cert! cert14b x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice21 (hints := hints21) (ext := ext21)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

end LeanQbe.T.Examples.NumOpt.Amd64.Convex
