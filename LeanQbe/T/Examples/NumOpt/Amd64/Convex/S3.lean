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
# Convex Amd64 Cert Shard `S3` (`cert05b`, `cert06c..09`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.Convex

open LeanQbe.T LeanQbe.T.Amd64

open scoped LeanQbe.T in
seg_cert! cert05b x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice7 (hints := hints7) (ext := ext7)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

open scoped LeanQbe.T in
seg_cert! cert06c x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice10 (hints := hints10) (ext := ext10)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

open scoped LeanQbe.T in
seg_cert! cert07 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice11 (hints := hints11) (ext := ext11)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

open scoped LeanQbe.T in
seg_cert! cert08 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice12 (hints := hints12) (ext := ext12)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

open scoped LeanQbe.T in
seg_cert! cert09 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice13 (hints := hints13) (ext := ext13)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

end LeanQbe.T.Examples.NumOpt.Amd64.Convex
