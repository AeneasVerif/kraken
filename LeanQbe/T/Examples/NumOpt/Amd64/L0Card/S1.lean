/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.NumOpt.Amd64.L0Card.Flat
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0Card.Bounds

/-!
# L0Card Amd64 Cert Shard `S1` (`certCard4..certCard7`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0Card

open LeanQbe.T LeanQbe.T.Amd64

open scoped LeanQbe.T in
seg_cert! certCard4 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice4 (hints := hints4) (ext := ext4)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

open scoped LeanQbe.T in
seg_cert! certCard5 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice5 (hints := hints5) (ext := ext5)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

open scoped LeanQbe.T in
seg_cert! certCard6 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice6 (hints := hints6) (ext := ext6)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

open scoped LeanQbe.T in
seg_cert! certCard7 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice7 (hints := hints7) (ext := ext7)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

end LeanQbe.T.Examples.NumOpt.Amd64.L0Card
