/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.NumOpt.Amd64.Csc.Flat
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.NumOpt.Amd64.Csc.Bounds

/-!
# CSC Amd64 Cert Shard `S0` (`certCsc0..certCsc3`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.Csc

open LeanQbe.T LeanQbe.T.Amd64

open scoped LeanQbe.T in
seg_cert! certCsc0 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice0 (hints := hints0) (ext := ext0)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

open scoped LeanQbe.T in
seg_cert! certCsc1 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice1 (hints := hints1) (ext := ext1)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

open scoped LeanQbe.T in
seg_cert! certCsc2 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice2 (hints := hints2) (ext := ext2)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

open scoped LeanQbe.T in
seg_cert! certCsc3 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice3 (hints := hints3) (ext := ext3)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

end LeanQbe.T.Examples.NumOpt.Amd64.Csc
