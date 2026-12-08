/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.LratBytes.Build.Flat
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.LratBytesBounds

/-!
# `lratBytesModule` SysV x64 Staged Cert Shard S3 (`[6..8)`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.LratBytesS3

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.LratBytes.Build

open scoped LeanQbe.T in
seg_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean
  (lratBytesFlatMod.fns.drop 6) (hints := lratHints.drop 6) (ext := lratAllExt.drop 2)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true) (staged := true)

end LeanQbe.T.Amd64.LratBytesS3
