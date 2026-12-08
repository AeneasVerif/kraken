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
# `lratBytesModule` SysV x64 Staged Cert Shard S1 (`lb_rat_check`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.LratBytesS1

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.LratBytes.Build

open scoped LeanQbe.T in
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean
  lratBytesFlatMod.flat.f4 (hints := (lratHints.drop 4).headD {}) (ext := lratAllExt.drop 4)
  (maxBound := 2048) (pruneExt := true) (staged := true)

end LeanQbe.T.Amd64.LratBytesS1
