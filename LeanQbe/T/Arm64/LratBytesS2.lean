/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.LratBytes.Build.Flat
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.LratBytesBounds

/-!
# `lratBytesModule` AArch64 Staged Cert Shard S2 (`lb_rup_check`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.LratBytesS2

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.LratBytes.Build

open scoped LeanQbe.T in
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean
  lratBytesFlatMod.flat.f5 (hints := (lratHints.drop 5).headD {}) (ext := lratAllExt.drop 3)
  (maxBound := 2048) (pruneExt := true) (staged := true)

end LeanQbe.T.Arm64.LratBytesS2
