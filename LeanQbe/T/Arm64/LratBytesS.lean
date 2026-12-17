/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.LratBytes.Build.Flat
public import LeanQbe.T.Arm64.LratBytesOracle
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.LratBytesOracle
meta import LeanQbe.T.Arm64.LratBytesBounds

/-!
# `lratBytesModule` AArch64 Staged Cert Shards (`cert0..cert3`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.LratBytesS

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.LratBytes.Build
open scoped LeanQbe.T

seg_cert! cert0 armTarget armLayout armLegalTarget armLabelClean
  (lratBytesFlatMod.fns.take 4) (hints := LratBytesOracle.hints.take 4) (ext := [])
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true) (staged := true)

fn_cert! cert1 armTarget armLayout armLegalTarget armLabelClean
  lratBytesFlatMod.flat.f4 (hints := LratBytesOracle.hint_lb_rat_check) (ext := lratAllExt.drop 4)
  (maxBound := 2048) (pruneExt := true) (staged := true)

fn_cert! cert2 armTarget armLayout armLegalTarget armLabelClean
  lratBytesFlatMod.flat.f5 (hints := LratBytesOracle.hint_lb_rup_check) (ext := lratAllExt.drop 3)
  (maxBound := 2048) (pruneExt := true) (staged := true)

seg_cert! cert3 armTarget armLayout armLegalTarget armLabelClean
  (lratBytesFlatMod.fns.drop 6) (hints := LratBytesOracle.hints.drop 6) (ext := lratAllExt.drop 2)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true) (staged := true)

end LeanQbe.T.Arm64.LratBytesS
