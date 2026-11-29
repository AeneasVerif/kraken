/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Arisca.Build.Flat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.Hints
meta import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.Ext

/-!
# `ariscaModule` AAPCS64 Arm64 Certificate Slice S4 (`[39, 45)`, Driver part 2)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.AriscaCertS4

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64
open scoped LeanQbe.T

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  (ariscaFlatMod.fns.drop 39)
  (hints := Hints.hints.drop 39) (ext := Ext.extBefore 39)
  (chunkSize := 1) (maxDirs := 450) (maxBound := 2048) (pruneExt := true)
  (staged := true) (exclude := ["ar_do_gate"])

end LeanQbe.T.Arm64.AriscaCertS4
