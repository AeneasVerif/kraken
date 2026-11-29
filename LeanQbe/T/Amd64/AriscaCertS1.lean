/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Arisca.Build.Flat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.Hints
meta import LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.Ext

/-!
# `ariscaModule` SysV x86-64 Certificate Slice S1 (`[15, 25)`, Poly part 1)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AriscaCertS1

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64
open scoped LeanQbe.T

seg_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean
  ((ariscaFlatMod.fns.drop 15).take 10)
  (hints := (Hints.hints.drop 15).take 10) (ext := Ext.extBefore 15)
  (chunkSize := 1) (maxDirs := 450) (maxBound := 2048) (pruneExt := true)
  (staged := true) (exclude := ["ar_sort_combine"])

end LeanQbe.T.Amd64.AriscaCertS1
