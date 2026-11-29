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
# `ariscaModule` SysV x86-64 Certificate Slice S3 (`[31, 39)`, Driver part 1)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AriscaCertS3

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64
open scoped LeanQbe.T

seg_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean
  ((ariscaFlatMod.fns.drop 31).take 8)
  (hints := (Hints.hints.drop 31).take 8) (ext := Ext.extBefore 31)
  (chunkSize := 1) (maxDirs := 450) (maxBound := 2048) (pruneExt := true)
  (staged := true) (exclude := ["ar_ttsim", "ar_dcanon"])

end LeanQbe.T.Amd64.AriscaCertS3
