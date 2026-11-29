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

/-!
# Isolated Heavy Function SysV x86-64 Cert `ar_sort_combine`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AriscaCertFnSortCombine

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.Hints
open scoped LeanQbe.T

fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean
  ariscaFlatMod.flat.f22
  (hints := hint_ar_sort_combine) (ext := ext_ar_sort_combine)
  (maxBound := 2048) (pruneExt := true) (staged := true)

end LeanQbe.T.Amd64.AriscaCertFnSortCombine
