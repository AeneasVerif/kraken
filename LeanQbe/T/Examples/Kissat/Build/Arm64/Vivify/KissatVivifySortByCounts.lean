module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Vivify
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Vivify

/-!
# Isolated Heavy Function Cert `Vivify.kissat_vivify_sort_by_counts` on AAPCS64 Arm64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifySortByCounts

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Vivify.inl.flat.f14
  (hints := Oracle.Arm64.Vivify.hint_kissat_vivify_sort_by_counts)
  (ext := Oracle.Arm64.Vivify.ext_kissat_vivify_sort_by_counts) (maxBound := 2048)
  (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifySortByCounts
