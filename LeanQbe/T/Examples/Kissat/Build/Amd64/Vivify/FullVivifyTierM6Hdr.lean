module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Vivify
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Vivify

/-!
# Isolated Heavy Function Cert `Vivify.full_vivify_tier_m6_hdr` on SysV x64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Vivify.FullVivifyTierM6Hdr

open LeanQbe.T LeanQbe.T.Amd64
open scoped LeanQbe.T

fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Vivify.inl.flat.f26
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Vivify.hint_full_vivify_tier_m6_hdr)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Vivify.ext_full_vivify_tier_m6_hdr)
  (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Amd64.Vivify.FullVivifyTierM6Hdr
