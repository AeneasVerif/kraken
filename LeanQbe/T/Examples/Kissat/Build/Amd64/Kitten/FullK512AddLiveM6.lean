module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Kitten
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Kitten

/-!
# Isolated Heavy Function Cert `Kitten.full_k512_add_live_m6` on SysV x64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Kitten.FullK512AddLiveM6

open LeanQbe.T LeanQbe.T.Amd64
open scoped LeanQbe.T

fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Kitten.inl.flat.f13
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Kitten.hint_full_k512_add_live_m6)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Kitten.ext_full_k512_add_live_m6)
  (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Amd64.Kitten.FullK512AddLiveM6
