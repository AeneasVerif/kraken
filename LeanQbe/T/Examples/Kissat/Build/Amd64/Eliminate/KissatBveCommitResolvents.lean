module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Eliminate
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Eliminate

/-!
# Isolated Heavy Function Cert `Eliminate.kissat_bve_commit_resolvents` on SysV x64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Eliminate.KissatBveCommitResolvents

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Eliminate.inl.flat.f5
  (hints := Oracle.Amd64.Eliminate.hint_kissat_bve_commit_resolvents)
  (ext := Oracle.Amd64.Eliminate.ext_kissat_bve_commit_resolvents) (maxBound := 2048)
  (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Amd64.Eliminate.KissatBveCommitResolvents
