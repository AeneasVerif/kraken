module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Backtrack
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Backtrack

/-!
# Isolated Heavy Function Cert `Backtrack.kissat_backtrack_after_conflict` on SysV x64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Backtrack.KissatBacktrackAfterConflict

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Backtrack.inl.flat.f6
  (hints := Oracle.Amd64.Backtrack.hint_kissat_backtrack_after_conflict)
  (ext := Oracle.Amd64.Backtrack.ext_kissat_backtrack_after_conflict) (maxBound := 2048)
  (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Amd64.Backtrack.KissatBacktrackAfterConflict
