module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Congruence
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Congruence

/-!
# Coalesced Heavy Function Certs `Congruence.FnG2` on SysV x64 (`3` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatCongruenceEvalGate
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Congruence.inl.flat.f23
  (hints := Oracle.Amd64.Congruence.hint_kissat_congruence_eval_gate)
  (ext := Oracle.Amd64.Congruence.ext_kissat_congruence_eval_gate) (maxBound := 2048)
  (pruneExt := true)
end KissatCongruenceEvalGate

namespace KissatCongruenceWorklistExtract
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Congruence.inl.flat.f24
  (hints := Oracle.Amd64.Congruence.hint_kissat_congruence_worklist_extract)
  (ext := Oracle.Amd64.Congruence.ext_kissat_congruence_worklist_extract) (maxBound := 2048)
  (pruneExt := true)
end KissatCongruenceWorklistExtract

namespace KissatCongruenceWorklistMerge
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Congruence.inl.flat.f25
  (hints := Oracle.Amd64.Congruence.hint_kissat_congruence_worklist_merge)
  (ext := Oracle.Amd64.Congruence.ext_kissat_congruence_worklist_merge) (maxBound := 2048)
  (pruneExt := true)
end KissatCongruenceWorklistMerge

end LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence
