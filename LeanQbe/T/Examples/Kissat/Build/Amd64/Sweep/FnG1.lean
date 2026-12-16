module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Sweep
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Sweep

/-!
# Coalesced Heavy Function Certs `Sweep.FnG1` on SysV x64 (`5` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Sweep

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatSweepSubstituteLiteral
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Sweep.inl.flat.f10
  (hints := Oracle.Amd64.Sweep.hint_kissat_sweep_substitute_literal)
  (ext := Oracle.Amd64.Sweep.ext_kissat_sweep_substitute_literal) (maxBound := 2048)
  (pruneExt := true)
end KissatSweepSubstituteLiteral

namespace KissatSweepEquivalenceClasses
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Sweep.inl.flat.f11
  (hints := Oracle.Amd64.Sweep.hint_kissat_sweep_equivalence_classes)
  (ext := Oracle.Amd64.Sweep.ext_kissat_sweep_equivalence_classes) (maxBound := 2048)
  (pruneExt := true)
end KissatSweepEquivalenceClasses

namespace KissatSweepVariable
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Sweep.inl.flat.f12
  (hints := Oracle.Amd64.Sweep.hint_kissat_sweep_variable)
  (ext := Oracle.Amd64.Sweep.ext_kissat_sweep_variable) (maxBound := 2048) (pruneExt := true)
end KissatSweepVariable

namespace KissatSweepCollectCandidates
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Sweep.inl.flat.f16
  (hints := Oracle.Amd64.Sweep.hint_kissat_sweep_collect_candidates)
  (ext := Oracle.Amd64.Sweep.ext_kissat_sweep_collect_candidates) (maxBound := 2048)
  (pruneExt := true)
end KissatSweepCollectCandidates

namespace KissatSweepVariables
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Sweep.inl.flat.f17
  (hints := Oracle.Amd64.Sweep.hint_kissat_sweep_variables)
  (ext := Oracle.Amd64.Sweep.ext_kissat_sweep_variables) (maxBound := 2048) (pruneExt := true)
end KissatSweepVariables

end LeanQbe.T.Examples.Kissat.Build.Amd64.Sweep
