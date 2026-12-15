module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Sweep
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Sweep

/-!
# Coalesced Heavy Function Certs `Sweep.FnG1` on AAPCS64 Arm64 (`5` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatSweepSubstituteLiteral
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Sweep.inl.flat.f10
  (hints := Oracle.Arm64.Sweep.hint_kissat_sweep_substitute_literal)
  (ext := Oracle.Arm64.Sweep.ext_kissat_sweep_substitute_literal) (maxBound := 2048)
  (pruneExt := true)
end KissatSweepSubstituteLiteral

namespace KissatSweepEquivalenceClasses
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Sweep.inl.flat.f11
  (hints := Oracle.Arm64.Sweep.hint_kissat_sweep_equivalence_classes)
  (ext := Oracle.Arm64.Sweep.ext_kissat_sweep_equivalence_classes) (maxBound := 2048)
  (pruneExt := true)
end KissatSweepEquivalenceClasses

namespace KissatSweepVariable
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Sweep.inl.flat.f12
  (hints := Oracle.Arm64.Sweep.hint_kissat_sweep_variable)
  (ext := Oracle.Arm64.Sweep.ext_kissat_sweep_variable) (maxBound := 2048) (pruneExt := true)
end KissatSweepVariable

namespace KissatSweepCollectCandidates
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Sweep.inl.flat.f16
  (hints := Oracle.Arm64.Sweep.hint_kissat_sweep_collect_candidates)
  (ext := Oracle.Arm64.Sweep.ext_kissat_sweep_collect_candidates) (maxBound := 2048)
  (pruneExt := true)
end KissatSweepCollectCandidates

namespace KissatSweepVariables
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Sweep.inl.flat.f17
  (hints := Oracle.Arm64.Sweep.hint_kissat_sweep_variables)
  (ext := Oracle.Arm64.Sweep.ext_kissat_sweep_variables) (maxBound := 2048) (pruneExt := true)
end KissatSweepVariables

end LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep
