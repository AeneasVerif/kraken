module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Congruence
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Congruence

/-!
# Coalesced Heavy Function Certs `Congruence.FnG2` on AAPCS64 Arm64 (`3` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatCongruenceEvalGate
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Congruence.inl.flat.f23
  (hints := Oracle.Arm64.Congruence.hint_kissat_congruence_eval_gate)
  (ext := Oracle.Arm64.Congruence.ext_kissat_congruence_eval_gate) (maxBound := 2048)
  (pruneExt := true)
end KissatCongruenceEvalGate

namespace KissatCongruenceWorklistExtract
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Congruence.inl.flat.f24
  (hints := Oracle.Arm64.Congruence.hint_kissat_congruence_worklist_extract)
  (ext := Oracle.Arm64.Congruence.ext_kissat_congruence_worklist_extract) (maxBound := 2048)
  (pruneExt := true)
end KissatCongruenceWorklistExtract

namespace KissatCongruenceWorklistMerge
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Congruence.inl.flat.f25
  (hints := Oracle.Arm64.Congruence.hint_kissat_congruence_worklist_merge)
  (ext := Oracle.Arm64.Congruence.ext_kissat_congruence_worklist_merge) (maxBound := 2048)
  (pruneExt := true)
end KissatCongruenceWorklistMerge

end LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence
