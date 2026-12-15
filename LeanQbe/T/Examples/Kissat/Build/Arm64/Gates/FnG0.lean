module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Gates
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Gates

/-!
# Coalesced Heavy Function Certs `Gates.FnG0` on AAPCS64 Arm64 (`5` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Gates

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatFindEquivalenceGateDir
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Gates.inl.flat.f0
  (hints := Oracle.Arm64.Gates.hint_kissat_find_equivalence_gate_dir)
  (ext := Oracle.Arm64.Gates.ext_kissat_find_equivalence_gate_dir) (maxBound := 2048)
  (pruneExt := true)
end KissatFindEquivalenceGateDir

namespace KissatEliminateVariableScore
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Gates.inl.flat.f1
  (hints := Oracle.Arm64.Gates.hint_kissat_eliminate_variable_score)
  (ext := Oracle.Arm64.Gates.ext_kissat_eliminate_variable_score) (maxBound := 2048)
  (pruneExt := true)
end KissatEliminateVariableScore

namespace KissatElimHeapPush
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Gates.inl.flat.f4
  (hints := Oracle.Arm64.Gates.hint_kissat_elim_heap_push)
  (ext := Oracle.Arm64.Gates.ext_kissat_elim_heap_push) (maxBound := 2048) (pruneExt := true)
end KissatElimHeapPush

namespace KissatFindAndGate
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Gates.inl.flat.f6
  (hints := Oracle.Arm64.Gates.hint_kissat_find_and_gate)
  (ext := Oracle.Arm64.Gates.ext_kissat_find_and_gate) (maxBound := 2048) (pruneExt := true)
end KissatFindAndGate

namespace KissatFindIteGateSide
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Gates.inl.flat.f9
  (hints := Oracle.Arm64.Gates.hint_kissat_find_ite_gate_side)
  (ext := Oracle.Arm64.Gates.ext_kissat_find_ite_gate_side) (maxBound := 2048) (pruneExt := true)
end KissatFindIteGateSide

end LeanQbe.T.Examples.Kissat.Build.Arm64.Gates
