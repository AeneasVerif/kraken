module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Gates
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Gates

/-!
# Coalesced Heavy Function Certs `Gates.FnG0` on SysV x64 (`5` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Gates

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatFindEquivalenceGateDir
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Gates.inl.flat.f0
  (hints := Oracle.Amd64.Gates.hint_kissat_find_equivalence_gate_dir)
  (ext := Oracle.Amd64.Gates.ext_kissat_find_equivalence_gate_dir) (maxBound := 2048)
  (pruneExt := true)
end KissatFindEquivalenceGateDir

namespace KissatEliminateVariableScore
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Gates.inl.flat.f1
  (hints := Oracle.Amd64.Gates.hint_kissat_eliminate_variable_score)
  (ext := Oracle.Amd64.Gates.ext_kissat_eliminate_variable_score) (maxBound := 2048)
  (pruneExt := true)
end KissatEliminateVariableScore

namespace KissatElimHeapPush
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Gates.inl.flat.f4
  (hints := Oracle.Amd64.Gates.hint_kissat_elim_heap_push)
  (ext := Oracle.Amd64.Gates.ext_kissat_elim_heap_push) (maxBound := 2048) (pruneExt := true)
end KissatElimHeapPush

namespace KissatFindAndGate
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Gates.inl.flat.f6
  (hints := Oracle.Amd64.Gates.hint_kissat_find_and_gate)
  (ext := Oracle.Amd64.Gates.ext_kissat_find_and_gate) (maxBound := 2048) (pruneExt := true)
end KissatFindAndGate

namespace KissatFindIteGateSide
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Gates.inl.flat.f9
  (hints := Oracle.Amd64.Gates.hint_kissat_find_ite_gate_side)
  (ext := Oracle.Amd64.Gates.ext_kissat_find_ite_gate_side) (maxBound := 2048) (pruneExt := true)
end KissatFindIteGateSide

end LeanQbe.T.Examples.Kissat.Build.Amd64.Gates
