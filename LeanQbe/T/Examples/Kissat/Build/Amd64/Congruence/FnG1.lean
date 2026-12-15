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
# Coalesced Heavy Function Certs `Congruence.FnG1` on SysV x64 (`6` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatCongruenceFindUnitsEquivs
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Congruence.inl.flat.f17
  (hints := Oracle.Amd64.Congruence.hint_kissat_congruence_find_units_equivs)
  (ext := Oracle.Amd64.Congruence.ext_kissat_congruence_find_units_equivs) (maxBound := 2048)
  (pruneExt := true)
end KissatCongruenceFindUnitsEquivs

namespace KissatCongruenceExtractAndClause
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Congruence.inl.flat.f18
  (hints := Oracle.Amd64.Congruence.hint_kissat_congruence_extract_and_clause)
  (ext := Oracle.Amd64.Congruence.ext_kissat_congruence_extract_and_clause) (maxBound := 2048)
  (pruneExt := true)
end KissatCongruenceExtractAndClause

namespace KissatCongruenceExtractGates
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Congruence.inl.flat.f19
  (hints := Oracle.Amd64.Congruence.hint_kissat_congruence_extract_gates)
  (ext := Oracle.Amd64.Congruence.ext_kissat_congruence_extract_gates) (maxBound := 2048)
  (pruneExt := true)
end KissatCongruenceExtractGates

namespace KissatCongruenceMatchAnd
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Congruence.inl.flat.f20
  (hints := Oracle.Amd64.Congruence.hint_kissat_congruence_match_and)
  (ext := Oracle.Amd64.Congruence.ext_kissat_congruence_match_and) (maxBound := 2048)
  (pruneExt := true)
end KissatCongruenceMatchAnd

namespace KissatCongruenceMatchXor
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Congruence.inl.flat.f21
  (hints := Oracle.Amd64.Congruence.hint_kissat_congruence_match_xor)
  (ext := Oracle.Amd64.Congruence.ext_kissat_congruence_match_xor) (maxBound := 2048)
  (pruneExt := true)
end KissatCongruenceMatchXor

namespace KissatCongruenceHtRemove
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Congruence.inl.flat.f22
  (hints := Oracle.Amd64.Congruence.hint_kissat_congruence_ht_remove)
  (ext := Oracle.Amd64.Congruence.ext_kissat_congruence_ht_remove) (maxBound := 2048)
  (pruneExt := true)
end KissatCongruenceHtRemove

end LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence
