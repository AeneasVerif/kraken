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
# Coalesced Heavy Function Certs `Congruence.FnG0` on AAPCS64 Arm64 (`10` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatCongruenceMerge
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Congruence.inl.flat.f1
  (hints := Oracle.Arm64.Congruence.hint_kissat_congruence_merge)
  (ext := Oracle.Arm64.Congruence.ext_kissat_congruence_merge) (maxBound := 2048) (pruneExt := true)
end KissatCongruenceMerge

namespace KissatCongruenceUnitFold
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Congruence.inl.flat.f3
  (hints := Oracle.Arm64.Congruence.hint_kissat_congruence_unit_fold)
  (ext := Oracle.Arm64.Congruence.ext_kissat_congruence_unit_fold) (maxBound := 2048)
  (pruneExt := true)
end KissatCongruenceUnitFold

namespace KissatCongruenceEquivFold
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Congruence.inl.flat.f5
  (hints := Oracle.Arm64.Congruence.hint_kissat_congruence_equiv_fold)
  (ext := Oracle.Arm64.Congruence.ext_kissat_congruence_equiv_fold) (maxBound := 2048)
  (pruneExt := true)
end KissatCongruenceEquivFold

namespace KissatCongruenceEvalEquiv
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Congruence.inl.flat.f6
  (hints := Oracle.Arm64.Congruence.hint_kissat_congruence_eval_equiv)
  (ext := Oracle.Arm64.Congruence.ext_kissat_congruence_eval_equiv) (maxBound := 2048)
  (pruneExt := true)
end KissatCongruenceEvalEquiv

namespace KissatCongruenceHasClauseK
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Congruence.inl.flat.f8
  (hints := Oracle.Arm64.Congruence.hint_kissat_congruence_has_clause_k)
  (ext := Oracle.Arm64.Congruence.ext_kissat_congruence_has_clause_k) (maxBound := 2048)
  (pruneExt := true)
end KissatCongruenceHasClauseK

namespace KissatCongruenceExtractXorK
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Congruence.inl.flat.f10
  (hints := Oracle.Arm64.Congruence.hint_kissat_congruence_extract_xor_k)
  (ext := Oracle.Arm64.Congruence.ext_kissat_congruence_extract_xor_k) (maxBound := 2048)
  (pruneExt := true)
end KissatCongruenceExtractXorK

namespace KissatCongruenceTryXorIte
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Congruence.inl.flat.f11
  (hints := Oracle.Arm64.Congruence.hint_kissat_congruence_try_xor_ite)
  (ext := Oracle.Arm64.Congruence.ext_kissat_congruence_try_xor_ite) (maxBound := 2048)
  (pruneExt := true)
end KissatCongruenceTryXorIte

namespace KissatCongruenceCountBinaries
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Congruence.inl.flat.f12
  (hints := Oracle.Arm64.Congruence.hint_kissat_congruence_count_binaries)
  (ext := Oracle.Arm64.Congruence.ext_kissat_congruence_count_binaries) (maxBound := 2048)
  (pruneExt := true)
end KissatCongruenceCountBinaries

namespace KissatCongruenceMatchBinary
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Congruence.inl.flat.f13
  (hints := Oracle.Arm64.Congruence.hint_kissat_congruence_match_binary)
  (ext := Oracle.Arm64.Congruence.ext_kissat_congruence_match_binary) (maxBound := 2048)
  (pruneExt := true)
end KissatCongruenceMatchBinary

namespace KissatCongruenceExtractBinaries
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Congruence.inl.flat.f16
  (hints := Oracle.Arm64.Congruence.hint_kissat_congruence_extract_binaries)
  (ext := Oracle.Arm64.Congruence.ext_kissat_congruence_extract_binaries) (maxBound := 2048)
  (pruneExt := true)
end KissatCongruenceExtractBinaries

end LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence
