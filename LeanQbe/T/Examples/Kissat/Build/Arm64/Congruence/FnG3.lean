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
# Coalesced Heavy Function Certs `Congruence.FnG3` on AAPCS64 Arm64 (`8` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatCongruenceU64Sort
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Congruence.inl.flat.f30
  (hints := Oracle.Arm64.Congruence.hint_kissat_congruence_u64_sort)
  (ext := Oracle.Arm64.Congruence.ext_kissat_congruence_u64_sort) (maxBound := 2048)
  (pruneExt := true)
end KissatCongruenceU64Sort

namespace KissatCongruenceCopyCondbin
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Congruence.inl.flat.f32
  (hints := Oracle.Arm64.Congruence.hint_kissat_congruence_copy_condbin)
  (ext := Oracle.Arm64.Congruence.ext_kissat_congruence_copy_condbin) (maxBound := 2048)
  (pruneExt := true)
end KissatCongruenceCopyCondbin

namespace KissatCongruenceExtractCondeq
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Congruence.inl.flat.f33
  (hints := Oracle.Arm64.Congruence.hint_kissat_congruence_extract_condeq)
  (ext := Oracle.Arm64.Congruence.ext_kissat_congruence_extract_condeq) (maxBound := 2048)
  (pruneExt := true)
end KissatCongruenceExtractCondeq

namespace KissatCongruenceMergeCondeq
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Congruence.inl.flat.f34
  (hints := Oracle.Arm64.Congruence.hint_kissat_congruence_merge_condeq)
  (ext := Oracle.Arm64.Congruence.ext_kissat_congruence_merge_condeq) (maxBound := 2048)
  (pruneExt := true)
end KissatCongruenceMergeCondeq

namespace KissatCongruenceExtractItes
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Congruence.inl.flat.f35
  (hints := Oracle.Arm64.Congruence.hint_kissat_congruence_extract_ites)
  (ext := Oracle.Arm64.Congruence.ext_kissat_congruence_extract_ites) (maxBound := 2048)
  (pruneExt := true)
end KissatCongruenceExtractItes

namespace KissatCongSaveClearBins
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Congruence.inl.flat.f36
  (hints := Oracle.Arm64.Congruence.hint_kissat_cong_save_clear_bins)
  (ext := Oracle.Arm64.Congruence.ext_kissat_cong_save_clear_bins) (maxBound := 2048)
  (pruneExt := true)
end KissatCongSaveClearBins

namespace KissatCongRestoreBins
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Congruence.inl.flat.f37
  (hints := Oracle.Arm64.Congruence.hint_kissat_cong_restore_bins)
  (ext := Oracle.Arm64.Congruence.ext_kissat_cong_restore_bins) (maxBound := 2048)
  (pruneExt := true)
end KissatCongRestoreBins

namespace KissatCongruence
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Congruence.inl.flat.f38
  (hints := Oracle.Arm64.Congruence.hint_kissat_congruence)
  (ext := Oracle.Arm64.Congruence.ext_kissat_congruence) (maxBound := 2048) (pruneExt := true)
end KissatCongruence

end LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence
