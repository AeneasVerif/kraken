module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Watch
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Watch

/-!
# Coalesced Heavy Function Certs `Watch.FnG0` on AAPCS64 Arm64 (`10` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Watch

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatVectorRadixSort
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Watch.inl.flat.f1
  (hints := Oracle.Arm64.Watch.hint_kissat_vector_radix_sort)
  (ext := Oracle.Arm64.Watch.ext_kissat_vector_radix_sort) (maxBound := 2048) (pruneExt := true)
end KissatVectorRadixSort

namespace KissatDefragVectorsImpl
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Watch.inl.flat.f2
  (hints := Oracle.Arm64.Watch.hint_kissat_defrag_vectors_impl)
  (ext := Oracle.Arm64.Watch.ext_kissat_defrag_vectors_impl) (maxBound := 2048) (pruneExt := true)
end KissatDefragVectorsImpl

namespace KissatPushWatchSlow
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Watch.inl.flat.f3
  (hints := Oracle.Arm64.Watch.hint_kissat_push_watch_slow)
  (ext := Oracle.Arm64.Watch.ext_kissat_push_watch_slow) (maxBound := 2048) (pruneExt := true)
end KissatPushWatchSlow

namespace KissatPushWatchImpl
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Watch.inl.flat.f4
  (hints := Oracle.Arm64.Watch.hint_kissat_push_watch_impl)
  (ext := Oracle.Arm64.Watch.ext_kissat_push_watch_impl) (maxBound := 2048) (pruneExt := true)
end KissatPushWatchImpl

namespace KissatPushWatch
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Watch.inl.flat.f6
  (hints := Oracle.Arm64.Watch.hint_kissat_push_watch)
  (ext := Oracle.Arm64.Watch.ext_kissat_push_watch) (maxBound := 2048) (pruneExt := true)
end KissatPushWatch

namespace KissatUnwatchLarge
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Watch.inl.flat.f8
  (hints := Oracle.Arm64.Watch.hint_kissat_unwatch_large)
  (ext := Oracle.Arm64.Watch.ext_kissat_unwatch_large) (maxBound := 2048) (pruneExt := true)
end KissatUnwatchLarge

namespace KissatDeleteBinary
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Watch.inl.flat.f11
  (hints := Oracle.Arm64.Watch.hint_kissat_delete_binary)
  (ext := Oracle.Arm64.Watch.ext_kissat_delete_binary) (maxBound := 2048) (pruneExt := true)
end KissatDeleteBinary

namespace KissatPrioritizeBinaries
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Watch.inl.flat.f12
  (hints := Oracle.Arm64.Watch.hint_kissat_prioritize_binaries)
  (ext := Oracle.Arm64.Watch.ext_kissat_prioritize_binaries) (maxBound := 2048) (pruneExt := true)
end KissatPrioritizeBinaries

namespace KissatSortBinaryWatches
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Watch.inl.flat.f13
  (hints := Oracle.Arm64.Watch.hint_kissat_sort_binary_watches)
  (ext := Oracle.Arm64.Watch.ext_kissat_sort_binary_watches) (maxBound := 2048) (pruneExt := true)
end KissatSortBinaryWatches

namespace KissatHasTernary
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Watch.inl.flat.f14
  (hints := Oracle.Arm64.Watch.hint_kissat_has_ternary)
  (ext := Oracle.Arm64.Watch.ext_kissat_has_ternary) (maxBound := 2048) (pruneExt := true)
end KissatHasTernary

end LeanQbe.T.Examples.Kissat.Build.Arm64.Watch
