module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Kitten
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Kitten

/-!
# Coalesced Heavy Function Certs `Kitten.FnG0` on AAPCS64 Arm64 (`10` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KittenInit
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Kitten.inl.flat.f2
  (hints := Oracle.Arm64.Kitten.hint_kitten_init) (ext := Oracle.Arm64.Kitten.ext_kitten_init)
  (maxBound := 2048) (pruneExt := true)
end KittenInit

namespace KittenAssign
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Kitten.inl.flat.f4
  (hints := Oracle.Arm64.Kitten.hint_kitten_assign) (ext := Oracle.Arm64.Kitten.ext_kitten_assign)
  (maxBound := 2048) (pruneExt := true)
end KittenAssign

namespace KittenAddClause
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Kitten.inl.flat.f5
  (hints := Oracle.Arm64.Kitten.hint_kitten_add_clause)
  (ext := Oracle.Arm64.Kitten.ext_kitten_add_clause) (maxBound := 2048) (pruneExt := true)
end KittenAddClause

namespace KittenPropagate
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Kitten.inl.flat.f8
  (hints := Oracle.Arm64.Kitten.hint_kitten_propagate)
  (ext := Oracle.Arm64.Kitten.ext_kitten_propagate) (maxBound := 2048) (pruneExt := true)
end KittenPropagate

namespace KittenAnalyzeClause
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Kitten.inl.flat.f9
  (hints := Oracle.Arm64.Kitten.hint_kitten_analyze_clause)
  (ext := Oracle.Arm64.Kitten.ext_kitten_analyze_clause) (maxBound := 2048) (pruneExt := true)
end KittenAnalyzeClause

namespace KittenAnalyze
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Kitten.inl.flat.f10
  (hints := Oracle.Arm64.Kitten.hint_kitten_analyze) (ext := Oracle.Arm64.Kitten.ext_kitten_analyze)
  (maxBound := 2048) (pruneExt := true)
end KittenAnalyze

namespace KittenComputeFailingCid
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Kitten.inl.flat.f12
  (hints := Oracle.Arm64.Kitten.hint_kitten_compute_failing_cid)
  (ext := Oracle.Arm64.Kitten.ext_kitten_compute_failing_cid) (maxBound := 2048) (pruneExt := true)
end KittenComputeFailingCid

namespace KittenSaveCoreToTop
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Kitten.inl.flat.f13
  (hints := Oracle.Arm64.Kitten.hint_kitten_save_core_to_top)
  (ext := Oracle.Arm64.Kitten.ext_kitten_save_core_to_top) (maxBound := 2048) (pruneExt := true)
end KittenSaveCoreToTop

namespace KittenSolve
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Kitten.inl.flat.f14
  (hints := Oracle.Arm64.Kitten.hint_kitten_solve) (ext := Oracle.Arm64.Kitten.ext_kitten_solve)
  (maxBound := 2048) (pruneExt := true)
end KittenSolve

namespace KittenFlipLiteral
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Kitten.inl.flat.f15
  (hints := Oracle.Arm64.Kitten.hint_kitten_flip_literal)
  (ext := Oracle.Arm64.Kitten.ext_kitten_flip_literal) (maxBound := 2048) (pruneExt := true)
end KittenFlipLiteral

end LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten
