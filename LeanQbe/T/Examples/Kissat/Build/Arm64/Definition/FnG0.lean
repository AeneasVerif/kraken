module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Definition
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Definition

/-!
# Coalesced Heavy Function Certs `Definition.FnG0` on AAPCS64 Arm64 (`5` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Definition

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatDefCertifyUnit
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Definition.inl.flat.f0
  (hints := Oracle.Arm64.Definition.hint_kissat_def_certify_unit)
  (ext := Oracle.Arm64.Definition.ext_kissat_def_certify_unit) (maxBound := 2048) (pruneExt := true)
end KissatDefCertifyUnit

namespace KissatDefKittenPropagate
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Definition.inl.flat.f7
  (hints := Oracle.Arm64.Definition.hint_kissat_def_kitten_propagate)
  (ext := Oracle.Arm64.Definition.ext_kissat_def_kitten_propagate) (maxBound := 2048)
  (pruneExt := true)
end KissatDefKittenPropagate

namespace KissatDefKittenAnalyzeClause
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Definition.inl.flat.f8
  (hints := Oracle.Arm64.Definition.hint_kissat_def_kitten_analyze_clause)
  (ext := Oracle.Arm64.Definition.ext_kissat_def_kitten_analyze_clause) (maxBound := 2048)
  (pruneExt := true)
end KissatDefKittenAnalyzeClause

namespace KissatDefKittenAnalyze
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Definition.inl.flat.f9
  (hints := Oracle.Arm64.Definition.hint_kissat_def_kitten_analyze)
  (ext := Oracle.Arm64.Definition.ext_kissat_def_kitten_analyze) (maxBound := 2048)
  (pruneExt := true)
end KissatDefKittenAnalyze

namespace KissatDefKittenSolve
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Definition.inl.flat.f10
  (hints := Oracle.Arm64.Definition.hint_kissat_def_kitten_solve)
  (ext := Oracle.Arm64.Definition.ext_kissat_def_kitten_solve) (maxBound := 2048) (pruneExt := true)
end KissatDefKittenSolve

end LeanQbe.T.Examples.Kissat.Build.Arm64.Definition
