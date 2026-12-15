module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Definition
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Definition

/-!
# Coalesced Heavy Function Certs `Definition.FnG0` on SysV x64 (`5` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Definition

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatDefCertifyUnit
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Definition.inl.flat.f0
  (hints := Oracle.Amd64.Definition.hint_kissat_def_certify_unit)
  (ext := Oracle.Amd64.Definition.ext_kissat_def_certify_unit) (maxBound := 2048) (pruneExt := true)
end KissatDefCertifyUnit

namespace KissatDefKittenPropagate
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Definition.inl.flat.f7
  (hints := Oracle.Amd64.Definition.hint_kissat_def_kitten_propagate)
  (ext := Oracle.Amd64.Definition.ext_kissat_def_kitten_propagate) (maxBound := 2048)
  (pruneExt := true)
end KissatDefKittenPropagate

namespace KissatDefKittenAnalyzeClause
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Definition.inl.flat.f8
  (hints := Oracle.Amd64.Definition.hint_kissat_def_kitten_analyze_clause)
  (ext := Oracle.Amd64.Definition.ext_kissat_def_kitten_analyze_clause) (maxBound := 2048)
  (pruneExt := true)
end KissatDefKittenAnalyzeClause

namespace KissatDefKittenAnalyze
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Definition.inl.flat.f9
  (hints := Oracle.Amd64.Definition.hint_kissat_def_kitten_analyze)
  (ext := Oracle.Amd64.Definition.ext_kissat_def_kitten_analyze) (maxBound := 2048)
  (pruneExt := true)
end KissatDefKittenAnalyze

namespace KissatDefKittenSolve
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Definition.inl.flat.f10
  (hints := Oracle.Amd64.Definition.hint_kissat_def_kitten_solve)
  (ext := Oracle.Amd64.Definition.ext_kissat_def_kitten_solve) (maxBound := 2048) (pruneExt := true)
end KissatDefKittenSolve

end LeanQbe.T.Examples.Kissat.Build.Amd64.Definition
