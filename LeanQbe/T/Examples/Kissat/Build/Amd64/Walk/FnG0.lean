module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Walk
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Walk

/-!
# Coalesced Heavy Function Certs `Walk.FnG0` on SysV x64 (`8` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Walk

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatWalkEnterDense
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Walk.inl.flat.f0
  (hints := Oracle.Amd64.Walk.hint_kissat_walk_enter_dense)
  (ext := Oracle.Amd64.Walk.ext_kissat_walk_enter_dense) (maxBound := 2048) (pruneExt := true)
end KissatWalkEnterDense

namespace KissatWalkCollectClauses
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Walk.inl.flat.f4
  (hints := Oracle.Amd64.Walk.hint_kissat_walk_collect_clauses)
  (ext := Oracle.Amd64.Walk.ext_kissat_walk_collect_clauses) (maxBound := 2048) (pruneExt := true)
end KissatWalkCollectClauses

namespace KissatWalkConnectOccurrences
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Walk.inl.flat.f5
  (hints := Oracle.Amd64.Walk.hint_kissat_walk_connect_occurrences)
  (ext := Oracle.Amd64.Walk.ext_kissat_walk_connect_occurrences) (maxBound := 2048)
  (pruneExt := true)
end KissatWalkConnectOccurrences

namespace KissatWalkPickLiteral
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Walk.inl.flat.f7
  (hints := Oracle.Amd64.Walk.hint_kissat_walk_pick_literal)
  (ext := Oracle.Amd64.Walk.ext_kissat_walk_pick_literal) (maxBound := 2048) (pruneExt := true)
end KissatWalkPickLiteral

namespace KissatWalkFlipLiteral
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Walk.inl.flat.f8
  (hints := Oracle.Amd64.Walk.hint_kissat_walk_flip_literal)
  (ext := Oracle.Amd64.Walk.ext_kissat_walk_flip_literal) (maxBound := 2048) (pruneExt := true)
end KissatWalkFlipLiteral

namespace KissatWalkRun
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Walk.inl.flat.f10
  (hints := Oracle.Amd64.Walk.hint_kissat_walk_run) (ext := Oracle.Amd64.Walk.ext_kissat_walk_run)
  (maxBound := 2048) (pruneExt := true)
end KissatWalkRun

namespace KissatWarmup
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Walk.inl.flat.f11
  (hints := Oracle.Amd64.Walk.hint_kissat_warmup) (ext := Oracle.Amd64.Walk.ext_kissat_warmup)
  (maxBound := 2048) (pruneExt := true)
end KissatWarmup

namespace KissatRephase
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Walk.inl.flat.f13
  (hints := Oracle.Amd64.Walk.hint_kissat_rephase) (ext := Oracle.Amd64.Walk.ext_kissat_rephase)
  (maxBound := 2048) (pruneExt := true)
end KissatRephase

end LeanQbe.T.Examples.Kissat.Build.Amd64.Walk
