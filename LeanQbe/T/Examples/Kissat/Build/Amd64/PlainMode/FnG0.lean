/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.PlainMode
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.PlainMode

/-!
# Coalesced Heavy Function Certs `PlainMode.FnG0` on SysV x64 (`6` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.PlainMode

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace DeduceUip
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.PlainMode.inl.flat.f32
  (hints := Oracle.Amd64.PlainMode.hint_kissat_plain_deduce_uip)
  (ext := Oracle.Amd64.PlainMode.ext_kissat_plain_deduce_uip)
  (maxBound := 2048) (pruneExt := true)
end DeduceUip

namespace Reduce
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.PlainMode.inl.flat.f33
  (hints := Oracle.Amd64.PlainMode.hint_kissat_plain_reduce)
  (ext := Oracle.Amd64.PlainMode.ext_kissat_plain_reduce)
  (maxBound := 2048) (pruneExt := true)
end Reduce

namespace LearnClause
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.PlainMode.inl.flat.f34
  (hints := Oracle.Amd64.PlainMode.hint_kissat_plain_learn_clause)
  (ext := Oracle.Amd64.PlainMode.ext_kissat_plain_learn_clause)
  (maxBound := 2048) (pruneExt := true)
end LearnClause

namespace AnalyzeReasons
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.PlainMode.inl.flat.f35
  (hints := Oracle.Amd64.PlainMode.hint_kissat_plain_analyze_reasons)
  (ext := Oracle.Amd64.PlainMode.ext_kissat_plain_analyze_reasons)
  (maxBound := 2048) (pruneExt := true)
end AnalyzeReasons

namespace AnalyzeFailed
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.PlainMode.inl.flat.f36
  (hints := Oracle.Amd64.PlainMode.hint_kissat_plain_analyze_failed)
  (ext := Oracle.Amd64.PlainMode.ext_kissat_plain_analyze_failed)
  (maxBound := 2048) (pruneExt := true)
end AnalyzeFailed

namespace Search
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.PlainMode.inl.flat.f40
  (hints := Oracle.Amd64.PlainMode.hint_kissat_plain_search)
  (ext := Oracle.Amd64.PlainMode.ext_kissat_plain_search)
  (maxBound := 2048) (pruneExt := true)
end Search

end LeanQbe.T.Examples.Kissat.Build.Amd64.PlainMode
