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
# Coalesced Heavy Function Certs `Definition.FnG1` on SysV x64 (`3` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Definition

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatDefKittenCore
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Definition.inl.flat.f11
  (hints := Oracle.Amd64.Definition.hint_kissat_def_kitten_core)
  (ext := Oracle.Amd64.Definition.ext_kissat_def_kitten_core) (maxBound := 2048) (pruneExt := true)
end KissatDefKittenCore

namespace KissatDefKittenShrinkAndShuffle
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Definition.inl.flat.f13
  (hints := Oracle.Amd64.Definition.hint_kissat_def_kitten_shrink_and_shuffle)
  (ext := Oracle.Amd64.Definition.ext_kissat_def_kitten_shrink_and_shuffle) (maxBound := 2048)
  (pruneExt := true)
end KissatDefKittenShrinkAndShuffle

namespace KissatDefKittenExtractAndSolve
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Definition.inl.flat.f14
  (hints := Oracle.Amd64.Definition.hint_kissat_def_kitten_extract_and_solve)
  (ext := Oracle.Amd64.Definition.ext_kissat_def_kitten_extract_and_solve) (maxBound := 2048)
  (pruneExt := true)
end KissatDefKittenExtractAndSolve

end LeanQbe.T.Examples.Kissat.Build.Amd64.Definition
