module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Substitute
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Substitute

/-!
# Coalesced Heavy Function Certs `Substitute.FnG0` on AAPCS64 Arm64 (`3` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Substitute

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatDetermineRepresentatives
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Substitute.inl.flat.f1
  (hints := Oracle.Arm64.Substitute.hint_kissat_determine_representatives)
  (ext := Oracle.Arm64.Substitute.ext_kissat_determine_representatives) (maxBound := 2048)
  (pruneExt := true)
end KissatDetermineRepresentatives

namespace KissatSubstituteBinaries
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Substitute.inl.flat.f3
  (hints := Oracle.Arm64.Substitute.hint_kissat_substitute_binaries)
  (ext := Oracle.Arm64.Substitute.ext_kissat_substitute_binaries) (maxBound := 2048)
  (pruneExt := true)
end KissatSubstituteBinaries

namespace KissatSubstituteClauses
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Substitute.inl.flat.f4
  (hints := Oracle.Arm64.Substitute.hint_kissat_substitute_clauses)
  (ext := Oracle.Arm64.Substitute.ext_kissat_substitute_clauses) (maxBound := 2048)
  (pruneExt := true)
end KissatSubstituteClauses

end LeanQbe.T.Examples.Kissat.Build.Arm64.Substitute
