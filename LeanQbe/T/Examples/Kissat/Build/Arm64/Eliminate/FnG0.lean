module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Eliminate
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Eliminate

/-!
# Coalesced Heavy Function Certs `Eliminate.FnG0` on AAPCS64 Arm64 (`6` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatGenerateResolventPairLit
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Eliminate.inl.flat.f1
  (hints := Oracle.Arm64.Eliminate.hint_kissat_generate_resolvent_pair_lit)
  (ext := Oracle.Arm64.Eliminate.ext_kissat_generate_resolvent_pair_lit) (maxBound := 2048)
  (pruneExt := true)
end KissatGenerateResolventPairLit

namespace KissatBveFlushUnitsWhileConnected
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Eliminate.inl.flat.f2
  (hints := Oracle.Arm64.Eliminate.hint_kissat_bve_flush_units_while_connected)
  (ext := Oracle.Arm64.Eliminate.ext_kissat_bve_flush_units_while_connected) (maxBound := 2048)
  (pruneExt := true)
end KissatBveFlushUnitsWhileConnected

namespace KissatBveCollectOccurrences
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Eliminate.inl.flat.f3
  (hints := Oracle.Arm64.Eliminate.hint_kissat_bve_collect_occurrences)
  (ext := Oracle.Arm64.Eliminate.ext_kissat_bve_collect_occurrences) (maxBound := 2048)
  (pruneExt := true)
end KissatBveCollectOccurrences

namespace KissatBveWeakenClauses
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Eliminate.inl.flat.f4
  (hints := Oracle.Arm64.Eliminate.hint_kissat_bve_weaken_clauses)
  (ext := Oracle.Arm64.Eliminate.ext_kissat_bve_weaken_clauses) (maxBound := 2048)
  (pruneExt := true)
end KissatBveWeakenClauses

namespace KissatBveCommitResolvents
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Eliminate.inl.flat.f5
  (hints := Oracle.Arm64.Eliminate.hint_kissat_bve_commit_resolvents)
  (ext := Oracle.Arm64.Eliminate.ext_kissat_bve_commit_resolvents) (maxBound := 2048)
  (pruneExt := true)
end KissatBveCommitResolvents

namespace KissatBveWeakenUnit
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Eliminate.inl.flat.f7
  (hints := Oracle.Arm64.Eliminate.hint_kissat_bve_weaken_unit)
  (ext := Oracle.Arm64.Eliminate.ext_kissat_bve_weaken_unit) (maxBound := 2048) (pruneExt := true)
end KissatBveWeakenUnit

end LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate
