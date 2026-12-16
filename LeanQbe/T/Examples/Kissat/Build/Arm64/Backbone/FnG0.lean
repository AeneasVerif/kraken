module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Backbone
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Backbone

/-!
# Coalesced Heavy Function Certs `Backbone.FnG0` on AAPCS64 Arm64 (`2` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Backbone

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatBackboneRound
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Backbone.inl.flat.f5
  (hints := Oracle.Arm64.Backbone.hint_kissat_backbone_round)
  (ext := Oracle.Arm64.Backbone.ext_kissat_backbone_round) (maxBound := 2048) (pruneExt := true)
end KissatBackboneRound

namespace KissatBinaryClausesBackbone
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Backbone.inl.flat.f6
  (hints := Oracle.Arm64.Backbone.hint_kissat_binary_clauses_backbone)
  (ext := Oracle.Arm64.Backbone.ext_kissat_binary_clauses_backbone) (maxBound := 2048)
  (pruneExt := true)
end KissatBinaryClausesBackbone

end LeanQbe.T.Examples.Kissat.Build.Arm64.Backbone
