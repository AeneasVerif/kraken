module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Backbone
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Backbone

/-!
# Isolated Heavy Function Cert `Backbone.kissat_keep_backbone_candidates` on AAPCS64 Arm64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Backbone.KissatKeepBackboneCandidates

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Backbone.inl.flat.f1
  (hints := Oracle.Arm64.Backbone.hint_kissat_keep_backbone_candidates)
  (ext := Oracle.Arm64.Backbone.ext_kissat_keep_backbone_candidates) (maxBound := 2048)
  (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Arm64.Backbone.KissatKeepBackboneCandidates
