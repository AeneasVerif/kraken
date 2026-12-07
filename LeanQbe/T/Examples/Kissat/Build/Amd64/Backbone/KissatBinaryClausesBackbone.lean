module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Backbone
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Backbone

/-!
# Isolated Heavy Function Cert `Backbone.kissat_binary_clauses_backbone` on SysV x64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Backbone.KissatBinaryClausesBackbone

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Backbone.inl.flat.f6
  (hints := Oracle.Amd64.Backbone.hint_kissat_binary_clauses_backbone)
  (ext := Oracle.Amd64.Backbone.ext_kissat_binary_clauses_backbone) (maxBound := 2048)
  (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Amd64.Backbone.KissatBinaryClausesBackbone
