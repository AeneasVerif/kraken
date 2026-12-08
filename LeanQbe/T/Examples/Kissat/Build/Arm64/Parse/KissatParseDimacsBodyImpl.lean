module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Parse
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Parse

/-!
# Isolated Heavy Function Cert `Parse.kissat_parse_dimacs_body_impl` on AAPCS64 Arm64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Parse.KissatParseDimacsBodyImpl

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Parse.inl.flat.f3
  (hints := Oracle.Arm64.Parse.hint_kissat_parse_dimacs_body_impl)
  (ext := Oracle.Arm64.Parse.ext_kissat_parse_dimacs_body_impl) (maxBound := 2048)
  (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Arm64.Parse.KissatParseDimacsBodyImpl
