module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Dense
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Dense

/-!
# Isolated Heavy Function Cert `Dense.kissat_dense_propagate_literal` on AAPCS64 Arm64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Dense.KissatDensePropagateLiteral

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Dense.inl.flat.f7
  (hints := Oracle.Arm64.Dense.hint_kissat_dense_propagate_literal)
  (ext := Oracle.Arm64.Dense.ext_kissat_dense_propagate_literal) (maxBound := 2048)
  (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Arm64.Dense.KissatDensePropagateLiteral
