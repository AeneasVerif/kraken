module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Dense
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dense

/-!
# Isolated Heavy Function Cert `Dense.kissat_enter_dense_mode_opts` on SysV x64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Dense.KissatEnterDenseModeOpts

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Dense.inl.flat.f1
  (hints := Oracle.Amd64.Dense.hint_kissat_enter_dense_mode_opts)
  (ext := Oracle.Amd64.Dense.ext_kissat_enter_dense_mode_opts) (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Amd64.Dense.KissatEnterDenseModeOpts
