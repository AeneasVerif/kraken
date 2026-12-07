module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Collect
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Collect

/-!
# Isolated Heavy Function Cert `Collect.kissat_flush_binary_watches_impl` on SysV x64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Collect.KissatFlushBinaryWatchesImpl

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Collect.inl.flat.f8
  (hints := Oracle.Amd64.Collect.hint_kissat_flush_binary_watches_impl)
  (ext := Oracle.Amd64.Collect.ext_kissat_flush_binary_watches_impl) (maxBound := 2048)
  (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Amd64.Collect.KissatFlushBinaryWatchesImpl
