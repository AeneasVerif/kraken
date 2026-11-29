module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Forward
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Forward

/-!
# Isolated Heavy Function Cert `Forward.full_dense_bin_roundtrip_fid` on AAPCS64 Arm64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Forward.FullDenseBinRoundtripFid

open LeanQbe.T LeanQbe.T.Arm64
open scoped LeanQbe.T

fn_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Forward.inl.flat.f2
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Forward.hint_full_dense_bin_roundtrip_fid)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Forward.ext_full_dense_bin_roundtrip_fid)
  (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Arm64.Forward.FullDenseBinRoundtripFid
