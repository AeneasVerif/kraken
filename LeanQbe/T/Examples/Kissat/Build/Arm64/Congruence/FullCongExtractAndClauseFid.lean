module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Congruence
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Congruence

/-!
# Isolated Heavy Function Cert `Congruence.full_cong_extract_and_clause_fid` on AAPCS64 Arm64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.FullCongExtractAndClauseFid

open LeanQbe.T LeanQbe.T.Arm64
open scoped LeanQbe.T

fn_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Congruence.inl.flat.f14
  (hints :=
    LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_extract_and_clause_fid)
  (ext :=
    LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Congruence.ext_full_cong_extract_and_clause_fid)
  (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.FullCongExtractAndClauseFid
