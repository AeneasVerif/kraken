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
# Isolated Heavy Function Cert `Congruence.kissat_cong_save_clear_bins` on AAPCS64 Arm64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongSaveClearBins

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Congruence.inl.flat.f36
  (hints := Oracle.Arm64.Congruence.hint_kissat_cong_save_clear_bins)
  (ext := Oracle.Arm64.Congruence.ext_kissat_cong_save_clear_bins) (maxBound := 2048)
  (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongSaveClearBins
