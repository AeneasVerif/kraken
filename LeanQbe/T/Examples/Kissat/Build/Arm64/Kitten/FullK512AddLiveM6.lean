module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Kitten
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Kitten

/-!
# Isolated Heavy Function Cert `Kitten.full_k512_add_live_m6` on AAPCS64 Arm64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.FullK512AddLiveM6

open LeanQbe.T LeanQbe.T.Arm64
open scoped LeanQbe.T

fn_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Kitten.inl.flat.f13
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Kitten.hint_full_k512_add_live_m6)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Kitten.ext_full_k512_add_live_m6)
  (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.FullK512AddLiveM6
