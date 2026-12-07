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
# Isolated Heavy Function Cert `Kitten.kitten_record_inconsistent_cid` on AAPCS64 Arm64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenRecordInconsistentCid

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Kitten.inl.flat.f11
  (hints := Oracle.Arm64.Kitten.hint_kitten_record_inconsistent_cid)
  (ext := Oracle.Arm64.Kitten.ext_kitten_record_inconsistent_cid) (maxBound := 2048)
  (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenRecordInconsistentCid
