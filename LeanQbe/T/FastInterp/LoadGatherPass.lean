/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

public import LeanQbe.T.OptFlatLoadGather
public import LeanQbe.T.FastInterp.IrPrepassLemmas
import LeanQbe.T.OptFlatLoadGatherLemmas1
import LeanQbe.T.OptFlatLoadGatherFlatLemmas

/-!
# `FastInterp.TFlatPass` Witnesses for `OptFlatLoadGather` (`LoadGatherPass`)

Packages `OptFlatLoadGather.loadGatherCoreFlat` and `OptFlatLoadGather.loadGatherFlat` soundness
theorems (`<= std3`, proved in `OptFlatLoadGatherLemmas1` and `OptFlatLoadGatherFlatLemmas`) as
`FastInterp.TFlatPass` witnesses inside `LeanQbe.T.FastInterp.*` so `LeanQbe.T.CoreHub` stays free
of `FastInterp` dependencies.
-/

set_option autoImplicit false

namespace LeanQbe.T
namespace OptFlatLoadGather

/-- `loadGatherCoreFlat` preserves `TFlat.wfCheck`, `Expr.callsOk`, and `Func.wp` (`TFlatPass`). -/
public theorem loadGatherCoreFlat_tflatPass :
    FastInterp.TFlatPass loadGatherCoreFlat where
  wfCheck tf hwf := loadGatherCoreFlat_wfCheck tf hwf
  callsOk tf hwf hc := loadGatherCoreFlat_callsOk tf hwf hc
  spec tf hwf xs m Q X hwp := loadGatherCoreFlat_spec tf hwf xs m Q X hwp

/-- `loadGatherFlat` preserves `TFlat.wfCheck`, `Expr.callsOk`, and `Func.wp` (`TFlatPass`). -/
public theorem loadGatherFlat_tflatPass :
    FastInterp.TFlatPass loadGatherFlat where
  wfCheck tf hwf := loadGatherFlat_wfCheck tf hwf
  callsOk tf hwf hc := loadGatherFlat_callsOk tf hwf hc
  spec tf hwf xs m Q X hwp := loadGatherFlat_spec tf hwf xs m Q X hwp

end OptFlatLoadGather
end LeanQbe.T
