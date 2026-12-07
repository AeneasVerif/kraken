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
# Soundness Proofs for `OptFlatLoadGather` (`loadGatherFlat_tflatPass`)

Packages `OptFlatLoadGather.loadGatherCoreFlat` and `OptFlatLoadGather.loadGatherFlat` soundness
theorems (`<= std3`, proved in `OptFlatLoadGatherLemmas1` and `OptFlatLoadGatherFlatLemmas`) as
`FastInterp.TFlatPass` witnesses:

* `loadGatherCoreFlat_tflatPass`: direct `TFlat` simulation for `loadGatherSweepFlat` (valid for
  arbitrary untrusted `GatherPlan`s).
* `loadGatherFlat_tflatPass`: full `TFlatPass` composition of `loadGatherCoreFlat` with
  `OptFlatCfg.dceWithFlat true true`.
* `loadGatherFlatFn_wfCheck`: `TFlatFn.wfCheck` preservation wrapper.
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

/-- `loadGatherFlatFn` preserves `TFlatFn.wfCheck`. -/
public theorem loadGatherFlatFn_wfCheck (f : TFlatFn) (hwf : f.wfCheck = true) :
    (loadGatherFlatFn f).wfCheck = true :=
  loadGatherFlat_wfCheck f.body hwf

end OptFlatLoadGather
end LeanQbe.T
