/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

public import LeanQbe.T.OptFlatLoadGather
import LeanQbe.T.OptFlatLoadGatherFlatLemmas

/-!
# Function-Level Well-Formedness Wrapper for `OptFlatLoadGather`

Packages `OptFlatLoadGather.loadGatherFlat_wfCheck` at the `TFlatFn` boundary
(`loadGatherFlatFn_wfCheck`). `FastInterp.TFlatPass` witnesses (`loadGatherCoreFlat_tflatPass`,
`loadGatherFlat_tflatPass`) live in `LeanQbe.T.FastInterp.LoadGatherPass` so `LeanQbe.T.CoreHub`
remains decoupled from `LeanQbe.T.FastInterp.*`.
-/

set_option autoImplicit false

namespace LeanQbe.T
namespace OptFlatLoadGather

/-- `loadGatherFlatFn` preserves `TFlatFn.wfCheck`. -/
public theorem loadGatherFlatFn_wfCheck (f : TFlatFn) (hwf : f.wfCheck = true) :
    (loadGatherFlatFn f).wfCheck = true :=
  loadGatherFlat_wfCheck f.body hwf

end OptFlatLoadGather
end LeanQbe.T
