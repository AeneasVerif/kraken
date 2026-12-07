module

public import LeanQbe.T.SimplifyGroupPlan

/-! Compatibility re-export shim pointing `OptFlatSimplifyGroup` to canonical `SgpImpl`. -/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.OptFlatSimplifyGroup

export LeanQbe.T.SgpImpl
  (simplifyGroupWithPlanFlat simplifyGroupPlanFlat simplifyGroupPlanFlatFn)

end LeanQbe.T.OptFlatSimplifyGroup
