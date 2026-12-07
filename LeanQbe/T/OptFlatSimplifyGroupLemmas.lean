module

public import LeanQbe.T.OptFlatSimplifyGroup
public import LeanQbe.T.SimplifyGroupPlanLemmas

/-! Compatibility re-export shim pointing `OptFlatSimplifyGroup` lemmas to canonical `SgpImpl`. -/

set_option autoImplicit false

public section

namespace LeanQbe.T.OptFlatSimplifyGroup

export LeanQbe.T.SgpImpl
  (simplifyGroupWithPlanFlat_wfCheck simplifyGroupPlanFlat_wfCheck
   simplifyGroupWithPlanFlat_callsOkTF simplifyGroupPlanFlat_callsOkTF simplifyGroupPlanFlat_callsOk
   simplifyGroupWithPlanFlat_spec simplifyGroupPlanFlat_spec
   denoteFunc_simplifyGroupWithPlanFlat simplifyGroupWithPlanFlat_eq
   denoteFunc_simplifyGroupPlanFlat simplifyGroupPlanFlat_eq
   simplifyGroupPlanFlatFn_wfCheck simplifyGroupPlanFlatFn_toFn)

end LeanQbe.T.OptFlatSimplifyGroup
