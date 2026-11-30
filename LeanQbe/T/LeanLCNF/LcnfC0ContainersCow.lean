/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0ContainersSpec
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Cow

/-!
# Legacy Compatibility Shell for `LcnfC0ContainersCow`

Re-exports `Runtime.Proofs.Lib.Cow` and specializes `cowTail_wp` to the legacy closed `rtR2Env`
via `Runtime.Spec.Containers.has_lcnf_free_obj rtR2Env_sat_extern`. Retired in Wave 3 (`L7`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF

open Std.ExtHashMap
open LeanQbe.T

export LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib (
  region_pop_cell64 region_to_3cells_rem ba_rc_of_mask_eq1 ba_rc_ne1_of_mask
  lcnfObjMem_array_elim arr_load_sz_mid arr_load_cap_mid arr_load_elem_mid
  ensureCapGen baEnsureCap_eq_gen arrEnsureCap_eq_gen ensureCapGen_props ensureCapGen_of_fast
  slow_not_fast ensureFastExpr panicExit ensureNewCapExpr ensureExclCore cowTailExpr
  val_toNat_two bv64_ofNat_eq_zero_iff ensureExclCore_wp headerStoresExpr headerStores_wp)

/-- Legacy `rtR2Env`-specialized `cowTail_wp` delegating to `Runtime.Proofs.Lib.cowTail_wp`. -/
theorem cowTail_wp {rt r : BitVec 64} {o : LcnfObj} (hwf : o.Wf) {st : RtC0State}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hm : (lcnfObjMem o ⋆ (rtC0Inv rt st ⋆ F)) m)
    (hk : ∀ st' m', st'.PreservesMeta st → st'.rem ≤ st.rem →
      (rtC0Inv rt st' ⋆
        (if o.rc = 1#32 then emp else lcnfObjMem (o.withRc (decNonExclRc o.rc))) ⋆ F) m' →
      Q (r, ()) m') :
    wp rtR2Env Q X (cowTailExpr rt o.addr o.header (o.header &&& 4294967295#64) r) m :=
  Runtime.Proofs.Lib.cowTail_wp
    (Runtime.Spec.Containers.has_lcnf_free_obj rtR2Env_sat_extern) hwf hm hk

end LeanQbe.T.LeanLCNF

end
