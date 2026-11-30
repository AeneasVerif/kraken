/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Src.Driver
public import LeanQbe.T.Examples.Arisca.Spec.Driver
public import LeanQbe.T.Examples.Arisca.Proofs.Lib.Driver
public import LeanQbe.T.Examples.Arisca.Proof.Sem
public import LeanQbe.T.Examples.Arisca.Proof.Arith
public import LeanQbe.T.Examples.Arisca.Proof.Arena
public import LeanQbe.T.Examples.Arisca.Proof.ParseBase
public import LeanQbe.T.Examples.Arisca.Proofs.Driver.D2Geom

/-!
# Backwards-Compatible Re-Export Shell (`Arisca.Proof.Driver2Geom`)
-/

public section

namespace LeanQbe.T.Examples.Arisca.Proof

export LeanQbe.T.Examples.Arisca.Spec.Driver (dynEndTop DynGeom arSetupDynamicSpec)

namespace DynGeom
export LeanQbe.T.Examples.Arisca.Spec.Driver.DynGeom (preserve)
end DynGeom

export LeanQbe.T.Examples.Arisca.Proofs.Driver (
  align8_sub_le dyn_slack_le dyn_alloc_step dyn_fail_wrap dyn_store_tm0 dyn_store_ts0
  dyn_store_tl0 dyn_store_th0 dyn_store_pool0 dyn_store_tm1 dyn_store_ts1 dyn_store_tl1
  dyn_store_th1 dyn_store_pool1 dyn_load_tm_off dyn_load_ts_off dyn_load_tl_off
  dyn_load_th_off dyn_load_pool_off dyn_step_init dyn_step_chain dyn_ctx_bind
  dyn_collapse_avail dyn_finish_alloc
)

end LeanQbe.T.Examples.Arisca.Proof

end