/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0RtProofM0b
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtNv

/-!
# Legacy Compatibility Shell for `LcnfC0RtProofNv`

Re-exports concrete 5-node DAG non-vacuity definitions and `nvDagMem_ok` from
`Runtime.Proofs.Lib.RtNv`, and specializes `nv_dec_ref_cold_dag` and `nv_mark_persistent_dag`
to legacy `rtC0Env`. Retired in Wave 3 (`L7`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T

export LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib (
  nvRtBase nvWorkCap nvRem nvRtState nvDagBase
  nvAddrA nvAddrB nvAddrC nvAddrP nvAddrU
  nvObjA nvObjB nvObjC nvObjP nvObjU nvDagObjs nvHdrWords
  nvRtBytes nvObjABytes nvObjBBytes nvObjCBytes nvObjPBytes nvObjUBytes nvDagBytes
  nvDagMem nvDagMem_ok)

/-- Concrete `Mem 64` non-vacuity (`XPost := False`) for `lcnf_dec_ref_cold` under `rtC0Env`. -/
theorem nv_dec_ref_cold_dag :
    Func.wp rtC0Env lcnf_dec_ref_cold.body (nvRtBase, nvAddrA, ()) nvDagMem
    (fun () m' => ∃ st' objs', st'.PreservesMeta nvRtState ∧ st'.rem = nvRtState.rem ∧
      (rtC0Inv nvRtBase st' ⋆ lcnfHeap objs') m' ∧
      (∀ o' ∈ objs', o'.addr ≠ nvAddrA ∧ o'.addr ≠ nvAddrB) ∧
      (∃ oC ∈ objs', oC.addr = nvAddrC ∧ oC.rc = 1#32) ∧
      (∃ oP ∈ objs', oP.addr = nvAddrP ∧ oP.rc = 0#32) ∧
      (∃ oU ∈ objs', oU.addr = nvAddrU ∧ oU.rc = 2#32)) (fun _ _ _ _ => False) :=
  Runtime.Proofs.Lib.nv_dec_ref_cold_dag_of rtC0Env_dec_ref_cold_wp

/-- Concrete `Mem 64` non-vacuity (`XPost := False`) for `lcnf_mark_persistent` under `rtC0Env`. -/
theorem nv_mark_persistent_dag :
    Func.wp rtC0Env lcnf_mark_persistent.body (nvRtBase, nvAddrA, ()) nvDagMem
    (fun () m' => ∃ st' objs', st'.PreservesMeta nvRtState ∧ st'.rem = nvRtState.rem ∧
      (rtC0Inv nvRtBase st' ⋆ lcnfHeap objs') m' ∧ objs'.length = 5 ∧
      (∀ h0 : 0 < objs'.length, objs'[0].addr = nvAddrA ∧ objs'[0].rc = 0#32) ∧
      (∀ h1 : 1 < objs'.length, objs'[1].addr = nvAddrB ∧ objs'[1].rc = 0#32) ∧
      (∀ h2 : 2 < objs'.length, objs'[2].addr = nvAddrC ∧ objs'[2].rc = 0#32) ∧
      (∀ h3 : 3 < objs'.length, objs'[3].addr = nvAddrP ∧ objs'[3].rc = 0#32) ∧
      (∀ h4 : 4 < objs'.length, objs'[4].addr = nvAddrU ∧ objs'[4].rc = 2#32))
    (fun _ _ _ _ => False) :=
  Runtime.Proofs.Lib.nv_mark_persistent_dag_of rtC0Env_mark_persistent_wp

end LeanQbe.T.LeanLCNF

end
