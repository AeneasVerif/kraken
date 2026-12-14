/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Rt
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtHeap
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtNv
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt.lcnf_alloc
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt.lcnf_free_obj
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt.lcnf_dec_ref_cold
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt.lcnf_mark_persistent
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt.lcnf_clo_under

/-!
# Segment Certificate Hub for `Rt` (`Runtime.Proofs.Rt`)

Upward-only hub assembling `specs_sigs`, `SegCert [] rtR0Mod.fns Runtime.Spec.Rt.specs`,
`rtR0Env`, `rtR0Mod_moduleOk`, `<fn>_sound`, and concrete 5-node DAG non-vacuity theorems from
the `5` per-function leaf WP proofs under `Runtime/Proofs/Rt/<c_fn>.lean` (`0` `public section`,
`0` legacy imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Lib
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

private theorem has_at {Γ : Env} {ts : List SpecEntry} (h : Γ.Sat ts) (i : Nat)
    {f : Sym} {as bs : List Ty} {S : Spec as bs}
    (he : ts[i]? = some ⟨f, as, bs, S, false⟩) :
    Γ.Has f S :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? he) rfl

private theorem lcnfAllocSpec_le_rem : lcnfAllocSpec.Le lcnfAllocRemSpec := by
  rintro ⟨rt, sz, ⟨⟩⟩ m Q X ⟨st, R, h1, h2, h3, h4, hm, hk⟩
  exact ⟨st, R, h1, h2, h3, h4, hm, fun p st' m' hp0 hp8 hpr hle _ hm' =>
    hk p st' m' hp0 hp8 hpr hle hm'⟩

/-- Signature list of `Runtime.Spec.Rt.specs` matches `rtR0Mod.fns` 1-to-1. -/
public theorem specs_sigs :
    Runtime.Spec.Rt.specs.map SpecEntry.sig = rtR0Mod.fns.map Fn.sig := rfl

/-- Canonical segment certificate for `rtR0Mod` (`5` functions, `deps = []`). -/
public theorem cert :
    SegCert [] rtR0Mod.fns Runtime.Spec.Rt.specs := by
  intro Γ _hDeps hOwn
  have hAlloc : Γ.Has "lcnf_alloc" lcnfAllocSpec := (has_at hOwn 0 rfl).of_le lcnfAllocSpec_le_rem
  have hFree := has_at hOwn 1 rfl
  exact segRow (lcnf_alloc_rem_wp Γ) <| segRow (lcnf_free_obj_wp Γ) <|
    segRow (lcnf_dec_ref_cold_wp Γ hFree) <| segRow (lcnf_mark_persistent_wp Γ) <|
    segRow (lcnf_clo_under_wp Γ hAlloc hFree)

/-- Canonical environment for `rtR0Mod`. -/
public abbrev rtR0Env : Env := Env.ofTable Runtime.Spec.Rt.specs

/-- `rtR0Env` satisfies every row of `Runtime.Spec.Rt.specs`. -/
public theorem rtR0Env_sat : rtR0Env.Sat Runtime.Spec.Rt.specs :=
  Env.Sat.ofTable_self (by decide)

/-- Every function in `rtR0Mod` is well-formed. -/
public theorem rtR0Mod_allFns_wf : AllFns Fn.Wf rtR0Mod.fns :=
  ⟨lcnf_alloc_wf, lcnf_free_obj_wf, lcnf_dec_ref_cold_wf,
    lcnf_mark_persistent_wf, lcnf_clo_under_wf, trivial⟩

/-- Table implementation witness for `rtR0Mod` under `rtR0Env`. -/
public theorem rtR0Mod_tableImpl :
    TableImpl rtR0Env rtR0Mod.fns Runtime.Spec.Rt.specs :=
  cert rtR0Env (Env.Sat.nil rtR0Env) rtR0Env_sat

/-- Whole-module soundness proof for `rtR0Mod` under canonical `rtR0Env`. -/
public theorem rtR0Mod_moduleOk : ModuleOk rtR0Env rtR0Mod :=
  segMod_moduleOk rtR0Mod_checkAcyclic rtR0Mod_allFns_wf rtR0Mod_tableImpl

/-- Per-function soundness lookup for any function in `rtR0Mod` under `rtR0Env`. -/
public theorem rtR0Mod_fn_sound {fn : Fn} (hfn : fn ∈ rtR0Mod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : rtR0Env fn.name fn.as fn.rs xs m Q X) :
    Func.wp rtR0Env fn.body xs m Q X :=
  segMod_fn_sound rtR0Mod_checkAcyclic rtR0Mod_tableImpl hfn hspec

/-- Closed `lcnf_alloc` soundness (with remaining-bytes postcondition) under `rtR0Env`. -/
public theorem lcnf_alloc_rem_sound :
    ∀ xs m Q X, lcnfAllocRemSpec xs m Q X → Func.wp rtR0Env lcnf_alloc_body xs m Q X :=
  lcnf_alloc_rem_wp rtR0Env

/-- Closed `lcnf_alloc` soundness under `rtR0Env`. -/
public theorem lcnf_alloc_sound :
    ∀ xs m Q X, lcnfAllocSpec xs m Q X → Func.wp rtR0Env lcnf_alloc_body xs m Q X :=
  lcnf_alloc_wp rtR0Env

/-- Closed `lcnf_free_obj` soundness under `rtR0Env`. -/
public theorem lcnf_free_obj_sound :
    ∀ xs m Q X, lcnfFreeObjSpec xs m Q X → Func.wp rtR0Env lcnf_free_obj.body xs m Q X :=
  lcnf_free_obj_wp rtR0Env

/-- Closed `lcnf_dec_ref_cold` soundness under `rtR0Env`. -/
public theorem lcnf_dec_ref_cold_sound :
    ∀ xs m Q X, lcnfDecRefColdSpec xs m Q X →
      Func.wp rtR0Env lcnf_dec_ref_cold.body xs m Q X :=
  lcnf_dec_ref_cold_wp rtR0Env (has_at rtR0Env_sat 1 rfl)

/-- Closed `lcnf_mark_persistent` soundness under `rtR0Env`. -/
public theorem lcnf_mark_persistent_sound :
    ∀ xs m Q X, lcnfMarkPersistentSpec xs m Q X →
      Func.wp rtR0Env lcnf_mark_persistent.body xs m Q X :=
  lcnf_mark_persistent_wp rtR0Env

/-- Closed `lcnf_clo_under` soundness under `rtR0Env`. -/
public theorem lcnf_clo_under_sound :
    ∀ xs m Q X, lcnfCloUnderSpec xs m Q X →
      Func.wp rtR0Env lcnf_clo_under.body xs m Q X :=
  lcnf_clo_under_wp rtR0Env ((has_at rtR0Env_sat 0 rfl).of_le lcnfAllocSpec_le_rem)
    (has_at rtR0Env_sat 1 rfl)

/-- Concrete `Mem 64` non-vacuity (`XPost := False`) for `lcnf_dec_ref_cold` under `rtR0Env`. -/
public theorem nv_dec_ref_cold_dag :
    Func.wp rtR0Env lcnf_dec_ref_cold.body (nvRtBase, nvAddrA, ()) nvDagMem
      (fun () m' => ∃ st' objs', st'.PreservesMeta nvRtState ∧ st'.rem = nvRtState.rem ∧
        (rtC0Inv nvRtBase st' ⋆ lcnfHeap objs') m' ∧
        (∀ o' ∈ objs', o'.addr ≠ nvAddrA ∧ o'.addr ≠ nvAddrB) ∧
        (∃ oC ∈ objs', oC.addr = nvAddrC ∧ oC.rc = 1#32) ∧
        (∃ oP ∈ objs', oP.addr = nvAddrP ∧ oP.rc = 0#32) ∧
        (∃ oU ∈ objs', oU.addr = nvAddrU ∧ oU.rc = 2#32))
      (fun _ _ _ _ => False) :=
  Runtime.Proofs.Lib.nv_dec_ref_cold_dag_of lcnf_dec_ref_cold_sound

/-- Concrete `Mem 64` non-vacuity (`XPost := False`) for `lcnf_mark_persistent` under
`rtR0Env`. -/
public theorem nv_mark_persistent_dag :
    Func.wp rtR0Env lcnf_mark_persistent.body (nvRtBase, nvAddrA, ()) nvDagMem
      (fun () m' => ∃ st' objs', st'.PreservesMeta nvRtState ∧ st'.rem = nvRtState.rem ∧
        (rtC0Inv nvRtBase st' ⋆ lcnfHeap objs') m' ∧ objs'.length = 5 ∧
        (∀ h0 : 0 < objs'.length, objs'[0].addr = nvAddrA ∧ objs'[0].rc = 0#32) ∧
        (∀ h1 : 1 < objs'.length, objs'[1].addr = nvAddrB ∧ objs'[1].rc = 0#32) ∧
        (∀ h2 : 2 < objs'.length, objs'[2].addr = nvAddrC ∧ objs'[2].rc = 0#32) ∧
        (∀ h3 : 3 < objs'.length, objs'[3].addr = nvAddrP ∧ objs'[3].rc = 0#32) ∧
        (∀ h4 : 4 < objs'.length, objs'[4].addr = nvAddrU ∧ objs'[4].rc = 2#32))
      (fun _ _ _ _ => False) :=
  Runtime.Proofs.Lib.nv_mark_persistent_dag_of lcnf_mark_persistent_sound

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt

namespace LeanQbe.T.LeanLCNF

export LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib (
  nvRtBase nvWorkCap nvRem nvRtState nvDagBase
  nvAddrA nvAddrB nvAddrC nvAddrP nvAddrU
  nvObjA nvObjB nvObjC nvObjP nvObjU nvDagObjs nvHdrWords
  nvRtBytes nvObjABytes nvObjBBytes nvObjCBytes nvObjPBytes nvObjUBytes nvDagBytes
  nvDagMem nvDagMem_ok)

export LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt (
  rtR0Env rtR0Env_sat rtR0Mod_allFns_wf rtR0Mod_tableImpl rtR0Mod_moduleOk
  rtR0Mod_fn_sound lcnf_alloc_rem_sound lcnf_alloc_sound lcnf_free_obj_sound
  lcnf_dec_ref_cold_sound lcnf_mark_persistent_sound lcnf_clo_under_sound
  nv_dec_ref_cold_dag nv_mark_persistent_dag)

end LeanQbe.T.LeanLCNF
