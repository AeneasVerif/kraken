/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Containers
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.ContainersNv
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.L3bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.BasicOps
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.r2_cmp_byte_slices
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.r2_ensure_excl_ba
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.lcnf_ba_empty
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.lcnf_ba_mk
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.lcnf_ba_set
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.lcnf_ba_push
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.r2_ensure_excl_array
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.lcnf_array_get
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.lcnf_array_set
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.lcnf_array_pop
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.lcnf_array_swap

/-!
# Segment Certificate Hub for `Containers` (`Runtime.Proofs.Containers`)

Upward-only hub assembling `specs_sigs`, `SegCert Runtime.Spec.Containers.externSpecs
rtR2Mod.fns Runtime.Spec.Containers.specs`, `rtR2Env`, `rtR2Mod_moduleOk`, `<fn>_sound`, and
concrete `Mem 64` non-vacuity theorems from the `22` per-function leaf WP proofs (`0` `public
section`, `0` legacy imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

private theorem has_at {Γ : Env} {ts : List SpecEntry} (h : Γ.Sat ts) (i : Nat)
    {f : Sym} {as bs : List Ty} {S : Spec as bs}
    (he : ts[i]? = some ⟨f, as, bs, S, false⟩) :
    Γ.Has f S :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? he) rfl

private theorem allSpecs_nodup :
    (Runtime.Spec.Containers.allSpecs.map SpecEntry.name).Nodup :=
  listNodup_nodup (by decide)

/-- Signature list of `Runtime.Spec.Containers.specs` matches `rtR2Mod.fns` 1-to-1. -/
public theorem specs_sigs :
    Runtime.Spec.Containers.specs.map SpecEntry.sig = rtR2Mod.fns.map Fn.sig := rfl

/-- Canonical segment certificate for `rtR2Mod` (`22` functions, `4` R0 externs). -/
public theorem cert :
    SegCert Runtime.Spec.Containers.externSpecs rtR2Mod.fns Runtime.Spec.Containers.specs := by
  intro Γ hExt hOwn
  have hAlloc := has_at hExt 0 rfl
  have hFree := has_at hExt 1 rfl
  have hDecCold := has_at hExt 2 rfl
  have hMarkPers := has_at hExt 3 rfl
  have hIncObj := has_at hOwn 0 rfl
  have hDecObj := has_at hOwn 1 rfl
  have hMemCpy := has_at hOwn 2 rfl
  have hCmpSlices := has_at hOwn 3 rfl
  have hAllocSarr := has_at hOwn 5 rfl
  have hExclBa := has_at hOwn 6 rfl
  have hAllocArr := has_at hOwn 14 rfl
  have hExclArr := has_at hOwn 15 rfl
  exact segRow (r2_inc_obj_wp Γ) <| segRow (r2_dec_obj_wp Γ hDecCold) <|
    segRow (r2_mem_copy_bytes_wp Γ) <| segRow (r2_cmp_byte_slices_wp Γ) <|
    segRow (lcnf_oob_wp Γ hIncObj) <| segRow (r2_alloc_sarray_wp Γ hAlloc) <|
    segRow (r2_ensure_excl_ba_wp Γ hAllocSarr hMemCpy hFree) <|
    segRow (lcnf_ba_empty_wp Γ hAllocSarr hMarkPers) <|
    segRow (lcnf_ba_mk_empty_wp Γ hAllocSarr) <|
    segRow (lcnf_ba_mk_wp Γ hAllocSarr hDecObj) <|
    segRow (lcnf_ba_get_wp Γ) <| segRow (lcnf_ba_set_wp Γ hExclBa) <|
    segRow (lcnf_ba_push_wp Γ hExclBa) <| segRow (lcnf_ba_cmp_op_wp Γ hCmpSlices) <|
    segRow (r2_alloc_array_wp Γ hAlloc) <|
    segRow (r2_ensure_excl_array_wp Γ hAllocArr hIncObj hFree) <|
    segRow (lcnf_array_mk_empty_wp Γ hAllocArr) <|
    segRow (lcnf_array_get_wp Γ hIncObj) <|
    segRow (lcnf_array_set_wp Γ hExclArr hDecObj) <|
    segRow (lcnf_array_push_wp Γ hExclArr) <|
    segRow (lcnf_array_pop_wp Γ hExclArr hDecObj) <|
    segRow (lcnf_array_swap_wp Γ hExclArr)

/-- Canonical `26`-row environment for `rtR2Mod` (`specs ++ externSpecs`). -/
public abbrev rtR2Env : Env := Env.ofTable Runtime.Spec.Containers.allSpecs

/-- `rtR2Env` satisfies all `22` own `Containers` specification rows. -/
public theorem rtR2Env_sat : rtR2Env.Sat Runtime.Spec.Containers.specs :=
  segEnv_sat allSpecs_nodup

/-- `rtR2Env` satisfies the `4` R0 extern specification rows. -/
public theorem rtR2Env_sat_extern : rtR2Env.Sat Runtime.Spec.Containers.externSpecs :=
  segEnv_sat_extern allSpecs_nodup

/-- Every function in `rtR2Mod` is well-formed. -/
public theorem rtR2Mod_allFns_wf : AllFns Fn.Wf rtR2Mod.fns :=
  allFns_of_forall rtR2_fns_wf

/-- Table implementation witness for `rtR2Mod` under canonical `rtR2Env`. -/
public theorem rtR2Mod_tableImpl :
    TableImpl rtR2Env rtR2Mod.fns Runtime.Spec.Containers.allSpecs :=
  segMod_tableImpl cert allSpecs_nodup

/-- Whole-module soundness proof for `rtR2Mod` under canonical `rtR2Env`. -/
public theorem rtR2Mod_moduleOk : ModuleOk rtR2Env rtR2Mod :=
  segMod_moduleOk rtR2_checkAcyclic rtR2Mod_allFns_wf rtR2Mod_tableImpl

/-- Per-function soundness lookup for any function in `rtR2Mod` under `rtR2Env`. -/
public theorem rtR2Mod_fn_sound {fn : Fn} (hfn : fn ∈ rtR2Mod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : rtR2Env fn.name fn.as fn.rs xs m Q X) :
    Func.wp rtR2Env fn.body xs m Q X :=
  segMod_fn_sound rtR2_checkAcyclic rtR2Mod_tableImpl hfn hspec

public theorem r2_inc_obj_sound :
    ∀ xs m Q X, r2IncObjSpec xs m Q X → Func.wp rtR2Env r2_inc_obj_body xs m Q X :=
  r2_inc_obj_wp rtR2Env

public theorem r2_dec_obj_sound :
    ∀ xs m Q X, r2DecObjSpec xs m Q X → Func.wp rtR2Env r2_dec_obj_body xs m Q X :=
  r2_dec_obj_wp rtR2Env (has_at rtR2Env_sat_extern 2 rfl)

public theorem r2_mem_copy_bytes_sound :
    ∀ xs m Q X, r2MemCopyBytesSpec xs m Q X → Func.wp rtR2Env r2_mem_copy_bytes_body xs m Q X :=
  r2_mem_copy_bytes_wp rtR2Env

public theorem r2_cmp_byte_slices_sound :
    ∀ xs m Q X,
      r2CmpByteSlicesSpec xs m Q X → Func.wp rtR2Env r2_cmp_byte_slices_body xs m Q X :=
  r2_cmp_byte_slices_wp rtR2Env

public theorem lcnf_oob_sound :
    ∀ xs m Q X, lcnfOobSpec xs m Q X → Func.wp rtR2Env lcnf_oob_body xs m Q X :=
  lcnf_oob_wp rtR2Env (has_at rtR2Env_sat 0 rfl)

public theorem r2_alloc_sarray_sound :
    ∀ xs m Q X, r2AllocSarraySpec xs m Q X → Func.wp rtR2Env r2_alloc_sarray_body xs m Q X :=
  r2_alloc_sarray_wp rtR2Env (has_at rtR2Env_sat_extern 0 rfl)

public theorem r2_ensure_excl_ba_sound :
    ∀ xs m Q X,
      r2EnsureExclBaSpec xs m Q X → Func.wp rtR2Env r2_ensure_excl_ba_body xs m Q X :=
  r2_ensure_excl_ba_wp rtR2Env (has_at rtR2Env_sat 5 rfl)
    (has_at rtR2Env_sat 2 rfl)
    (has_at rtR2Env_sat_extern 1 rfl)

public theorem lcnf_ba_empty_sound :
    ∀ xs m Q X, lcnfBaEmptySpec xs m Q X → Func.wp rtR2Env lcnf_ba_empty_body xs m Q X :=
  lcnf_ba_empty_wp rtR2Env (has_at rtR2Env_sat 5 rfl)
    (has_at rtR2Env_sat_extern 3 rfl)

public theorem lcnf_ba_mk_empty_sound :
    ∀ xs m Q X, lcnfBaMkEmptySpec xs m Q X → Func.wp rtR2Env lcnf_ba_mk_empty_body xs m Q X :=
  lcnf_ba_mk_empty_wp rtR2Env (has_at rtR2Env_sat 5 rfl)

public theorem lcnf_ba_mk_sound :
    ∀ xs m Q X, lcnfBaMkSpec xs m Q X → Func.wp rtR2Env lcnf_ba_mk_body xs m Q X :=
  lcnf_ba_mk_wp rtR2Env (has_at rtR2Env_sat 5 rfl) (has_at rtR2Env_sat 1 rfl)

public theorem lcnf_ba_get_sound :
    ∀ xs m Q X, lcnfBaGetSpec xs m Q X → Func.wp rtR2Env lcnf_ba_get_body xs m Q X :=
  lcnf_ba_get_wp rtR2Env

public theorem lcnf_ba_set_sound :
    ∀ xs m Q X, lcnfBaSetSpec xs m Q X → Func.wp rtR2Env lcnf_ba_set_body xs m Q X :=
  lcnf_ba_set_wp rtR2Env (has_at rtR2Env_sat 6 rfl)

public theorem lcnf_ba_push_sound :
    ∀ xs m Q X, lcnfBaPushSpec xs m Q X → Func.wp rtR2Env lcnf_ba_push_body xs m Q X :=
  lcnf_ba_push_wp rtR2Env (has_at rtR2Env_sat 6 rfl)

public theorem lcnf_ba_cmp_op_sound :
    ∀ xs m Q X, lcnfBaCmpOpSpec xs m Q X → Func.wp rtR2Env lcnf_ba_cmp_op_body xs m Q X :=
  lcnf_ba_cmp_op_wp rtR2Env (has_at rtR2Env_sat 3 rfl)

public theorem r2_alloc_array_sound :
    ∀ xs m Q X, r2AllocArraySpec xs m Q X → Func.wp rtR2Env r2_alloc_array_body xs m Q X :=
  r2_alloc_array_wp rtR2Env (has_at rtR2Env_sat_extern 0 rfl)

public theorem r2_ensure_excl_array_sound :
    ∀ xs m Q X,
      r2EnsureExclArraySpec xs m Q X → Func.wp rtR2Env r2_ensure_excl_array_body xs m Q X :=
  r2_ensure_excl_array_wp rtR2Env (has_at rtR2Env_sat 14 rfl) (has_at rtR2Env_sat 0 rfl)
    (has_at rtR2Env_sat_extern 1 rfl)

public theorem lcnf_array_mk_empty_sound :
    ∀ xs m Q X,
      lcnfArrayMkEmptySpec xs m Q X → Func.wp rtR2Env lcnf_array_mk_empty_body xs m Q X :=
  lcnf_array_mk_empty_wp rtR2Env (has_at rtR2Env_sat 14 rfl)

public theorem lcnf_array_get_sound :
    ∀ xs m Q X, lcnfArrayGetSpec xs m Q X → Func.wp rtR2Env lcnf_array_get_body xs m Q X :=
  lcnf_array_get_wp rtR2Env (has_at rtR2Env_sat 0 rfl)

public theorem lcnf_array_set_sound :
    ∀ xs m Q X, lcnfArraySetSpec xs m Q X → Func.wp rtR2Env lcnf_array_set_body xs m Q X :=
  lcnf_array_set_wp rtR2Env (has_at rtR2Env_sat 15 rfl) (has_at rtR2Env_sat 1 rfl)

public theorem lcnf_array_push_sound :
    ∀ xs m Q X, lcnfArrayPushSpec xs m Q X → Func.wp rtR2Env lcnf_array_push_body xs m Q X :=
  lcnf_array_push_wp rtR2Env (has_at rtR2Env_sat 15 rfl)

public theorem lcnf_array_pop_sound :
    ∀ xs m Q X, lcnfArrayPopSpec xs m Q X → Func.wp rtR2Env lcnf_array_pop_body xs m Q X :=
  lcnf_array_pop_wp rtR2Env (has_at rtR2Env_sat 15 rfl) (has_at rtR2Env_sat 1 rfl)

public theorem lcnf_array_swap_sound :
    ∀ xs m Q X, lcnfArraySwapSpec xs m Q X → Func.wp rtR2Env lcnf_array_swap_body xs m Q X :=
  lcnf_array_swap_wp rtR2Env (has_at rtR2Env_sat 15 rfl)

/-- Concrete `Mem 64` NV (`XPost := False`): `lcnf_ba_empty` initializes `s_ba_empty`. -/
public theorem nv_lcnf_ba_empty :
    Func.wp rtR2Env lcnf_ba_empty_body (nvRtAddr, ()) (nvR2RtBytes.At nvRtAddr)
      (fun (p, _) m' => p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧
        ∃ st' : RtC0State, st'.hdr.s_ba_empty = p ∧
          (rtC0Inv nvRtAddr st' ⋆ lcnfObjMem (mkBaObj p 0#32 0 [])) m')
      (fun _ _ _ _ => False) :=
  nv_lcnf_ba_empty_of lcnf_ba_empty_sound

/-- Concrete `Mem 64` NV (`XPost := False`): exclusive `lcnf_ba_push` in-place. -/
public theorem nv_lcnf_ba_push_excl :
    Func.wp rtR2Env lcnf_ba_push_body (nvRtAddr, nvBa1Addr, 67#64, ()) nvBaSlabMem
      (fun (r, _) m' => r = nvBa1Addr ∧
        (rtC0Inv nvRtAddr nvRtSt ⋆
          lcnfObjMem (mkBaObj nvBa1Addr 1#32 8 [65, 66, 67]) ⋆ lcnfObjMem nvBa2) m')
      (fun _ _ _ _ => False) :=
  nv_lcnf_ba_push_excl_of lcnf_ba_push_sound

/-- Concrete `Mem 64` NV (`XPost := False`): shared `lcnf_ba_push` copies. -/
public theorem nv_lcnf_ba_push_shared :
    Func.wp rtR2Env lcnf_ba_push_body (nvRtAddr, nvBa2Addr, 67#64, ()) nvBaSlabMem
      (fun (r, _) m' => r ≠ 0#64 ∧ r.toNat % 8 = 0 ∧
        (∃ st' : RtC0State,
          (rtC0Inv nvRtAddr st' ⋆ lcnfObjMem (mkBaObj r 1#32 8 [65, 66, 67]) ⋆
            lcnfObjMem (nvBa2.withRc 1#32) ⋆ lcnfObjMem nvBa1) m'))
      (fun _ _ _ _ => False) :=
  nv_lcnf_ba_push_shared_of lcnf_ba_push_sound

/-- Concrete `Mem 64` NV (`XPost := False`): exclusive `lcnf_ba_set` in-place. -/
public theorem nv_lcnf_ba_set_excl :
    Func.wp rtR2Env lcnf_ba_set_body (nvRtAddr, nvBa1Addr, 1#64, 90#64, 1#64, ()) nvBaSlabMem
      (fun (r, _) m' => r = nvBa1Addr ∧
        (rtC0Inv nvRtAddr nvRtSt ⋆
          lcnfObjMem (mkBaObj nvBa1Addr 1#32 8 [65, 90]) ⋆ lcnfObjMem nvBa2) m')
      (fun _ _ _ _ => False) :=
  nv_lcnf_ba_set_excl_of lcnf_ba_set_sound

/-- Concrete `Mem 64` NV (`XPost := False`): `lcnf_ba_get` and `lcnf_ba_cmp_op`. -/
public theorem nv_lcnf_ba_get_and_cmp :
    Func.wp rtR2Env lcnf_ba_get_body (nvRtAddr, nvBa1Addr, 1#64, 1#64, ()) nvBaSlabMem
      (fun (v, _) _ => v = 66#64) (fun _ _ _ _ => False) ∧
    Func.wp rtR2Env lcnf_ba_cmp_op_body (nvRtAddr, 0#64, nvBa1Addr, nvBa2Addr, ()) nvBaSlabMem
      (fun (v, _) _ => v = 1#64) (fun _ _ _ _ => False) :=
  nv_lcnf_ba_get_and_cmp_of lcnf_ba_get_sound lcnf_ba_cmp_op_sound

/-- Concrete `Mem 64` NV (`XPost := False`): exclusive `lcnf_array_push`. -/
public theorem nv_lcnf_array_push_excl :
    Func.wp rtR2Env lcnf_array_push_body (nvRtAddr, nvArr1Addr, 7#64, ()) nvArrSlabMem
      (fun (r, _) m' => r = nvArr1Addr ∧
        (rtC0Inv nvRtAddr nvRtSt ⋆
          lcnfObjMem (mkArrObj nvArr1Addr 1#32 4 [3#64, 5#64, 7#64]) ⋆ lcnfObjMem nvArr2) m')
      (fun _ _ _ _ => False) :=
  nv_lcnf_array_push_excl_of lcnf_array_push_sound

/-- Concrete `Mem 64` NV (`XPost := False`): shared `lcnf_array_push`. -/
public theorem nv_lcnf_array_push_shared :
    Func.wp rtR2Env lcnf_array_push_body (nvRtAddr, nvArr2Addr, 7#64, ()) nvArrSlabMem
      (fun (r, _) m' => r ≠ 0#64 ∧ r.toNat % 8 = 0 ∧
        (∃ st' : RtC0State,
          (rtC0Inv nvRtAddr st' ⋆ lcnfObjMem (mkArrObj r 1#32 4 [3#64, 5#64, 7#64]) ⋆
            lcnfObjMem (nvArr2.withRc 1#32) ⋆ lcnfObjMem nvArr1) m'))
      (fun _ _ _ _ => False) :=
  nv_lcnf_array_push_shared_of lcnf_array_push_sound

/-- Concrete `Mem 64` NV (`XPost := False`): `set`, `pop`, `swap`, `get`, and `oob`. -/
public theorem nv_lcnf_array_ops_and_oob :
    Func.wp rtR2Env lcnf_array_set_body
      (nvRtAddr, nvArr1Addr, 1#64, 9#64, 1#64, ()) nvArrSlabMem
      (fun (r, _) _ => r = nvArr1Addr) (fun _ _ _ _ => False) ∧
    Func.wp rtR2Env lcnf_array_pop_body (nvRtAddr, nvArr1Addr, ()) nvArrSlabMem
      (fun (r, _) _ => r = nvArr1Addr) (fun _ _ _ _ => False) ∧
    Func.wp rtR2Env lcnf_array_swap_body
      (nvRtAddr, nvArr1Addr, 1#64, 3#64, 1#64, ()) nvArrSlabMem
      (fun (r, _) _ => r = nvArr1Addr) (fun _ _ _ _ => False) ∧
    Func.wp rtR2Env lcnf_array_get_body
      (nvRtAddr, 1#64, nvArr1Addr, 1#64, 3#64, ()) nvArrSlabMem
      (fun (v, _) _ => v = 5#64) (fun _ _ _ _ => False) ∧
    Func.wp rtR2Env lcnf_oob_body (nvRtAddr, 1#64, ()) nvArrSlabMem
      (fun (v, _) _ => v = 1#64) (fun _ _ _ _ => False) :=
  nv_lcnf_array_ops_and_oob_of lcnf_array_set_sound lcnf_array_pop_sound
    lcnf_array_swap_sound lcnf_array_get_sound lcnf_oob_sound

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers

namespace LeanQbe.T.LeanLCNF

export LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib (
  bv64_and1_zero_of_mod8 bytes_append lcnfObjMem_header_body cell64_sep_ne
  lcnfHeap_nodup_addrs nodup_addr_eq_of_mem nonPersistRefs_cons nonPersistRefs_focus
  handlesRcSound_exclusive_no_aliases align8_idemp bytesSeq nvRtAddr nvR2RtBytes
  nvBa1Addr nvBa2Addr nvBaSlabMem nvArr1Addr nvArr2Addr nvArrSlabMem)

export LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers (
  r2_c0_load_bytes_bv r2_c0_store_bytes_bv
  rtR2Mod_allFns_wf rtR2Mod_tableImpl rtR2Mod_moduleOk
  rtR2Mod_fn_sound r2_inc_obj_sound r2_dec_obj_sound r2_mem_copy_bytes_sound
  r2_cmp_byte_slices_sound lcnf_oob_sound r2_alloc_sarray_sound r2_ensure_excl_ba_sound
  lcnf_ba_empty_sound lcnf_ba_mk_empty_sound lcnf_ba_mk_sound lcnf_ba_get_sound
  lcnf_ba_set_sound lcnf_ba_push_sound lcnf_ba_cmp_op_sound r2_alloc_array_sound
  r2_ensure_excl_array_sound lcnf_array_mk_empty_sound lcnf_array_get_sound
  lcnf_array_set_sound lcnf_array_push_sound lcnf_array_pop_sound lcnf_array_swap_sound
  nv_lcnf_ba_empty nv_lcnf_ba_push_excl nv_lcnf_ba_push_shared nv_lcnf_ba_set_excl
  nv_lcnf_ba_get_and_cmp nv_lcnf_array_push_excl nv_lcnf_array_push_shared
  nv_lcnf_array_ops_and_oob)

end LeanQbe.T.LeanLCNF

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

open LeanQbe.T

public theorem has_r2_inc_obj {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2_inc_obj" r2IncObjSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 0) rfl) rfl

public theorem has_r2_dec_obj {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2_dec_obj" r2DecObjSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 1) rfl) rfl

public theorem has_r2_mem_copy_bytes {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2_mem_copy_bytes" r2MemCopyBytesSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 2) rfl) rfl

public theorem has_r2_cmp_byte_slices {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2_cmp_byte_slices" r2CmpByteSlicesSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 3) rfl) rfl

public theorem has_lcnf_oob {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_oob" lcnfOobSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 4) rfl) rfl

public theorem has_r2_alloc_sarray {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2_alloc_sarray" r2AllocSarraySpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 5) rfl) rfl

public theorem has_lcnf_ba_empty {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ba_empty" lcnfBaEmptySpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 7) rfl) rfl

public theorem has_lcnf_ba_mk_empty {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ba_mk_empty" lcnfBaMkEmptySpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 8) rfl) rfl

public theorem has_lcnf_ba_mk {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ba_mk" lcnfBaMkSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 9) rfl) rfl

public theorem has_lcnf_ba_get {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ba_get" lcnfBaGetSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 10) rfl) rfl

public theorem has_lcnf_ba_set {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ba_set" lcnfBaSetSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 11) rfl) rfl

public theorem has_lcnf_ba_push {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ba_push" lcnfBaPushSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 12) rfl) rfl

public theorem has_lcnf_ba_cmp_op {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ba_cmp_op" lcnfBaCmpOpSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 13) rfl) rfl

public theorem has_r2_alloc_array {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2_alloc_array" r2AllocArraySpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 14) rfl) rfl

public theorem has_lcnf_array_mk_empty {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_array_mk_empty" lcnfArrayMkEmptySpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 16) rfl) rfl

public theorem has_lcnf_array_get {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_array_get" lcnfArrayGetSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 17) rfl) rfl

public theorem has_lcnf_array_set {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_array_set" lcnfArraySetSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 18) rfl) rfl

public theorem has_lcnf_array_push {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_array_push" lcnfArrayPushSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 19) rfl) rfl

public theorem has_lcnf_array_pop {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_array_pop" lcnfArrayPopSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 20) rfl) rfl

public theorem has_lcnf_array_swap {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_array_swap" lcnfArraySwapSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 21) rfl) rfl

end LeanQbe.T.LeanLCNF.Runtime.Spec.Containers