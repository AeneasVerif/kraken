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
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.L3aHelpers
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.L3bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.r2_inc_obj
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.r2_dec_obj
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.r2_mem_copy_bytes
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.r2_cmp_byte_slices
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.lcnf_oob
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.r2_alloc_sarray
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.r2_ensure_excl_ba
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.lcnf_ba_empty
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.lcnf_ba_mk_empty
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.lcnf_ba_mk
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.lcnf_ba_get
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.lcnf_ba_set
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.lcnf_ba_push
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.lcnf_ba_cmp_op
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.r2_alloc_array
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.r2_ensure_excl_array
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.lcnf_array_mk_empty
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.lcnf_array_get
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.lcnf_array_set
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.lcnf_array_push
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

private theorem allFns_of_forall {P : Fn → Prop} :
    ∀ {fs : List Fn}, (∀ f ∈ fs, P f) → AllFns P fs
  | [], _ => trivial
  | f :: _, h => ⟨h f List.mem_cons_self, allFns_of_forall fun g hg => h g (.tail _ hg)⟩

/-- Signature list of `Runtime.Spec.Containers.specs` matches `rtR2Mod.fns` 1-to-1. -/
public theorem specs_sigs :
    Runtime.Spec.Containers.specs.map SpecEntry.sig = rtR2Mod.fns.map Fn.sig := rfl

/-- Canonical segment certificate for `rtR2Mod` (`22` functions, `4` R0 externs). -/
public theorem cert :
    SegCert Runtime.Spec.Containers.externSpecs rtR2Mod.fns Runtime.Spec.Containers.specs := by
  intro Γ hExt hOwn
  have hAlloc := Runtime.Spec.Containers.has_lcnf_alloc hExt
  have hFree := Runtime.Spec.Containers.has_lcnf_free_obj hExt
  have hDecCold := Runtime.Spec.Containers.has_lcnf_dec_ref_cold hExt
  have hMarkPers := Runtime.Spec.Containers.has_lcnf_mark_persistent hExt
  have hIncObj := has_r2_inc_obj hOwn
  have hDecObj := has_r2_dec_obj hOwn
  have hMemCpy := has_r2_mem_copy_bytes hOwn
  have hCmpSlices := has_r2_cmp_byte_slices hOwn
  have hAllocSarr := has_r2_alloc_sarray hOwn
  have hExclBa := has_r2_ensure_excl_ba hOwn
  have hAllocArr := has_r2_alloc_array hOwn
  have hExclArr := has_r2_ensure_excl_array hOwn
  simp only [TableImpl, rtR2Mod, rtR2_fns, Runtime.Spec.Containers.specs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, r2_inc_obj_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, r2_dec_obj_wp Γ hDecCold⟩,
    ⟨⟨rfl, rfl, rfl⟩, r2_mem_copy_bytes_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, r2_cmp_byte_slices_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lcnf_oob_wp Γ hIncObj⟩,
    ⟨⟨rfl, rfl, rfl⟩, r2_alloc_sarray_wp Γ hAlloc⟩,
    ⟨⟨rfl, rfl, rfl⟩, r2_ensure_excl_ba_wp Γ hAllocSarr hMemCpy hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lcnf_ba_empty_wp Γ hAllocSarr hMarkPers⟩,
    ⟨⟨rfl, rfl, rfl⟩, lcnf_ba_mk_empty_wp Γ hAllocSarr⟩,
    ⟨⟨rfl, rfl, rfl⟩, lcnf_ba_mk_wp Γ hAllocSarr hDecObj⟩,
    ⟨⟨rfl, rfl, rfl⟩, lcnf_ba_get_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lcnf_ba_set_wp Γ hExclBa⟩,
    ⟨⟨rfl, rfl, rfl⟩, lcnf_ba_push_wp Γ hExclBa⟩,
    ⟨⟨rfl, rfl, rfl⟩, lcnf_ba_cmp_op_wp Γ hCmpSlices⟩,
    ⟨⟨rfl, rfl, rfl⟩, r2_alloc_array_wp Γ hAlloc⟩,
    ⟨⟨rfl, rfl, rfl⟩, r2_ensure_excl_array_wp Γ hAllocArr hIncObj hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lcnf_array_mk_empty_wp Γ hAllocArr⟩,
    ⟨⟨rfl, rfl, rfl⟩, lcnf_array_get_wp Γ hIncObj⟩,
    ⟨⟨rfl, rfl, rfl⟩, lcnf_array_set_wp Γ hExclArr hDecObj⟩,
    ⟨⟨rfl, rfl, rfl⟩, lcnf_array_push_wp Γ hExclArr⟩,
    ⟨⟨rfl, rfl, rfl⟩, lcnf_array_pop_wp Γ hExclArr hDecObj⟩,
    ⟨⟨rfl, rfl, rfl⟩, lcnf_array_swap_wp Γ hExclArr⟩, trivial⟩

/-- Canonical `26`-row environment for `rtR2Mod` (`specs ++ externSpecs`). -/
public abbrev rtR2Env : Env := Env.ofTable Runtime.Spec.Containers.allSpecs

/-- `rtR2Env` satisfies all `22` own `Containers` specification rows. -/
public theorem rtR2Env_sat : rtR2Env.Sat Runtime.Spec.Containers.specs :=
  Env.Sat.ofTable Runtime.Spec.Containers.allSpecs_nodup (fun _ h => List.mem_append_left _ h)

/-- `rtR2Env` satisfies the `4` R0 extern specification rows. -/
public theorem rtR2Env_sat_extern : rtR2Env.Sat Runtime.Spec.Containers.externSpecs :=
  Env.Sat.ofTable Runtime.Spec.Containers.allSpecs_nodup (fun _ h => List.mem_append_right _ h)

/-- Every function in `rtR2Mod` is well-formed. -/
public theorem rtR2Mod_allFns_wf : AllFns Fn.Wf rtR2Mod.fns :=
  allFns_of_forall rtR2_fns_wf

/-- Table implementation witness for `rtR2Mod` under canonical `rtR2Env`. -/
public theorem rtR2Mod_tableImpl :
    TableImpl rtR2Env rtR2Mod.fns Runtime.Spec.Containers.allSpecs := by
  have hseg := cert rtR2Env rtR2Env_sat_extern rtR2Env_sat
  simpa [TableImpl, rtR2Mod, rtR2_fns, Runtime.Spec.Containers.allSpecs,
    Runtime.Spec.Containers.specs] using hseg

/-- Whole-module soundness proof for `rtR2Mod` under canonical `rtR2Env`. -/
public theorem rtR2Mod_moduleOk : ModuleOk rtR2Env rtR2Mod :=
  Env.ofTable_moduleOk rtR2_checkAcyclic rtR2Mod_allFns_wf rtR2Mod_tableImpl

/-- Per-function soundness lookup for any function in `rtR2Mod` under `rtR2Env`. -/
public theorem rtR2Mod_fn_sound {fn : Fn} (hfn : fn ∈ rtR2Mod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : rtR2Env fn.name fn.as fn.rs xs m Q X) :
    Func.wp rtR2Env fn.body xs m Q X :=
  Env.ofTable_sound (Module.fns_namesNodup_of_checkAcyclic rtR2_checkAcyclic)
    rtR2Mod_tableImpl fn hfn xs m Q X hspec

public theorem r2_inc_obj_sound :
    ∀ xs m Q X, r2IncObjSpec xs m Q X → Func.wp rtR2Env r2_inc_obj_body xs m Q X :=
  r2_inc_obj_wp rtR2Env

public theorem r2_dec_obj_sound :
    ∀ xs m Q X, r2DecObjSpec xs m Q X → Func.wp rtR2Env r2_dec_obj_body xs m Q X :=
  r2_dec_obj_wp rtR2Env (Runtime.Spec.Containers.has_lcnf_dec_ref_cold rtR2Env_sat_extern)

public theorem r2_mem_copy_bytes_sound :
    ∀ xs m Q X, r2MemCopyBytesSpec xs m Q X → Func.wp rtR2Env r2_mem_copy_bytes_body xs m Q X :=
  r2_mem_copy_bytes_wp rtR2Env

public theorem r2_cmp_byte_slices_sound :
    ∀ xs m Q X,
      r2CmpByteSlicesSpec xs m Q X → Func.wp rtR2Env r2_cmp_byte_slices_body xs m Q X :=
  r2_cmp_byte_slices_wp rtR2Env

public theorem lcnf_oob_sound :
    ∀ xs m Q X, lcnfOobSpec xs m Q X → Func.wp rtR2Env lcnf_oob_body xs m Q X :=
  lcnf_oob_wp rtR2Env (has_r2_inc_obj rtR2Env_sat)

public theorem r2_alloc_sarray_sound :
    ∀ xs m Q X, r2AllocSarraySpec xs m Q X → Func.wp rtR2Env r2_alloc_sarray_body xs m Q X :=
  r2_alloc_sarray_wp rtR2Env (Runtime.Spec.Containers.has_lcnf_alloc rtR2Env_sat_extern)

public theorem r2_ensure_excl_ba_sound :
    ∀ xs m Q X,
      r2EnsureExclBaSpec xs m Q X → Func.wp rtR2Env r2_ensure_excl_ba_body xs m Q X :=
  r2_ensure_excl_ba_wp rtR2Env (has_r2_alloc_sarray rtR2Env_sat)
    (has_r2_mem_copy_bytes rtR2Env_sat)
    (Runtime.Spec.Containers.has_lcnf_free_obj rtR2Env_sat_extern)

public theorem lcnf_ba_empty_sound :
    ∀ xs m Q X, lcnfBaEmptySpec xs m Q X → Func.wp rtR2Env lcnf_ba_empty_body xs m Q X :=
  lcnf_ba_empty_wp rtR2Env (has_r2_alloc_sarray rtR2Env_sat)
    (Runtime.Spec.Containers.has_lcnf_mark_persistent rtR2Env_sat_extern)

public theorem lcnf_ba_mk_empty_sound :
    ∀ xs m Q X, lcnfBaMkEmptySpec xs m Q X → Func.wp rtR2Env lcnf_ba_mk_empty_body xs m Q X :=
  lcnf_ba_mk_empty_wp rtR2Env (has_r2_alloc_sarray rtR2Env_sat)

public theorem lcnf_ba_mk_sound :
    ∀ xs m Q X, lcnfBaMkSpec xs m Q X → Func.wp rtR2Env lcnf_ba_mk_body xs m Q X :=
  lcnf_ba_mk_wp rtR2Env (has_r2_alloc_sarray rtR2Env_sat) (has_r2_dec_obj rtR2Env_sat)

public theorem lcnf_ba_get_sound :
    ∀ xs m Q X, lcnfBaGetSpec xs m Q X → Func.wp rtR2Env lcnf_ba_get_body xs m Q X :=
  lcnf_ba_get_wp rtR2Env

public theorem lcnf_ba_set_sound :
    ∀ xs m Q X, lcnfBaSetSpec xs m Q X → Func.wp rtR2Env lcnf_ba_set_body xs m Q X :=
  lcnf_ba_set_wp rtR2Env (has_r2_ensure_excl_ba rtR2Env_sat)

public theorem lcnf_ba_push_sound :
    ∀ xs m Q X, lcnfBaPushSpec xs m Q X → Func.wp rtR2Env lcnf_ba_push_body xs m Q X :=
  lcnf_ba_push_wp rtR2Env (has_r2_ensure_excl_ba rtR2Env_sat)

public theorem lcnf_ba_cmp_op_sound :
    ∀ xs m Q X, lcnfBaCmpOpSpec xs m Q X → Func.wp rtR2Env lcnf_ba_cmp_op_body xs m Q X :=
  lcnf_ba_cmp_op_wp rtR2Env (has_r2_cmp_byte_slices rtR2Env_sat)

public theorem r2_alloc_array_sound :
    ∀ xs m Q X, r2AllocArraySpec xs m Q X → Func.wp rtR2Env r2_alloc_array_body xs m Q X :=
  r2_alloc_array_wp rtR2Env (Runtime.Spec.Containers.has_lcnf_alloc rtR2Env_sat_extern)

public theorem r2_ensure_excl_array_sound :
    ∀ xs m Q X,
      r2EnsureExclArraySpec xs m Q X → Func.wp rtR2Env r2_ensure_excl_array_body xs m Q X :=
  r2_ensure_excl_array_wp rtR2Env (has_r2_alloc_array rtR2Env_sat) (has_r2_inc_obj rtR2Env_sat)
    (Runtime.Spec.Containers.has_lcnf_free_obj rtR2Env_sat_extern)

public theorem lcnf_array_mk_empty_sound :
    ∀ xs m Q X,
      lcnfArrayMkEmptySpec xs m Q X → Func.wp rtR2Env lcnf_array_mk_empty_body xs m Q X :=
  lcnf_array_mk_empty_wp rtR2Env (has_r2_alloc_array rtR2Env_sat)

public theorem lcnf_array_get_sound :
    ∀ xs m Q X, lcnfArrayGetSpec xs m Q X → Func.wp rtR2Env lcnf_array_get_body xs m Q X :=
  lcnf_array_get_wp rtR2Env (has_r2_inc_obj rtR2Env_sat)

public theorem lcnf_array_set_sound :
    ∀ xs m Q X, lcnfArraySetSpec xs m Q X → Func.wp rtR2Env lcnf_array_set_body xs m Q X :=
  lcnf_array_set_wp rtR2Env (has_r2_ensure_excl_array rtR2Env_sat) (has_r2_dec_obj rtR2Env_sat)

public theorem lcnf_array_push_sound :
    ∀ xs m Q X, lcnfArrayPushSpec xs m Q X → Func.wp rtR2Env lcnf_array_push_body xs m Q X :=
  lcnf_array_push_wp rtR2Env (has_r2_ensure_excl_array rtR2Env_sat)

public theorem lcnf_array_pop_sound :
    ∀ xs m Q X, lcnfArrayPopSpec xs m Q X → Func.wp rtR2Env lcnf_array_pop_body xs m Q X :=
  lcnf_array_pop_wp rtR2Env (has_r2_ensure_excl_array rtR2Env_sat) (has_r2_dec_obj rtR2Env_sat)

public theorem lcnf_array_swap_sound :
    ∀ xs m Q X, lcnfArraySwapSpec xs m Q X → Func.wp rtR2Env lcnf_array_swap_body xs m Q X :=
  lcnf_array_swap_wp rtR2Env (has_r2_ensure_excl_array rtR2Env_sat)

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
  ptr_add_nat_r2 bv64_and1_zero_of_mod8 r2_bv64_mul8_eq_ofNat bv64_8mul_eq_ofNat
  bv64_setWidth8_ofNat uint8_ofNat_setWidth8 bytes_nil_eq bytes_singleton_eq_cell8
  bytes_append bytes_split2 store_bytes_at_bv region_pop_byte region_pop_store_byte
  byte_to_region rtC0Inv_hdr_focus rtC0Inv_load_s_ba_empty rtC0Inv_store_s_ba_empty
  lcnfObjMem_header_body r2_lcnfObjMem_load_header lcnfObjMem_store_rc
  lcnfObjHeader_add1 lcnfObjHeader_sub1 lcnfObjMem_sarray_eq lcnfObjMem_array_eq
  cell64_sep_ne lcnfHeap_addr_ne lcnfHeap_nodup_addrs nodup_addr_eq_of_mem
  nonPersistRefs_foldl_shift nonPersistRefs_cons nonPersistRefs_append
  nonPersistRefs_focus handlesRcSound_exclusive_no_aliases
  lcnfObjMem_array_incChildren_map incChildrenObjs_length lcnfObjMem_incChildren_step
  align8_idemp baAllocBytes_ge baAllocBytes_mod8 ba_sz_mask_toNat mkBaObj_totalBytes
  mkBaObj_mem_of_parts lcnfObjMem_mkBaObj_eq_of_canon lcnfObjMem_sarray_elim
  u64ListBytes u64ListBytes_length bytesSeq bytesSeq_of_bytes nvRtAddr nvArenaCap nvHdr nvRtSt
  nvR2HdrWords nvR2RtBytes nvR2RtBytes_length nvRtSt_inv_mem nvRtSt_inv
  nvBa1Addr nvBa1 nvBa1Bytes nvBa2Addr nvBa2 nvBa2Bytes nvBaSlabMem
  nvArr1Addr nvArr1 nvArr1Bytes nvArr2Addr nvArr2 nvArr2Bytes nvArrSlabMem)

export LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers (
  r2_c0_load_cell64 r2_c0_store_cell64 r2_c0_load_cell64_add8 r2_c0_store_cell64_add8
  r2_c0_load_cell64_add16 r2_c0_store_cell64_add16
  r2_c0_load_array64_mul8 r2_c0_store_array64_mul8
  r2_c0_load_array64_add24_mul8 r2_c0_store_array64_add24_mul8
  r2_c0_load_bytes_bv r2_c0_load_bytes_add24 r2_c0_store_bytes_bv r2_c0_store_bytes_add24
  uint8_ofNat_truncate8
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