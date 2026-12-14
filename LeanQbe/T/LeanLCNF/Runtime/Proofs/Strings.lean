/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Strings
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Strings
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.StringsNv
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.L4dHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.BasicOps
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.r2b_utf8_decode_cp
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.lcnf_string_push
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.lcnf_string_append
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.lcnf_string_pos_op
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.lcnf_string_to_list
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.lcnf_string_mk
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.lcnf_ba_data
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.lcnf_array_mk
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.lcnf_array_to_list
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.lcnf_array_replicate
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.lcnf_nat_to_str

/-!
# Segment Certificate Hub for `Strings` (`Runtime.Proofs.Strings`)

Upward-only hub assembling `specs_sigs`, `SegCert Runtime.Spec.Strings.externSpecs
rtR2bMod.fns Runtime.Spec.Strings.specs`, `rtR2bEnv`, `rtR2bMod_moduleOk`, `<fn>_sound`, and
concrete `Mem 64` non-vacuity theorems from the `19` per-function leaf WP proofs (`0` `public
section`, `0` legacy imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

private theorem has_at {Γ : Env} {ts : List SpecEntry} (h : Γ.Sat ts) (i : Nat)
    {f : Sym} {as bs : List Ty} {S : Spec as bs}
    (he : ts[i]? = some ⟨f, as, bs, S, false⟩) :
    Γ.Has f S :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? he) rfl

private theorem allSpecs_nodup :
    (Runtime.Spec.Strings.allSpecs.map SpecEntry.name).Nodup :=
  listNodup_nodup (by decide)

/-- Signature list of `Runtime.Spec.Strings.specs` matches `rtR2bMod.fns` 1-to-1. -/
public theorem specs_sigs :
    Runtime.Spec.Strings.specs.map SpecEntry.sig = rtR2bMod.fns.map Fn.sig := rfl

/-- Canonical segment certificate for `rtR2bMod` (`19` functions, `10` R0/R2 externs). -/
public theorem cert :
    SegCert Runtime.Spec.Strings.externSpecs rtR2bMod.fns Runtime.Spec.Strings.specs := by
  intro Γ hExt hOwn
  have hAlloc := has_at hExt 0 rfl
  have hFree := has_at hExt 1 rfl
  have hMarkPers := has_at hExt 3 rfl
  have hIncObj := has_at hExt 4 rfl
  have hDecObj := has_at hExt 5 rfl
  have hMemCpy := has_at hExt 6 rfl
  have hCmpSlices := has_at hExt 7 rfl
  have hAllocSarr := has_at hExt 8 rfl
  have hAllocArr := has_at hExt 9 rfl
  have hAllocMpz := has_at hOwn 0 rfl
  have hStrAllocCap := has_at hOwn 1 rfl
  have hUtf8Len := has_at hOwn 2 rfl
  have hUtf8Write := has_at hOwn 3 rfl
  have hDecodeStep := has_at hOwn 4 rfl
  have hDecodeCp := has_at hOwn 5 rfl
  exact segRow (r2b_alloc_mpz_wp Γ hAlloc) <| segRow (r2b_str_alloc_cap_wp Γ hAlloc) <|
    segRow (r2b_utf8_len_wp Γ) <| segRow (r2b_utf8_write_wp Γ) <|
    segRow (r2b_utf8_decode_step_wp Γ) <| segRow (r2b_utf8_decode_cp_wp Γ) <|
    segRow (lcnf_str_alloc_wp Γ hStrAllocCap) <| segRow (lcnf_char_op_wp Γ hUtf8Len) <|
    segRow (lcnf_string_push_wp Γ hUtf8Len hUtf8Write hStrAllocCap hMemCpy hDecObj) <|
    segRow (lcnf_string_append_wp Γ hStrAllocCap hMemCpy hDecObj) <|
    segRow (lcnf_string_cmp_op_wp Γ hCmpSlices) <|
    segRow (lcnf_string_pos_op_wp Γ hAllocMpz hStrAllocCap hDecodeStep hDecodeCp hMemCpy) <|
    segRow (lcnf_string_to_list_wp Γ hDecodeCp hDecodeStep hAlloc hDecObj) <|
    segRow (lcnf_string_mk_wp Γ hUtf8Len hStrAllocCap hUtf8Write hDecObj) <|
    segRow (lcnf_ba_data_wp Γ hAllocArr hDecObj) <|
    segRow (lcnf_array_mk_wp Γ hAllocArr hIncObj hDecObj) <|
    segRow (lcnf_array_to_list_wp Γ hIncObj hAlloc hDecObj) <|
    segRow (lcnf_array_replicate_wp Γ hAllocArr hDecObj hMarkPers) <|
    segRow (lcnf_nat_to_str_wp Γ hStrAllocCap hAllocMpz hAllocSarr hDecObj hFree)

/-- Canonical `29`-row environment for `rtR2bMod` (`specs ++ externSpecs`). -/
public abbrev rtR2bEnv : Env := Env.ofTable Runtime.Spec.Strings.allSpecs

/-- `rtR2bEnv` satisfies all `19` own `Strings` specification rows. -/
public theorem rtR2bEnv_sat : rtR2bEnv.Sat Runtime.Spec.Strings.specs :=
  segEnv_sat allSpecs_nodup

/-- `rtR2bEnv` satisfies the `10` R0/R2 extern specification rows. -/
public theorem rtR2bEnv_sat_extern : rtR2bEnv.Sat Runtime.Spec.Strings.externSpecs :=
  segEnv_sat_extern allSpecs_nodup

/-- Every function in `rtR2bMod` is well-formed. -/
public theorem rtR2bMod_allFns_wf : AllFns Fn.Wf rtR2bMod.fns :=
  allFns_of_forall rtR2b_fns_wf

/-- Table implementation witness for `rtR2bMod` under canonical `rtR2bEnv`. -/
public theorem rtR2bMod_tableImpl :
    TableImpl rtR2bEnv rtR2bMod.fns Runtime.Spec.Strings.allSpecs :=
  segMod_tableImpl cert allSpecs_nodup

/-- Whole-module soundness proof for `rtR2bMod` under canonical `rtR2bEnv`. -/
public theorem rtR2bMod_moduleOk : ModuleOk rtR2bEnv rtR2bMod :=
  segMod_moduleOk rtR2b_checkAcyclic rtR2bMod_allFns_wf rtR2bMod_tableImpl

/-- Per-function soundness lookup for any function in `rtR2bMod` under `rtR2bEnv`. -/
public theorem rtR2bMod_fn_sound {fn : Fn} (hfn : fn ∈ rtR2bMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : rtR2bEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp rtR2bEnv fn.body xs m Q X :=
  segMod_fn_sound rtR2b_checkAcyclic rtR2bMod_tableImpl hfn hspec

public theorem r2b_alloc_mpz_sound :
    ∀ xs m Q X, r2bAllocMpzSpec xs m Q X → Func.wp rtR2bEnv r2b_alloc_mpz_body xs m Q X :=
  r2b_alloc_mpz_wp rtR2bEnv (has_at rtR2bEnv_sat_extern 0 rfl)

public theorem r2b_str_alloc_cap_sound :
    ∀ xs m Q X,
      r2bStrAllocCapSpec xs m Q X → Func.wp rtR2bEnv r2b_str_alloc_cap_body xs m Q X :=
  r2b_str_alloc_cap_wp rtR2bEnv (has_at rtR2bEnv_sat_extern 0 rfl)

public theorem r2b_utf8_len_sound :
    ∀ xs m Q X, r2bUtf8LenSpec xs m Q X → Func.wp rtR2bEnv r2b_utf8_len_body xs m Q X :=
  r2b_utf8_len_wp rtR2bEnv

public theorem r2b_utf8_write_sound :
    ∀ xs m Q X, r2bUtf8WriteSpec xs m Q X → Func.wp rtR2bEnv r2b_utf8_write_body xs m Q X :=
  r2b_utf8_write_wp rtR2bEnv

public theorem r2b_utf8_decode_step_sound :
    ∀ xs m Q X,
      r2bUtf8DecodeStepSpec xs m Q X → Func.wp rtR2bEnv r2b_utf8_decode_step_body xs m Q X :=
  r2b_utf8_decode_step_wp rtR2bEnv

public theorem r2b_utf8_decode_cp_sound :
    ∀ xs m Q X,
      r2bUtf8DecodeCpSpec xs m Q X → Func.wp rtR2bEnv r2b_utf8_decode_cp_body xs m Q X :=
  r2b_utf8_decode_cp_wp rtR2bEnv

public theorem lcnf_str_alloc_sound :
    ∀ xs m Q X, lcnfStrAllocSpec xs m Q X → Func.wp rtR2bEnv lcnf_str_alloc_body xs m Q X :=
  lcnf_str_alloc_wp rtR2bEnv (has_at rtR2bEnv_sat 1 rfl)

public theorem lcnf_char_op_sound :
    ∀ xs m Q X, lcnfCharOpSpec xs m Q X → Func.wp rtR2bEnv lcnf_char_op_body xs m Q X :=
  lcnf_char_op_wp rtR2bEnv (has_at rtR2bEnv_sat 2 rfl)

public theorem lcnf_string_push_sound :
    ∀ xs m Q X, lcnfStringPushSpec xs m Q X → Func.wp rtR2bEnv lcnf_string_push_body xs m Q X :=
  lcnf_string_push_wp rtR2bEnv (has_at rtR2bEnv_sat 2 rfl) (has_at rtR2bEnv_sat 3 rfl)
    (has_at rtR2bEnv_sat 1 rfl)
    (has_at rtR2bEnv_sat_extern 6 rfl)
    (has_at rtR2bEnv_sat_extern 5 rfl)

public theorem lcnf_string_append_sound :
    ∀ xs m Q X,
      lcnfStringAppendSpec xs m Q X → Func.wp rtR2bEnv lcnf_string_append_body xs m Q X :=
  lcnf_string_append_wp rtR2bEnv (has_at rtR2bEnv_sat 1 rfl)
    (has_at rtR2bEnv_sat_extern 6 rfl)
    (has_at rtR2bEnv_sat_extern 5 rfl)

public theorem lcnf_string_cmp_op_sound :
    ∀ xs m Q X,
      lcnfStringCmpOpSpec xs m Q X → Func.wp rtR2bEnv lcnf_string_cmp_op_body xs m Q X :=
  lcnf_string_cmp_op_wp rtR2bEnv (has_at rtR2bEnv_sat_extern 7 rfl)

public theorem lcnf_string_pos_op_sound :
    ∀ xs m Q X,
      lcnfStringPosOpSpec xs m Q X → Func.wp rtR2bEnv lcnf_string_pos_op_body xs m Q X :=
  lcnf_string_pos_op_wp rtR2bEnv (has_at rtR2bEnv_sat 0 rfl)
    (has_at rtR2bEnv_sat 1 rfl) (has_at rtR2bEnv_sat 4 rfl)
    (has_at rtR2bEnv_sat 5 rfl)
    (has_at rtR2bEnv_sat_extern 6 rfl)

public theorem lcnf_string_to_list_sound :
    ∀ xs m Q X,
      lcnfStringToListSpec xs m Q X → Func.wp rtR2bEnv lcnf_string_to_list_body xs m Q X :=
  lcnf_string_to_list_wp rtR2bEnv (has_at rtR2bEnv_sat 5 rfl)
    (has_at rtR2bEnv_sat 4 rfl)
    (has_at rtR2bEnv_sat_extern 0 rfl)
    (has_at rtR2bEnv_sat_extern 5 rfl)

public theorem lcnf_string_mk_sound :
    ∀ xs m Q X, lcnfStringMkSpec xs m Q X → Func.wp rtR2bEnv lcnf_string_mk_body xs m Q X :=
  lcnf_string_mk_wp rtR2bEnv (has_at rtR2bEnv_sat 2 rfl) (has_at rtR2bEnv_sat 1 rfl)
    (has_at rtR2bEnv_sat 3 rfl) (has_at rtR2bEnv_sat_extern 5 rfl)

public theorem lcnf_ba_data_sound :
    ∀ xs m Q X, lcnfBaDataSpec xs m Q X → Func.wp rtR2bEnv lcnf_ba_data_body xs m Q X :=
  lcnf_ba_data_wp rtR2bEnv (has_at rtR2bEnv_sat_extern 9 rfl)
    (has_at rtR2bEnv_sat_extern 5 rfl)

public theorem lcnf_array_mk_sound :
    ∀ xs m Q X, lcnfArrayMkSpec xs m Q X → Func.wp rtR2bEnv lcnf_array_mk_body xs m Q X :=
  lcnf_array_mk_wp rtR2bEnv (has_at rtR2bEnv_sat_extern 9 rfl)
    (has_at rtR2bEnv_sat_extern 4 rfl)
    (has_at rtR2bEnv_sat_extern 5 rfl)

public theorem lcnf_array_to_list_sound :
    ∀ xs m Q X,
      lcnfArrayToListSpec xs m Q X → Func.wp rtR2bEnv lcnf_array_to_list_body xs m Q X :=
  lcnf_array_to_list_wp rtR2bEnv (has_at rtR2bEnv_sat_extern 4 rfl)
    (has_at rtR2bEnv_sat_extern 0 rfl)
    (has_at rtR2bEnv_sat_extern 5 rfl)

public theorem lcnf_array_replicate_sound :
    ∀ xs m Q X,
      lcnfArrayReplicateSpec xs m Q X → Func.wp rtR2bEnv lcnf_array_replicate_body xs m Q X :=
  lcnf_array_replicate_wp rtR2bEnv (has_at rtR2bEnv_sat_extern 9 rfl)
    (has_at rtR2bEnv_sat_extern 5 rfl)
    (has_at rtR2bEnv_sat_extern 3 rfl)

public theorem lcnf_nat_to_str_sound :
    ∀ xs m Q X, lcnfNatToStrSpec xs m Q X → Func.wp rtR2bEnv lcnf_nat_to_str_body xs m Q X :=
  lcnf_nat_to_str_wp rtR2bEnv (has_at rtR2bEnv_sat 1 rfl)
    (has_at rtR2bEnv_sat 0 rfl) (has_at rtR2bEnv_sat_extern 8 rfl)
    (has_at rtR2bEnv_sat_extern 5 rfl)
    (has_at rtR2bEnv_sat_extern 1 rfl)

/-- Concrete `Mem 64` NV (`XPost := False`): `lcnf_char_op`. -/
public theorem nv_lcnf_char_op :
    Func.wp rtR2bEnv lcnf_char_op_body (nvRtAddr, 0#64, boxNat 0x03b1, ())
      (nvR2RtBytes.At nvRtAddr)
      (fun (r, _) m' => r = 0x03b1#64 ∧ m' = nvR2RtBytes.At nvRtAddr)
      (fun _ _ _ _ => False) ∧
    Func.wp rtR2bEnv lcnf_char_op_body (nvRtAddr, 1#64, 0x1f600#64, ())
      (nvR2RtBytes.At nvRtAddr)
      (fun (r, _) m' => r = boxNat 4 ∧ m' = nvR2RtBytes.At nvRtAddr)
      (fun _ _ _ _ => False) :=
  nv_lcnf_char_op_of lcnf_char_op_sound

/-- Concrete `Mem 64` NV (`XPost := False`): `lcnf_str_alloc`. -/
public theorem nv_lcnf_str_alloc :
    Func.wp rtR2bEnv lcnf_str_alloc_body (nvRtAddr, 4#64, 3#64, ())
      (nvR2RtBytes.At nvRtAddr)
      (fun (p, _) m' => p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧
        ∃ st', st'.PreservesMeta nvRtSt ∧ st'.rem ≤ nvRtSt.rem ∧
          (rtC0Inv nvRtAddr st' ⋆ cell64 p strHeaderWord ⋆ cell64 (p + 8#64) 5#64 ⋆
            cell64 (p + 16#64) 5#64 ⋆ cell64 (p + 24#64) 3#64 ⋆
            region (p + 32#64) 4 ⋆ bytes (p + 36#64) [0] ⋆
            region (p + 37#64) (strAllocBytes 5 - 37)) m')
      (fun _ _ _ _ => False) :=
  nv_lcnf_str_alloc_of lcnf_str_alloc_sound

/-- Concrete `Mem 64` NV (`XPost := False`): `lcnf_string_push`. -/
public theorem nv_lcnf_string_push :
    Func.wp rtR2bEnv lcnf_string_push_body (nvRtAddr, nvStr1Addr, 67#64, ())
      nvStrSlabMem
      (fun (r, _) m' => r = nvStr1Addr ∧
        (rtC0Inv nvRtAddr nvRtSt ⋆
          lcnfObjMem (mkStrObj nvStr1Addr 1#32 8 [65, 66, 67] 3) ⋆
          lcnfObjMem nvStr2) m')
      (fun _ _ _ _ => False) :=
  nv_lcnf_string_push_of lcnf_string_push_sound

/-- Concrete `Mem 64` NV (`XPost := False`): `lcnf_string_append`. -/
public theorem nv_lcnf_string_append :
    Func.wp rtR2bEnv lcnf_string_append_body (nvRtAddr, nvStr1Addr, nvStr2Addr, ())
      nvStrSlabMem
      (fun (r, _) m' => r = nvStr1Addr ∧
        (rtC0Inv nvRtAddr nvRtSt ⋆
          lcnfHeap [mkStrObj nvStr1Addr 1#32 8 [65, 66, 65, 67] 4, nvStr2]) m')
      (fun _ _ _ _ => False) :=
  nv_lcnf_string_append_of lcnf_string_append_sound

/-- Concrete `Mem 64` NV (`XPost := False`): `lcnf_string_cmp_op`. -/
public theorem nv_lcnf_string_cmp_op :
    Func.wp rtR2bEnv lcnf_string_cmp_op_body (nvRtAddr, 1#64, nvStr1Addr, nvStr2Addr, ())
      nvStrSlabMem
      (fun (r, _) m' => r = 1#64 ∧ m' = nvStrSlabMem)
      (fun _ _ _ _ => False) :=
  nv_lcnf_string_cmp_op_of lcnf_string_cmp_op_sound

/-- Concrete `Mem 64` NV (`XPost := False`): `lcnf_string_pos_op`. -/
public theorem nv_lcnf_string_pos_op :
    Func.wp rtR2bEnv lcnf_string_pos_op_body
      (nvRtAddr, 0#64, nvStr1Addr, boxNat 1, 0#64, ()) nvStrSlabMem
      (fun (r, _) m' => r = 66#64 ∧
        (rtC0Inv nvRtAddr nvRtSt ⋆ lcnfObjMem nvStr1 ⋆ lcnfObjMem nvStr2) m')
      (fun _ _ _ _ => False) :=
  nv_lcnf_string_pos_op_of lcnf_string_pos_op_sound

/-- Concrete `Mem 64` NV (`XPost := False`): `lcnf_string_to_list`. -/
public theorem nv_lcnf_string_to_list :
    Func.wp rtR2bEnv lcnf_string_to_list_body (nvRtAddr, nvStr1Addr, ())
      nvStrSlabMem
      (fun (res, _) m' => ∃ st' resObjs objs',
        st'.PreservesMeta nvRtSt ∧ st'.rem ≤ nvRtSt.rem ∧
        ExclListMem res [boxNat 65, boxNat 66] resObjs ∧ DecObjRel nvStr1Addr [nvStr1] objs' ∧
        (rtC0Inv nvRtAddr st' ⋆ lcnfHeap resObjs ⋆ lcnfHeap objs' ⋆ lcnfObjMem nvStr2) m')
      (fun _ _ _ _ => False) :=
  nv_lcnf_string_to_list_of lcnf_string_to_list_sound

/-- Concrete `Mem 64` NV (`XPost := False`): `lcnf_string_mk`. -/
public theorem nv_lcnf_string_mk :
    Func.wp rtR2bEnv lcnf_string_mk_body (nvRtAddr, nvNode1Addr, ())
      nvConsListSlabMem
      (fun (r, _) m' => r ≠ 0#64 ∧ r.toNat % 8 = 0 ∧
        ∃ st' objs', st'.PreservesMeta nvRtSt ∧ st'.rem ≤ nvRtSt.rem ∧
          DecObjRel nvNode1Addr [nvNode1, nvNode2] objs' ∧
          (rtC0Inv nvRtAddr st' ⋆ lcnfObjMem (mkStrObj r 1#32 3 [65, 66] 2) ⋆
            lcnfHeap objs') m')
      (fun _ _ _ _ => False) :=
  nv_lcnf_string_mk_of lcnf_string_mk_sound

/-- Concrete `Mem 64` NV (`XPost := False`): `lcnf_ba_data`. -/
public theorem nv_lcnf_ba_data :
    Func.wp rtR2bEnv lcnf_ba_data_body (nvRtAddr, nvBa1Addr, ())
      nvBaSlabMem
      (fun (arr, _) m' => arr ≠ 0#64 ∧ arr.toNat % 8 = 0 ∧
        ∃ st' objs', st'.PreservesMeta nvRtSt ∧ st'.rem ≤ nvRtSt.rem ∧
          DecObjRel nvBa1Addr [nvBa1] objs' ∧
          (rtC0Inv nvRtAddr st' ⋆ lcnfObjMem (mkArrObj arr 1#32 2 [boxNat 65, boxNat 66]) ⋆
            lcnfHeap objs' ⋆ bytes nvBa2Addr nvBa2Bytes) m')
      (fun _ _ _ _ => False) :=
  nv_lcnf_ba_data_of lcnf_ba_data_sound

/-- Concrete `Mem 64` NV (`XPost := False`): `lcnf_array_mk`. -/
public theorem nv_lcnf_array_mk :
    Func.wp rtR2bEnv lcnf_array_mk_body (nvRtAddr, nvNode1Addr, ())
      nvConsListSlabMem
      (fun (arr, _) m' => arr ≠ 0#64 ∧ arr.toNat % 8 = 0 ∧
        ∃ st' objs', st'.PreservesMeta nvRtSt ∧ st'.rem ≤ nvRtSt.rem ∧
          DecObjRel nvNode1Addr [nvNode1, nvNode2] objs' ∧
          (rtC0Inv nvRtAddr st' ⋆ lcnfObjMem (mkArrObj arr 1#32 2 [boxNat 65, boxNat 66]) ⋆
            lcnfHeap objs') m')
      (fun _ _ _ _ => False) :=
  nv_lcnf_array_mk_of lcnf_array_mk_sound

/-- Concrete `Mem 64` NV (`XPost := False`): `lcnf_array_to_list`. -/
public theorem nv_lcnf_array_to_list :
    Func.wp rtR2bEnv lcnf_array_to_list_body (nvRtAddr, nvArr1Addr, ())
      nvArrSlabMem
      (fun (res, _) m' => ∃ st' resObjs objs',
        st'.PreservesMeta nvRtSt ∧ st'.rem ≤ nvRtSt.rem ∧
        ExclListMem res [3#64, 5#64] resObjs ∧ DecObjRel nvArr1Addr [nvArr1] objs' ∧
        (rtC0Inv nvRtAddr st' ⋆ lcnfHeap resObjs ⋆ lcnfHeap objs' ⋆
          bytes nvArr2Addr nvArr2Bytes) m')
      (fun _ _ _ _ => False) :=
  nv_lcnf_array_to_list_of lcnf_array_to_list_sound

/-- Concrete `Mem 64` NV (`XPost := False`): `lcnf_array_replicate`. -/
public theorem nv_lcnf_array_replicate :
    Func.wp rtR2bEnv lcnf_array_replicate_body (nvRtAddr, boxNat 2, 7#64, ())
      (nvR2RtBytes.At nvRtAddr)
      (fun (arr, _) m' => arr ≠ 0#64 ∧ arr.toNat % 8 = 0 ∧
        ∃ st', st'.PreservesMeta nvRtSt ∧ st'.rem ≤ nvRtSt.rem ∧
          (rtC0Inv nvRtAddr st' ⋆ lcnfObjMem (mkArrObj arr 1#32 2 [7#64, 7#64])) m')
      (fun _ _ _ _ => False) :=
  nv_lcnf_array_replicate_of lcnf_array_replicate_sound

/-- Concrete `Mem 64` NV (`XPost := False`): `lcnf_nat_to_str` zero case. -/
public theorem nv_lcnf_nat_to_str_zero :
    Func.wp rtR2bEnv lcnf_nat_to_str_body (nvRtAddr, 1#64, ())
      (nvR2RtBytes.At nvRtAddr)
      (fun (s, _) m' => s ≠ 0#64 ∧ s.toNat % 8 = 0 ∧
        ∃ st', st'.PreservesMeta nvRtSt ∧ st'.rem ≤ nvRtSt.rem ∧
          (rtC0Inv nvRtAddr st' ⋆ lcnfObjMem (mkStrObj s 1#32 2 [48] 1)) m')
      (fun _ _ _ _ => False) :=
  nv_lcnf_nat_to_str_zero_of lcnf_nat_to_str_sound

/-- Concrete `Mem 64` NV (`XPost := False`): `lcnf_nat_to_str` boxed case. -/
public theorem nv_lcnf_nat_to_str_boxed :
    Func.wp rtR2bEnv lcnf_nat_to_str_body (nvRtAddr, boxNat 42, ())
      (nvR2RtBytes.At nvRtAddr)
      (fun (s, _) m' => s ≠ 0#64 ∧ s.toNat % 8 = 0 ∧
        ∃ st', st'.PreservesMeta nvRtSt ∧ st'.rem ≤ nvRtSt.rem ∧
          (rtC0Inv nvRtAddr st' ⋆ lcnfObjMem (mkStrObj s 1#32 3 [52, 50] 2)) m')
      (fun _ _ _ _ => False) :=
  nv_lcnf_nat_to_str_boxed_of lcnf_nat_to_str_sound

/-- Concrete `Mem 64` NV (`XPost := False`): `lcnf_nat_to_str` MPZ case. -/
public theorem nv_lcnf_nat_to_str_mpz :
    Func.wp rtR2bEnv lcnf_nat_to_str_body (nvRtAddr, nvStr1Addr, ())
      nvMpzSlabMem
      (fun (s, _) m' => s ≠ 0#64 ∧ s.toNat % 8 = 0 ∧
        ∃ st' objs', st'.PreservesMeta nvRtSt ∧ st'.rem ≤ nvRtSt.rem ∧
          DecObjRel nvStr1Addr [nvMpz1] objs' ∧
          (rtC0Inv nvRtAddr st' ⋆ lcnfObjMem (mkStrObj s 1#32 2 [55] 1) ⋆
            lcnfHeap objs') m')
      (fun _ _ _ _ => False) :=
  nv_lcnf_nat_to_str_mpz_of lcnf_nat_to_str_sound

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings

namespace LeanQbe.T.LeanLCNF

export LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib (
  ptr_add_nat_r2b bv64_add8_add8 bv64_add8_add8_raw bv64_add16_add8 bv64_add24_add8
  region_pop_bytes region_to_array64_sep strAllocBytes_ge strAllocBytes_mod8
  str_sz_mask_toNat mpz_sz_mask_toNat lcnfObjMem_string_eq mkStrObj_totalBytes mkStrObj_header
  mkStrObj_mem_of_parts strPayload_length str_scalarData_eq_payload_nul lcnfObjMem_string_elim
  lcnfObjMem_listCons_eq mkListConsObj_header mkListConsObj_mem r2b_lcnfObjMem_mpz_eq
  nvStr1Addr nvStr2Addr nvStrSlabMem nvMpzSlabMem nvCloSlabMem)

export LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings (
  r2b_c0_store_bytes_add32 bytes_to_region bv64_and_mask32
  rtR2bMod_allFns_wf rtR2bMod_tableImpl rtR2bMod_moduleOk
  rtR2bMod_fn_sound lcnf_str_alloc_sound lcnf_char_op_sound lcnf_string_push_sound
  lcnf_string_append_sound lcnf_string_cmp_op_sound lcnf_string_pos_op_sound
  lcnf_string_to_list_sound lcnf_string_mk_sound lcnf_ba_data_sound lcnf_array_mk_sound
  lcnf_array_to_list_sound lcnf_array_replicate_sound lcnf_nat_to_str_sound
  nv_lcnf_char_op nv_lcnf_str_alloc nv_lcnf_string_push nv_lcnf_string_append
  nv_lcnf_string_cmp_op nv_lcnf_string_pos_op nv_lcnf_string_to_list nv_lcnf_string_mk
  nv_lcnf_ba_data nv_lcnf_array_mk nv_lcnf_array_to_list nv_lcnf_array_replicate
  nv_lcnf_nat_to_str_zero nv_lcnf_nat_to_str_boxed nv_lcnf_nat_to_str_mpz)

end LeanQbe.T.LeanLCNF

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

public theorem has_r2b_alloc_mpz {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2b_alloc_mpz" r2bAllocMpzSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 0) rfl) rfl

public theorem has_r2b_str_alloc_cap {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2b_str_alloc_cap" r2bStrAllocCapSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 1) rfl) rfl

public theorem has_lcnf_char_op {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_char_op" lcnfCharOpSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 7) rfl) rfl

public theorem has_lcnf_string_push {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_string_push" lcnfStringPushSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 8) rfl) rfl

public theorem has_lcnf_string_append {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_string_append" lcnfStringAppendSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 9) rfl) rfl

public theorem has_lcnf_string_cmp_op {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_string_cmp_op" lcnfStringCmpOpSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 10) rfl) rfl

public theorem has_lcnf_string_pos_op {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_string_pos_op" lcnfStringPosOpSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 11) rfl) rfl

public theorem has_lcnf_string_to_list {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_string_to_list" lcnfStringToListSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 12) rfl) rfl

public theorem has_lcnf_string_mk {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_string_mk" lcnfStringMkSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 13) rfl) rfl

public theorem has_lcnf_ba_data {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ba_data" lcnfBaDataSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 14) rfl) rfl

public theorem has_lcnf_array_mk {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_array_mk" lcnfArrayMkSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 15) rfl) rfl

public theorem has_lcnf_array_to_list {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_array_to_list" lcnfArrayToListSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 16) rfl) rfl

public theorem has_lcnf_array_replicate {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_array_replicate" lcnfArrayReplicateSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 17) rfl) rfl

public theorem has_lcnf_nat_to_str {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_nat_to_str" lcnfNatToStrSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 18) rfl) rfl

public theorem has_lcnf_free_obj {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "lcnf_free_obj" lcnfFreeObjSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 1) rfl) rfl

public theorem has_r2_dec_obj {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "r2_dec_obj" r2DecObjSpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 5) rfl) rfl

public theorem has_r2_alloc_sarray {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "r2_alloc_sarray" r2AllocSarraySpec :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? (i := 8) rfl) rfl

end LeanQbe.T.LeanLCNF.Runtime.Spec.Strings