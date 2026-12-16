/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
-- c0-scc: r2_inc_obj r2_dec_obj r2_mem_copy_bytes lcnf_oob
-- c0-scc: r2_alloc_sarray lcnf_ba_mk_empty lcnf_ba_get lcnf_ba_cmp_op
-- c0-scc: r2_alloc_array lcnf_array_mk_empty lcnf_array_push

public import LeanQbe.T.LeanLCNF.LcnfC0Containers
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.L3bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Cow
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import Kraken.Separation
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.C0Grind
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.SimpRecipeTactics

/-!
# Coalesced WP Soundness Proofs for Small `Containers` Operations (`BasicOps`)

Coalesces the `11` small `Runtime.Proofs.Containers` leaf WP proofs:
1. Object refcount, byte copy, and OOB (`r2_inc_obj`, `r2_dec_obj`, `r2_mem_copy_bytes`,
   `lcnf_oob`).
2. `ByteArray` allocation & accessors (`r2_alloc_sarray`, `lcnf_ba_mk_empty`, `lcnf_ba_get`,
   `lcnf_ba_cmp_op`).
3. `Array` allocation & append (`r2_alloc_array`, `lcnf_array_mk_empty`, `lcnf_array_push`).

Zero `public section`, zero `public meta import`, zero legacy/hub imports, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Grind
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

local fc_simp_set! r2BoundDefs := [
  baAllocBytes, arrAllocBytes, align8, baMaxCap, arrMaxCap, rtMinObjBytes, rtMaxObjBytes
]

local fc_recipe! r2CloseNullOrOdd (hnull hPre) := "
  first | exact $hPre | (exfalso; rcases $hnull with _ | _ <;> contradiction)
"

/-! ## 1. Refcount, Byte-Copy & OOB (`r2_inc_obj`, `r2_dec_obj`, `r2_mem_copy_bytes`, `lcnf_oob`) -/

/-- `Γ`-parametric WP soundness proof for `r2_inc_obj` against `r2IncObjSpec`. -/
public theorem r2_inc_obj_wp (Γ : Env) :
    ∀ xs m Q X, r2IncObjSpec xs m Q X → Func.wp Γ r2_inc_obj_body xs m Q X := by
  intro ⟨o, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, r2_inc_obj_body, r2IncObjSpec] at hPre ⊢
  by_cases hnull : o = 0#64 ∨ (o &&& 1#64) ≠ 0#64
  · rw [ite_eq_left hnull] at hPre
    sym =>
      fsteps
      all_goals tactic => frecipe r2CloseNullOrOdd hnull hPre
  · rw [ite_eq_right hnull] at hPre
    rcases hPre with ⟨obj, R, rfl, hwf, hm, hk⟩
    obtain ⟨body, hbody, hbodyW⟩ := lcnfObjMem_header_body obj
    rw [hbody] at hm
    obtain ⟨hmask, hrcLt2p31⟩ := obj_rc_mask_toNat obj hwf
    sym =>
      fsteps
      · tactic =>
          have hc := ‹(obj.header &&& 4294967295).toNat < BitVec.toNat 2147483647›
          change (obj.header &&& 4294967295#64).toNat < 2147483647 at hc
          rw [hmask] at hc
          have hltInt : obj.rc.toInt < 2147483647 := by
            rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
          have hpos : 0 < obj.rc.toInt := by
            have hne := ‹obj.header &&& 4294967295 ≠ 0›
            change obj.header &&& 4294967295#64 ≠ 0#64 at hne
            have hneN : obj.rc.toNat ≠ 0 :=
              fun h => hne (BitVec.eq_of_toNat_eq (by rw [hmask, h]; rfl))
            rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
          rw [show incRcVal obj.rc = obj.rc + 1#32 by simp [incRcVal, hpos, hltInt]]
          have hadd := (RtCommon.lcnfObjHeader_add1_wf obj hwf hltInt).symm
          dsimp only [LcnfObj.withRc] at hadd ⊢
          rw [hbodyW (obj.rc + 1#32), hadd]; fperm!
      · tactic =>
          have hc := ‹¬ (obj.header &&& 4294967295).toNat < BitVec.toNat 2147483647›
          change ¬ (obj.header &&& 4294967295#64).toNat < 2147483647 at hc
          rw [hmask] at hc
          have hgeInt : ¬ obj.rc.toInt < 2147483647 := by
            rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
          rw [show incRcVal obj.rc = obj.rc by simp [incRcVal, hgeInt],
            show obj.withRc obj.rc = obj by cases obj; rfl, hbody]
          fperm!
      · tactic =>
          have hc := ‹obj.header &&& 4294967295 = 0›
          change obj.header &&& 4294967295#64 = 0#64 at hc
          have hrc0 : obj.rc = 0#32 := BitVec.eq_of_toNat_eq (by rw [← hmask, hc]; rfl)
          rw [show incRcVal obj.rc = obj.rc by simp [incRcVal, hrc0],
            show obj.withRc obj.rc = obj by cases obj; rfl, hbody]
          fperm!

/-- `Γ`-parametric WP soundness proof for `r2_dec_obj` against `r2DecObjSpec`. -/
public theorem r2_dec_obj_wp (Γ : Env)
    (hlcnf_dec_ref_cold : Γ.Has "lcnf_dec_ref_cold" lcnfDecRefColdSpec) :
    ∀ xs m Q X, r2DecObjSpec xs m Q X → Func.wp Γ r2_dec_obj_body xs m Q X := by
  intro ⟨rt, o, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, r2_dec_obj_body, r2DecObjSpec] at hPre ⊢
  by_cases hnull : o = 0#64 ∨ (o &&& 1#64) ≠ 0#64
  · rw [ite_eq_left hnull] at hPre
    sym =>
      fsteps
      all_goals tactic => frecipe r2CloseNullOrOdd hnull hPre
  · rw [ite_eq_right hnull] at hPre
    rcases hPre with ⟨st, objs, R, ⟨obj, hmem, ha, h1pre⟩, hwf, hm, hk⟩
    have hnd := lcnfHeap_nodup_addrs (R := rtC0Inv rt st ⋆ R) (by fperm hm)
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmem
    have hobjWf : objs[idx].Wf := hwf _ (List.getElem_mem hidx)
    obtain ⟨body, hbody, hbodyW⟩ := lcnfObjMem_header_body objs[idx]
    have hmHdr : (cell64 o objs[idx].header ⋆ body ⋆
        rtC0Inv rt st ⋆ lcnfHeap (objs.take idx) ⋆ lcnfHeap (objs.drop (idx + 1)) ⋆ R) m := by
      rw [lcnfHeap_focus objs hidx, hbody, ha] at hm; fperm hm
    obtain ⟨hmask, hrcLt2p31⟩ := obj_rc_mask_toNat objs[idx] hobjWf
    sym =>
      fsteps
      · ftactic =>
          have hc := ‹objs[idx].header &&& 4294967295 = 1›
          change (objs[idx].header &&& 4294967295#64) = 1#64 at hc
          have hrc1 : objs[idx].rc = 1#32 := BitVec.eq_of_toNat_eq (by rw [← hmask, hc]; rfl)
          obtain ⟨hwc, hcl, hrcS⟩ := h1pre hrc1
          have hand0 : (o &&& 1#64) = 0#64 := Classical.not_not.mp fun h => hnull (Or.inr h)
          refine LeanQbe.T.wp_call_of_spec _ _ (hlcnf_dec_ref_cold _ _ _ _ ?_)
          refine ⟨hand0, st, objs, R, hwc, hm, ⟨objs[idx], List.getElem_mem hidx, ha, hrc1⟩,
            hwf, hcl, hrcS, fun st' objs' m' hpr hrem hcold hm' => ?_⟩
          dsimp only [Arg.val] at hcold hm'
          sym =>
            fsteps
            tactic =>
              refine hk st' objs' m' hpr hrem ?_ hm'
              simp only [DecObjRel, ite_eq_right hnull]
              exact ⟨objs[idx], List.getElem_mem hidx, ha, by simp [hrc1, hcold]⟩
      · tactic =>
          have hc := ‹BitVec.toNat 1 < (objs[idx].header &&& 4294967295).toNat›
          change 1 < (objs[idx].header &&& 4294967295#64).toNat at hc
          have hgt1 : 1 < objs[idx].rc.toNat := by rwa [hmask] at hc
          have hrcNe1 : objs[idx].rc ≠ 1#32 := fun h => by rw [h] at hgt1; simp at hgt1
          have hgtInt : 1 < objs[idx].rc.toInt := by
            rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
          refine hk st
            (objs.map fun y => if y.addr = o then y.withRc (decNonExclRc y.rc) else y) _
            (RtC0State.PreservesMeta.refl st) rfl ?_ ?_
          · simp only [DecObjRel, ite_eq_right hnull]
            exact ⟨objs[idx], List.getElem_mem hidx, ha, by simp [hrcNe1]⟩
          · have hmap : objs.set idx (objs[idx].withRc (objs[idx].rc - 1#32)) =
                objs.map fun y => if y.addr = o then y.withRc (decNonExclRc y.rc) else y := by
              simpa only [ha, decNonExclRc, hgtInt, ↓reduceIte] using
                list_set_eq_map_of_nodup hnd hidx (fun y => y.withRc (decNonExclRc y.rc))
            rw [← hmap, lcnfHeap_set objs hidx]
            have hsub := (RtCommon.lcnfObjHeader_sub1_wf objs[idx] hobjWf hgt1).symm
            dsimp only [LcnfObj.withRc] at hsub ⊢
            rw [hbodyW (objs[idx].rc - 1#32), hsub, ha]
            fperm! ‹(cell64 o (objs[idx].header - 1#64) ⋆ _) _›
      · tactic =>
          have hc := ‹¬ BitVec.toNat 1 < (objs[idx].header &&& 4294967295).toNat›
          have hne := ‹objs[idx].header &&& 4294967295 ≠ 1›
          change ¬ 1 < (objs[idx].header &&& 4294967295#64).toNat at hc
          change (objs[idx].header &&& 4294967295#64) ≠ 1#64 at hne
          rw [hmask] at hc
          have hne1 : objs[idx].rc.toNat ≠ 1 := fun h =>
            hne (BitVec.eq_of_toNat_eq (by rw [hmask, h]; rfl))
          have hrc0 : objs[idx].rc = 0#32 := BitVec.eq_of_toNat_eq (by change _ = 0; omega)
          have hrcNe1 : objs[idx].rc ≠ 1#32 := by rw [hrc0]; decide
          have hmapEq : (objs.map fun y =>
              if y.addr = o then y.withRc (decNonExclRc y.rc) else y) = objs := by
            apply List.ext_getElem (by simp)
            intro j hj1 hj2
            simp only [List.getElem_map]
            split
            · rename_i heq
              have hy := nodup_addr_eq_of_mem hnd (List.getElem_mem (by simpa using hj2))
                (List.getElem_mem hidx) (heq.trans ha.symm)
              rw [hy, hrc0]
              simp only [decNonExclRc, show ¬ 1 < (0#32 : BitVec 32).toInt by decide, ↓reduceIte]
              rw [← hrc0]; cases objs[idx]; rfl
            · rfl
          refine hk st objs m (RtC0State.PreservesMeta.refl st) rfl ?_ hm
          simp only [DecObjRel, ite_eq_right hnull]
          exact ⟨objs[idx], List.getElem_mem hidx, ha, by simp [hrcNe1, hmapEq]⟩

/-- `Γ`-parametric WP soundness proof for `r2_mem_copy_bytes` against `r2MemCopyBytesSpec`. -/
public theorem r2_mem_copy_bytes_wp (Γ : Env) :
    ∀ xs m Q X, r2MemCopyBytesSpec xs m Q X → Func.wp Γ r2_mem_copy_bytes_body xs m Q X := by
  intro ⟨dst, src, len, ⟨⟩⟩ m Q X ⟨srcData, remCap, R, hslen, hle, hremFit, hm, hk⟩
  dsimp only [Func.wp, r2_mem_copy_bytes_body]
  have hfitLen : len.toNat ≤ 2 ^ 64 := Nat.le_of_lt len.isLt
  refine wp_loop_inv
    (fun (xs : Tup Val [i64]) mL =>
      ∃ (iNat : Nat), iNat ≤ len.toNat ∧ xs.1 = BitVec.ofNat 64 iNat ∧
        (bytes src srcData ⋆ bytes dst (srcData.take iNat) ⋆
          region (dst + BitVec.ofNat 64 iNat) (remCap - iNat) ⋆ R) mL)
    (fun (xs : Tup Val [i64]) _ => len.toNat - xs.1.toNat) ?_ ?_
  · intro Js hJs
    sym =>
      fsteps
      tactic =>
        refine ⟨0, Nat.zero_le _, rfl, ?_⟩
        rw [List.take_zero, FC.bytes_nil]; fperm!
  · intro Js ⟨i, ⟨⟩⟩ mL ⟨iNat, hiLe, hiEq, hmL⟩ hRec
    dsimp only at hiEq; subst hiEq
    have hiLt64 : iNat < 2 ^ 64 := by omega
    by_cases hlt : iNat < len.toNat
    · have hremPos : 0 < remCap - iNat := by omega
      have hremFit' : remCap - iNat ≤ 2 ^ 64 := by omega
      obtain ⟨v0, hmL1⟩ := sep_ex_l.mp (sep_mono (fun _ h => region_pop_byte hremPos hremFit' h)
        (fperm!% hmL : (region (dst + BitVec.ofNat 64 iNat) (remCap - iNat) ⋆
          (bytes src srcData ⋆ bytes dst (srcData.take iNat) ⋆ R)) mL))
      change ((cell (t := i8) (dst + BitVec.ofNat 64 iNat) v0 ⋆
        region (dst + BitVec.ofNat 64 iNat + 1#64) (remCap - iNat - 1)) ⋆
        (bytes src srcData ⋆ bytes dst (srcData.take iNat) ⋆ R)) mL at hmL1
      have hmL' : (bytes src srcData ⋆ bytes dst (srcData.take iNat) ⋆
          cell (t := i8) (dst + BitVec.ofNat 64 iNat) v0 ⋆
          region (dst + BitVec.ofNat 64 iNat + 1#64) (remCap - iNat - 1) ⋆ R) mL := fperm!% hmL1
      clear hmL hmL1
      sym =>
        fsteps
        · tactic =>
            simp [BitVec.toNat_add, Nat.mod_eq_of_lt hiLt64,
              Nat.mod_eq_of_lt (by omega : iNat + 1 < 2 ^ 64)]
            omega
        · tactic =>
            have hiLen : (List.take iNat srcData).length = iNat := List.length_take_of_le (by omega)
            refine ⟨iNat + 1, by omega, by wnf_omega, ?_⟩
            have htake : List.take (iNat + 1) srcData =
                List.take iNat srcData ++ Int.toBytes 1 (BitVec.ofInt 8
                  (Int.ofBytes (List.take 1 (List.drop iNat srcData)))).toInt := by
              rw [FC.toBytes_ofInt_ofBytes 8 1 rfl (by simp; omega), List.take_add_one,
                List.getElem?_eq_getElem (by omega), Option.toList_some,
                List.drop_eq_getElem_cons (by omega)]
              rfl
            rw [htake, bytes_append dst _ _ (by simp [hiLen]; omega), hiLen, ← FC.cell_i8_eq_bytes,
              BitVec.ofNat_add, ← BitVec.add_assoc]
            fperm!
    · sym =>
        fsteps
        tactic =>
          have heq : iNat = len.toNat := by
            have hc := ‹¬ iNat % 2 ^ 64 < BitVec.toNat len›
            rw [Nat.mod_eq_of_lt hiLt64] at hc; omega
          subst heq
          rw [List.take_of_length_le (by omega),
            show BitVec.ofNat 64 len.toNat = len from by simp] at hmL
          fperm! hmL

/-- `Γ`-parametric WP soundness proof for `lcnf_oob` against `lcnfOobSpec`. -/
public theorem lcnf_oob_wp (Γ : Env) (hr2_inc_obj : Γ.Has "r2_inc_obj" r2IncObjSpec) :
    ∀ xs m Q X, lcnfOobSpec xs m Q X → Func.wp Γ lcnf_oob_body xs m Q X := by
  intro ⟨rt, dv, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, lcnf_oob_body, lcnfOobSpec] at hPre ⊢
  sym =>
    fcall hr2_inc_obj
    tactic =>
      by_cases hnull : dv = 0#64 ∨ (dv &&& 1#64) ≠ 0#64
      · rw [ite_eq_left hnull] at hPre ⊢; exact hPre
      · rw [ite_eq_right hnull] at hPre ⊢
        rcases hPre with ⟨obj, R, rfl, hwf, hm, hk⟩
        exact ⟨obj, R, rfl, hwf, hm, fun m' hm' => hk m' hm'⟩

/-! ## 2. `ByteArray` Allocation & Access (`r2_alloc_sarray`, `ba_mk_empty`, `ba_get`, `cmp`) -/

/-- `Γ`-parametric WP soundness proof for `r2_alloc_sarray` against `r2AllocSarraySpec`. -/
public theorem r2_alloc_sarray_wp (Γ : Env)
    (hlcnf_alloc : Γ.Has "lcnf_alloc" lcnfAllocRemSpec) :
    ∀ xs m Q X, r2AllocSarraySpec xs m Q X → Func.wp Γ r2_alloc_sarray_body xs m Q X := by
  intro ⟨rt, size, cap, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, r2_alloc_sarray_body, r2AllocSarraySpec] at hPre ⊢
  change LeanQbe.T.wp _ _ _ _ _
  by_cases hvalid : size.toNat ≤ cap.toNat ∧ cap.toNat ≤ baMaxCap
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hvalid)] at hPre
    rcases hPre with ⟨st, R, hav, hm, hk⟩
    have hcapMax := hvalid.2
    sym =>
      fsteps
      · tactic =>
          exfalso
          have : 268435416 < cap.toNat := by assumption
          unfold baMaxCap at hcapMax; omega
      · tactic =>
          have hszEq : ((24 + cap + 7 &&& 18446744073709551608 : BitVec 64)).toNat =
              baAllocBytes cap.toNat := ba_sz_mask_toNat cap hcapMax
          have hszLe : ((24 + cap + 7 &&& 18446744073709551608 : BitVec 64)).toNat ≤ 268435448 := by
            rw [hszEq]; fsimp [r2BoundDefs] at hcapMax ⊢; omega
          have hid : align8 (baAllocBytes cap.toNat) = baAllocBytes cap.toNat :=
            align8_idemp (24 + cap.toNat)
          refine LeanQbe.T.wp_call_of_spec _ _ (hlcnf_alloc _ _ _ _ ?_)
          dsimp only [lcnfAllocRemSpec, vals, Tup.map, Arg.val]
          rw [hszEq, hid]
          refine ⟨st, R, by rw [← hszEq]; exact hszLe, ?_, ?_, hav, hm,
            fun p st' m1 hp0 hp8 hpr hrem hrem2 hm1 => ?_⟩
          · have := baAllocBytes_ge cap.toNat; unfold rtMinObjBytes; omega
          · fsimp [r2BoundDefs] at hcapMax ⊢; omega
          · have hm1' : (region p (baAllocBytes cap.toNat) ⋆ (rtC0Inv rt st' ⋆ R)) m1 := by
              fperm hm1
            have hge24 : 24 ≤ baAllocBytes cap.toNat := by
              have := baAllocBytes_ge cap.toNat; omega
            have hfit24 : baAllocBytes cap.toNat ≤ 2 ^ 64 := by
              fsimp [r2BoundDefs] at hcapMax ⊢; omega
            change LeanQbe.T.wp _ _ _ _ _
            refine headerStores_wp (hdr := baHeaderWord) (p := p) hge24 hfit24 hm1'
              fun m4 hm4 => hk p st' m4 hp0 hp8 hpr hrem hrem2 (by fperm hm4)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hvalid)] at hPre
    sym =>
      fsteps
      all_goals tactic =>
        first
        | exact hPre
        | (exfalso
           have : ¬ 268435416 < cap.toNat := by assumption
           have : ¬ cap.toNat < size.toNat := by assumption
           unfold baMaxCap at hvalid; omega)

/-- `Γ`-parametric WP soundness proof for `lcnf_ba_mk_empty` against `lcnfBaMkEmptySpec`. -/
public theorem lcnf_ba_mk_empty_wp (Γ : Env)
    (hr2_alloc_sarray : Γ.Has "r2_alloc_sarray" r2AllocSarraySpec) :
    ∀ xs m Q X, lcnfBaMkEmptySpec xs m Q X → Func.wp Γ lcnf_ba_mk_empty_body xs m Q X := by
  intro ⟨rt, cap, ⟨⟩⟩ m Q X hSpec
  dsimp only [Func.wp, lcnf_ba_mk_empty_body, lcnfBaMkEmptySpec] at hSpec ⊢
  change LeanQbe.T.wp _ _ _ _ _
  let c64 : BitVec 64 := if (cap &&& 1#64) ≠ 0#64 then cap >>> 1#64 else 0#64
  apply wp_join_group (P := fun (xs : Tup Val [i64]) m' => match xs with
    | (x, PUnit.unit) => m' = m ∧ x = c64)
  · intro _ ⟨x, ⟨⟩⟩ m' ⟨rfl, hx⟩
    subst hx
    change LeanQbe.T.wp _ _ _ _ _
    let cNat := if (cap &&& 1#64) ≠ 0#64 then (cap >>> 1).toNat else 0
    have hcEq : c64.toNat = cNat := by dsimp only [c64, cNat]; split <;> simp
    by_cases hvalid : cNat ≤ baMaxCap
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hvalid)] at hSpec
      rcases hSpec with ⟨st, R, hav, hm, hk⟩
      refine LeanQbe.T.wp_call_of_spec _ _ (hr2_alloc_sarray _ _ _ _ ?_)
      dsimp only [r2AllocSarraySpec, vals, Tup.map, Arg.val]
      have h0c : (0 : BitVec 64).toNat ≤ c64.toNat ∧ c64.toNat ≤ baMaxCap := by
        rw [hcEq]; exact ⟨Nat.zero_le _, hvalid⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true h0c)]
      refine ⟨st, R, by rw [hcEq]; exact hav, hm, fun p st' m1 hp0 hp8 hpr hrem _ hm1 => ?_⟩
      sym =>
        fsteps
        tactic =>
          have hmObj : (rtC0Inv rt st' ⋆ lcnfObjMem (mkBaObj p 1#32 cNat []) ⋆ R) m1 := by
            have hpParts : (cell64 p baHeaderWord ⋆
                cell64 (p + 8#64) (BitVec.ofNat 64 ([] : List UInt8).length) ⋆
                cell64 (p + 16#64) (BitVec.ofNat 64 cNat) ⋆
                bytes (p + 24#64) [] ⋆
                region (p + 24#64 + BitVec.ofNat 64 ([] : List UInt8).length)
                  (baAllocBytes cNat - 24 - ([] : List UInt8).length) ⋆
                (rtC0Inv rt st' ⋆ R)) m1 := by
              rw [List.length_nil, Nat.sub_zero, bytes_nil_eq, Std.ExtHashMap.sep_emp,
                ← hcEq, BitVec.ofNat_toNat, BitVec.setWidth_eq,
                show (0#64 : BitVec 64) = (0 : BitVec 64) from rfl,
                show p + 24#64 + (0 : BitVec 64) = p + 24#64 by simp]
              fperm hm1
            fperm (mkBaObj_mem_of_parts hpParts)
          exact hk p st' m1 hp0 hp8 hpr hrem
            (mkBaObj_canon hp0 hp8 (by decide) (by simp) hvalid) hmObj
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hvalid)] at hSpec
      refine LeanQbe.T.wp_call_of_spec _ _ (hr2_alloc_sarray _ _ _ _ ?_)
      dsimp only [r2AllocSarraySpec, vals, Tup.map, Arg.val]
      have hnot : ¬ ((0 : BitVec 64).toNat ≤ c64.toNat ∧ c64.toNat ≤ baMaxCap) := by
        rw [hcEq]; exact fun ⟨_, hle⟩ => hvalid hle
      rwa [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  · intro J hJ
    sym =>
      fsteps
      · tactic =>
          refine ⟨rfl, ?_⟩; dsimp only [c64]
          have hne : (cap &&& 1#64) ≠ 0#64 := by assumption
          simp [hne]
      · tactic =>
          refine ⟨rfl, ?_⟩; dsimp only [c64]
          have heq : (cap &&& 1#64) = 0#64 := by assumption
          simp [heq]

/-- `Γ`-parametric WP soundness proof for `lcnf_ba_get` against `lcnfBaGetSpec`. -/
public theorem lcnf_ba_get_wp (Γ : Env) :
    ∀ xs m Q X, lcnfBaGetSpec xs m Q X → Func.wp Γ lcnf_ba_get_body xs m Q X := by
  intro ⟨_rt, ba, idx, unboxed, ⟨⟩⟩ m Q X ⟨baObj, R, haddr, hcanon, hm, hPost⟩
  subst haddr
  have hmS := lcnfObjMem_sarray_elim hcanon hm
  have hsz64 := hcanon.arrSize_lt_64
  have hlenEq : baObj.scalarData.length = baObj.arrSize := hcanon.2.2.2.2.2.2.1.symm
  have hszTo : (BitVec.ofNat 64 baObj.arrSize).toNat = baObj.arrSize := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz64]
  dsimp only [Func.wp, lcnf_ba_get_body]
  change LeanQbe.T.wp _ _ _ _ _
  sym =>
    fsteps_nogrp
    tactic =>
      let iNat :=
        if unboxed ≠ 0#64 then idx.toNat
        else if (idx &&& 1#64) ≠ 0#64 then (idx >>> 1).toNat
        else baObj.scalarData.length
      let iBv : BitVec 64 :=
        if unboxed ≠ 0#64 then idx
        else if (idx &&& 1#64) ≠ 0#64 then idx >>> 1#64
        else BitVec.ofNat 64 baObj.arrSize
      have hiTo : iBv.toNat = iNat := by
        dsimp only [iBv, iNat]; split; · simp
        · split <;> simp [hszTo, hlenEq]
      apply wp_join_group (P := fun (xs : Tup Val [i64]) m' => match xs with
        | (iv, PUnit.unit) => m' = m ∧ iv = iBv)
      · intro _ ⟨iv, ⟨⟩⟩ m' ⟨hmEq, hiv⟩
        subst hmEq; subst hiv
        change LeanQbe.T.wp _ _ _ _ _
        by_cases hlt : iNat < baObj.scalarData.length
        · have hmBytes : (bytes (baObj.addr + 24#64) baObj.scalarData ⋆
              (cell64 baObj.addr baObj.header ⋆
                cell64 (baObj.addr + 8#64) (BitVec.ofNat 64 baObj.arrSize) ⋆
                cell64 (baObj.addr + 16#64) (BitVec.ofNat 64 baObj.cap) ⋆
                region (baObj.addr + BitVec.ofNat 64 (24 + baObj.scalarData.length))
                  (baAllocBytes baObj.cap - (24 + baObj.scalarData.length)) ⋆ R)) m' := by fperm hmS
          have hfit : baObj.scalarData.length ≤ 2 ^ 64 := by rw [hlenEq]; exact Nat.le_of_lt hsz64
          sym =>
            fsteps
            tactic =>
              refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ _ _
                (r2_load_bytes_bv hmBytes (by rw [hiTo]; exact hlt) hfit) ?_
              sym =>
                fsteps
                tactic =>
                  have hzext :
                      BitVec.setWidth 64 (BitVec.ofNat 8 baObj.scalarData[iBv.toNat].toNat) =
                      baGetVal baObj.scalarData idx unboxed := by
                    have hlt' : (if unboxed ≠ 0#64 then BitVec.toNat idx
                        else if idx &&& 1#64 ≠ 0#64 then (idx >>> 1).toNat
                        else baObj.scalarData.length) < baObj.scalarData.length := hlt
                    have hiEq : iBv.toNat = (if unboxed ≠ 0#64 then BitVec.toNat idx
                        else if idx &&& 1#64 ≠ 0#64 then (idx >>> 1).toNat
                        else baObj.scalarData.length) := hiTo
                    rw [baGetVal, dite_eq_left hlt']
                    simp only [← hiEq, bv8_zext_setWidth64]
                  rwa [hzext]
        · sym =>
            fsteps
            all_goals tactic =>
              first
              | (have hnlt' : ¬ (if unboxed ≠ 0#64 then BitVec.toNat idx
                     else if idx &&& 1#64 ≠ 0#64 then (idx >>> 1).toNat
                     else baObj.scalarData.length) < baObj.scalarData.length := hlt
                 rw [show (0 : BitVec 64) = baGetVal baObj.scalarData idx unboxed by
                   rw [baGetVal, dite_eq_right hnlt']; rfl]
                 exact hPost)
              | (exfalso
                 have hlt' : iBv.toNat < baObj.arrSize % 2 ^ 64 := by assumption
                 rw [Nat.mod_eq_of_lt hsz64, hiTo, ← hlenEq] at hlt'; exact hlt hlt')
      · intro Jout hJout
        sym =>
          fsteps
          · tactic =>
              refine ⟨rfl, ?_⟩; dsimp only [iBv]
              have hu : unboxed ≠ 0#64 := fun h => (by assumption : ¬ unboxed = 0) h
              simp [hu]
          · tactic =>
              refine ⟨rfl, ?_⟩; dsimp only [iBv]
              have hu : unboxed = 0#64 := by assumption
              have hi1 : (idx &&& 1#64) ≠ 0#64 := by assumption
              simp [hu, hi1]
          · tactic =>
              refine ⟨rfl, ?_⟩; dsimp only [iBv]
              have hu : unboxed = 0#64 := by assumption
              have hi0 : (idx &&& 1#64) = 0#64 := by assumption
              simp [hu, hi0]

/-- `Γ`-parametric WP soundness proof for `lcnf_ba_cmp_op` against `lcnfBaCmpOpSpec`. -/
public theorem lcnf_ba_cmp_op_wp (Γ : Env)
    (hr2_cmp_byte_slices : Γ.Has "r2_cmp_byte_slices" r2CmpByteSlicesSpec) :
    ∀ xs m Q X, lcnfBaCmpOpSpec xs m Q X → Func.wp Γ lcnf_ba_cmp_op_body xs m Q X := by
  intro ⟨_rt, op, a, b, ⟨⟩⟩ m Q X ⟨aObj, bObj, RA, RB, ha, hb, hca, hcb, hma, hmb, hPost⟩
  subst ha hb
  dsimp only [Func.wp, lcnf_ba_cmp_op_body]
  change LeanQbe.T.wp _ _ _ _ _
  by_cases hab : aObj.addr = bObj.addr
  · sym =>
      fsteps
      all_goals tactic => simp only [baCmpOpVal, hab, ↓reduceIte] at hPost; grind
  · have hlenA : aObj.scalarData.length = aObj.arrSize := hca.2.2.2.2.2.2.1.symm
    have hlenB : bObj.scalarData.length = bObj.arrSize := hcb.2.2.2.2.2.2.1.symm
    have hlaTo : (BitVec.ofNat 64 aObj.arrSize).toNat = aObj.scalarData.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hca.arrSize_lt_64, hlenA]
    have hlbTo : (BitVec.ofNat 64 bObj.arrSize).toNat = bObj.scalarData.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcb.arrSize_lt_64, hlenB]
    sym =>
      fsteps_nogrp
      tactic =>
        refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ _ _ (ba_load_sz hca hma) ?_
        sym =>
          fsteps_nogrp
          tactic =>
            refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ _ _ (ba_load_sz hcb hmb) ?_
            apply wp_join_group
              (P := fun _ m' => m' = m ∧
                (op = 0#64 → aObj.scalarData.length = bObj.scalarData.length))
            · intro _ ⟨⟩ m' ⟨hmEq, hlenEq0⟩
              subst hmEq
              change LeanQbe.T.wp _ _ _ _ _
              sym =>
                fsteps_nogrp
                tactic =>
                  refine LeanQbe.T.wp_call_of_spec _ _ (hr2_cmp_byte_slices _ _ _ _ ?_)
                  dsimp only [r2CmpByteSlicesSpec, vals, Tup.map, Arg.val]
                  refine ⟨aObj.scalarData, bObj.scalarData, _, _, hlaTo.symm, hlbTo.symm,
                    by fperm (lcnfObjMem_sarray_elim hca (R := RA) hma),
                    by fperm (lcnfObjMem_sarray_elim hcb (R := RB) hmb), ?_⟩
                  sym =>
                    fsteps
                    all_goals tactic => simp only [baCmpOpVal] at hPost; grind
            · intro J hJ
              sym =>
                fsteps
                · tactic =>
                    have hneNat : aObj.scalarData.length ≠ bObj.scalarData.length := by
                      rw [hlenA, hlenB]; c0_grind
                    simp only [baCmpOpVal] at hPost; grind
                · tactic => exact ⟨rfl, fun _ => by rw [hlenA, hlenB]; c0_grind⟩
                · tactic => exact ⟨rfl, fun h0 => absurd h0 (by assumption)⟩

/-! ## 3. `Array` Allocation & Append (`r2_alloc_array`, `array_mk_empty`, `array_push`) -/

/-- `Γ`-parametric WP soundness proof for `r2_alloc_array` against `r2AllocArraySpec`. -/
public theorem r2_alloc_array_wp (Γ : Env)
    (halloc : Γ.Has "lcnf_alloc" lcnfAllocRemSpec) :
    ∀ xs m Q X, r2AllocArraySpec xs m Q X → Func.wp Γ r2_alloc_array_body xs m Q X := by
  intro ⟨rt, size, cap, ⟨⟩⟩ m Q X hSpec
  dsimp only [Func.wp, r2_alloc_array_body, r2AllocArraySpec] at hSpec ⊢
  by_cases hvalid : size.toNat ≤ cap.toNat ∧ cap.toNat ≤ arrMaxCap
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hvalid)] at hSpec
    rcases hSpec with ⟨st, R, hav, hm, hk⟩
    have hcapMax : cap.toNat ≤ 33554428 := by unfold arrMaxCap at hvalid; exact hvalid.2
    obtain ⟨hszEq, hszLe⟩ := arr_allocBytes_fit hvalid.2
    have hid := arr_align8_allocBytes cap.toNat
    sym =>
      fsteps
      ftactic =>
        refine wp_call_of_spec _ _ (halloc _ _ _ _ ?_)
        dsimp only [lcnfAllocRemSpec, vals, Tup.map, Arg.val]
        rw [show (24 + 8 * cap : BitVec 64) = (24 : BitVec 64) + 8#64 * cap from rfl, hszEq]
        refine ⟨st, R, hszLe, ?_, ?_, by rwa [hid], hm, ?_⟩
        · rw [hid]; fsimp [r2BoundDefs]; omega
        · rw [hid]; unfold rtMaxObjBytes; omega
        · intro p st' m1 hp0 hp8 hpr hrem hrem2 hm1
          rw [hid] at hm1 hrem2
          have hm1' : (region p (arrAllocBytes cap.toNat) ⋆ (rtC0Inv rt st' ⋆ R)) m1 := by fperm hm1
          refine headerStores_wp (hdr := arrHeaderWord) (p := p)
            (by unfold arrAllocBytes; omega) (by omega) hm1' fun m4 hm4 => ?_
          rw [show arrAllocBytes cap.toNat - 24 = 8 * cap.toNat by unfold arrAllocBytes; omega]
            at hm4
          exact hk p st' m4 hp0 hp8 hpr hrem hrem2 (by fperm hm4)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hvalid)] at hSpec
    sym =>
      fsteps
      all_goals tactic =>
        first
        | exact hSpec
        | (have : ¬ 33554428 < cap.toNat := by assumption
           have : ¬ cap.toNat < size.toNat := by assumption
           unfold arrMaxCap at hvalid; omega)

/-- `Γ`-parametric WP soundness proof for `lcnf_array_mk_empty` against `lcnfArrayMkEmptySpec`. -/
public theorem lcnf_array_mk_empty_wp (Γ : Env)
    (halloc : Γ.Has "r2_alloc_array" r2AllocArraySpec) :
    ∀ xs m Q X,
      lcnfArrayMkEmptySpec xs m Q X → Func.wp Γ lcnf_array_mk_empty_body xs m Q X := by
  intro ⟨rt, cap, ⟨⟩⟩ m Q X hSpec
  dsimp only [Func.wp, lcnf_array_mk_empty_body, lcnfArrayMkEmptySpec] at hSpec ⊢
  let c64 : BitVec 64 := if (cap &&& 1#64) ≠ 0#64 then cap >>> 1#64 else 0#64
  apply wp_join_group (P := fun (xs : Tup Val [i64]) m' => match xs with
    | (x, PUnit.unit) => m' = m ∧ x = c64)
  · intro _ ⟨x, ⟨⟩⟩ m' ⟨rfl, hx⟩
    subst hx
    let cNat := if (cap &&& 1#64) ≠ 0#64 then (cap >>> 1).toNat else 0
    have hcEq : c64.toNat = cNat := by dsimp only [c64, cNat]; split <;> simp
    by_cases hvalid : cNat ≤ arrMaxCap
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hvalid)] at hSpec
      rcases hSpec with ⟨st, R, hav, hm, hk⟩
      refine wp_call_of_spec _ _ (halloc _ _ _ _ ?_)
      dsimp only [r2AllocArraySpec, vals, Tup.map, Arg.val]
      have h0c : (0 : BitVec 64).toNat ≤ c64.toNat ∧ c64.toNat ≤ arrMaxCap := by
        rw [hcEq]; exact ⟨Nat.zero_le _, hvalid⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true h0c)]
      refine ⟨st, R, by rw [hcEq]; exact hav, hm, fun p st' m1 hp0 hp8 hpr hrem _ hm1 => ?_⟩
      sym =>
        fsteps
        tactic =>
          have hmObj : (rtC0Inv rt st' ⋆ lcnfObjMem (mkArrObj p 1#32 cNat []) ⋆ R) m1 := by
            have hpParts : (cell64 p (mkArrObj p 1#32 cNat []).header ⋆
                cell64 (p + 8#64) (BitVec.ofNat 64 ([] : List (BitVec 64)).length) ⋆
                cell64 (p + 16#64) (BitVec.ofNat 64 cNat) ⋆
                array64 (p + 24#64) [] ⋆
                region (p + BitVec.ofNat 64 (24 + 8 * ([] : List (BitVec 64)).length))
                  (8 * (cNat - ([] : List (BitVec 64)).length)) ⋆
                (rtC0Inv rt st' ⋆ R)) m1 := by
              rw [mkArrObj_header, List.length_nil, Nat.mul_zero, Nat.add_zero, Nat.sub_zero,
                array64_nil, Std.ExtHashMap.sep_emp, ← hcEq, BitVec.ofNat_toNat,
                BitVec.setWidth_eq, show (0#64 : BitVec 64) = (0 : BitVec 64) from rfl,
                show (BitVec.ofNat 64 24 : BitVec 64) = 24#64 from rfl]
              fperm hm1
            fperm (mkArrObj_mem_of_parts hpParts)
          exact hk p st' m1 hp0 hp8 hpr hrem
            (mkArrObj_canon hp0 hp8 (by decide) (by simp) hvalid) hmObj
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hvalid)] at hSpec
      refine wp_call_of_spec _ _ (halloc _ _ _ _ ?_)
      dsimp only [r2AllocArraySpec, vals, Tup.map, Arg.val]
      have hnot : ¬ ((0 : BitVec 64).toNat ≤ c64.toNat ∧ c64.toNat ≤ arrMaxCap) := by
        rw [hcEq]; exact fun ⟨_, hle⟩ => hvalid hle
      rwa [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  · intro J hJ
    sym =>
      fsteps
      · tactic =>
          refine ⟨rfl, ?_⟩; dsimp only [c64]
          have hne : (cap &&& 1#64) ≠ 0#64 := by assumption
          simp [hne]
      · tactic =>
          refine ⟨rfl, ?_⟩; dsimp only [c64]
          have heq : (cap &&& 1#64) = 0#64 := by assumption
          simp [heq]

/-- `Γ`-parametric WP soundness proof for `lcnf_array_push` against `lcnfArrayPushSpec`. -/
public theorem lcnf_array_push_wp (Γ : Env)
    (hexcl : Γ.Has "r2_ensure_excl_array" r2EnsureExclArraySpec) :
    ∀ xs m Q X, lcnfArrayPushSpec xs m Q X → Func.wp Γ lcnf_array_push_body xs m Q X := by
  intro ⟨rt, arr, v, ⟨⟩⟩ m Q X
    ⟨st, arrObj, childObjs, R, haddr, hcanon, hwfChild, hm, hchildOk, hPost⟩
  subst haddr
  dsimp only [Func.wp, lcnf_array_push_body]
  refine wp_call_of_spec _ _ (hexcl _ _ _ _ ?_)
  dsimp only [r2EnsureExclArraySpec, vals, Tup.map, Arg.val]
  refine ⟨st, arrObj, childObjs, R, rfl, hcanon, hwfChild, hm, hchildOk, ?_⟩
  by_cases hpanic : arrObj.cap ≤ arrObj.fields.length ∧ arrMaxCap ≤ arrObj.cap
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hpanic)] at hPost
    rwa [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, hpanic⟩)]
  · have hnp1 : ¬ ((1 : BitVec 64) ≠ 0#64 ∧ arrObj.cap ≤ arrObj.fields.length ∧
        arrMaxCap ≤ arrObj.cap) := fun ⟨_, h1, h2⟩ => hpanic ⟨h1, h2⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false hpanic)] at hPost
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnp1)]
    rcases hPost with ⟨hav, hk⟩
    refine ⟨fun hneed => hneed.elim (hav ∘ Or.inl) (fun ⟨_, hge⟩ => hav (Or.inr hge)),
      fun r st' childObjs' m1 hr0 hr8 hpr1 hrem1 hfp1 hout hm1 => ?_⟩
    rw [show (1 : BitVec 64) = 1#64 from rfl] at hout
    rcases hout with ⟨_, hcanPre, hltCap, haddr1, hrc1Br, hrcNeBr⟩
    let newCap := arrEnsureCap arrObj.fields.length arrObj.cap 1#64
    let rPre := mkArrObj r 1#32 newCap arrObj.fields
    let oldKeep := if arrObj.rc = 1#32 then emp
      else lcnfObjMem (arrObj.withRc (decNonExclRc arrObj.rc))
    have hm1Pre : (lcnfObjMem rPre ⋆ (rtC0Inv rt st' ⋆ oldKeep ⋆ lcnfHeap childObjs' ⋆ R)) m1 :=
      by dsimp only [rPre, oldKeep]; fperm hm1
    have hm1S := lcnfObjMem_array_elim hcanPre hm1Pre
    dsimp only [rPre, mkArrObj] at hm1S
    have hlenCap : arrObj.fields.length < newCap := hltCap (by decide)
    have hcapMax : newCap ≤ arrMaxCap := hcanPre.2.2.2.2.2.2.2
    have hfit8 : 8 * (newCap - arrObj.fields.length) ≤ 2 ^ 64 := by
      unfold arrMaxCap at hcapMax; omega
    have hmReg : (region (r + BitVec.ofNat 64 (24 + 8 * arrObj.fields.length))
          (8 * (newCap - arrObj.fields.length)) ⋆
        (cell64 r (mkArrObj r 1#32 newCap arrObj.fields).header ⋆
          cell64 (r + 8#64) (BitVec.ofNat 64 arrObj.fields.length) ⋆
          cell64 (r + 16#64) (BitVec.ofNat 64 newCap) ⋆
          array64 (r + 24#64) arrObj.fields ⋆
          rtC0Inv rt st' ⋆ oldKeep ⋆ lcnfHeap childObjs' ⋆ R)) m1 := by fperm hm1S
    obtain ⟨wSlot, hmSlot⟩ := region_pop_cell64 (by omega) hfit8 hmReg
    have hlenLt64 : arrObj.fields.length < 2 ^ 64 := by simpa [mkArrObj] using hcanPre.len_lt_64
    have hslotAddr : r + 24 + 8 * BitVec.ofNat 64 arrObj.fields.length =
        r + BitVec.ofNat 64 (24 + 8 * arrObj.fields.length) := by
      change r + 24#64 + 8#64 * BitVec.ofNat 64 arrObj.fields.length = _
      rw [bv64_8mul_eq_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt64, ptr_add_24_mul8]
    clear hm1 hm1Pre hm1S hmReg
    sym =>
      fsteps
      tactic =>
        let newFields := arrObj.fields ++ [v]
        let rObj := mkArrObj r 1#32 newCap newFields
        have hlenNew : newFields.length = arrObj.fields.length + 1 := by simp [newFields]
        have hcanNew : ArrCanon rObj :=
          mkArrObj_canon hr0 hr8 (by decide) (by rw [hlenNew]; exact hlenCap) hcapMax
        refine hk r st' childObjs' _ hr0 hr8 hpr1 hrem1
          (fun h1 hlt => ⟨haddr1 h1 (Or.inr hlt), hfp1 h1 (Or.inr hlt)⟩)
          hcanNew (fun h1 => (hrc1Br h1).1) (fun hne => (hrcNeBr hne).1) ?_
        apply mkArrObj_mem_rt_of_parts
        have hbvAdd : BitVec.ofNat 64 arrObj.fields.length + 1#64 =
            BitVec.ofNat 64 newFields.length := by rw [hlenNew]; exact (BitVec.ofNat_add _ 1).symm
        have hregAddr : r + BitVec.ofNat 64 (24 + 8 * newFields.length) =
            r + BitVec.ofNat 64 (24 + 8 * arrObj.fields.length) + 8#64 := by
          rw [hlenNew, Nat.mul_add, ← Nat.add_assoc, BitVec.ofNat_add, BitVec.add_assoc]
        have hregSz : 8 * (newCap - newFields.length) =
            8 * (newCap - arrObj.fields.length) - 8 := by rw [hlenNew]; omega
        have hs1 : array64 (r + 24#64 + BitVec.ofNat 64 (8 * arrObj.fields.length)) [v] =
            cell64 (r + BitVec.ofNat 64 (24 + 8 * arrObj.fields.length)) v := by
          rw [ptr_add_24_mul8]; simp [array64, sep_emp]
        have hhdr : (mkArrObj r 1#32 newCap (arrObj.fields ++ [v])).header =
            (mkArrObj r 1#32 newCap arrObj.fields).header := rfl
        dsimp only [newFields] at hbvAdd hregAddr hregSz
        rw [array64_append, hs1, hregAddr, hregSz, ← hbvAdd, hhdr]
        fperm [oldKeep, newCap] ‹(_ ⋆ _) _›

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers
