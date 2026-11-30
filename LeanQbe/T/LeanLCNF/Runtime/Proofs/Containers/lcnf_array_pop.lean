/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Containers
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.lcnf_array_pop
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_ensure_excl_array
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_dec_obj
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.L3bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Cow
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# WP Soundness Proof for `lcnf_array_pop` (`Runtime.Proofs.Containers.lcnf_array_pop`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

private theorem arr_dropLast_append_last (xs : List (BitVec 64)) (h : 0 < xs.length) :
    xs.dropLast ++ [xs[xs.length - 1]] = xs := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have hlen : 0 < (y :: ys).length := by simp
      simpa [List.dropLast_cons_cons] using ih hlen

/-- `Γ`-parametric WP soundness proof for `lcnf_array_pop` against `lcnfArrayPopSpec`. -/
public theorem lcnf_array_pop_wp (Γ : Env)
    (hexcl : Γ.Has "r2_ensure_excl_array" r2EnsureExclArraySpec)
    (hdec : Γ.Has "r2_dec_obj" r2DecObjSpec) :
    ∀ xs m Q X, lcnfArrayPopSpec xs m Q X → Func.wp Γ lcnf_array_pop_body xs m Q X := by
  intro ⟨rt, arr, ⟨⟩⟩ m Q X
    ⟨st, objs, k, hkLen, R, haddr, hcanon, hnotSelf, hwfObjs, hclosed, hm,
      hrcNe1Ok, hrc1Ok, hk⟩
  let arrObj := objs[k]
  change arrObj.addr = arr at haddr
  have hlen64 := hcanon.len_lt_64
  have hlenMod : arrObj.fields.length % 2 ^ 64 = arrObj.fields.length := Nat.mod_eq_of_lt hlen64
  have hmSplit : (rtC0Inv rt st ⋆ lcnfObjMem arrObj ⋆ lcnfHeap (objs.eraseIdx k) ⋆ R) m := by
    have hf := lcnfHeap_focus objs hkLen
    rw [← lcnfHeap_eraseIdx objs] at hf
    rw [hf] at hm
    exact sep_cast hm (by ac_rfl)
  dsimp only [Func.wp, lcnf_array_pop_body]
  refine wp_call_of_spec _ _ (hexcl _ _ _ _ ?_)
  dsimp only [r2EnsureExclArraySpec, vals, Tup.map, Arg.val]
  have hwfEr : ∀ y ∈ objs.eraseIdx k, y.Wf := fun y hy => hwfObjs y (mem_of_mem_eraseIdx_arr hy)
  refine ⟨st, arrObj, objs.eraseIdx k, R, haddr, hcanon, hwfEr, hmSplit, ?_, ?_⟩
  · intro hne
    exact ⟨arr_cow_closed_bound hkLen rfl hcanon hnotSelf hclosed, (hrcNe1Ok hne).2⟩
  · have hnp0 : ¬ ((0 : BitVec 64) ≠ 0#64 ∧ arrObj.cap ≤ arrObj.fields.length ∧
        arrMaxCap ≤ arrObj.cap) := by simp
    have hcapEq : arrEnsureCap arrObj.fields.length arrObj.cap (0 : BitVec 64) = arrObj.cap := by
      simp [arrEnsureCap]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnp0), hcapEq]
    refine ⟨fun hneed => ?_, fun r st1 mid0 m1 hr0 hr8 hpr1 hrem1 _hfp1 hout hm1 => ?_⟩
    · rcases hneed with hne | ⟨h0, _⟩
      · exact (hrcNe1Ok hne).1
      · exact absurd rfl h0
    · rcases hout with ⟨_, hcanPre, _, haddr1, hrc1Br, hrcNeBr⟩
      c0_steps
      let rPre := mkArrObj r 1#32 arrObj.cap arrObj.fields
      let oldKeep := if arrObj.rc = 1#32 then emp
        else lcnfObjMem (arrObj.withRc (decNonExclRc arrObj.rc))
      have hm1Pre : (lcnfObjMem rPre ⋆ (rtC0Inv rt st1 ⋆ oldKeep ⋆ lcnfHeap mid0 ⋆ R)) m1 := by
        dsimp only [rPre, oldKeep]; exact sep_cast hm1 (by ac_rfl)
      apply wp_load_of (arr_load_sz_mid hcanPre hm1Pre)
      simp only [mkArrObj]
      let mid1 := if arrObj.rc = 1#32 then objs.eraseIdx k
        else (incChildrenObjs arrObj.fields (objs.eraseIdx k)).insertIdx k
          (arrObj.withRc (decNonExclRc arrObj.rc))
      have hmMid1 : (oldKeep ⋆ lcnfHeap mid0) = lcnfHeap mid1 := by
        by_cases hrc1 : arrObj.rc = 1#32
        · have h1 := hrc1Br hrc1
          dsimp only [oldKeep, mid1]
          simp only [hrc1, ↓reduceIte, emp_sep, h1.1]
        · have h2 := hrcNeBr hrc1
          dsimp only [oldKeep, mid1]
          simp only [hrc1, ↓reduceIte, h2.1]
          have hlenInc : k ≤ (incChildrenObjs arrObj.fields (objs.eraseIdx k)).length := by
            simp [incChildrenObjs, List.length_eraseIdx, hkLen]; omega
          rw [lcnfHeap_insertIdx hlenInc]
      have hmMid1A : arrObj.rc = 1#32 → mid1 = objs.eraseIdx k := fun h1 => by
        simp [mid1, h1, arrObj]
      have hmMid1B : arrObj.rc ≠ 1#32 →
          mid1 = (incChildrenObjs arrObj.fields (objs.eraseIdx k)).insertIdx k
            (arrObj.withRc (decNonExclRc arrObj.rc)) := fun hne => by
        simp [mid1, hne, arrObj]
      by_cases hpos : 0 < arrObj.fields.length
      · have hne0 : BitVec.ofNat 64 arrObj.fields.length ≠ 0#64 := by
          intro h0
          have h1 := congrArg BitVec.toNat h0
          rw [BitVec.toNat_ofNat, hlenMod] at h1
          have h0n : (0#64 : BitVec 64).toNat = 0 := rfl
          omega
        sym =>
          fsteps
          tactic =>
              let len := arrObj.fields.length
              let old := arrObj.fields[len - 1]
              have hsplit : arrObj.fields = arrObj.fields.dropLast ++ [old] :=
                (arr_dropLast_append_last arrObj.fields hpos).symm
              have hdlLen : arrObj.fields.dropLast.length = len - 1 := by simp [len]
              have hm1S := lcnfObjMem_array_elim hcanPre hm1Pre
              have hhdrEq : (mkArrObj r 1#32 arrObj.cap arrObj.fields).header = arrHeaderWord :=
                mkArrObj_header r arrObj.cap arrObj.fields
              rw [hhdrEq] at hm1S
              simp only [mkArrObj] at hm1S
              rw [hsplit, array64_append, hdlLen] at hm1S
              have hs1 : array64 (r + 24#64 + BitVec.ofNat 64 (8 * (len - 1))) [old] =
                  cell64 (r + 24#64 + BitVec.ofNat 64 (8 * (len - 1))) old := by
                simp [array64, sep_emp]
              rw [hs1] at hm1S
              have hlenSplit : (arrObj.fields.dropLast ++ [old]).length = len := by rw [← hsplit]
              rw [hlenSplit] at hm1S
              have hmCell8 : (cell64 (r + 8#64) (BitVec.ofNat 64 len) ⋆
                  (cell64 r arrHeaderWord ⋆
                    cell64 (r + 16#64) (BitVec.ofNat 64 arrObj.cap) ⋆
                    array64 (r + 24#64) arrObj.fields.dropLast ⋆
                    cell64 (r + 24#64 + BitVec.ofNat 64 (8 * (len - 1))) old ⋆
                    region (r + BitVec.ofNat 64 (24 + 8 * len)) (8 * (arrObj.cap - len)) ⋆
                    rtC0Inv rt st1 ⋆ oldKeep ⋆ lcnfHeap mid0 ⋆ R)) m1 :=
                sep_cast hm1S (by ac_rfl)
              have hbvSub : BitVec.ofNat 64 len - 1#64 = BitVec.ofNat 64 (len - 1) := by
                apply BitVec.eq_of_toNat_eq
                have hlenTo : (BitVec.ofNat 64 arrObj.fields.length).toNat =
                    arrObj.fields.length := by rw [BitVec.toNat_ofNat, hlenMod]
                have hsub1 : (BitVec.ofNat 64 (arrObj.fields.length - 1)).toNat =
                    arrObj.fields.length - 1 := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                dsimp only [len]
                rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hlenTo]; exact hpos),
                  hlenTo, hsub1]
                rfl
              obtain ⟨hstOk, hm2⟩ := store_cell64 (BitVec.ofNat 64 len - 1#64) hmCell8
              c0_steps
              apply wp_store_sep ⟨hstOk, hm2⟩
              intro m2 hm2'
              rw [hbvSub] at hm2'
              c0_steps
              have hm2Old : (cell64 (r + 24#64 + BitVec.ofNat 64 (8 * (len - 1))) old ⋆
                  (cell64 (r + 8#64) (BitVec.ofNat 64 (len - 1)) ⋆
                    cell64 r arrHeaderWord ⋆
                    cell64 (r + 16#64) (BitVec.ofNat 64 arrObj.cap) ⋆
                    array64 (r + 24#64) arrObj.fields.dropLast ⋆
                    region (r + BitVec.ofNat 64 (24 + 8 * len)) (8 * (arrObj.cap - len)) ⋆
                    rtC0Inv rt st1 ⋆ oldKeep ⋆ lcnfHeap mid0 ⋆ R)) m2 :=
                sep_cast hm2' (by ac_rfl)
              have hmul8 : 8#64 * BitVec.ofNat 64 (len - 1) =
                  BitVec.ofNat 64 (8 * (len - 1)) := by
                rw [bv64_8mul_eq_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by dsimp only [len]; omega)]
              have hloadOld :
                  loadVal m2 i64 (r + 24#64 + 8#64 * (BitVec.ofNat 64 len - 1#64)) =
                  some old := by
                rw [hbvSub, hmul8]; exact loadVal_cell64 hm2Old
              apply wp_load_of hloadOld
              let rObj := mkArrObj r 1#32 arrObj.cap arrObj.fields.dropLast
              have hcanA : arrObj.fields.length ≤ arrObj.cap ∧ arrObj.cap ≤ arrMaxCap :=
                hcanon.2.2.2.2.2.2
              have hcanNew : ArrCanon rObj :=
                mkArrObj_canon hr0 hr8 (by decide)
                  (by rw [hdlLen]; dsimp only [len]; omega) hcanA.2
              let mid2 := rObj :: mid1
              have hm2Heap : (rtC0Inv rt st1 ⋆ lcnfHeap mid2 ⋆ R) m2 := by
                have hregAddr : r + BitVec.ofNat 64 (24 + 8 * len) =
                    r + 24#64 + BitVec.ofNat 64 (8 * (len - 1)) + 8#64 := by
                  apply BitVec.eq_of_toNat_eq
                  simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                have hregTail : r + BitVec.ofNat 64 (24 + 8 * arrObj.fields.dropLast.length) =
                    r + 24#64 + BitVec.ofNat 64 (8 * (len - 1)) := by
                  rw [hdlLen, ptr_add_24_mul8]
                have hmergeReg : (region (r + 24#64 + BitVec.ofNat 64 (8 * (len - 1)))
                      (8 * (arrObj.cap - arrObj.fields.dropLast.length)) ⋆
                    (cell64 (r + 8#64) (BitVec.ofNat 64 (len - 1)) ⋆
                      cell64 r arrHeaderWord ⋆
                      cell64 (r + 16#64) (BitVec.ofNat 64 arrObj.cap) ⋆
                      array64 (r + 24#64) arrObj.fields.dropLast ⋆
                      rtC0Inv rt st1 ⋆ oldKeep ⋆ lcnfHeap mid0 ⋆ R)) m2 := by
                  have hszEq : 8 * (arrObj.cap - arrObj.fields.dropLast.length) =
                      8 + 8 * (arrObj.cap - len) := by
                    rw [hdlLen]; dsimp only [len]; omega
                  have hfitM : 8 + 8 * (arrObj.cap - len) ≤ 2 ^ 64 := by
                    have := hcanA.2; unfold arrMaxCap at this; omega
                  rw [hszEq]
                  apply cell64_merge_region hfitM
                  rw [← hregAddr]
                  exact sep_cast hm2Old (by ac_rfl)
                have hparts : (cell64 r rObj.header ⋆
                    cell64 (r + 8#64) (BitVec.ofNat 64 arrObj.fields.dropLast.length) ⋆
                    cell64 (r + 16#64) (BitVec.ofNat 64 arrObj.cap) ⋆
                    array64 (r + 24#64) arrObj.fields.dropLast ⋆
                    region (r + BitVec.ofNat 64 (24 + 8 * arrObj.fields.dropLast.length))
                      (8 * (arrObj.cap - arrObj.fields.dropLast.length)) ⋆
                    (rtC0Inv rt st1 ⋆ oldKeep ⋆ lcnfHeap mid0 ⋆ R)) m2 := by
                  rw [hregTail, hdlLen]
                  rw [hdlLen] at hmergeReg
                  have hhdr : rObj.header = arrHeaderWord :=
                    mkArrObj_header r arrObj.cap arrObj.fields
                  rw [hhdr]
                  exact sep_cast hmergeReg (by ac_rfl)
                have hmRObj := mkArrObj_mem_of_parts hparts
                dsimp only [mid2]
                rw [lcnfHeap, ← hmMid1]
                exact sep_cast hmRObj (by ac_rfl)
              refine wp_call_of_spec _ _ (hdec _ _ _ _ ?_)
              dsimp only [r2DecObjSpec, vals, Tup.map, Arg.val]
              by_cases hskip : old = 0#64 ∨ (old &&& 1#64) ≠ 0#64
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hskip)]
                sym =>
                  fsteps
                  tactic =>
                    refine hk r st1 mid2 m2 hr0 hr8 hpr1 hrem1
                      (fun h1 => haddr ▸ haddr1 h1 (Or.inl rfl))
                      rObj mid1 mid2 rfl hmMid1A hmMid1B rfl ?_ hm2Heap
                    rw [dite_eq_left hpos]
                    simp only [DecObjRel]
                    rw [ite_eq_left_of_eq_true _ _ (eq_true hskip)]
                    exact True.intro
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hskip)]
                have hold0 : old ≠ 0#64 := fun h => hskip (Or.inl h)
                have hold1 : (old &&& 1#64) = 0#64 :=
                  Classical.not_not.mp fun h => hskip (Or.inr h)
                have hrc1OkCast : arrObj.rc = 1#32 → old ≠ 0#64 → (old &&& 1#64) = 0#64 →
                    ∀ o2 ∈ rObj :: objs.eraseIdx k, o2.addr = old → o2.rc = 1#32 →
                      (rObj :: objs.eraseIdx k).length ≤ st.workCap ∧
                        lcnfHeapClosed (rObj :: objs.eraseIdx k) ∧
                        RcSound old (rObj :: objs.eraseIdx k) := by
                  intro h1 ho0 ho1
                  have hrEq := haddr ▸ haddr1 h1 (Or.inl rfl)
                  have hrObjEq : rObj = mkArrObj arr 1#32 arrObj.cap arrObj.fields.dropLast := by
                    dsimp only [rObj]; rw [hrEq]
                  rw [hrObjEq]
                  exact hrc1Ok hpos h1 ho0 ho1
                have hltPos : arrObj.fields.length - 1 < arrObj.fields.length := by omega
                obtain ⟨hwfMid2, obj, hobjMem, hobjAddr, hobjRc1⟩ :=
                  arr_r2_dec_in_bounds hkLen rfl hcanon hnotSelf hwfObjs hclosed hrc1OkCast
                    (fun hne => (hrcNe1Ok hne).2) (List.getElem_mem hltPos) hcanNew hpr1
                    hmMid1A hmMid1B rfl hm2Heap hold0 hold1
                refine ⟨st1, mid2, R, ⟨obj, hobjMem, hobjAddr, hobjRc1⟩, hwfMid2, hm2Heap, ?_⟩
                intro st2 objs' m3 hpr2 hrem2 hdec' hm3
                sym =>
                  fsteps
                  tactic =>
                    refine hk r st2 objs' m3 hr0 hr8 (hpr1.trans hpr2) (by omega)
                      (fun h1 => haddr ▸ haddr1 h1 (Or.inl rfl))
                      rObj mid1 mid2 rfl hmMid1A hmMid1B rfl ?_ hm3
                    rw [dite_eq_left hpos]; exact hdec'
      · have hlen0 : arrObj.fields.length = 0 := Nat.eq_zero_of_not_pos hpos
        sym =>
          fsteps
          tactic =>
              let rObj := mkArrObj r 1#32 arrObj.cap arrObj.fields.dropLast
              have hdlEq : arrObj.fields.dropLast = arrObj.fields := by
                have he : arrObj.fields = [] := List.eq_nil_of_length_eq_zero hlen0
                simp [he]
              have hobjEq : rObj = rPre := by dsimp only [rObj, rPre]; rw [hdlEq]
              let mid2 := rObj :: mid1
              have hm1Heap : (rtC0Inv rt st1 ⋆ lcnfHeap mid2 ⋆ R) m1 := by
                dsimp only [mid2]
                rw [hobjEq, lcnfHeap, ← hmMid1]
                exact sep_cast hm1Pre (by ac_rfl)
              refine hk r st1 mid2 m1 hr0 hr8 hpr1 hrem1
                (fun h1 => haddr ▸ haddr1 h1 (Or.inl rfl))
                rObj mid1 mid2 rfl hmMid1A hmMid1B rfl ?_ hm1Heap
              rw [dite_eq_right hpos]

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers
