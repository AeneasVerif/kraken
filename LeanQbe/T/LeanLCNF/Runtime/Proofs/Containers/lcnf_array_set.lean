/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Containers
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.lcnf_array_set
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_ensure_excl_array
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_dec_obj
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.L3bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Cow
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# WP Soundness Proof for `lcnf_array_set` (`Runtime.Proofs.Containers.lcnf_array_set`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-- `Γ`-parametric WP soundness proof for `lcnf_array_set` against `lcnfArraySetSpec`. -/
public theorem lcnf_array_set_wp (Γ : Env)
    (hexcl : Γ.Has "r2_ensure_excl_array" r2EnsureExclArraySpec)
    (hdec : Γ.Has "r2_dec_obj" r2DecObjSpec) :
    ∀ xs m Q X, lcnfArraySetSpec xs m Q X → Func.wp Γ lcnf_array_set_body xs m Q X := by
  intro ⟨rt, arr, idx, v, unboxed, ⟨⟩⟩ m Q X
    ⟨st, objs, k, hkLen, R, haddr, hcanon, hnotSelf, hwfObjs, hclosed, hm, hPost⟩
  let arrObj := objs[k]
  change arrObj.addr = arr at haddr
  have hlen64 := hcanon.len_lt_64
  have hlenMod : arrObj.fields.length % 2 ^ 64 = arrObj.fields.length := Nat.mod_eq_of_lt hlen64
  have hlenTo : (BitVec.ofNat 64 arrObj.fields.length).toNat = arrObj.fields.length := by
    rw [BitVec.toNat_ofNat, hlenMod]
  have hmArr : (lcnfObjMem arrObj ⋆ (rtC0Inv rt st ⋆ lcnfHeap (objs.eraseIdx k) ⋆ R)) m := by
    have hf := lcnfHeap_focus objs hkLen
    rw [← lcnfHeap_eraseIdx objs] at hf
    rw [hf] at hm
    exact sep_cast hm (by ac_rfl)
  have hmElim := lcnfObjMem_array_elim hcanon hmArr
  let iNat :=
    if unboxed ≠ 0#64 then idx.toNat
    else if (idx &&& 1#64) ≠ 0#64 then (idx >>> 1).toNat
    else arrObj.fields.length
  let iBv : BitVec 64 :=
    if unboxed ≠ 0#64 then idx
    else if (idx &&& 1#64) ≠ 0#64 then idx >>> 1#64
    else BitVec.ofNat 64 arrObj.fields.length
  have hiTo : iBv.toNat = iNat := by
    dsimp only [iBv, iNat]
    split
    · rfl
    · split
      · rfl
      · exact hlenTo
  dsimp only [Func.wp, lcnf_array_set_body]
  change LeanQbe.T.wp _ _ _ _ _
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_join_group (P := fun (xs : Tup Val [i64]) m' => match xs with
        | (iv, PUnit.unit) => m = m' ∧ iv = iBv) ?_ ?_
      · intro _ ⟨iv, ⟨⟩⟩ m' ⟨hmEq, hiv⟩
        subst hiv; rcases hmEq with rfl
        by_cases hlt : iNat < arrObj.fields.length
        · rw [dite_eq_left hlt] at hPost
          rcases hPost with ⟨hrcNe1Ok, hrc1Ok, _hvClose, hk⟩
          have hltMod : ¬ arrObj.fields.length % 2 ^ 64 ≤ iBv.toNat := by
            rw [hiTo, hlenMod]; omega
          sym =>
            fsteps
            tactic =>
              refine wp_call_of_spec _ _ (hexcl _ _ _ _ ?_)
              dsimp only [r2EnsureExclArraySpec, vals, Tup.map, Arg.val]
              have hnotPanic : ¬ ((0 : BitVec 64) ≠ 0#64 ∧ arrObj.cap ≤ arrObj.fields.length ∧
                  arrMaxCap ≤ arrObj.cap) := by simp
              have hcapEq : arrEnsureCap arrObj.fields.length arrObj.cap (0 : BitVec 64) =
                  arrObj.cap := by simp [arrEnsureCap]
              have hmSplit : (rtC0Inv rt st ⋆ lcnfObjMem arrObj ⋆ lcnfHeap (objs.eraseIdx k) ⋆
                  R) m := sep_cast hmArr (by ac_rfl)
              have hwfEr : ∀ y ∈ objs.eraseIdx k, y.Wf :=
                fun y hy => hwfObjs y (mem_of_mem_eraseIdx_arr hy)
              refine ⟨st, arrObj, objs.eraseIdx k, R, haddr, hcanon, hwfEr, hmSplit, ?_, ?_⟩
              · intro hne
                refine ⟨arr_cow_closed_bound hkLen rfl hcanon hnotSelf hclosed, (hrcNe1Ok hne).2⟩
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hnotPanic), hcapEq]
                refine ⟨fun hneed => ?_, fun r st1 mid0 m1 hr0 hr8 hpr1 hrem1 _ hout hm1 => ?_⟩
                · rcases hneed with hne | ⟨h0, _⟩
                  · exact (hrcNe1Ok hne).1
                  · exact absurd rfl h0
                · rcases hout with ⟨_, hcanPre, _, haddr1, hrc1Br, hrcNeBr⟩
                  let rPre := mkArrObj r 1#32 arrObj.cap arrObj.fields
                  let oldKeep := if arrObj.rc = 1#32 then emp
                    else lcnfObjMem (arrObj.withRc (decNonExclRc arrObj.rc))
                  have hm1Obj :
                      (lcnfObjMem rPre ⋆ (rtC0Inv rt st1 ⋆ oldKeep ⋆ lcnfHeap mid0 ⋆ R)) m1 := by
                    dsimp only [rPre, oldKeep]; exact sep_cast hm1 (by ac_rfl)
                  have hm1S := lcnfObjMem_array_elim hcanPre hm1Obj
                  have hmArrPre : (array64 (r + 24#64) arrObj.fields ⋆
                      (cell64 r rPre.header ⋆
                        cell64 (r + 8#64) (BitVec.ofNat 64 rPre.fields.length) ⋆
                        cell64 (r + 16#64) (BitVec.ofNat 64 rPre.cap) ⋆
                        region (r + BitVec.ofNat 64 (24 + 8 * rPre.fields.length))
                          (8 * (rPre.cap - rPre.fields.length)) ⋆
                        rtC0Inv rt st1 ⋆ oldKeep ⋆ lcnfHeap mid0 ⋆ R)) m1 := by
                    dsimp only [rPre, mkArrObj] at hm1S ⊢
                    exact sep_cast hm1S (by ac_rfl)
                  have hltBv : iBv.toNat < arrObj.fields.length := by rw [hiTo]; exact hlt
                  have hmulBv : 8#64 * iBv = BitVec.ofNat 64 (8 * iNat) := by
                    rw [bv64_8mul_eq_ofNat, hiTo]
                  have hdivIdx : (8#64 * iBv).toNat / 8 = iNat := by
                    have hcapMax := hcanon.2.2.2.2.2.2.2
                    have hlenLe := hcanon.2.2.2.2.2.2.1
                    have hlt64 : 8 * iNat < 2 ^ 64 := by unfold arrMaxCap at hcapMax; omega
                    rw [hmulBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
                    omega
                  let old := arrObj.fields[iNat]
                  clear hm1 hm1Obj hm1S
                  sym =>
                    fsteps
                    tactic =>
                      rename_i m2 pk hpkEq _hpkLen hmRaw
                      rw [hpkEq, hdivIdx] at hmRaw
                      have hm2' := hmRaw
                      have hOldArg : ∀ h, arrObj.fields[(8#64 * if ¬unboxed = 0#64 then idx else
                          if ¬idx &&& 1#64 = 0#64 then idx >>> 1#64
                          else BitVec.ofNat 64 arrObj.fields.length).toNat / 8]'h = old :=
                        fun h => by dsimp only [old]; congr 1
                      rw [hOldArg]
                      let rObj := mkArrObj r 1#32 arrObj.cap (arrObj.fields.set iNat v)
                      have hlenNew :
                          (arrObj.fields.set iNat v).length = arrObj.fields.length := by simp
                      have hcanNew : ArrCanon rObj :=
                        mkArrObj_canon hr0 hr8 (by decide)
                          (by rw [hlenNew]; exact hcanon.2.2.2.2.2.2.1)
                          hcanon.2.2.2.2.2.2.2
                      let mid1 := if arrObj.rc = 1#32 then objs.eraseIdx k
                        else (incChildrenObjs arrObj.fields (objs.eraseIdx k)).insertIdx k
                          (arrObj.withRc (decNonExclRc arrObj.rc))
                      let mid2 := rObj :: mid1
                      have hm2Heap : (rtC0Inv rt st1 ⋆ lcnfHeap mid2 ⋆ R) m2 := by
                        have hmRObj : (lcnfObjMem rObj ⋆
                            (rtC0Inv rt st1 ⋆ oldKeep ⋆ lcnfHeap mid0 ⋆ R)) m2 := by
                          have hparts : (cell64 r (mkArrObj r 1#32 arrObj.cap
                                (arrObj.fields.set iNat v)).header ⋆
                              cell64 (r + 8#64)
                                (BitVec.ofNat 64 (arrObj.fields.set iNat v).length) ⋆
                              cell64 (r + 16#64) (BitVec.ofNat 64 arrObj.cap) ⋆
                              array64 (r + 24#64) (arrObj.fields.set iNat v) ⋆
                              region (r + BitVec.ofNat 64
                                  (24 + 8 * (arrObj.fields.set iNat v).length))
                                (8 * (arrObj.cap - (arrObj.fields.set iNat v).length)) ⋆
                              (rtC0Inv rt st1 ⋆ oldKeep ⋆ lcnfHeap mid0 ⋆ R)) m2 := by
                            rw [mkArrObj_header, hlenNew]
                            have hrPreHdr : rPre.header = arrHeaderWord :=
                              mkArrObj_header r arrObj.cap arrObj.fields
                            dsimp only [rPre] at hm2'
                            rw [hrPreHdr] at hm2'
                            exact sep_cast hm2' (by ac_rfl)
                          exact mkArrObj_mem_of_parts hparts
                        have hmMid1 : (oldKeep ⋆ lcnfHeap mid0) = lcnfHeap mid1 := by
                          by_cases hrc1 : arrObj.rc = 1#32
                          · have h1 := hrc1Br hrc1
                            dsimp only [oldKeep, mid1]
                            simp only [hrc1, ↓reduceIte, emp_sep, h1.1]
                          · have h2 := hrcNeBr hrc1
                            dsimp only [oldKeep, mid1]
                            simp only [hrc1, ↓reduceIte, h2.1]
                            have hlenInc :
                                k ≤ (incChildrenObjs arrObj.fields (objs.eraseIdx k)).length := by
                              simp [incChildrenObjs, List.length_eraseIdx, hkLen]; omega
                            rw [lcnfHeap_insertIdx hlenInc]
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
                            exact hk r st1 mid2 m2 hr0 hr8 hpr1 hrem1
                              (fun h1 => haddr ▸ haddr1 h1 (Or.inl rfl))
                              rObj mid1 mid2 rfl
                              (fun h1 => by
                                dsimp only [mid1, arrObj] at *
                                rw [ite_eq_left_of_eq_true _ _ (eq_true h1)])
                              (fun hne => by
                                dsimp only [mid1, arrObj] at *
                                rw [ite_eq_right_of_eq_false _ _ (eq_false hne)])
                              rfl (by
                                dsimp only [old] at hskip; dsimp only [DecObjRel]
                                rw [ite_eq_left_of_eq_true _ _ (eq_true hskip)]) hm2Heap
                      · rw [ite_eq_right_of_eq_false _ _ (eq_false hskip)]
                        have hold0 : old ≠ 0#64 := fun h => hskip (Or.inl h)
                        have hold1 : (old &&& 1#64) = 0#64 :=
                          Classical.not_not.mp fun h => hskip (Or.inr h)
                        have hrc1OkCast : arrObj.rc = 1#32 → old ≠ 0#64 →
                            (old &&& 1#64) = 0#64 →
                            ∀ o2 ∈ rObj :: objs.eraseIdx k, o2.addr = old → o2.rc = 1#32 →
                              (rObj :: objs.eraseIdx k).length ≤ st.workCap ∧
                                lcnfHeapClosed (rObj :: objs.eraseIdx k) ∧
                                RcSound old (rObj :: objs.eraseIdx k) := by
                          intro h1 ho0 ho1
                          have hrEq := haddr ▸ haddr1 h1 (Or.inl rfl)
                          have hrObjEq : rObj =
                              mkArrObj arr 1#32 arrObj.cap (arrObj.fields.set iNat v) := by
                            dsimp only [rObj]; rw [hrEq]
                          rw [hrObjEq]
                          exact hrc1Ok h1 ho0 ho1
                        obtain ⟨hwfMid2, obj, hobjMem, hobjAddr, hobjRc1⟩ :=
                          arr_r2_dec_in_bounds hkLen rfl hcanon hnotSelf hwfObjs hclosed hrc1OkCast
                            (fun hne => (hrcNe1Ok hne).2) (List.getElem_mem hlt) hcanNew hpr1
                            (fun h1 => by
                              dsimp only [mid1, arrObj] at *
                              rw [ite_eq_left_of_eq_true _ _ (eq_true h1)])
                            (fun hne => by
                              dsimp only [mid1, arrObj] at *
                              rw [ite_eq_right_of_eq_false _ _ (eq_false hne)])
                            rfl hm2Heap hold0 hold1
                        refine ⟨st1, mid2, R, ⟨obj, hobjMem, hobjAddr, hobjRc1⟩, hwfMid2,
                          hm2Heap, ?_⟩
                        intro st2 objs' m3 hpr2 hrem2 hdec hm3
                        sym =>
                          fsteps
                          tactic =>
                            exact hk r st2 objs' m3 hr0 hr8 (hpr1.trans hpr2) (by omega)
                              (fun h1 => haddr ▸ haddr1 h1 (Or.inl rfl))
                              rObj mid1 mid2 rfl
                              (fun h1 => by
                                dsimp only [mid1, arrObj] at *
                                rw [ite_eq_left_of_eq_true _ _ (eq_true h1)])
                              (fun hne => by
                                dsimp only [mid1, arrObj] at *
                                rw [ite_eq_right_of_eq_false _ _ (eq_false hne)])
                              rfl hdec hm3
        · rw [dite_eq_right hlt] at hPost
          rcases hPost with ⟨hvClose, hk⟩
          have hgeMod : arrObj.fields.length % 2 ^ 64 ≤ iBv.toNat := by
            rw [hiTo, hlenMod]; omega
          sym =>
            fsteps
            tactic =>
              refine wp_call_of_spec _ _ (hdec _ _ _ _ ?_)
              dsimp only [r2DecObjSpec, vals, Tup.map, Arg.val]
              by_cases hskip : v = 0#64 ∨ (v &&& 1#64) ≠ 0#64
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hskip)]
                sym =>
                  fsteps
                  tactic =>
                    exact hk st objs m (RtC0State.PreservesMeta.refl st) rfl
                      (by simp [DecObjRel, hskip]) hm
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hskip)]
                have hv0 : v ≠ 0#64 := fun h => hskip (Or.inl h)
                have hv1 : (v &&& 1#64) = 0#64 := Classical.not_not.mp fun h => hskip (Or.inr h)
                obtain ⟨vo, hvoMem, hvoAddr, hvoRc1⟩ := hvClose ⟨hv0, hv1⟩
                refine ⟨st, objs, R, ⟨vo, hvoMem, hvoAddr, fun h1 =>
                  ⟨(hvoRc1 h1).1, hclosed, (hvoRc1 h1).2⟩⟩, hwfObjs, hm, ?_⟩
                intro st' objs' m1 hpr hrem hdec' hm1
                sym => fsteps; tactic => exact hk st' objs' m1 hpr hrem hdec' hm1
      · intro Jout hJout
        sym =>
          fsteps
          · tactic =>
              refine ⟨rfl, ?_⟩
              have hu : unboxed ≠ 0#64 := fun h => (by assumption : ¬ unboxed = 0) h
              simp [iBv, hu]
          · tactic =>
              refine ⟨rfl, ?_⟩
              have hu : (unboxed ≠ 0#64) = False := eq_false (fun h => h (by assumption))
              have hi1 : (idx &&& 1#64) ≠ 0#64 := by assumption
              simp [iBv, hu, hi1]
          · tactic =>
              refine ⟨rfl, ?_⟩
              dsimp only [iBv]
              rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => h (by assumption)),
                ite_eq_right_of_eq_false _ _ (eq_false fun h => h (by assumption))]

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers
