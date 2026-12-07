/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Containers
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.lcnf_ba_empty
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_alloc_sarray
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt.lcnf_mark_persistent
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.L3aHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# WP Soundness Proof for `lcnf_ba_empty` (`Runtime.Proofs.Containers.lcnf_ba_empty`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers

open Std.ExtHashMap
open LeanQbe.T
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

private theorem rtC0Inv_load_s_ba_empty_2 {rt : BitVec 64} {st : RtC0State}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (rtC0Inv rt st ⋆ R) m) :
    loadVal m i64 (rt + 33544#64) = some st.hdr.s_ba_empty := by
  have hm' : (rtC0Inv rt st ⋆ emp ⋆ R) m := by
    rw [← Std.ExtHashMap.sep_emp (rtC0Inv rt st)] at hm
    exact hm
  exact rtC0Inv_load_s_ba_empty hm'

private theorem markPersist_singleton_baEmpty {p : BitVec 64} {objs' : List LcnfObj}
    (hmp : MarkPersistRel p [mkBaObj p 1#32 0 []] objs') :
    objs' = [mkBaObj p 0#32 0 []] := by
  rcases hmp with ⟨hlen, _, _, _, hzip⟩
  cases objs' with
  | nil => simp at hlen
  | cons o' tl =>
    cases tl with
    | cons _ _ => simp at hlen
    | nil =>
      have hpair := hzip (mkBaObj p 1#32 0 [], o') (by simp)
      rcases hpair with ⟨_, haddr, hcs, hot, htag, hfun, har, hcap, hars, hstr,
        hfld, hdat, hlmb, hrc0, _⟩
      have hrc := hrc0 rfl
      rcases o' with ⟨ad, rc, cs, ot, tg, fn, ar, cp, az, sl, fl, sd, lm⟩
      dsimp only [mkBaObj] at haddr hcs hot htag hfun har hcap hars hstr hfld hdat hlmb hrc
      subst haddr hcs hot htag hfun har hcap hars hstr hfld hdat hlmb hrc
      rfl

/-- `Γ`-parametric WP soundness proof for `lcnf_ba_empty` against `lcnfBaEmptySpec`. -/
public theorem lcnf_ba_empty_wp (Γ : Env)
    (hr2_alloc_sarray : Γ.Has "r2_alloc_sarray" r2AllocSarraySpec)
    (hlcnf_mark_persistent : Γ.Has "lcnf_mark_persistent" lcnfMarkPersistentSpec) :
    ∀ xs m Q X, lcnfBaEmptySpec xs m Q X → Func.wp Γ lcnf_ba_empty_body xs m Q X := by
  intro ⟨rt, ⟨⟩⟩ m Q X ⟨st, R, hm, hSpec⟩
  dsimp only [Func.wp, lcnf_ba_empty_body]
  change LeanQbe.T.wp _ _ _ _ _
  sym =>
    fsteps_nogrp
    tactic =>
      rw [wp_load]
      refine ⟨st.hdr.s_ba_empty, rtC0Inv_load_s_ba_empty_2 hm, ?_⟩
      by_cases hempty : st.hdr.s_ba_empty ≠ 0#64
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hempty)] at hSpec
        sym =>
          fsteps
          all_goals tactic =>
            first | exact hSpec | exact absurd ‹st.hdr.s_ba_empty = 0› hempty
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hempty)] at hSpec
        have hempty0 : st.hdr.s_ba_empty = 0#64 := Classical.not_not.mp hempty
        rcases hSpec with ⟨hw1, hav, hk⟩
        sym =>
          fsteps
          tactic =>
              refine LeanQbe.T.wp_call_of_spec _ _ (hr2_alloc_sarray _ _ _ _ ?_)
              dsimp only [r2AllocSarraySpec, vals, Tup.map, Arg.val]
              have h00 : (0 : BitVec 64).toNat ≤ (0 : BitVec 64).toNat ∧
                  (0 : BitVec 64).toNat ≤ baMaxCap := by simp [baMaxCap]
              rw [ite_eq_left_of_eq_true _ _ (eq_true h00)]
              have hba24 : baAllocBytes (0 : BitVec 64).toNat = 24 := by
                simp [baAllocBytes, align8]
              rw [hba24]
              refine ⟨st, R, hav, hm, fun p st1 m1 hp0 hp8 hpr1 hrem1 _ hm1 => ?_⟩
              change LeanQbe.T.wp _ _ _ _ _
              have hmObj1 : (rtC0Inv rt st1 ⋆ lcnfObjMem (mkBaObj p 1#32 0 []) ⋆ R) m1 := by
                have hpParts : (cell64 p baHeaderWord ⋆
                    cell64 (p + 8#64) (BitVec.ofNat 64 ([] : List UInt8).length) ⋆
                    cell64 (p + 16#64) (BitVec.ofNat 64 0) ⋆
                    bytes (p + 24#64) [] ⋆
                    region (p + 24#64 + BitVec.ofNat 64 ([] : List UInt8).length)
                      (baAllocBytes 0 - 24 - ([] : List UInt8).length) ⋆
                    (rtC0Inv rt st1 ⋆ R)) m1 := by
                  have hb0 : baAllocBytes 0 = 24 := by simp [baAllocBytes, align8]
                  rw [hb0, List.length_nil, show 24 - 24 - 0 = 0 by rfl, region_zero,
                    bytes_nil_eq, Std.ExtHashMap.sep_emp, Std.ExtHashMap.sep_emp]
                  rw [show (0#64 : BitVec 64) = (0 : BitVec 64) from rfl]
                  rw [show 24 - 24 = 0 by rfl, region_zero, Std.ExtHashMap.sep_emp] at hm1
                  exact sep_cast hm1 (by ac_rfl)
                exact sep_cast (mkBaObj_mem_of_parts hpParts) (by ac_rfl)
              refine LeanQbe.T.wp_call_of_spec _ _ (hlcnf_mark_persistent _ _ _ _ ?_)
              dsimp only [lcnfMarkPersistentSpec, vals, Tup.map, Arg.val]
              have hand0 : (p &&& 1#64) = 0#64 := bv64_and1_zero_of_mod8 hp8
              have hnotAnd : ¬ (p &&& 1#64) ≠ 0#64 := by simp [hand0]
              rw [ite_eq_right_of_eq_false _ _ (eq_false hnotAnd)]
              have hcan1 : BaCanon (mkBaObj p 1#32 0 []) :=
                mkBaObj_canon hp0 hp8 (by decide) (by simp) (by unfold baMaxCap; omega)
              have hwf1 : (mkBaObj p 1#32 0 []).Wf := hcan1.wf
              have hmHeap1 : (rtC0Inv rt st1 ⋆ lcnfHeap [mkBaObj p 1#32 0 []] ⋆ R) m1 := by
                simpa [lcnfHeap, Std.ExtHashMap.sep_emp] using hmObj1
              have hwc1 : ([mkBaObj p 1#32 0 []] : List LcnfObj).length ≤ st1.workCap := by
                rw [RtC0State.workCap_eq_of_preservesMeta hpr1]; exact hw1
              have hcl1 : lcnfHeapClosed [mkBaObj p 1#32 0 []] := by
                intro o ho a ha
                simp only [List.mem_singleton] at ho; subst ho
                simp [LcnfObj.childFields, mkBaObj, sarrayTag, closureTag, arrayTag] at ha
              refine ⟨st1, [mkBaObj p 1#32 0 []], R, hwc1, hmHeap1,
                ⟨mkBaObj p 1#32 0 [], by simp, rfl⟩,
                fun o ho => by simp at ho; subst ho; exact hwf1, hcl1, ?_⟩
              intro st2 objs' m2 hpr2 hrem2 hmp hm2
              rw [markPersist_singleton_baEmpty hmp] at hm2
              have hm2' :
                  (rtC0Inv rt st2 ⋆ emp ⋆ (lcnfObjMem (mkBaObj p 0#32 0 []) ⋆ R)) m2 := by
                simp only [lcnfHeap, Std.ExtHashMap.sep_emp] at hm2
                rw [← Std.ExtHashMap.sep_emp (rtC0Inv rt st2)]
                exact sep_cast hm2 (by ac_rfl)
              sym =>
                fsteps_nogrp
                tactic =>
                  obtain ⟨hstOk, hstMem⟩ := rtC0Inv_store_s_ba_empty p hm2'
                  rw [wp_store]
                  refine ⟨hstOk, ?_⟩
                  sym =>
                    fsteps
                    tactic =>
                      rw [show (33544 : BitVec 64) = 33544#64 from rfl]
                      let st3 : RtC0State := { st2 with hdr := { st2.hdr with s_ba_empty := p } }
                      have hm3' : (rtC0Inv rt st3 ⋆ lcnfObjMem (mkBaObj p 0#32 0 []) ⋆ R)
                          (storeMem m2 i64 (rt + 33544#64) p) := by
                        rw [Std.ExtHashMap.sep_emp] at hstMem
                        exact sep_cast hstMem (by ac_rfl)
                      have hpm12 : st2.PreservesMeta st := hpr1.trans hpr2
                      refine hk p st3 (storeMem m2 i64 (rt + 33544#64) p) hp0 hp8
                        ⟨hpm12.1, hpm12.2.1, hpm12.2.2.2.1, hpm12.2.2.2.2.1,
                          hpm12.2.2.2.2.2.1, hpm12.2.2.2.2.2.2.1, hpm12.2.2.2.2.2.2.2.1,
                          hpm12.2.2.2.2.2.2.2.2⟩ ?_ rfl hm3'
                      change st2.rem ≤ st.rem; omega

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers
