/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Containers
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_ensure_excl_ba
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_alloc_sarray
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_mem_copy_bytes
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt.lcnf_free_obj
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.L3aHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Cow
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# WP Soundness Proof for `r2_ensure_excl_ba` (`Runtime.Proofs.Containers.r2_ensure_excl_ba`)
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

private theorem ba_ensure_fast_ok {rt ba : BitVec 64} {st : RtC0State} {baObj : LcnfObj}
    {expand : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {P_panic : Prop}
    (hcanon : BaCanon baObj) (haddr : baObj.addr = ba) (hrc1 : baObj.rc = 1#32)
    (hfast : expand = 0#64 ∨ baObj.arrSize < baObj.cap)
    (hm : (rtC0Inv rt st ⋆ lcnfObjMem baObj ⋆ R) m)
    (hk : if expand ≠ 0#64 ∧ baObj.cap ≤ baObj.arrSize ∧ baMaxCap ≤ baObj.cap then
        P_panic
      else
        let newCap := baEnsureCap baObj.arrSize baObj.cap expand
        let needAlloc := baObj.rc ≠ 1#32 ∨ (expand ≠ 0#64 ∧ baObj.arrSize ≥ baObj.cap)
        let reqBytes := baAllocBytes newCap
        (needAlloc → st.hasFree reqBytes ∨ reqBytes ≤ st.rem) ∧
        ∀ r st' m',
          r ≠ 0#64 → r.toNat % 8 = 0 →
          st'.PreservesMeta st → st'.rem ≤ st.rem →
          (baObj.rc = 1#32 → (expand = 0#64 ∨ baObj.arrSize < baObj.cap) → r = ba ∧ st' = st) →
          (expand ≠ 0#64 → baObj.arrSize < newCap) →
          newCap ≤ baMaxCap →
          (rtC0Inv rt st' ⋆ lcnfObjMem (mkBaObj r 1#32 newCap baObj.scalarData) ⋆
            (if baObj.rc = 1#32 then emp
             else lcnfObjMem (baObj.withRc (decNonExclRc baObj.rc))) ⋆
            R) m' →
          Q (r, ()) m') :
    Q (ba, ()) m := by
  have hnotPanic : ¬ (expand ≠ 0#64 ∧ baObj.cap ≤ baObj.arrSize ∧ baMaxCap ≤ baObj.cap) := by
    rcases hfast with rfl | hlt
    · simp
    · omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnotPanic)] at hk
  have hcapEq : baEnsureCap baObj.arrSize baObj.cap expand = baObj.cap :=
    (baEnsureCap_eq_gen _ _ _).trans (ensureCapGen_of_fast hfast)
  have hmemEq : lcnfObjMem (mkBaObj ba 1#32 (baEnsureCap baObj.arrSize baObj.cap expand)
      baObj.scalarData) = lcnfObjMem baObj := by
    rw [hcapEq, ← haddr, ← hrc1, lcnfObjMem_mkBaObj_eq_of_canon hcanon]
  have hm' : (rtC0Inv rt st ⋆
      lcnfObjMem (mkBaObj ba 1#32 (baEnsureCap baObj.arrSize baObj.cap expand) baObj.scalarData) ⋆
      (if baObj.rc = 1#32 then emp else lcnfObjMem (baObj.withRc (decNonExclRc baObj.rc))) ⋆
      R) m := by
    rw [hmemEq, ite_eq_left_of_eq_true _ _ (eq_true hrc1)]
    exact sep_cast hm (by ac_rfl)
  refine hk.2 ba st m (haddr ▸ hcanon.1) (haddr ▸ hcanon.2.1) (RtC0State.PreservesMeta.refl st)
    (Nat.le_refl _) (fun _ _ => ⟨rfl, rfl⟩) ?_ ?_ hm'
  · intro hex
    rcases hfast with h0 | hlt
    · exact absurd h0 hex
    · rw [hcapEq]; exact hlt
  · rw [hcapEq]; exact hcanon.2.2.2.2.2.2.2.2

/-- `Γ`-parametric WP soundness proof for `r2_ensure_excl_ba` against `r2EnsureExclBaSpec`. -/
public theorem r2_ensure_excl_ba_wp (Γ : Env)
    (hr2_alloc_sarray : Γ.Has "r2_alloc_sarray" r2AllocSarraySpec)
    (hr2_mem_copy_bytes : Γ.Has "r2_mem_copy_bytes" r2MemCopyBytesSpec)
    (hlcnf_free_obj : Γ.Has "lcnf_free_obj" lcnfFreeObjSpec) :
    ∀ xs m Q X, r2EnsureExclBaSpec xs m Q X →
      Func.wp Γ r2_ensure_excl_ba_body xs m Q X := by
  intro ⟨rt, ba, expand, ⟨⟩⟩ m Q X ⟨st, baObj, R, haddr, hcanon, hm, hPost⟩
  subst haddr
  have hwf := hcanon.wf
  have hsz64 := hcanon.arrSize_lt_64
  have harsMod : baObj.arrSize % 2 ^ 64 = baObj.arrSize := Nat.mod_eq_of_lt hsz64
  dsimp only [Func.wp, r2_ensure_excl_ba_body]
  change LeanQbe.T.wp _ _ _ _ _
  refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ _ _ (ba_load_header_mid hm) ?_
  sym =>
    fsteps_nogrp
    tactic =>
      refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ _ _ (ba_load_sz_mid hcanon hm) ?_
      sym =>
        fsteps_nogrp
        tactic =>
          refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ _ _ (ba_load_cap_mid hcanon hm) ?_
          refine ensureExclCore_wp (init := 8) (maxc := baMaxCap)
            (by decide) (by decide) (by decide)
            hcanon.2.2.2.2.2.2.2.1 hcanon.2.2.2.2.2.2.2.2
            (fun hrc hfast => ba_ensure_fast_ok hcanon rfl (ba_rc_of_mask_eq1 hwf hrc) hfast
              hm hPost)
            (fun hp => by rw [ite_eq_left_of_eq_true _ _ (eq_true hp)] at hPost; exact hPost)
            (fun hslow hpanic _ => by
              rw [ite_eq_right_of_eq_false _ _ (eq_false hpanic)] at hPost
              rcases hPost with ⟨hav, hpost⟩
              have hslowRc := hslow.imp_left (ba_rc_ne1_of_mask hwf)
              have hcapProps := ensureCapGen_props (init := 8) (maxc := baMaxCap)
                (by decide) (by decide)
                hcanon.2.2.2.2.2.2.2.1 hcanon.2.2.2.2.2.2.2.2 hpanic
              rw [← baEnsureCap_eq_gen] at hcapProps ⊢
              let newCap := baEnsureCap baObj.arrSize baObj.cap expand
              have hszLe : baObj.arrSize ≤ newCap := hcapProps.1
              have hcapMax : newCap ≤ baMaxCap := hcapProps.2.1
              have hcap64New : newCap < 2 ^ 64 := by unfold baMaxCap at hcapMax; omega
              change LeanQbe.T.wp _ _ _ _ _
              refine LeanQbe.T.wp_call_of_spec _ _ (hr2_alloc_sarray _ _ _ _ ?_)
              dsimp only [r2AllocSarraySpec, vals, Tup.map, Arg.val]
              have hszTo : (BitVec.ofNat 64 baObj.arrSize).toNat = baObj.arrSize := by
                rw [BitVec.toNat_ofNat, harsMod]
              have hncTo : (BitVec.ofNat 64 newCap).toNat = newCap := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap64New]
              have hvalidA :
                  (BitVec.ofNat 64 baObj.arrSize).toNat ≤ (BitVec.ofNat 64 newCap).toNat ∧
                  (BitVec.ofNat 64 newCap).toNat ≤ baMaxCap := by
                rw [hszTo, hncTo]; exact ⟨hszLe, hcapMax⟩
              rw [ite_eq_left_of_eq_true _ _ (eq_true hvalidA)]
              refine ⟨st, lcnfObjMem baObj ⋆ R, ?_, sep_cast hm (by ac_rfl),
                fun r st1 m1 hr0 hr8 hpr1 hrem1 _ hm1 => ?_⟩
              · rw [hncTo]; exact hav hslowRc
              · rw [hncTo] at hm1
                change LeanQbe.T.wp _ _ _ _ _
                sym =>
                  fsteps
                  tactic =>
                    have hlenData :
                        baObj.scalarData.length = (BitVec.ofNat 64 baObj.arrSize).toNat := by
                      rw [hszTo]; exact hcanon.2.2.2.2.2.2.1.symm
                    have hfitRem : baAllocBytes newCap - 24 ≤ 2 ^ 64 := by
                      unfold baAllocBytes align8 baMaxCap at *; omega
                    refine LeanQbe.T.wp_call_of_spec _ _ (hr2_mem_copy_bytes _ _ _ _ ?_)
                    dsimp only [r2MemCopyBytesSpec, vals, Tup.map, Arg.val]
                    have hm1' : (bytes (baObj.addr + 24#64) baObj.scalarData ⋆
                        region (r + 24#64) (baAllocBytes newCap - 24) ⋆
                        (rtC0Inv rt st1 ⋆ cell64 r baHeaderWord ⋆
                          cell64 (r + 8#64) (BitVec.ofNat 64 baObj.arrSize) ⋆
                          cell64 (r + 16#64) (BitVec.ofNat 64 newCap) ⋆
                          cell64 baObj.addr baObj.header ⋆
                          cell64 (baObj.addr + 8#64) (BitVec.ofNat 64 baObj.arrSize) ⋆
                          cell64 (baObj.addr + 16#64) (BitVec.ofNat 64 baObj.cap) ⋆
                          region (baObj.addr + BitVec.ofNat 64 (24 + baObj.scalarData.length))
                            (baAllocBytes baObj.cap - (24 + baObj.scalarData.length)) ⋆
                          R)) m1 := by
                      have h1S := lcnfObjMem_sarray_elim hcanon
                        (R := rtC0Inv rt st1 ⋆ cell64 r baHeaderWord ⋆
                          cell64 (r + 8#64) (BitVec.ofNat 64 baObj.arrSize) ⋆
                          cell64 (r + 16#64) (BitVec.ofNat 64 newCap) ⋆
                          region (r + 24#64) (baAllocBytes newCap - 24) ⋆ R)
                        (sep_cast hm1 (by ac_rfl))
                      exact sep_cast h1S (by ac_rfl)
                    refine ⟨baObj.scalarData, baAllocBytes newCap - 24, _, hlenData,
                      by rw [hszTo]; have := baAllocBytes_ge newCap; omega, hfitRem, hm1',
                      fun m2 hm2 => ?_⟩
                    change LeanQbe.T.wp _ _ _ _ _
                    have hlenB :
                        BitVec.ofNat 64 baObj.arrSize =
                        BitVec.ofNat 64 baObj.scalarData.length := by
                      rw [hcanon.2.2.2.2.2.2.1]
                    have hm2Bytes : (cell64 r baHeaderWord ⋆
                        cell64 (r + 8#64) (BitVec.ofNat 64 baObj.scalarData.length) ⋆
                        cell64 (r + 16#64) (BitVec.ofNat 64 newCap) ⋆
                        bytes (r + 24#64) baObj.scalarData ⋆
                        region (r + 24#64 + BitVec.ofNat 64 baObj.scalarData.length)
                          (baAllocBytes newCap - 24 - baObj.scalarData.length) ⋆
                        (rtC0Inv rt st1 ⋆
                          cell64 baObj.addr baObj.header ⋆
                          cell64 (baObj.addr + 8#64) (BitVec.ofNat 64 baObj.scalarData.length) ⋆
                          cell64 (baObj.addr + 16#64) (BitVec.ofNat 64 baObj.cap) ⋆
                          bytes (baObj.addr + 24#64) baObj.scalarData ⋆
                          region (baObj.addr + BitVec.ofNat 64 (24 + baObj.scalarData.length))
                            (baAllocBytes baObj.cap - (24 + baObj.scalarData.length)) ⋆
                          R)) m2 := by
                      have hlenTo : (BitVec.ofNat 64 baObj.scalarData.length).toNat =
                          baObj.scalarData.length := by
                        have hlenLt64 : baObj.scalarData.length < 2 ^ 64 := by
                          rw [← hcanon.2.2.2.2.2.2.1]; exact hsz64
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt64]
                      rw [hlenB, hlenTo, show (24 : BitVec 64) = 24#64 from rfl] at hm2
                      let regR := region (r + 24#64 + BitVec.ofNat 64 baObj.scalarData.length)
                        (baAllocBytes newCap - 24 - baObj.scalarData.length)
                      let regA := region
                        (baObj.addr + BitVec.ofNat 64 (24 + baObj.scalarData.length))
                        (baAllocBytes baObj.cap - (24 + baObj.scalarData.length))
                      have hm2A : (bytes (baObj.addr + 24#64) baObj.scalarData ⋆
                          bytes (r + 24#64) baObj.scalarData ⋆ regR ⋆
                          (rtC0Inv rt st1 ⋆ cell64 r baHeaderWord ⋆
                            cell64 (r + 8#64) (BitVec.ofNat 64 baObj.scalarData.length) ⋆
                            cell64 (r + 16#64) (BitVec.ofNat 64 newCap) ⋆
                            cell64 baObj.addr baObj.header ⋆
                            cell64 (baObj.addr + 8#64) (BitVec.ofNat 64 baObj.scalarData.length) ⋆
                            cell64 (baObj.addr + 16#64) (BitVec.ofNat 64 baObj.cap) ⋆
                            regA ⋆ R)) m2 := hm2
                      change (cell64 r baHeaderWord ⋆
                        cell64 (r + 8#64) (BitVec.ofNat 64 baObj.scalarData.length) ⋆
                        cell64 (r + 16#64) (BitVec.ofNat 64 newCap) ⋆
                        bytes (r + 24#64) baObj.scalarData ⋆ regR ⋆
                        (rtC0Inv rt st1 ⋆ cell64 baObj.addr baObj.header ⋆
                          cell64 (baObj.addr + 8#64) (BitVec.ofNat 64 baObj.scalarData.length) ⋆
                          cell64 (baObj.addr + 16#64) (BitVec.ofNat 64 baObj.cap) ⋆
                          bytes (baObj.addr + 24#64) baObj.scalarData ⋆ regA ⋆ R)) m2
                      exact sep_cast hm2A (by ac_rfl)
                    have hmOld : (lcnfObjMem baObj ⋆ (rtC0Inv rt st1 ⋆
                        (lcnfObjMem (mkBaObj r 1#32 newCap baObj.scalarData) ⋆ R))) m2 := by
                      rw [lcnfObjMem_sarray_eq hcanon.2.2.2.2.2.1, hcanon.2.2.2.2.2.2.1]
                      have htb : baObj.totalBytes = baAllocBytes baObj.cap := by
                        unfold LcnfObj.totalBytes
                        simp [hcanon.2.2.2.2.2.1, hcanon.2.2.2.2.1, sarrayTag, arrayTag,
                          baAllocBytes]
                      rw [htb]
                      exact sep_cast (mkBaObj_mem_of_parts hm2Bytes) (by ac_rfl)
                    refine cowTail_wp hlcnf_free_obj hwf hmOld fun st3 m3 hpr3 hrem3 hm3 => ?_
                    exact hpost r st3 m3 hr0 hr8 (hpr1.trans hpr3) (by omega)
                      (fun h1 h2 => (slow_not_fast hslowRc h1 h2).elim) hcapProps.2.2 hcapMax
                      (sep_cast hm3 (by ac_rfl)))

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers
