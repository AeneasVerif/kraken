/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Strings
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.lcnf_array_to_list
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_inc_obj
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt.lcnf_alloc
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_dec_obj
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.L4cHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Strings
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Cow
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.C0MemTactics
meta import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.C0MemTactics
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import Kraken.Separation

/-!
# WP Soundness Proof for `lcnf_array_to_list` (`Runtime.Proofs.Strings.lcnf_array_to_list`)

Proves the `Γ`-parametric contract `lcnf_array_to_list_wp` against `lcnfArrayToListSpec` over
any environment `Γ` supplying `r2_inc_obj`, `lcnf_alloc`, and `r2_dec_obj`.

Zero `public section`, zero `public meta import`, zero legacy `LcnfC0*Proof/Spec` imports,
zero hub imports, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-- `Γ`-parametric WP soundness proof for `lcnf_array_to_list` against `lcnfArrayToListSpec`. -/
public theorem lcnf_array_to_list_wp (Γ : Env)
    (hr2_inc_obj : Γ.Has "r2_inc_obj" r2IncObjSpec)
    (hlcnf_alloc : Γ.Has "lcnf_alloc" lcnfAllocRemSpec)
    (hr2_dec_obj : Γ.Has "r2_dec_obj" r2DecObjSpec) :
    ∀ xs m Q X, lcnfArrayToListSpec xs m Q X → Func.wp Γ lcnf_array_to_list_body xs m Q X := by
  intro ⟨rt, arr, ⟨⟩⟩ m Q X
    ⟨st, arrObj, objs, R, harrMem, harrAddr, harrCan, hwf, helemv,
      hclosedSpec, hremArr, hm0, hpostSpec⟩
  unfold lcnf_array_to_list_body Func.wp
  lc_hsteps
  let n := arrObj.fields.length
  have hnCap : n ≤ arrMaxCap := Nat.le_trans harrCan.2.2.2.2.2.2.1 harrCan.2.2.2.2.2.2.2
  have hnLt64 : n < 2 ^ 64 := by simp only [arrMaxCap] at hnCap; omega
  obtain ⟨iArr, hiArr, heqArr, hfocusArr⟩ := lcnfHeap_focus_obj harrMem
  have hmemArrLd : (lcnfObjMem arrObj ⋆
      (lcnfHeap (objs.take iArr) ⋆ lcnfHeap (objs.drop (iArr + 1)) ⋆ rtC0Inv rt st ⋆ R)) m := by
    rw [hfocusArr] at hm0
    framecalc [-FC.cell64_eq_bytes, -FC.region_open]
  rw [lcnfObjMem_array_eq harrCan.2.2.2.2.2.1] at hmemArrLd
  have hmemSz : (cell64 arrObj.addr arrObj.header ⋆
      cell64 (arrObj.addr + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (arrObj.addr + 16#64) (BitVec.ofNat 64 arrObj.cap) ⋆
      (array64 (arrObj.addr + 24#64) arrObj.fields ⋆
        region (arrObj.addr + BitVec.ofNat 64 (24 + 8 * n)) (8 * (arrObj.cap - n)) ⋆
        lcnfHeap (objs.take iArr) ⋆ lcnfHeap (objs.drop (iArr + 1)) ⋆
        rtC0Inv rt st ⋆ R)) m := by
    framecalc [-FC.cell64_eq_bytes, -FC.region_open]
  rw [harrAddr] at hmemSz
  have hldN := r2b_c0_load_cell64_raw8 hmemSz
  apply wp_load_of (v := BitVec.ofNat 64 n) (by simpa [Arg.val_var, lift2] using hldN)
  lc_hsteps
  refine wp_loop_group
    (Inv := fun k xs1 m1 =>
      ∃ res i1 resObjs st1 objs1,
        xs1 = (res, i1, ()) ∧
        k ≤ n ∧
        i1 = BitVec.ofNat 64 k ∧
        st1.PreservesMeta st ∧ st1.rem ≤ st.rem ∧
        st.rem - 24 * (n - k) ≤ st1.rem ∧
        ExclListMem res (arrObj.fields.drop k) resObjs ∧
        objs1 = incElemsList (arrObj.fields.drop k).reverse objs ∧
        (∀ o ∈ objs1, o.Wf) ∧
        (∀ v ∈ arrObj.fields, v = 0#64 ∨ v &&& 1#64 ≠ 0#64 ∨ ∃ o ∈ objs1, o.addr = v) ∧
        (rtC0Inv rt st1 ⋆ lcnfHeap resObjs ⋆ lcnfHeap objs1 ⋆ R) m1)
    ?_ ?_
  · intro J k xs1 m1 hJ hInv
    rcases hInv with ⟨res, i1, resObjs, st1, objs1, rfl, hkLe, rfl, hpr1, hremLe1, hremLo1,
      hresMem, rfl, hwf1, hev1, hm1⟩
    lc_hsteps
    · have hpos : (0#64).toNat < (BitVec.ofNat 64 k).toNat := by assumption
      have hkLt64 : k < 2 ^ 64 := Nat.lt_of_le_of_lt hkLe hnLt64
      have hkVal : (BitVec.ofNat 64 k).toNat = k := bv64_toNat_ofNat_lt hkLt64
      have hkPos : 0 < k := by
        have hlt : 0 < (BitVec.ofNat 64 k).toNat := hpos
        rw [hkVal] at hlt
        exact hlt
      let k' := k - 1
      have hk'Val : BitVec.ofNat 64 k - 1#64 = BitVec.ofNat 64 k' := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, bv64_toNat_ofNat_lt hkLt64,
          show (1#64).toNat = 1 from rfl, bv64_toNat_ofNat_lt (by omega)]
        have hwrap : 2 ^ 64 - 1 + k = 2 ^ 64 + (k - 1) := by omega
        rw [hwrap, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod,
          Nat.mod_eq_of_lt (by omega)]
      obtain ⟨rcA, hmemA, hrcA⟩ := incElemsList_exists_withRc
        (arrObj.fields.drop k).reverse harrMem harrCan.2.2.1
      obtain ⟨iA, hiA, heqA, hfocusA⟩ := lcnfHeap_focus_obj hmemA
      have hmArrA : (lcnfObjMem (arrObj.withRc rcA) ⋆
          (lcnfHeap ((incElemsList (arrObj.fields.drop k).reverse objs).take iA) ⋆
            lcnfHeap ((incElemsList (arrObj.fields.drop k).reverse objs).drop (iA + 1)) ⋆
            rtC0Inv rt st1 ⋆ lcnfHeap resObjs ⋆ R)) m1 := by
        rw [hfocusA] at hm1
        framecalc [-FC.cell64_eq_bytes, -FC.region_open]
      rw [lcnfObjMem_array_eq (o := arrObj.withRc rcA) harrCan.2.2.2.2.2.1] at hmArrA
      simp only [LcnfObj.withRc] at hmArrA
      rw [harrAddr] at hmArrA
      have hmArrFields : (array64 (arr + 24#64) arrObj.fields ⋆
          (cell64 arr (arrObj.withRc rcA).header ⋆
            cell64 (arr + 8#64) (BitVec.ofNat 64 n) ⋆
            cell64 (arr + 16#64) (BitVec.ofNat 64 arrObj.cap) ⋆
            region (arr + BitVec.ofNat 64 (24 + 8 * n)) (8 * (arrObj.cap - n)) ⋆
            lcnfHeap ((incElemsList (arrObj.fields.drop k).reverse objs).take iA) ⋆
            lcnfHeap ((incElemsList (arrObj.fields.drop k).reverse objs).drop (iA + 1)) ⋆
            rtC0Inv rt st1 ⋆ lcnfHeap resObjs ⋆ R)) m1 := by
        framecalc [-FC.cell64_eq_bytes, -FC.region_open]
      have hk'Lt : (BitVec.ofNat 64 k - 1#64).toNat < arrObj.fields.length := by
        rw [hk'Val, bv64_toNat_ofNat_lt (by omega)]
        change k - 1 < n; omega
      have hldElem := r2_load_array64_add24_mul8 hmArrFields hk'Lt
      have hk'Idx : (BitVec.ofNat 64 k - 1#64).toNat = k' := by
        rw [hk'Val, bv64_toNat_ofNat_lt (by omega)]
      have hk'In : k' < arrObj.fields.length := by change k - 1 < n; omega
      let v := arrObj.fields[k']
      have hvEq : arrObj.fields[(BitVec.ofNat 64 k - 1#64).toNat]'hk'Lt = v := by
        simp only [hk'Idx]; rfl
      rw [hvEq] at hldElem
      have hptrElem : arr + 24 + 8 * (BitVec.ofNat 64 k - 1) =
          arr + 24#64 + 8#64 * (BitVec.ofNat 64 k - 1#64) := by rfl
      apply wp_load_of (v := v) (by simpa [Arg.val_var, lift2, hptrElem] using hldElem)
      lc_hsteps
      clear hmArrA hmArrFields
      have hvMem : v ∈ arrObj.fields := List.getElem_mem hk'In
      have hmIncPre : (lcnfHeap (incElemsList (arrObj.fields.drop k).reverse objs) ⋆
          (rtC0Inv rt st1 ⋆ lcnfHeap resObjs ⋆ R)) m1 := by
        framecalc [-FC.cell64_eq_bytes, -FC.region_open]
      refine l4c_wp_call_r2_inc_obj hr2_inc_obj v hwf1 (hev1 v hvMem) hmIncPre fun m2 hm2 => ?_
      lc_hsteps
      let objs2 := incObjList v (incElemsList (arrObj.fields.drop k).reverse objs)
      apply wp_call_of_spec
      apply hlcnf_alloc
      dsimp only [lcnfAllocRemSpec, vals, Arg.val_var, Arg.val_imm]
      have hsz24 : (24 : BitVec 64).toNat ≤ 268435448 := by decide
      have halign24 : rtMinObjBytes ≤ align8 (24 : BitVec 64).toNat ∧
          align8 (24 : BitVec 64).toNat < rtMaxObjBytes := by
        decide
      have hrem24 : 24 ≤ st1.rem := by
        have hstep : 24 * (n - k) + 24 ≤ 24 * n := by
          have : n - k + 1 ≤ n := by omega
          omega
        omega
      have halEq24 : align8 (24 : BitVec 64).toNat = 24 := by decide
      rw [halEq24]
      refine ⟨st1, lcnfHeap resObjs ⋆ lcnfHeap objs2 ⋆ R, hsz24, halign24.1, halign24.2,
        Or.inr hrem24, (by framecalc [-FC.cell64_eq_bytes, -FC.region_open]),
        fun node st2 m3 hnode0 hnode8 hpr2 hremLe2 hremLo2 hm3 => ?_⟩
      have hmPop0 : (region node 24 ⋆
          (rtC0Inv rt st2 ⋆ lcnfHeap resObjs ⋆ lcnfHeap objs2 ⋆ R)) m3 := by
        framecalc [-FC.cell64_eq_bytes, -FC.region_open]
      obtain ⟨w0, hmC0⟩ := region_pop_cell64 (by decide) (by decide) hmPop0
      have hmPop1 : (region (node + 8#64) 16 ⋆ (cell64 node w0 ⋆ rtC0Inv rt st2 ⋆
          lcnfHeap resObjs ⋆ lcnfHeap objs2 ⋆ R)) m3 := by
        framecalc [-FC.cell64_eq_bytes, -FC.region_open]
      obtain ⟨w1, hmC1⟩ := region_pop_cell64 (by decide) (by decide) hmPop1
      have hmPop2 : (region ((node + 8#64) + 8#64) 8 ⋆ (cell64 node w0 ⋆ cell64 (node + 8#64) w1 ⋆
          rtC0Inv rt st2 ⋆ lcnfHeap resObjs ⋆ lcnfHeap objs2 ⋆ R)) m3 := by
        framecalc [-FC.cell64_eq_bytes, -FC.region_open]
      obtain ⟨w2, hmC2⟩ := region_pop_cell64 (by decide) (by decide) hmPop2
      rw [bv64_add16_assoc, show 8 - 8 = 0 from rfl, region_zero, Std.ExtHashMap.sep_emp] at hmC2
      have hmPre0 : (cell64 node w0 ⋆ (cell64 (node + 8#64) w1 ⋆ cell64 (node + 16#64) w2 ⋆
          rtC0Inv rt st2 ⋆ lcnfHeap resObjs ⋆ lcnfHeap objs2 ⋆ R)) m3 := by
        framecalc [-FC.cell64_eq_bytes, -FC.region_open]
      obtain ⟨hstOk0, hm4⟩ := store_cell64 (72620647070564353 : BitVec 64) hmPre0
      rw [wp_store]
      simp only [Arg.val_var, Arg.val_imm] at hstOk0 hm4 ⊢
      refine ⟨hstOk0, ?_⟩
      lc_hsteps
      have hmPre1 : (cell64 (node + 8#64) w1 ⋆ (cell64 node (72620647070564353 : BitVec 64) ⋆
          cell64 (node + 16#64) w2 ⋆ rtC0Inv rt st2 ⋆ lcnfHeap resObjs ⋆ lcnfHeap objs2 ⋆ R))
          (storeMem m3 i64 node 72620647070564353) := by
        framecalc [-FC.cell64_eq_bytes, -FC.region_open]
      obtain ⟨hstOk1, hm5⟩ := store_cell64 v hmPre1
      rw [wp_store]
      simp only [Arg.val_var] at hstOk1 hm5 ⊢
      refine ⟨hstOk1, ?_⟩
      lc_hsteps
      have hmPre2 : (cell64 (node + 16#64) w2 ⋆ (cell64 node (72620647070564353 : BitVec 64) ⋆
          cell64 (node + 8#64) v ⋆ rtC0Inv rt st2 ⋆ lcnfHeap resObjs ⋆ lcnfHeap objs2 ⋆ R))
          (storeMem (storeMem m3 i64 node 72620647070564353) i64 (node + 8) v) := by
        framecalc [-FC.cell64_eq_bytes, -FC.region_open]
      obtain ⟨hstOk2, hm6⟩ := store_cell64 res hmPre2
      rw [wp_store]
      simp only [Arg.val_var] at hstOk2 hm6 ⊢
      refine ⟨hstOk2, ?_⟩
      lc_hsteps
      have hmNodeCells : (cell64 node listConsHeaderWord ⋆ cell64 (node + 8#64) v ⋆
          cell64 (node + 16#64) res ⋆
          (rtC0Inv rt st2 ⋆ lcnfHeap resObjs ⋆ lcnfHeap objs2 ⋆ R))
          (storeMem (storeMem (storeMem m3 i64 node 72620647070564353) i64 (node + 8) v)
            i64 (node + 16) res) := by
        rw [← r2b_listConsHeaderWord_eq]
        framecalc [-FC.cell64_eq_bytes, -FC.region_open]
      have hmCons := mkListConsObj_mem hnode0 hnode8 hmNodeCells
      apply hJ k' (node, BitVec.ofNat 64 k - 1#64, ())
        (storeMem (storeMem (storeMem m3 i64 node 72620647070564353) i64 (node + 8) v)
          i64 (node + 16) res)
        (by change k - 1 < k; omega)
      have hdropEq : arrObj.fields.drop k' = v :: arrObj.fields.drop k :=
        list_drop_pred_cons arrObj.fields hkPos hkLe
      have hremStep : st.rem - 24 * (n - k') ≤ st2.rem := by
        have h24 : 24 * (n - k') = 24 * (n - k) + 24 := by change 24 * (n - (k - 1)) = _; omega
        omega
      have hobjsEq : objs2 = incElemsList (arrObj.fields.drop k').reverse objs := by
        rw [hdropEq, List.reverse_cons, incElemsList_append, incElemsList.eq_2, incElemsList.eq_1]
      refine ⟨node, BitVec.ofNat 64 k - 1#64, mkListConsObj node (1#32) v res :: resObjs,
        st2, objs2, rfl, by change k - 1 ≤ n; omega, hk'Val,
        RtC0State.PreservesMeta.trans hpr1 hpr2, Nat.le_trans hremLe2 hremLe1, hremStep,
        hdropEq ▸ ExclListMem.cons rfl hnode0 hnode8 hresMem,
        hobjsEq, incObjList_wf v hwf1, fun w hw => incObjList_has_addr v w (hev1 w hw), ?_⟩
      simp only [lcnfHeap]
      framecalc [-FC.cell64_eq_bytes, -FC.region_open]
    · have hnotPos : ¬ ((0#64).toNat < (BitVec.ofNat 64 k).toNat) := by assumption
      have hkVal : (BitVec.ofNat 64 k).toNat = k := bv64_toNat_ofNat_lt (by omega)
      have hk0 : k = 0 := by
        have hnot : ¬ (0 < (BitVec.ofNat 64 k).toNat) := hnotPos
        rw [hkVal] at hnot
        omega
      subst hk0
      simp only [List.drop_zero] at hresMem hwf1
      have hmDecPre : (rtC0Inv rt st1 ⋆ lcnfHeap (incElemsList arrObj.fields.reverse objs) ⋆
          (lcnfHeap resObjs ⋆ R)) m1 := by
        simp only [List.drop_zero] at hm1
        framecalc [-FC.cell64_eq_bytes, -FC.region_open]
      refine l4c_wp_call_r2_dec_obj hr2_dec_obj rt arr hwf1
        (fun _ => by
          obtain ⟨o, ho, hoa, hcls⟩ := hclosedSpec
          refine ⟨o, ho, hoa, fun hrc1 => ?_⟩
          have ⟨hwc, hlc, hrs⟩ := hcls hrc1
          have hst1wc : st1.workCap = st.workCap :=
            workCap_eq_of_preservesMeta hpr1
          rw [hst1wc]
          exact ⟨hwc, hlc, hrs⟩)
        hmDecPre fun st' objs' m' hpr' hrem' hdec' hm' => ?_
      lc_hsteps
      exact hpostSpec res st' resObjs objs' m' (RtC0State.PreservesMeta.trans hpr1 hpr')
        (Nat.le_trans (Nat.le_of_eq hrem') hremLe1) hresMem hdec'
        (by framecalc [-FC.cell64_eq_bytes, -FC.region_open])
  · intro J hJ
    lc_hsteps
    refine hJ n (1#64, BitVec.ofNat 64 n, ()) m ⟨1#64, BitVec.ofNat 64 n, [], st, objs, rfl,
      Nat.le_refl _, rfl, RtC0State.PreservesMeta.refl st, Nat.le_refl _, by simp, ?_, ?_,
      hwf, helemv, ?_⟩
    · rw [List.drop_length]; exact ExclListMem.nil
    · rw [List.drop_length, List.reverse_nil, incElemsList.eq_1]
    · simp only [lcnfHeap, Std.ExtHashMap.sep_emp]
      exact hm0

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings
