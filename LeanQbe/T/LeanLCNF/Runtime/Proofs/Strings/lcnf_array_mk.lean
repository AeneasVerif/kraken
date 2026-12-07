/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Strings
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.lcnf_array_mk
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_alloc_array
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_inc_obj
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_dec_obj
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.L4cHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Strings
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Cow
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# WP Soundness Proof for `lcnf_array_mk` (`Runtime.Proofs.Strings.lcnf_array_mk`)

Proves the `Γ`-parametric contract `lcnf_array_mk_wp` against `lcnfArrayMkSpec` over any
environment `Γ` supplying `r2_alloc_array`, `r2_inc_obj`, and `r2_dec_obj`.

Zero `public section`, zero `public meta import`, zero legacy `LcnfC0*Proof/Spec` imports,
zero hub imports, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-- `Γ`-parametric WP soundness proof for `lcnf_array_mk` against `lcnfArrayMkSpec`. -/
public theorem lcnf_array_mk_wp (Γ : Env)
    (hr2_alloc_array : Γ.Has "r2_alloc_array" r2AllocArraySpec)
    (hr2_inc_obj : Γ.Has "r2_inc_obj" r2IncObjSpec)
    (hr2_dec_obj : Γ.Has "r2_dec_obj" r2DecObjSpec) :
    ∀ xs m Q X, lcnfArrayMkSpec xs m Q X → Func.wp Γ lcnf_array_mk_body xs m Q X := by
  intro ⟨rt, list, ⟨⟩⟩ m Q X ⟨st, elems, objs, R, hlist, hwf, helemv, hm0, hspec⟩
  unfold lcnf_array_mk_body Func.wp
  change LeanQbe.T.wp _ _ _ _ _
  refine wp_loop_group
    (Inv := fun remLen xs1 m1 =>
      ∃ n cur remElems, xs1 = (n, cur, ()) ∧
        n = BitVec.ofNat 64 (elems.length - remElems.length) ∧
        remElems.length ≤ elems.length ∧
        elems.length - remElems.length ≤ arrMaxCap ∧
        remElems.length = remLen ∧
        IsListInHeap objs cur remElems ∧
        m1 = m)
    ?_ ?_
  · intro J remLen xs1 m1 hJ hInv
    rcases hInv with ⟨n, cur, remElems, rfl, rfl, hleLen, hkCap, hrem, hcur, hmEq1⟩
    rw [hmEq1]
    sym =>
      fsteps
      · tactic =>
          have heven : cur &&& 1#64 = 0#64 := by bv_omega
          have hcap : (33554428#64).toNat ≤
              (BitVec.ofNat 64 (elems.length - remElems.length)).toNat := by bv_omega
          obtain ⟨hd, tl, nxt, node, hremEq, _, _, _, _, _⟩ :=
            (isListInHeap_and1 hcur).1 heven
          have hkVal : (BitVec.ofNat 64 (elems.length - remElems.length)).toNat =
              elems.length - remElems.length :=
            bv64_toNat_ofNat_lt (by simp only [arrMaxCap] at hkCap; omega)
          have hlenGt : arrMaxCap < elems.length := by
            have h1 : 33554428 ≤ (BitVec.ofNat 64 (elems.length - remElems.length)).toNat := hcap
            rw [hkVal] at h1
            have hpos : 0 < remElems.length := by rw [hremEq]; simp
            simp only [arrMaxCap]; omega
          rw [ite_eq_left hlenGt] at hspec
          exact hspec
      · tactic => {
      have heven : cur &&& 1#64 = 0#64 := by bv_omega
      have hnotCap : ¬ ((33554428#64).toNat ≤
          (BitVec.ofNat 64 (elems.length - remElems.length)).toNat) := by bv_omega
      obtain ⟨hd, tl, nxt, node, hremEq, hmem, haddr, hcan, hf, hnext⟩ :=
        (isListInHeap_and1 hcur).1 heven
      have hkVal : (BitVec.ofNat 64 (elems.length - remElems.length)).toNat =
          elems.length - remElems.length :=
        bv64_toNat_ofNat_lt (by simp only [arrMaxCap] at hkCap; omega)
      have hkLt : elems.length - remElems.length < arrMaxCap := by
        have hnot : ¬ (33554428 ≤ (BitVec.ofNat 64 (elems.length - remElems.length)).toNat) :=
          hnotCap
        rw [hkVal] at hnot
        simp only [arrMaxCap]; omega
      obtain ⟨iNode, hiNode, heqNode, hfocusNode⟩ := lcnfHeap_focus_obj hmem
      obtain ⟨hd0, tl0, hf0, hmemNode⟩ := lcnfObjMem_listCons_eq hcan
      rw [hf] at hf0
      simp only [List.cons.injEq, and_true] at hf0
      obtain ⟨rfl, rfl⟩ := hf0
      have hmemLoad : (cell64 node.addr node.header ⋆ cell64 (node.addr + 8#64) hd ⋆
          cell64 (node.addr + 16#64) nxt ⋆
          (lcnfHeap (objs.take iNode) ⋆ lcnfHeap (objs.drop (iNode + 1)) ⋆
            rtC0Inv rt st ⋆ R)) m := by
        have hm0' : (lcnfObjMem node ⋆ (lcnfHeap (objs.take iNode) ⋆
            lcnfHeap (objs.drop (iNode + 1)) ⋆ rtC0Inv rt st ⋆ R)) m := by
          rw [hfocusNode] at hm0
          framecalc [-FC.cell64_eq_bytes, -FC.region_open]
        rw [hmemNode] at hm0'
        framecalc [-FC.cell64_eq_bytes, -FC.region_open]
      rw [haddr] at hmemLoad
      have hld16 := r2b_c0_load_cell64_raw16 hmemLoad
      refine FC.C0Stepper.wp_load_of _ _ _ i64 _ _ _ nxt ?_ ?_
      · simpa only [Arg.val_var, lift2,
          show (16 : BitVec 64) = 16#64 from rfl] using hld16
      · sym =>
          fsteps
          tactic =>
            apply hJ tl.length (BitVec.ofNat 64 (elems.length - remElems.length) + 1#64, nxt, ()) m
            · rw [← hrem, hremEq]; simp
            · have htlLe : tl.length ≤ elems.length := by
                rw [hremEq] at hleLen; simp at hleLen; omega
              have hsub : elems.length - tl.length = (elems.length - remElems.length) + 1 := by
                rw [hremEq] at hleLen ⊢; simp at hleLen ⊢; omega
              refine ⟨_, nxt, tl, rfl, ?_, htlLe, by simp only [arrMaxCap] at hkLt ⊢; omega,
                rfl, hnext, rfl⟩
              rw [hsub]
              have hkLt1 : elems.length - remElems.length + 1 < 2 ^ 64 := by
                simp only [arrMaxCap] at hkLt; omega
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hkLt1] }
      · tactic => {
      have hodd : ¬ (cur &&& 1#64 = 0#64) := by bv_omega
      obtain ⟨rfl, hnil⟩ := (isListInHeap_and1 hcur).2 hodd
      rw [hnil] at hleLen hkCap ⊢
      simp only [List.length_nil, Nat.sub_zero] at hkCap
      have hnotGt : ¬ arrMaxCap < elems.length := by omega
      rw [ite_eq_right hnotGt] at hspec
      rcases hspec with ⟨hclosedSpec, hfreeSpec, hpostSpec⟩
      apply wp_call_of_spec
      apply hr2_alloc_array
      dsimp only [r2AllocArraySpec, vals, Arg.val_var]
      simp only [List.length_nil, Nat.sub_zero]
      have hcapCheck : (BitVec.ofNat 64 elems.length).toNat ≤
            (BitVec.ofNat 64 elems.length).toNat ∧
          (BitVec.ofNat 64 elems.length).toNat ≤ arrMaxCap := by
        rw [bv64_toNat_ofNat_lt (by simp only [arrMaxCap] at hkCap; omega)]
        exact ⟨Nat.le_refl _, hkCap⟩
      rw [ite_eq_left hcapCheck]
      rw [bv64_toNat_ofNat_lt (by simp only [arrMaxCap] at hkCap; omega)]
      refine ⟨st, lcnfHeap objs ⋆ R, hfreeSpec,
        (by framecalc [-FC.cell64_eq_bytes, -FC.region_open]),
        fun arr st1 m1 ha0 ha8 hpr1 hrem1 _ hm1 => by {
      sym =>
        fsteps
        tactic => {
      refine wp_loop_group
        (Inv := fun remLen2 xs2 m2 =>
          ∃ cur2 i2 filled remElems2 st2 objs2,
            xs2 = (cur2, i2, ()) ∧
            elems = filled ++ remElems2 ∧
            i2 = BitVec.ofNat 64 filled.length ∧
            remElems2.length = remLen2 ∧
            st2.PreservesMeta st1 ∧ st2.rem ≤ st1.rem ∧
            objs2 = incElemsList filled objs ∧
            IsListInHeap objs2 cur2 remElems2 ∧
            (∀ o ∈ objs2, o.Wf) ∧
            (∀ v ∈ elems, v = 0#64 ∨ v &&& 1#64 ≠ 0#64 ∨ ∃ o ∈ objs2, o.addr = v) ∧
            (rtC0Inv rt st2 ⋆ cell64 arr arrHeaderWord ⋆
              cell64 (arr + 8#64) (BitVec.ofNat 64 elems.length) ⋆
              cell64 (arr + 16#64) (BitVec.ofNat 64 elems.length) ⋆
              array64 (arr + 24#64) filled ⋆
              region ((arr + 24#64) + BitVec.ofNat 64 (8 * filled.length))
                (8 * (elems.length - filled.length)) ⋆
              lcnfHeap objs2 ⋆ R) m2)
        ?_ ?_
      · intro J2 remLen2 xs2 m2 hJ2 hInv2
        rcases hInv2 with ⟨cur2, i2, filled, remElems2, st2, objs2,
          rfl, hsplit, rfl, hrem2, hpr2, hremLe2, rfl, hlist2, hwf2, hev2, hm2⟩
        sym =>
          fsteps
          · tactic => {
          have heven2 : cur2 &&& 1#64 = 0#64 := by bv_omega
          obtain ⟨hd, tl, nxt, node2, hremEq2, hmem2, haddr2, hcan2, hf2, hnext2⟩ :=
            (isListInHeap_and1 hlist2).1 heven2
          obtain ⟨iN2, hiN2, heqN2, hfocusN2⟩ := lcnfHeap_focus_obj hmem2
          obtain ⟨hd0, tl0, hf0, hmemN2⟩ := lcnfObjMem_listCons_eq hcan2
          rw [hf2] at hf0
          simp only [List.cons.injEq, and_true] at hf0
          obtain ⟨rfl, rfl⟩ := hf0
          have hmLoadHd : (cell64 node2.addr node2.header ⋆ cell64 (node2.addr + 8#64) hd ⋆
              cell64 (node2.addr + 16#64) nxt ⋆
              (lcnfHeap ((incElemsList filled objs).take iN2) ⋆
                lcnfHeap ((incElemsList filled objs).drop (iN2 + 1)) ⋆
                rtC0Inv rt st2 ⋆ cell64 arr arrHeaderWord ⋆
                cell64 (arr + 8#64) (BitVec.ofNat 64 elems.length) ⋆
                cell64 (arr + 16#64) (BitVec.ofNat 64 elems.length) ⋆
                array64 (arr + 24#64) filled ⋆
                region ((arr + 24#64) + BitVec.ofNat 64 (8 * filled.length))
                  (8 * (elems.length - filled.length)) ⋆ R)) m2 := by
            have hm2' : (lcnfObjMem node2 ⋆ (lcnfHeap ((incElemsList filled objs).take iN2) ⋆
                lcnfHeap ((incElemsList filled objs).drop (iN2 + 1)) ⋆ rtC0Inv rt st2 ⋆
                cell64 arr arrHeaderWord ⋆ cell64 (arr + 8#64) (BitVec.ofNat 64 elems.length) ⋆
                cell64 (arr + 16#64) (BitVec.ofNat 64 elems.length) ⋆
                array64 (arr + 24#64) filled ⋆
                region ((arr + 24#64) + BitVec.ofNat 64 (8 * filled.length))
                  (8 * (elems.length - filled.length)) ⋆ R)) m2 := by
              rw [hfocusN2] at hm2
              framecalc [-FC.cell64_eq_bytes, -FC.region_open]
            rw [hmemN2] at hm2'
            framecalc [-FC.cell64_eq_bytes, -FC.region_open]
          rw [haddr2] at hmLoadHd
          have hld8 := r2b_c0_load_cell64_raw8 hmLoadHd
          refine FC.C0Stepper.wp_load_of _ _ _ i64 _ _ _ hd ?_ ?_
          · simpa only [Arg.val_var, lift2,
              show (8 : BitVec 64) = 8#64 from rfl] using hld8
          · sym =>
              fsteps
              tactic => {
          have hhdMem : hd ∈ elems := by rw [hsplit, hremEq2]; simp
          have hmIncPre : (lcnfHeap (incElemsList filled objs) ⋆
              (rtC0Inv rt st2 ⋆ cell64 arr arrHeaderWord ⋆
                cell64 (arr + 8#64) (BitVec.ofNat 64 elems.length) ⋆
                cell64 (arr + 16#64) (BitVec.ofNat 64 elems.length) ⋆
                array64 (arr + 24#64) filled ⋆
                region ((arr + 24#64) + BitVec.ofNat 64 (8 * filled.length))
                  (8 * (elems.length - filled.length)) ⋆ R)) m2 := by
            framecalc [-FC.cell64_eq_bytes, -FC.region_open]
          refine l4c_wp_call_r2_inc_obj hr2_inc_obj hd hwf2 (hev2 hd hhdMem) hmIncPre
            fun m3 hm3 => by {
          have hltLen : filled.length < elems.length := by
            have : elems.length = filled.length + remElems2.length := by rw [hsplit]; simp
            rw [hremEq2] at this; simp at this; omega
          have hleCap : 8 * (elems.length - filled.length) ≤ 2 ^ 64 := by
            simp only [arrMaxCap] at hkCap; omega
          have hmArr3 : (array64 (arr + 24#64) filled ⋆
              region ((arr + 24#64) + BitVec.ofNat 64 (8 * filled.length))
                (8 * (elems.length - filled.length)) ⋆
              (rtC0Inv rt st2 ⋆ cell64 arr arrHeaderWord ⋆
                cell64 (arr + 8#64) (BitVec.ofNat 64 elems.length) ⋆
                cell64 (arr + 16#64) (BitVec.ofNat 64 elems.length) ⋆
                lcnfHeap (incObjList hd (incElemsList filled objs)) ⋆ R)) m3 := by
            framecalc [-FC.cell64_eq_bytes, -FC.region_open]
          obtain ⟨hstOk, hmStored⟩ := store_array64_snoc_step hd hltLen hleCap hmArr3
          have hptrEq : arr + 24 + 8 * BitVec.ofNat 64 filled.length =
              (arr + 24#64) + BitVec.ofNat 64 (8 * filled.length) := by
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod]
          rw [← hptrEq] at hstOk hmStored
          clear hm2 hmIncPre hmArr3 hm3
          sym =>
            fsteps
            tactic => {
          rw [wp_store]
          simp only [Arg.val_var]
          refine ⟨hstOk, ?_⟩
          sym =>
            fsteps
            tactic => {
          let objs3 := incObjList hd (incElemsList filled objs)
          have hlist3 : IsListInHeap objs3 cur2 (hd :: tl) :=
            hremEq2 ▸ isListInHeap_incObjList hd hlist2
          have ⟨hd', tl', nxt', node3, hremEq3, hmem3, haddr3, hcan3, hf3, hnext3⟩ :=
            (isListInHeap_and1 hlist3).1 heven2
          obtain ⟨_, htlEq⟩ := List.cons.inj hremEq3
          subst htlEq
          obtain ⟨iN3, hiN3, heqN3, hfocusN3⟩ := lcnfHeap_focus_obj hmem3
          obtain ⟨hd0', tl0', hf0', hmemN3⟩ := lcnfObjMem_listCons_eq hcan3
          rw [hf3] at hf0'
          simp only [List.cons.injEq, and_true] at hf0'
          obtain ⟨rfl, rfl⟩ := hf0'
          have hm3' : (lcnfHeap objs3 ⋆
              (rtC0Inv rt st2 ⋆ cell64 arr arrHeaderWord ⋆
                cell64 (arr + 8#64) (BitVec.ofNat 64 elems.length) ⋆
                cell64 (arr + 16#64) (BitVec.ofNat 64 elems.length) ⋆
                array64 (arr + 24#64) (filled ++ [hd]) ⋆
                region ((arr + 24#64) + BitVec.ofNat 64 (8 * (filled ++ [hd]).length))
                  (8 * (elems.length - (filled ++ [hd]).length)) ⋆ R))
              (storeMem m3 i64 (arr + 24 + 8 * BitVec.ofNat 64 filled.length) hd) := by
            framecalc [-FC.cell64_eq_bytes, -FC.region_open]
          rw [hfocusN3, hmemN3] at hm3'
          have hmLoadNxt : (cell64 node3.addr node3.header ⋆ cell64 (node3.addr + 8#64) hd' ⋆
              cell64 (node3.addr + 16#64) nxt' ⋆
              (lcnfHeap (objs3.take iN3) ⋆ lcnfHeap (objs3.drop (iN3 + 1)) ⋆
                rtC0Inv rt st2 ⋆ cell64 arr arrHeaderWord ⋆
                cell64 (arr + 8#64) (BitVec.ofNat 64 elems.length) ⋆
                cell64 (arr + 16#64) (BitVec.ofNat 64 elems.length) ⋆
                array64 (arr + 24#64) (filled ++ [hd]) ⋆
                region ((arr + 24#64) + BitVec.ofNat 64 (8 * (filled ++ [hd]).length))
                  (8 * (elems.length - (filled ++ [hd]).length)) ⋆ R))
              (storeMem m3 i64 (arr + 24 + 8 * BitVec.ofNat 64 filled.length) hd) := by
            framecalc [-FC.cell64_eq_bytes, -FC.region_open]
          rw [haddr3] at hmLoadNxt
          have hld16' := r2b_c0_load_cell64_raw16 hmLoadNxt
          refine FC.C0Stepper.wp_load_of _ _ _ i64 _ _ _ nxt' ?_ ?_
          · simpa only [Arg.val_var, lift2,
              show (16 : BitVec 64) = 16#64 from rfl] using hld16'
          · sym =>
              fsteps
              tactic => {
          apply hJ2 tl.length
            (nxt', BitVec.ofNat 64 filled.length + 1, ())
            (storeMem m3 i64 (arr + 24 + 8 * BitVec.ofNat 64 filled.length) hd)
          · rw [← hrem2, hremEq2]; simp
          · have hsplit' : elems = (filled ++ [hd]) ++ tl := by rw [hsplit, hremEq2]; simp
            have hi' : BitVec.ofNat 64 filled.length + (1 : BitVec 64) =
                BitVec.ofNat 64 (filled ++ [hd]).length := by
              apply BitVec.eq_of_toNat_eq
              simp [BitVec.toNat_add, BitVec.toNat_ofNat]
            have hobjs' : objs3 = incElemsList (filled ++ [hd]) objs := by
              change incObjList hd (incElemsList filled objs) = incElemsList (filled ++ [hd]) objs
              rw [incElemsList_append, incElemsList.eq_2, incElemsList.eq_1]
            refine ⟨nxt', BitVec.ofNat 64 filled.length + 1, filled ++ [hd], tl, st2, objs3,
              rfl, hsplit', hi', rfl, hpr2, hremLe2, hobjs', hnext3,
              incObjList_wf hd hwf2, fun v hv => incObjList_has_addr hd v (hev2 v hv), ?_⟩
            framecalc [-FC.cell64_eq_bytes, -FC.region_open] } } } } } }
          · tactic => {
          have hodd2 : ¬ (cur2 &&& 1#64 = 0#64) := by bv_omega
          obtain ⟨rfl, rfl⟩ := (isListInHeap_and1 hlist2).2 hodd2
          simp only [List.append_nil] at hsplit
          rw [← hsplit] at hwf2 hm2
          have hmArrObj : (rtC0Inv rt st2 ⋆ lcnfHeap (incElemsList elems objs) ⋆
              (lcnfObjMem (mkArrObj arr (1#32) elems.length elems) ⋆ R)) m2 := by
            have hm' : (cell64 arr arrHeaderWord ⋆
                cell64 (arr + 8#64) (BitVec.ofNat 64 elems.length) ⋆
                cell64 (arr + 16#64) (BitVec.ofNat 64 elems.length) ⋆
                array64 (arr + 24#64) elems ⋆
                region ((arr + 24#64) + BitVec.ofNat 64 (8 * elems.length))
                  (8 * (elems.length - elems.length)) ⋆
                (rtC0Inv rt st2 ⋆ lcnfHeap (incElemsList elems objs) ⋆ R)) m2 := by
              framecalc [-FC.cell64_eq_bytes, -FC.region_open]
            have hm'' := mkArrObj_mem_of_filled rfl hm'
            framecalc [-FC.cell64_eq_bytes, -FC.region_open]
          refine l4c_wp_call_r2_dec_obj hr2_dec_obj rt list hwf2
            (fun hn => by
              have hne1 : list ≠ 1#64 := fun h1 => hn (Or.inr (h1 ▸ bv64_one_and1_ne_zero))
              obtain ⟨o, ho, hoa, hcls⟩ := hclosedSpec hne1
              refine ⟨o, ho, hoa, fun hrc1 => ?_⟩
              have ⟨hwc, hlc, hrs⟩ := hcls hrc1
              have hst1wc : st1.workCap = st.workCap :=
                workCap_eq_of_preservesMeta hpr1
              have hst2wc : st2.workCap = st1.workCap :=
                workCap_eq_of_preservesMeta hpr2
              rw [hst2wc, hst1wc]
              exact ⟨hwc, hlc, hrs⟩)
            hmArrObj fun st' objs' m' hpr' hrem' hdec' hm' => by {
          sym =>
            fsteps
            tactic =>
              have hcanon : ArrCanon (mkArrObj arr (1#32) elems.length elems) :=
                mkArrObj_canon ha0 ha8 (by decide) (Nat.le_refl _) hkCap
              exact hpostSpec arr st' objs' m' ha0 ha8
                (RtC0State.PreservesMeta.trans (RtC0State.PreservesMeta.trans hpr1 hpr2) hpr')
                (Nat.le_trans (Nat.le_of_eq hrem') (Nat.le_trans hremLe2 hrem1))
                hcanon hdec' (by framecalc [-FC.cell64_eq_bytes, -FC.region_open]) } }
      · intro J2 hJ2
        sym =>
          fsteps
          tactic =>
            refine hJ2 elems.length (list, 0#64, ()) m1 ⟨list, 0#64, [], elems, st1, objs, rfl, rfl,
              rfl, rfl, RtC0State.PreservesMeta.refl st1, Nat.le_refl _,
              (incElemsList.eq_1 objs).symm, hlist, hwf, helemv, ?_⟩
            rw [List.length_nil, Nat.sub_zero]
            framecalc [-FC.cell64_eq_bytes, -FC.region_open] } }⟩ }
  · intro J hJ
    sym =>
      fsteps
      tactic =>
        exact hJ elems.length (0#64, list, ()) m ⟨0#64, list, elems, rfl, by simp, Nat.le_refl _,
          by simp, rfl, hlist, rfl⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings
