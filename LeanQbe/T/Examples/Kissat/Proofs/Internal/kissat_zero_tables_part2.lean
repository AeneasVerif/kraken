/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_zero_tables_part2
public import LeanQbe.T.Examples.Kissat.Src.Internal
import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness Proof for `kissat_zero_tables_part2` (`Proofs.Internal.kissat_zero_tables_part2`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Internal

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Src.Internal
open scoped LeanQbe.T.FC ProofUtil

private structure Zt2L (mx : Nat) where
  v : BitVec 64
  (mrk ph ptgt pbst wbst : List (BitVec 8))
  (fl lvl rsns hpa pos qp qn qs ftrl fdec : List (BitVec 32))
  (sc sig : List (BitVec 64))
  hv : v.toNat ≤ mx
  hlen : mrk.length = mx ∧ ph.length = mx ∧ ptgt.length = mx ∧ pbst.length = mx ∧
    wbst.length = mx ∧ fl.length = mx ∧ lvl.length = mx ∧ rsns.length = mx ∧
    hpa.length = mx ∧ pos.length = mx ∧ qp.length = mx ∧ qn.length = mx ∧
    qs.length = mx ∧ ftrl.length = mx + 1 ∧ fdec.length = mx + 1 ∧
    sc.length = mx ∧ sig.length = mx
  hall : ∀ j < v.toNat,
    mrk[j]? = some 0#8 ∧ ph[j]? = some 0#8 ∧ ptgt[j]? = some 0#8 ∧ pbst[j]? = some 0#8 ∧
    wbst[j]? = some 1#8 ∧ fl[j]? = some 0#32 ∧ lvl[j]? = some 0#32 ∧
    rsns[j]? = some 0xFFFFFFFF#32 ∧ hpa[j]? = some 0#32 ∧ pos[j]? = some 0xFFFFFFFF#32 ∧
    qp[j]? = some 0xFFFFFFFF#32 ∧ qn[j]? = some 0xFFFFFFFF#32 ∧ qs[j]? = some 0#32 ∧
    ftrl[j]? = some 0#32 ∧ fdec[j]? = some 0xFFFFFFFF#32 ∧ sc[j]? = some 0#64 ∧
    sig[j]? = some 0#64

private def zt2C1 (h : FullHdr) (mrk ph ptgt pbst wbst : List (BitVec 8))
    (lvl : List (BitVec 32)) : Mem 64 → Prop :=
  array (t := i8) h.mark mrk ⋆ array (t := i8) h.phases ph ⋆
    array (t := i8) h.phases_target ptgt ⋆ array (t := i8) h.phases_best pbst ⋆
    array (t := i8) h.walk_best wbst ⋆ array (t := i32) h.level lvl

private def zt2C2 (h : FullHdr) (rsns ftrl fdec : List (BitVec 32))
    (sc sig : List (BitVec 64)) : Mem 64 → Prop :=
  array (t := i32) h.reason rsns ⋆ array (t := i32) h.frame_trail ftrl ⋆
    array (t := i32) h.frame_dec fdec ⋆ array64 h.score sc ⋆ array64 h.sim_sig sig

private def zt2C3 (h : FullHdr) (fl hpa pos qp qn qs : List (BitVec 32)) : Mem 64 → Prop :=
  array (t := i32) h.flags fl ⋆ array (t := i32) h.heap hpa ⋆
    array (t := i32) h.pos pos ⋆ array (t := i32) h.q_prev qp ⋆
    array (t := i32) h.q_next qn ⋆ array (t := i32) h.q_stamp qs

private def zt2Mem (h : FullHdr) (R0 : Mem 64 → Prop) {mx : Nat} (st : Zt2L mx) :
    Mem 64 → Prop :=
  zt2C1 h st.mrk st.ph st.ptgt st.pbst st.wbst st.lvl ⋆
    zt2C2 h st.rsns st.ftrl st.fdec st.sc st.sig ⋆
    zt2C3 h st.fl st.hpa st.pos st.qp st.qn st.qs ⋆ R0

private theorem zt2_pack (h : FullHdr) (R0 : Mem 64 → Prop)
    (mrk ph ptgt pbst wbst : List (BitVec 8))
    (fl lvl rsns hpa pos qp qn qs ftrl fdec : List (BitVec 32)) (sc sig : List (BitVec 64))
    (m : Mem 64)
    (hm : (array (t := i8) h.mark mrk ⋆ array (t := i8) h.phases ph ⋆
      array (t := i8) h.phases_target ptgt ⋆ array (t := i8) h.phases_best pbst ⋆
      array (t := i8) h.walk_best wbst ⋆ array (t := i32) h.flags fl ⋆
      array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
      array (t := i32) h.heap hpa ⋆ array (t := i32) h.pos pos ⋆
      array (t := i32) h.q_prev qp ⋆ array (t := i32) h.q_next qn ⋆
      array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.frame_trail ftrl ⋆
      array (t := i32) h.frame_dec fdec ⋆ array64 h.score sc ⋆ array64 h.sim_sig sig ⋆ R0) m) :
    (zt2C1 h mrk ph ptgt pbst wbst lvl ⋆ zt2C2 h rsns ftrl fdec sc sig ⋆
      zt2C3 h fl hpa pos qp qn qs ⋆ R0) m := by
  dsimp only [zt2C1, zt2C2, zt2C3]; exact sep_ac hm

private theorem zt2_unpack (hp : BitVec 64) (h : FullHdr) (R : Mem 64 → Prop)
    (mrk ph ptgt pbst wbst : List (BitVec 8))
    (fl lvl rsns hpa pos qp qn qs ftrl fdec : List (BitVec 32)) (sc sig : List (BitVec 64))
    (m : Mem 64)
    (hm : (zt2C1 h mrk ph ptgt pbst wbst lvl ⋆ zt2C2 h rsns ftrl fdec sc sig ⋆
      zt2C3 h fl hpa pos qp qn qs ⋆ (Eq (h.At hp) ⋆ R)) m) :
    (Eq (h.At hp) ⋆ array (t := i8) h.mark mrk ⋆ array (t := i8) h.phases ph ⋆
      array (t := i8) h.phases_target ptgt ⋆ array (t := i8) h.phases_best pbst ⋆
      array (t := i8) h.walk_best wbst ⋆ array (t := i32) h.flags fl ⋆
      array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
      array (t := i32) h.heap hpa ⋆ array (t := i32) h.pos pos ⋆
      array (t := i32) h.q_prev qp ⋆ array (t := i32) h.q_next qn ⋆
      array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.frame_trail ftrl ⋆
      array (t := i32) h.frame_dec fdec ⋆ array64 h.score sc ⋆ array64 h.sim_sig sig ⋆ R) m := by
  dsimp only [zt2C1, zt2C2, zt2C3] at hm; exact sep_ac hm

private theorem zt2_step_all {mx : Nat} (st : Zt2L mx) (hvlt : st.v.toNat < mx)
    (hv1 : (st.v + 1#64).toNat = st.v.toNat + 1) :
    let v := st.v.toNat
    ∀ j < (st.v + 1#64).toNat,
      (st.mrk.set v 0#8)[j]? = some 0#8 ∧ (st.ph.set v 0#8)[j]? = some 0#8 ∧
      (st.ptgt.set v 0#8)[j]? = some 0#8 ∧ (st.pbst.set v 0#8)[j]? = some 0#8 ∧
      (st.wbst.set v 1#8)[j]? = some 1#8 ∧ (st.fl.set v 0#32)[j]? = some 0#32 ∧
      (st.lvl.set v 0#32)[j]? = some 0#32 ∧ (st.rsns.set v 0xFFFFFFFF#32)[j]? = some 0xFFFFFFFF#32 ∧
      (st.hpa.set v 0#32)[j]? = some 0#32 ∧ (st.pos.set v 0xFFFFFFFF#32)[j]? = some 0xFFFFFFFF#32 ∧
      (st.qp.set v 0xFFFFFFFF#32)[j]? = some 0xFFFFFFFF#32 ∧
      (st.qn.set v 0xFFFFFFFF#32)[j]? = some 0xFFFFFFFF#32 ∧ (st.qs.set v 0#32)[j]? = some 0#32 ∧
      (st.ftrl.set v 0#32)[j]? = some 0#32 ∧
      (st.fdec.set v 0xFFFFFFFF#32)[j]? = some 0xFFFFFFFF#32 ∧
      (st.sc.set v 0#64)[j]? = some 0#64 ∧ (st.sig.set v 0#64)[j]? = some 0#64 := by
  intro v j hj
  rcases st.hlen with ⟨hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12, hm13,
    hm14, hm15, hm16, hm17⟩
  have hvlt1 : v < mx + 1 := Nat.lt_succ_of_lt hvlt; rw [hv1] at hj
  by_cases hje : j = v
  · subst hje
    exact ⟨List.getElem?_set_self (lt_of_lt_of_eq hvlt hm1.symm),
      List.getElem?_set_self (lt_of_lt_of_eq hvlt hm2.symm),
      List.getElem?_set_self (lt_of_lt_of_eq hvlt hm3.symm),
      List.getElem?_set_self (lt_of_lt_of_eq hvlt hm4.symm),
      List.getElem?_set_self (lt_of_lt_of_eq hvlt hm5.symm),
      List.getElem?_set_self (lt_of_lt_of_eq hvlt hm6.symm),
      List.getElem?_set_self (lt_of_lt_of_eq hvlt hm7.symm),
      List.getElem?_set_self (lt_of_lt_of_eq hvlt hm8.symm),
      List.getElem?_set_self (lt_of_lt_of_eq hvlt hm9.symm),
      List.getElem?_set_self (lt_of_lt_of_eq hvlt hm10.symm),
      List.getElem?_set_self (lt_of_lt_of_eq hvlt hm11.symm),
      List.getElem?_set_self (lt_of_lt_of_eq hvlt hm12.symm),
      List.getElem?_set_self (lt_of_lt_of_eq hvlt hm13.symm),
      List.getElem?_set_self (lt_of_lt_of_eq hvlt1 hm14.symm),
      List.getElem?_set_self (lt_of_lt_of_eq hvlt1 hm15.symm),
      List.getElem?_set_self (lt_of_lt_of_eq hvlt hm16.symm),
      List.getElem?_set_self (lt_of_lt_of_eq hvlt hm17.symm)⟩
  · have hne : v ≠ j := Ne.symm hje
    have hp := st.hall j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hje)
    simp only [List.getElem?_set_ne hne]; exact hp

/-- WP soundness proof for `kissat_zero_tables_part2`. -/
public theorem kissat_zero_tables_part2_wp (Γ : Env) :
    ∀ a m Q X, kissatZeroTables2Spec a m Q X → Func.wp Γ kissat_zero_tables_part2_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, mrk, ph, ptgt, pbst, wbst, fl, lvl, rsns, hpa, pos, qp, qn, qs, ftrl, fdec, sc, sig,
      R, hmx, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12, hm13, hm14, hm15,
      hm16, hm17, hm, hQ⟩
  let mx := h.max_vars.toNat
  have hmx_lt : mx < 2 * 268435456 := by simpa [dimacsBound] using hmx
  have hmx61 : mx ≤ 2 ^ 61 := Nat.le_trans (Nat.le_of_lt hmx_lt) (by decide)
  have hmx1_61 : mx + 1 ≤ 2 ^ 61 := Nat.le_trans (Nat.succ_le_of_lt hmx_lt) (by decide)
  have hmx60 : mx ≤ 2 ^ 60 := Nat.le_trans (Nat.le_of_lt hmx_lt) (by decide)
  have hExit : ∀ m', (zt2C1 h (List.replicate mx 0#8) (List.replicate mx 0#8)
      (List.replicate mx 0#8) (List.replicate mx 0#8) (List.replicate mx 1#8)
      (List.replicate mx 0#32) ⋆ zt2C2 h (List.replicate mx 0xFFFFFFFF#32)
        (List.replicate (mx + 1) 0#32) (List.replicate (mx + 1) 0xFFFFFFFF#32)
        (List.replicate mx 0#64) (List.replicate mx 0#64) ⋆ zt2C3 h (List.replicate mx 0#32)
        (List.replicate mx 0#32) (List.replicate mx 0xFFFFFFFF#32)
        (List.replicate mx 0xFFFFFFFF#32) (List.replicate mx 0xFFFFFFFF#32)
        (List.replicate mx 0#32) ⋆ (Eq (h.At hp) ⋆ R)) m' → Q () m' :=
    fun m' hm' => hQ m' (zt2_unpack hp h R _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm')
  let st0 : Zt2L mx :=
    ⟨0#64, mrk, ph, ptgt, pbst, wbst, fl, lvl, rsns, hpa, pos, qp, qn, qs, ftrl, fdec, sc, sig,
      Nat.zero_le _, ⟨hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12, hm13, hm14,
      hm15, hm16, hm17⟩, fun _ h0 => by cases h0⟩
  have hInit : zt2Mem h (Eq (h.At hp) ⋆ R) st0 m :=
    zt2_pack h (Eq (h.At hp) ⋆ R) mrk ph ptgt pbst wbst fl lvl rsns hpa pos qp qn qs ftrl fdec
      sc sig m (sep_ac hm)
  sym =>
    fsteps_nogrp; ftactic =>
      generalize (Eq (h.At hp) ⋆ R) = R0 at hExit hInit; clear hQ hm R hp
      refine wp_while_record (ts := [i64]) (proj := fun st : Zt2L mx => (st.v, ()))
        (μ := fun st => mx - st.v.toNat) (Inv := fun _ => True)
        (MemPred := zt2Mem h R0) (R := emp) ?_ ?_
      · intro J hJ; sym => fsteps; ftactic =>
          exact hJ st0 m trivial (Eq.mpr (congrFun (sep_emp (zt2Mem h R0 st0)) m) hInit)
      · intro J st _ hst hmem hJ
        clear hInit st0 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 hm11 hm12 hm13 hm14 hm15 hm16 hm17
          mrk ph ptgt pbst wbst fl lvl rsns hpa pos qp qn qs ftrl fdec sc sig
        dsimp only [zt2Mem] at hmem
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hvlt : st.v.toNat < mx := by exact ‹st.v.toNat < mx›
              have hv1 : (st.v + 1#64).toNat = st.v.toNat + 1 := by bv_omega
              rcases st.hlen with ⟨hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12,
                hm13, hm14, hm15, hm16, hm17⟩
              have b1 := lt_of_lt_of_eq hvlt hm1.symm; have b2 := lt_of_lt_of_eq hvlt hm2.symm
              have b3 := lt_of_lt_of_eq hvlt hm3.symm; have b4 := lt_of_lt_of_eq hvlt hm4.symm
              have b5 := lt_of_lt_of_eq hvlt hm5.symm; have b7 := lt_of_lt_of_eq hvlt hm7.symm
              have l1 := le_of_eq_of_le hm1 hmx61; have l2 := le_of_eq_of_le hm2 hmx61
              have l3 := le_of_eq_of_le hm3 hmx61; have l4 := le_of_eq_of_le hm4 hmx61
              have l5 := le_of_eq_of_le hm5 hmx61; have l7 := le_of_eq_of_le hm7 hmx61
              dsimp only [zt2C1] at hmem
              sym =>
                fsteps_nogrp; ftactic =>
                  have b8 := lt_of_lt_of_eq hvlt hm8.symm
                  have b14 := lt_of_lt_of_eq (Nat.lt_succ_of_lt hvlt) hm14.symm
                  have b15 := lt_of_lt_of_eq (Nat.lt_succ_of_lt hvlt) hm15.symm
                  have b16 := lt_of_lt_of_eq hvlt hm16.symm
                  have b17 := lt_of_lt_of_eq hvlt hm17.symm
                  have l8 := le_of_eq_of_le hm8 hmx61; have l14 := le_of_eq_of_le hm14 hmx1_61
                  have l15 := le_of_eq_of_le hm15 hmx1_61; have l16 := le_of_eq_of_le hm16 hmx60
                  have l17 := le_of_eq_of_le hm17 hmx60; dsimp only [zt2C2] at *
                  sym =>
                    fsteps_nogrp; ftactic =>
                      have b6 := lt_of_lt_of_eq hvlt hm6.symm
                      have b9 := lt_of_lt_of_eq hvlt hm9.symm
                      have b10 := lt_of_lt_of_eq hvlt hm10.symm
                      have b11 := lt_of_lt_of_eq hvlt hm11.symm
                      have b12 := lt_of_lt_of_eq hvlt hm12.symm
                      have b13 := lt_of_lt_of_eq hvlt hm13.symm
                      have l6 := le_of_eq_of_le hm6 hmx61; have l9 := le_of_eq_of_le hm9 hmx61
                      have l10 := le_of_eq_of_le hm10 hmx61; have l11 := le_of_eq_of_le hm11 hmx61
                      have l12 := le_of_eq_of_le hm12 hmx61; have l13 := le_of_eq_of_le hm13 hmx61
                      dsimp only [zt2C3] at *
                      sym =>
                        fsteps; ftactic =>
                          simp only [Nat.div_one] at *
                          refine hJ ⟨st.v + 1#64, st.mrk.set st.v.toNat 0#8,
                            st.ph.set st.v.toNat 0#8, st.ptgt.set st.v.toNat 0#8,
                            st.pbst.set st.v.toNat 0#8, st.wbst.set st.v.toNat 1#8,
                            st.fl.set st.v.toNat 0#32, st.lvl.set st.v.toNat 0#32,
                            st.rsns.set st.v.toNat 0xFFFFFFFF#32, st.hpa.set st.v.toNat 0#32,
                            st.pos.set st.v.toNat 0xFFFFFFFF#32, st.qp.set st.v.toNat 0xFFFFFFFF#32,
                            st.qn.set st.v.toNat 0xFFFFFFFF#32, st.qs.set st.v.toNat 0#32,
                            st.ftrl.set st.v.toNat 0#32, st.fdec.set st.v.toNat 0xFFFFFFFF#32,
                            st.sc.set st.v.toNat 0#64, st.sig.set st.v.toNat 0#64,
                            le_of_eq_of_le hv1 (Nat.succ_le_of_lt hvlt),
                            ⟨(List.length_set ..).trans hm1, (List.length_set ..).trans hm2,
                              (List.length_set ..).trans hm3, (List.length_set ..).trans hm4,
                              (List.length_set ..).trans hm5, (List.length_set ..).trans hm6,
                              (List.length_set ..).trans hm7, (List.length_set ..).trans hm8,
                              (List.length_set ..).trans hm9, (List.length_set ..).trans hm10,
                              (List.length_set ..).trans hm11, (List.length_set ..).trans hm12,
                              (List.length_set ..).trans hm13, (List.length_set ..).trans hm14,
                              (List.length_set ..).trans hm15, (List.length_set ..).trans hm16,
                              (List.length_set ..).trans hm17⟩,
                            zt2_step_all st hvlt hv1⟩
                            _ (by rw [hv1]; exact Nat.sub_lt_sub_left hvlt (Nat.lt_succ_self _))
                            trivial ?_
                          dsimp only [zt2Mem, zt2C1, zt2C2, zt2C3] at *; framecalc
          · ftactic =>
              have hveq : st.v.toNat = mx :=
                Nat.le_antisymm st.hv (Nat.not_lt.mp ‹¬ st.v.toNat < mx›)
              have hall' := st.hall; rw [hveq] at hall'
              rcases st.hlen with ⟨hm1', hm2', hm3', hm4', hm5', hm6', hm7', hm8', hm9', hm10',
                hm11', hm12', hm13', hm14', hm15', hm16', hm17'⟩
              have e1 := list_eq_replicate_of_forall hm1' fun j hj => (hall' j hj).1
              have e2 := list_eq_replicate_of_forall hm2' fun j hj => (hall' j hj).2.1
              have e3 := list_eq_replicate_of_forall hm3' fun j hj => (hall' j hj).2.2.1
              have e4 := list_eq_replicate_of_forall hm4' fun j hj => (hall' j hj).2.2.2.1
              have e5 := list_eq_replicate_of_forall hm5' fun j hj => (hall' j hj).2.2.2.2.1
              have e6 := list_eq_replicate_of_forall hm6' fun j hj => (hall' j hj).2.2.2.2.2.1
              have e7 := list_eq_replicate_of_forall hm7' fun j hj => (hall' j hj).2.2.2.2.2.2.1
              have e8 := list_eq_replicate_of_forall hm8' fun j hj => (hall' j hj).2.2.2.2.2.2.2.1
              have e9 := list_eq_replicate_of_forall hm9' fun j hj => (hall' j hj).2.2.2.2.2.2.2.2.1
              have e10 :=
                list_eq_replicate_of_forall hm10' fun j hj => (hall' j hj).2.2.2.2.2.2.2.2.2.1
              have e11 :=
                list_eq_replicate_of_forall hm11' fun j hj => (hall' j hj).2.2.2.2.2.2.2.2.2.2.1
              have e12 :=
                list_eq_replicate_of_forall hm12' fun j hj => (hall' j hj).2.2.2.2.2.2.2.2.2.2.2.1
              have e13 :=
                list_eq_replicate_of_forall hm13' fun j hj => (hall' j hj).2.2.2.2.2.2.2.2.2.2.2.2.1
              have e16 := list_eq_replicate_of_forall hm16' fun j hj =>
                (hall' j hj).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              have e17 := list_eq_replicate_of_forall hm17' fun j hj =>
                (hall' j hj).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
              have b14 := lt_of_lt_of_eq (Nat.lt_succ_self mx) hm14'.symm
              have b15 := lt_of_lt_of_eq (Nat.lt_succ_self mx) hm15'.symm
              have l14 := le_of_eq_of_le hm14' hmx1_61; have l15 := le_of_eq_of_le hm15' hmx1_61
              have eftrl : st.ftrl.set mx 0#32 = List.replicate (mx + 1) 0#32 := by
                refine list_eq_replicate_of_forall ((List.length_set ..).trans hm14') fun j hj => ?_
                rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
                · rw [List.getElem?_set_ne (Nat.ne_of_gt hlt)]
                  exact (hall' j hlt).2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · exact List.getElem?_set_self b14
              have efdec :
                  st.fdec.set mx 0xFFFFFFFF#32 = List.replicate (mx + 1) 0xFFFFFFFF#32 := by
                refine list_eq_replicate_of_forall ((List.length_set ..).trans hm15') fun j hj => ?_
                rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
                · rw [List.getElem?_set_ne (Nat.ne_of_gt hlt)]
                  exact (hall' j hlt).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · exact List.getElem?_set_self b15
              dsimp only [zt2C2] at hmem
              sym => fsteps; ftactic =>
                rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e16, e17] at *
                rw [← eftrl, ← efdec]; dsimp only [zt2C2] at *; framecalc

end LeanQbe.T.Examples.Kissat.Proofs.Internal