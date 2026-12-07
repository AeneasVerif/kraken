/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytesProg
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.lb_read_add_lits
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.lb_rup_check
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.lb_check_prf
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WorkState
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.Leb128
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.C0Rules
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.RatSound
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.CheckSound
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WsAccessors
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
meta import LeanQbe.T.Logic.ProofKit
import Kraken.Separation
import LeanQbe.T.Logic.FrameCalc.HeadCore
import LeanQbe.T.Logic.C0StepRules

/-!
# WP Soundness Proof for `lb_check_prf` (`LratBytes.Proofs.Prog.lb_check_prf`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LratBytes.Proofs.Prog

open Std Std.ExtHashMap Std.Sat
open Kraken.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.ProofKit
open FC.Head
open LeanQbe.T.Examples.LratBytes

@[local bv_c0] private theorem bv_c0_and_one (u : Nat) :
    BitVec.ofNat 64 u &&& 1#64 = BitVec.ofNat 64 (u % 2) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_and, Nat.and_one_is_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]

@[local bv_c0 high] private theorem bv_c0_ofNat_and_1 (u : Nat) :
    BitVec.ofNat 64 u &&& (1 : BitVec 64) = BitVec.ofNat 64 (u % 2) := bv_c0_and_one u

@[local bv_c0 high] private theorem bv_c0_toNat_and_1 (x : BitVec 64) :
    (x &&& (1 : BitVec 64)).toNat = x.toNat % 2 := bv_c0_toNat_and_one_64 x

private theorem apply_jfail {J : Cont []} {P : Mem 64 → Prop} {m : Mem 64}
    (hJ : ∀ m, P m → J () m) (hp : P m) : J () m := hJ m hp

private structure CheckRecSt where
  idx : Nat
  poolUsed : Nat
  poolRem : Nat
  ptrs : List (BitVec 64)
  table : List (Option (List (BitVec 64)))
  PoolUsed : Mem 64 → Prop

private structure DelLoopSt where
  didx : Nat
  dptrs : List (BitVec 64)
  dtable : List (Option (List (BitVec 64)))

local macro "fail_leaf" : tactic =>
  `(tactic| ((try refine ⟨fun h => absurd rfl h, fun _ => ?_⟩);
             apply apply_jfail ‹_›;
             refine ⟨by
               simp +zetaDelta [*, -List.getElem_cons_drop, -List.length_drop,
                 -bne_iff_ne, -getElem?_pos, checkPrfAux]
               try simp +zetaDelta [*, -List.getElem_cons_drop, -List.length_drop,
                 -bne_iff_ne, -getElem?_pos, delLoopAux],
              by first | assumption | exact workState_collapse ‹_›⟩))

/-- Canonical WP proof for `lb_check_prf` against `lbCheckPrfSpec`. -/
public theorem lb_check_prf_wp (Γ : Env)
    (hReadAddLits : Γ.Has "lb_read_add_lits" lbReadAddLitsSpec)
    (hRupCheck : Γ.Has "lb_rup_check" lbRupCheckSpec) :
    ∀ args m Q X, lbCheckPrfSpec args m Q X → Func.wp Γ lbCheckPrf args m Q X := by
  rintro _ m0 Q X ⟨c, prf_ptr, prfBytes, poolUsed0, poolRem0, ptrs0, table0, PoolUsed0, R,
    rfl, hprf_fit, hm0, hQ⟩
  unfold lbCheckPrf Func.wp
  have hcap_bound : c.cap < 2 ^ 64 := by have := c.hfit; omega
  have hnc_bound : c.nc < 2 ^ 64 := by have := c.hnc; c0_bv_omega
  dsimp only
  c0_hstraight
  refine head_wp_load rfl (c0_load_ws_8 (sep_l_pull2 hm0)) ?_
  c0_hstraight
  refine head_wp_load rfl (c0_load_ws_16 (sep_l_pull2 hm0)) ?_
  c0_hstraight
  refine head_wp_load rfl (c0_load_ws_48 (sep_l_pull2 hm0)) ?_
  c0_hstraight
  refine wp_join0 (fun m' =>
    checkPrfPure c.mv c.nc poolRem0 table0 prfBytes = false ∧
    (Eq (prfBytes.At prf_ptr) ⋆ region c.hdr c.activeBytes ⋆ R) m')
    (fun _ m' ⟨hfalse, hm'⟩ => by c0_hstraight; exact hQ 0 m' (by simp [hfalse]) hm') ?_
  intro Jfail hJfail
  refine wp_while_state0 (fun st : CheckRecSt => prfBytes.length - st.idx)
    (fun st m => st.idx ≤ prfBytes.length ∧
      checkPrfPure c.mv c.nc poolRem0 table0 prfBytes =
        checkPrfAux ((prfBytes.drop st.idx).length + 1) c.mv c.nc st.poolRem st.table
          (prfBytes.drop st.idx) ∧
      (Eq (prfBytes.At prf_ptr) ⋆
        WorkState c st.poolUsed st.poolRem (prf_ptr + BitVec.ofNat 64 st.idx)
          st.ptrs st.table st.PoolUsed ⋆ R) m)
    (fun Jrec hJrec => by
      c0_hstraight
      exact hJrec ⟨0, poolUsed0, poolRem0, ptrs0, table0, PoolUsed0⟩ m0
        ⟨Nat.zero_le _, rfl, by simpa using hm0⟩)
    (fun Jrec ⟨idx, poolUsed, poolRem, ptrs, table, PoolUsed⟩ m hst ih => by
      obtain ⟨hidx, hpure, hm⟩ := hst; dsimp only at hidx hpure hm
      have hlen_cap : table.length = c.cap := (workState_tableRel hm).2.1
      dsimp only [Blocks.get_here]
      refine head_wp_load rfl (c0_load_ws_72 (sep_l_pull2 hm)) ?_
      c0_hstraight; c0_hsplit
      · have hidx_end : idx = prfBytes.length := by c0_bv_omega
        subst hidx_end; c0_hstraight
        exact hJfail m ⟨by rw [hpure, List.drop_length]; rfl, workState_collapse hm⟩
      · have hidx_lt : idx < prfBytes.length := by c0_bv_omega
        have hm_prf := sep_assoc_r hm
        refine head_wp_load rfl (loadu8_At hidx_lt (by omega) hm_prf) ?_
        c0_hstraight; rw [setWidth64_ofNat8, ptr_step_1]
        let tag := prfBytes[idx]; let bs1 := prfBytes.drop (idx + 1)
        have hdrop_idx : prfBytes.drop idx = tag :: bs1 := List.drop_eq_getElem_cons hidx_lt
        c0_hsplit
        · have htag97 : (tag == 97) = true := beq_iff_eq.mpr (bv64_u8_eq.mp (by simpa using hc))
          clear hc; c0_hstraight
          refine readLeb128_spec hprf_fit (by omega) rfl rfl hm_prf
            (fun hleb_none => by c0_hstraight; fail_leaf)
            fun uid bs2 hleb_uid huid_lt _ hbs2_drop hidx2_gt => ?_
          rw [eq_comm] at hbs2_drop
          let idx2 := prfBytes.length - bs2.length
          have hidx2_le : idx2 ≤ prfBytes.length := Nat.sub_le _ _
          c0_hstraight; c0_hsplit
          · have hodd : (uid % 2 != 0) = true := bne_iff_ne.mpr (by c0_bv_omega [*]); fail_leaf
          · have hc_even := hc; clear hc; c0_hstraight; c0_hsplit
            · have hc_nc := hc; clear hc; c0_hstraight; c0_hsplit
              · have hc_cap := hc; clear hc; c0_hstraight
                let id := uid / 2
                have heven' : (uid % 2 != 0) = false := by
                  have : uid % 2 = 0 := (by c0_bv_omega [*]); simp [this]
                have hnc_lt_id : c.nc < id := by dsimp [id]; c0_bv_omega [*]
                have hid_lt_cap : id < c.cap := by dsimp [id]; c0_bv_omega [*]
                have hid_bv : (BitVec.ofNat 64 uid >>> 1) = BitVec.ofNat 64 id := by
                  dsimp [id]; c0_bv_omega [*]
                rw [show ((BitVec.ofNat 64 uid >>> 1) <<< 3) = BitVec.ofNat 64 (8 * id) by
                  dsimp [id]; c0_bv_omega [*]]
                obtain ⟨v_cb, hload_cb, hcb_nz, hcb_z⟩ := ws_cb_lookup hid_lt_cap hm
                refine head_wp_load rfl hload_cb ?_
                c0_hsplit
                · obtain ⟨_, _⟩ := hcb_nz (by simpa using hc); c0_hstraight; fail_leaf
                · have hti_none := hcb_z (by simpa using hc)
                  obtain ⟨hok_cur, hm⟩ := c0_store_ws_72
                    (cur' := prf_ptr + BitVec.ofNat 64 idx2) (sep_l_pull2 hm)
                  rw [wp_store]; refine ⟨hok_cur, ?_⟩
                  refine head_wp_load rfl (c0_load_ws_64 hm) ?_
                  let c_ptr := c.pbase + BitVec.ofNat 64 (4 * poolUsed)
                  refine wp_call_ret1 _ _ _
                    (hReadAddLits _ _ _ _ ⟨c, prf_ptr, prfBytes, idx2, poolUsed, poolRem,
                      ptrs, table, PoolUsed, R, rfl, hprf_fit, hidx2_le,
                      sep_l_push2 hm, fun r m1 hr => hr⟩) ?_
                  rintro lstat m1 hread_res; c0_hstraight; rw [hbs2_drop] at hread_res
                  cases hread_eq : readAddLitsPure c.mv poolRem bs2 with
                  | none =>
                    rw [hread_eq] at hread_res; obtain ⟨rfl, hm1_reg⟩ := hread_res
                    c0_hstep; c0_hstraight; fail_leaf
                  | some val3 =>
                    rcases val3 with ⟨clits, poolRem', bs3⟩
                    rw [hread_eq] at hread_res
                    obtain ⟨hlstat, hbs3_drop, hidx3_le, _, hc_ptr_nz, hclits_v, hm1⟩ := hread_res
                    rw [eq_comm] at hbs3_drop; let idx3 := prfBytes.length - bs3.length
                    have hlstat_nz : lstat ≠ 0 := by rw [hlstat]; split <;> decide
                    c0_hstraight; c0_hsplit
                    · clear hc; let PoolUsed1 := PoolUsed ⋆ ZeroTermInts c_ptr clits
                      rw [hid_bv]
                      refine wp_call_ret1 _ _ _
                        (hRupCheck _ _ _ _ ⟨c, id, c_ptr, prf_ptr, prfBytes, idx3,
                          poolUsed + (clits.length + 1), poolRem', clits, ptrs, table, PoolUsed1,
                          R, rfl, hid_lt_cap, hprf_fit, hidx3_le, hclits_v,
                          ⟨PoolUsed, sep_comm PoolUsed (ZeroTermInts c_ptr clits)⟩, hm1,
                          fun r m2 hr => hr⟩) ?_
                      rintro rok m2 hrup_res; c0_hstraight; rw [hbs3_drop] at hrup_res
                      cases hrup_eq : clauseCheckPure c.mv id clits table bs3 with
                      | none =>
                        rw [hrup_eq] at hrup_res; obtain ⟨rfl, hm2_reg⟩ := hrup_res
                        c0_hstep; c0_hstraight; fail_leaf
                      | some bs4 =>
                        rw [hrup_eq] at hrup_res
                        obtain ⟨rfl, hbs4_drop, hidx4_le, hm2⟩ := hrup_res
                        let idx4 := prfBytes.length - bs4.length
                        c0_hstep; c0_hstraight
                        have hlstat2_iff : (lstat = (2 : BitVec 64)) ↔ clits.isEmpty = true := by
                          rw [hlstat]; cases clits.isEmpty <;> decide
                        have hbnd : (!(c.nc < uid / 2) || !(uid / 2 < table.length)) = false := by
                          dsimp only [id] at hnc_lt_id hid_lt_cap
                          simp only [hnc_lt_id, hlen_cap ▸ hid_lt_cap, decide_true, Bool.not_true,
                            Bool.false_or]
                        c0_hsplit
                        · c0_hstraight
                          have hemp' : clits.isEmpty = true := hlstat2_iff.mp (by simpa using hc)
                          refine hQ 1 m2 ?_ (workState_collapse hm2)
                          have htrue : checkPrfPure c.mv c.nc poolRem0 table0 prfBytes = true := by
                            rw [hpure, hdrop_idx, checkPrfAux.eq_3]
                            dsimp only [tag, bs1] at htag97 ⊢; dsimp only [id] at hti_none hrup_eq
                            simp only [htag97, ↓reduceIte, hleb_uid, heven', Bool.false_eq_true,
                              hbnd, hti_none, hread_eq, hrup_eq, hemp']
                          simp [htrue]
                        · have hnemp' : clits.isEmpty = false := by
                            cases hb : clits.isEmpty
                            · rfl
                            · exact absurd (hlstat2_iff.mpr hb) (by simpa using hc)
                          have htr_new := tableRel_set_some (id := id) hc_ptr_nz hclits_v
                            ⟨PoolUsed, sep_comm PoolUsed (ZeroTermInts c_ptr clits)⟩
                            (workState_tableRel hm2)
                          obtain ⟨hok_cb, hm3⟩ := workState_store_cb hid_lt_cap htr_new hm2
                          refine ⟨hok_cb, ?_⟩; c0_hstraight
                          have hbs3_lt := readAddLitsPure_lt hread_eq
                          have hbs4_lt := clauseCheckPure_lt hrup_eq
                          have hidx4_gt : idx < idx4 := by dsimp [idx4, idx2] at hidx2_gt ⊢; omega
                          refine ih ⟨idx4, poolUsed + (clits.length + 1), poolRem',
                            ptrs.set id c_ptr, table.set id (some clits), PoolUsed1⟩ _
                            (by dsimp; omega) ⟨hidx4_le, ?_, hm3⟩
                          rw [hpure, hdrop_idx, checkPrfAux.eq_3]
                          dsimp only [tag, bs1] at htag97 ⊢; dsimp only [id] at hti_none hrup_eq
                          simp only [htag97, ↓reduceIte, hleb_uid, heven', Bool.false_eq_true,
                            hbnd, hti_none, hread_eq, hrup_eq, hnemp']
                          rw [show prfBytes.drop idx4 = bs4 from hbs4_drop.symm]
                          refine checkPrfAux_fuel_irrel (by simp; omega) (by omega)
                    · exfalso; exact hlstat_nz (by simpa using hc)
              · have hid_ge_cap : ¬ uid / 2 < c.cap := (by c0_bv_omega [*]); fail_leaf
            · have hid_le_nc : ¬ c.nc < uid / 2 := (by c0_bv_omega [*]); fail_leaf
        · have htag_not97 : (tag == 97) = false :=
            beq_false_of_ne (fun h => hc (by simpa using bv64_u8_eq.mpr h))
          clear hc; c0_hstraight; c0_hsplit
          · have htag100 : (tag == 100) = true := beq_iff_eq.mpr (bv64_u8_eq.mp (by simpa using hc))
            clear hc; c0_hsteps_nogrp
            refine wp_while_state1 (fun st : DelLoopSt => prf_ptr + BitVec.ofNat 64 st.didx)
              (fun st : DelLoopSt => prfBytes.length - st.didx)
              (fun st dm => idx + 1 ≤ st.didx ∧ st.didx ≤ prfBytes.length ∧
                delLoopAux (bs1.length + 1) c.cap table bs1 =
                  delLoopAux ((prfBytes.drop st.didx).length + 1) c.cap st.dtable
                    (prfBytes.drop st.didx) ∧
                (Eq (prfBytes.At prf_ptr) ⋆
                  WorkState c poolUsed poolRem (prf_ptr + BitVec.ofNat 64 idx)
                    st.dptrs st.dtable PoolUsed ⋆ R) dm)
              (fun Jdel hJdel => by
                c0_hstraight
                exact hJdel ⟨idx + 1, ptrs, table⟩ m ⟨Nat.le_refl _, hidx_lt, rfl, hm⟩)
              (fun Jdel ⟨didx, dptrs, dtable⟩ dm ⟨hdidx_lo, hdidx_hi, hdel_eq, hdm⟩ ih_del => by
                dsimp only at hdidx_lo hdidx_hi hdel_eq hdm; c0_hstraight
                have hdm_prf := sep_assoc_r hdm
                refine readLeb128_spec hprf_fit hdidx_hi rfl rfl hdm_prf
                  (fun hleb_none => by c0_hstraight; fail_leaf)
                  fun u bs_d hleb_u hu_lt _ hbsd_drop hdidx2_gt => ?_
                rw [eq_comm] at hbsd_drop
                let didx2 := prfBytes.length - bs_d.length
                have hdidx2_le : didx2 ≤ prfBytes.length := Nat.sub_le _ _
                c0_hsplit
                · have hu0 : u = 0 := by c0_bv_omega
                  subst hu0
                  obtain ⟨hok_cur, hdm_cur⟩ := c0_store_ws_72
                    (cur' := prf_ptr + BitVec.ofNat 64 didx2) (sep_l_pull2 hdm)
                  rw [wp_store]; refine ⟨hok_cur, ?_⟩; c0_hstraight
                  have hdel_done :
                      delLoopAux (bs1.length + 1) c.cap table bs1 = some (dtable, bs_d) := by
                    rw [hdel_eq, delLoopAux.eq_2, hleb_u]; rfl
                  refine ih ⟨didx2, poolUsed, poolRem, dptrs, dtable, PoolUsed⟩ _
                    (by dsimp; omega) ⟨hdidx2_le, ?_, sep_l_push2 hdm_cur⟩
                  rw [hpure, hdrop_idx, checkPrfAux.eq_3]
                  dsimp only [tag] at htag_not97 htag100 ⊢
                  simp only [htag_not97, htag100, Bool.false_eq_true, ↓reduceIte,
                    hlen_cap, hdel_done]
                  rw [show prfBytes.drop didx2 = bs_d from hbsd_drop]
                  have hbs_d_len : bs_d.length = prfBytes.length - didx2 := by
                    rw [← hbsd_drop, List.length_drop]
                  have hbl : bs1.length = prfBytes.length - (idx + 1) := List.length_drop
                  have hlt_d : bs_d.length < (prfBytes.drop didx).length := ‹_›
                  rw [List.length_drop] at hlt_d
                  refine checkPrfAux_fuel_irrel
                    (by simp only [List.length_cons]; rw [hbl]; omega)
                    (by rw [← hbsd_drop, List.length_drop]; omega)
                · have hu_ne0 : u ≠ 0 := by c0_bv_omega
                  c0_hstraight; c0_hsplit
                  · have ho : (u % 2 != 0) = true := bne_iff_ne.mpr (by c0_bv_omega [*]); fail_leaf
                  · have hc_deven := hc; clear hc; c0_hstraight; c0_hsplit
                    · have hdid0 : u / 2 = 0 := (by c0_bv_omega [*]); fail_leaf
                    · have hc_dnz := hc; clear hc; c0_hstraight; c0_hsplit
                      · have hc_dcap := hc; clear hc; c0_hstraight
                        let did := u / 2
                        have hdeven' : (u % 2 != 0) = false := by
                          have : u % 2 = 0 := (by c0_bv_omega [*]); simp [this]
                        have hdid_nz' : did ≠ 0 := by dsimp [did]; c0_bv_omega [*]
                        have hdid_nz : (did == 0) = false := beq_false_of_ne hdid_nz'
                        have hdid_lt_cap : did < c.cap := by dsimp [did]; c0_bv_omega [*]
                        have hdid_bv : (BitVec.ofNat 64 u >>> 1) = BitVec.ofNat 64 did := by
                          dsimp [did]; c0_bv_omega [*]
                        rw [show ((BitVec.ofNat 64 u >>> 1) <<< 3) = BitVec.ofNat 64 (8 * did) by
                          dsimp [did]; c0_bv_omega [*]]
                        obtain ⟨v_cb, hload_cb, hcb_nz, hcb_z⟩ := ws_cb_lookup hdid_lt_cap hdm
                        refine head_wp_load rfl hload_cb ?_
                        c0_hsplit
                        · obtain ⟨dlits, hdget_eq⟩ := hcb_nz (by simpa using hc)
                          have hdtr_new := tableRel_set_none (did := did) (workState_tableRel hdm)
                          obtain ⟨hok_dcb, hdm2⟩ := workState_store_cb hdid_lt_cap hdtr_new hdm
                          refine ⟨hok_dcb, ?_⟩; c0_hstraight
                          have hdec : prfBytes.length - didx2 < prfBytes.length - didx := by
                            dsimp [didx2]; omega
                          refine ih_del ⟨didx2, dptrs.set did 0, dtable.set did none⟩ _
                            hdec ⟨by dsimp only [didx2]; omega, hdidx2_le, ?_, hdm2⟩
                          rcases u with _ | u1
                          · exact absurd rfl hu_ne0
                          · rw [hdel_eq, delLoopAux.eq_2, hleb_u]
                            dsimp only [did] at hdid_nz hdid_lt_cap hdget_eq ⊢
                            simp only [hdeven', hdid_nz, hdid_lt_cap, decide_true, Bool.false_or,
                              Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdget_eq]
                            rw [show prfBytes.drop didx2 = bs_d from hbsd_drop]
                            exact delLoopAux_fuel_irrel (by assumption) (by omega)
                        · have _ := hcb_z (by simpa using hc); c0_hstraight; fail_leaf
                      · have hdid_ge_cap : ¬ u / 2 < c.cap := (by c0_bv_omega [*]); fail_leaf)
          · have htag_not100 : (tag == 100) = false :=
              beq_false_of_ne (fun h => hc (by simpa using bv64_u8_eq.mpr h))
            c0_hstraight; fail_leaf)

end LeanQbe.T.Examples.LratBytes.Proofs.Prog
