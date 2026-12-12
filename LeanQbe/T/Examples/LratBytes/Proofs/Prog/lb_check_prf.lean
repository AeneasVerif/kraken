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
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.RatSound
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.CheckSound
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WsAccessors
import Kraken.Separation
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `lb_check_prf` (`LratBytes.Proofs.Prog.lb_check_prf`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.LratBytes.Proofs.Prog

open Std Std.ExtHashMap Std.Sat
open LeanQbe.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.LratBytes

private theorem checkPrfAux_nil (fuel mv nc poolRem : Nat)
    (table : List (Option (List (BitVec 64)))) :
    checkPrfAux (fuel + 1) mv nc poolRem table [] = false := rfl

private theorem checkPrfAux_cons (fuel mv nc poolRem : Nat)
    (table : List (Option (List (BitVec 64)))) (tag : UInt8) (bs1 : List UInt8) :
    checkPrfAux (fuel + 1) mv nc poolRem table (tag :: bs1) =
      let cap := table.length
      if tag == 97 then
        match readLeb128Pure bs1 with
        | none => false
        | some (uid, bs2) =>
          if uid % 2 != 0 then false
          else
            let id := uid / 2
            if !(nc < id) || !(id < cap) then false
            else match table[id]? with
            | some none =>
              match readAddLitsPure mv poolRem bs2 with
              | none => false
              | some (clits, poolRem', bs3) =>
                match clauseCheckPure mv id clits table bs3 with
                | none => false
                | some bs4 =>
                  if clits.isEmpty then true
                  else checkPrfAux fuel mv nc poolRem' (table.set id (some clits)) bs4
            | _ => false
      else if tag == 100 then
        match delLoopAux (bs1.length + 1) cap table bs1 with
        | none => false
        | some (table', bs2) => checkPrfAux fuel mv nc poolRem table' bs2
      else false := rfl

private theorem delLoopAux_succ (fuel cap : Nat) (table : List (Option (List (BitVec 64))))
    (bs : List UInt8) :
    delLoopAux (fuel + 1) cap table bs =
      match readLeb128Pure bs with
      | none => none
      | some (0, bs') => some (table, bs')
      | some (u, bs') =>
        if u % 2 != 0 then none
        else if u / 2 == 0 || !(u / 2 < cap) then none
        else match table[u / 2]? with
        | some (some _) => delLoopAux fuel cap (table.set (u / 2) none) bs'
        | _ => none := rfl

private theorem load_ws_pcur {F : Mem 64 → Prop} {c : WorkCfg} {poolUsed poolRem : Nat}
    {cur : BitVec 64} {ptrs : List (BitVec 64)} {table : List (Option (List (BitVec 64)))}
    {PoolUsed : Mem 64 → Prop} {m : Mem 64}
    (hm : (WorkState c poolUsed poolRem cur ptrs table PoolUsed ⋆ F) m) :
    loadVal m i64 (c.hdr + 64) = some (c.pbase + BitVec.ofNat 64 (4 * poolUsed)) := by
  have hwm := (workState_sep.mp hm).2.2.2
  simp only [Std.ExtHashMap.sep_assoc] at hwm
  exact loadl_hdr 8 (by decide) hwm rfl

private theorem load_ws_cur {F : Mem 64 → Prop} {c : WorkCfg} {poolUsed poolRem : Nat}
    {cur : BitVec 64} {ptrs : List (BitVec 64)} {table : List (Option (List (BitVec 64)))}
    {PoolUsed : Mem 64 → Prop} {m : Mem 64}
    (hm : (WorkState c poolUsed poolRem cur ptrs table PoolUsed ⋆ F) m) :
    loadVal m i64 (c.hdr + 72) = some cur := by
  have hwm := (workState_sep.mp hm).2.2.2
  simp only [Std.ExtHashMap.sep_assoc] at hwm
  exact loadl_hdr 9 (by decide) hwm rfl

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

/-- Canonical WP proof for `lb_check_prf` against `lbCheckPrfSpec`. -/
public theorem lb_check_prf_wp (Γ : Env)
    (hReadAddLits : Γ.Has "lb_read_add_lits" lbReadAddLitsSpec)
    (hRupCheck : Γ.Has "lb_rup_check" lbRupCheckSpec) :
    ∀ args m Q X, lbCheckPrfSpec args m Q X → Func.wp Γ lbCheckPrf args m Q X := by
  rintro _ m0 Q X ⟨c, prf_ptr, prfBytes, poolUsed0, poolRem0, ptrs0, table0, PoolUsed0, R,
    rfl, hprf_fit, hm0, hQ⟩
  unfold lbCheckPrf Func.wp
  have hcap_bound : c.cap < 2 ^ 64 := by have := c.hfit; omega
  have hnc_bound : c.nc < 2 ^ 64 := Nat.lt_trans c.hnc (by decide : dimacsBound < 2 ^ 64)
  obtain ⟨hsum0, htr0, hpu0, hm0_at⟩ := workState_at_sep.mp (sep_l_pull2 hm0)
  clear hm0
  sym =>
    fsteps_nogrp
    ftactic =>
      have hm0 : (Eq (prfBytes.At prf_ptr) ⋆
          WorkState c poolUsed0 poolRem0 prf_ptr ptrs0 table0 PoolUsed0 ⋆ R) m0 :=
        sep_l_push2 (workState_at_sep.mpr ⟨hsum0, htr0, hpu0, hm0_at⟩)
      clear hm0_at
      dsimp only [WorkCfg.toWsState]
      refine wp_join0 (fun m' =>
        checkPrfPure c.mv c.nc poolRem0 table0 prfBytes = false ∧
        (Eq (prfBytes.At prf_ptr) ⋆ region c.hdr c.activeBytes ⋆ R) m')
        (fun _ m' ⟨hfalse, hm'⟩ => by
          wp_unfold; dsimp only [vals, Arg.val]
          exact hQ 0 m' (by simp [hfalse]) hm') ?_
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
          wp_unfold
          exact hJrec ⟨0, poolUsed0, poolRem0, ptrs0, table0, PoolUsed0⟩ m0
            ⟨Nat.zero_le _, rfl, by simpa using hm0⟩)
        (fun Jrec ⟨idx, poolUsed, poolRem, ptrs, table, PoolUsed⟩ m hst ih => by
          obtain ⟨hidx, hpure, hm⟩ := hst
          dsimp only [Blocks.get_here] at *
          have hlen_cap : table.length = c.cap := (workState_tableRel hm).2.1
          wp_unfold
          refine ⟨_, load_ws_cur (sep_l_pull2 hm), ?_⟩
          refine cursor_eof_branch hidx (by omega)
            (fun hidx_end => by
              subst hidx_end
              exact hJfail m ⟨by rw [hpure, List.drop_length, checkPrfAux_nil],
                workState_collapse hm⟩)
            fun hidx_lt => ?_
          have hm_prf := sep_assoc_r hm
          refine ⟨_, loadu8_At hidx_lt (by omega) hm_prf, ?_⟩
          rw [setWidth64_ofNat8, ptr_step_1]
          have hdrop_idx := List.drop_eq_getElem_cons hidx_lt
          refine ⟨fun his_a => ?_, fun hnis_a => ?_⟩
          · have htag97 : (prfBytes[idx] == 97) = true := beq_iff_eq.mpr (bv64_u8_eq.mp his_a)
            have hpure_a : checkPrfPure c.mv c.nc poolRem0 table0 prfBytes =
                match readLeb128Pure (prfBytes.drop (idx + 1)) with
                | none => false
                | some (uid, bs2) =>
                  if uid % 2 != 0 then false
                  else
                    let id := uid / 2
                    if !(c.nc < id) || !(id < c.cap) then false
                    else match table[id]? with
                    | some none =>
                      match readAddLitsPure c.mv poolRem bs2 with
                      | none => false
                      | some (clits, poolRem', bs3) =>
                        match clauseCheckPure c.mv id clits table bs3 with
                        | none => false
                        | some bs4 =>
                          if clits.isEmpty then true
                          else checkPrfAux (prfBytes.drop idx).length c.mv c.nc poolRem'
                            (table.set id (some clits)) bs4
                    | _ => false := by
              rw [hpure, hdrop_idx, checkPrfAux_cons]
              simp only [htag97, hlen_cap, ↓reduceIte, ← hdrop_idx]
            refine readLeb128_spec hprf_fit hidx_lt rfl rfl hm_prf
              (fun hleb_none => hJfail m ⟨by rw [hpure_a, hleb_none], workState_collapse hm⟩)
              fun uid bs2 hleb_uid huid_lt _ hbs2_drop hidx2_gt => ?_
            have huid64 : uid < 2 ^ 64 := Nat.lt_trans huid_lt (by decide : 2 ^ 28 < 2 ^ 64)
            have hid64 : uid / 2 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) huid64
            rw [hleb_uid] at hpure_a
            rw [eq_comm] at hbs2_drop
            let idx2 := prfBytes.length - bs2.length
            have hidx2_le : idx2 ≤ prfBytes.length := Nat.sub_le _ _
            wp_unfold
            refine bv_odd_branch (u := uid) huid64
              (fun hodd => hJfail m
                ⟨by simp only [hodd, ↓reduceIte] at hpure_a; exact hpure_a,
                 workState_collapse hm⟩)
              fun heven' => ?_
            simp only [heven', Bool.false_eq_true, ↓reduceIte] at hpure_a
            rw [bv_shr_one huid64]
            refine ult_branch hnc_bound hid64
              (fun hnc_lt_id => ?_)
              (fun hid_le_nc => hJfail m
                ⟨by simp only [hid_le_nc, decide_false, Bool.not_false, Bool.true_or, ↓reduceIte]
                      at hpure_a; exact hpure_a,
                 workState_collapse hm⟩)
            refine ult_branch hid64 hcap_bound
              (fun hid_lt_cap => ?_)
              (fun hid_ge_cap => hJfail m
                ⟨by simp only [hid_ge_cap, decide_false, Bool.not_false, Bool.or_true, ↓reduceIte]
                      at hpure_a; exact hpure_a,
                 workState_collapse hm⟩)
            simp only [hnc_lt_id, hid_lt_cap, decide_true, Bool.not_true, Bool.false_or,
              Bool.false_eq_true, ↓reduceIte] at hpure_a
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hid64]
            obtain ⟨v_cb, hload_cb, hcb_nz, hcb_z⟩ := ws_cb_lookup hid_lt_cap hm
            refine ⟨_, hload_cb, fun hused => ?_, fun hnused => ?_⟩
            · obtain ⟨lits_u, hsome_u⟩ := hcb_nz hused
              exact hJfail m ⟨by rw [hsome_u] at hpure_a; exact hpure_a, workState_collapse hm⟩
            · have hti_none := hcb_z hnused
              rw [hti_none] at hpure_a; dsimp only at hpure_a
              obtain ⟨hok_cur2, hm_cur2⟩ := store_ws_cur
                (cur' := prf_ptr + BitVec.ofNat 64 idx2) (sep_l_pull2 hm)
              refine ⟨hok_cur2, _, load_ws_pcur hm_cur2, ?_⟩
              let c_ptr := c.pbase + BitVec.ofNat 64 (4 * poolUsed)
              refine wp_call_ret1 _ _ _
                (hReadAddLits _ _ _ _ ⟨c, prf_ptr, prfBytes, idx2, poolUsed, poolRem,
                  ptrs, table, PoolUsed, R, rfl, hprf_fit, hidx2_le,
                  sep_l_push2 hm_cur2, fun r m1 hr => hr⟩) ?_
              rintro lstat m1 hread_res; wp_unfold; rw [hbs2_drop] at hread_res
              cases hread_eq : readAddLitsPure c.mv poolRem bs2 with
              | none =>
                rw [hread_eq] at hread_res hpure_a; obtain ⟨rfl, hm1_reg⟩ := hread_res
                refine ⟨fun h => absurd rfl h, fun _ => hJfail m1 ⟨hpure_a, hm1_reg⟩⟩
              | some val3 =>
                rcases val3 with ⟨clits, poolRem', bs3⟩
                rw [hread_eq] at hread_res hpure_a; dsimp only at hpure_a
                obtain ⟨hlstat, hbs3_drop, hidx3_le, _, hc_ptr_nz, hclits_v, hm1⟩ := hread_res
                rw [eq_comm] at hbs3_drop; let idx3 := prfBytes.length - bs3.length
                have hlstat_nz : lstat ≠ 0 := by rw [hlstat]; split <;> decide
                refine ⟨fun _ => ?_, fun hz => absurd hz hlstat_nz⟩
                let PoolUsed1 := PoolUsed ⋆ ZeroTermInts c_ptr clits
                refine wp_call_ret1 _ _ _
                  (hRupCheck _ _ _ _ ⟨c, uid / 2, c_ptr, prf_ptr, prfBytes, idx3,
                    poolUsed + (clits.length + 1), poolRem', clits, ptrs, table, PoolUsed1, R,
                    rfl, hid_lt_cap, hprf_fit, hidx3_le, hclits_v,
                    ⟨PoolUsed, sep_comm PoolUsed (ZeroTermInts c_ptr clits)⟩, hm1,
                    fun r m2 hr => hr⟩) ?_
                rintro rok m2 hrup_res; wp_unfold; rw [hbs3_drop] at hrup_res
                cases hrup_eq : clauseCheckPure c.mv (uid / 2) clits table bs3 with
                | none =>
                  rw [hrup_eq] at hrup_res hpure_a; obtain ⟨rfl, hm2_reg⟩ := hrup_res
                  refine ⟨fun h => absurd rfl h, fun _ => hJfail m2 ⟨hpure_a, hm2_reg⟩⟩
                | some bs4 =>
                  rw [hrup_eq] at hrup_res hpure_a
                  obtain ⟨rfl, hbs4_drop, hidx4_le, hm2⟩ := hrup_res
                  let idx4 := prfBytes.length - bs4.length
                  refine ⟨fun _ => ?_, fun h => by cases h⟩
                  have hlstat2_iff : (lstat = (2 : BitVec 64)) ↔ clits.isEmpty = true := by
                    rw [hlstat]; cases clits.isEmpty <;> decide
                  refine ⟨fun his2 => ?_, fun hnis2 => ?_⟩
                  · have hemp' : clits.isEmpty = true := hlstat2_iff.mp his2
                    simp only [hemp', ↓reduceIte] at hpure_a
                    exact hQ 1 m2 (by simp [hpure_a]) (workState_collapse hm2)
                  · have hnemp' : clits.isEmpty = false := by
                      cases hb : clits.isEmpty
                      · rfl
                      · exact absurd (hlstat2_iff.mpr hb) hnis2
                    simp only [hnemp', Bool.false_eq_true, ↓reduceIte] at hpure_a
                    have htr_new := tableRel_set_some (id := uid / 2) hc_ptr_nz hclits_v
                      ⟨PoolUsed, sep_comm PoolUsed (ZeroTermInts c_ptr clits)⟩
                      (workState_tableRel hm2)
                    obtain ⟨hok_cb, hm3⟩ := workState_store_cb hid_lt_cap htr_new hm2
                    refine ⟨hok_cb, ?_⟩
                    have hbs3_lt := readAddLitsPure_lt hread_eq
                    have hbs4_lt := clauseCheckPure_lt hrup_eq
                    have hidx4_gt : idx < idx4 := by dsimp [idx4, idx2] at hidx2_gt ⊢; omega
                    refine ih ⟨idx4, poolUsed + (clits.length + 1), poolRem',
                      ptrs.set (uid / 2) c_ptr, table.set (uid / 2) (some clits), PoolUsed1⟩ _
                      (by dsimp; omega) ⟨hidx4_le, ?_, hm3⟩
                    rw [hpure_a, show prfBytes.drop idx4 = bs4 from hbs4_drop.symm]
                    exact checkPrfAux_fuel_irrel (by rw [List.length_drop]; omega) (by omega)
          · have htag_not97 : (prfBytes[idx] == 97) = false :=
              beq_false_of_ne (fun h => hnis_a (bv64_u8_eq.mpr h))
            refine ⟨fun his_d => ?_, fun hnis_d => ?_⟩
            · have htag100 : (prfBytes[idx] == 100) = true :=
                beq_iff_eq.mpr (bv64_u8_eq.mp his_d)
              have hpure_d : checkPrfPure c.mv c.nc poolRem0 table0 prfBytes =
                  match delLoopAux ((prfBytes.drop (idx + 1)).length + 1) c.cap table
                      (prfBytes.drop (idx + 1)) with
                  | none => false
                  | some (table', bs2) =>
                    checkPrfAux (prfBytes.drop idx).length c.mv c.nc poolRem table' bs2 := by
                rw [hpure, hdrop_idx, checkPrfAux_cons]
                simp only [htag_not97, htag100, hlen_cap, Bool.false_eq_true, ↓reduceIte,
                  ← hdrop_idx]
              refine wp_while_state1 (fun st : DelLoopSt => prf_ptr + BitVec.ofNat 64 st.didx)
                (fun st : DelLoopSt => prfBytes.length - st.didx)
                (fun st dm => idx + 1 ≤ st.didx ∧ st.didx ≤ prfBytes.length ∧
                  delLoopAux ((prfBytes.drop (idx + 1)).length + 1) c.cap table
                    (prfBytes.drop (idx + 1)) =
                    delLoopAux ((prfBytes.drop st.didx).length + 1) c.cap st.dtable
                      (prfBytes.drop st.didx) ∧
                  (Eq (prfBytes.At prf_ptr) ⋆
                    WorkState c poolUsed poolRem (prf_ptr + BitVec.ofNat 64 idx)
                      st.dptrs st.dtable PoolUsed ⋆ R) dm)
                (fun Jdel hJdel => by
                  wp_unfold; dsimp only [vals, Arg.val]
                  exact hJdel ⟨idx + 1, ptrs, table⟩ m ⟨Nat.le_refl _, hidx_lt, rfl, hm⟩)
                (fun Jdel ⟨didx, dptrs, dtable⟩ dm ⟨hdidx_lo, hdidx_hi, hdel_eq, hdm⟩ ih_del => by
                  dsimp only [Blocks.get_here] at *
                  have hdm_prf := sep_assoc_r hdm
                  have hfail_del :
                      delLoopAux ((prfBytes.drop didx).length + 1) c.cap dtable
                        (prfBytes.drop didx) = none → Jfail () dm :=
                    fun hdn => hJfail dm
                      ⟨by rw [hpure_d, hdel_eq, hdn], workState_collapse hdm⟩
                  refine readLeb128_spec hprf_fit hdidx_hi rfl rfl hdm_prf
                    (fun hleb_none => hfail_del (by rw [delLoopAux_succ, hleb_none]))
                    fun u bs_d hleb_u hu_lt _ hbsd_drop hdidx2_gt => ?_
                  have hu64 : u < 2 ^ 64 := Nat.lt_trans hu_lt (by decide : 2 ^ 28 < 2 ^ 64)
                  have hdid64 : u / 2 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hu64
                  rw [eq_comm] at hbsd_drop
                  let didx2 := prfBytes.length - bs_d.length
                  have hdidx2_le : didx2 ≤ prfBytes.length := Nat.sub_le _ _
                  wp_unfold
                  refine bv_eq_zero_branch hu64 (fun hu0 => ?_) (fun hu_ne0 => ?_)
                  · subst hu0
                    obtain ⟨hok_dcur, hdm_cur⟩ := store_ws_cur
                      (cur' := prf_ptr + BitVec.ofNat 64 didx2) (sep_l_pull2 hdm)
                    refine ⟨hok_dcur, ?_⟩
                    have hdel_done :
                        delLoopAux ((prfBytes.drop (idx + 1)).length + 1) c.cap table
                          (prfBytes.drop (idx + 1)) = some (dtable, bs_d) := by
                      rw [hdel_eq, delLoopAux_succ, hleb_u]; rfl
                    refine ih ⟨didx2, poolUsed, poolRem, dptrs, dtable, PoolUsed⟩ _
                      (by dsimp; omega) ⟨hdidx2_le, ?_, sep_l_push2 hdm_cur⟩
                    rw [hpure_d, hdel_done, show prfBytes.drop didx2 = bs_d from hbsd_drop]
                    have hlt_d : bs_d.length < (prfBytes.drop didx).length := ‹_›
                    rw [List.length_drop] at hlt_d
                    exact checkPrfAux_fuel_irrel (by rw [List.length_drop]; omega)
                      (by rw [← hbsd_drop, List.length_drop]; omega)
                  · rcases Nat.exists_eq_succ_of_ne_zero hu_ne0 with ⟨u1, rfl⟩
                    refine bv_odd_branch (u := u1 + 1) hu64
                      (fun ho => hfail_del (by
                        rw [delLoopAux_succ, hleb_u]; simp only [ho, ↓reduceIte]))
                      fun hdeven' => ?_
                    rw [bv_shr_one hu64]
                    refine bv_eq_zero_branch (v := (u1 + 1) / 2) hdid64
                      (fun hdid0 => hfail_del (by
                        rw [delLoopAux_succ, hleb_u]
                        simp only [hdeven', hdid0, beq_self_eq_true, Bool.true_or,
                          Bool.false_eq_true, ↓reduceIte]))
                      fun hdid_nz' => ?_
                    have hdid_nz : ((u1 + 1) / 2 == 0) = false := beq_false_of_ne hdid_nz'
                    refine ult_branch hdid64 hcap_bound
                      (fun hdid_lt_cap => ?_)
                      (fun hdid_ge_cap => hfail_del (by
                        rw [delLoopAux_succ, hleb_u]
                        simp only [hdeven', hdid_nz, hdid_ge_cap, decide_false, Bool.not_false,
                          Bool.or_true, Bool.false_eq_true, ↓reduceIte]))
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdid64]
                    obtain ⟨v_cb, hload_cb, hcb_nz, hcb_z⟩ := ws_cb_lookup hdid_lt_cap hdm
                    refine ⟨_, hload_cb, fun hact => ?_, fun hnact => ?_⟩
                    · obtain ⟨dlits, hdget_eq⟩ := hcb_nz hact
                      have hdtr_new :=
                        tableRel_set_none (did := (u1 + 1) / 2) (workState_tableRel hdm)
                      obtain ⟨hok_dcb, hdm2⟩ := workState_store_cb hdid_lt_cap hdtr_new hdm
                      refine ⟨hok_dcb, ?_⟩
                      dsimp only [vals, Arg.val]
                      refine ih_del ⟨didx2, dptrs.set ((u1 + 1) / 2) 0,
                          dtable.set ((u1 + 1) / 2) none⟩ _
                        (by dsimp [didx2]; omega) ⟨by dsimp [didx2]; omega, hdidx2_le, ?_, hdm2⟩
                      rw [hdel_eq, delLoopAux_succ, hleb_u]
                      simp only [hdeven', hdid_nz, hdid_lt_cap, decide_true, Bool.not_true,
                        Bool.false_or, Bool.false_eq_true, ↓reduceIte, hdget_eq]
                      rw [show prfBytes.drop didx2 = bs_d from hbsd_drop]
                      exact delLoopAux_fuel_irrel (by assumption) (by omega)
                    · have hnone_cb := hcb_z hnact
                      exact hfail_del (by
                        rw [delLoopAux_succ, hleb_u]
                        simp only [hdeven', hdid_nz, hdid_lt_cap, decide_true, Bool.not_true,
                          Bool.false_or, Bool.false_eq_true, ↓reduceIte, hnone_cb]))
            · have htag_not100 : (prfBytes[idx] == 100) = false :=
                beq_false_of_ne (fun h => hnis_d (bv64_u8_eq.mpr h))
              exact hJfail m ⟨by
                rw [hpure, hdrop_idx, checkPrfAux_cons]
                simp only [htag_not97, htag_not100, Bool.false_eq_true, ↓reduceIte],
                workState_collapse hm⟩)

end LeanQbe.T.Examples.LratBytes.Proofs.Prog
