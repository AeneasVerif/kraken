/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytesProg
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.lb_read_add_lits
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WorkState
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.Leb128
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WsAccessors
import Kraken.Separation
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `lb_read_add_lits` (`LratBytes.Proofs.Prog.lb_read_add_lits`)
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

private theorem readAddLitsAux_succ (fuel mv poolRem : Nat) (acc : List (BitVec 64))
    (bs : List UInt8) :
    readAddLitsAux (fuel + 1) mv poolRem acc bs =
      if poolRem == 0 then none
      else match readLeb128Pure bs with
      | none => none
      | some (0, bs') => some (acc.reverse, poolRem - 1, bs')
      | some (u, bs') =>
        if u / 2 == 0 || mv < u / 2 then none
        else readAddLitsAux fuel mv (poolRem - 1) (decodeZigZag u :: acc) bs' := rfl

private theorem zigzag_eq {u : Nat} (hu : u < 2 ^ 28) :
    let v : BitVec 64 := BitVec.ofNat 64 (u / 2)
    let mask : BitVec 64 := 0 - (BitVec.ofNat 64 u &&& 1)
    (v ^^^ mask) - mask = decodeZigZag u := by
  have hu64 : u < 2 ^ 64 := Nat.lt_trans hu (by decide : 2 ^ 28 < 2 ^ 64)
  dsimp only [decodeZigZag]
  have hmask : (0 : BitVec 64) - (BitVec.ofNat 64 u &&& 1) =
      if u % 2 == 1 then -1 else 0 := by
    rw [bv_and_one hu64]
    rcases Nat.mod_two_eq_zero_or_one u with h0 | h0 <;> rw [h0] <;> decide
  rw [hmask, negif]

private structure RdLoopSt where
  fuel : Nat
  idx : Nat
  rem : Nat
  acc : List (BitVec 64)

/-- Canonical WP proof for `lb_read_add_lits` against `lbReadAddLitsSpec`. -/
public theorem lb_read_add_lits_wp (Γ : Env) :
    ∀ args m Q X, lbReadAddLitsSpec args m Q X → Func.wp Γ lbReadAddLits args m Q X := by
  rintro _ m Q X ⟨c, prf_ptr, prfBytes, idx0, poolUsed, poolRem, ptrs, table, PoolUsed, R,
    rfl, hprf_fit, hidx0, hm, hQ⟩
  unfold lbReadAddLits Func.wp
  obtain ⟨hsum, htbl, hpu, hm_u⟩ := workState_sep.mp (by framecalc using hm :
    (WorkState c poolUsed poolRem (prf_ptr + BitVec.ofNat 64 idx0) ptrs table PoolUsed ⋆
      (Eq (prfBytes.At prf_ptr) ⋆ R)) m)
  let c_ptr : BitVec 64 := c.pbase + BitVec.ofNat 64 (4 * poolUsed)
  let cur0 : BitVec 64 := prf_ptr + BitVec.ofNat 64 idx0
  have hcptr_ne0 : c_ptr ≠ 0 := c.pcur_ne_zero (by omega)
  have hm_hdr :
      (Eq ((c.toWsState c_ptr cur0).At c.hdr) ⋆
        (wsFixed c ptrs PoolUsed ⋆ region c_ptr (4 * poolRem) ⋆
          Eq (prfBytes.At prf_ptr) ⋆ R)) m := by
    rw [← word8Array_hdrWords_eq_At]
    unfold wsFixed; dsimp only [c_ptr, cur0]; framecalc using hm_u [-FC.region_open]
  clear hm hm_u
  sym =>
    fsteps_nogrp
    ftactic =>
      dsimp only [WorkCfg.toWsState]
      refine wp_join0 (fun m' => readAddLitsPure c.mv poolRem (prfBytes.drop idx0) = none ∧
        (Eq (prfBytes.At prf_ptr) ⋆ region c.hdr c.activeBytes ⋆ R) m')
        (fun _ m' ⟨hnone, hreg⟩ => by
          wp_unfold; dsimp only [vals, Arg.val]
          exact hQ 0 m' (by rw [hnone]; exact ⟨rfl, hreg⟩)) ?_
      intro Jfail hJfail
      have collapseFail : ∀ (acc : List (BitVec 64)) (rem : Nat) (m' : Mem 64),
          acc.length + rem = poolRem → readAddLitsPure c.mv poolRem (prfBytes.drop idx0) = none →
          (Eq (prfBytes.At prf_ptr) ⋆ (word8Array c.hdr (c.hdrWords c_ptr cur0) ⋆
            wsFixed c ptrs PoolUsed ⋆ int4Array c_ptr acc.reverse ⋆
            region (c_ptr + BitVec.ofNat 64 (4 * acc.length)) (4 * rem)) ⋆ R) m' → Jfail () m' :=
        fun acc rem m' hlen_rem hnone hm' =>
          hJfail m' ⟨hnone, wsFixed_fail_collapse c htbl.1 (by omega) hpu hm'⟩
      refine wp_while_state (fun st : RdLoopSt =>
          (prf_ptr + BitVec.ofNat 64 st.idx, c_ptr + BitVec.ofNat 64 (4 * st.acc.length), ()))
        (fun st => st.fuel)
        (fun st m' => (prfBytes.drop st.idx).length < st.fuel ∧ st.idx ≤ prfBytes.length ∧
          st.acc.length + st.rem = poolRem ∧ (∀ x ∈ st.acc, IsValidLit c.mv x) ∧
          readAddLitsPure c.mv poolRem (prfBytes.drop idx0) =
            readAddLitsAux st.fuel c.mv st.rem st.acc (prfBytes.drop st.idx) ∧
          (Eq (prfBytes.At prf_ptr) ⋆ (word8Array c.hdr (c.hdrWords c_ptr cur0) ⋆
            wsFixed c ptrs PoolUsed ⋆ int4Array c_ptr st.acc.reverse ⋆
            region (c_ptr + BitVec.ofNat 64 (4 * st.acc.length)) (4 * st.rem)) ⋆ R) m')
        (fun Jloop hJloop => by
          wp_unfold; dsimp only [vals, Arg.val]
          have hm_init : (Eq (prfBytes.At prf_ptr) ⋆ (word8Array c.hdr (c.hdrWords c_ptr cur0) ⋆
              wsFixed c ptrs PoolUsed ⋆ int4Array c_ptr ([] : List (BitVec 64)).reverse ⋆
              region (c_ptr + BitVec.ofNat 64 (4 * ([] : List (BitVec 64)).length))
                (4 * poolRem)) ⋆ R) m := by
            simp only [List.reverse_nil, int4Array_nil, List.length_nil, Nat.mul_zero,
              BitVec.add_zero, sep_emp, word8Array_hdrWords_eq_At]
            framecalc using hm_hdr [-FC.region_open]
          simpa only [List.length_nil, Nat.mul_zero, BitVec.add_zero] using
            hJloop ⟨(prfBytes.drop idx0).length + 1, idx0, poolRem, []⟩ m
              ⟨by dsimp; omega, hidx0, by simp, by simp, rfl, hm_init⟩)
        (fun Jloop ⟨fuel, idx, rem, acc⟩ m'
            ⟨hfuel_gt, hidx, hrem_sum, hacc_valid, hpure, hm'⟩ ih => by
          dsimp only at hfuel_gt hidx hrem_sum hacc_valid hpure hm'
          obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
          let wcur : BitVec 64 := c_ptr + BitVec.ofNat 64 (4 * acc.length)
          have hwcur_eq : wcur = c.pbase + BitVec.ofNat 64 (4 * (c.poolInts - rem)) := by
            dsimp only [wcur, c_ptr]; rw [ptr_add_ofNat]
            congr 2; omega
          dsimp only [Blocks.get_here] at *; wp_unfold
          refine ⟨fun hfull => ?_, fun hnfull => ?_⟩
          · obtain rfl : rem = 0 := (c.pcur_eq_plim_iff (by omega)).mp (hwcur_eq ▸ hfull)
            rw [readAddLitsAux_succ] at hpure; simp only [beq_self_eq_true, ↓reduceIte] at hpure
            exact collapseFail acc 0 m' hrem_sum hpure hm'
          · have hrem_pos : 0 < rem := Nat.pos_of_ne_zero fun h0 => hnfull (by
              rw [show c_ptr + BitVec.ofNat 64 (4 * acc.length) = wcur from rfl, hwcur_eq]
              exact (c.pcur_eq_plim_iff (by omega)).mpr h0)
            have hrem_b : (rem == 0) = false := beq_false_of_ne (Nat.ne_of_gt hrem_pos)
            refine readLeb128_spec hprf_fit hidx rfl rfl (by framecalc using hm')
              (fun hleb_none => by
                rw [readAddLitsAux_succ, hleb_none] at hpure
                simp only [hrem_b, Bool.false_eq_true, ↓reduceIte] at hpure
                exact collapseFail acc rem m' hrem_sum hpure hm')
              fun u bs' hleb_some hu _ hbs' _ => ?_
            have hu64 : u < 2 ^ 64 := Nat.lt_trans hu (by decide : 2 ^ 28 < 2 ^ 64)
            let idx' := prfBytes.length - bs'.length
            have hidx'_le : idx' ≤ prfBytes.length := Nat.sub_le _ _
            wp_unfold
            refine bv_eq_zero_branch hu64 (fun hu0 => ?_) (fun hu_ne0 => ?_)
            · subst hu0; rw [readAddLitsAux_succ, hleb_some] at hpure
              simp only [hrem_b, Bool.false_eq_true, ↓reduceIte] at hpure
              have hfa := c.fit_active; unfold WorkCfg.activeBytes at hfa
              obtain ⟨ok_z, hpu', hm1_hdr⟩ := wsFixed_finish_clause hrem_pos (by omega) hpu hm'
              let cur2 : BitVec 64 := prf_ptr + BitVec.ofNat 64 idx'
              let pcur' : BitVec 64 := c.pbase + BitVec.ofNat 64 (4 * (poolUsed + (acc.length + 1)))
              have hwcur2_eq : wcur + 4 = pcur' := by
                dsimp only [wcur, c_ptr, pcur']
                rw [ptr4, ptr_add_ofNat]
                congr 2; omega
              obtain ⟨ok_p64, hm2⟩ := store_word8Array (i := 8) (wcur + 4)
                (by simp [WorkCfg.hdrWords]) hm1_hdr
              obtain ⟨ok_p72, hm3⟩ :=
                store_word8Array (i := 9) cur2 (by simp [WorkCfg.hdrWords]) hm2
              refine ⟨ok_z, ok_p64, ok_p72, ?_⟩
              rw [show ((c.hdrWords c_ptr cur0).set 8 (wcur + 4)).set 9 cur2 =
                  c.hdrWords pcur' cur2 by rw [hwcur2_eq]; rfl] at hm3
              have h1 : (WorkState c (poolUsed + (acc.reverse.length + 1)) (rem - 1) cur2
                  ptrs table (PoolUsed ⋆ ZeroTermInts c_ptr acc.reverse) ⋆
                  (Eq (prfBytes.At prf_ptr) ⋆ R))
                    (storeMem (storeMem (storeMem m' i32 wcur 0#32) i64 (c.hdr + 64) (wcur + 4))
                      i64 (c.hdr + 72) cur2) :=
                workState_sep.mpr ⟨by simp; omega, TableRel.frame_right _ htbl,
                  by simpa using hpu', by
                  unfold wsFixed at hm3; dsimp only [c_ptr, pcur'] at hm3 ⊢
                  simp only [List.length_reverse]; framecalc using hm3 [-FC.region_open]⟩
              have hm_done := sep_l_push2 h1
              have hvalid_clits : ∀ x ∈ acc.reverse, IsValidLit c.mv x :=
                fun x hx => hacc_valid x (List.mem_reverse.mp hx)
              have hwcur_cptr : wcur = c_ptr ↔ acc.length = 0 := by
                dsimp only [wcur]
                have hc0 : c_ptr = c_ptr + BitVec.ofNat 64 0 := (BitVec.add_zero c_ptr).symm
                have hal64 : 4 * acc.length < 2 ^ 64 := by omega
                constructor
                · intro heq
                  have ht := (cursor_eq_iff (base := c_ptr) hal64 (by decide : 0 < 2 ^ 64)).mp
                    (heq.trans hc0)
                  omega
                · intro h0; rw [h0]; simp
              dsimp only [vals, Arg.val]
              refine ⟨fun hemp => ?_, fun hnemp => ?_⟩
              · have he0 : acc.reverse.isEmpty = true := by
                  simp [List.length_eq_zero_iff.mp (hwcur_cptr.mp hemp)]
                exact hQ 2 _ (by
                  rw [hpure]
                  exact ⟨by simp [he0], hbs', hidx'_le, by simp; omega,
                    hcptr_ne0, hvalid_clits, hm_done⟩)
              · have he0 : acc.reverse.isEmpty = false := by
                  cases hb : acc.reverse.isEmpty
                  · rfl
                  · simp [List.isEmpty_iff] at hb
                    exact absurd (hwcur_cptr.mpr (by simp [hb])) hnemp
                exact hQ 1 _ (by
                  rw [hpure]
                  exact ⟨by simp [he0], hbs', hidx'_le, by simp; omega,
                    hcptr_ne0, hvalid_clits, hm_done⟩)
            · have hpure_step : readAddLitsAux (fuel' + 1) c.mv rem acc (prfBytes.drop idx) =
                  (if u / 2 == 0 || c.mv < u / 2 then none
                   else readAddLitsAux fuel' c.mv (rem - 1) (decodeZigZag u :: acc) bs') := by
                cases u with
                | zero => exact absurd rfl hu_ne0
                | succ _ =>
                  rw [readAddLitsAux_succ, hleb_some]
                  simp only [hrem_b, Bool.false_eq_true, ↓reduceIte]
              rw [hpure_step] at hpure; rw [bv_shr_one hu64]
              have hv64 : u / 2 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hu64
              have hmv_lt64 : c.mv < 2 ^ 64 := Nat.lt_trans c.hmv (by decide : dimacsBound < 2 ^ 64)
              refine bv_eq_zero_branch hv64
                (fun hv0 => collapseFail acc rem m' hrem_sum
                  (by simp only [hv0, beq_self_eq_true, Bool.true_or, ↓reduceIte] at hpure
                      exact hpure) hm')
                (fun hv_ne0 => ?_)
              refine ult_branch hmv_lt64 hv64
                (fun hlt_mv => collapseFail acc rem m' hrem_sum
                  (by simp only [hlt_mv, decide_true, Bool.or_true, ↓reduceIte] at hpure
                      exact hpure) hm')
                (fun hnlt => ?_)
              simp only [beq_false_of_ne hv_ne0, decide_eq_false hnlt, Bool.false_or,
                Bool.false_eq_true, ↓reduceIte] at hpure
              rw [zigzag_eq hu]
              have hfa := c.fit_active; unfold WorkCfg.activeBytes at hfa
              obtain ⟨ok_lit, hm1_next⟩ := wsFixed_push_lit (decodeZigZag u) hrem_pos (by omega) hm'
              have hlit_valid := isValidLit_decodeZigZag hu (by omega) (by omega) c.hmv
              refine ⟨ok_lit, ?_⟩
              dsimp only [vals, Arg.val]
              simpa only [List.length_cons, ptr4] using
                ih ⟨fuel', idx', rem - 1, decodeZigZag u :: acc⟩ _ (by dsimp; omega)
                  ⟨by dsimp [idx']; rw [← hbs']; omega, hidx'_le, by simp; omega,
                    fun x hx => by rcases List.mem_cons.mp hx with rfl | hx
                                   · exact hlit_valid
                                   · exact hacc_valid x hx,
                    by dsimp only [idx']; rwa [← hbs'], hm1_next⟩)

end LeanQbe.T.Examples.LratBytes.Proofs.Prog
