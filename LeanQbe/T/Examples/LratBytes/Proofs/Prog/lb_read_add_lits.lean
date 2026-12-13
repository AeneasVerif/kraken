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

/-!
# WP Soundness Proof for `lb_read_add_lits` (`LratBytes.Proofs.Prog.lb_read_add_lits`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LratBytes.Proofs.Prog

open Std Std.ExtHashMap Std.Sat
open LeanQbe.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.LratBytes

private theorem zigzag_eq {u : Nat} (hu : u < 2 ^ 28) :
    let v : BitVec 64 := BitVec.ofNat 64 (u / 2)
    let mask : BitVec 64 := 0 - (BitVec.ofNat 64 u &&& 1)
    (v ^^^ mask) - mask = decodeZigZag u := by
  have hu64 : u < 2 ^ 64 := Nat.lt_trans hu (by decide : 2 ^ 28 < 2 ^ 64)
  dsimp only [decodeZigZag]
  have hmask : (0 : BitVec 64) - (BitVec.ofNat 64 u &&& 1) = if u % 2 == 1 then -1 else 0 := by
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
  obtain ⟨hsum, htbl, hpu, hm_u⟩ := workState_sep.mp (by fperm hm :
    (WorkState c poolUsed poolRem (prf_ptr + BitVec.ofNat 64 idx0) ptrs table PoolUsed ⋆
      (Eq (prfBytes.At prf_ptr) ⋆ R)) m)
  let c_ptr : BitVec 64 := c.pbase + BitVec.ofNat 64 (4 * poolUsed)
  let cur0 : BitVec 64 := prf_ptr + BitVec.ofNat 64 idx0
  have hcptr_ne0 : c_ptr ≠ 0 := c.pcur_ne_zero (by wnf_omega)
  have hm_hdr : (word8Array c.hdr (c.hdrWords c_ptr cur0) ⋆
      (wsFixed c ptrs PoolUsed ⋆ region c_ptr (4 * poolRem) ⋆
        Eq (prfBytes.At prf_ptr) ⋆ R)) m := by
    unfold wsFixed; dsimp only [c_ptr, cur0]; fperm hm_u
  clear hm hm_u
  rw [wp_load]; refine ⟨_, loadl_hdr 0 (by decide) hm_hdr (by simp), ?_⟩
  refine wp_ws_hdr_load 7 c.plim (by decide) rfl rfl hm_hdr ?_
  refine wp_ws_hdr_load 8 c_ptr (by decide) rfl rfl hm_hdr ?_
  refine wp_ws_hdr_load 9 cur0 (by decide) rfl rfl hm_hdr ?_
  refine wp_join0 (fun m' => readAddLitsPure c.mv poolRem (prfBytes.drop idx0) = none ∧
    (Eq (prfBytes.At prf_ptr) ⋆ region c.hdr c.activeBytes ⋆ R) m')
    (fun _ m' ⟨hnone, hreg⟩ => by
      dsimp only [Blocks.get_here]; rw [wp_ret]; dsimp only [vals, Arg.val]
      exact hQ 0 m' (by rw [hnone]; exact ⟨rfl, hreg⟩)) ?_
  intro Jfail hJfail
  have collapseFail : ∀ (acc : List (BitVec 64)) (rem : Nat) (m' : Mem 64),
      acc.length + rem = poolRem → readAddLitsPure c.mv poolRem (prfBytes.drop idx0) = none →
      (Eq (prfBytes.At prf_ptr) ⋆ (word8Array c.hdr (c.hdrWords c_ptr cur0) ⋆
        wsFixed c ptrs PoolUsed ⋆ int4Array c_ptr acc.reverse ⋆
        region (c_ptr + BitVec.ofNat 64 (4 * acc.length)) (4 * rem)) ⋆ R) m' → Jfail () m' :=
    fun acc rem m' _ hnone hm' =>
      hJfail m' ⟨hnone, wsFixed_fail_collapse c htbl.1 (by wnf_omega) hpu hm'⟩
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
      rw [wp_jump]; dsimp only [vals, Arg.val]
      have hm_init : (Eq (prfBytes.At prf_ptr) ⋆ (word8Array c.hdr (c.hdrWords c_ptr cur0) ⋆
          wsFixed c ptrs PoolUsed ⋆ int4Array c_ptr ([] : List (BitVec 64)).reverse ⋆
          region (c_ptr + BitVec.ofNat 64 (4 * ([] : List (BitVec 64)).length))
            (4 * poolRem)) ⋆ R) m := by
        simp only [List.reverse_nil, int4Array_nil, List.length_nil, Nat.mul_zero,
          BitVec.add_zero, sep_emp]; fperm hm_hdr
      simpa only [List.length_nil, Nat.mul_zero, BitVec.add_zero] using
        hJloop ⟨(prfBytes.drop idx0).length + 1, idx0, poolRem, []⟩ m
          ⟨Nat.lt_succ_self _, hidx0, Nat.zero_add _, (fun _ h => nomatch h), rfl, hm_init⟩)
    fun Jloop ⟨fuel, idx, rem, acc⟩ m' ⟨hfuel_gt, hidx, hrem_sum, hacc_valid, hpure, hm'⟩ ih => by
      dsimp only at hfuel_gt hidx hrem_sum hacc_valid hpure hm'; dsimp only [Blocks.get_here]
      obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by wnf_omega⟩
      let wcur : BitVec 64 := c_ptr + BitVec.ofNat 64 (4 * acc.length)
      have hwcur_eq : wcur = c.pbase + BitVec.ofNat 64 (4 * (c.poolInts - rem)) := by
        dsimp only [wcur, c_ptr]; rw [ptr_add_ofNat]; congr 2; wnf_omega
      refine wp_ceql_jnz
        (fun hfull => by
          obtain rfl : rem = 0 := (c.pcur_eq_plim_iff (by wnf_omega)).mp (hwcur_eq ▸ hfull)
          dsimp only [readAddLitsAux] at hpure; simp only [beq_self_eq_true, ↓reduceIte] at hpure
          rw [wp_jump]; exact collapseFail acc 0 m' hrem_sum hpure hm')
        fun hnfull => ?_
      have hrem_pos : 0 < rem := Nat.pos_of_ne_zero fun h0 => hnfull (by
        dsimp only [Arg.val]; rw [show c_ptr + BitVec.ofNat 64 (4 * acc.length) = wcur from rfl,
          hwcur_eq]
        exact (c.pcur_eq_plim_iff (by wnf_omega)).mpr h0)
      have hrem_b : (rem == 0) = false := beq_false_of_ne (Nat.ne_of_gt hrem_pos)
      refine readLeb128_spec hprf_fit hidx rfl rfl (by framecalc using hm')
        (fun hleb_none => by
          dsimp only [readAddLitsAux] at hpure; rw [hleb_none] at hpure
          simp only [hrem_b, Bool.false_eq_true, ↓reduceIte] at hpure
          exact collapseFail acc rem m' hrem_sum hpure hm')
        fun u bs' hleb_some hu _ hbs' _ => ?_
      have hu64 : u < 2 ^ 64 := Nat.lt_trans hu (by decide : 2 ^ 28 < 2 ^ 64)
      let idx' := prfBytes.length - bs'.length
      have hidx'_le : idx' ≤ prfBytes.length := Nat.sub_le _ _
      refine wp_ceql_jnz (fun huz => ?_) fun hnuz => ?_
      · have hu0 : u = 0 := (bv_eq_zero_iff hu64).mp huz
        subst hu0; dsimp only [readAddLitsAux] at hpure; rw [hleb_some] at hpure
        simp only [hrem_b, Bool.false_eq_true, ↓reduceIte] at hpure
        have hfa := c.fit_active; unfold WorkCfg.activeBytes at hfa
        obtain ⟨ok_z, hpu', hm1_hdr⟩ := wsFixed_finish_clause hrem_pos (by wnf_omega) hpu hm'
        let cur2 : BitVec 64 := prf_ptr + BitVec.ofNat 64 idx'
        let pcur' : BitVec 64 := c.pbase + BitVec.ofNat 64 (4 * (poolUsed + (acc.length + 1)))
        have hwcur2_eq : wcur + 4 = pcur' := by
          dsimp only [wcur, c_ptr, pcur']; rw [ptr4, ptr_add_ofNat]; congr 2; wnf_omega
        obtain ⟨ok_p64, hm2⟩ := store_word8Array (i := 8) (wcur + 4)
          (by rw [hdrWords_length]; decide) hm1_hdr
        obtain ⟨ok_p72, hm3⟩ := store_word8Array (i := 9) cur2
          (by rw [List.length_set, hdrWords_length]; decide) hm2
        rw [show ((c.hdrWords c_ptr cur0).set 8 (wcur + 4)).set 9 cur2 =
            c.hdrWords pcur' cur2 by rw [hwcur2_eq]; rfl] at hm3
        have h1 : (WorkState c (poolUsed + (acc.reverse.length + 1)) (rem - 1) cur2
            ptrs table (PoolUsed ⋆ ZeroTermInts c_ptr acc.reverse) ⋆
            (Eq (prfBytes.At prf_ptr) ⋆ R))
            (storeMem (storeMem (storeMem m' i32 wcur 0#32) i64 (c.hdr + 64) (wcur + 4))
              i64 (c.hdr + 72) cur2) :=
          workState_sep.mpr ⟨by rw [List.length_reverse]; wnf_omega,
            TableRel.frame_right _ htbl, by simpa only [List.length_reverse] using hpu',
            by unfold wsFixed at hm3; dsimp only [c_ptr, pcur'] at hm3 ⊢
               simp only [List.length_reverse]; fperm hm3⟩
        have hm_done : (Eq (prfBytes.At prf_ptr) ⋆
            WorkState c (poolUsed + (acc.reverse.length + 1)) (rem - 1) cur2
              ptrs table (PoolUsed ⋆ ZeroTermInts c_ptr acc.reverse) ⋆ R)
            (storeMem (storeMem (storeMem m' i32 wcur 0#32) i64 (c.hdr + 64) (wcur + 4))
              i64 (c.hdr + 72) cur2) := by fperm h1
        have hvalid_clits : ∀ x ∈ acc.reverse, IsValidLit c.mv x :=
          fun x hx => hacc_valid x (List.mem_reverse.mp hx)
        have hwcur_cptr : wcur = c_ptr ↔ acc.length = 0 := by
          dsimp only [wcur]
          have hc0 : c_ptr = c_ptr + BitVec.ofNat 64 0 := (BitVec.add_zero c_ptr).symm
          have hal64 : 4 * acc.length < 2 ^ 64 := by wnf_omega
          exact ⟨fun heq => by
              have ht := (cursor_eq_iff (base := c_ptr) hal64 (by decide)).mp (heq.trans hc0)
              wnf_omega,
            fun h0 => by rw [h0]; simp only [Nat.mul_zero, BitVec.add_zero]⟩
        rw [wp_store]; dsimp only [Arg.val]; refine ⟨ok_z, ?_⟩
        rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
        rw [wp_store]; dsimp only [Arg.val]; refine ⟨ok_p64, ?_⟩
        rw [wp_store]; dsimp only [Arg.val]; refine ⟨ok_p72, ?_⟩
        refine wp_ceql_jnz
          (fun hemp => by
            have he0 : acc.reverse.isEmpty = true := by
              simp [List.length_eq_zero_iff.mp (hwcur_cptr.mp hemp)]
            rw [wp_ret]; dsimp only [vals, Arg.val]
            exact hQ 2 _ (by rw [hpure]; exact ⟨by simp [he0], hbs', hidx'_le,
              by rw [List.length_reverse]; wnf_omega, hcptr_ne0, hvalid_clits, hm_done⟩))
          (fun hnemp => by
            have he0 : acc.reverse.isEmpty = false := by
              cases hb : acc.reverse.isEmpty
              · rfl
              · simp [List.isEmpty_iff] at hb; exact absurd (hwcur_cptr.mpr (by simp [hb])) hnemp
            rw [wp_ret]; dsimp only [vals, Arg.val]
            exact hQ 1 _ (by rw [hpure]; exact ⟨by simp [he0], hbs', hidx'_le,
              by rw [List.length_reverse]; wnf_omega, hcptr_ne0, hvalid_clits, hm_done⟩))
      · have hu_ne0 : u ≠ 0 := fun h => hnuz ((bv_eq_zero_iff hu64).mpr h)
        have hpure_step : readAddLitsAux (fuel' + 1) c.mv rem acc (prfBytes.drop idx) =
            if u / 2 == 0 || c.mv < u / 2 then none
            else readAddLitsAux fuel' c.mv (rem - 1) (decodeZigZag u :: acc) bs' := by
          cases u with
          | zero => exact absurd rfl hu_ne0
          | succ _ =>
            dsimp only [readAddLitsAux]; rw [hleb_some]
            simp only [hrem_b, Bool.false_eq_true, ↓reduceIte]
        rw [hpure_step] at hpure
        have hv64 : u / 2 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hu64
        have hmv_lt64 : c.mv < 2 ^ 64 := Nat.lt_trans c.hmv (by decide : dimacsBound < 2 ^ 64)
        rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
        rw [show BitVec.ofNat 64 u >>> (BitVec.toNat (1 : BitVec 64) % 64) =
          BitVec.ofNat 64 (u / 2) from bv_shr_one hu64]
        refine wp_ceql_jnz
          (fun hvz => by
            have hv0 : u / 2 = 0 := (bv_eq_zero_iff hv64).mp hvz
            rw [wp_jump]; exact collapseFail acc rem m' hrem_sum
              (by simp only [hv0, beq_self_eq_true, Bool.true_or, ↓reduceIte] at hpure
                  exact hpure) hm')
          fun hnvz => ?_
        have hv_ne0 : u / 2 ≠ 0 := fun h => hnvz ((bv_eq_zero_iff hv64).mpr h)
        refine wp_cultl_nat_jnz rfl rfl hmv_lt64 hv64
          (fun hlt_mv => by
            rw [wp_jump]; exact collapseFail acc rem m' hrem_sum
              (by simp only [hlt_mv, decide_true, Bool.or_true, ↓reduceIte] at hpure
                  exact hpure) hm')
          fun hnlt => ?_
        simp only [beq_false_of_ne hv_ne0, decide_eq_false hnlt, Bool.false_or,
          Bool.false_eq_true, ↓reduceIte] at hpure
        have hfa := c.fit_active; unfold WorkCfg.activeBytes at hfa
        obtain ⟨ok_lit, hm1_next⟩ := wsFixed_push_lit (decodeZigZag u) hrem_pos (by wnf_omega) hm'
        have hlit_valid := isValidLit_decodeZigZag hu (by wnf_omega) (by wnf_omega) c.hmv
        sym =>
          fstep; fstep; fstep; fstep; fstep
          ftactic =>
            rw [zigzag_eq hu, wp_store]; dsimp only [Arg.val]; refine ⟨ok_lit, ?_⟩
            rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
            rw [wp_jump]; dsimp only [vals, Arg.val]
            simpa only [List.length_cons, ptr4] using
              ih ⟨fuel', idx', rem - 1, decodeZigZag u :: acc⟩ _ (by dsimp only; wnf_omega)
                ⟨by dsimp only [idx']; rw [← hbs']; wnf_omega, hidx'_le,
                  by simp only [List.length_cons]; wnf_omega,
                  fun x hx => by
                    rcases List.mem_cons.mp hx with rfl | hx
                    · exact hlit_valid
                    · exact hacc_valid x hx,
                  by dsimp only [idx']; rwa [← hbs'], hm1_next⟩

end LeanQbe.T.Examples.LratBytes.Proofs.Prog
