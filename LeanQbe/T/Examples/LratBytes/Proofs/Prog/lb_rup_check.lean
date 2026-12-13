/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytesProg
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.lb_rup_check
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.lb_rat_exhaustive
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.lb_rat_check
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WorkState
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.Leb128
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.RupSound
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.RatSound
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.PropState
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WsAccessors

/-!
# WP Soundness Proof for `lb_rup_check` (`LratBytes.Proofs.Prog.lb_rup_check`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LratBytes.Proofs.Prog

open Std Std.ExtHashMap Std.Sat
open Std.Tactic.BVDecide.LRAT.Internal
open LeanQbe.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.LratBytes

private structure RupState where
  (idx : Nat) (te : BitVec 64) (assign : Assignment) (trail tf : List (BitVec 64))

private structure RupOuterSt extends RupState where
  fuel : Nat

private structure IdoneSt where
  (unit te : BitVec 64) (assign : Assignment) (trail tf : List (BitVec 64))

/-- Canonical WP proof for `lb_rup_check` against `lbRupCheckSpec`. -/
public theorem lb_rup_check_wp (Γ : Env)
    (hRatExh : ∀ args m Q X, lbRatExhaustiveSpec args m Q X →
      Γ "lb_rat_exhaustive" [i64, i64, i64, i64] [i64] args m Q X)
    (hRatChk : ∀ args m Q X, lbRatCheckSpec args m Q X →
      Γ "lb_rat_check" [i64, i64, i64, i64, i64] [i64] args m Q X) :
    ∀ args m Q X, lbRupCheckSpec args m Q X → Func.wp Γ lbRupCheck args m Q X := by
  rintro _ m Q X ⟨c, id, c_ptr, prf_ptr, prfBytes, idx0, poolUsed, poolRem, clits, ptrs,
    table, PoolUsed, R, rfl, hid_cap, hprf_fit, hidx0, hvalid_c, ⟨R_c, hpu_c⟩, hm, hQ⟩
  unfold lbRupCheck Func.wp
  obtain ⟨hsum, htbl, hpu, hm_u⟩ := workState_sep.mp (by fperm hm :
    (WorkState c poolUsed poolRem (prf_ptr + BitVec.ofNat 64 idx0) ptrs table PoolUsed ⋆
      (Eq (prfBytes.At prf_ptr) ⋆ R)) m)
  clear hm
  let pcur : BitVec 64 := c.pbase + BitVec.ofNat 64 (4 * poolUsed)
  let cur0 : BitVec 64 := prf_ptr + BitVec.ofNat 64 idx0
  have htfit := c.tb_fit
  have ht64 : 4 * (c.mv + 1) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) htfit
  have hprf64 : prfBytes.length < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hprf_fit
  have hm_hdr : (word8Array c.hdr (c.hdrWords pcur cur0) ⋆
      (byte1Array c.vb (assignBytes c.mv Assignment.empty) ⋆
        region (c.vb + BitVec.ofNat 64 (c.mv + 1)) (c.vBytes - (c.mv + 1)) ⋆
        region c.tb c.tRaw ⋆ region c.tlim (c.tBytes - c.tRaw) ⋆
        word8Array c.cb ptrs ⋆ PoolUsed ⋆ region pcur (4 * poolRem) ⋆
        (Eq (prfBytes.At prf_ptr) ⋆ R))) m := by dsimp only [pcur, cur0]; fperm hm_u
  refine wp_ws_hdr_load 3 c.vb (by decide) rfl rfl hm_hdr ?_
  refine wp_ws_hdr_load 4 c.tb (by decide) rfl rfl hm_hdr ?_
  refine wp_ws_hdr_load 5 c.tlim (by decide) rfl rfl hm_hdr ?_
  refine wp_ws_hdr_load 6 c.cb (by decide) rfl rfl hm_hdr ?_
  refine wp_ws_hdr_load 9 cur0 (by decide) rfl rfl hm_hdr ?_
  clear hm_hdr
  refine wp_join0 (fun m' => clauseCheckPure c.mv id clits table (prfBytes.drop idx0) = none ∧
      (Eq (prfBytes.At prf_ptr) ⋆ region c.hdr c.activeBytes ⋆ R) m')
    (fun _ m' ⟨hnone, hreg⟩ => by
      dsimp only [Blocks.get_here]; rw [wp_ret]; dsimp only [vals, Arg.val]
      exact hQ 0 m' (by rw [hnone]; exact ⟨rfl, hreg⟩)) ?_
  intro Jfail hJfail
  let RupTail : Mem 64 → Prop :=
    wsRupRest c pcur cur0 ptrs poolRem ⋆ (Eq (prfBytes.At prf_ptr) ⋆ R)
  have goFail : ∀ {te : BitVec 64} {assign : Assignment} {trail tf : List (BitVec 64)}
      {m' : Mem 64}, clauseCheckPure c.mv id clits table (prfBytes.drop idx0) = none →
      (PState c.mv c.vb c.tb te assign trail tf (c.mv + 1) ⋆ (PoolUsed ⋆ RupTail)) m' →
      Jfail () m' := fun hnone hm' =>
    hJfail _ ⟨hnone, by have hreg := pstate_rupRest_to_region hsum htbl hpu hm'; fperm hreg⟩
  refine wp_join_state (fun st : RupState => (prf_ptr + BitVec.ofNat 64 st.idx, st.te, ()))
    (fun st m' => st.idx ≤ prfBytes.length ∧
      clauseCheckPure c.mv id clits table (prfBytes.drop idx0) =
        consumeHintsPure id table (prfBytes.drop st.idx) ∧
      (PState c.mv c.vb c.tb st.te st.assign st.trail st.tf (c.mv + 1) ⋆
        (PoolUsed ⋆ RupTail)) m')
    (fun _ ⟨idx_c, cte, assign_c, trail_c, tf_c⟩ m_c ⟨hidx_c, hpure_c, hm_c⟩ => by
      dsimp only [Blocks.get_here] at hidx_c hpure_c hm_c ⊢
      refine wp_while_state1 (fun st : Nat × Nat => prf_ptr + BitVec.ofNat 64 st.2)
        (fun st => st.1)
        (fun st m' => (prfBytes.drop st.2).length < st.1 ∧ st.2 ≤ prfBytes.length ∧
          clauseCheckPure c.mv id clits table (prfBytes.drop idx0) =
            consumeHintsAux st.1 id table (prfBytes.drop st.2) ∧
          (PState c.mv c.vb c.tb cte assign_c trail_c tf_c (c.mv + 1) ⋆
            (PoolUsed ⋆ RupTail)) m')
        (fun Jcloop hJcloop => by
          rw [wp_jump]; dsimp only [vals, Arg.val]
          exact hJcloop ((prfBytes.drop idx_c).length + 1, idx_c) m_c
            ⟨Nat.lt_succ_self _, hidx_c, hpure_c, hm_c⟩)
        fun Jcloop ⟨fuel, idx⟩ m' ⟨hfuel_gt, hidx, hpure, hm'⟩ ih => by
          dsimp only at hfuel_gt hidx hpure hm'; dsimp only [Blocks.get_here]
          obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by wnf_omega⟩
          dsimp only [consumeHintsAux] at hpure
          refine rupHintStep (Nat.le_of_lt hid_cap) hprf_fit htbl hidx hm'
            (fun hnone => goFail (by rw [hnone] at hpure; exact hpure) hm')
            (fun bs' hleb hbs' hidx'_le => by
              rw [hleb] at hpure
              refine backtrack_spec ht64 hm' fun m_bt hm_bt => ?_
              have hstore := store_ws_cur
                (cur' := prf_ptr + BitVec.ofNat 64 (prfBytes.length - bs'.length))
                (backtrack_wsRupRest_to_ws hsum htbl hpu hm_bt)
              rw [wp_store]; dsimp only [Arg.val]; refine ⟨hstore.1, ?_⟩
              rw [wp_ret]; dsimp only [vals, Arg.val]
              exact hQ 1 _ (by rw [hpure]; exact ⟨rfl, hbs', hidx'_le, by fperm hstore.2⟩))
            (fun u_pred bs' hleb hodd => by
              rw [wp_jump]; exact goFail (by
                rw [hleb] at hpure; simp only [bne_iff_ne.mpr hodd, ↓reduceIte] at hpure
                exact hpure) hm')
            (fun u_pred bs' hleb hev hbad => goFail (by
              rw [hleb] at hpure
              simp only [bne_eq_false_iff_eq.mpr hev, Bool.false_eq_true, ↓reduceIte] at hpure
              rcases hbad with hge | hnone
              · simp only [hge, ↓reduceIte] at hpure; exact hpure
              · simp only [hnone, ite_self] at hpure; exact hpure) hm')
            (fun u_pred bs' alits _ hleb _ hbs' hidx'_le heven haid hsome _ _ _ => by
              rw [hleb] at hpure
              simp only [bne_eq_false_iff_eq.mpr heven, Bool.false_eq_true, ↓reduceIte,
                haid, hsome] at hpure
              rw [wp_jump]; dsimp only [vals, Arg.val]
              exact ih ⟨fuel', prfBytes.length - bs'.length⟩ _ (by dsimp only; wnf_omega)
                ⟨by dsimp only; rw [← hbs']; wnf_omega, hidx'_le,
                  by dsimp only; rw [← hbs']; exact hpure, hm'⟩)) ?_
  intro Jconsume hJconsume
  refine wp_join_state (fun st : RupState => (cur0, st.te, ()))
    (fun st m' => st.idx = idx0 ∧
      clauseCheckPure c.mv id clits table (prfBytes.drop idx0) =
        clausePhase2Aux ((prfBytes.drop idx0).length + 1) c.mv id clits table
          (assignBytes c.mv st.assign) st.trail.length true (prfBytes.drop idx0) ∧
      (PState c.mv c.vb c.tb st.te st.assign st.trail st.tf (c.mv + 1) ⋆
        (PoolUsed ⋆ RupTail)) m')
    (fun _ ⟨_, hte, assign0, trail0, tf0_p2⟩ m_p2 ⟨_, hpure_p2, hm_p2⟩ => by
      dsimp only [Blocks.get_here] at hpure_p2 hm_p2 ⊢
      refine wp_while_state (fun st : RupOuterSt =>
          (prf_ptr + BitVec.ofNat 64 st.idx, st.te, ()))
        (fun st => st.fuel)
        (fun st m' => (prfBytes.drop st.idx).length < st.fuel ∧ idx0 ≤ st.idx ∧
          st.idx ≤ prfBytes.length ∧
          clauseCheckPure c.mv id clits table (prfBytes.drop idx0) =
            clausePhase2Aux st.fuel c.mv id clits table (assignBytes c.mv st.assign)
              st.trail.length (decide (st.idx = idx0)) (prfBytes.drop st.idx) ∧
          (PState c.mv c.vb c.tb st.te st.assign st.trail st.tf (c.mv + 1) ⋆
            (PoolUsed ⋆ RupTail)) m')
        (fun Jouter hJouter => by
          rw [wp_jump]; dsimp only [vals, Arg.val]
          exact hJouter ⟨⟨idx0, hte, assign0, trail0, tf0_p2⟩, (prfBytes.drop idx0).length + 1⟩
            m_p2 ⟨Nat.lt_succ_self _, Nat.le_refl _, hidx0, by simpa using hpure_p2, hm_p2⟩)
        fun Jouter ⟨⟨idx, te, assign, trail, tf⟩, fuel⟩ m'
            ⟨hfuel_gt, hidx0_le, hidx, hpure, hm'⟩ ih => by
          dsimp only at hfuel_gt hidx0_le hidx hpure hm'; dsimp only [Blocks.get_here]
          obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by wnf_omega⟩
          have h32_c : ∀ x ∈ clits, IsInt32 x := fun x hx => (hvalid_c x hx).1
          have hne0_c : ∀ x ∈ clits, x ≠ 0 := fun x hx => (hvalid_c x hx).2.1
          have htlen : table.length = c.cap := htbl.2.1
          dsimp only [clausePhase2Aux] at hpure
          refine rupHintStep (Nat.le_of_lt hid_cap) hprf_fit htbl hidx hm'
            (fun hnone => goFail (by rw [hnone] at hpure; exact hpure) hm')
            (fun bs' hleb hbs' hidx'_le => by
              rw [hleb] at hpure
              have hstart_iff : (prf_ptr + BitVec.ofNat 64 idx = cur0) ↔ idx = idx0 :=
                cursor_eq_iff (Nat.lt_of_le_of_lt hidx hprf64) (Nat.lt_of_le_of_lt hidx0 hprf64)
              refine wp_ceql_jnz (fun hst => ?_) fun hnst => ?_
              · simp only [decide_eq_true (hstart_iff.mp hst), ↓reduceIte] at hpure
                have hm_zti : (ZeroTermInts c_ptr clits ⋆ (R_c ⋆
                    (PState c.mv c.vb c.tb te assign trail tf (c.mv + 1) ⋆ RupTail))) m' := by
                  rw [hpu_c] at hm'; fperm hm'
                conv =>
                  arg 4; arg 2; arg 1; rw [show c_ptr = c_ptr + BitVec.ofNat 64 (4 * 0) by simp]
                refine wp_zeroTerm_jnz (Nat.zero_le _) h32_c hne0_c hm_zti
                  (fun hlt_c => ?_) fun heq_c => ?_
                · obtain ⟨piv, rest, hcl⟩ : ∃ piv rest, clits = piv :: rest := by
                    cases clits with | nil => nomatch hlt_c | cons p r => exact ⟨p, r, rfl⟩
                  have hpiv_v : IsValidLit c.mv piv := hvalid_c piv (by simp [hcl])
                  have hpiv_g : clits[0] = piv := by simp [hcl]
                  conv at hpure => rhs; rw [hcl]
                  dsimp only at hpure; rw [htlen] at hpure
                  have hnp_nz : (-piv) ≠ 0 := (isValidLit_neg hpiv_v).2.1
                  obtain ⟨R_exh, hm_ex, hback⟩ := pstate_wsRupRest_to_exh hm'
                  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
                  rw [hpiv_g, sext32 _ hpiv_v.1]
                  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
                  rw [show (0 : BitVec 64) - piv = -piv by simp]
                  refine wp_call_ret1 _ _
                    (fun r m1 =>
                      r = (if ratExhaustivePure c.cap (-piv) table (prfBytes.drop idx)
                        then (1 : BitVec 64) else 0) ∧ m1 = m')
                    (hRatExh _ _ _ _ ⟨c, idx, -piv, prf_ptr, pcur, cur0, prfBytes, ptrs, table,
                      PoolUsed, R_exh, rfl, hprf_fit, hidx, hnp_nz, htbl, hm_ex,
                      fun r hr => ⟨hr, rfl⟩⟩) ?_
                  rintro exok m_ex ⟨rfl, rfl⟩
                  have hex_nz_iff :
                      (if ratExhaustivePure c.cap (-piv) table (prfBytes.drop idx) = true
                        then (1 : BitVec 64) else 0) ≠ 0 ↔
                      ratExhaustivePure c.cap (-piv) table (prfBytes.drop idx) = true := by
                    cases ratExhaustivePure c.cap (-piv) table (prfBytes.drop idx) <;> decide
                  refine wp_cnel_jnz
                    (fun hex_nz => by
                      simp only [hex_nz_iff.mp hex_nz, ↓reduceIte] at hpure
                      refine backtrack_spec ht64 (hback _ hm_ex) fun m_bt hm_bt => ?_
                      have hstore := store_ws_cur
                        (cur' := prf_ptr + BitVec.ofNat 64 (prfBytes.length - bs'.length))
                        (backtrack_wsRupRest_to_ws hsum htbl hpu hm_bt)
                      rw [wp_store]; dsimp only [Arg.val]; refine ⟨hstore.1, ?_⟩
                      rw [wp_ret]; dsimp only [vals, Arg.val]
                      exact hQ 1 _ (by rw [hpure]; exact ⟨rfl, hbs', hidx'_le, by fperm hstore.2⟩))
                    (fun hex_z => by
                      dsimp only [Arg.val] at hex_z
                      have hexh_f :
                          ratExhaustivePure c.cap (-piv) table (prfBytes.drop idx) = false := by
                        cases hb : ratExhaustivePure c.cap (-piv) table (prfBytes.drop idx)
                        · rfl
                        · simp [hb] at hex_z
                      simp only [hexh_f, Bool.false_eq_true, ↓reduceIte] at hpure
                      rw [wp_jump]; exact goFail hpure hm')
                · have hcl : clits = [] := List.eq_nil_of_length_eq_zero heq_c.symm
                  conv at hpure => rhs; rw [hcl]
                  rw [wp_jump]; exact goFail hpure hm'
              · simp only [decide_eq_false (fun h => hnst (hstart_iff.mpr h)),
                  Bool.false_eq_true, ↓reduceIte] at hpure
                rw [wp_jump]; exact goFail hpure hm')
            (fun u_pred bs' hleb hodd => by
              rw [hleb] at hpure; simp only [bne_iff_ne.mpr hodd, ↓reduceIte] at hpure
              have hm_zti : (ZeroTermInts c_ptr clits ⋆ (R_c ⋆
                  (PState c.mv c.vb c.tb te assign trail tf (c.mv + 1) ⋆ RupTail))) m' := by
                rw [hpu_c] at hm'; fperm hm'
              conv =>
                arg 4; arg 2; arg 1; rw [show c_ptr = c_ptr + BitVec.ofNat 64 (4 * 0) by simp]
              refine wp_zeroTerm_jnz (Nat.zero_le _) h32_c hne0_c hm_zti
                (fun hlt_c => ?_) fun heq_c => ?_
              · obtain ⟨piv, rest, hcl⟩ : ∃ piv rest, clits = piv :: rest := by
                  cases clits with | nil => nomatch hlt_c | cons p r => exact ⟨p, r, rfl⟩
                have hpiv_v : IsValidLit c.mv piv := hvalid_c piv (by simp [hcl])
                have hpiv_g : clits[0] = piv := by simp [hcl]
                conv at hpure => rhs; rw [hcl]
                dsimp only at hpure; rw [htlen] at hpure
                rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
                rw [hpiv_g, sext32 _ hpiv_v.1]
                refine wp_call_ret1 _ _
                  (fun rok m_r =>
                    match ratCheckPure c.mv c.cap piv table (assignBytes c.mv assign)
                        trail.length (prfBytes.drop idx) with
                    | none => rok = 0 ∧
                        (Eq (prfBytes.At prf_ptr) ⋆ region c.hdr c.activeBytes ⋆ R) m_r
                    | some bs'' =>
                      let idx'' := prfBytes.length - bs''.length
                      rok = 1 ∧ bs'' = prfBytes.drop idx'' ∧ idx'' ≤ prfBytes.length ∧
                        (Eq (prfBytes.At prf_ptr) ⋆
                          WorkState c poolUsed poolRem (prf_ptr + BitVec.ofNat 64 idx'')
                            ptrs table PoolUsed ⋆ R) m_r)
                  (hRatChk _ _ _ _ ⟨c, idx, poolUsed, poolRem, piv, te, prf_ptr, cur0, prfBytes,
                    assign, trail, tf, ptrs, table, PoolUsed, R, rfl, hprf_fit, hidx, hpiv_v,
                    hsum, htbl, hpu, pstate_wsRupRest_to_spec hm', fun r m_r hr => hr⟩) ?_
                rintro rok m_r hres; rw [wp_ret]; dsimp only [vals, Arg.val]
                rw [← hpure] at hres; exact hQ rok m_r hres
              · have hcl : clits = [] := List.eq_nil_of_length_eq_zero heq_c.symm
                conv at hpure => rhs; rw [hcl]
                rw [wp_jump]; exact goFail hpure hm')
            (fun u_pred bs' hleb hev hbad => goFail (by
              rw [hleb] at hpure
              simp only [bne_eq_false_iff_eq.mpr hev, Bool.false_eq_true, ↓reduceIte] at hpure
              rcases hbad with hge | hnone
              · simp only [hge, ↓reduceIte] at hpure; exact hpure
              · simp only [hnone, ite_self] at hpure; exact hpure) hm')
            (fun u_pred bs' alits R_a hleb _ hbs' hidx'_le heven haid hsome hvalid_a _ hpu_a => by
              rw [hleb] at hpure
              simp only [bne_eq_false_iff_eq.mpr heven, Bool.false_eq_true, ↓reduceIte,
                haid, hsome] at hpure
              let idx' := prfBytes.length - bs'.length
              have hstep : idx < idx' := (readLeb128Pure_drop hidx hleb).2.2.2.1
              refine wp_join_state (fun st : IdoneSt => (st.unit, st.te, ()))
                (fun st m'' =>
                  rupInnerPure c.mv alits 0 (assignBytes c.mv assign) trail.length =
                    some (st.unit, assignBytes c.mv st.assign, st.trail.length) ∧
                  (PState c.mv c.vb c.tb st.te st.assign st.trail st.tf (c.mv + 1) ⋆
                    (PoolUsed ⋆ RupTail)) m'')
                (fun _ ⟨unit, t2, assign2, trail2, tf2⟩ m'' ⟨hinner_ok, hm''⟩ => by
                  dsimp only [Blocks.get_here] at hinner_ok hm'' ⊢; simp only [hinner_ok] at hpure
                  refine wp_cnel_jnz
                    (fun hunz => by
                      dsimp only [Arg.val] at hunz
                      simp only [bne_iff_ne.mpr hunz, ↓reduceIte] at hpure
                      have hnot0 : decide (idx' = idx0) = false := decide_eq_false (by wnf_omega)
                      have hpure' : clauseCheckPure c.mv id clits table (prfBytes.drop idx0) =
                          clausePhase2Aux fuel' c.mv id clits table (assignBytes c.mv assign2)
                            trail2.length (decide (idx' = idx0)) (prfBytes.drop idx') := by
                        dsimp only [idx']; rw [hnot0, ← hbs']; exact hpure
                      rw [wp_jump]; dsimp only [vals, Arg.val]
                      exact ih ⟨⟨idx', t2, assign2, trail2, tf2⟩, fuel'⟩ _
                        (by dsimp only; wnf_omega)
                        ⟨by dsimp only [idx']; rw [← hbs']; wnf_omega,
                          Nat.le_of_lt (Nat.lt_of_le_of_lt hidx0_le hstep),
                          hidx'_le, hpure', hm''⟩)
                    (fun huz => by
                      dsimp only [Arg.val] at huz
                      simp only [bne_eq_false_iff_eq.mpr huz, Bool.false_eq_true,
                        ↓reduceIte] at hpure
                      rw [wp_jump]; dsimp only [vals, Arg.val]
                      exact hJconsume ⟨idx', t2, assign2, trail2, tf2⟩ m''
                        ⟨hidx'_le, by dsimp only [idx']; rw [← hbs']; exact hpure, hm''⟩))
                (fun Jidone hJidone =>
                  rupInner_spec (R := R_a ⋆ RupTail) hvalid_a rfl htfit
                    (by rw [hpu_a] at hm'; fperm hm')
                    (fun m'' t2 assign2 trail2 tf2 hinner_none hm''_in => by
                      simp only [hinner_none] at hpure
                      exact goFail hpure (by rw [hpu_a]; fperm hm''_in))
                    (fun m'' unit t2 assign2 trail2 tf2 hinner_ok hm''_in =>
                      hJidone ⟨unit, t2, assign2, trail2, tf2⟩ m''
                        ⟨hinner_ok, by rw [hpu_a]; fperm hm''_in⟩)))) ?_
  intro Jph2 hJph2
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp (ws_to_tb_wsRupRest hm_u)
  obtain ⟨tf0, htf0_len, htf0⟩ := region_to_int4Array (c.mv + 1) (Nat.le_of_lt ht64) h1
  have hm_tf0 := sep_iff.mpr ⟨m1, m2, hu, hd, htf0, h2⟩; rw [hpu_c] at hm_tf0
  refine rupPhase1_spec hvalid_c rfl htfit
    ((pstate_sep (F := ZeroTermInts c_ptr clits ⋆ (R_c ⋆ RupTail))).mpr
      ⟨by simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero],
        trailCoversAssign_empty c.mv, (fun _ h => nomatch h),
        by simpa only [List.length_nil, Nat.zero_add] using htf0_len,
        by dsimp only [RupTail]; simp only [List.nil_append]; fperm hm_tf0⟩)
    (fun m' te assign trail tf h hm' =>
      goFail (by rw [clauseCheckPure, h]) (by rw [hpu_c]; fperm hm'))
    (fun m' te assign trail tf h hm' =>
      hJconsume ⟨idx0, te, assign, trail, tf⟩ m'
        ⟨hidx0, by rw [clauseCheckPure, h], by rw [hpu_c]; fperm hm'⟩)
    (fun m' te assign trail tf h hm' =>
      hJph2 ⟨idx0, te, assign, trail, tf⟩ m'
        ⟨rfl, by rw [clauseCheckPure, h], by rw [hpu_c]; fperm hm'⟩)

end LeanQbe.T.Examples.LratBytes.Proofs.Prog
