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
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.C0Rules
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.RupSound
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.RatSound
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.PropState
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WsAccessors
import Kraken.SeparationTactics
import Kraken.Separation
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
meta import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.HeadCore

/-!
# WP Soundness Proof for `lb_rup_check` (`LratBytes.Proofs.Prog.lb_rup_check`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LratBytes.Proofs.Prog

open Std Std.ExtHashMap Std.Sat
open Std.Tactic.BVDecide.LRAT.Internal
open Kraken.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.ProofKit
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.LratBytes

@[local framecalc norm] private theorem fc_word8Array_eq_array64
    (a : BitVec 64) (xs : List (BitVec 64)) :
    word8Array a xs = array64 a xs :=
  (array64_eq_word8Array a xs).symm

@[local grind hom] private theorem hdrWords_length (c : WorkCfg) (pcur cur : BitVec 64) :
    (c.hdrWords pcur cur).length = 10 := rfl

private structure RupState where
  idx : Nat
  te : BitVec 64
  assign : Assignment
  trail : List (BitVec 64)
  tf : List (BitVec 64)

private structure RupOuterSt extends RupState where
  fuel : Nat

private structure IdoneSt where
  unit : BitVec 64
  te : BitVec 64
  assign : Assignment
  trail : List (BitVec 64)
  tf : List (BitVec 64)

private theorem rupHintStep {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {Jfail : Cont []} {c : WorkCfg} {id : Nat} {prf_ptr pcur cur0 te : BitVec 64}
    {poolRem idx : Nat} {prfBytes : List UInt8} {assign : Assignment}
    {trail tf : List (BitVec 64)} {ptrs : List (BitVec 64)}
    {table : List (Option (List (BitVec 64)))} {PoolUsed R : Mem 64 → Prop} {m' : Mem 64}
    {kZero : BitVec 64 → Expr Val Cont rs}
    {kOdd : Expr Val Cont rs}
    {kHint : BitVec 64 → BitVec 64 → Expr Val Cont rs}
    (hid_cap : id < c.cap) (hprf_fit : prf_ptr.toNat + prfBytes.length < 2 ^ 64)
    (htbl : TableRel c.mv c.cap ptrs table PoolUsed) (hidx : idx ≤ prfBytes.length)
    (hm' : (PState c.mv c.vb c.tb te assign trail tf (c.mv + 1) ⋆ (PoolUsed ⋆
      (wsRupRest c pcur cur0 ptrs poolRem ⋆ (Eq (prfBytes.At prf_ptr) ⋆ R)))) m')
    (hfail_leb : readLeb128Pure (prfBytes.drop idx) = none → Jfail () m')
    (hzero : ∀ bs', readLeb128Pure (prfBytes.drop idx) = some (0, bs') →
      bs' = prfBytes.drop (prfBytes.length - bs'.length) →
      prfBytes.length - bs'.length ≤ prfBytes.length →
      wp Γ Q X (kZero (prf_ptr + BitVec.ofNat 64 (prfBytes.length - bs'.length))) m')
    (hodd : ∀ u_pred bs', readLeb128Pure (prfBytes.drop idx) = some (u_pred + 1, bs') →
      (u_pred + 1) % 2 ≠ 0 → wp Γ Q X kOdd m')
    (hbad : ∀ u_pred bs', readLeb128Pure (prfBytes.drop idx) = some (u_pred + 1, bs') →
      (u_pred + 1) % 2 = 0 →
      (¬ ((u_pred + 1) / 2 < id) ∨ table[(u_pred + 1) / 2]? = some none) → Jfail () m')
    (hhint : ∀ u_pred bs' alits R_a,
      readLeb128Pure (prfBytes.drop idx) = some (u_pred + 1, bs') →
      bs'.length < (prfBytes.drop idx).length →
      bs' = prfBytes.drop (prfBytes.length - bs'.length) →
      prfBytes.length - bs'.length ≤ prfBytes.length →
      (u_pred + 1) % 2 = 0 → (u_pred + 1) / 2 < id →
      table[(u_pred + 1) / 2]? = some (some alits) → (∀ x ∈ alits, IsValidLit c.mv x) →
      ∀ als, PoolUsed = (ZeroTermInts als alits ⋆ R_a) →
      wp Γ Q X (kHint als (prf_ptr + BitVec.ofNat 64 (prfBytes.length - bs'.length))) m') :
    wp Γ Q X
      (readLeb128 Jfail (prf_ptr + BitVec.ofNat 64 idx)
        (prf_ptr + BitVec.ofNat 64 prfBytes.length)
        fun u p2 => tqbe {
          %uz:b = ceql ⟨.var u⟩, 0
          jnz %uz, { ⟨kZero p2⟩ }, {
            %odd:l = and ⟨.var u⟩, 1
            %is_odd:b = cnel %odd, 0
            jnz %is_odd, { ⟨kOdd⟩ }, {
              %aid:l = shr ⟨.var u⟩, 1
              %lt_id:b = cultl %aid, ⟨.var (BitVec.ofNat 64 id)⟩
              jnz %lt_id, {
                %off:l = shl %aid, 3
                %slot:l = add ⟨.var c.cb⟩, %off
                %als:l = load %slot
                %act:b = cnel %als, 0
                jnz %act, { ⟨kHint als p2⟩ }, { ⟨.jump Jfail ()⟩ }
              }, { ⟨.jump Jfail ()⟩ } } } }) m' := by
  have hfa := c.fit_active; unfold WorkCfg.activeBytes at hfa
  refine readLeb128_spec hprf_fit hidx rfl rfl (pstate_wsRupRest_prf hm')
    hfail_leb (fun u bs' hleb hu hlt hbs' _ => ?_)
  have hidx'_le : prfBytes.length - bs'.length ≤ prfBytes.length := by omega
  wp_unfold
  refine bv_eq_zero_branch (by omega : u < 2 ^ 64)
    (fun hu0 => by subst hu0; exact hzero bs' hleb hbs' hidx'_le) (fun hu_ne0 => ?_)
  obtain ⟨u_pred, hu_succ⟩ : ∃ k, u = k + 1 := ⟨u - 1, by omega⟩; subst hu_succ
  refine bv_odd_branch (u := u_pred + 1) (by omega : u_pred + 1 < 2 ^ 64)
    (fun hodd_b => hodd u_pred bs' hleb (by
      have : ((u_pred + 1) % 2 != 0) = true := hodd_b
      simp only [bne_iff_ne] at this; exact this))
    (fun hev_b => ?_)
  have heven : (u_pred + 1) % 2 = 0 := by
    have : ((u_pred + 1) % 2 != 0) = false := hev_b
    simp only [bne_eq_false_iff_eq] at this; exact this
  rw [bv_shr_one (by omega : u_pred + 1 < 2 ^ 64)]
  refine ult_branch (by omega : (u_pred + 1) / 2 < 2 ^ 64) (by omega : id < 2 ^ 64)
    (fun haid_lt => ?_) (fun hge => hbad u_pred bs' hleb heven (Or.inl hge))
  have haid_cap : (u_pred + 1) / 2 < c.cap := by omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (u_pred + 1) / 2 < 2 ^ 64)]
  obtain ⟨hplen, htlen, hrel⟩ := htbl
  have hspec_a := hrel ((u_pred + 1) / 2) haid_cap
  have hget : table[(u_pred + 1) / 2]? = some (table[(u_pred + 1) / 2]'(htlen ▸ haid_cap)) :=
    List.getElem?_eq_getElem (htlen ▸ haid_cap)
  refine ⟨_, load_cb_wsRupRest (hplen ▸ haid_cap) hm', ?_⟩
  cases ht_a : table[(u_pred + 1) / 2]'(htlen ▸ haid_cap) with
  | none =>
    rw [ht_a] at hspec_a hget
    exact ⟨fun h => absurd hspec_a h, fun _ => hbad u_pred bs' hleb heven (Or.inr hget)⟩
  | some alits =>
    rw [ht_a] at hspec_a hget; obtain ⟨hne, hvalid_a, R_a, hpu_a⟩ := hspec_a
    exact ⟨fun _ => hhint u_pred bs' alits R_a hleb hlt hbs' hidx'_le heven haid_lt
      hget hvalid_a _ hpu_a, fun h => absurd h hne⟩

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
  obtain ⟨hsum, htbl, hpu, hm_u⟩ := workState_sep.mp (sep_ac hm :
    (WorkState c poolUsed poolRem (prf_ptr + BitVec.ofNat 64 idx0) ptrs table PoolUsed ⋆
      (Eq (prfBytes.At prf_ptr) ⋆ R)) m)
  clear hm
  let pcur : BitVec 64 := c.pbase + BitVec.ofNat 64 (4 * poolUsed)
  let cur0 : BitVec 64 := prf_ptr + BitVec.ofNat 64 idx0
  have htfit : c.tb.toNat + 4 * (c.mv + 1) < 2 ^ 64 := by
    have := c.fit_active; have := c.toNat_vb; have := c.toNat_tb
    have htb : c.tRaw ≤ c.tBytes := by unfold WorkCfg.tBytes; omega
    unfold WorkCfg.activeBytes WorkCfg.tRaw at *; omega
  have htraw : c.tRaw = 4 * (c.mv + 1) := rfl
  sym =>
    fsteps_nogrp
    ftactic =>
      simp only [WorkCfg.hdrWords, List.getElem_cons_succ, List.getElem_cons_zero,
        Nat.reduceDiv]
      refine wp_join0 (fun m' => clauseCheckPure c.mv id clits table (prfBytes.drop idx0) = none ∧
          (Eq (prfBytes.At prf_ptr) ⋆ region c.hdr c.activeBytes ⋆ R) m')
        (fun _ m' ⟨hnone, hreg⟩ => by c0_hstraight; grind) ?_
      intro Jfail hJfail
      let RupTail : Mem 64 → Prop :=
        wsRupRest c pcur cur0 ptrs poolRem ⋆ (Eq (prfBytes.At prf_ptr) ⋆ R)
      have goFail : ∀ {te : BitVec 64} {assign : Assignment} {trail tf : List (BitVec 64)}
          {m' : Mem 64}, clauseCheckPure c.mv id clits table (prfBytes.drop idx0) = none →
          (PState c.mv c.vb c.tb te assign trail tf (c.mv + 1) ⋆ (PoolUsed ⋆ RupTail)) m' →
          Jfail () m' := fun hnone hm' =>
        hJfail _
          ⟨hnone, by have hreg := pstate_rupRest_to_region hsum htbl hpu hm'; framecalc using hreg⟩
      refine wp_join_state (fun st : RupState => (prf_ptr + BitVec.ofNat 64 st.idx, st.te, ()))
        (fun st m' => st.idx ≤ prfBytes.length ∧
          clauseCheckPure c.mv id clits table (prfBytes.drop idx0) =
            consumeHintsPure id table (prfBytes.drop st.idx) ∧
          (PState c.mv c.vb c.tb st.te st.assign st.trail st.tf (c.mv + 1) ⋆
            (PoolUsed ⋆ RupTail)) m')
        (fun _ ⟨idx_c, cte, assign_c, trail_c, tf_c⟩ m_c ⟨hidx_c, hpure_c, hm_c⟩ => by
          dsimp only at *
          refine wp_while_state1 (fun st : Nat × Nat => prf_ptr + BitVec.ofNat 64 st.2)
            (fun st => st.1)
            (fun st m' => (prfBytes.drop st.2).length < st.1 ∧ st.2 ≤ prfBytes.length ∧
              clauseCheckPure c.mv id clits table (prfBytes.drop idx0) =
                consumeHintsAux st.1 id table (prfBytes.drop st.2) ∧
              (PState c.mv c.vb c.tb cte assign_c trail_c tf_c (c.mv + 1) ⋆
                (PoolUsed ⋆ RupTail)) m')
            (fun Jcloop hJcloop => by
              wp_unfold; exact hJcloop ((prfBytes.drop idx_c).length + 1, idx_c) m_c
                ⟨by dsimp; omega, hidx_c, hpure_c, hm_c⟩)
            (fun Jcloop ⟨fuel, idx⟩ m' ⟨hfuel_gt, hidx, hpure, hm'⟩ ih => by
              obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 :=
                ⟨fuel - 1, by dsimp at hfuel_gt; omega⟩
              dsimp only [Blocks.get_here] at *
              refine rupHintStep hid_cap hprf_fit htbl hidx hm'
                (fun hnone => goFail
                  (by rw [consumeHintsAux.eq_2, hnone] at hpure; exact hpure) hm')
                (fun bs' hleb hbs' hidx'_le => by
                  rw [consumeHintsAux.eq_2, hleb] at hpure
                  have hmv_lt := c.hmv; unfold dimacsBound at hmv_lt
                  refine backtrack_spec (by omega) hm' (fun m_bt hm_bt => ?_)
                  have hstore := c0_store_ws_72
                    (cur' := prf_ptr + BitVec.ofNat 64 (prfBytes.length - bs'.length))
                    (backtrack_wsRupRest_to_ws hsum htbl hpu hm_bt)
                  wp_unfold; refine ⟨hstore.1, ?_⟩
                  exact hQ 1 _ (by
                    rw [hpure]
                    exact ⟨rfl, hbs', hidx'_le, by have hs := hstore.2; framecalc using hs⟩))
                (fun u_pred bs' hleb hodd => goFail (by
                  rw [consumeHintsAux.eq_2, hleb] at hpure
                  have hb : ((u_pred + 1) % 2 != 0) = true := bne_iff_ne.mpr hodd
                  simp only [hb, ↓reduceIte] at hpure; exact hpure) hm')
                (fun u_pred bs' hleb hev hbad => goFail (by
                  rw [consumeHintsAux.eq_2, hleb] at hpure; dsimp only at hpure
                  have hb : ((u_pred + 1) % 2 != 0) = false := bne_eq_false_iff_eq.mpr hev
                  simp only [hb, Bool.false_eq_true, ↓reduceIte] at hpure
                  rcases hbad with hge | hnone
                  · simp only [hge, ↓reduceIte] at hpure; exact hpure
                  · simp only [hnone, ite_self] at hpure; exact hpure) hm')
                (fun u_pred bs' alits _ hleb hlt hbs' hidx'_le heven haid hsome _ _ _ => by
                  rw [consumeHintsAux.eq_2, hleb] at hpure
                  have heven_b : ((u_pred + 1) % 2 != 0) = false := by simp [heven]
                  simp only [heven_b, Bool.false_eq_true, ↓reduceIte, haid, hsome] at hpure
                  exact ih ⟨fuel', prfBytes.length - bs'.length⟩ _ (by dsimp; omega)
                    ⟨by dsimp; rw [← hbs']; omega, hidx'_le,
                      by dsimp; rw [← hbs']; exact hpure, hm'⟩)))
        ?_
      intro Jconsume hJconsume
      refine wp_join_state (fun st : RupState => (cur0, st.te, ()))
        (fun st m' => st.idx = idx0 ∧
          clauseCheckPure c.mv id clits table (prfBytes.drop idx0) =
            clausePhase2Aux ((prfBytes.drop idx0).length + 1) c.mv id clits table
              (assignBytes c.mv st.assign) st.trail.length true (prfBytes.drop idx0) ∧
          (PState c.mv c.vb c.tb st.te st.assign st.trail st.tf (c.mv + 1) ⋆
            (PoolUsed ⋆ RupTail)) m')
        (fun _ ⟨_, hte, assign0, trail0, tf0_p2⟩ m_p2 ⟨_, hpure_p2, hm_p2⟩ => by
          dsimp only at *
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
              wp_unfold
              exact hJouter ⟨⟨idx0, hte, assign0, trail0, tf0_p2⟩, (prfBytes.drop idx0).length + 1⟩
                m_p2 ⟨Nat.lt_succ_self _, Nat.le_refl _, hidx0, by simpa using hpure_p2,
                  by simpa [cur0] using hm_p2⟩)
            (fun Jouter ⟨⟨idx, te, assign, trail, tf⟩, fuel⟩ m'
                ⟨hfuel_gt, hidx0_le, hidx, hpure, hm'⟩ ih => by
              obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 :=
                ⟨fuel - 1, by dsimp at hfuel_gt; omega⟩
              dsimp only [Blocks.get_here] at *
              have h32_c : ∀ x ∈ clits, IsInt32 x := fun x hx => (hvalid_c x hx).1
              have hne0_c : ∀ x ∈ clits, x ≠ 0 := fun x hx => (hvalid_c x hx).2.1
              have htlen : table.length = c.cap := htbl.2.1
              refine rupHintStep hid_cap hprf_fit htbl hidx hm'
                (fun hnone => goFail (by
                  unfold clausePhase2Aux at hpure; rw [hnone] at hpure; exact hpure) hm')
                (fun bs' hleb hbs' hidx'_le => by
                  unfold clausePhase2Aux at hpure; rw [hleb] at hpure; dsimp only at hpure
                  have hstart_iff : (prf_ptr + BitVec.ofNat 64 idx = cur0) ↔ idx = idx0 := by
                    dsimp only [cur0]
                    constructor
                    · intro heq
                      have hto := congrArg BitVec.toNat heq
                      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
                        Nat.mod_eq_of_lt (by omega : idx0 < 2 ^ 64),
                        Nat.mod_eq_of_lt (by omega : prf_ptr.toNat + idx < 2 ^ 64),
                        Nat.mod_eq_of_lt (by omega : prf_ptr.toNat + idx0 < 2 ^ 64)] at hto
                      omega
                    · rintro rfl; rfl
                  wp_unfold
                  refine ⟨fun hsat => ?_, fun hnsat => ?_⟩
                  · have hidxeq := hstart_iff.mp hsat
                    have hallow : decide (idx = idx0) = true := decide_eq_true hidxeq
                    simp only [hallow, ↓reduceIte] at hpure
                    have hm_zti : (ZeroTermInts c_ptr clits ⋆ (R_c ⋆
                        (PState c.mv c.vb c.tb te assign trail tf (c.mv + 1) ⋆ RupTail))) m' := by
                      rw [hpu_c] at hm'; framecalc using hm'
                    rw [show c_ptr = c_ptr + BitVec.ofNat 64 (4 * 0) by simp]
                    refine zeroTerm_jnz_step (Nat.zero_le _) h32_c hne0_c hm_zti
                      (fun hlt_c => ?_) (fun heq_c => ?_)
                    · obtain ⟨piv, rest, hcl⟩ : ∃ piv rest, clits = piv :: rest := by
                        cases clits with
                        | nil => simp at hlt_c
                        | cons p r => exact ⟨p, r, rfl⟩
                      have hpiv_v : IsValidLit c.mv piv := hvalid_c piv (by simp [hcl])
                      have hpiv_g : clits[0] = piv := by simp [hcl]
                      rw [hpiv_g, sext32 _ hpiv_v.1]
                      conv at hpure => rhs; rw [hcl]
                      dsimp only at hpure; rw [htlen] at hpure
                      rw [show (0 : BitVec 64) - piv = -piv by simp]
                      have hnp_nz : (-piv) ≠ 0 := (isValidLit_neg hpiv_v).2.1
                      obtain ⟨R_exh, hm_ex, hback⟩ := pstate_wsRupRest_to_exh hm'
                      refine wp_call_ret1 _ _
                        (fun r m1 =>
                          r = (if ratExhaustivePure c.cap (-piv) table (prfBytes.drop idx)
                            then (1 : BitVec 64) else 0) ∧ m1 = m') ?_ ?_
                      · exact hRatExh _ _ _ _ ⟨c, idx, -piv, prf_ptr, pcur, cur0, prfBytes, ptrs,
                          table, PoolUsed, R_exh, rfl, hprf_fit, hidx, hnp_nz, htbl, hm_ex,
                          fun r hr => ⟨hr, rfl⟩⟩
                      rintro exok m_ex ⟨rfl, rfl⟩
                      have hex_nz_iff :
                          (if ratExhaustivePure c.cap (-piv) table (prfBytes.drop idx) = true
                            then (1 : BitVec 64) else 0) ≠ 0 ↔
                          ratExhaustivePure c.cap (-piv) table (prfBytes.drop idx) = true := by
                        cases ratExhaustivePure c.cap (-piv) table (prfBytes.drop idx) <;> decide
                      wp_unfold
                      refine ⟨fun hnz => ?_, fun hz => ?_⟩
                      · have hexh := hex_nz_iff.mp hnz
                        simp only [hexh, ↓reduceIte] at hpure
                        have hmv_lt := c.hmv; unfold dimacsBound at hmv_lt
                        refine backtrack_spec (by omega) (hback _ hm_ex) (fun m_bt hm_bt => ?_)
                        have hstore := c0_store_ws_72
                          (cur' := prf_ptr + BitVec.ofNat 64 (prfBytes.length - bs'.length))
                          (backtrack_wsRupRest_to_ws hsum htbl hpu hm_bt)
                        wp_unfold; refine ⟨hstore.1, ?_⟩
                        exact hQ 1 _ (by
                          rw [hpure]; exact ⟨rfl, hbs', hidx'_le,
                            by have hs := hstore.2; framecalc using hs⟩)
                      · have hexh_f :
                            ratExhaustivePure c.cap (-piv) table (prfBytes.drop idx) = false := by
                          cases hb : ratExhaustivePure c.cap (-piv) table (prfBytes.drop idx)
                          · rfl
                          · simp [hb] at hz
                        simp only [hexh_f, Bool.false_eq_true, ↓reduceIte] at hpure
                        exact goFail hpure hm'
                    · have hcl : clits = [] := List.eq_nil_of_length_eq_zero heq_c.symm
                      conv at hpure => rhs; rw [hcl]
                      dsimp only at hpure
                      exact goFail hpure hm'
                  · have hallow : decide (idx = idx0) = false :=
                      decide_eq_false (fun h => hnsat (hstart_iff.mpr h))
                    simp only [hallow, Bool.false_eq_true, ↓reduceIte] at hpure
                    exact goFail hpure hm')
                (fun u_pred bs' hleb hodd => by
                  unfold clausePhase2Aux at hpure; rw [hleb] at hpure; dsimp only at hpure
                  have hodd_b : ((u_pred + 1) % 2 != 0) = true := bne_iff_ne.mpr hodd
                  simp only [hodd_b, ↓reduceIte] at hpure
                  have hm_zti : (ZeroTermInts c_ptr clits ⋆ (R_c ⋆
                      (PState c.mv c.vb c.tb te assign trail tf (c.mv + 1) ⋆ RupTail))) m' := by
                    rw [hpu_c] at hm'; framecalc using hm'
                  rw [show c_ptr = c_ptr + BitVec.ofNat 64 (4 * 0) by simp]
                  wp_unfold
                  refine zeroTerm_jnz_step (Nat.zero_le _) h32_c hne0_c hm_zti
                    (fun hlt_c => ?_) (fun heq_c => ?_)
                  · obtain ⟨piv, rest, hcl⟩ : ∃ piv rest, clits = piv :: rest := by
                      cases clits with
                      | nil => simp at hlt_c
                      | cons p r => exact ⟨p, r, rfl⟩
                    have hpiv_v : IsValidLit c.mv piv := hvalid_c piv (by simp [hcl])
                    have hpiv_g : clits[0] = piv := by simp [hcl]
                    rw [hpiv_g, sext32 _ hpiv_v.1]
                    conv at hpure => rhs; rw [hcl]
                    dsimp only at hpure; rw [htlen] at hpure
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
                                ptrs table PoolUsed ⋆ R) m_r) ?_ ?_
                    · exact hRatChk _ _ _ _ ⟨c, idx, poolUsed, poolRem, piv, te, prf_ptr, cur0,
                        prfBytes, assign, trail, tf, ptrs, table, PoolUsed, R, rfl, hprf_fit, hidx,
                        hpiv_v, hsum, htbl, hpu, pstate_wsRupRest_to_spec hm', fun r m_r hr => hr⟩
                    · rintro rok m_r hres; wp_unfold; rw [← hpure] at hres; exact hQ rok m_r hres
                  · have hcl : clits = [] := List.eq_nil_of_length_eq_zero heq_c.symm
                    conv at hpure => rhs; rw [hcl]
                    dsimp only at hpure
                    exact goFail hpure hm')
                (fun u_pred bs' hleb hev hbad => goFail (by
                  unfold clausePhase2Aux at hpure; rw [hleb] at hpure; dsimp only at hpure
                  have hb : ((u_pred + 1) % 2 != 0) = false := bne_eq_false_iff_eq.mpr hev
                  simp only [hb, Bool.false_eq_true, ↓reduceIte] at hpure
                  rcases hbad with hge | hnone
                  · simp only [hge, ↓reduceIte] at hpure; exact hpure
                  · simp only [hnone, ite_self] at hpure; exact hpure) hm')
                (fun u_pred bs' alits R_a hleb hlt hbs' hidx'_le
                    heven haid hsome hvalid_a _ hpu_a => by
                  unfold clausePhase2Aux at hpure; rw [hleb] at hpure; dsimp only at hpure
                  have heven_b : ((u_pred + 1) % 2 != 0) = false := by simp [heven]
                  simp only [heven_b, Bool.false_eq_true, ↓reduceIte, haid, hsome] at hpure
                  let idx' := prfBytes.length - bs'.length
                  have hstep : idx < idx' := (readLeb128Pure_drop hidx hleb).2.2.2.1
                  refine wp_join_state (fun st : IdoneSt => (st.unit, st.te, ()))
                    (fun st m'' =>
                        rupInnerPure c.mv alits 0 (assignBytes c.mv assign) trail.length =
                        some (st.unit, assignBytes c.mv st.assign, st.trail.length) ∧
                      (PState c.mv c.vb c.tb st.te st.assign st.trail st.tf (c.mv + 1) ⋆
                        (PoolUsed ⋆ RupTail)) m'')
                    (fun _ ⟨unit, t2, assign2, trail2, tf2⟩ m'' ⟨hinner_ok, hm''⟩ => by
                      dsimp only [Blocks.get_here] at *; wp_unfold; simp only [hinner_ok] at hpure
                      refine ⟨fun htu => ?_, fun hntu => ?_⟩
                      · simp only [bne_iff_ne.mpr htu, ↓reduceIte] at hpure
                        have hnot0 : decide (idx' = idx0) = false := decide_eq_false (by omega)
                        have hpure' : clauseCheckPure c.mv id clits table (prfBytes.drop idx0) =
                            clausePhase2Aux fuel' c.mv id clits table (assignBytes c.mv assign2)
                              trail2.length (decide (idx' = idx0)) (prfBytes.drop idx') := by
                          dsimp only [idx']; rw [hnot0, ← hbs']; exact hpure
                        exact ih ⟨⟨idx', t2, assign2, trail2, tf2⟩, fuel'⟩ _ (by dsimp; omega)
                          ⟨by dsimp [idx']; rw [← hbs']; omega,
                            Nat.le_of_lt (Nat.lt_of_le_of_lt hidx0_le hstep),
                            hidx'_le, hpure', hm''⟩
                      · simp only [bne_eq_false_iff_eq.mpr hntu, Bool.false_eq_true, ↓reduceIte]
                          at hpure
                        exact hJconsume ⟨idx', t2, assign2, trail2, tf2⟩ m''
                          ⟨hidx'_le, by dsimp [idx']; rw [← hbs']; exact hpure, hm''⟩)
                    (fun Jidone hJidone => by
                      rw [hpu_a, sep_assoc] at hm'
                      refine rupInner_spec hvalid_a rfl htfit hm'
                        (fun m'' t2 assign2 trail2 tf2 hinner_none hm''_in => by
                          simp only [hinner_none] at hpure
                          rw [← sep_assoc (q := R_a), ← hpu_a] at hm''_in
                          exact goFail hpure hm''_in)
                        (fun m'' unit t2 assign2 trail2 tf2 hinner_ok hm''_in => by
                          rw [← sep_assoc (q := R_a), ← hpu_a] at hm''_in
                          exact hJidone ⟨unit, t2, assign2, trail2, tf2⟩ m''
                            ⟨hinner_ok, hm''_in⟩))))) ?_
      intro Jph2 hJph2
      have hmv_lt := c.hmv; unfold dimacsBound at hmv_lt
      have hm_tb := ws_to_tb_wsRupRest hm_u
      obtain ⟨tf0, hm_tf0⟩ := sep_ex_l.mp
        (sep_mono (fun _ => region_to_int4Array (c.mv + 1) (by omega)) hm_tb)
      obtain ⟨htf0_len, hm_tf0⟩ := sep_pure_l.mp hm_tf0; rw [hpu_c] at hm_tf0
      refine rupPhase1_spec hvalid_c rfl htfit
        ((pstate_sep (F := ZeroTermInts c_ptr clits ⋆ (R_c ⋆ RupTail))).mpr
          ⟨by simp, trailCoversAssign_empty c.mv, by simp, by simpa using htf0_len,
            by dsimp only [RupTail]; simp only [List.nil_append]; framecalc using hm_tf0⟩)
        (fun m' te assign trail tf h hm' => by
          rw [← sep_assoc (q := R_c), ← hpu_c] at hm'
          exact goFail (by rw [clauseCheckPure, h]) hm')
        (fun m' te assign trail tf h hm' => by
          rw [← sep_assoc (q := R_c), ← hpu_c] at hm'
          exact hJconsume ⟨idx0, te, assign, trail, tf⟩ m' ⟨hidx0, by rw [clauseCheckPure, h], hm'⟩)
        (fun m' te assign trail tf h hm' => by
          rw [← sep_assoc (q := R_c), ← hpu_c] at hm'
          exact hJph2 ⟨idx0, te, assign, trail, tf⟩ m' ⟨rfl, by rw [clauseCheckPure, h], hm'⟩)

end LeanQbe.T.Examples.LratBytes.Proofs.Prog
